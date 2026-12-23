/-
Stacks of two ribbon diagrams that meet at any height.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.HeightChange
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Stacks that meet at any height

A stack of two ribbon diagrams consists of their images in the lower and in the upper half of the
cube.  The plane in which they meet may have any other height.

## Main definitions

* `FurtherNotions.KirbyValue.verticalFigure`: vertical ribbons at some heights.

## Main results

* `FurtherNotions.KirbyValue.exists_stackedAt`: two diagrams that meet at a given height.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

section

variable {C : Type u} [Category.{v} C]

/-- Vertical ribbons over the points `p.1` of boundaries at the heights `p.2`, for `p` in `S`. -/
def verticalFigure (S : Set (((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) × ℝ)) : Figure C :=
  ({z | ∃ p ∈ S, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ, z = ((p.1.1.1, p.1.1.2, p.2),
    (0, 0, x * outward p.1.2.2.2), (y * p.1.2.1.1, y * p.1.2.1.2, w), p.1.2.2.1)}, ∅)

variable (S T : Set (((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) × ℝ))

/-- A map of the heights with positive derivative carries vertical ribbons to the vertical ribbons
at the new heights. -/
theorem verticalFigure_map {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hd : ∀ z, 0 < deriv h z) :
    (verticalFigure S).map (heightMap h) = verticalFigure (Prod.map id h '' S) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨p, hp, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨_, mem_image_of_mem _ hp, deriv h p.2 * x, mul_pos (hd _) hx, y, hy,
      deriv h p.2 * w, ?_⟩
    simp only [fderiv_heightMap (hh _), heightLin_apply, heightMap, mul_assoc, Prod.map, id]
  · rintro ⟨_, ⟨p, hp, rfl⟩, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨p, hp, x / deriv h p.2, div_pos hx (hd _), y, hy, w / deriv h p.2, rfl⟩, ?_⟩
    simp only [fderiv_heightMap (hh _), heightLin_apply, heightMap, ← mul_assoc,
      mul_div_cancel₀ _ (hd _).ne', Prod.map, id]

/-- The vertical ribbons of a union are those of the two parts together. -/
theorem verticalFigure_union : verticalFigure (S ∪ T) = verticalFigure S ⊔ verticalFigure T := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (union_self _).symm
  · rintro ⟨p, hp | hp, h⟩
    exacts [Or.inl ⟨p, hp, h⟩, Or.inr ⟨p, hp, h⟩]
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    exacts [⟨p, Or.inl hp, h⟩, ⟨p, Or.inr hp, h⟩]

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B D : Boundary C}

/-- Near its top and near its bottom a diagram consists of vertical ribbons. -/
theorem exists_collar_eq (F : Diagram A B) (G : Diagram B D) : ∃ δ ∈ Ioo (0 : ℝ) 1,
    (∃ T : Figure C, F.figure = T ⊔ verticalFigure (B.pts ×ˢ Icc (1 - δ) 1) ∧
      (∀ z ∈ T.1, z.1.2.2 < 1 - δ) ∧ ∀ w ∈ T.2, ∀ q, (w.1 q).2.2 < 1 - δ) ∧
    ∃ T : Figure C, G.figure = T ⊔ verticalFigure (B.pts ×ˢ Icc 0 δ) ∧
      (∀ z ∈ T.1, δ < z.1.2.2) ∧ ∀ w ∈ T.2, ∀ q, δ < (w.1 q).2.2 := by
  obtain ⟨δ, hδ, hδ1, -, -, h1, h2, h3⟩ := F.exists_collar
  obtain ⟨ε, hε, hε1, h4, h5, -, -, h6⟩ := G.exists_collar
  have hm : 0 < min δ ε := lt_min hδ hε
  have hmδ := min_le_left δ ε
  have hmε := min_le_right δ ε
  refine ⟨min δ ε, ⟨hm, by linarith⟩, ⟨({z ∈ F.figure.1 | z.1.2.2 < 1 - min δ ε}, F.figure.2),
    Prod.ext (Set.ext fun z => ⟨fun hz => ?_, ?_⟩) (union_empty _).symm, fun z hz => hz.2,
    fun w hw q => by linarith [(h3 w hw q).2]⟩,
    ⟨({z ∈ G.figure.1 | min δ ε < z.1.2.2}, G.figure.2),
    Prod.ext (Set.ext fun z => ⟨fun hz => ?_, ?_⟩) (union_empty _).symm, fun z hz => hz.2,
    fun w hw q => by linarith [(h6 w hw q).1]⟩⟩
  · rcases lt_or_ge z.1.2.2 (1 - min δ ε) with h | h
    · exact Or.inl ⟨hz, h⟩
    · obtain ⟨a, ha, t, ht, h'⟩ := h1 z hz (by linarith)
      exact Or.inr ⟨(a, t), ⟨ha, by obtain ⟨_, _, _, _, _, rfl⟩ := h'; exact h, ht.2⟩, h'⟩
  · rintro (hz | ⟨⟨a, t⟩, ⟨ha, ht⟩, x, hx, y, hy, w, rfl⟩)
    · exact hz.1
    · exact h2 _ ⟨a, ha, t, ⟨by linarith [ht.1], ht.2⟩, x, hx, y, hy, w, rfl⟩ (by
        show 1 - δ ≤ t
        linarith [ht.1])
  · rcases lt_or_ge (min δ ε) z.1.2.2 with h | h
    · exact Or.inl ⟨hz, h⟩
    · obtain ⟨a, ha, t, ht, h'⟩ := h4 z hz (by linarith)
      exact Or.inr ⟨(a, t), ⟨ha, ht.1, by obtain ⟨_, _, _, _, _, rfl⟩ := h'; exact h⟩, h'⟩
  · rintro (hz | ⟨⟨a, t⟩, ⟨ha, ht⟩, x, hx, y, hy, w, rfl⟩)
    · exact hz.1
    · exact h5 _ ⟨a, ha, t, ⟨ht.1, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩ (by
        show t ≤ ε
        linarith [ht.2])

/-- A function with positive derivative carries the interval from `a` to `b` onto the interval
between its values at `a` and `b`. -/
theorem image_Icc_of_deriv_pos {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hd : ∀ z, 0 < deriv h z)
    {a b : ℝ} (hab : a ≤ b) : h '' Icc a b = Icc (h a) (h b) :=
  hh.continuous.continuousOn.image_Icc_of_monotoneOn hab
    ((strictMono_of_deriv_pos hd).monotone.monotoneOn _)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Stacks that meet at the height `m`.** -/
theorem exists_stackedAt (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hD : D.IsCentred) (F : Diagram A B) (G : Diagram B D) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ∃ H : Diagram A D,
      H.presentedVal hθ hA hD = F.presentedVal hθ hA hB ≫ G.presentedVal hθ hB hD ∧
      H.figure = F.figure.map (heightMap fun z => m * z) ⊔
        G.figure.map (heightMap fun z => m + (1 - m) * z) := by
  obtain ⟨hm0, hm1⟩ := hm
  obtain ⟨δ, ⟨hδ0, hδ1⟩, ⟨T, hT, hT1, hT2⟩, T', hT', hT1', hT2'⟩ := exists_collar_eq F G
  have haff : ∀ b c z : ℝ, HasDerivAt (fun z => b + c * z) c z := fun b c z => by
    simpa using ((hasDerivAt_id z).const_mul c).const_add b
  have hdiff : ∀ b c : ℝ, Differentiable ℝ fun z => b + c * z := fun b c z =>
    (haff b c z).differentiableAt
  have hpos : ∀ b {c : ℝ}, 0 < c → ∀ z, 0 < deriv (fun z => b + c * z) z := fun b c hc z => by
    rwa [(haff b c z).deriv]
  obtain ⟨w, hw, hw', hw1, hw2⟩ := exists_smooth_increasing_glue
    (f := fun z => 0 + 2 * m * z) (g := fun z => 2 * m - 1 + 2 * (1 - m) * z) (by fun_prop)
    (by fun_prop) (hpos _ (by linarith)) (hpos _ (by linarith))
    (show (1 - δ) / 2 < (1 + δ) / 2 by linarith) (by nlinarith)
  have hsq : ∀ c z, HasDerivAt (fun z => w ((c + z) / 2)) (deriv w ((c + z) / 2) * (1 / 2)) z :=
    fun c z => (hw.differentiable (by simp) _).hasDerivAt.comp z
      (((hasDerivAt_id z).const_add c).div_const 2)
  have hsqd : ∀ c, Differentiable ℝ fun z => w ((c + z) / 2) := fun c z =>
    (hsq c z).differentiableAt
  have hsqp : ∀ c z, 0 < deriv (fun z => w ((c + z) / 2)) z := fun c z => by
    rw [(hsq c z).deriv]
    exact mul_pos (hw' _) (by norm_num)
  obtain ⟨H, hH⟩ := F.exists_isStack G
  have hw0 : w 0 = 0 := by
    rw [hw1 0 (by linarith)]
    ring
  have hw01 : w 1 = 1 := by
    rw [hw2 1 (by linarith)]
    ring
  refine ⟨H.mapHeight hw hw' hw0 hw01, ?_, ?_⟩
  · rw [← (isDeformableTo_mapHeight H hw hw' hw0 hw01).presentedVal_eq hθ hA hD,
      hH.presentedVal_eq hθ hA hB hD]
  have e1 : (H.mapHeight hw hw' hw0 hw01).figure =
      F.figure.map (heightMap fun z => w ((level false + z) / 2)) ⊔
        G.figure.map (heightMap fun z => w ((level true + z) / 2)) := by
    have h1 := (contDiff_heightMap hw).differentiable (by simp)
    rw [H.figure_mapHeight, show H.figure = F.figure.map (squeeze false) ⊔
      G.figure.map (squeeze true) from Prod.ext hH.1 hH.2, Figure.map_sup,
      Figure.map_map ((contDiff_squeeze false).differentiable (by simp)) h1,
      Figure.map_map ((contDiff_squeeze true).differentiable (by simp)) h1]
    rfl
  have hmap : ∀ {h h' : ℝ → ℝ} {U : Set ℝ} {T : Figure C}, IsOpen U → EqOn h h' U →
      (∀ z ∈ T.1, z.1.2.2 ∈ U) → (∀ x ∈ T.2, ∀ q, (x.1 q).2.2 ∈ U) →
        T.map (heightMap h) = T.map (heightMap h') := fun {h h' U T} hU hh h1 h2 => by
    have h3 : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ U → heightMap h =ᶠ[𝓝 p] heightMap h' := fun p hp => by
      filter_upwards [continuous_snd.snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)]
        with p' hp'
      rw [heightMap, heightMap, hh hp']
    exact Figure.map_congr (fun z hz => h3 _ (h1 z hz)) fun x hx q => (h3 _ (h2 x hx q)).eq_of_nhds
  have l0 : level false = 0 := rfl
  have l1 : level true = 1 := rfl
  rw [l0, l1] at e1
  have h3 : EqOn (fun z => w ((0 + z) / 2)) (fun z => 0 + m * z) (Iic (1 - δ)) := fun z hz =>
    (hw1 _ (by linarith [mem_Iic.1 hz])).trans (by ring)
  have h4 : EqOn (fun z => w ((1 + z) / 2)) (fun z => m + (1 - m) * z) (Ici δ) := fun z hz =>
    (hw2 _ (by linarith [mem_Ici.1 hz])).trans (by ring)
  rw [e1, show (fun z => m * z) = fun z => 0 + m * z from funext fun z => (zero_add _).symm, hT,
    hT', Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup,
    hmap isOpen_Iio (h3.mono Iio_subset_Iic_self) hT1 hT2,
    hmap isOpen_Ioi (h4.mono Ioi_subset_Ici_self) hT1' hT2']
  refine (sup_sup_sup_comm _ _ _ _).trans (Eq.trans ?_ (sup_sup_sup_comm _ _ _ _).symm)
  congr 1
  have hδ : 1 - δ ≤ 1 := by linarith
  have h5 : w ((0 + (1 - δ)) / 2) = 0 + m * (1 - δ) := h3 (mem_Iic.2 le_rfl)
  have h6 : w ((1 + δ) / 2) = m + (1 - m) * δ := h4 (mem_Ici.2 le_rfl)
  have h7 : w ((0 + 1) / 2) = w ((1 + 0) / 2) := by norm_num
  have hmono := (strictMono_of_deriv_pos hw').monotone
  rw [verticalFigure_map _ (hsqd 0) (hsqp 0), verticalFigure_map _ (hsqd 1) (hsqp 1),
    verticalFigure_map _ (hdiff 0 m) (hpos 0 hm0),
    verticalFigure_map _ (hdiff m (1 - m)) (hpos m (by linarith)), ← verticalFigure_union,
    ← verticalFigure_union, prodMap_image_prod, prodMap_image_prod, prodMap_image_prod,
    prodMap_image_prod, ← prod_union, ← prod_union, image_Icc_of_deriv_pos (hsqd 0) (hsqp 0) hδ,
    image_Icc_of_deriv_pos (hsqd 1) (hsqp 1) hδ0.le,
    image_Icc_of_deriv_pos (hdiff 0 m) (hpos 0 hm0) hδ,
    image_Icc_of_deriv_pos (hdiff m (1 - m)) (hpos m (by linarith)) hδ0.le, h7,
    Icc_union_Icc_eq_Icc (hmono (by linarith)) (hmono (by linarith)), h5, h6, mul_one, mul_zero,
    add_zero, zero_add, zero_add, Icc_union_Icc_eq_Icc (by nlinarith) (by nlinarith)]

end FurtherNotions.KirbyValue

end

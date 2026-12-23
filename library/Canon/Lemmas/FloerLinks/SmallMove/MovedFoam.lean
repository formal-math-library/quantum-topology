/-
The straight foam of a web moved by a fan motion.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FloerLinks.SmallMove.FanMotion
import Canon.Lemmas.FloerLinks.SmallMove.MovingMap
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamMovePoints

/-!
# The trace of a fan motion

A web carried affinely, segment by segment, and then moved by a fan motion makes a map that is
affine on every triangle of the straight foam of the web, so the moved foam has flat triangles: if
all ends stay near those of the web it is a foam between the two carried webs, it is the trace of
the motion, and its map corresponds to that of the straight foam.

* `FloerLinks.SmallMove.exists_affine_heightMap`: the motion on a triangle.
* `FloerLinks.SmallMove.exists_movedFoam_of_order`: the foam.
* `FloerLinks.SmallMove.exists_movedFoam`: so for small moves.
-/

noncomputable section

open Set AffineMap GlFoam GlFoam.Triangulation FoamCat

namespace FloerLinks.SmallMove

set_option maxSynthPendingDepth 3

/-- The bijection of space of a bijection of the plane followed by an isotopy. -/
def trackMap (π : ℝ × ℝ ≃ ℝ × ℝ) (ψ : PlaneIsotopy) : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ :=
  heightMap fun z => π.trans (ψ.toFun z).toEquiv

/-- It moves each plane by the bijection and the isotopy at its height. -/
@[simp]
theorem trackMap_apply (π : ℝ × ℝ ≃ ℝ × ℝ) (ψ : PlaneIsotopy) (v : (ℝ × ℝ) × ℝ) :
    trackMap π ψ v = (ψ.toFun v.2 (π v.1), v.2) := rfl

/-- The positive part of an affine function that keeps its sign at the corners of a triangle is
affine on the triangle. -/
theorem exists_affine_max (L : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ) {v : Fin 3 → (ℝ × ℝ) × ℝ}
    (h : (∀ k, 0 ≤ L (v k)) ∨ ∀ k, L (v k) ≤ 0) :
    ∃ M : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ, ∀ p ∈ convexHull ℝ (range v), max 0 (L p) = M p := by
  rcases h with h | h
  · refine ⟨L, fun p hp => max_eq_right ?_⟩
    exact convexHull_min (t := L ⁻¹' Ici 0) (range_subset_iff.2 h)
      ((convex_Ici 0).affine_preimage L) hp
  · refine ⟨0, fun p hp => max_eq_left ?_⟩
    exact convexHull_min (t := L ⁻¹' Iic 0) (range_subset_iff.2 h)
      ((convex_Iic 0).affine_preimage L) hp

/-- An affine map that is one-to-one on a triangle takes its corners to corners of a triangle. -/
theorem affineIndependent_comp_of_injOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F) {v : Fin 3 → E} (hv : AffineIndependent ℝ v)
    (hA : InjOn A (convexHull ℝ (range v))) : AffineIndependent ℝ (A ∘ v) := by
  refine _root_.affineIndependent_iff.2 fun s w hw hwv => ?_
  classical
  set w' : Fin 3 → ℝ := fun k => if k ∈ s then w k else 0 with hw'
  have hsum : ∑ k, w' k = 0 := by
    simpa [w', Finset.sum_ite_mem] using hw
  have hcomb : ∑ k, w' k • A (v k) = 0 := by
    simpa [w', ite_smul, Finset.sum_ite_mem] using hwv
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ k, 0 ≤ 1 / 3 + ε * w' k := by
    refine ⟨1 / (3 * (1 + ∑ k, |w' k|)), by positivity, fun k => ?_⟩
    have h₁ : |w' k| ≤ ∑ j, |w' j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (w' j)) (Finset.mem_univ k)
    have h₂ : 0 < 3 * (1 + ∑ j, |w' j|) := by positivity
    rw [div_mul_eq_mul_div, one_mul, ← neg_le_iff_add_nonneg',
      show -(1 / 3 : ℝ) = -1 / 3 by ring, div_le_div_iff₀ three_pos h₂]
    nlinarith [neg_abs_le (w' k)]
  have hmem : ∀ c : Fin 3 → ℝ, (∀ k, 0 ≤ c k) → ∑ k, c k = 1 →
      ∑ k, c k • v k ∈ convexHull ℝ (range v) ∧
        A (∑ k, c k • v k) = ∑ k, c k • A (v k) := fun c h0 h1 => by
    refine ⟨(convex_convexHull ℝ _).sum_mem (fun k _ => h0 k) h1
      fun k _ => subset_convexHull ℝ _ (mem_range_self k), ?_⟩
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ h1, Finset.map_affineCombination _ _
      _ h1, Finset.affineCombination_eq_linear_combination _ _ _ h1]
    rfl
  have hc : ∑ k, (1 / 3 + ε * w' k) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
    norm_num
  obtain ⟨m₁, a₁⟩ := hmem (fun _ => 1 / 3) (fun _ => by norm_num) (by norm_num)
  obtain ⟨m₂, a₂⟩ := hmem _ hpos hc
  have he : ∑ k, w' k • v k = 0 := by
    have := hA m₂ m₁ (by
      rw [a₂, a₁]
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hcomb, smul_zero,
        add_zero])
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left hε.ne'
  intro k hk
  have := (_root_.affineIndependent_iff.1 hv) Finset.univ w' hsum he k (Finset.mem_univ k)
  simpa [w', hk] using this

variable {Γ : PlaneWeb} {ψ : PlaneIsotopy}

/-- The share along a segment as an affine function. -/
theorem exists_share (Γ : PlaneWeb) (e : Fin Γ.numEdges) :
    ∃ S : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ, ∀ s w : ℝ, S (lineMap (Γ.tail e) (Γ.head e) s, w) = s := by
  set d := Γ.head e - Γ.tail e with hd
  have hpos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    rcases eq_or_ne d.1 0 with h₁ | h₁
    · have : d.2 ≠ 0 := fun h₂ => Γ.tail_ne_head e (sub_eq_zero.1 (Prod.ext h₁ h₂ : d = 0)).symm
      positivity
    · positivity
  let ℓ : ℝ × ℝ →ₗ[ℝ] ℝ := (d.1 ^ 2 + d.2 ^ 2)⁻¹ •
    (d.1 • LinearMap.fst ℝ ℝ ℝ + d.2 • LinearMap.snd ℝ ℝ ℝ)
  refine ⟨(ℓ.comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap -
    AffineMap.const ℝ ((ℝ × ℝ) × ℝ) (ℓ (Γ.tail e)), fun s w => ?_⟩
  show ℓ (lineMap (Γ.tail e) (Γ.head e) s) - ℓ (Γ.tail e) = s
  rw [lineMap_apply_module', ← hd, map_add, map_smul, smul_eq_mul, add_sub_cancel_right]
  simp only [ℓ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]
  field_simp

/-- The shares of the corners and of the centre of a wall, and their places between its
heights. -/
def wallShare (q : Fin 4) (k : Fin 3) : ℝ × ℝ :=
  ![![(1, 0), (0, 0), ((1 / 2 : ℝ), (1 / 2 : ℝ))], ![(0, 0), (0, 1), (1 / 2, 1 / 2)],
    ![(0, 1), (1, 1), (1 / 2, 1 / 2)], ![(1, 1), (1, 0), (1 / 2, 1 / 2)]] q k

/-- The places of the vertices of a wall. -/
theorem stripOver_eq_wallShare (Γ : PlaneWeb) (z z' : ℝ) (e : Fin Γ.numEdges) (q : Fin 4)
    (k : Fin 3) : Γ.stripOver id id z z' e q k =
      (lineMap (Γ.tail e) (Γ.head e) (wallShare q k).1, lineMap z z' (wallShare q k).2) := by
  refine Prod.ext ?_ ?_ <;> fin_cases q <;> fin_cases k <;>
    simp [PlaneWeb.stripOver, stripFan, quadFan, stripCorner, stripCentre, wallShare,
      lineMap_apply_module] <;>
    first
      | module
      | ring

/-- The shares are in the unit square. -/
theorem wallShare_mem (q : Fin 4) (k : Fin 3) :
    (wallShare q k).1 ∈ Icc (0 : ℝ) 1 ∧ (wallShare q k).2 ∈ Icc (0 : ℝ) 1 := by
  fin_cases q <;> fin_cases k <;> norm_num [wallShare]

/-- The clock at the places of a wall in a layer. -/
theorem fanTime_layer (l : Fin 3) : ∀ u ∈ Icc (0 : ℝ) 1,
    fanTime (lineMap (moveLevel l.castSucc) (moveLevel l.succ) u) = ![0, u, 1] l := by
  intro u hu
  fin_cases l <;> simp [moveLevel, lineMap_apply_module]
  · exact fanTime_of_le (by linarith [hu.2])
  · rw [fanTime_of_mem ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    ring
  · exact fanTime_of_ge (by linarith [hu.1])

/-- The signs that cut the square into four triangles are constant on each of them. -/
theorem wallShare_sign (l : Fin 3) (q : Fin 4) :
    ((∀ k, 0 ≤ ![0, (wallShare q k).2, 1] l - 1 + (wallShare q k).1) ∨
      ∀ k, ![0, (wallShare q k).2, 1] l - 1 + (wallShare q k).1 ≤ 0) ∧
    ((∀ k, 0 ≤ ![0, (wallShare q k).2, 1] l - (wallShare q k).1) ∨
      ∀ k, ![0, (wallShare q k).2, 1] l - (wallShare q k).1 ≤ 0) := by
  fin_cases l <;> fin_cases q <;> constructor <;>
    solve
      | (refine Or.inl fun k => ?_; fin_cases k <;> norm_num [wallShare])
      | (refine Or.inr fun k => ?_; fin_cases k <;> norm_num [wallShare])

/-- **The motion on a triangle.**  On each triangle of the straight foam an affine carrying of the
segments followed by a fan motion is affine, and it moves no point further than five times the
greatest distance of an end from either of its images. -/
theorem exists_affine_heightMap (Γ : PlaneWeb) (π : ℝ × ℝ ≃ ℝ × ℝ) (ψ : PlaneIsotopy)
    (hπ : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      π (lineMap (Γ.tail e) (Γ.head e) s) = lineMap (π (Γ.tail e)) (π (Γ.head e)) s)
    (hfan : ∀ e, MovesAsFan ψ (π (Γ.tail e)) (π (Γ.head e)) (ψ.toFun 1 (π (Γ.tail e)))
      (ψ.toFun 1 (π (Γ.head e)))) (i : SubdivisionCell Γ Γ) :
    ∃ A : (ℝ × ℝ) × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ,
      ∀ p ∈ convexHull ℝ (range (subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ i))),
        trackMap π ψ p = A p ∧ ∀ η,
          (∀ v, v = Γ.tail (moveCell Γ i).2.1 ∨ v = Γ.head (moveCell Γ i).2.1 →
            ‖π v - v‖ ≤ η ∧ ‖ψ.toFun 1 (π v) - v‖ ≤ η) →
          ‖trackMap π ψ p - p‖ ≤ 5 * η := by
  rw [straightVertex_eq]
  generalize moveCell Γ i = c
  obtain ⟨l, e, q⟩ := c
  obtain ⟨S, hS⟩ := exists_share Γ e
  let c₀ : ℝ := (![0, -1, 1] : Fin 3 → ℝ) l
  let c₁ : ℝ := (![0, 3, 0] : Fin 3 → ℝ) l
  let T : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    (c₁ • LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap + AffineMap.const ℝ ((ℝ × ℝ) × ℝ) c₀
  have hTS : ∀ k, T (Γ.stripOver id id (moveLevel l.castSucc) (moveLevel l.succ) e q k) =
      ![0, (wallShare q k).2, 1] l ∧
      S (Γ.stripOver id id (moveLevel l.castSucc) (moveLevel l.succ) e q k) =
        (wallShare q k).1 := fun k => by
    rw [stripOver_eq_wallShare]
    refine ⟨?_, hS _ _⟩
    show c₁ * _ + c₀ = _
    fin_cases l <;> simp [c₀, c₁, moveLevel, lineMap_apply_module]
    ring
  obtain ⟨h₁, h₂⟩ := wallShare_sign l q
  obtain ⟨M₁, hM₁⟩ := exists_affine_max
    (T - AffineMap.const ℝ ((ℝ × ℝ) × ℝ) (1 : ℝ) + S)
    (v := Γ.stripOver id id (moveLevel l.castSucc) (moveLevel l.succ) e q) (by
      simpa only [AffineMap.coe_add, AffineMap.coe_sub, Pi.add_apply, Pi.sub_apply,
        AffineMap.const_apply, (hTS _).1, (hTS _).2] using h₁)
  obtain ⟨M₂, hM₂⟩ := exists_affine_max (T - S)
    (v := Γ.stripOver id id (moveLevel l.castSucc) (moveLevel l.succ) e q) (by
      simpa only [AffineMap.coe_sub, Pi.sub_apply, (hTS _).1, (hTS _).2] using h₂)
  set a₁ := π (Γ.tail e) - Γ.tail e with ha₁
  set b₁ := π (Γ.head e) - Γ.head e with hb₁
  set a := ψ.toFun 1 (π (Γ.tail e)) - π (Γ.tail e) with ha₂
  set b := ψ.toFun 1 (π (Γ.head e)) - π (Γ.head e) with hb₂
  refine ⟨AffineMap.prod ((LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap +
      AffineMap.const ℝ ((ℝ × ℝ) × ℝ) a₁ +
      (LinearMap.toSpanSingleton ℝ (ℝ × ℝ) (b₁ - a₁)).toAffineMap.comp S +
      (LinearMap.toSpanSingleton ℝ (ℝ × ℝ) ((1 / 2 : ℝ) • (a + b))).toAffineMap.comp T +
      (LinearMap.toSpanSingleton ℝ (ℝ × ℝ) ((1 / 2 : ℝ) • (b - a))).toAffineMap.comp (M₁ - M₂))
    (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap, fun p hp => ?_⟩
  obtain ⟨⟨s, hs, hx⟩, hz⟩ :
      p.1 ∈ lineMap (Γ.tail e) (Γ.head e) '' Icc (0 : ℝ) 1 ∧
        p.2 ∈ Icc (moveLevel l.castSucc) (moveLevel l.succ) := by
    rw [← segment_eq_image_lineMap, ← mem_prod]
    refine convexHull_min ?_ ((convex_segment _ _).prod (convex_Icc _ _)) hp
    rintro _ ⟨k, rfl⟩
    obtain ⟨w₁, w₂⟩ := wallShare_mem q k
    rw [stripOver_eq_wallShare]
    refine ⟨segment_eq_image_lineMap ℝ (Γ.tail e) (Γ.head e) ▸ mem_image_of_mem _ w₁, ?_⟩
    rw [← segment_eq_Icc (moveLevel_lt l).le, segment_eq_image_lineMap]
    exact mem_image_of_mem _ w₂
  have hSp : S p = s := by
    obtain ⟨x, w⟩ := p
    simp only at hx
    rw [← hx, hS]
  have hTp : T p = fanTime p.2 := by
    show c₁ * p.2 + c₀ = fanTime p.2
    fin_cases l <;> norm_num [c₀, c₁, moveLevel] at hz ⊢
    · exact (fanTime_of_le (by linarith [hz.2])).symm
    · rw [fanTime_of_mem ⟨by linarith [hz.1], by linarith [hz.2]⟩]
      ring
    · exact (fanTime_of_ge (by linarith [hz.1])).symm
  have hτ := fanTime_mem p.2
  have hv : trackMap π ψ p = (p.1 + ((1 - s) • a₁ + s • b₁) +
      fanHat (fanTime p.2) (1 - s) • a + fanHat (fanTime p.2) s • b, p.2) := by
    rw [trackMap_apply, ← hx, hπ e s hs, hfan e p.2 s hs,
      show lineMap (π (Γ.tail e)) (π (Γ.head e)) s =
        lineMap (Γ.tail e) (Γ.head e) s + ((1 - s) • a₁ + s • b₁) by
        rw [ha₁, hb₁, lineMap_apply_module, lineMap_apply_module]; module]
  refine ⟨?_, fun η hends => ?_⟩
  · have e₁ := hM₁ p hp
    have e₂ := hM₂ p hp
    simp only [AffineMap.coe_add, AffineMap.coe_sub, Pi.add_apply, Pi.sub_apply,
      AffineMap.const_apply, hTp, hSp] at e₁ e₂
    rw [hv, AffineMap.prod_apply]
    simp only [AffineMap.coe_add, AffineMap.coe_sub, Pi.add_apply, Pi.sub_apply,
      AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.toSpanSingleton_apply, AffineMap.const_apply, hTp, hSp, ← e₁,
      ← e₂]
    refine Prod.ext ?_ rfl
    unfold fanHat
    rw [show fanTime p.2 - 1 + (1 - s) = fanTime p.2 - s by ring,
      show fanTime p.2 - (1 - s) = fanTime p.2 - 1 + s by ring]
    module
  · have hbound : ∀ P ∈ Icc (0 : ℝ) 1, |fanHat (fanTime p.2) P| ≤ 1 := fun P hP => by
      have := abs_fanHat_sub_le (fanTime p.2) P 0
      rw [fanHat_zero_right hτ, sub_zero, sub_zero, abs_of_nonneg hP.1] at this
      linarith [hP.2]
    obtain ⟨ht₁, ht₂⟩ := hends _ (Or.inl rfl)
    obtain ⟨hh₁, hh₂⟩ := hends _ (Or.inr rfl)
    have ha : ‖a‖ ≤ 2 * η := by
      have := norm_sub_le_norm_sub_add_norm_sub (ψ.toFun 1 (π (Γ.tail e))) (Γ.tail e)
        (π (Γ.tail e))
      rw [norm_sub_rev (Γ.tail e) (π (Γ.tail e))] at this
      linarith
    have hb : ‖b‖ ≤ 2 * η := by
      have := norm_sub_le_norm_sub_add_norm_sub (ψ.toFun 1 (π (Γ.head e))) (Γ.head e)
        (π (Γ.head e))
      rw [norm_sub_rev (Γ.head e) (π (Γ.head e))] at this
      linarith
    have hη : 0 ≤ η := (norm_nonneg _).trans ht₁
    rw [hv, show ((p.1 + ((1 - s) • a₁ + s • b₁) + fanHat (fanTime p.2) (1 - s) • a +
          fanHat (fanTime p.2) s • b, p.2) : (ℝ × ℝ) × ℝ) - p =
      (((1 - s) • a₁ + s • b₁) + fanHat (fanTime p.2) (1 - s) • a + fanHat (fanTime p.2) s • b, 0)
      from Prod.ext (by rw [Prod.fst_sub, add_assoc p.1, add_assoc p.1, add_sub_cancel_left])
        (sub_self p.2),
      Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
      show 5 * η = η + 2 * η + 2 * η by ring]
    refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℝ × ℝ) η)
        (mem_closedBall_zero_iff.2 ht₁) (mem_closedBall_zero_iff.2 hh₁) (by linarith [hs.2]) hs.1
        (by ring))
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hbound _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) ha (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hbound s hs) hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The rule of the left hand at finitely many points holds for all small moves of them. -/
theorem exists_leftHandOrder_of_finite {K : Set ((ℝ × ℝ) × ℝ)} (hK : K.Finite) :
    ∃ η > 0, ∀ x : Fin 5 → (ℝ × ℝ) × ℝ, (∀ i, x i ∈ K) →
      LeftHandOrder (x 0 - x 1) (x 2 - x 1) (x 3 - x 1) (x 4 - x 1) →
      ∀ y : Fin 5 → (ℝ × ℝ) × ℝ, (∀ i, ‖y i - x i‖ ≤ η) →
        LeftHandOrder (y 0 - y 1) (y 2 - y 1) (y 3 - y 1) (y 4 - y 1) := by
  set O := {x : Fin 5 → (ℝ × ℝ) × ℝ |
    LeftHandOrder (x 0 - x 1) (x 2 - x 1) (x 3 - x 1) (x 4 - x 1)} with hO
  have hopen : IsOpen O := by
    rw [hO]
    unfold LeftHandOrder RightHandOrder det3
    simp only [ofPred_or, ofPred_and]
    refine (IsOpen.inter ?_ ?_).union ((IsOpen.inter ?_ ?_).union (IsOpen.inter ?_ ?_)) <;>
      exact isOpen_lt continuous_const (by fun_prop)
  obtain ⟨η, hη, hsub⟩ := ((Set.Finite.pi fun _ : Fin 5 => hK).inter_of_left O).isCompact
    |>.exists_cthickening_subset_open hopen inter_subset_right
  refine ⟨η, hη, fun x hx hord y hy => hsub (Metric.mem_cthickening_of_dist_le y x η _
    ⟨fun i _ => hx i, hord⟩ ?_)⟩
  exact (dist_pi_le_iff hη.le).2 fun i => (dist_eq_norm _ _).trans_le (hy i)

/-- **The trace of a fan motion.**  If the segments of a web are carried affinely onto those of
a renamed web and move from there as fans onto those of another, and the moved straight foam
follows the rule of the left hand, it is a foam between the two renamed webs, the trace of the
motion, and its map corresponds to that of the straight foam. -/
theorem exists_movedFoam_of_order {Γ Δ₀ Δ₁ : PlaneWeb} (π : ℝ × ℝ ≃ ℝ × ℝ) (ψ : PlaneIsotopy)
    (hlow : ∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x)
    (hhigh : ∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x)
    (hπ : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      π (lineMap (Γ.tail e) (Γ.head e) s) = lineMap (π (Γ.tail e)) (π (Γ.head e)) s)
    (hfan : ∀ e, MovesAsFan ψ (π (Γ.tail e)) (π (Γ.head e)) (ψ.toFun 1 (π (Γ.tail e)))
      (ψ.toFun 1 (π (Γ.head e))))
    (hleft : ∀ s, IsThick (IsSubdivision.refl Γ).downFoam.vertex
        (IsSubdivision.refl Γ).downFoam.prev s →
      LeftHandOrder
        (trackMap π ψ (tail (IsSubdivision.refl Γ).downFoam.vertex s) -
          trackMap π ψ (head (IsSubdivision.refl Γ).downFoam.vertex s))
        (trackMap π ψ ((IsSubdivision.refl Γ).downFoam.vertex s.1 (s.2 + 2)) -
          trackMap π ψ (head (IsSubdivision.refl Γ).downFoam.vertex s))
        (trackMap π ψ ((IsSubdivision.refl Γ).downFoam.vertex
            ((IsSubdivision.refl Γ).downFoam.prev ((IsSubdivision.refl Γ).downFoam.prev s)).1
            (((IsSubdivision.refl Γ).downFoam.prev
              ((IsSubdivision.refl Γ).downFoam.prev s)).2 + 2)) -
          trackMap π ψ (head (IsSubdivision.refl Γ).downFoam.vertex s))
        (trackMap π ψ ((IsSubdivision.refl Γ).downFoam.vertex
            ((IsSubdivision.refl Γ).downFoam.prev s).1
            (((IsSubdivision.refl Γ).downFoam.prev s).2 + 2)) -
          trackMap π ψ (head (IsSubdivision.refl Γ).downFoam.vertex s)))
    (h₀ : PlaneWeb.IsRenaming π Γ Δ₀)
    (h₁ : PlaneWeb.IsRenaming (π.trans (ψ.toFun 1).toEquiv) Γ Δ₁) :
    ∃ W : FoamBetween Δ₀ Δ₁, IsTraceFoam ψ W ∧
      (∃ σ : Fin (IsSubdivision.refl Γ).downFoam.numTriangles ≃ Fin W.numTriangles, ∀ t,
        W.vertex (σ t) = trackMap π ψ ∘ (IsSubdivision.refl Γ).downFoam.vertex t ∧
          W.thickness (W.toFoam.facet (σ t)) = (IsSubdivision.refl Γ).downFoam.thickness
            ((IsSubdivision.refl Γ).downFoam.toFoam.facet t)) ∧
      ∀ (N : ℕ) (hΓ : IsDualWeb N Γ) (hΔ₀ : IsDualWeb N Δ₀) (hΔ₁ : IsDualWeb N Δ₁),
        (StateSpace.foamMap N ℤ W).comp (renameEquiv hΓ hΔ₀ h₀).toLinearMap =
          (renameEquiv hΓ hΔ₁ h₁).toLinearMap.comp
            ((IsSubdivision.refl Γ).stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap := by
  set W₀ := (IsSubdivision.refl Γ).downFoam with hW₀
  choose A hA using exists_affine_heightMap Γ π ψ hπ hfan
  have hcell : ∀ t : Fin W₀.numTriangles, ∃ i, t = subdivisionCell Γ Γ i := fun t =>
    ⟨(subdivisionCell Γ Γ).symm t, ((subdivisionCell Γ Γ).apply_symm_apply t).symm⟩
  have hAv : ∀ i, ∀ p ∈ convexHull ℝ (range (W₀.vertex (subdivisionCell Γ Γ i))),
      trackMap π ψ p = A i p := fun i p hp => (hA i p hp).1
  have himage : ∀ i, ∀ S ⊆ range (W₀.vertex (subdivisionCell Γ Γ i)),
      trackMap π ψ '' convexHull ℝ S = convexHull ℝ (trackMap π ψ '' S) := fun i S hS => by
    rw [image_congr fun p hp => hAv i p (convexHull_mono hS hp),
      image_congr fun p hp => hAv i p (subset_convexHull ℝ _ (hS hp))]
    exact (A i).image_convexHull S
  have hhull : ∀ t : Fin W₀.numTriangles,
      convexHull ℝ (range fun k => trackMap π ψ (W₀.vertex t k)) =
        trackMap π ψ '' convexHull ℝ (range (W₀.vertex t)) := fun t => by
    obtain ⟨i, rfl⟩ := hcell t
    rw [himage i _ subset_rfl, ← range_comp]
    rfl
  have hbot : ∀ v : (ℝ × ℝ) × ℝ, v.2 ≤ 1 / 3 → trackMap π ψ v = planeMap π v := fun v hv =>
    Prod.ext (hlow _ hv _) rfl
  have htop : ∀ v : (ℝ × ℝ) × ℝ, 2 / 3 ≤ v.2 →
      trackMap π ψ v = planeMap (π.trans (ψ.toFun 1).toEquiv) v :=
    fun v hv => Prod.ext (hhigh _ hv _) rfl
  let W : FoamBetween Δ₀ Δ₁ :=
    { toDecoratedFoam := W₀.toDecoratedFoam.mapVertices (trackMap π ψ).injective
      mem_slab := fun v hv => by
        obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
        exact W₀.mem_slab (W₀.vertex t k) (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)
      lower_collar := by
        obtain ⟨fan', hfan', hcov⟩ := SlabFoam.collar_rename
          (vertex := subdivisionVertex Γ Γ id false) (th := subdivisionLabel Γ Γ) h₀
          (subdivisionLowerFan Γ Γ) (z := 0) (z' := 1 / 3) true
          (fun e j => ⟨by simp [subdivisionLowerFan, subdivisionLabel], 0, fun k => by
            rw [subdivisionLowerFan, subdivisionVertex_lower, add_zero]
            norm_num [fanStart, fanFinish, subdivisionLevel]⟩)
          (fun t k hk => (exists_fan_of_level (rev := false) (l := 0) (k := k)
            (hk.trans (by norm_num [subdivisionLevel]))).1 rfl)
        refine ⟨1 / 3, by norm_num, fan', fun e j => ?_, fun t k hk => hcov t k hk⟩
        obtain ⟨hth, r, hr⟩ := hfan' e j
        refine ⟨hth, r, fun k => ?_⟩
        show trackMap π ψ (subdivisionVertex Γ Γ id false (fan' (e, j)) (k + r)) = _
        rw [hbot _ ?_, hr k]
        · rfl
        · have := congrArg Prod.snd (hr k)
          simp only [planeMap_apply] at this
          rw [this]
          fin_cases j <;> fin_cases k <;> norm_num [collarFan]
      upper_collar := by
        obtain ⟨fan', hfan', hcov⟩ := SlabFoam.collar_rename
          (vertex := subdivisionVertex Γ Γ id false) (th := subdivisionLabel Γ Γ) h₁
          (subdivisionUpperFan Γ Γ) (z := 1) (z' := 2 / 3) false
          (fun e j => ⟨by simp [subdivisionUpperFan, subdivisionLabel], 0, fun k => by
            rw [subdivisionUpperFan, subdivisionVertex_upper, add_zero]
            norm_num [fanStart, fanFinish, subdivisionLevel]⟩)
          (fun t k hk => (exists_fan_of_level (rev := false) (l := 3) (k := k)
            (hk.trans (by norm_num [subdivisionLevel]))).2 rfl)
        refine ⟨1 / 3, by norm_num, fan', fun e j => ?_, fun t k hk => hcov t k hk⟩
        obtain ⟨hth, r, hr⟩ := hfan' e j
        refine ⟨hth, r, fun k => ?_⟩
        show trackMap π ψ (subdivisionVertex Γ Γ id false (fan' (e, j)) (k + r)) = _
        rw [htop _ ?_, hr k, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
        · rfl
        · have := congrArg Prod.snd (hr k)
          simp only [planeMap_apply] at this
          rw [this]
          fin_cases j <;> fin_cases k <;> norm_num [collarFan]
      boundary_mem_planes := fun s hs => W₀.boundary_mem_planes s (by
        rwa [IsBoundary,
          show sidesAlong (W₀.toDecoratedFoam.mapVertices (trackMap π ψ).injective).vertex s =
            sidesAlong W₀.vertex s from
              W₀.toDecoratedFoam.sidesAlong_mapVertices (trackMap π ψ).injective s] at hs)
      embedded := by
        obtain ⟨-, hindep, hinter, -⟩ := W₀.embedded
        refine ⟨Function.injective_id.injOn, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩
        · obtain ⟨i, rfl⟩ := hcell t
          have := affineIndependent_comp_of_injOn (A i) (hindep (subdivisionCell Γ Γ i))
            fun p hp q hq hpq => (trackMap π ψ).injective
              ((hAv i p hp).trans (hpq.trans (hAv i q hq).symm))
          show AffineIndependent ℝ fun k => trackMap π ψ (W₀.vertex (subdivisionCell Γ Γ i) k)
          rw [funext fun k => hAv i _ (subset_convexHull ℝ _ (mem_range_self k))]
          exact this
        · suffices key : ∀ t t' : Fin W₀.numTriangles,
              convexHull ℝ (range fun k => trackMap π ψ (W₀.vertex t k)) ∩
                convexHull ℝ (range fun k => trackMap π ψ (W₀.vertex t' k)) ⊆
              convexHull ℝ (id '' (range (fun k => trackMap π ψ (W₀.vertex t k)) ∩
                range fun k => trackMap π ψ (W₀.vertex t' k))) from key t t'
          intro t t'
          rw [hhull, hhull, ← image_inter (trackMap π ψ).injective, image_id]
          refine (image_mono (hinter t t')).trans ?_
          obtain ⟨i, rfl⟩ := hcell t
          rw [image_id, himage i _ inter_subset_left, image_inter (trackMap π ψ).injective,
            ← range_comp, ← range_comp]
          rfl
        · exact hleft s
            ((W₀.toDecoratedFoam.isThick_mapVertices (trackMap π ψ).injective s).1 hs) }
  have hweb : webSupport Δ₀ = π '' webSupport Γ := by
    have hseg : ∀ e, π '' segment ℝ (Γ.tail e) (Γ.head e) =
        segment ℝ (π (Γ.tail e)) (π (Γ.head e)) := fun e => by
      rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
      exact image_congr fun s hs => hπ e s hs
    simp only [webSupport, image_iUnion, hseg]
    refine subset_antisymm (iUnion_subset fun e' => ?_) (iUnion_subset fun e => ?_)
    · obtain ⟨e, ht, hh, -⟩ := h₀.exists_preimage e'
      exact subset_iUnion_of_subset e (by rw [ht, hh])
    · obtain ⟨e', ht, hh, -⟩ := h₀.exists_image e
      exact subset_iUnion_of_subset e' (by rw [ht, hh])
  refine ⟨W, ⟨fun _ => rfl, ?_⟩, ⟨Equiv.refl _, fun t => ⟨rfl, rfl⟩⟩, fun N hΓ hΔ₀ hΔ₁ => ?_⟩
  · have hsupp : foamSupport W = trackMap π ψ '' foamSupport W₀ := by
      rw [foamSupport, foamSupport, image_iUnion]
      exact iUnion_congr fun t => hhull t
    rw [hsupp, hW₀, foamSupport_downFoam_refl, hweb]
    ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨y, w⟩, ⟨hy, hw⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact ⟨hw, π y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨hz, _, ⟨y, hy, rfl⟩, e⟩
      exact ⟨(y, z), ⟨hy, hz⟩, Prod.ext e rfl⟩
  · exact foamMap_comp_renameEquiv_of_moving (π₀ := π) (π₁ := π.trans (ψ.toFun 1).toEquiv)
      (fun z => π.trans (ψ.toFun z).toEquiv)
      (fun z hz x => hlow z (by linarith) (π x))
      (fun z hz x => hhigh z (by linarith) (π x)) hΓ hΔ₀ hΓ hΔ₁ h₀ h₁
      W₀ W (moveRelabelling W₀.toDecoratedFoam (trackMap π ψ)) (fun _ _ => rfl)
      (numerator_moveRelabelling _ _)

/-- **The trace of a small fan motion**: it is enough that all ends stay near those of the web. -/
theorem exists_movedFoam (Γ : PlaneWeb) :
    ∃ η > 0, ∀ (Δ₀ Δ₁ : PlaneWeb) (π : ℝ × ℝ ≃ ℝ × ℝ) (ψ : PlaneIsotopy),
      (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) →
      (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) →
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        π (lineMap (Γ.tail e) (Γ.head e) s) = lineMap (π (Γ.tail e)) (π (Γ.head e)) s) →
      (∀ e, MovesAsFan ψ (π (Γ.tail e)) (π (Γ.head e)) (ψ.toFun 1 (π (Γ.tail e)))
        (ψ.toFun 1 (π (Γ.head e)))) →
      (∀ e v, v = Γ.tail e ∨ v = Γ.head e → ‖π v - v‖ < η ∧ ‖ψ.toFun 1 (π v) - v‖ < η) →
      ∀ (h₀ : PlaneWeb.IsRenaming π Γ Δ₀)
        (h₁ : PlaneWeb.IsRenaming (π.trans (ψ.toFun 1).toEquiv) Γ Δ₁),
      ∃ W : FoamBetween Δ₀ Δ₁, IsTraceFoam ψ W ∧ ∀ (N : ℕ) (hΓ : IsDualWeb N Γ)
        (hΔ₀ : IsDualWeb N Δ₀) (hΔ₁ : IsDualWeb N Δ₁),
        (StateSpace.foamMap N ℤ W).comp (renameEquiv hΓ hΔ₀ h₀).toLinearMap =
          (renameEquiv hΓ hΔ₁ h₁).toLinearMap.comp
            ((IsSubdivision.refl Γ).stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap := by
  obtain ⟨η, hη, horder⟩ := exists_leftHandOrder_of_finite
    (K := range fun p : Fin (IsSubdivision.refl Γ).downFoam.numTriangles × Fin 3 =>
      (IsSubdivision.refl Γ).downFoam.vertex p.1 p.2) (finite_range _)
  refine ⟨η / 5, by positivity, fun Δ₀ Δ₁ π ψ hlow hhigh hπ hfan hsmall h₀ h₁ => ?_⟩
  choose A hA using exists_affine_heightMap Γ π ψ hπ hfan
  have hclose : ∀ t k, ‖trackMap π ψ ((IsSubdivision.refl Γ).downFoam.vertex t k) -
      (IsSubdivision.refl Γ).downFoam.vertex t k‖ ≤ η := fun t k => by
    obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ).surjective t
    refine le_of_le_of_eq ((hA i _ (subset_convexHull ℝ _ (mem_range_self k))).2 (η / 5)
      fun v hv => ⟨(hsmall _ v hv).1.le, (hsmall _ v hv).2.le⟩) (by ring)
  have mem : ∀ t k, (IsSubdivision.refl Γ).downFoam.vertex t k ∈
      range fun p : Fin (IsSubdivision.refl Γ).downFoam.numTriangles × Fin 3 =>
        (IsSubdivision.refl Γ).downFoam.vertex p.1 p.2 := fun t k => ⟨(t, k), rfl⟩
  set W₀ := (IsSubdivision.refl Γ).downFoam with hW₀
  obtain ⟨W, hW, -, hmap⟩ := exists_movedFoam_of_order π ψ hlow hhigh hπ hfan
    (fun s hs => horder ![tail W₀.vertex s, head W₀.vertex s, W₀.vertex s.1 (s.2 + 2),
        W₀.vertex (W₀.prev (W₀.prev s)).1 ((W₀.prev (W₀.prev s)).2 + 2),
        W₀.vertex (W₀.prev s).1 ((W₀.prev s).2 + 2)]
      (fun i => by fin_cases i <;> exact mem _ _) (W₀.embedded.2.2.2 s hs)
      ![trackMap π ψ (tail W₀.vertex s), trackMap π ψ (head W₀.vertex s),
        trackMap π ψ (W₀.vertex s.1 (s.2 + 2)),
        trackMap π ψ (W₀.vertex (W₀.prev (W₀.prev s)).1 ((W₀.prev (W₀.prev s)).2 + 2)),
        trackMap π ψ (W₀.vertex (W₀.prev s).1 ((W₀.prev s).2 + 2))]
      (fun i => by fin_cases i <;> exact hclose _ _))
    h₀ h₁
  exact ⟨W, hW, hmap⟩

end FloerLinks.SmallMove

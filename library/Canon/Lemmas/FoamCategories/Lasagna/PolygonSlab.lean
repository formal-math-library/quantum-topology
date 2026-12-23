/-
Steps round convex polygons as steps round cycles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepRotation
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMap

/-!
# Polygon steps in space and cycle steps

Round a convex polygon the step of foams exists in space, with a membrane about any inner centre,
and as a slab foam round the cycle, with a centre chosen off the lines of the sides.  The two
differ by the name of the centre only, so they have the same colour matrix and the same map.

* `FoamCat.colourMatrix_polygonStep`: the colour matrices agree.
* `FoamCat.foamMap_polygonStep`: the maps agree.
-/

namespace FoamCat

open GlFoam GlFoam.Triangulation

variable {n : ℕ} [NeZero n] {N m : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {C C' : ℝ × ℝ}
  {left : Bool}

/-- The Euler characteristic does not depend on the names of the vertices. -/
theorem eulerChar_rename {α β : Type} [DecidableEq α] [DecidableEq β] {T : ℕ}
    (vertex : Fin T → Fin 3 → α) {f : α → β} (hf : Function.Injective f) (A : Finset (Fin T)) :
    eulerChar (fun t k => f (vertex t k)) A = eulerChar vertex A := by
  have h₁ : (fun s : Fin T × Fin 3 => tail (fun t k => f (vertex t k)) s) =
      f ∘ fun s => tail vertex s := rfl
  have h₂ : (fun s : Fin T × Fin 3 => edge (fun t k => f (vertex t k)) s) =
      Sym2.map f ∘ fun s => edge vertex s := rfl
  unfold eulerChar
  rw [h₁, h₂, ← Finset.image_image, ← Finset.image_image,
    Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ (Sym2.map.injective hf)]

/-- Moving the centre of a flow step renames one point. -/
theorem polygonVertex_swap (h : IsFlowStep Γ Γ' m P C) (h' : IsFlowStep Γ Γ' m P C') :
    polygonVertex Γ Γ' P C' =
      fun t k => Equiv.swap (C, (1 / 2 : ℝ)) (C', 1 / 2) (polygonVertex Γ Γ' P C t k) := by
  have fix : ∀ v : (ℝ × ℝ) × ℝ, (v.2 = 1 / 2 → v.1 ≠ C ∧ v.1 ≠ C') →
      Equiv.swap (C, (1 / 2 : ℝ)) (C', 1 / 2) v = v := fun v hv =>
    Equiv.swap_apply_of_ne_of_ne (fun e => (hv (e ▸ rfl)).1 (e ▸ rfl))
      fun e => (hv (e ▸ rfl)).2 (e ▸ rfl)
  have wall : ∀ (a b : ℝ × ℝ) (z : ℝ), (a ≠ C ∧ a ≠ C') → (b ≠ C ∧ b ≠ C') → z ≠ 1 / 2 →
      ∀ j k, Equiv.swap (C, (1 / 2 : ℝ)) (C', 1 / 2) (collarFan a b z (1 / 2) j k) =
        collarFan a b z (1 / 2) j k := by
    intro a b z ha hb hz j k
    refine fix _ fun e => ?_
    rcases collarFan_cases a b z (1 / 2) j k with ⟨hp | hp, -⟩ | hh
    · rw [hp]; exact ha
    · rw [hp]; exact hb
    · exact absurd (by linarith : z = 1 / 2) hz
  have corner : ∀ j, P j ≠ C ∧ P j ≠ C' := by
    intro j
    constructor <;> intro e
    · exact h.centre_side j (by rw [← e]; simp [det2])
    · exact h'.centre_side j (by rw [← e]; simp [det2])
  funext t k
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · simp only [polygonVertex_lower]
    exact (wall _ _ 0 ⟨((h.centre_ne_end (.inl e)).2).symm, ((h'.centre_ne_end (.inl e)).2).symm⟩
      ⟨((h.centre_ne_end (.inl e)).1).symm, ((h'.centre_ne_end (.inl e)).1).symm⟩
      (by norm_num) j k).symm
  · simp only [polygonVertex_upper]
    exact (wall _ _ 1 ⟨((h.centre_ne_end (.inr e)).1).symm, ((h'.centre_ne_end (.inr e)).1).symm⟩
      ⟨((h.centre_ne_end (.inr e)).2).symm, ((h'.centre_ne_end (.inr e)).2).symm⟩
      (by norm_num) j k).symm
  · simp only [polygonVertex_membrane]
    fin_cases k
    · exact (fix _ fun _ => corner j).symm
    · exact (fix _ fun _ => corner (j + 1)).symm
    · exact (Equiv.swap_apply_left _ _).symm

/-- **A step round a convex polygon has the colour matrix of the step round its cycle**, if circles
along the cycle have exits. -/
theorem colourMatrix_polygonStep (h : IsPolygonStep Γ Γ' m P C) (h' : IsCycleStep Γ Γ' m P left)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (ex : HasExits Γ Γ' P) :
    SlabFoam.colourMatrix N (FoamBetween.polygonStep h D).toSlab =
      SlabFoam.colourMatrix N (h'.slab D) := by
  classical
  set U := FoamBetween.polygonStep h D
  set V := h'.slab D
  let Rel : Colouring N U.toFoam → Colouring N V.toFoam → Prop := fun y c =>
    V.bottomPigments c = U.bottomPigments y ∧ V.topPigments c = U.topPigments y ∧
      c.1 h'.membraneFacet = y.1 h.membraneFacet
  have forth : ∀ y, ∃ c, Rel y c := fun y => by
    obtain ⟨c, hb, ht, hS⟩ := h'.exists_colouring D (U.isColouring_bottomPigments y)
      (U.isColouring_topPigments y) (h.card_membrane y) (h.isPigmentStep D y)
    exact ⟨c, hb, ht, hS⟩
  have back : ∀ c, ∃ y, Rel y c := fun c => by
    obtain ⟨y, hb, ht, hS⟩ := h.exists_colouring D (V.isColouring_bottomPigments c)
      (V.isColouring_topPigments c) (h'.card_membrane c) (h'.isPigmentStep D c)
    exact ⟨y, hb.symm, ht.symm, hS.symm⟩
  choose f hf using forth
  choose g hg using back
  have hgf : ∀ y, g (f y) = y := fun y =>
    h.colouring_ext D ((hg _).1.symm.trans (hf y).1) ((hg _).2.1.symm.trans (hf y).2.1)
  have hfg : ∀ c, f (g c) = c := fun c =>
    h'.colouring_ext D ((hf _).1.trans (hg c).1.symm) ((hf _).2.1.trans (hg c).2.1.symm)
  have same : ∀ y t, (f y).pigments t = y.pigments t := fun y t => by
    obtain ⟨e₀, e₁, e₂⟩ := hf y
    refine (congrFun (h'.pigments_eq D (f y)) t).trans ?_
    rw [e₀, e₁, e₂]
    exact (congrFun (h.pigments_eq D y) t).symm
  have euler : ∀ A, eulerChar V.vertex A = eulerChar U.vertex A := fun A => by
    show eulerChar (polygonVertex Γ Γ' P h'.centre) A = eulerChar (polygonVertex Γ Γ' P C) A
    rw [polygonVertex_swap h.toFlowStep h'.flowStep]
    exact eulerChar_rename _ (Equiv.injective _) A
  refine SlabFoam.colourMatrix_eq_of_arcs (S := U.toSlab) (S' := V) ⟨f, g, hgf, hfg⟩
    (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun y i => ?_) (fun y i j => ?_) id id
    (fun _ _ => rfl) (fun _ _ => rfl) fun y i j => ?_
  · rw [SlabFoam.bottomPigments_toSlab]; exact (hf y).1
  · rw [SlabFoam.topPigments_toSlab]; exact (hf y).2.1
  · refine (h'.numerator_slab D (f y)).trans ?_
    refine Eq.trans ?_ (h.numerator_polygonStep D y).symm
    exact rename_orderEmbOfFin_congr (hf y).2.2 _ _ _
  · refine (euler _).trans ?_
    congr 1
    unfold Colouring.monochrome
    ext t
    refine (@Finset.mem_filter _ _ (_) _ _).trans ((and_iff_right (Finset.mem_univ _)).trans ?_)
    refine Iff.trans ?_ ((@Finset.mem_filter _ _ (_) _ _).trans
      (and_iff_right (Finset.mem_univ _))).symm
    show i ∈ (f y).pigments t ↔ _
    rw [same]
  · refine (euler _).trans ?_
    congr 1
    unfold Colouring.bichrome
    ext t
    refine (@Finset.mem_filter _ _ (_) _ _).trans ((and_iff_right (Finset.mem_univ _)).trans ?_)
    refine Iff.trans ?_ ((@Finset.mem_filter _ _ (_) _ _).trans
      (and_iff_right (Finset.mem_univ _))).symm
    show ¬(i ∈ (f y).pigments t ↔ j ∈ (f y).pigments t) ↔ _
    rw [same]
  · have hc : ∀ t, (f y).pigments t = polygonPigments (U.bottomPigments y) (U.topPigments y)
        (y.1 h.membraneFacet) n t := fun t => by
      exact (same y t).trans (congrFun (h.pigments_eq D y) t)
    refine ⟨_, _, SlabFoam.hasArcs_cycleStep (W := U.toSlab) (Equiv.refl _) (fun _ => rfl)
        h.toFlowStep.isFanTriangulation y (congrFun (h.pigments_eq D y)) i j,
      SlabFoam.hasArcs_cycleStep (W := V) (Equiv.refl _) (fun _ => rfl)
        h'.flowStep.isFanTriangulation (f y) hc i j, ?_⟩
    exact isArcExchange_stepArc h'.injective h'.three_le (U.isColouring_bottomPigments y)
      (U.isColouring_topPigments y) (h.isPigmentStep D y) ex i j

/-- **The map of a step round a convex polygon is that of the step round its cycle.** -/
theorem foamMap_polygonStep (h : IsPolygonStep Γ Γ' m P C) (h' : IsCycleStep Γ Γ' m P left)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (ex : HasExits Γ Γ' P)
    (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') :
    StateSpace.foamMap N ℤ (FoamBetween.polygonStep h D) = (h'.slab D).map hΓ hΓ' := by
  rw [← SlabFoam.map_toSlab hΓ hΓ']
  exact SlabFoam.map_congr _ _ fun γ γ' _ _ => by rw [colourMatrix_polygonStep h h' D ex]

end FoamCat

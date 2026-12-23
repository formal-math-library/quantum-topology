import Canon.Lemmas.InfinityCat.MarkedCellExtension
import Canon.Lemmas.InfinityCat.MarkedCylinder

/-!
# Extension over the skeleta of the base of a cylinder

CoCartesian sections extend from the end `1` of a mapping cylinder over the part lying over a
skeleton of the base once they extend over the cylinders of the simplices of the base: the cells
of one dimension are attached at once, each being carried forward along its characteristic map.

## Main results

* `InfinityCat.MappingFamily.extends_part_range`.
* `InfinityCat.MappingFamily.extends_part_skeleton`.
* `InfinityCat.MappingFamily.extends_top_skeleton`, `InfinityCat.MappingFamily.extends_top`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MappingFamily

section Cells

variable {K : SSet.{u}} {N : ℕ}

/-- The preimage of the skeleton under a nondegenerate simplex is the boundary. -/
theorem skeleton_preimage_nonDegenerate (x : K.nonDegenerate N) :
    (K.skeleton N).preimage (yonedaEquiv.symm x.1) = ∂Δ[N] := by
  rw [stdSimplex.eq_boundary_iff]
  refine ⟨?_, fun h => ?_⟩
  · rw [Subcomplex.le_iff_contains_nonDegenerate]
    rintro n ⟨y, hy₁⟩ hy₂
    have : n < N := dim_lt_of_nonDegenerate (X := (∂Δ[N] : SSet.{u}))
      ⟨⟨y, hy₂⟩, (Subcomplex.mem_nonDegenerate_iff _ _).2 hy₁⟩ N
    exact K.mem_skeleton _ this
  · have hx : x.1 ∈ (K.skeleton N).obj _ := by
      have h' := h.ge (op ⦋N⦌)
        (Set.mem_univ (stdSimplex.objEquiv.symm (𝟙 ⦋N⦌) : (Δ[N] : SSet.{u}) _⦋N⦌))
      exact (congrArg (· ∈ (K.skeleton N).obj _) (yonedaEquiv_symm_app_id x.1)).mp h'
    exact Nat.lt_irrefl N ((K.mem_skeleton_obj_iff_of_nonDegenerate x N).1 hx)

/-- A simplex of a cell lies in the skeleton exactly when it lies in the boundary. -/
theorem app_mem_skeleton_iff (x : K.nonDegenerate N) {Δ : SimplexCategoryᵒᵖ}
    (s : (Δ[N] : SSet.{u}).obj Δ) :
    (yonedaEquiv.symm x.1).app Δ s ∈ (K.skeleton N).obj Δ ↔
      s ∈ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).obj Δ := by
  rw [← skeleton_preimage_nonDegenerate x]
  rfl

/-- Outside their boundaries the cells of one dimension are disjoint and embedded. -/
theorem eq_of_app_eq (x x' : K.nonDegenerate N) {Δ : SimplexCategoryᵒᵖ}
    (s s' : (Δ[N] : SSet.{u}).obj Δ)
    (h : (yonedaEquiv.symm x.1).app Δ s = (yonedaEquiv.symm x'.1).app Δ s')
    (hs : s ∉ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).obj Δ) : x = x' ∧ s = s' := by
  induction Δ using Opposite.rec with | _ n
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  obtain ⟨f', rfl⟩ := stdSimplex.objEquiv.symm.surjective s'
  have : Epi f := SimplexCategory.epi_iff_surjective.2 (not_not.1 hs)
  have hy : K.map f.op x.1 = K.map f'.op x'.1 := h
  exact ⟨K.unique_nonDegenerate_simplex _ f x rfl f' x' hy,
    congrArg _ (K.unique_nonDegenerate_map _ f x rfl f' x' hy)⟩

end Cells

variable {X S W B : SSet.{u}} {p : X ⟶ S} (r : W ⟶ B) (h : W ⊗ Δ[1] ⟶ S) (v : B ⟶ S)
  (hv : ι₀ ≫ h = r ≫ v)

/-- Extension is carried forward along a map of bases that is injective outside the preimage of
the part already covered. -/
theorem extends_part_range {K K' : SSet.{u}} (y : K ⟶ B) (g : K' ⟶ K) (E : K.Subcomplex)
    (hg : ∀ (Δ : SimplexCategoryᵒᵖ) (s s' : K'.obj Δ),
      s ∉ (E.preimage g).obj Δ → g.app Δ s = g.app Δ s' → s = s')
    (hK' : MarkedPair.Extends p (desc r (g ≫ y) h v hv)
      (top r (g ≫ y) ⊔ part r (g ≫ y) (E.preimage g)) ⊤) :
    MarkedPair.Extends p (desc r y h v hv) (top r y ⊔ part r y E)
      (top r y ⊔ part r y E ⊔ part r y (Subcomplex.range g)) := by
  refine MarkedPair.Extends.image (cylinderMap r y g)
    (P' := top r (g ≫ y) ⊔ part r (g ≫ y) (E.preimage g)) (Q' := ⊤) ?_ (fun Δ c hc => ?_) ?_
    (fun Δ a b _ _ hab ha => ?_) ?_
  · rw [sup_right_comm, ← top_sup_image r y g, sup_right_comm]
  · rcases (hc.2 : (cylinderMap r y g).app Δ c ∈ (top r y ⊔ part r y E).obj Δ) with hc | hc
    · rcases eq_inl_or_eq_inr c with ⟨w, rfl⟩ | ⟨k, rfl⟩
      · rw [cylinderMap_app_inl] at hc
        exact Or.inl ((inl_mem_top w).2 (inl_mem_top (r := r) (y := y) _ |>.1 hc))
      · rw [cylinderMap_app_inr] at hc
        exact absurd hc (inr_notMem_top _)
    · refine Or.inr ?_
      rw [← part_preimage r y g]
      exact hc
  · refine sup_le (fun Δ c hc => Or.inl (top_le_preimage r y g _ hc)) ?_
    rw [← part_preimage r y g]
    exact fun Δ c hc => Or.inr hc
  · -- outside the covered part the map of cylinders is injective
    have hnorm : ∀ c : (cylinder r (g ≫ y)).obj Δ, (∃ k, (inr r (g ≫ y)).app Δ k = c) ∨
        ∃ w, w.2 ≠ endSimplex Δ 0 ∧ (inl r (g ≫ y)).app Δ w = c := fun c => by
      rcases eq_inl_or_eq_inr c with ⟨w, rfl⟩ | hk
      · by_cases hw : w.2 = endSimplex Δ 0
        · exact Or.inl ⟨_, ((inl_eq_inr_iff w _).2 ⟨hw, rfl⟩).symm⟩
        · exact Or.inr ⟨w, hw, rfl⟩
      · exact Or.inl hk
    rcases hnorm a with ⟨k, rfl⟩ | ⟨w, hw, rfl⟩ <;>
      rcases hnorm b with ⟨k', rfl⟩ | ⟨w', hw', rfl⟩
    · rw [cylinderMap_app_inr, cylinderMap_app_inr] at hab
      have hk : k ∉ (E.preimage g).obj Δ := fun hk => ha (Or.inr ((inr_mem_part k).2 hk))
      rw [hg Δ k k' hk (inr_injective Δ hab)]
    · rw [cylinderMap_app_inr, cylinderMap_app_inl] at hab
      exact absurd ((inl_eq_inr_iff _ _).1 hab.symm).1 hw'
    · rw [cylinderMap_app_inr, cylinderMap_app_inl] at hab
      exact absurd ((inl_eq_inr_iff _ _).1 hab).1 hw
    · rw [cylinderMap_app_inl, cylinderMap_app_inl] at hab
      obtain ⟨⟨⟨w₁, s⟩, hws⟩, i⟩ := w
      obtain ⟨⟨⟨w₁', s'⟩, hws'⟩, i'⟩ := w'
      have h' := eq_of_inl_eq hab hw
      have hsE : s ∉ (E.preimage g).obj Δ := fun hsE => ha (Or.inr ((inl_mem_part _).2 hsE))
      obtain rfl : s = s' := hg Δ s s' hsE (congrArg (fun z => z.1.1.2) h')
      obtain rfl : w₁ = w₁' := congrArg (fun z => z.1.1.1) h'
      obtain rfl : i = i' := congrArg (fun z => z.2) h'
      rfl
  · rw [cylinderMap_desc]
    exact hK'

/-- If coCartesian sections extend over the cylinders of all `N`-simplices of the base relative
to their boundaries, they extend over the cells of dimension `N` of any base. -/
theorem extends_part_skeleton (N : ℕ)
    (hN : ∀ z : Δ[N] ⟶ B, MarkedPair.Extends p (desc r z h v hv)
      (top r z ⊔ part r z ∂Δ[N]) ⊤)
    {K : SSet.{u}} (y : K ⟶ B) :
    MarkedPair.Extends p (desc r y h v hv) (top r y ⊔ part r y (K.skeleton N))
      (top r y ⊔ part r y (K.skeleton (N + 1))) := by
  have heq : top r y ⊔ part r y (K.skeleton (N + 1)) =
      (top r y ⊔ part r y (K.skeleton N)) ⊔
        ⨆ x : K.nonDegenerate N, part r y (Subcomplex.range (yonedaEquiv.symm x.1)) := by
    rw [skeleton_succ, part_sup, part_iSup, sup_assoc]
    simp_rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  rw [heq]
  refine MarkedPair.Extends.sup_iSup (fun x => ?_) fun x x' hne Δ c hc => ?_
  · refine extends_part_range r h v hv y _ _ (fun Δ s s' hs hss => ?_) ?_
    · rw [skeleton_preimage_nonDegenerate] at hs
      exact (eq_of_app_eq x x s s' hss hs).2
    · rw [skeleton_preimage_nonDegenerate]
      exact hN _
  · -- two cells meet in the skeleton
    have hkey : ∀ k, k ∈ (Subcomplex.range (yonedaEquiv.symm x.1)).obj Δ →
        k ∈ (Subcomplex.range (yonedaEquiv.symm x'.1)).obj Δ → k ∈ (K.skeleton N).obj Δ := by
      rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
      refine (app_mem_skeleton_iff x s).2 ?_
      by_contra hs
      exact hne (eq_of_app_eq x x' s s' hs'.symm hs).1
    rcases eq_inl_or_eq_inr c with ⟨w, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inr ((inl_mem_part w).2
        (hkey _ ((inl_mem_part w).1 hc.1) ((inl_mem_part w).1 hc.2)))
    · exact Or.inr ((inr_mem_part k).2
        (hkey _ ((inr_mem_part k).1 hc.1) ((inr_mem_part k).1 hc.2)))

/-- If coCartesian sections extend over the cylinders of all simplices of dimension less than `N`
relative to their boundaries, they extend from the end `1` over the skeleton of dimension less
than `N` of any base. -/
theorem extends_top_skeleton {N : ℕ}
    (hN : ∀ m < N, ∀ z : Δ[m] ⟶ B, MarkedPair.Extends p (desc r z h v hv)
      (top r z ⊔ part r z ∂Δ[m]) ⊤)
    {K : SSet.{u}} (y : K ⟶ B) :
    MarkedPair.Extends p (desc r y h v hv) (top r y) (top r y ⊔ part r y (K.skeleton N)) := by
  induction N with
  | zero =>
    rw [skeleton_zero, part_bot, sup_bot_eq]
    exact MarkedPair.Extends.refl _
  | succ N ih =>
    exact (ih fun m hm => hN m (Nat.lt_succ_of_lt hm)).trans
      (extends_part_skeleton r h v hv N (hN N (Nat.lt_succ_self N)) y)

/-- If coCartesian sections extend over the cylinders of all simplices relative to their
boundaries, they extend from the end `1` over the cylinder of any base. -/
theorem extends_top
    (hN : ∀ (m : ℕ) (z : Δ[m] ⟶ B), MarkedPair.Extends p (desc r z h v hv)
      (top r z ⊔ part r z ∂Δ[m]) ⊤)
    {K : SSet.{u}} (y : K ⟶ B) :
    MarkedPair.Extends p (desc r y h v hv) (top r y) ⊤ := by
  have hiSup : (⨆ N, top r y ⊔ part r y (K.skeleton N)) = ⊤ := by
    rw [← sup_iSup, ← part_iSup, iSup_skeleton, top_sup_part_top]
  have h' := MarkedPair.Extends.iSup_nat
    (Q := fun N => top r y ⊔ part r y (K.skeleton N))
    fun N => extends_part_skeleton r h v hv N (hN N) y
  rw [hiSup, skeleton_zero, part_bot, sup_bot_eq] at h'
  exact h'

end InfinityCat.MappingFamily

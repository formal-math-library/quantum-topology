/-
Collapsing a cell that is attached along an arc.
-/
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.TietzeExtension

/-!
# Collapsing a cell along an arc

* `FurtherTheorems.GraphLikeBasis.isDeformationRetract_arc`: a cell retracts by deformation onto every
  arc in it.
* `FurtherTheorems.GraphLikeBasis.isDeformationRetract_of_union_arc`: a space that retracts by
  deformation onto a closed set with a cell attached along an arc retracts onto the closed set.
-/

open Set Topology

namespace FurtherTheorems.GraphLikeBasis

variable {X E : Type*} [TopologicalSpace X]

/-- A space homeomorphic to a convex set retracts by deformation onto every arc in it. -/
theorem isDeformationRetract_arc [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : Convex ℝ K) (φ : X ≃ₜ K) {γ : ℝ → X} (hγ : ContinuousOn γ (Icc (-1) 1))
    (hi : InjOn γ (Icc (-1) 1)) : IsDeformationRetract (γ '' Icc (-1) 1) := by
  have : T4Space X := φ.symm.t4Space
  have hc : IsClosed (γ '' Icc (-1) 1) := (isCompact_Icc.image_of_continuousOn hγ).isClosed
  let e : Icc (-1 : ℝ) 1 ≃ₜ γ '' Icc (-1) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn γ _ hi)
      ((continuousOn_iff_continuous_domRestrict.1 hγ).subtype_mk _)
  obtain ⟨g, hg, he⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    (⟨fun x => (e.symm x : ℝ), by fun_prop⟩ : C(γ '' Icc (-1) 1, ℝ)) (t := Icc (-1) 1)
    (fun x => (e.symm x).2) ⟨0, by norm_num⟩ hc
  let r : C(X, X) := ⟨fun x => γ (g x), hγ.comp_continuous g.continuous hg⟩
  have hr : ∀ x ∈ γ '' Icc (-1) 1, r x = x := fun x hx => by
    have h1 : g x = e.symm ⟨x, hx⟩ := DFunLike.congr_fun he ⟨x, hx⟩
    exact (congrArg γ h1).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
  refine ⟨r, fun x => ⟨_, hg x, rfl⟩, ⟨
    { toFun := fun p => φ.symm ⟨(1 - (p.1 : ℝ)) • (φ p.2 : E) + (p.1 : ℝ) • (φ (r p.2) : E),
        hK (φ _).2 (φ _).2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := fun t x hx => by simp [hr x hx, ← add_smul] }⟩⟩

/-- A space that retracts by deformation onto the union of two closed sets, of which one retracts
by deformation onto its intersection with the other, retracts by deformation onto the other. -/
theorem isDeformationRetract_of_union {A D : Set X} (hA : IsClosed A) (hD : IsClosed D)
    (h : IsDeformationRetract (A ∪ D)) (h' : IsDeformationRetract (Subtype.val ⁻¹' A : Set D)) :
    IsDeformationRetract A := by
  classical
  obtain ⟨r, hr, ⟨H⟩⟩ := h
  obtain ⟨s, hs, ⟨K⟩⟩ := h'
  let f : unitInterval × X → X := fun p =>
    if hp : r p.2 ∈ D then (K (p.1, ⟨r p.2, hp⟩) : D) else r p.2
  have hfD : ∀ t x (hx : r x ∈ D), f (t, x) = (K (t, ⟨r x, hx⟩) : D) := fun t x hx => dif_pos hx
  have hfA : ∀ t x, r x ∈ A → f (t, x) = r x := fun t x hx => by
    by_cases hx' : r x ∈ D
    · rw [hfD t x hx']
      exact congrArg Subtype.val (K.eq_fst t (show (⟨r x, hx'⟩ : D) ∈ Subtype.val ⁻¹' A from hx))
    · exact dif_neg hx'
  have hf : Continuous f := by
    have hcl : ∀ {B : Set X}, IsClosed B → IsClosed {p : unitInterval × X | r p.2 ∈ B} :=
      fun hB => hB.preimage (by fun_prop)
    have huniv : {p : unitInterval × X | r p.2 ∈ A} ∪ {p | r p.2 ∈ D} = univ :=
      eq_univ_of_forall fun p => hr p.2
    rw [← continuousOn_univ, ← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl hA) (hcl hD)
    · exact ((r.continuous.comp continuous_snd).continuousOn).congr fun p hp => hfA _ _ hp
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun p : {p : unitInterval × X | r p.2 ∈ D} =>
          ((K (p.1.1, ⟨r p.1.2, p.2⟩) : D) : X) := by fun_prop
      exact this.congr fun p => (hfD _ _ p.2).symm
  have hfix : ∀ x ∈ A, r x = x := fun x hx => (H.fst_eq_snd (Or.inl hx)).symm
  have H' : (ContinuousMap.id X).HomotopyRel r A :=
    { toHomotopy := H.toHomotopy
      prop' := fun t x hx => H.prop t x (Or.inl hx) }
  have K' : r.HomotopyRel ⟨fun x => f (1, x), by fun_prop⟩ A :=
    { toFun := f
      continuous_toFun := hf
      map_zero_left := fun x => by
        by_cases hx : r x ∈ D
        · rw [hfD _ _ hx]
          exact congrArg Subtype.val (K.apply_zero ⟨r x, hx⟩)
        · exact dif_neg hx
      map_one_left := fun x => rfl
      prop' := fun t x hx => hfA t x (by rwa [hfix x hx]) }
  refine ⟨_, fun x => ?_, ⟨H'.trans K'⟩⟩
  show f (1, x) ∈ A
  by_cases hx : r x ∈ D
  · rw [hfD _ _ hx, K.apply_one]
    exact hs _
  · rw [show f (1, x) = r x from dif_neg hx]
    exact (hr x).resolve_right hx

/-- **Collapse of a cell.**  If a space retracts by deformation onto a closed set with a cell
attached along an arc, it retracts by deformation onto the closed set. -/
theorem isDeformationRetract_of_union_arc [NormedAddCommGroup E] [NormedSpace ℝ E] {A D : Set X}
    {K : Set E} (hA : IsClosed A) (hD : IsClosed D) (h : IsDeformationRetract (A ∪ D))
    (hK : Convex ℝ K) (φ : D ≃ₜ K) {γ : ℝ → X} (hγ : ContinuousOn γ (Icc (-1) 1))
    (hi : InjOn γ (Icc (-1) 1)) (hAD : A ∩ D = γ '' Icc (-1) 1) : IsDeformationRetract A := by
  have hmem : ∀ s ∈ Icc (-1 : ℝ) 1, γ s ∈ A ∩ D := fun s hs => hAD ▸ mem_image_of_mem γ hs
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  let γ' : ℝ → D := fun s => ⟨γ (projIcc (-1) 1 h1 s), (hmem _ (projIcc (-1) 1 h1 s).2).2⟩
  have hγ' : ∀ s ∈ Icc (-1 : ℝ) 1, (γ' s : X) = γ s := fun s hs => by
    simp [γ', projIcc_of_mem h1 hs]
  have hr := isDeformationRetract_arc hK φ (γ := γ')
    ((hγ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc (-1) 1 h1 s).2).subtype_mk _).continuousOn fun s hs s' hs' hss =>
      hi hs hs' (by rw [← hγ' s hs, ← hγ' s' hs', hss])
  refine isDeformationRetract_of_union hA hD h ?_
  convert hr
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := hAD.subset ⟨hx, x.2⟩
    exact ⟨s, hs, Subtype.ext ((hγ' s hs).trans hsx)⟩
  · rintro ⟨s, hs, rfl⟩
    rw [mem_preimage, hγ' s hs]
    exact (hmem s hs).1

end FurtherTheorems.GraphLikeBasis

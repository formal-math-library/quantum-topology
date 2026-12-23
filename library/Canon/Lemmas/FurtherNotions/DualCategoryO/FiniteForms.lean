/-
Linear forms that vanish on all but finitely many summands of a vector space.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Evaluation

/-!
# Finite linear forms

Let a vector space `V` be the direct sum of subspaces `p i` and `φ` an injective map from a vector
space `D` onto the linear forms on `V` that vanish on all but finitely many `p i`.  If `r i` is the
space of the `u` with `φ u` zero on the other summands, then `D` is the sum of the `r i` and `r i`
is the dual of `p i`.

## Main statements

* `FurtherNotions.FiniteForms.iSup_eq_top`.
* `FurtherNotions.FiniteForms.restrict_bijective`.
-/

open Module QuantumGroup.QuantumAffine GarsideBaxter.Transfer

namespace FurtherNotions.FiniteForms

variable {ι V D : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
  {p : ι → Submodule ℂ V} {r : ι → Submodule ℂ D} {φ : D →ₗ[ℂ] Dual ℂ V}

/-- Linear maps that agree on the summands are equal. -/
theorem ext_of_iSup {M : Type*} [AddCommGroup M] [Module ℂ M] (htop : ⨆ i, p i = ⊤)
    {f g : V →ₗ[ℂ] M} (h : ∀ i, ∀ v ∈ p i, f v = g v) : f = g := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ i, p i := htop ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem i v hv => exact h i v hv
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

variable (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) (hφ : Function.Injective φ)
  (hrange : ∀ l : Dual ℂ V, l ∈ LinearMap.range φ ↔ {i | ∃ v ∈ p i, l v ≠ 0}.Finite)
  (hr : ∀ i u, u ∈ r i ↔ ∀ j ≠ i, ∀ v ∈ p j, φ u v = 0)

include hind htop hrange hr

/-- Every form on a summand is the restriction of one that vanishes on the others. -/
theorem exists_mem_of_dual (i : ι) (l : Dual ℂ (p i)) :
    ∃ u ∈ r i, φ u = l ∘ₗ componentProjection p i := by
  have h0 : ∀ j ≠ i, ∀ v ∈ p j, (l ∘ₗ componentProjection p i) v = 0 := fun j hj v hv => by
    rw [LinearMap.comp_apply, componentProjection_apply_of_ne hind htop hj hv, map_zero]
  obtain ⟨u, hu⟩ := (hrange (l ∘ₗ componentProjection p i)).2
    ((Set.finite_singleton i).subset fun j ⟨v, hv, hne⟩ => by_contra fun hj => hne (h0 j hj v hv))
  exact ⟨u, (hr i u).2 (hu ▸ h0), hu⟩

/-- Elements of `V` are separated by `D`. -/
theorem flip_injective : Function.Injective φ.flip := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hz : ∀ i, componentProjection p i v = 0 := fun i => by
    by_contra h
    obtain ⟨l, hl⟩ := Projective.exists_dual_ne_zero ℂ h
    obtain ⟨u, -, hu⟩ := exists_mem_of_dual hind htop hrange hr i l
    exact hl ((LinearMap.congr_fun hu v).symm.trans (LinearMap.congr_fun hv u))
  have hv' : v ∈ ⨆ i, p i := htop ▸ Submodule.mem_top
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp p v).1 hv'
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := hz i
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem i hi fun j _ hj =>
    componentProjection_apply_of_ne hind htop hj (hg j)] at h
  simpa [h] using (componentProjection_apply_of_mem hind htop (hg i)).symm

include hφ

/-- The summand `r i` is the dual of `p i`. -/
theorem restrict_bijective (i : ι) :
    Function.Bijective fun u : r i => (φ u).domRestrict (p i) := by
  refine ⟨fun u w h => Subtype.ext (hφ (ext_of_iSup htop fun j v hv => ?_)), fun l => ?_⟩
  · obtain rfl | hj := eq_or_ne j i
    · exact LinearMap.congr_fun h ⟨v, hv⟩
    · rw [(hr i u).1 u.2 j hj v hv, (hr i w).1 w.2 j hj v hv]
  · obtain ⟨u, hu, h⟩ := exists_mem_of_dual hind htop hrange hr i l
    refine ⟨⟨u, hu⟩, LinearMap.ext fun v => ?_⟩
    rw [LinearMap.domRestrict_apply, h, LinearMap.comp_apply]
    exact congrArg l (Subtype.ext (componentProjection_apply_of_mem hind htop v.2))

/-- The whole space is the sum of the `r i`. -/
theorem iSup_eq_top : ⨆ i, r i = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  have hfin := (hrange (φ u)).1 ⟨u, rfl⟩
  choose g hg hgφ using fun i =>
    exists_mem_of_dual hind htop hrange hr i ((φ u).domRestrict (p i))
  have hu : u = ∑ i ∈ hfin.toFinset, g i := by
    refine hφ (ext_of_iSup htop fun j v hv => ?_)
    rw [map_sum, LinearMap.sum_apply]
    have hne : ∀ i, i ≠ j → φ (g i) v = 0 := fun i hi => (hr i _).1 (hg i) j hi.symm v hv
    have hj : φ (g j) v = φ u v := by
      rw [hgφ, LinearMap.comp_apply, LinearMap.domRestrict_apply,
        componentProjection_apply_of_mem hind htop hv]
    by_cases hmem : j ∈ hfin.toFinset
    · rw [Finset.sum_eq_single_of_mem j hmem fun i _ hi => hne i hi, hj]
    · have h0 : φ u v = 0 := by
        by_contra h0
        exact hmem (hfin.mem_toFinset.2 ⟨v, hv, h0⟩)
      rw [h0, Finset.sum_eq_zero fun i hi => hne i fun h => hmem (h ▸ hi)]
  rw [hu]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hg i)

variable [∀ i, Module.Finite ℂ (p i)]

/-- If the summands are finite-dimensional, `V` consists of the forms on `D` that vanish on all but
finitely many `r i`. -/
theorem mem_range_flip_iff (m : Dual ℂ D) :
    m ∈ LinearMap.range φ.flip ↔ {i | ∃ u ∈ r i, m u ≠ 0}.Finite := by
  constructor
  · rintro ⟨v, rfl⟩
    have hv' : v ∈ ⨆ i, p i := htop ▸ Submodule.mem_top
    obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp p v).1 hv'
    refine g.support.finite_toSet.subset fun i ⟨u, hu, hne⟩ => by_contra fun hi => hne ?_
    rw [LinearMap.flip_apply, Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun j hj => (hr i u).1 hu j (fun h => hi (h ▸ hj)) _ (hg j)
  · intro hfin
    have hex : ∀ i, ∃ v ∈ p i, ∀ u ∈ r i, φ u v = m u := fun i => by
      let e : r i ≃ₗ[ℂ] Dual ℂ (p i) := LinearEquiv.ofBijective
        ((LinearMap.domRestrict' (p i)).comp (φ.domRestrict (r i)))
        (restrict_bijective hind htop hφ hrange hr i)
      obtain ⟨v, hv⟩ :=
        (evalEquiv ℂ (p i)).surjective ((m.domRestrict (r i)).comp e.symm.toLinearMap)
      refine ⟨v, v.2, fun u hu => ?_⟩
      have h := LinearMap.congr_fun hv (e ⟨u, hu⟩)
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at h
      exact h
    choose g hg hgm using hex
    refine ⟨∑ i ∈ hfin.toFinset, g i, ext_of_iSup
      (iSup_eq_top hind htop hφ hrange hr) fun j u hu => ?_⟩
    have hne : ∀ i, i ≠ j → φ u (g i) = 0 := fun i hi => (hr j u).1 hu i hi _ (hg i)
    rw [LinearMap.flip_apply, map_sum]
    by_cases hmem : j ∈ hfin.toFinset
    · rw [Finset.sum_eq_single_of_mem j hmem fun i _ hi => hne i hi, hgm j u hu]
    · have h0 : m u = 0 := by
        by_contra h0
        exact hmem (hfin.mem_toFinset.2 ⟨u, hu, h0⟩)
      rw [h0, Finset.sum_eq_zero fun i hi => hne i fun h => hmem (h ▸ hi)]

end FurtherNotions.FiniteForms

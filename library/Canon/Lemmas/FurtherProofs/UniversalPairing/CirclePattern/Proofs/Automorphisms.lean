/-
Automorphisms of a finite extension of a hyperbolic group are induced by isometries.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.Subcover
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Canon.Manifold3.Hyperbolisation.Proofs.Descent

/-!
# Automorphisms of a group that acts on hyperbolic space with finite covolume

Let `E` act on hyperbolic space so that a subgroup `H` of finite index is the group of a complete
structure of finite volume.  An automorphism of `E` need not keep `H`, but it maps a smaller normal
subgroup of finite index into `H`.  Finite covolume passes to subgroups of finite index, so
Mostow–Prasad rigidity applies to the two embeddings of that subgroup, and since only the identity
commutes with a group of finite covolume, the isometry found works for all of `E`.

## Main results

* `Canon.CirclePattern.volume_restrict_ne_top`: subgroups of finite index have finite covolume.
* `Canon.CirclePattern.exists_conj_of_range_le`: two embeddings as subgroups of finite index.
* `Canon.CirclePattern.exists_conj_of_mulAut`: automorphisms of the extension.
-/

noncomputable section

open MeasureTheory Set Topology Hyperbolic Hyperbolic.CompleteStructure

namespace Canon.CirclePattern

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
  {Δ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **Finite covolume** passes to subgroups of finite index. -/
theorem volume_restrict_ne_top (hS : S.volume ≠ ⊤) (hle : Δ ≤ S.Γ) [Δ.IsFiniteRelIndex S.Γ] :
    (S.restrict hle).volume ≠ ⊤ := by
  have := S.countable_gamma
  have : Countable Δ := (S.restrict hle).countable_gamma
  have hm : ∀ Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      MeasurableConstSMul Γ UpperHalfSpace := fun Γ => ⟨fun g => g.1.continuous.measurable⟩
  have hi : ∀ Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      SMulInvariantMeasure Γ UpperHalfSpace (volume : Measure UpperHalfSpace) := fun Γ =>
    ⟨fun g _ hs => (UpperHalfSpace.measurePreserving_isometryEquiv g.1).measure_preimage
      hs.nullMeasurableSet⟩
  have := hm S.Γ
  have := hm Δ
  have := hi S.Γ
  have := hi Δ
  have : ContinuousConstSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.continuous⟩
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) fun p => by
      obtain ⟨W, hW, hp, hd⟩ := S.exists_disjoint_ball p
      exact ⟨W, hW.mem_nhds hp, fun g hg => by_contra fun hne =>
        Set.not_disjoint_iff_nonempty_inter.2 hg (hd g g.2 fun h => hne (Subtype.ext h))⟩
  obtain ⟨F', hF'm, hF', hvol⟩ :=
    MulAction.exists_measurableSet_forall_existsUnique_smul_mem_subgroup
      (μ := (volume : Measure UpperHalfSpace)) (Δ.subgroupOf S.Γ) hFm hF
  have hFS : volume F ≤ S.volume := le_iSup₂_of_le F ⟨hFm, fun g hg hg1 => by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hgp
    exact hg1 (congrArg Subtype.val ((hF p).unique (y₁ := ⟨g, hg⟩) (y₂ := 1) hgp (by simpa)))⟩
    le_rfl
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Δ.subgroupOf S.Γ).index)
    (ne_top_of_le_ne_top hS hFS)) (iSup₂_le fun B hB => ?_)
  rw [← hvol]
  refine measure_le_of_forall_disjoint_of_covers (G := Δ) hB.1
    (fun g hg => hB.2 g g.2 fun h => hg (Subtype.ext h)) hF'm fun p => ?_
  obtain ⟨h, hh, -⟩ := hF' p
  exact ⟨⟨h.1.1, h.2⟩, hh⟩

/-- **Rigidity of subgroups.** Two embeddings of a group as subgroups of finite index in the group
of a complete structure of finite volume are conjugate by an isometry. -/
theorem exists_conj_of_range_le (hS : S.volume ≠ ⊤) {K : Type*} [Group K]
    {r r' : K →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hr : Function.Injective r)
    (hr' : Function.Injective r') (hle : r.range ≤ S.Γ) (hle' : r'.range ≤ S.Γ)
    [r.range.IsFiniteRelIndex S.Γ] [r'.range.IsFiniteRelIndex S.Γ] :
    ∃ T, ∀ k, r' k = T * r k * T⁻¹ := by
  obtain ⟨T, hT⟩ := VolumeConjecture.Expansion.SmallKnots.exists_conj_of_mulEquiv
    (S.restrict hle) (S.restrict hle') (volume_restrict_ne_top S hS hle)
    (volume_restrict_ne_top S hS hle')
    ((MonoidHom.ofInjective hr).symm.trans (MonoidHom.ofInjective hr'))
  refine ⟨T, fun k => ?_⟩
  exact (congrArg (fun g : K => (MonoidHom.ofInjective hr' g).1)
    ((MonoidHom.ofInjective hr).symm_apply_apply k)).symm.trans (hT (MonoidHom.ofInjective hr k))

variable {E : Type*} [Group E] {H : Subgroup E} [H.FiniteIndex]

/-- **Automorphisms are induced by isometries.** -/
theorem exists_conj_of_mulAut (hS : S.volume ≠ ⊤) (e : H ≃* S.Γ)
    {ρ : E →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hρ : ∀ h : H, ρ h = e h) (α : E ≃* E) :
    ∃ T, ∀ z, ρ (α z) = T * ρ z * T⁻¹ := by
  set K : Subgroup E := (H ⊓ H.comap α.toMonoidHom).normalCore
  have : (H.comap α.toMonoidHom).FiniteIndex :=
    ⟨(H.index_comap_of_surjective α.surjective).trans_ne Subgroup.FiniteIndex.index_ne_zero⟩
  have hK : ∀ k : K, (k : E) ∈ H ∧ α k ∈ H := fun k => Subgroup.normalCore_le _ k.2
  set r : K →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) := ρ.comp K.subtype
  set r' : K →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) := ρ.comp (α.toMonoidHom.comp K.subtype)
  have hinj : ∀ x ∈ H, ρ x = 1 → x = 1 := fun x hx h =>
    congrArg Subtype.val ((map_eq_one_iff e e.injective).1
      (Subtype.ext ((hρ ⟨x, hx⟩).symm.trans h) : e ⟨x, hx⟩ = 1))
  have hr : Function.Injective r := (injective_iff_map_eq_one r).2 fun k h =>
    Subtype.ext (hinj k (hK k).1 h)
  have hr' : Function.Injective r' := (injective_iff_map_eq_one r').2 fun k h =>
    Subtype.ext ((map_eq_one_iff α α.injective).1 (hinj _ (hK k).2 h))
  have hmem : ∀ x ∈ H, ρ x ∈ S.Γ := fun x hx => by rw [hρ ⟨x, hx⟩]; exact (e ⟨x, hx⟩).2
  have hle : r.range ≤ S.Γ := by rintro _ ⟨k, rfl⟩; exact hmem _ (hK k).1
  have hle' : r'.range ≤ S.Γ := by rintro _ ⟨k, rfl⟩; exact hmem _ (hK k).2
  have hΓ : S.Γ = H.map ρ := le_antisymm (fun γ hγ => by
    obtain ⟨h, hh⟩ := e.surjective ⟨γ, hγ⟩
    exact ⟨h, h.2, (hρ h).trans (congrArg Subtype.val hh)⟩) (Subgroup.map_le_iff_le_comap.2 hmem)
  have hfin : ∀ L : Subgroup E, L.FiniteIndex → (L.map ρ).IsFiniteRelIndex S.Γ := fun L _ => by
    have : (L ⊔ ρ.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
    refine ⟨?_⟩
    rw [hΓ, Subgroup.relIndex_map_map]
    exact Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero
  have : r.range.IsFiniteRelIndex S.Γ := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact hfin K inferInstance
  have : r'.range.IsFiniteRelIndex S.Γ := by
    rw [MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype]
    exact hfin _ ⟨(K.index_map_equiv α).trans_ne Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨T, hT⟩ := exists_conj_of_range_le S hS hr hr' hle hle'
  refine ⟨T, fun z => (inv_mul_eq_one.1 ((S.restrict hle').eq_one_of_forall_mul_comm
    (volume_restrict_ne_top S hS hle') ?_)).symm⟩
  rintro _ ⟨k, rfl⟩
  set l : K := ⟨z * k * z⁻¹, Subgroup.Normal.conj_mem inferInstance _ k.2 z⟩
  have hl : r l = ρ z * r k * (ρ z)⁻¹ := by simp [r, l]
  have hl' : r' l = ρ (α z) * r' k * (ρ (α z))⁻¹ := by simp [r', l]
  have h : ρ (α z) * r' k * (ρ (α z))⁻¹ = T * ρ z * T⁻¹ * r' k * (T * ρ z * T⁻¹)⁻¹ := by
    rw [← hl', hT, hl, hT k]
    simp [mul_assoc]
  rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 h]
  simp [mul_assoc]

end Canon.CirclePattern

end

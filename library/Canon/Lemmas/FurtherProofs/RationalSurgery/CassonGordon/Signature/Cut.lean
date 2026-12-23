/-
Weighted signatures of closed manifolds cut into invariant pieces.
-/
import Canon.Lemmas.CassonGordon.Signature.Weighted
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Have

/-!
# Cutting a closed manifold with a group action

Let a finite abelian group act on a closed oriented manifold, keeping the orientation.  Invariant
cuts split the weighted signature.  If the manifold is, off a set near which classes are pushed
into it, the union of the disjoint translates of an open `U₀`, the weighted signature is that of
the circulant form times the signature of `U₀`, so all weights see the same signature.  A
displaceable piece carries the zero form.

## Main results

* `AlgebraicTopology.classesIn_iUnion_of_pairwise_disjoint`.
* `AlgebraicTopology.Oriented.signatureOn_weighted_of_cut`: two invariant pieces.
* `AlgebraicTopology.Oriented.card_mul_signatureOn_weighted_of_translates`.
* `AlgebraicTopology.Oriented.signatureOn_classesIn_eq_zero_of_displaceable`.
-/

open Set Pointwise

noncomputable section

namespace FurtherProofs.RationalSurgery.MonoidAlgebra

open _root_.MonoidAlgebra

variable {G : Type*} [CommGroup G] [Fintype G]

/-- The circulant form of the weight `1` is the standard one. -/
theorem signatureOn_circulantForm_one :
    (circulantForm (1 : MonoidAlgebra ℚ G)).signatureOn ⊤ = Fintype.card G := by
  classical
  have hval : ∀ x y : G → ℚ, circulantForm (1 : MonoidAlgebra ℚ G) x y = ∑ g, x g * y g := by
    intro x y
    rw [circulantForm_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single g]
    · simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
    · intro h _ hne
      have : (1 : G) ≠ g⁻¹ * h := fun e => hne (by rw [eq_comm, inv_mul_eq_one] at e; exact e.symm)
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Ne.symm this]
    · exact fun h => absurd (Finset.mem_univ g) h
  rw [LinearMap.BilinForm.signatureOn_eq_sum_sign _ ⟨fun x y => by simp [hval, mul_comm]⟩
    (fun g => ⟨Pi.single g 1, Submodule.mem_top⟩)
    (fun i j hij => by simp [hval, Pi.single_apply, Ne.symm hij])
    (fun x => ⟨x.1, Subtype.ext (by
      rw [Submodule.coe_sum]
      simpa using (pi_eq_sum_univ' x.1).symm)⟩)]
  simp [hval, Pi.single_apply, Finset.card_univ]

end FurtherProofs.RationalSurgery.MonoidAlgebra

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {M : Type} [TopologicalSpace M] [T2Space M] {k : ℕ}

/-- The classes with compact support in two disjoint open sets. -/
theorem classesIn_union_of_disjoint {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) : classesIn (U ∪ V) k = classesIn U k ⊔ classesIn V k := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (classesIn_mono subset_union_left k) (classesIn_mono subset_union_right k))
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
  obtain ⟨φU, hφU, φV, hφV, hsum, hδ⟩ :=
    exists_add_coboundary_mem_compactSupportCochains_inter hU hV hφ
  have h0 : singularCoboundary ℚ M ℚ k φU = 0 := by
    obtain ⟨K, -, hK, hv⟩ := hδ
    rw [hdisj.inter_eq, subset_empty_iff] at hK
    rw [hK, compl_empty] at hv
    exact isVanishingOn_univ_iff.1 hv
  have h0' : singularCoboundary ℚ M ℚ k φV = 0 := by
    have h := (mem_compactSupportCocycles.1 hφ).2
    rwa [← hsum, map_add, h0, zero_add] at h
  refine Submodule.mem_sup.2 ⟨_, mk_mem_classesIn ⟨hφU, h0⟩, _, mk_mem_classesIn ⟨hφV, h0'⟩, ?_⟩
  exact (Submodule.Quotient.mk_add _).symm.trans
    (congrArg Submodule.Quotient.mk (Subtype.ext hsum))

omit [T2Space M] in
/-- Only the zero class has support in the empty set. -/
theorem classesIn_empty : classesIn (∅ : Set M) k = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
  obtain ⟨K, -, hK, hv⟩ := hφ.1
  rw [subset_empty_iff] at hK
  rw [hK, compl_empty] at hv
  rw [Submodule.mem_bot, cocycleClass_eq_zero_iff, isVanishingOn_univ_iff.1 hv]
  exact Submodule.zero_mem _

/-- The classes with compact support in finitely many disjoint open sets. -/
theorem classesIn_iUnion_of_pairwise_disjoint {ι : Type*} [Fintype ι] {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Function.onFun Disjoint U)) :
    classesIn (⋃ i, U i) k = ⨆ i, classesIn (U i) k := by
  classical
  suffices h : ∀ s : Finset ι, classesIn (⋃ i ∈ s, U i) k = ⨆ i ∈ s, classesIn (U i) k by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [classesIn_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, classesIn_union_of_disjoint (hU a)
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i)
      (disjoint_iUnion₂_right.2 fun i hi => hdisj fun e => ha (e ▸ hi)), ih,
      Finset.iSup_insert]

namespace Oriented

variable {G : Type} [CommGroup G] [Fintype G] [MulAction G M] [ContinuousConstSMul G M]
  [CompactSpace M] {n : ℕ} {O : singularChain M n → M → Prop} (hO : IsOrientation O)
  (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
  (hn : n ≠ 0) (hk : k + k = n) (he : Even k) {w : MonoidAlgebra ℚ G}
  (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w)

include hO hg hn hk he hu hw

omit [Fintype G] in
/-- An invariant subspace which contains its orthogonal carries the weighted signature. -/
theorem signatureOn_weighted_eq_top {A : Submodule ℚ (singularCohomologyB ℚ M ℚ k)}
    (hA : ∀ g, ∀ x ∈ A, cohomologyRep G M k g x ∈ A)
    (h : (selfPairing hO hk).orthogonal A ≤ A) :
    ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn A =
      ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn ⊤ := by
  have := finiteDimensional_middle hO hn hk
  have hρ := selfPairing_cohomologyRep hO hg hk
  refine LinearMap.BilinForm.signatureOn_eq_top
    (LinearMap.BilinForm.weighted_isSymm (selfPairing_isSymm hO hk he) hρ hw)
    (LinearMap.BilinForm.weighted_nondegenerate (selfPairing_isSymm hO hk he)
      (selfPairing_nondegenerate hO hn hk he) hρ hu hw) ?_
  rwa [LinearMap.BilinForm.orthogonal_weighted hρ hu hw hA]

omit [Fintype G] in
/-- **Two invariant pieces.**  If invariant disjoint open `U`, `U'` and an open `N` cover `M` and
classes zero on both vanish on `N`, the weighted signature is the sum of those of the pieces. -/
theorem signatureOn_weighted_of_cut {U U' N : Set M} (hU : IsOpen U) (hU' : IsOpen U')
    (hN : IsOpen N) (hcov : U ∪ U' ∪ N = univ) (hdisj : Disjoint U U')
    (hinv : ∀ g : G, g • U = U) (hinv' : ∀ g : G, g • U' = U')
    (hext : ∀ b ∈ singularCocyclesB ℚ M ℚ k,
      b ∈ coboundariesOn U k → b ∈ coboundariesOn U' k → b ∈ coboundariesOn N k) :
    ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn ⊤ =
      ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn (classesIn U k) +
        ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn (classesIn U' k) := by
  have := finiteDimensional_middle hO hn hk
  have hρ := selfPairing_cohomologyRep hO hg hk
  have hmem : ∀ (g : G) {V : Set M}, g • V = V → ∀ x ∈ classesIn V k,
      cohomologyRep G M k g x ∈ classesIn V k := fun g V hV x hx => by
    have h := cohomologyRep_mem_classesIn g hx
    rwa [hV] at h
  rw [← signatureOn_weighted_eq_top hO hg hn hk he hu hw (A := classesIn U k ⊔ classesIn U' k)
    (fun g x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (hmem g (hinv g) a ha) (hmem g (hinv' g) b hb))
    (orthogonal_classesIn_le hO hn hk he hU hU' hN hcov hdisj hext)]
  refine LinearMap.BilinForm.signatureOn_sup
    (LinearMap.BilinForm.weighted_isSymm (selfPairing_isSymm hO hk he) hρ hw) fun x hx y hy => ?_
  exact selfPairing_eq_zero_of_disjoint hO hk hU' hdisj hx
    ((cohomologyRep G M k).asAlgebraHom_mem_of_invariant (fun g => hmem g (hinv' g)) w hy)

/-- **A manifold made of translates.**  If the disjoint translates of an open `U₀` and an open `N`
cover `M` and classes zero on the translates vanish on `N`, then the weighted signature is that of
the circulant form times the signature of `U₀`. -/
theorem signatureOn_weighted_of_translates {U₀ N : Set M} (hU : IsOpen U₀) (hN : IsOpen N)
    (hdisj : ∀ g : G, g ≠ 1 → Disjoint U₀ (g • U₀)) (hcov : (⋃ g : G, g • U₀) ∪ N = univ)
    (hext : ∀ b ∈ singularCocyclesB ℚ M ℚ k,
      b ∈ coboundariesOn (⋃ g : G, g • U₀) k → b ∈ coboundariesOn N k) :
    ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn ⊤ =
      (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
        (selfPairing hO hk).signatureOn (classesIn U₀ k) := by
  have := finiteDimensional_middle hO hn hk
  have hρ := selfPairing_cohomologyRep hO hg hk
  have hpair : Pairwise (Function.onFun Disjoint fun g : G => g • U₀) := fun g h hgh => by
    have h1 := hdisj (g⁻¹ * h) fun e => hgh (inv_mul_eq_one.1 e)
    refine disjoint_left.2 fun x hxg hxh => ?_
    rw [mem_smul_set_iff_inv_smul_mem] at hxg hxh
    refine disjoint_left.1 h1 hxg ?_
    rw [mem_smul_set_iff_inv_smul_mem, smul_smul]
    simpa using hxh
  have hmap : (⨆ g : G, (classesIn U₀ k).map (cohomologyRep G M k g)) =
      classesIn (⋃ g : G, g • U₀) k := by
    rw [classesIn_iUnion_of_pairwise_disjoint (fun g => hU.smul g) hpair]
    exact iSup_congr fun g => map_cohomologyRep_classesIn g U₀
  have horth : (selfPairing hO hk).orthogonal (classesIn (⋃ g : G, g • U₀) k) ≤
      classesIn (⋃ g : G, g • U₀) k := by
    have h := orthogonal_classesIn_le hO hn hk he (isOpen_iUnion fun g : G => hU.smul g)
      isOpen_empty hN (by rwa [union_empty]) (disjoint_empty _) fun b hb h1 _ => hext b hb h1
    rwa [classesIn_empty, sup_bot_eq] at h
  rw [← signatureOn_weighted_eq_top hO hg hn hk he hu hw (fun g x hx => ?_) horth, ← hmap]
  · refine LinearMap.BilinForm.signatureOn_weighted_iSup_translates
      (selfPairing_isSymm hO hk he) hρ hw fun g hg1 x hx y hy => ?_
    exact selfPairing_eq_zero_of_disjoint hO hk (hU.smul g) (hdisj g hg1) hx
      (cohomologyRep_mem_classesIn g hy)
  · have h := cohomologyRep_mem_classesIn g hx
    rwa [show g • (⋃ h : G, h • U₀) = ⋃ h : G, h • U₀ by
      rw [smul_set_iUnion]
      simp_rw [smul_smul]
      exact Equiv.iSup_comp (g := fun h : G => h • U₀) (Equiv.mulLeft g)] at h

/-- A manifold made of translates has one signature for all weights. -/
theorem card_mul_signatureOn_weighted_of_translates {U₀ N : Set M} (hU : IsOpen U₀)
    (hN : IsOpen N) (hdisj : ∀ g : G, g ≠ 1 → Disjoint U₀ (g • U₀))
    (hcov : (⋃ g : G, g • U₀) ∪ N = univ)
    (hext : ∀ b ∈ singularCocyclesB ℚ M ℚ k,
      b ∈ coboundariesOn (⋃ g : G, g • U₀) k → b ∈ coboundariesOn N k) :
    (Fintype.card G : ℤ) *
        ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn ⊤ =
      (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
        (selfPairing hO hk).signatureOn ⊤ := by
  have h1 := signatureOn_weighted_of_translates hO hg hn hk he (w := 1) isUnit_one
    (by simp [MonoidAlgebra.one_def]) hU hN hdisj hcov hext
  rw [LinearMap.BilinForm.weighted_one, MonoidAlgebra.signatureOn_circulantForm_one] at h1
  rw [signatureOn_weighted_of_translates hO hg hn hk he hu hw hU hN hdisj hcov hext, h1]
  ring

omit hg hn he hu hw [Fintype G] in
/-- A displaceable invariant piece carries the zero form. -/
theorem signatureOn_classesIn_eq_zero_of_displaceable (hn : n ≠ 0) {U : Set M} (hU : IsOpen U)
    (h : C(M, M)) (hh : h.Homotopic (ContinuousMap.id M)) (hdisj : Disjoint U (h ⁻¹' U))
    (hinv : ∀ g : G, g • U = U) (w : MonoidAlgebra ℚ G) :
    ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn (classesIn U k) = 0 := by
  have := finiteDimensional_middle hO hn hk
  have hle : classesIn U k ≤ classesIn (h ⁻¹' U) k := fun x hx => by
    obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
    obtain ⟨K, hK, hKU, hφK⟩ := hφ.1
    have heq : singularCohomologyB.map ℚ ℚ k h
        (cocycleClass (show φ ∈ singularCocyclesB ℚ M ℚ k from hφ.2)) =
        cocycleClass (show φ ∈ singularCocyclesB ℚ M ℚ k from hφ.2) := by
      rw [singularCohomologyB.map_eq_of_homotopic ℚ ℚ k hh, singularCohomologyB.map_id]
      rfl
    rw [← heq]
    refine mk_mem_classesIn ⟨⟨h ⁻¹' K, (hK.isClosed.preimage h.continuous).isCompact,
      preimage_mono hKU, IsVanishingOn.singularCochainMap ℚ h hφK⟩, ?_⟩
    exact (singularCocycleMap ℚ ℚ k h ⟨φ, hφ.2⟩).2
  have hzero : ∀ x ∈ classesIn U k, ∀ y ∈ classesIn U k,
      (selfPairing hO hk).weighted (cohomologyRep G M k) w x y = 0 := fun x hx y hy =>
    selfPairing_eq_zero_of_disjoint hO hk (hU.preimage h.continuous) hdisj hx
      (hle ((cohomologyRep G M k).asAlgebraHom_mem_of_invariant (fun g z hz => by
        have h1 := cohomologyRep_mem_classesIn g hz
        rwa [hinv g] at h1) w hy))
  exact LinearMap.BilinForm.signatureOn_eq_zero_of_antiIsometry _ LinearMap.id
    (Submodule.map_id _) fun x hx => by
      rw [LinearMap.id_apply, hzero x hx x hx, neg_zero]

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology

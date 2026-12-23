/-
Automorphisms of a quasi-local algebra that preserve the algebras of regions.
-/
import Canon.Lemmas.Checks.Quantum.Completion
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Lemmas.Quantum.Lattice.TwoDim.Blocks

/-!
# Automorphisms that preserve regions

The algebra of a region is the relative commutant of the algebra of the complement.  So the regions
whose algebras are preserved by a given automorphism form a Boolean algebra of sets.  If an
automorphism preserves the algebra of a region, it acts there as an automorphism that is supported
in the region.

## Main results

* `Published.QuantumLattice.mem_regionAlgebra_compl_of_commute`: relative commutants.
* `Published.QuantumLattice.mem_blockPreserving_of_finite`: a Boolean algebra of preserved regions.
* `Published.QuantumLattice.exists_mem_supportedAut`: the restriction to a preserved region.
* `Published.QuantumLattice.exists_eq_mul`: an automorphism splits along every preserved region.
-/

namespace Published.QuantumLattice

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {P Q : Set V}
  {f : A ≃⋆ₐ[ℂ] A}

section Commutant

include hι

/-- What commutes with the observables of the sites of a region lies in the algebra of the
complement. -/
theorem mem_regionAlgebra_compl_of_commute {a : A}
    (h : ∀ x ∈ P, ∀ c, Commute a (ι {x} c)) : a ∈ hι.regionAlgebra Pᶜ := by
  classical
  rw [← SetLike.mem_coe, ← (hι.isClosed_regionAlgebra Pᶜ).closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨_, hb, hab⟩ := Metric.mem_closure_iff.1 (hι.dense a) ε hε
  obtain ⟨X, b, rfl⟩ := Set.mem_iUnion.1 hb
  have hP := hι.isLocalNet_localRange
  set T := X.filter (· ∈ P)
  refine ⟨hP.expect T (ι X b), ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hP.expect_mem (T := T) (apply_mem_localRange X b)
    rw [← hc]
    refine hι.apply_mem_regionAlgebra (fun x hx => ?_) c
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, not_and] at hx
    exact hx.2 hx.1
  · have ha : hP.expect T a = a := by
      rw [hP.expect_eq_of_commute (T' := ∅) (Finset.empty_subset T), hP.expect_empty]
      · rfl
      · rintro x hx _ ⟨c, rfl⟩
        exact h x (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2 c
    rw [dist_eq_norm, ← ha, ← map_sub]
    exact (hP.norm_expect_le T _).trans_lt (by rwa [← dist_eq_norm])

/-- The observables of a site of a region commute with the algebra of a disjoint region. -/
theorem commute_site {a : A} {x : V} (ha : a ∈ hι.regionAlgebra P) (hx : x ∉ P)
    (c : VolumeOp d {x}) : Commute a (ι {x} c) :=
  hι.commute_of_mem_regionAlgebra disjoint_compl_right ha
    (hι.apply_mem_regionAlgebra (by simpa using hx) c)

/-- The algebra of the intersection of two regions is the intersection of their algebras. -/
theorem mem_regionAlgebra_inter {a : A} (hP : a ∈ hι.regionAlgebra P)
    (hQ : a ∈ hι.regionAlgebra Q) : a ∈ hι.regionAlgebra (P ∩ Q) := by
  rw [← compl_compl (P ∩ Q)]
  refine mem_regionAlgebra_compl_of_commute hι fun x hx c => ?_
  by_cases h : x ∈ P
  · exact commute_site hι hQ (fun h' => hx ⟨h, h'⟩) c
  · exact commute_site hι hP h c

/-- An automorphism that preserves the algebras of two regions preserves that of their
intersection. -/
theorem mem_blockPreserving_inter (hP : f ∈ hι.blockPreserving P)
    (hQ : f ∈ hι.blockPreserving Q) : f ∈ hι.blockPreserving (P ∩ Q) := fun a ha => by
  have h1 := hι.regionAlgebra_mono Set.inter_subset_left ha
  have h2 := hι.regionAlgebra_mono Set.inter_subset_right ha
  exact ⟨mem_regionAlgebra_inter hι (hP a h1).1 (hQ a h2).1,
    mem_regionAlgebra_inter hι (hP a h1).2 (hQ a h2).2⟩

/-- An automorphism that preserves the algebra of a region preserves that of the complement. -/
theorem mem_blockPreserving_compl (hP : f ∈ hι.blockPreserving P) :
    f ∈ hι.blockPreserving Pᶜ := by
  have key : ∀ g ∈ hι.blockPreserving P, ∀ a ∈ hι.regionAlgebra Pᶜ, g a ∈ hι.regionAlgebra Pᶜ :=
    fun g hg a ha => mem_regionAlgebra_compl_of_commute hι fun x hx c => by
      have hc : ι {x} c ∈ hι.regionAlgebra P := hι.apply_mem_regionAlgebra (by simpa using hx) c
      have h := hι.commute_of_mem_regionAlgebra disjoint_compl_left ha (hg _ hc).2
      have h' := congrArg g h.eq
      rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply] at h'
      exact h'
  exact fun a ha => ⟨key f hP a ha, key f⁻¹ (inv_mem hP) a ha⟩

/-- **A Boolean algebra of regions.** An automorphism that preserves the algebras of finitely many
sets of sites preserves the algebra of every set that is a union of the pieces into which they cut
the system. -/
theorem mem_blockPreserving_of_finite {κ : Type*} [Finite κ] {G : κ → Set V}
    (hG : ∀ i, f ∈ hι.blockPreserving (G i))
    (hP : ∀ x y, (∀ i, x ∈ G i ↔ y ∈ G i) → x ∈ P → y ∈ P) : f ∈ hι.blockPreserving P := by
  classical
  cases nonempty_fintype κ
  have hempty : f ∈ hι.blockPreserving (∅ : Set V) := by
    have h := mem_blockPreserving_compl hι (f := f) (P := Set.univ) fun a _ => by
      have htop : ∀ b, b ∈ hι.regionAlgebra Set.univ := fun b => by
        rw [← Set.compl_empty]
        exact mem_regionAlgebra_compl_of_commute hι fun x hx => absurd hx (Set.notMem_empty x)
      exact ⟨htop _, htop _⟩
    rwa [Set.compl_univ] at h
  let piece : Finset κ → Set V := fun c => {x | ∀ i, x ∈ G i ↔ i ∈ c}
  have hpiece : ∀ c, f ∈ hι.blockPreserving (piece c) := fun c => by
    have h : ∀ s : Finset κ, f ∈ hι.blockPreserving {x | ∀ i ∈ s, x ∈ G i ↔ i ∈ c} := fun s => by
      induction s using Finset.induction with
      | empty => simpa using mem_blockPreserving_compl hι hempty
      | insert i s _ ih =>
        have h' : f ∈ hι.blockPreserving {x | x ∈ G i ↔ i ∈ c} := by
          by_cases hi : i ∈ c
          · simpa [hi] using hG i
          · rw [show {x | x ∈ G i ↔ i ∈ c} = (G i)ᶜ by ext x; simp [hi]]
            exact mem_blockPreserving_compl hι (hG i)
        convert mem_blockPreserving_inter hι h' ih using 2
        ext x
        simp
    simpa using h Finset.univ
  have h : ∀ s : Finset (Finset κ), f ∈ hι.blockPreserving (⋃ c ∈ s, piece c) := fun s => by
    induction s using Finset.induction with
    | empty => simpa using hempty
    | insert c s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact hι.mem_blockPreserving_union (hpiece c) ih
  convert h (Finset.univ.filter fun c => (piece c ∩ P).Nonempty) using 2
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · intro hx
    have hc : x ∈ piece (Finset.univ.filter fun i => x ∈ G i) := fun i => by simp
    exact ⟨_, ⟨x, hc, hx⟩, hc⟩
  · rintro ⟨c, ⟨y, hy, hyP⟩, hx⟩
    exact hP y x (fun i => (hy i).trans (hx i).symm) hyP

end Commutant

section Splitting

variable (ι) in
/-- The coefficient of an element at a pair of configurations of a finite volume `Y`, in the
relative commutant of the volume. -/
noncomputable def coefficient (Y : Finset V) (u v : ∀ x : Y, Fin (d x)) (a : A) : A :=
  ∑ k, ι Y (matrixUnit Y k u) * a * ι Y (matrixUnit Y v k)

variable (ι) in
/-- The automorphism `f`, applied to the coefficients of an element at the configurations of a
finite volume `Y`. -/
noncomputable def applyCoefficients (f : A ≃⋆ₐ[ℂ] A) (Y : Finset V) : A →ₗ[ℂ] A where
  toFun a := ∑ u, ∑ v, f (coefficient ι Y u v a) * ι Y (matrixUnit Y u v)
  map_add' a b := by
    simp only [coefficient, mul_add, add_mul, Finset.sum_add_distrib, map_add]
  map_smul' c a := by
    simp only [coefficient, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, map_smul,
      RingHom.id_apply]

/-- The application to the coefficients, written out. -/
theorem applyCoefficients_apply (f : A ≃⋆ₐ[ℂ] A) (Y : Finset V) (a : A) :
    applyCoefficients ι f Y a = ∑ u, ∑ v, f (coefficient ι Y u v a) * ι Y (matrixUnit Y u v) :=
  rfl

/-- The coefficients of a product. -/
theorem sum_coefficient_mul {Y : Finset V} (u v : ∀ x : Y, Fin (d x)) (a b : A) :
    ∑ t, coefficient ι Y u t a * coefficient ι Y t v b = coefficient ι Y u v (a * b) := by
  have h : ∀ t, coefficient ι Y u t a * coefficient ι Y t v b =
      ∑ k, ι Y (matrixUnit Y k u) * a * ι Y (matrixUnit Y t t) * b * ι Y (matrixUnit Y v k) := by
    intro t
    rw [coefficient, coefficient, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · have e : ι Y (matrixUnit Y t k) * ι Y (matrixUnit Y k t) = ι Y (matrixUnit Y t t) := by
        rw [← map_mul, matrixUnit_mul, if_pos rfl]
      rw [← e]
      simp only [mul_assoc]
    · intro l _ hl
      have e : ι Y (matrixUnit Y t k) * ι Y (matrixUnit Y l t) = 0 := by
        rw [← map_mul, matrixUnit_mul, if_neg hl.symm, map_zero]
      rw [mul_assoc, mul_assoc (ι Y (matrixUnit Y l t)), ← mul_assoc (ι Y (matrixUnit Y t k)), e,
        zero_mul, mul_zero]
    · simp
  simp only [h]
  rw [Finset.sum_comm, coefficient]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sum_matrixUnit_self, map_one,
    mul_one]
  simp only [mul_assoc]

/-- The coefficients times a single-entry operator of the volume. -/
theorem coefficient_mul_matrixUnit {Y : Finset V} (u v s t : ∀ x : Y, Fin (d x)) (a : A) :
    coefficient ι Y u v a * ι Y (matrixUnit Y s t) =
      ι Y (matrixUnit Y s u) * a * ι Y (matrixUnit Y v t) := by
  rw [coefficient, Finset.sum_mul, Finset.sum_eq_single s]
  · rw [mul_assoc, ← map_mul, matrixUnit_mul, if_pos rfl]
  · intro k _ hk
    rw [mul_assoc, ← map_mul, matrixUnit_mul, if_neg hk, map_zero, mul_zero]
  · simp

/-- An element is the combination of the single-entry operators with its coefficients. -/
theorem sum_coefficient_mul_matrixUnit (Y : Finset V) (a : A) :
    ∑ u, ∑ v, coefficient ι Y u v a * ι Y (matrixUnit Y u v) = a := by
  simp only [coefficient_mul_matrixUnit, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,
    sum_matrixUnit_self, map_one, one_mul, mul_one]

/-- The coefficients of an adjoint. -/
theorem star_coefficient {Y : Finset V} (u v : ∀ x : Y, Fin (d x)) (a : A) :
    star (coefficient ι Y u v a) = coefficient ι Y v u (star a) := by
  rw [coefficient, star_sum, coefficient]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_mul, ← map_star, ← map_star, star_matrixUnit, star_matrixUnit, mul_assoc]

include hι

/-- The coefficients of an element of the algebra of a region, at the configurations of the sites
outside another region, lie in the algebra of that region. -/
theorem coefficient_mem {Y : Finset V} {a : A} (ha : a ∈ hι.regionAlgebra (P ∪ Y))
    (u v : ∀ x : Y, Fin (d x)) :
    coefficient ι Y u v a ∈ hι.regionAlgebra P := by
  have h1 : coefficient ι Y u v a ∈ hι.regionAlgebra (P ∪ Y) :=
    sum_mem fun k _ => mul_mem (mul_mem (hι.apply_mem_regionAlgebra Set.subset_union_right _) ha)
      (hι.apply_mem_regionAlgebra Set.subset_union_right _)
  have h2 : coefficient ι Y u v a ∈ hι.regionAlgebra (Y : Set V)ᶜ := by
    refine mem_regionAlgebra_compl_of_commute hι fun x hx c => ?_
    rw [← hι.apply_includeOp (Finset.singleton_subset_iff.2 hx) c,
      eq_sum_opMatrix_smul_matrixUnit (includeOp (Finset.singleton_subset_iff.2 hx) c)]
    simp only [map_sum, map_smul]
    refine Commute.sum_right _ _ _ fun s _ => Commute.sum_right _ _ _ fun t _ =>
      Commute.smul_right ?_ _
    have e2 : ι Y (matrixUnit Y s t) * coefficient ι Y u v a =
        ι Y (matrixUnit Y s u) * a * ι Y (matrixUnit Y v t) := by
      rw [coefficient, Finset.mul_sum, Finset.sum_eq_single t]
      · rw [← mul_assoc, ← mul_assoc, ← map_mul, matrixUnit_mul, if_pos rfl]
      · intro k _ hk
        rw [← mul_assoc, ← mul_assoc, ← map_mul, matrixUnit_mul, if_neg hk.symm, map_zero,
          zero_mul, zero_mul]
      · simp
    exact (coefficient_mul_matrixUnit u v s t a).trans e2.symm
  refine hι.regionAlgebra_mono ?_ (mem_regionAlgebra_inter hι h1 h2)
  rintro x ⟨hx | hx, hx'⟩
  · exact hx
  · exact absurd hx hx'

/-- On a product of an element of the region and one of the finite volume, only the first factor
is changed. -/
theorem applyCoefficients_mul {Y : Finset V} {b : A} (hb : b ∈ hι.regionAlgebra P)
    (hY : Disjoint P (Y : Set V)) (c : VolumeOp d Y) :
    applyCoefficients ι f Y (b * ι Y c) = f b * ι Y c := by
  have h : ∀ u v, coefficient ι Y u v (b * ι Y c) = opMatrix c u v • b := fun u v => by
    have h1 : ∀ k, ι Y (matrixUnit Y k u) * (b * ι Y c) * ι Y (matrixUnit Y v k) =
        b * ι Y (matrixUnit Y k u * c * matrixUnit Y v k) := fun k => by
      rw [← mul_assoc, ← (hι.commute_of_mem_regionAlgebra hY hb
        (hι.apply_mem_regionAlgebra subset_rfl _)).eq, map_mul, map_mul]
      simp only [mul_assoc]
    simp only [coefficient, h1]
    rw [← Finset.mul_sum, ← map_sum, sum_matrixUnit_mul_mul, map_smul, map_one, mul_smul_comm,
      mul_one]
  simp only [applyCoefficients_apply, h, map_smul, smul_mul_assoc]
  conv_rhs => rw [eq_sum_opMatrix_smul_matrixUnit c]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]

/-- If the automorphism preserves the algebra of the region, its application to the coefficients
respects products. -/
theorem applyCoefficients_map_mul (hf : f ∈ hι.blockPreserving P) {Y : Finset V}
    (hY : Disjoint P (Y : Set V)) (a : A) {b : A} (hb : b ∈ hι.regionAlgebra (P ∪ Y)) :
    applyCoefficients ι f Y (a * b) = applyCoefficients ι f Y a * applyCoefficients ι f Y b := by
  have h : ∀ u v s t, f (coefficient ι Y u v a) * ι Y (matrixUnit Y u v) *
      (f (coefficient ι Y s t b) * ι Y (matrixUnit Y s t)) =
      if v = s then f (coefficient ι Y u v a) * f (coefficient ι Y s t b) *
        ι Y (matrixUnit Y u t) else 0 := fun u v s t => by
    have hc := hι.commute_of_mem_regionAlgebra hY (hf _ (coefficient_mem hι hb s t)).1
      (hι.apply_mem_regionAlgebra subset_rfl (matrixUnit Y u v))
    rw [mul_assoc, ← mul_assoc (ι Y _), ← hc.eq, mul_assoc (f _) (ι Y _), ← map_mul,
      matrixUnit_mul]
    split_ifs
    · rw [mul_assoc]
    · rw [map_zero, mul_zero, mul_zero]
  rw [applyCoefficients_apply, applyCoefficients_apply f Y a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : ∀ v, f (coefficient ι Y u v a) * ι Y (matrixUnit Y u v) * applyCoefficients ι f Y b =
      ∑ t, f (coefficient ι Y u v a) * f (coefficient ι Y v t b) * ι Y (matrixUnit Y u t) := by
    intro v
    rw [applyCoefficients_apply, Finset.mul_sum, Finset.sum_eq_single v]
    · simp only [Finset.mul_sum, h, if_true]
    · intro s _ hs
      simp only [Finset.mul_sum, h, if_neg hs.symm, Finset.sum_const_zero]
    · simp
  simp only [Finset.sum_mul, e, ← sum_coefficient_mul, map_sum, map_mul]
  exact Finset.sum_comm

/-- If the automorphism preserves the algebra of the region, its application to the coefficients
respects adjoints. -/
theorem star_applyCoefficients (hf : f ∈ hι.blockPreserving P) {Y : Finset V}
    (hY : Disjoint P (Y : Set V)) {a : A} (ha : a ∈ hι.regionAlgebra (P ∪ Y)) :
    applyCoefficients ι f Y (star a) = star (applyCoefficients ι f Y a) := by
  simp only [applyCoefficients_apply, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [(hι.commute_of_mem_regionAlgebra hY (hf _ (coefficient_mem hι ha u v)).1
    (hι.apply_mem_regionAlgebra subset_rfl _)).eq, star_mul, ← map_star, star_coefficient,
    ← map_star, star_matrixUnit]

/-- An automorphism that preserves the algebra of a region agrees there with a homomorphism that is
the identity on the complement. -/
theorem exists_starAlgHom_eqOn (hf : f ∈ hι.blockPreserving P) :
    ∃ φ : A →⋆ₐ[ℂ] A, (∀ a ∈ hι.regionAlgebra P, φ a = f a) ∧
      ∀ a ∈ hι.regionAlgebra Pᶜ, φ a = a := by
  classical
  let Y : Finset V → Finset V := fun X => X.filter (· ∉ P)
  have hY : ∀ X, Disjoint P (Y X : Set V) := fun X =>
    Set.disjoint_left.2 fun x hx hx' => (Finset.mem_filter.1 hx').2 hx
  have hX : ∀ (X : Finset V) (a : VolumeOp d X), ι X a ∈ hι.regionAlgebra (P ∪ Y X) := fun X =>
    hι.apply_mem_regionAlgebra fun x hx => by
      by_cases h : x ∈ P
      · exact Or.inl h
      · exact Or.inr (Finset.mem_filter.2 ⟨hx, h⟩)
  have hone : ∀ Z : Finset V, Disjoint P (Z : Set V) → applyCoefficients ι f Z 1 = 1 :=
    fun Z hZ => by
      have h := applyCoefficients_mul hι (f := f) (one_mem _) hZ 1
      rwa [map_one, map_one, mul_one] at h
  let κ : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A := fun X =>
    { toFun := fun a => applyCoefficients ι f (Y X) (ι X a)
      map_one' := by rw [map_one, hone _ (hY X)]
      map_mul' := fun a b => by
        rw [map_mul, applyCoefficients_map_mul hι hf (hY X) _ (hX X b)]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun a b => by rw [map_add, map_add]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, hone _ (hY X),
          Algebra.algebraMap_eq_smul_one]
      map_star' := fun a => by
        rw [map_star, star_applyCoefficients hι hf (hY X) (hX X a)] }
  have hκ : ∀ {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X), κ Λ (includeOp h a) = κ X a := by
    intro X Λ h a
    change applyCoefficients ι f (Y Λ) (ι Λ (includeOp h a)) = applyCoefficients ι f (Y X) (ι X a)
    have hsub : Y X ⊆ Y Λ := Finset.filter_subset_filter _ h
    rw [hι.apply_includeOp, applyCoefficients_apply f (Y X)]
    conv_lhs => rw [← sum_coefficient_mul_matrixUnit (ι := ι) (Y X) (ι X a)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← hι.apply_includeOp hsub]
    exact applyCoefficients_mul hι (coefficient_mem hι (hX X a) u v) (hY Λ) _
  obtain ⟨φ, hφ, -⟩ := Checks.Quantum.existsUnique_extension hι hκ
  have hc : ∀ ψ : A →⋆ₐ[ℂ] A, Continuous ψ := fun ψ =>
    AddMonoidHomClass.continuous_of_bound ψ 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le ψ a
  refine ⟨φ, fun a ha => ?_, fun a ha => ?_⟩
  · refine hι.regionAlgebra_le (C := StarAlgHom.equalizer φ (f : A →⋆ₐ[ℂ] A))
      (isClosed_eq (hc _) (hc _)) (fun X hX b => ?_) ha
    have h := applyCoefficients_mul hι (f := f) (hι.apply_mem_regionAlgebra hX b) (hY X) 1
    rw [map_one, mul_one, mul_one] at h
    exact (hφ X b).trans h
  · refine hι.regionAlgebra_le (C := StarAlgHom.equalizer φ (StarAlgHom.id ℂ A))
      (isClosed_eq (hc _) (hc _)) (fun X hX b => ?_) ha
    have hXY : X ⊆ Y X := fun x hx => Finset.mem_filter.2 ⟨hx, hX hx⟩
    have h := applyCoefficients_mul hι (f := f) (one_mem _) (hY X) (includeOp hXY b)
    rw [map_one, one_mul, hι.apply_includeOp] at h
    exact (hφ X b).trans h

/-- **Restriction to a region.** An automorphism that preserves the algebra of a region agrees there
with an automorphism that is supported in the region. -/
theorem exists_mem_supportedAut (hf : f ∈ hι.blockPreserving P) :
    ∃ h ∈ hι.supportedAut P, ∀ a ∈ hι.regionAlgebra P, f a = h a := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_starAlgHom_eqOn hι hf
  obtain ⟨ψ, hψ, hψ'⟩ := exists_starAlgHom_eqOn hι (inv_mem hf)
  have h1 : φ.comp ψ = StarAlgHom.id ℂ A := hι.eq_of_eqOn_regionAlgebra (Γ := P)
    (fun a ha => by
      change φ (ψ a) = a
      rw [hψ a ha, hφ _ (inv_mem hf a ha).1]
      exact f.apply_symm_apply a)
    fun a ha => by
      change φ (ψ a) = a
      rw [hψ' a ha, hφ' a ha]
  have h2 : ψ.comp φ = StarAlgHom.id ℂ A := hι.eq_of_eqOn_regionAlgebra (Γ := P)
    (fun a ha => by
      change ψ (φ a) = a
      rw [hφ a ha, hψ _ (hf a ha).1]
      exact f.symm_apply_apply a)
    fun a ha => by
      change ψ (φ a) = a
      rw [hφ' a ha, hψ' a ha]
  refine ⟨StarAlgEquiv.ofStarAlgHom φ ψ h2 h1, ⟨hφ', fun a ha => ⟨?_, ?_⟩⟩, fun a ha =>
    (hφ a ha).symm⟩
  · exact (hφ a ha).symm ▸ (hf a ha).1
  · exact (hψ a ha).symm ▸ (inv_mem hf a ha).1

/-- An automorphism that is the identity on the complement of a region is supported in the
region. -/
theorem mem_supportedAut_of_eqOn_compl (h : ∀ a ∈ hι.regionAlgebra Pᶜ, f a = a) :
    f ∈ hι.supportedAut P := by
  have h' : f ∈ hι.blockPreserving Pᶜ := fun a ha => by
    have h1 : f.symm a = a := by
      conv_lhs => rw [← h a ha]
      exact f.symm_apply_apply a
    exact ⟨(h a ha).symm ▸ ha, h1.symm ▸ ha⟩
  exact ⟨h, compl_compl P ▸ mem_blockPreserving_compl hι h'⟩

/-- An automorphism that is supported in a region preserves a set of sites if it preserves the part
in the region. -/
theorem mem_blockPreserving_of_inter (hf : f ∈ hι.supportedAut P)
    (h : f ∈ hι.blockPreserving (P ∩ Q)) : f ∈ hι.blockPreserving Q := by
  have h' := hι.mem_blockPreserving_union h
    (hι.mem_blockPreserving_of_disjoint hf (P := Q \ P) Set.disjoint_sdiff_right)
  rwa [Set.inter_comm, Set.inter_union_sdiff] at h'

/-- **Splitting an automorphism.** An automorphism that is supported in a region and preserves a set
of sites is the product of two, one supported in the part of the region inside the set and one in
the part outside. Both factors preserve everything that the automorphism preserves. -/
theorem exists_eq_mul (hf : f ∈ hι.supportedAut P) (hQ : f ∈ hι.blockPreserving Q) :
    ∃ g ∈ hι.supportedAut (P ∩ Q), ∃ h ∈ hι.supportedAut (P \ Q), f = g * h ∧
      ∀ S, f ∈ hι.blockPreserving S → g ∈ hι.blockPreserving S ∧ h ∈ hι.blockPreserving S := by
  have hPQ := mem_blockPreserving_inter hι (hι.mem_blockPreserving_of_subset hf subset_rfl) hQ
  obtain ⟨g, hg, hfg⟩ := exists_mem_supportedAut hι hPQ
  have hS : ∀ S, f ∈ hι.blockPreserving S → g ∈ hι.blockPreserving S := fun S hS =>
    mem_blockPreserving_of_inter hι hg fun a ha => by
      have ha' := hι.regionAlgebra_mono Set.inter_subset_left ha
      have h1 : g.symm a = f.symm a := by
        rw [← g.symm_apply_apply (f.symm a), ← hfg _ (hPQ a ha').2, f.apply_symm_apply]
      have h2 := mem_blockPreserving_inter hι hPQ hS a ha
      exact ⟨hfg a ha' ▸ h2.1, h1 ▸ h2.2⟩
  refine ⟨g, hg, g⁻¹ * f, mem_supportedAut_of_eqOn_compl hι fun a ha => ?_,
    (mul_inv_cancel_left g f).symm, fun S h => ⟨hS S h, mul_mem (inv_mem (hS S h)) h⟩⟩
  rw [show (P \ Q)ᶜ = Pᶜ ∪ P ∩ Q by ext x; simp; tauto] at ha
  refine hι.apply_eq_union ((g⁻¹ * f : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A)
    (fun b hb => ?_) (fun b hb => ?_) ha
  · change g.symm (f b) = b
    rw [hf.1 b hb]
    exact (inv_mem hg).1 b (hι.regionAlgebra_mono
      (Set.compl_subset_compl.2 Set.inter_subset_left) hb)
  · change g.symm (f b) = b
    rw [hfg b hb, g.symm_apply_apply]

end Splitting

end Published.QuantumLattice

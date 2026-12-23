import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.SemiInvariants
import Canon.Lemmas.RingTheory.FiniteTypeSource
import Canon.Lemmas.RingTheory.SmoothSource
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# A quasi-affine orbit of a closed subgroup

Let `Spec H' ⊆ Spec H` be a closed subgroup such that finitely many functions invariant under
right translation by it span a space stable under left translation, have no common zero and have
total integrals on their localisations.  Then the cosets form an open subscheme, covered by the
principal opens of these functions, of the spectrum of a finitely generated algebra of invariant
functions, over which the group is faithfully flat, and the subgroup is the fibre of the unit.

We record this for the inverse cosets, so for a subalgebra stable under the right regular
coaction whose image under the antipode is invariant under right translation by the subgroup.

## Main definitions and results

* `LanglandsSpectral.OrbitChart`: the data.
* `LanglandsSpectral.exists_orbitChart`: it exists.
-/

noncomputable section

universe u

open TensorProduct Coalgebra WithConv RightComodule RightComodule.IsAlgebraCoaction DerivedGeometry

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

/-- An open orbit of a closed subgroup in an affine scheme with an action of the group. -/
structure OrbitChart (π : H →ₐc[k] H') where
  /-- The functions on the affine scheme. -/
  Q : Subalgebra k H
  /-- They are finitely generated. -/
  fg : Q.FG
  /-- They are stable under the regular coaction. -/
  isStable : (RightComodule.self k H).IsStable (Subalgebra.toSubmodule Q)
  /-- The number of functions cutting out the complement of the orbit. -/
  m : ℕ
  /-- Functions cutting out the complement of the orbit. -/
  q : Fin m → Q
  /-- Their matrix of coefficients. -/
  e : Fin m → Fin m → H
  isComatrix : FDComod.IsComatrix (k := k) e
  comul_q : ∀ j, comul (R := k) (q j : H) = ∑ l, (q l : H) ⊗ₜ[k] e l j
  /-- The orbit contains the image of the group. -/
  span_q : Ideal.span (Set.range fun j ↦ (q j : H)) = ⊤
  /-- The subgroup is the stabiliser of the point of the unit. -/
  ker_eq : RingHom.ker (π : H →ₐ[k] H') =
    Ideal.span (Set.range fun x : Q ↦ (x : H) - algebraMap k H (counit (x : H)))
  /-- The orbit is smooth. -/
  smooth : ∀ j, Algebra.Smooth k (Localization.Away (q j))
  /-- The group is faithfully flat over the orbit, read on the inverse cosets. -/
  faithfullyFlat : ∀ (A : Type u) [CommRing A] [Algebra k A]
    (ψ : Q.map (HopfAlgebra.antipodeAlgHom k H) →ₐ[k] A),
    Ideal.span (Set.range fun j ↦ ψ ⟨_, Subalgebra.mem_map.2 ⟨q j, (q j).2, rfl⟩⟩) = ⊤ →
      letI := ψ.toAlgebra
      Module.FaithfullyFlat A (A ⊗[Q.map (HopfAlgebra.antipodeAlgHom k H)] H)

/-- A map of Hopf algebras commutes with the antipode. -/
theorem map_antipode (π : H →ₐc[k] H') (x : H) :
    π (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (π x) := by
  let p : H →ₐ[k] H' := π
  have h : toConv ((HopfAlgebra.antipode k : H' →ₗ[k] H') ∘ₗ p.toLinearMap) *
      toConv p.toLinearMap = 1 := by
    ext c
    rw [(ℛ k c).convMul_apply]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.convOne_apply]
    have e : comul (R := k) (p c) = ∑ i ∈ (ℛ k c).index, p ((ℛ k c).left i) ⊗ₜ p
        ((ℛ k c).right i) := by
      refine (CoalgHomClass.map_comp_comul_apply π c).symm.trans ?_
      rw [← (ℛ k c).eq, map_sum]
      rfl
    have h' := congrArg (fun z ↦ LinearMap.mul' k H' ((HopfAlgebra.antipode k).rTensor H' z)) e
    simp only [HopfAlgebra.mul_antipode_rTensor_comul_apply, map_sum, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply] at h'
    exact h'.symm.trans (congrArg _ (CoalgHomClass.counit_comp_apply π c))
  exact (LinearMap.congr_fun (congrArg WithConv.ofConv
    (left_inv_eq_right_inv h (Hopf.toConv_mul_comp_antipode p))) x).symm

/-- An element of the localisation at an invariant that is invariant there becomes an invariant
after multiplication by a power of it. -/
theorem exists_pow_mul_eq_invariant {A : Type u} [CommRing A] [Algebra k A]
    {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) {b : A} (hb : P.coact b = b ⊗ₜ 1)
    {x : Localization.Away b}
    (hx : x ∈ (hP.away (Localization.Away b) b ⟨1, isUnit_one, hb⟩).invariants) :
    ∃ (N : ℕ) (y : A), y ∈ P.invariants ∧ algebraMap A _ y = algebraMap A _ b ^ N * x := by
  classical
  obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj b x
  let i : A →ₐ[k] Localization.Away b := IsScalarTower.toAlgHom k A _
  let bH := Module.Basis.ofVectorSpace k H
  let w : A ⊗[k] H := P.coact z - z ⊗ₜ 1
  have hb' := hP.isAlgebraCoaction_away (Localization.Away b) b ⟨1, isUnit_one, hb⟩
  have hco : ∀ a, (hP.away (Localization.Away b) b ⟨1, isUnit_one, hb⟩).coact
      (algebraMap A (Localization.Away b) a) = i.toLinearMap.rTensor H (P.coact a) :=
    hP.away_coact_algebraMap _ _ _
  have hw : i.toLinearMap.rTensor H w = 0 := by
    have h0 := (mem_invariants.mp ((mem_invariantSubalgebra hb').1
      (mul_mem ((mem_invariantSubalgebra hb').2 hx) (pow_mem
        ((mem_invariantSubalgebra hb' (a := algebraMap A (Localization.Away b) b)).2 (by
          rw [mem_invariants, hco, hb]
          simp [i])) n))))
    rw [hz, hco] at h0
    simp only [w, map_sub, LinearMap.rTensor_tmul]
    exact sub_eq_zero.2 h0
  have hcoord : ∀ s, i (TensorProduct.equivFinsuppOfBasisRight bH w s) = 0 := fun s ↦ by
    have hnat : ∀ v : A ⊗[k] H, i (TensorProduct.equivFinsuppOfBasisRight bH v s) =
        TensorProduct.equivFinsuppOfBasisRight bH (i.toLinearMap.rTensor H v) s := fun v ↦ by
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
      | tmul a c => simp
    rw [hnat, hw, map_zero, Finsupp.zero_apply]
  have hkill : ∀ s, ∃ N : ℕ, b ^ N * TensorProduct.equivFinsuppOfBasisRight bH w s = 0 := fun s ↦ by
    obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers b) (Localization.Away b) _).1 (hcoord s)
    exact ⟨N, hN⟩
  choose N hN using hkill
  let N₀ := (TensorProduct.equivFinsuppOfBasisRight bH w).support.sup N
  have hkill' : ((b ^ N₀) ⊗ₜ[k] (1 : H)) * w = 0 := by
    rw [← (TensorProduct.equivFinsuppOfBasisRight (M := A) bH).symm_apply_apply w,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.mul_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [show b ^ N₀ = b ^ (N₀ - N s) * b ^ N s by
      rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup hs)], mul_assoc, hN, mul_zero, zero_tmul]
  have hbp : ∀ j : ℕ, P.coact (b ^ j) = (b ^ j) ⊗ₜ 1 := fun j ↦ mem_invariants.mp
    ((mem_invariantSubalgebra hP).1 (pow_mem ((mem_invariantSubalgebra hP (a := b)).2
      (mem_invariants.mpr hb)) j))
  refine ⟨N₀ + n, b ^ N₀ * z, ?_, ?_⟩
  · rw [mem_invariants, hP.coact_mul, hbp]
    rw [show (b ^ N₀ * z) ⊗ₜ[k] (1 : H) = ((b ^ N₀) ⊗ₜ[k] (1 : H)) * (z ⊗ₜ 1) by simp,
        ← sub_eq_zero,
      ← mul_sub]
    exact hkill'
  · rw [map_mul, map_pow, ← hz, pow_add]
    ring

/-- A localisation of an algebra of invariants containing enough of them is the algebra of
invariants of the localisation. -/
theorem exists_algEquiv_invariants_away {A : Type u} [CommRing A] [Algebra k A]
    {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) (Q : Subalgebra k A)
    (hQ : ∀ x ∈ Q, x ∈ P.invariants) {b : A} (hbQ : b ∈ Q) (hs : P.IsSemiInvariant b)
    {G : Set (hP.isAlgebraCoaction_away (Localization.Away b) b hs).invariantSubalgebra}
    (hG : Algebra.adjoin k G = ⊤)
    (hGQ : ∀ g ∈ G, ∃ (N : ℕ) (y : A), y ∈ Q ∧
      algebraMap A _ y = algebraMap A _ b ^ N * (g : Localization.Away b)) :
    ∃ f : Localization.Away (⟨b, hbQ⟩ : Q) ≃ₐ[k]
        (hP.isAlgebraCoaction_away (Localization.Away b) b hs).invariantSubalgebra,
      ∀ x : Q, (f (algebraMap Q _ x) : Localization.Away b) = algebraMap A _ (x : A) := by
  let B := Localization.Away b
  let bQ : Q := ⟨b, hbQ⟩
  have hP' := hP.isAlgebraCoaction_away B b hs
  have hmem : ∀ x : Q, algebraMap A B (x : A) ∈ hP'.invariantSubalgebra := fun x ↦
    (mem_invariantSubalgebra hP').2
      ((hP.isEquivariant_algebraMap_away B b hs).map_mem_invariants (hQ x x.2))
  let ι : Q →ₐ[k] hP'.invariantSubalgebra :=
    ((IsScalarTower.toAlgHom k A B).comp Q.val).codRestrict _ hmem
  have hunit : IsUnit (ι bQ) := by
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.1
      (IsLocalization.Away.algebraMap_isUnit b : IsUnit (algebraMap A B b))
    have hcinv : c ∈ hP'.invariantSubalgebra := by
      rw [mem_invariantSubalgebra, mem_invariants]
      have hu : IsUnit (algebraMap A B b ⊗ₜ[k] (1 : H)) :=
        (IsLocalization.Away.algebraMap_isUnit b).map
          (Algebra.TensorProduct.includeLeft : _ →ₐ[k] B ⊗[k] H)
      refine hu.mul_left_cancel ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, hc, one_mul,
        show algebraMap A B b ⊗ₜ[k] (1 : H) = (hP.away B b hs).coact (algebraMap A B b) from
          (mem_invariants.mp ((mem_invariantSubalgebra hP').1 (hmem bQ))).symm,
        ← hP'.coact_mul, hc, hP'.coact_one, Algebra.TensorProduct.one_def]
    exact IsUnit.of_mul_eq_one (⟨c, hcinv⟩ : hP'.invariantSubalgebra) (Subtype.ext hc)
  let l : Localization.Away bQ →ₐ[k] hP'.invariantSubalgebra :=
    IsLocalization.Away.liftAlgHom bQ hunit
  have hl : ∀ x, l (algebraMap Q _ x) = ι x := fun x ↦ IsLocalization.Away.lift_eq bQ hunit x
  refine ⟨AlgEquiv.ofBijective l ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun x ↦ ?_⟩,
    fun x ↦ congrArg Subtype.val (hl x)⟩
  · obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj bQ z
    have h0 : ι x = 0 := by rw [← hl, ← hx, map_mul, hz, zero_mul]
    obtain ⟨⟨_, i, rfl⟩, hi⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers b) B (x : A)).1
      (congrArg Subtype.val h0)
    have hx0 : algebraMap Q (Localization.Away bQ) x = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers bQ) _ x).2 ⟨⟨_, i, rfl⟩, Subtype.ext hi⟩
    rw [hx0] at hx
    exact ((IsLocalization.Away.algebraMap_isUnit bQ).pow n).mul_left_eq_zero.1 hx
  · have hx : x ∈ Algebra.adjoin k G := hG ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨N, y, hyQ, hy⟩ := hGQ g hg
      obtain ⟨c, hc⟩ := ((IsLocalization.Away.algebraMap_isUnit bQ :
        IsUnit (algebraMap Q (Localization.Away bQ) bQ)).pow N).exists_left_inv
      refine ⟨c * algebraMap Q _ ⟨y, hyQ⟩, ?_⟩
      have h1 : ι ⟨y, hyQ⟩ = ι bQ ^ N * g := Subtype.ext hy
      rw [map_mul, hl, h1, ← mul_assoc, ← hl, ← map_pow, ← map_mul, hc, map_one, one_mul]
    | algebraMap r => exact ⟨algebraMap k _ r, AlgHom.commutes _ r⟩
    | add u v _ _ hu hv =>
      obtain ⟨u', rfl⟩ := hu
      obtain ⟨v', rfl⟩ := hv
      exact ⟨u' + v', map_add _ _ _⟩
    | mul u v _ _ hu hv =>
      obtain ⟨u', rfl⟩ := hu
      obtain ⟨v', rfl⟩ := hv
      exact ⟨u' * v', map_mul _ _ _⟩

/-- An algebra is flat, with the principal open in the image, over a subalgebra whose localisation
is a subalgebra of the localisation over which the latter is faithfully flat. -/
theorem flat_away_and_mem_range_comap {A : Type u} [CommRing A] [Algebra k A] (Q : Subalgebra k A)
    (b : Q) (C : Subalgebra k (Localization.Away (b : A)))
    [Module.FaithfullyFlat C (Localization.Away (b : A))] (f : Localization.Away b ≃ₐ[k] C)
    (hf : ∀ x : Q, (f (algebraMap Q _ x) : Localization.Away (b : A)) = algebraMap A _ (x : A)) :
    Module.Flat Q (Localization.Away (b : A)) ∧
      ∀ p : PrimeSpectrum Q, b ∉ p.asIdeal →
        p ∈ Set.range (PrimeSpectrum.comap (algebraMap Q A)) := by
  let B := Localization.Away (b : A)
  let g : Localization.Away b →+* B := C.val.toRingHom.comp f.toAlgHom.toRingHom
  let _ : Algebra (Localization.Away b) B := g.toAlgebra
  have : IsScalarTower Q (Localization.Away b) B := .of_algebraMap_eq fun x ↦ (hf x).symm
  have hgf : g.FaithfullyFlat :=
    .stableUnderComposition _ _ (RingHom.FaithfullyFlat.of_bijective f.bijective)
      (RingHom.faithfullyFlat_algebraMap_iff.2 ‹_›)
  have : Module.FaithfullyFlat (Localization.Away b) B := hgf
  have : Module.Flat Q (Localization.Away b) := IsLocalization.flat _ (Submonoid.powers b)
  refine ⟨Module.Flat.trans Q (Localization.Away b) B, fun p hp ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap Q (Localization.Away b))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ b]
    exact hp
  obtain ⟨p₂, hp₂⟩ :=
    PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := Localization.Away b) (B := B) p₁
  refine ⟨PrimeSpectrum.comap (algebraMap A B) p₂, ?_⟩
  rw [← hp₁, ← hp₂, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
  exact congrArg (fun h ↦ PrimeSpectrum.comap h p₂) (RingHom.ext fun x ↦ (hf x).symm)

/-- In a torsor, a map that is a point on the invariants kills what the coaction kills at that
point. -/
theorem map_eq_zero_of_invariants_eq_point {A C : Type u} [CommRing A] [Algebra k A] [CommRing C]
    [Algebra k C] {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)
    (htor : hP.IsTorsor hP.invariantSubalgebra) (ε : A →ₐ[k] k) (g : A →ₐ[k] C)
    (hg : ∀ x : hP.invariantSubalgebra, g x = algebraMap k C (ε x)) {a : A}
    (ha : TensorProduct.lid k H (ε.toLinearMap.rTensor H (P.coact a)) = 0) : g a = 0 := by
  let _ : Algebra hP.invariantSubalgebra C := (g.comp hP.invariantSubalgebra.val).toAlgebra
  let εI : A →ₐ[hP.invariantSubalgebra] C :=
    { ((Algebra.ofId k C).comp ε).toRingHom with commutes' := fun x ↦ (hg x).symm }
  let gI : A →ₐ[hP.invariantSubalgebra] C := { g.toRingHom with commutes' := fun _ ↦ rfl }
  let L : A ⊗[hP.invariantSubalgebra] A →ₐ[hP.invariantSubalgebra] C :=
    Algebra.TensorProduct.lift εI gI fun _ _ ↦ Commute.all _ _
  have hL : ∀ x y : A, L (x ⊗ₜ y) = algebraMap k C (ε x) * g y := fun x y ↦
    Algebra.TensorProduct.lift_tmul εI gI (fun _ _ ↦ Commute.all _ _) x y
  have hfac : ∀ w : A ⊗[k] H, L (htor.shearInv w) = L (htor.shearInv
      (1 ⊗ₜ TensorProduct.lid k H (ε.toLinearMap.rTensor H w))) := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
    | tmul x h =>
      have hs : ∀ x : A, htor.shearInv (x ⊗ₜ[k] h) =
          (x ⊗ₜ 1) * htor.shearInv (1 ⊗ₜ h) := fun x ↦ by
        refine htor.bijective_relShear.1 ?_
        rw [map_mul, htor.relShear_shearInv, htor.relShear_shearInv, relShear_tmul,
          hP.coact_one, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul, hs,
        hs (_ • 1), map_mul, map_mul, hL, hL, AlgHom.toLinearMap_apply,
            ← Algebra.algebraMap_eq_smul_one,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have h1 : htor.shearInv (P.coact a) = (1 : A) ⊗ₜ a := by
    refine htor.bijective_relShear.1 ?_
    rw [htor.relShear_shearInv, relShear_tmul, ← Algebra.TensorProduct.one_def, one_mul]
  calc g a = L (1 ⊗ₜ a) := by rw [hL, map_one, map_one, one_mul]
    _ = 0 := by rw [← h1, hfac, ha, tmul_zero, map_zero, map_zero]

/-- A function vanishing on the subgroup lies in the ideal of the unit of an algebra of invariants
over which the group is a torsor near the unit. -/
theorem mem_span_of_map_eq_zero (π : H →ₐc[k] H') (Q : Subalgebra k H) {b : H} (hbQ : b ∈ Q)
    (hs : (subgroupCoaction π).IsSemiInvariant b) (hε : counit (R := k) b ≠ 0)
    (htor : ((isAlgebraCoaction_subgroupCoaction π).isAlgebraCoaction_away
      (Localization.Away b) b hs).IsTorsor
        ((isAlgebraCoaction_subgroupCoaction π).isAlgebraCoaction_away
          (Localization.Away b) b hs).invariantSubalgebra)
    (f : Localization.Away (⟨b, hbQ⟩ : Q) ≃ₐ[k] ((isAlgebraCoaction_subgroupCoaction π)
      |>.isAlgebraCoaction_away (Localization.Away b) b hs).invariantSubalgebra)
    (hf : ∀ x : Q, (f (algebraMap Q _ x) : Localization.Away b) = algebraMap H _ (x : H))
    {z : H} (hz : π z = 0) :
    z ∈ Ideal.span (Set.range fun x : Q ↦ (x : H) - algebraMap k H (counit (x : H))) := by
  set J := Ideal.span (Set.range fun x : Q ↦ (x : H) - algebraMap k H (counit (x : H)))
  have hS := isAlgebraCoaction_subgroupCoaction π
  have hP := hS.isAlgebraCoaction_away (Localization.Away b) b hs
  let A := Localization.Away b
  let bQ : Q := ⟨b, hbQ⟩
  let εA : A →ₐ[k] k := IsLocalization.Away.liftAlgHom b
    (f := Bialgebra.counitAlgHom k H) (IsUnit.mk0 _ hε)
  have hεA : ∀ x, εA (algebraMap H A x) = counit (R := k) x := fun x ↦
    IsLocalization.Away.lift_eq b (IsUnit.mk0 _ hε) x
  let JA : Ideal A := J.map (algebraMap H A)
  have hQmem : ∀ x : Q, algebraMap H A (x : H) - algebraMap k A (εA (algebraMap H A x)) ∈ JA :=
    fun x ↦ by
    rw [hεA, IsScalarTower.algebraMap_apply k H A, ← map_sub]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨x, rfl⟩)
  have hImem : ∀ x : hP.invariantSubalgebra, (x : A) - algebraMap k A (εA x) ∈ JA := by
    intro x
    obtain ⟨w, rfl⟩ := f.surjective x
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj bQ w
    have hA : (f w : A) * algebraMap H A b ^ n = algebraMap H A a := by
      have h := congrArg (fun t ↦ ((f t : hP.invariantSubalgebra) : A)) ha
      simpa [bQ, hf] using h
    refine (Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit b :
      IsUnit (algebraMap H A b)).pow n)).1 ?_
    have h2 := congrArg εA hA
    rw [map_mul, map_pow] at h2
    have h1 := hQmem a
    have h3 := hQmem (bQ ^ n)
    simp only [SubmonoidClass.coe_pow, map_pow, bQ] at h3
    have : ((f w : A) - algebraMap k A (εA (f w))) * algebraMap H A b ^ n =
        (algebraMap H A (a : H) - algebraMap k A (εA (algebraMap H A (a : H)))) -
          algebraMap k A (εA (f w)) * (algebraMap H A b ^ n -
            algebraMap k A (εA (algebraMap H A b)) ^ n) := by
      rw [← h2, map_mul, map_pow, ← hA]
      ring
    rw [this]
    exact sub_mem h1 (Ideal.mul_mem_left _ _ h3)
  have h3 : TensorProduct.lid k H' (εA.toLinearMap.rTensor H'
      ((hS.away A b hs).coact (algebraMap H A z))) = 0 := by
    rw [hS.away_coact_algebraMap]
    have hnat : ∀ w : H ⊗[k] H, TensorProduct.lid k H' (εA.toLinearMap.rTensor H'
        ((IsScalarTower.toAlgHom k H A).toLinearMap.rTensor H'
          (Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] H') w))) =
        π (TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H w)) := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a c => simp [hεA]
    refine (hnat (comul z)).trans ?_
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul, hz]
  have hzA : Ideal.Quotient.mk JA (algebraMap H A z) = 0 :=
    map_eq_zero_of_invariants_eq_point hP htor εA (Ideal.Quotient.mkₐ k JA) (fun x ↦ by
      show Ideal.Quotient.mk JA (x : A) = algebraMap k (A ⧸ JA) (εA x)
      rw [IsScalarTower.algebraMap_apply k A (A ⧸ JA)]
      exact Ideal.Quotient.eq.2 (hImem x)) h3
  obtain ⟨⟨⟨w, hw⟩, ⟨_, n, rfl⟩⟩, hwz⟩ := (IsLocalization.mem_map_algebraMap_iff
    (Submonoid.powers b) A).1 (Ideal.Quotient.eq_zero_iff_mem.1 hzA)
  rw [← map_mul] at hwz
  obtain ⟨⟨_, i, rfl⟩, hi⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers b) A).1 hwz
  have hzi : b ^ (i + n) * z ∈ J := by
    have h' : b ^ (i + n) * z = b ^ i * w := by rw [← hi, pow_add]; ring
    exact h' ▸ J.mul_mem_left _ hw
  have hbJ : b ^ (i + n) - algebraMap k H (counit b ^ (i + n)) ∈ J :=
    Ideal.subset_span ⟨bQ ^ (i + n), by simp [bQ]⟩
  have : algebraMap k H (counit b ^ (i + n)) * z ∈ J := by
    have h' : algebraMap k H (counit b ^ (i + n)) * z =
        b ^ (i + n) * z - (b ^ (i + n) - algebraMap k H (counit b ^ (i + n))) * z := by
      ring
    exact h' ▸ sub_mem hzi (Ideal.mul_mem_right _ _ hbJ)
  exact (Ideal.unit_mul_mem_iff_mem _ (((IsUnit.mk0 _ hε).pow _).map (algebraMap k H))).1 this

variable [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H']

/-- **The open orbit of a closed subgroup given by invariants with total integrals.** -/
theorem exists_orbitChart (π : H →ₐc[k] H') (hπ : Function.Surjective π) {m : ℕ} {b : Fin m → H}
    {e : Fin m → Fin m → H} (he : FDComod.IsComatrix (k := k) e)
    (hbe : ∀ j, comul (R := k) (b j) = ∑ l, e j l ⊗ₜ[k] b l)
    (hb : ∀ j, (subgroupCoaction π).coact (b j) = b j ⊗ₜ 1)
    (hspan : Ideal.span (Set.range b) = ⊤)
    (hint : ∀ j, ∃ φ, ((isAlgebraCoaction_subgroupCoaction π).away (Localization.Away (b j)) (b j)
      ⟨1, isUnit_one, hb j⟩).IsTotalIntegral φ) :
    Nonempty (OrbitChart π) := by
  classical
  let S := HopfAlgebra.antipodeAlgHom k H
  have hSS : ∀ x, S (S x) = x := antipode_antipode_of_commRing
  have hSinj : Function.Injective S := fun x y h ↦ by simpa [hSS] using congrArg S h
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H'
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have hS := isAlgebraCoaction_subgroupCoaction π
  let Inv := hS.invariantSubalgebra
  have hbInv : ∀ j, b j ∈ Inv := fun j ↦ (mem_invariantSubalgebra hS).2 (mem_invariants.mpr (hb j))
  have hπInv : ∀ y ∈ Inv, π y = algebraMap k H' (counit (R := k) y) := fun y hy ↦ by
    have h0 := congrArg (fun z ↦ TensorProduct.lid k H' ((counit (R := k) (A := H)).rTensor H' z))
      (mem_invariants.mp ((mem_invariantSubalgebra hS).1 hy))
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← Algebra.algebraMap_eq_smul_one]
      at h0
    rw [← h0]
    have hnat : ∀ z : H ⊗[k] H, TensorProduct.lid k H' ((counit (R := k) (A := H)).rTensor H'
        (Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] H') z)) =
        π (TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H z)) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a c => simp
    refine Eq.trans ?_ (hnat (comul y)).symm
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  -- the affine cosets over each principal open
  choose φ hφ using hint
  let P := fun j ↦ hS.away (Localization.Away (b j)) (b j) ⟨1, isUnit_one, hb j⟩
  have hP : ∀ j, (P j).IsAlgebraCoaction := fun j ↦ hS.isAlgebraCoaction_away _ _ _
  have htor : ∀ j, (hP j).IsTorsor (hP j).invariantSubalgebra := fun j ↦
    (hP j).isTorsor_invariantSubalgebra_of_isTotalIntegral (hφ j)
      (hS.surjective_shear_of_isEquivariant (hP j) (surjective_shear_subgroupCoaction π hπ) _
        (hS.isEquivariant_algebraMap_away _ _ _))
  have hft : ∀ j, Algebra.FiniteType k (hP j).invariantSubalgebra := fun j ↦
    have := (htor j).smooth
    have := (htor j).faithfullyFlat
    Algebra.FiniteType.of_smooth_faithfullyFlat k (hP j).invariantSubalgebra
      (Localization.Away (b j))
  choose G hG using fun j ↦ (hft j).out
  choose N y hyInv hy using fun j (g : G j) ↦
    exists_pow_mul_eq_invariant hS (hb j) ((mem_invariantSubalgebra (hP j)).1
        (g : (hP j).invariantSubalgebra).2)
  -- a finitely generated stable algebra of invariants
  let s : Finset H := Finset.univ.image b ∪ Finset.univ.biUnion fun j ↦ Finset.univ.image (y j)
  have hsInv : ∀ z ∈ s, z ∈ Inv := fun z hz ↦ by
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact hbInv j
    · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hz
      exact (mem_invariantSubalgebra hS).2 (hyInv j g)
  let L : Subalgebra k H := Inv.map S
  have hLst : (RightComodule.self k H).IsStable (Subalgebra.toSubmodule L) := by
    rintro _ ⟨z, hz, rfl⟩
    refine (mem_range_rTensor_iff_contract _ _).2 fun φ ↦ ?_
    refine ⟨contractLeft (φ ∘ₗ HopfAlgebra.antipode k) z, (mem_invariantSubalgebra hS).2
      ((isEquivariant_contractLeft_subgroup π _).map_mem_invariants
        ((mem_invariantSubalgebra hS).1 hz)), ?_⟩
    have hnat : ∀ w : H ⊗[k] H, S (TensorProduct.lid k H
        ((φ ∘ₗ HopfAlgebra.antipode k).rTensor H w)) = TensorProduct.rid k H (φ.lTensor H
          (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
            (TensorProduct.comm k H H w))) := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a c => simp [S]
    exact (hnat (comul z)).trans (congrArg _ (congrArg _ (Hopf.comul_antipode (R := k) z).symm))
  choose W hmemW hfinW hstW using fun z : s ↦ (RightComodule.self k H).exists_finite_stable (S z)
  let V : Submodule k H := ⨆ z, W z ⊓ Subalgebra.toSubmodule L
  have hVfin : Module.Finite k V := by
    have : ∀ z, Module.Finite k (W z ⊓ Subalgebra.toSubmodule L : Submodule k H) := fun z ↦
      haveI := hfinW z
      Submodule.finiteDimensional_of_le (inf_le_left (a := W z))
    infer_instance
  let Q : Subalgebra k H := Algebra.adjoin k (V : Set H)
  have hQL : Q ≤ L := Algebra.adjoin_le fun x hx ↦
    (iSup_le fun z ↦ inf_le_right : V ≤ Subalgebra.toSubmodule L) hx
  have hQfg : Q.FG := by
    obtain ⟨t, ht⟩ := (Module.Finite.iff_fg.mp hVfin : V.FG)
    refine ⟨t, le_antisymm (Algebra.adjoin_mono fun x hx ↦ ?_) (Algebra.adjoin_le ?_)⟩
    · rw [← ht]
      exact Submodule.subset_span hx
    · rw [← ht]
      exact Algebra.span_le_adjoin k _
  have hQst : (RightComodule.self k H).IsStable (Subalgebra.toSubmodule Q) := by
    let R : Subalgebra k (H ⊗[k] H) := (Algebra.TensorProduct.map Q.val (AlgHom.id k H)).range
    have hV : V ≤ Subalgebra.toSubmodule (R.comap (Bialgebra.comulAlgHom k H)) :=
      iSup_le fun z x hx ↦ by
        obtain ⟨w, hw⟩ := (hstW z).inf hLst x hx
        refine ⟨(Submodule.inclusion (show W z ⊓ Subalgebra.toSubmodule L ≤
          Subalgebra.toSubmodule Q from fun a ha ↦ Algebra.subset_adjoin
            (Submodule.mem_iSup_of_mem z ha))).rTensor H w, ?_⟩
        show _ = comul x
        rw [show comul x = _ from hw.symm]
        clear hw
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul a c => rfl
    have hle : Q ≤ R.comap (Bialgebra.comulAlgHom k H) := Algebra.adjoin_le hV
    intro x hx
    obtain ⟨w, hw⟩ := hle hx
    refine ⟨w, Eq.trans ?_ hw⟩
    clear hw
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a c => rfl
  have hQs : ∀ z ∈ s, S z ∈ Q := fun z hz ↦ Algebra.subset_adjoin
    (Submodule.mem_iSup_of_mem (⟨z, hz⟩ : s) ⟨hmemW _, Subalgebra.mem_map.2 ⟨z, hsInv z hz, rfl⟩⟩)
  let Q' : Subalgebra k H := Q.map S
  have hQ'Inv : Q' ≤ Inv := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hQL hx
    exact (hSS z).symm ▸ hz
  have hQ's : ∀ z ∈ s, z ∈ Q' := fun z hz ↦ Subalgebra.mem_map.2 ⟨S z, hQs z hz, hSS z⟩
  let b' : Fin m → Q' := fun j ↦
    ⟨b j, hQ's _ (Finset.mem_union_left _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))⟩
  have hy' : ∀ j g, y j g ∈ Q' := fun j g ↦ hQ's _ (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ g)⟩))
  have hQ'inv : ∀ x ∈ Q', x ∈ (subgroupCoaction π).invariants := fun x hx ↦
    (mem_invariantSubalgebra hS).1 (hQ'Inv hx)
  choose f hf using fun j ↦ exists_algEquiv_invariants_away hS Q' hQ'inv
    (b' j).2 ⟨1, isUnit_one, hb j⟩ (hG j) fun g hg ↦
      ⟨N j ⟨g, hg⟩, y j ⟨g, hg⟩, hy' j _, hy j ⟨g, hg⟩⟩
  have hsmooth : ∀ j, Algebra.Smooth k (Localization.Away (b' j)) := fun j ↦ by
    have := (htor j).smooth
    have := (htor j).faithfullyFlat
    have : Algebra.FinitePresentation k (hP j).invariantSubalgebra :=
      Algebra.FinitePresentation.of_finiteType.1 (hft j)
    have : Algebra.Smooth k (Localization.Away (b j)) := Algebra.Smooth.comp k H _
    have : Algebra.Smooth k (hP j).invariantSubalgebra :=
      Algebra.Smooth.of_faithfullyFlat_source k _ (Localization.Away (b j))
    exact .of_equiv (f j).symm
  have hfr : ∀ j, Module.Flat Q' (Localization.Away (b j)) ∧ ∀ p : PrimeSpectrum Q',
      b' j ∉ p.asIdeal → p ∈ Set.range (PrimeSpectrum.comap (algebraMap Q' H)) := fun j ↦
    have := (htor j).faithfullyFlat
    flat_away_and_mem_range_comap Q' (b' j) _ (f j) (hf j)
  -- flatness of the group over the orbit
  have hflat : Module.Flat Q' H := by
    refine Module.flat_of_isLocalized_span H H (Set.range b) hspan
      (fun r ↦ Localization.Away (r : H))
      (fun r ↦ (IsScalarTower.toAlgHom H H (Localization.Away (r : H))).toLinearMap) fun r ↦ ?_
    obtain ⟨_, j, rfl⟩ := r
    exact (hfr j).1
  have hrange : ∀ (p : PrimeSpectrum Q') (j : Fin m), b' j ∉ p.asIdeal →
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap Q' H)) := fun p j ↦ (hfr j).2 p
  have hker : ∀ z, π z = 0 →
      z ∈ Ideal.span (Set.range fun x : Q' ↦ (x : H) - algebraMap k H (counit (x : H))) := by
    intro z hz
    obtain ⟨j, hj⟩ : ∃ j, counit (R := k) (b j) ≠ 0 := by
      by_contra! h
      have hle : Ideal.span (Set.range b) ≤ RingHom.ker (Bialgebra.counitAlgHom k H) :=
        Ideal.span_le.2 (Set.range_subset_iff.2 h)
      rw [hspan] at hle
      exact one_ne_zero ((map_one (Bialgebra.counitAlgHom k H)).symm.trans (hle Submodule.mem_top))
    exact mem_span_of_map_eq_zero π Q' (b' j).2 _ hj (htor j) (f j) (hf j) hz
  -- assemble
  have heq : ∀ x : Q, counit (R := k) (x : H) = counit (R := k) (S (x : H)) := fun x ↦
    (HopfAlgebra.counit_antipode (R := k) (x : H)).symm
  let q : Fin m → Q := fun j ↦
    ⟨S (b j), hQs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))⟩
  refine ⟨{
    Q := Q
    fg := hQfg
    isStable := hQst
    m := m
    q := q
    e := fun l j ↦ HopfAlgebra.antipode k (e j l)
    isComatrix := he.transpose_antipode
    comul_q := fun j ↦ ?_
    span_q := ?_
    ker_eq := le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.2 ?_)
    smooth := fun j ↦ ?_
    faithfullyFlat := fun A _ _ ψ hψ ↦ ?_ }⟩
  · show comul (HopfAlgebra.antipode k (b j)) = _
    rw [Hopf.comul_antipode, hbe, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [q, S]
  · rw [show (Set.range fun j ↦ (q j : H)) = S '' Set.range b from Set.range_comp S b,
      ← Ideal.map_span, hspan, Ideal.map_top]
  · have hz' : π (S z) = 0 := by
      show π (HopfAlgebra.antipode k z) = 0
      rw [map_antipode, show π z = 0 from hz, map_zero]
    rw [← hSS z]
    refine (Ideal.map_span S _).le.trans (Ideal.span_le.2 ?_) (Ideal.mem_map_of_mem S (hker _ hz'))
    rintro _ ⟨_, ⟨⟨_, x, hx, rfl⟩, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨⟨x, hx⟩, ?_⟩
    show x - algebraMap k H (counit x) = S (S x - algebraMap k H (counit (S x)))
    rw [map_sub, hSS, AlgHom.commutes, ← heq ⟨x, hx⟩]
  · rintro _ ⟨x, rfl⟩
    show π ((x : H) - algebraMap k H (counit (x : H))) = 0
    have h1 : π (HopfAlgebra.antipode k (x : H)) = algebraMap k H' (counit (R := k) (x : H)) :=
      (hπInv (S (x : H)) (hQ'Inv (Subalgebra.mem_map.2 ⟨_, x.2, rfl⟩))).trans
        (congrArg _ (heq x).symm)
    have h2 : π (x : H) = algebraMap k H' (counit (R := k) (x : H)) := by
      have h3 := congrArg (HopfAlgebra.antipodeAlgHom k H') h1
      rw [AlgHom.commutes] at h3
      rw [← h3, ← antipode_antipode_of_commRing (k := k) (π (x : H)), ← map_antipode π]
      rfl
    rw [map_sub, h2, AlgHomClass.commutes, sub_self]
  · let eQ : Q ≃ₐ[k] Q' := Subalgebra.equivMapOfInjective Q S hSinj
    have hmap : Submonoid.map eQ (Submonoid.powers (q j)) = Submonoid.powers (b' j) := by
      rw [Submonoid.map_powers]
      exact congrArg _ (Subtype.ext (hSS (b j)))
    have := hsmooth j
    exact .of_equiv (IsLocalization.algEquivOfAlgEquiv (A := k) (Localization.Away (q j))
      (Localization.Away (b' j)) eQ hmap).symm
  · let _ : Algebra Q' A := ψ.toAlgebra
    have : Module.Flat A (A ⊗[Q'] H) := inferInstance
    refine Module.FaithfullyFlat.of_comap_surjective fun p ↦ ?_
    refine Algebra.FiniteType.mem_range_comap_baseChange p ?_
    obtain ⟨j, hj⟩ : ∃ j, ψ (b' j) ∉ p.asIdeal := by
      by_contra! h
      refine p.2.ne_top (top_le_iff.1 (hψ.ge.trans (Ideal.span_le.2 ?_)))
      rintro _ ⟨j, rfl⟩
      show ψ ⟨S (q j : H), _⟩ ∈ p.asIdeal
      rw [show (⟨S (q j : H), _⟩ : Q') = b' j from Subtype.ext (hSS (b j))]
      exact h j
    exact hrange _ j hj

end LanglandsSpectral

import Canon.Lemmas.GaloisPresentation.Character
import Canon.Lemmas.PointedCenter.OfPointed
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.GradedProjection
import Canon.Lemmas.BraidRep.Basic
import Canon.TensorCat.Invertible

/-!
# Algebras that are the sum of the powers of an invertible object of degree a generator

Let `γ` be a grading of a fusion category by the cyclic group with `p` elements, `p` a prime,
`z` an object of degree the generator `1` and `A` an algebra whose underlying object is the sum
of the powers `z^j`, `j < p`.

* `TensorCat.exists_counit_of_bicone_tensorPow`: if `A` is connected, its part of degree `1` is
  the unit object, through the unit of the algebra: there is `ε₀ : A ⟶ 𝟙` with `η ≫ ε₀ = 𝟙` and
  `ε₀ ≫ η` the projection onto the part of degree `1`.
* `TensorCat.twistAt_ne_id_of_bicone_tensorPow`: if `z` is invertible, no twist of `A` by a
  non-trivial character of the grading group is the identity.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

/-- The `n`-th tensor power of an object of degree `g` has degree `g ^ n`. -/
theorem Grading.tensorPow_mem {G : Type*} [Group G] {C : Type u} [Category.{v} C]
    [Preadditive C] [MonoidalCategory C] (γ : Grading G C) {g : G} {X : C}
    (hX : γ.component g X) (n : ℕ) : γ.component (g ^ n) (BraidRep.tensorPow X n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact γ.unit_mem
  | succ n ih =>
    rw [pow_succ']
    exact γ.tensor_mem hX ih

variable (k : Type w) [Field k] {𝔇 : Type u} [Category.{v} 𝔇] [Preadditive 𝔇] [Linear k 𝔇]
  [MonoidalCategory 𝔇] [IsFusion k 𝔇] [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇]

omit [MonoidalLinear k 𝔇] in
/-- The part of degree `1` of a connected algebra that is the sum of the powers `z^j`, `j < p`,
of an object of degree a generator is the unit object, through the unit of the algebra. -/
theorem exists_counit_of_bicone_tensorPow (p : ℕ) (hp : p.Prime)
    (γ : Grading (Multiplicative (ZMod p)) 𝔇) {A : 𝔇} [MonObj A]
    (hconn : Module.finrank k (𝟙_ 𝔇 ⟶ A) = 1) (z : 𝔇)
    (hz : γ.component (Multiplicative.ofAdd 1) z)
    (b : Bicone fun j : Fin p => BraidRep.tensorPow z j) (hb : b.IsBilimit) (e : A ≅ b.pt) :
    ∃ ε₀ : A ⟶ 𝟙_ 𝔇, η[A] ≫ ε₀ = 𝟙 (𝟙_ 𝔇) ∧ ε₀ ≫ η[A] = γ.proj 1 A := by
  classical
  let i0 : Fin p := ⟨0, hp.pos⟩
  let v : 𝟙_ 𝔇 ⟶ A := b.ι i0 ≫ e.inv
  let r : A ⟶ 𝟙_ 𝔇 := e.hom ≫ b.π i0
  have hvr : v ≫ r = 𝟙 (𝟙_ 𝔇) := by
    change (b.ι i0 ≫ e.inv) ≫ e.hom ≫ b.π i0 = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact bicone_ι_π_self b i0
  have hproj : γ.proj 1 A = r ≫ v := by
    rw [Grading.proj_eq_decompositionProj γ
      (g := fun i : Fin p => Multiplicative.ofAdd (1 : ZMod p) ^ (i : ℕ))
      (fun i => γ.tensorPow_mem hz i) hb e 1, Grading.decompositionProj]
    have hmem : i0 ∈ Finset.univ.filter
        (fun i : Fin p => Multiplicative.ofAdd (1 : ZMod p) ^ (i : ℕ) = 1) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, pow_zero _⟩
    rw [Finset.sum_eq_single_of_mem i0 hmem]
    · change e.hom ≫ b.π i0 ≫ b.ι i0 ≫ e.inv = (e.hom ≫ b.π i0) ≫ b.ι i0 ≫ e.inv
      rw [Category.assoc]
    · intro i hi hne
      exfalso
      apply hne
      have h1 : Multiplicative.ofAdd (1 : ZMod p) ^ (i : ℕ) = 1 := (Finset.mem_filter.1 hi).2
      have h2 : ((i : ℕ) : ZMod p) = 0 := by
        rw [← ofAdd_nsmul, nsmul_one] at h1
        exact h1
      have h3 : p ∣ (i : ℕ) := (ZMod.natCast_eq_zero_iff _ _).1 h2
      exact Fin.ext (Nat.eq_zero_of_dvd_of_lt h3 i.2)
  have hunit : 𝟙 (𝟙_ 𝔇) ≠ 0 :=
    id_ne_zero_of_injective_algebraMap (IsFusion.unit_end (k := k) (C := 𝔇)).1
  have hv : v ≠ 0 := by
    intro h0
    apply hunit
    rw [← hvr, h0, zero_comp]
  have hη : η[A] ≠ 0 := by
    intro h0
    apply hv
    have h1 : 𝟙 A = (λ_ A).inv ≫ η[A] ▷ A ≫ μ[A] := by
      rw [MonObj.one_mul, Iso.inv_hom_id]
    have h2 : 𝟙 A = 0 := by
      rw [h1, h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
    rw [← Category.comp_id v, h2, comp_zero]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 hconn η[A]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hη
    rw [← hc, h0, zero_smul]
  refine ⟨c⁻¹ • r, ?_, ?_⟩
  · rw [← hc, Linear.smul_comp, Linear.comp_smul, hvr, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  · rw [← hc, Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, hproj]

omit [MonoidalLinear k 𝔇] in
/-- If an algebra contains an invertible object of degree a generator as a direct summand, none
of its twists by a non-trivial character of the grading group is the identity. -/
theorem twistAt_ne_id_of_bicone_tensorPow (p : ℕ) [NeZero p] (hp : p.Prime) {ζ : k}
    (hζ : ζ ^ p = 1) (hprim : IsPrimitiveRoot ζ p) (γ : Grading (Multiplicative (ZMod p)) 𝔇)
    {A : 𝔇} (z : 𝔇) (hz : γ.component (Multiplicative.ofAdd 1) z) (hinv : IsInvertible z)
    (b : Bicone fun j : Fin p => BraidRep.tensorPow z j) (e : A ≅ b.pt)
    {j : ZMod p} (hj : j ≠ 0) : γ.twistAt (gradingChar hζ j) A ≠ 𝟙 A := by
  intro h
  have hY : γ.component (Multiplicative.ofAdd 1) (BraidRep.tensorPow z 1) := by
    have h0 := γ.tensorPow_mem hz 1
    rwa [pow_one] at h0
  have hYne : 𝟙 (BraidRep.tensorPow z 1) ≠ 0 := by
    intro h0
    obtain ⟨Y, _, -, hη⟩ := hinv
    apply PointedCenter.id_ne_zero_of_tensor_iso_unit (asIso (η_ z Y)).symm
      (id_ne_zero_of_injective_algebraMap (IsFusion.unit_end (k := k) (C := 𝔇)).1)
    have h1 : 𝟙 z = (ρ_ z).inv ≫ 𝟙 (z ⊗ 𝟙_ 𝔇) ≫ (ρ_ z).hom := by
      rw [Category.id_comp, Iso.inv_hom_id]
    have h0' : 𝟙 (z ⊗ 𝟙_ 𝔇) = 0 := h0
    rw [h1, h0', zero_comp, comp_zero]
  have htw : γ.twistAt (gradingChar hζ j) (BraidRep.tensorPow z 1) =
      (gradingChar hζ j (Multiplicative.ofAdd 1) : k) • 𝟙 (BraidRep.tensorPow z 1) :=
    Grading.twist_app_of_mem γ _ hY
  let i1 : Fin p := ⟨1, hp.one_lt⟩
  let s : BraidRep.tensorPow z 1 ⟶ A := b.ι i1 ≫ e.inv
  let r : A ⟶ BraidRep.tensorPow z 1 := e.hom ≫ b.π i1
  have hsr : s ≫ r = 𝟙 _ := by
    change (b.ι i1 ≫ e.inv) ≫ e.hom ≫ b.π i1 = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact bicone_ι_π_self b i1
  have hnat : γ.twistAt (gradingChar hζ j) (BraidRep.tensorPow z 1) ≫ s =
      s ≫ γ.twistAt (gradingChar hζ j) A := ((γ.twist (gradingChar hζ j)).naturality s).symm
  rw [h, Category.comp_id, htw, Linear.smul_comp, Category.id_comp] at hnat
  have key : 𝟙 (BraidRep.tensorPow z 1) =
      (gradingChar hζ j (Multiplicative.ofAdd 1) : k) • 𝟙 (BraidRep.tensorPow z 1) := by
    rw [← hsr]
    conv_lhs => rw [← hnat]
    rw [Linear.smul_comp]
  have hc : (gradingChar hζ j (Multiplicative.ofAdd 1) : k) = 1 := by
    by_contra hne
    apply hYne
    have h0 : (1 - (gradingChar hζ j (Multiplicative.ofAdd 1) : k)) •
        𝟙 (BraidRep.tensorPow z 1) = 0 := by
      rw [sub_smul, one_smul, ← key, sub_self]
    exact (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  exact gradingChar_ofAdd_one_ne_one hζ hprim hj hc

end TensorCat

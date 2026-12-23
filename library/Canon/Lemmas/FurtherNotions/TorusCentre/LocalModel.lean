/-
Dual lattices with a free model over a flat local ring are free.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.DualLattice
import Canon.Lemmas.FurtherNotions.TorusCentre.LatticeContent
import Canon.Lemmas.StatementNotions.GenusOne.ProjectiveTrace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Local models of dual lattices

Let the order `E` act on the vector space `V` over `K`, and let `O` be a subring of `K`.  If the
action becomes one by matrices over a factorial flat local algebra `S` over `O`, and these matrices
are irreducible modulo each prime element of `S`, then the dual lattices of `V` over `O` are free at
the closed point of `S`.

The lattice generates the dual lattice over `S`, because `S` is flat, and this one is a multiple of
the standard lattice.

## Main result

* `FurtherNotions.TorusCentre.exists_basis_of_localModel`
-/

open Matrix Module
open StatementNotions.GenusOne (mem_span_of_mulVec_eq_zero)

namespace FurtherNotions.TorusCentre

section Descent

variable {O S : Type*} [CommRing O] [CommRing S] [IsLocalRing S] [Algebra O S] [Flat O S]

/-- If `x` is a multiple of `y` in a flat local algebra, then some multiple of `x` by an element
that becomes a unit there is a multiple of `y`. -/
theorem exists_isUnit_mul_eq {x y : O} {s : S} (h : algebraMap O S x = algebraMap O S y * s) :
    ∃ u w : O, IsUnit (algebraMap O S u) ∧ u * x = y * w := by
  have h1 := mem_span_of_mulVec_eq_zero (L := S) (of fun (_ : Unit) => ![x, -y]) (z := ![1, s]) (by
    ext
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h])
  by_contra! h2
  have h3 : ∀ v ∈ Submodule.span S ((fun v => algebraMap O S ∘ v) '' {v : Fin 2 → O |
      (of fun (_ : Unit) => ![x, -y]) *ᵥ v = 0}), v 0 ∈ IsLocalRing.maximalIdeal S := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨v, hv, rfl⟩ := hv
      refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => h2 (v 0) (v 1) hu ?_
      have h4 := congrFun hv ()
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one, Pi.zero_apply] at h4
      linear_combination h4
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem hv hw
    | smul a v _ hv => exact Ideal.mul_mem_left _ a hv
  exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal S).ne_top (h3 _ h1)

end Descent

/-- A set that spans the standard lattice over a local ring contains a basis. -/
theorem exists_isUnit_det_of_span_eq_top {S κ : Type*} [CommRing S] [IsLocalRing S] [Fintype κ]
    [DecidableEq κ] {M : Set (κ → S)} (hM : Submodule.span S M = ⊤) :
    ∃ y : κ → κ → S, (∀ k, y k ∈ M) ∧ IsUnit (of y).det := by
  let k := IsLocalRing.ResidueField S
  let π := IsLocalRing.residue S
  have h : Submodule.span k ((fun v => π ∘ v) '' M) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    choose w hw using fun i => IsLocalRing.residue_surjective (R := S) (v i)
    have h1 : w ∈ Submodule.span S M := hM ▸ Submodule.mem_top
    have h2 : v = π ∘ w := funext fun i => (hw i).symm
    rw [h2]
    clear h2 hw
    induction h1 using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero => exact (funext fun i => map_zero π : π ∘ (0 : κ → S) = 0) ▸ zero_mem _
    | add w w' _ _ hw hw' =>
      exact (funext fun i => map_add π _ _ : π ∘ (w + w') = π ∘ w + π ∘ w') ▸ add_mem hw hw'
    | smul a w _ hw =>
      exact (funext fun i => map_mul π _ _ : π ∘ (a • w) = π a • π ∘ w) ▸ Submodule.smul_mem _ _ hw
  let b := Basis.ofSpan h.ge
  have : Finite _ := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite ((linearIndepOn_empty k id).extend
    (Set.empty_subset ((fun v => π ∘ v) '' M)))
  let e := Fintype.equivOfCardEq (α := κ) (by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card])
  choose y hy hyb using fun i => Basis.ofSpan_subset h.ge ⟨e i, rfl⟩
  refine ⟨y, hy, (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_⟩
  have h1 : LinearIndependent k ((of y).map π).row :=
    (funext hyb : ((of y).map π).row = b ∘ e) ▸ b.linearIndependent.comp e e.injective
  rw [RingHom.map_det]
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 h1)).ne_zero

section Denominators

variable {R K S L : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  [Algebra.IsAlgebraic R K] {O : Subalgebra R K} [CommRing S] [IsLocalRing S] [Algebra O S]
  [Flat O S] [Field L] [Algebra S L] [FaithfulSMul S L] [Algebra K L]

/-- A fraction that becomes integral in a flat local algebra has a denominator that becomes a unit
there. -/
theorem exists_isUnit_mul_mem (hO : integralClosure R K ≤ O)
    (hKL : ∀ a : O, algebraMap K L a = algebraMap S L (algebraMap O S a)) {a : K} {s : S}
    (h : algebraMap K L a = algebraMap S L s) :
    ∃ u : O, IsUnit (algebraMap O S u) ∧ (u : K) * a ∈ O := by
  obtain ⟨r, hr, hra⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) a).exists_integral_multiple
  have hr0 : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2 hr
  obtain ⟨u, w, hu, huw⟩ := exists_isUnit_mul_eq (x := (⟨r • a, hO hra⟩ : O))
    (y := algebraMap R O r) (s := s) (FaithfulSMul.algebraMap_injective S L (by
      rw [map_mul, ← hKL, ← hKL, ← h, ← map_mul]
      exact congrArg (algebraMap K L) (Algebra.smul_def r a)))
  refine ⟨u, hu, ?_⟩
  have h1 : (u : K) * (r • a) = algebraMap R K r * w := congrArg Subtype.val huw
  rw [Algebra.smul_def, mul_left_comm] at h1
  rw [mul_left_cancel₀ hr0 h1]
  exact w.2

end Denominators

section Extension

variable {K V L κ : Type*} [Field K] [AddCommGroup V] [Module K V] [Field L] [Algebra K L]
  [Fintype κ] {J : V →ₗ[K] κ → L}

/-- A vector is determined by its products with a family that spans. -/
theorem eq_of_forall_dotProduct_eq (hJ : Submodule.span L (Set.range J) = ⊤) {p q : κ → L}
    (h : ∀ v, p ⬝ᵥ J v = q ⬝ᵥ J v) : p = q := by
  refine dotProduct_eq _ _ fun w => ?_
  have hw : w ∈ Submodule.span L (Set.range J) := hJ ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    exact h v
  | zero => simp
  | add v w _ _ hv hw => rw [dotProduct_add, dotProduct_add, hv, hw]
  | smul a w _ hw => rw [dotProduct_smul, dotProduct_smul, hw]

/-- A functional on a vector space over `K` is given by a vector over `L`. -/
theorem exists_forall_dotProduct_eq [FiniteDimensional K V]
    (hJ : Submodule.span L (Set.range J) = ⊤) (hκ : Fintype.card κ = finrank K V) (φ : Dual K V) :
    ∃ p : κ → L, ∀ v, p ⬝ᵥ J v = algebraMap K L (φ v) := by
  classical
  let b := (finBasis K V).reindex (Fintype.equivOfCardEq (α := Fin (finrank K V)) (β := κ)
    (by rw [hκ, Fintype.card_fin]))
  have hb : ⊤ ≤ Submodule.span L (Set.range fun k => J (b k)) := by
    rw [← hJ, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [← b.sum_repr v, map_sum]
    refine sum_mem fun k _ => ?_
    rw [map_smul, ← algebraMap_smul L]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank _ hb (by simp)
  let F : (κ → L) →ₗ[L] L := B.constr L fun k => algebraMap K L (φ (b k))
  refine ⟨fun k => F (Pi.single k 1), fun v => ?_⟩
  have h : F.restrictScalars K ∘ₗ J = Algebra.linearMap K L ∘ₗ φ := b.ext fun k => by
    have hB : B k = J (b k) := by simp [B]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← hB]
    simp only [F, Basis.constr_basis, Algebra.linearMap_apply]
  refine Eq.trans ?_ (LinearMap.congr_fun h v)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [LinearMap.pi_apply_eq_sum_univ, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  ext l
  simp [Pi.single_apply, eq_comm]

end Extension

section Generators

variable {R K V E S L κ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [FaithfulSMul R K] [Algebra.IsAlgebraic R K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Ring E] [Algebra R E] [Module.Finite R E] {O : Subalgebra R K} {ρ : E →+* End K V} {φ : Dual K V}
  [CommRing S] [Algebra O S] [Flat O S] [Field L] [Algebra S L] [FaithfulSMul S L] [Algebra K L]
  [Fintype κ]

/-- The dual lattice generates the dual lattice over a flat algebra. -/
theorem mem_span_image_dualLattice (hO : integralClosure R K ≤ O) (hφ : φ ≠ 0)
    (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e)
    (hspan : ∀ g : End K V, ∃ r : R, r ≠ 0 ∧ ∃ e, ρ e = algebraMap R K r • g)
    (hKL : ∀ a : O, algebraMap K L a = algebraMap S L (algebraMap O S a))
    {J : V →ₗ[K] κ → L} (hJ : Submodule.span L (Set.range J) = ⊤) {p : E → κ → L}
    (hp : ∀ e v, p e ⬝ᵥ J v = algebraMap K L (φ (ρ e v))) {w : κ → L}
    (hw : ∀ e, p e ⬝ᵥ w ∈ (algebraMap S L).range) :
    w ∈ Submodule.span S (J '' dualLattice O ρ φ) := by
  classical
  have hinjR := FaithfulSMul.algebraMap_injective R K
  have hinjS := FaithfulSMul.algebraMap_injective S L
  obtain ⟨b, e, hb⟩ := exists_basis_repr_eq hφ hspan
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := R) (M := E)
  choose s hs using hw
  obtain ⟨d, hd, hdm⟩ := Algebra.IsAlgebraic.exists_integral_multiples R
    (Finset.univ.image fun i : Fin n × Fin (finrank K V) => φ (ρ (c i.1) (b i.2)))
  replace hdm (i k) : d • φ (ρ (c i) (b k)) ∈ O :=
    hO (hdm _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, k))))
  have hd0 : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ hinjR).2 hd
  -- the coordinates of `w`
  have hw1 : w = ∑ k, s (e k) • J (b k) := by
    have hw2 : w ∈ Submodule.span L (Set.range J) := hJ ▸ Submodule.mem_top
    have hw3 : w = ∑ k, (p (e k) ⬝ᵥ w) • J (b k) := by
      clear hs
      induction hw2 using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v, rfl⟩ := hw
        nth_rw 1 [← b.sum_repr v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hp, hb, map_smul, algebraMap_smul]
      | zero => simp
      | add v w _ _ hv hw =>
        nth_rw 1 [hv, hw]
        simp only [dotProduct_add, add_smul, Finset.sum_add_distrib]
      | smul a w _ hw =>
        nth_rw 1 [hw]
        simp only [dotProduct_smul, smul_assoc, Finset.smul_sum]
    refine hw3.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [← hs, algebraMap_smul]
  let P : Matrix (Fin n) (Fin (finrank K V) ⊕ Fin n) O :=
    of fun i => Sum.elim (fun k => ⟨_, hdm i k⟩) (Pi.single i (-algebraMap R O d))
  have hz : P.map (algebraMap O S) *ᵥ Sum.elim (fun k => s (e k)) (fun i => s (c i)) = 0 := by
    ext i
    refine hinjS ?_
    have h1 : algebraMap S L (s (c i)) =
        ∑ k, algebraMap S L (s (e k)) * algebraMap K L (φ (ρ (c i) (b k))) := by
      rw [hs, hw1, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_smul, hp, Algebra.smul_def]
    have h2 : ∑ j, algebraMap O S ((Pi.single i (-algebraMap R O d) : Fin n → O) j) * s (c j) =
        -algebraMap O S (algebraMap R O d) * s (c i) := by
      rw [Finset.sum_eq_single i, Pi.single_eq_same, map_neg]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
      · exact fun h => (h (Finset.mem_univ i)).elim
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [map_apply, P, of_apply, Sum.elim_inl, Sum.elim_inr, h2]
    rw [map_add, map_sum, neg_mul, map_neg, map_mul, h1, ← hKL, Pi.zero_apply, map_zero,
      Finset.mul_sum, ← sub_eq_add_neg, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← hKL, mul_left_comm, ← map_mul, mul_comm]
    congr 2
    exact Algebra.smul_def _ _
  -- so `w` is a combination of vectors with coordinates in `O`
  let Ψ : (Fin (finrank K V) ⊕ Fin n → S) →ₗ[S] κ → L :=
    ∑ k, (LinearMap.proj (Sum.inl k)).smulRight (J (b k))
  have hΨ (z) : Ψ z = ∑ k, z (Sum.inl k) • J (b k) := by simp [Ψ]
  have hw4 := Submodule.apply_mem_span_image_of_mem_span Ψ (mem_span_of_mulVec_eq_zero P hz)
  rw [hΨ] at hw4
  simp only [Sum.elim_inl, ← hw1] at hw4
  refine Submodule.span_mono ?_ hw4
  rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩
  refine ⟨∑ k, (o (Sum.inl k) : K) • b k, mem_dualLattice_of_span_eq_top hsmul hc ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    have h1 : ∑ k, (⟨_, hdm i k⟩ : O) * o (Sum.inl k) - algebraMap R O d * o (Sum.inr i) = 0 := by
      rw [← Pi.zero_apply (M := fun _ => O) i, ← Set.mem_ofPred.1 ho, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, sub_eq_add_neg, ← neg_mul]
      refine congrArg _ (Eq.symm ?_)
      rw [Finset.sum_eq_single i]
      · simp [P]
      · intro j _ hj
        simp [P, Pi.single_eq_of_ne hj]
      · exact fun h => (h (Finset.mem_univ i)).elim
    have h2 : algebraMap R K d * φ (ρ (c i) (∑ k, (o (Sum.inl k) : K) • b k)) =
        algebraMap R K d * o (Sum.inr i) := by
      refine Eq.trans ?_ (congrArg Subtype.val (sub_eq_zero.1 h1))
      rw [map_sum, map_sum, Finset.mul_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_left_comm, mul_comm, ← Algebra.smul_def]
      rfl
    rw [mul_left_cancel₀ hd0 h2]
    exact (o (Sum.inr i)).2
  · rw [hΨ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ← algebraMap_smul L, hKL, algebraMap_smul]
    rfl

end Generators

/-- **Dual lattices with a local model are free**: here `J` compares the vector space with the model
over the fractions of `S`, and `T` are the matrices of the members of the order. -/
theorem exists_basis_of_localModel {R K V E S L κ : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Ring E] [Algebra R E] [Module.Finite R E] {O : Subalgebra R K}
    [IsNoetherianRing O] {ρ : E →+* End K V} {φ : Dual K V} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] [IsLocalRing S] [Algebra O S] [Flat O S] [Field L] [Algebra S L]
    [IsFractionRing S L] [Algebra K L] [Fintype κ] [DecidableEq κ]
    (hO : integralClosure R K ≤ O) (hφ : φ ≠ 0)
    (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e)
    (hspan : ∀ g : End K V, ∃ r : R, r ≠ 0 ∧ ∃ e, ρ e = algebraMap R K r • g)
    (hKL : ∀ a : O, algebraMap K L a = algebraMap S L (algebraMap O S a))
    (hκ : Fintype.card κ = finrank K V) (J : V →ₗ[K] κ → L)
    (hJ : Submodule.span L (Set.range J) = ⊤) (T : E → Matrix κ κ S)
    (hT : ∀ e v, J (ρ e v) = (T e).map (algebraMap S L) *ᵥ J v)
    (hdisc : ∀ q : S, Prime q → ∃ e : κ × κ → E,
      ¬ q ∣ (of fun i j => (T (e i) * T (e j)).trace).det) :
    ∃ (b : Basis κ K V) (u : O), IsUnit (algebraMap O S u) ∧ (∀ k, b k ∈ dualLattice O ρ φ) ∧
      ∀ v ∈ dualLattice O ρ φ, ∀ k, (u : K) * b.repr v k ∈ O := by
  have hinjS := IsFractionRing.injective S L
  have := (faithfulSMul_iff_algebraMap_injective S L).2 hinjS
  -- the functionals over `L`
  choose p hp using fun e => exists_forall_dotProduct_eq hJ hκ (φ ∘ₗ ρ e)
  replace hp (e v) : p e ⬝ᵥ J v = algebraMap K L (φ (ρ e v)) := hp e v
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := R) (M := E)
  have hpc (e) : p e ∈ Submodule.span S (Set.range fun b => p (c b)) := by
    have he : e ∈ Submodule.span R (Set.range c) := hc ▸ Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨b, rfl⟩ := he
      exact Submodule.subset_span ⟨b, rfl⟩
    | zero =>
      have h : p 0 = 0 := eq_of_forall_dotProduct_eq hJ fun v => by
        rw [hp, map_zero, LinearMap.zero_apply, map_zero, map_zero, zero_dotProduct]
      exact h ▸ zero_mem _
    | add e e' _ _ he he' =>
      have h : p (e + e') = p e + p e' := eq_of_forall_dotProduct_eq hJ fun v => by
        rw [add_dotProduct, hp, hp, hp, map_add, LinearMap.add_apply, map_add, map_add]
      exact h ▸ add_mem he he'
    | smul r e _ he =>
      have h : p (r • e) = algebraMap O S (algebraMap R O r) • p e :=
        eq_of_forall_dotProduct_eq hJ fun v => by
          rw [smul_dotProduct, hp, hp, hsmul, LinearMap.smul_apply, map_smul, smul_eq_mul, map_mul,
            Algebra.smul_def, ← hKL]
          rfl
      exact h ▸ Submodule.smul_mem _ _ he
  have hpT (e e') : p e ᵥ* (T e').map (algebraMap S L) = p (e * e') :=
    eq_of_forall_dotProduct_eq hJ fun v => by
      rw [← dotProduct_mulVec, ← hT, hp, hp, map_mul, Module.End.mul_apply]
  obtain ⟨f, hf0, hf⟩ := exists_forall_dotProduct_mem_iff (Set.range T) (fun q hq => by
      obtain ⟨e, he⟩ := hdisc q hq
      exact ⟨fun i => T (e i), fun i => ⟨e i, rfl⟩, he⟩) (fun b => p (c b)) (by
      by_contra! h
      have h1 : p 1 = 0 := by
        have h2 := hpc 1
        simp only [h] at h2
        exact (Submodule.mem_bot S).1 (Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; rfl) h2)
      refine hφ (LinearMap.ext fun v => (algebraMap K L).injective ?_)
      have h2 := hp 1 v
      rw [h1, zero_dotProduct, map_one, Module.End.one_apply] at h2
      rw [← h2, LinearMap.zero_apply, map_zero]) (by
      rintro _ ⟨e, rfl⟩ b
      rw [hpT]
      exact hpc _)
  have hfC {v : V} (hv : v ∈ dualLattice O ρ φ) (k) : f * J v k ∈ (algebraMap S L).range :=
    (hf (J v)).1 (fun b => by
      rw [hp]
      exact ⟨_, (hKL ⟨_, hv (c b)⟩).symm⟩) k
  -- the multiples of the lattice by `f` span the standard lattice
  let M : Set (κ → S) := {y | ∃ v ∈ dualLattice O ρ φ, ∀ k, algebraMap S L (y k) = f * J v k}
  have hM : Submodule.span S M = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have h1 := (hf fun k => f⁻¹ * algebraMap S L (y k)).2 fun k => ⟨y k, by field_simp⟩
    have h2 := mem_span_image_dualLattice hO hφ hsmul hspan hKL hJ hp fun e => by
      have he := hpc e
      generalize p e = q at he
      induction he using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨b, rfl⟩ := hq
        exact h1 b
      | zero => exact ⟨0, by simp⟩
      | add q q' _ _ hq hq' => rw [add_dotProduct]; exact add_mem hq hq'
      | smul a q _ hq =>
        rw [smul_dotProduct, Algebra.smul_def]
        exact mul_mem ⟨a, rfl⟩ hq
    suffices h3 : ∀ w ∈ Submodule.span S (J '' dualLattice O ρ φ),
        ∃ z ∈ Submodule.span S M, ∀ k, algebraMap S L (z k) = f * w k by
      obtain ⟨z, hz, hzy⟩ := h3 _ h2
      convert hz using 1
      exact funext fun k => hinjS (by rw [hzy]; field_simp)
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hv, rfl⟩ := hw
      choose z hz using hfC hv
      exact ⟨z, Submodule.subset_span ⟨v, hv, hz⟩, hz⟩
    | zero => exact ⟨0, zero_mem _, fun k => by simp⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨z, hz, h⟩ := hw
      obtain ⟨z', hz', h'⟩ := hw'
      exact ⟨z + z', add_mem hz hz', fun k => by simp [h, h', mul_add]⟩
    | smul a w _ hw =>
      obtain ⟨z, hz, h⟩ := hw
      exact ⟨a • z, Submodule.smul_mem _ _ hz, fun k => by
        simp [h, Algebra.smul_def, mul_left_comm]⟩
  obtain ⟨y, hyM, hy⟩ := exists_isUnit_det_of_span_eq_top hM
  choose v hv hvy using hyM
  have hy0 : ((of y).map (algebraMap S L)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (hy.map (algebraMap S L)).ne_zero
  have hcomb (g : κ → K) : (algebraMap K L ∘ g) ᵥ* (of y).map (algebraMap S L) =
      fun l => f * J (∑ k, g k • v k) l := by
    ext l
    simp only [vecMul, dotProduct, map_apply, of_apply, hvy, map_sum, map_smul, Function.comp_apply,
      Finset.sum_apply, Finset.mul_sum, Algebra.smul_def]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 := hcomb g
    rw [hg] at h1
    have h2 := congrFun (eq_zero_of_vecMul_eq_zero hy0 (h1.trans (by ext; simp))) k
    exact (algebraMap K L).injective (h2.trans (map_zero _).symm)
  let b := Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hκ).ge
  have hb (k) : b k = v k := by simp [b]
  have hden (w : V) (hw : w ∈ dualLattice O ρ φ) (k : κ) :
      ∃ u : O, IsUnit (algebraMap O S u) ∧ (u : K) * b.repr w k ∈ O := by
    choose z hz using hfC hw
    refine exists_isUnit_mul_mem (s := (z ᵥ* (of y)⁻¹) k) hO hKL (sub_eq_zero.1 ?_)
    refine congrFun (eq_zero_of_vecMul_eq_zero hy0 (v := (algebraMap K L ∘ b.repr w) -
      algebraMap S L ∘ (z ᵥ* (of y)⁻¹)) ?_) k
    have h1 : ∑ k, b.repr w k • v k = w := by simpa [hb] using b.sum_repr w
    rw [sub_vecMul, hcomb, h1, sub_eq_zero]
    ext l
    rw [← RingHom.map_vecMul, vecMul_vecMul, nonsing_inv_mul _ hy, vecMul_one, hz]
  obtain ⟨t, ht⟩ := fg_dualLattice (O := O) hφ hspan
  have htC (v) (hv : v ∈ t) : v ∈ dualLattice O ρ φ := ht ▸ Submodule.subset_span hv
  choose! u hu huv using hden
  refine ⟨b, ∏ v ∈ t, ∏ k, u v k, ?_, fun k => hb k ▸ hv k, fun v hv k => ?_⟩
  · simp only [map_prod]
    exact IsUnit.prod_iff.2 fun v hv => IsUnit.prod_iff.2 fun k _ => hu v (htC v hv) k
  rw [← ht] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw⟩ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ k, u v k) hv)
    rw [hw, MulMemClass.coe_mul, mul_right_comm]
    exact mul_mem (huv v (htC v hv) k) w.2
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add, Finsupp.add_apply, mul_add]
    exact add_mem hv hw
  | smul a v _ hv =>
    have h : b.repr (a • v) k = a * b.repr v k := by
      rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul]
      rfl
    rw [h, mul_left_comm]
    exact mul_mem a.2 hv

end FurtherNotions.TorusCentre

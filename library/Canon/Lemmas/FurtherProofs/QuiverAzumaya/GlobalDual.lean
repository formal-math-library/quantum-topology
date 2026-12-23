/-
Dual operators of the semi-invariants of a quantised quiver algebra from local ones.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.Lemmas.ShortProofs.QuiverFinite.SemiInvariantGenerators
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal
import Canon.Lemmas.Unicity.Density

/-!
# Dual operators over a basic open set

What holds near each point of a closed set of an affine variety where a function `f` is not zero
holds, by the Nullstellensatz, up to a power of `f`.  This is applied to the kernel of quantum
Frobenius and to the dual operators of the semi-invariants.

## Main definitions

* `FurtherProofs.QuiverAzumaya.dualIdeal N S r`: the functions for which combinations of the
  elements `r` are dual operators of `S` modulo `N`.

## Main results

* `FurtherProofs.QuiverAzumaya.mem_dualIdeal`: dual operators that are combinations of `r`.
* `FurtherProofs.QuiverAzumaya.exists_pow_mem`: the Nullstellensatz on a fibre of the moment map.
* `FurtherProofs.QuiverAzumaya.exists_pow_mul_mem`: the kernel of quantum Frobenius.
* `FurtherProofs.QuiverAzumaya.exists_global_dualOperators`: the dual operators.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver ReductiveDatum

namespace FurtherProofs.QuiverAzumaya

section Local

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι] {N : Submodule A A}
  {S : Set A} {r : ι → A}

/-- A multiple of a congruence. -/
theorem algebraMap_mul_sub_sum_mem {g : R} {y : A} {w : ι → R}
    (h : algebraMap R A g * y - ∑ i, algebraMap R A (w i) * r i ∈ N) (c : R) :
    algebraMap R A (c * g) * y - ∑ i, algebraMap R A (c * w i) * r i ∈ N := by
  convert N.smul_mem (algebraMap R A c) h using 1
  simp only [smul_eq_mul, mul_sub, Finset.mul_sum, map_mul, mul_assoc]

/-- Finitely many elements that are combinations of given ones near a point are so with one
denominator. -/
theorem exists_common_combination {m : Ideal R} [hm : m.IsPrime] {T : Set A} (hT : T.Finite)
    (h : ∀ y ∈ T, ∃ g ∉ m, ∃ w : ι → R,
      algebraMap R A g * y - ∑ i, algebraMap R A (w i) * r i ∈ N) :
    ∃ g ∉ m, ∀ y ∈ T, ∃ w : ι → R,
      algebraMap R A g * y - ∑ i, algebraMap R A (w i) * r i ∈ N := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2 h), by simp⟩
  | @insert y T _ _ ih =>
    obtain ⟨g, hg, hT⟩ := ih fun y hy => h y (.inr hy)
    obtain ⟨g', hg', w, hw⟩ := h y (.inl rfl)
    refine ⟨g * g', hm.mul_notMem hg hg', ?_⟩
    rintro y (rfl | hy)
    · exact ⟨_, algebraMap_mul_sub_sum_mem hw g⟩
    · obtain ⟨w, hw⟩ := hT y hy
      exact ⟨_, mul_comm g g' ▸ algebraMap_mul_sub_sum_mem hw g'⟩

variable (N S r) in
/-- The functions `g` such that combinations of the given elements are dual operators of `S`,
with values that add up to `g` times the argument. -/
def dualIdeal : Ideal R where
  carrier := {g | ∃ z : ι → ι → ι → R, ∀ s ∈ S,
    (∀ a, ∃ t, ∑ b, ∑ c, algebraMap R A (z a b c) * r b * s * r c - algebraMap R A t ∈ N) ∧
      ∑ a, (∑ b, ∑ c, algebraMap R A (z a b c) * r b * s * r c) * r a - algebraMap R A g * s ∈ N}
  zero_mem' := ⟨0, fun s _ => ⟨fun a => ⟨0, by simp⟩, by simp⟩⟩
  add_mem' := by
    rintro g g' ⟨z, hz⟩ ⟨z', hz'⟩
    refine ⟨z + z', fun s hs => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨t, ht⟩ := (hz s hs).1 a
      obtain ⟨t', ht'⟩ := (hz' s hs).1 a
      refine ⟨t + t', ?_⟩
      convert N.add_mem ht ht' using 1
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      abel
    · convert N.add_mem (hz s hs).2 (hz' s hs).2 using 1
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      abel
  smul_mem' := by
    rintro x g ⟨z, hz⟩
    refine ⟨fun a b c => x * z a b c, fun s hs => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨t, ht⟩ := (hz s hs).1 a
      refine ⟨x * t, ?_⟩
      convert N.smul_mem (algebraMap R A x) ht using 1
      simp only [smul_eq_mul, map_mul, mul_sub, Finset.mul_sum, mul_assoc]
    · convert N.smul_mem (algebraMap R A x) (hz s hs).2 using 1
      simp only [smul_eq_mul, map_mul, mul_sub, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- **Dual operators that are combinations of given elements.** -/
theorem mem_dualIdeal (hS : ∀ s ∈ S, ∀ y ∈ N, y * s ∈ N) {n : ℕ} {u : Fin n → A}
    {c e : Fin n → Fin n → A} (hu : ∀ k, ∀ y ∈ N, y * u k ∈ N)
    (he : ∀ k i, ∀ y ∈ N, y * e k i ∈ N) {g : R}
    (h : ∀ s ∈ S, (∀ k, ∃ t, ∑ i, c k i * s * e k i - algebraMap R A t ∈ N) ∧
      ∑ k, (∑ i, c k i * s * e k i) * u k - algebraMap R A g * s ∈ N)
    {G : R} {α : Fin n → ι → R} {β γ : Fin n → Fin n → ι → R}
    (hα : ∀ k, algebraMap R A G * u k - ∑ a, algebraMap R A (α k a) * r a ∈ N)
    (hβ : ∀ k i, algebraMap R A G * c k i - ∑ a, algebraMap R A (β k i a) * r a ∈ N)
    (hγ : ∀ k i, algebraMap R A G * e k i - ∑ a, algebraMap R A (γ k i a) * r a ∈ N) :
    G ^ 3 * g ∈ dualIdeal N S r := by
  refine ⟨fun a b c => ∑ k, ∑ i, α k a * (β k i b * γ k i c), fun s hs => ?_⟩
  let Y (k) : A :=
    ∑ i, (∑ b, algebraMap R A (β k i b) * r b) * s * ∑ c, algebraMap R A (γ k i c) * r c
  have hY (k) : algebraMap R A (G ^ 2) * ∑ i, c k i * s * e k i - Y k ∈ N := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine N.sum_mem fun i _ => ?_
    convert N.add_mem (N.smul_mem (algebraMap R A G) (he k i _ (hS s hs _ (hβ k i))))
      (N.smul_mem ((∑ b, algebraMap R A (β k i b) * r b) * s) (hγ k i)) using 1
    simp only [smul_eq_mul, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_assoc]
    module
  have hz (a) : ∑ b, ∑ c, algebraMap R A (∑ k, ∑ i, α k a * (β k i b * γ k i c)) * r b * s * r c =
      ∑ k, algebraMap R A (α k a) * Y k := by
    have hF (F : Fin n → Fin n → ι → ι → A) :
        ∑ b, ∑ c, ∑ k, ∑ i, F k i b c = ∑ k, ∑ i, ∑ b, ∑ c, F k i b c := by
      rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    simp only [Y, map_sum, Finset.sum_mul, Finset.mul_sum, hF]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc,
      smul_smul]
    exact congrArg (· • _) (by ring)
  simp only [hz]
  refine ⟨fun a => ?_, ?_⟩
  · choose t ht using (h s hs).1
    refine ⟨∑ k, α k a * (G ^ 2 * t k), ?_⟩
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine N.sum_mem fun k _ => ?_
    convert N.smul_mem (algebraMap R A (α k a))
      (N.sub_mem (N.smul_mem (algebraMap R A (G ^ 2)) (ht k)) (hY k)) using 1
    simp only [smul_eq_mul, map_mul, mul_sub]
    abel
  · have hr : ∑ a, (∑ k, algebraMap R A (α k a) * Y k) * r a =
        ∑ k, Y k * ∑ a, algebraMap R A (α k a) * r a := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Algebra.commutes, mul_assoc]
    have key (X Y U : Fin n → A) : ∑ k, Y k * U k - algebraMap R A (G ^ 3 * g) * s =
        algebraMap R A (G ^ 3) • (∑ k, X k * u k - algebraMap R A g * s) -
          ∑ k, (Y k • (algebraMap R A G * u k - U k) +
            algebraMap R A G • ((algebraMap R A (G ^ 2) * X k - Y k) * u k)) := by
      have h1 (k) : Y k • (algebraMap R A G * u k - U k) +
          algebraMap R A G • ((algebraMap R A (G ^ 2) * X k - Y k) * u k) =
            algebraMap R A (G ^ 3) * (X k * u k) - Y k * U k := by
        simp only [smul_eq_mul, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, smul_mul_assoc,
          mul_smul_comm, one_mul]
        module
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, ← Finset.mul_sum,
        smul_eq_mul, mul_sub, map_mul, mul_assoc]
      abel
    rw [hr, key]
    exact N.sub_mem (N.smul_mem _ (h s hs).2) (N.sum_mem fun k _ =>
      N.add_mem (N.smul_mem _ (hα k)) (N.smul_mem _ (hu k _ (hY k))))

end Local

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}

omit [Fintype Q.I₀] in
/-- A power of `f` lies in an ideal over that of the fibre that has an element not zero at each
point of the fibre where `f` is not zero. -/
theorem exists_pow_mem (ξ : Q.I₀ → ℂˣ) (f : FramedCoordinateRing ℂ Q d)
    (J : Ideal (FramedCoordinateRing ℂ Q d)) (hJ : reductionFibre ℓ ξ ≤ J)
    (h : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ reductionFibre ℓ ξ, x z = 0) → x f ≠ 0 →
      ∃ g ∈ J, x g ≠ 0) : ∃ M : ℕ, f ^ M ∈ J := by
  have : IsJacobsonRing (FramedCoordinateRing ℂ Q d) := isJacobsonRing_of_finiteType (A := ℂ)
  change f ∈ J.radical
  rw [J.radical_eq_jacobson, Ideal.jacobson, Submodule.mem_sInf]
  rintro m ⟨hJm, hm⟩
  obtain ⟨x, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  by_contra hf
  obtain ⟨g, hg, hxg⟩ := h x (fun z hz => hJm (hJ hz)) hf
  exact hxg (hJm hg)

omit [Fintype Q.I₀] in
/-- The kernel of quantum Frobenius on the fibre is killed by a power of `f`. -/
theorem exists_pow_mul_mem (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) (f : FramedCoordinateRing ℂ Q d)
    (h : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ reductionFibre ℓ ξ, x z = 0) → x f ≠ 0 →
      ∃ g, x g ≠ 0 ∧ ∀ z, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ →
        g * z ∈ reductionFibre ℓ ξ) :
    ∃ j : ℕ, ∀ z, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ →
      f ^ j * z ∈ reductionFibre ℓ ξ := by
  let J : Ideal (FramedCoordinateRing ℂ Q d) :=
    { carrier := {g | ∀ z, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ →
        g * z ∈ reductionFibre ℓ ξ}
      zero_mem' z _ := by rw [zero_mul]; exact Ideal.zero_mem _
      add_mem' hg hg' z hz := by rw [add_mul]; exact Ideal.add_mem _ (hg z hz) (hg' z hz)
      smul_mem' c g hg z hz := by
        rw [smul_eq_mul, mul_assoc]
        exact Ideal.mul_mem_left _ _ (hg z hz) }
  exact exists_pow_mem ξ f J (fun g hg z _ => Ideal.mul_mem_right _ _ hg) fun x hx hf =>
    (h x hx hf).imp fun _ hg => ⟨hg.2, hg.1⟩

/-- **Dual operators from local ones.** -/
theorem exists_global_dualOperators (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ} {m : ℕ}
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)
    (h₁ : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ reductionFibre ℓ ξ, x z = 0) →
      x (f : FramedCoordinateRing ℂ Q d) ≠ 0 →
      ∃ (n : ℕ) (u : Fin n → DetLocalizedQuantumQuiverAlgebra q Q d)
        (c e : Fin n → Fin n → DetLocalizedQuantumQuiverAlgebra q Q d)
        (g : FramedCoordinateRing ℂ Q d), x g ≠ 0 ∧
        (∀ k, u k ∈ QuantumGlModuleAlgebra.smallInvariantLifts
          q ξ) ∧
        (∀ k i, c k i ∈ QuantumGlModuleAlgebra.smallInvariantLifts
            q ξ ∧
          e k i ∈ QuantumGlModuleAlgebra.smallInvariantLifts
            q ξ) ∧
        ∀ r ∈ QuantumGlModuleAlgebra.smallInvariantLifts
            q ξ,
          (∀ k, ∃ z, ∑ i, c k i * r * e k i - frobeniusEmbedding Q d hℓ hℓ1 hq z ∈
            reductionIdeal q ξ) ∧
          ∑ k, (∑ i, c k i * r * e k i) * u k - frobeniusEmbedding Q d hℓ hℓ1 hq g * r ∈
            reductionIdeal q ξ)
    (h₂ : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ reductionFibre ℓ ξ, x z = 0) →
      x (f : FramedCoordinateRing ℂ Q d) ≠ 0 →
      ∀ a ∈ QuantumGlModuleAlgebra.smallInvariantLifts
        q ξ,
      ∃ g : FramedCoordinateRing ℂ Q d, x g ≠ 0 ∧ ∃ b ∈ Submodule.span ℂ
        {y | ∃ (z : FramedCoordinateRing ℂ Q d) (k : ℕ), ∃ r ∈ QuantumGlModuleAlgebra.semiInvariants
            (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
          y = frobeniusEmbedding Q d hℓ hℓ1 hq z * r},
        frobeniusEmbedding Q d hℓ hℓ1 hq g * a - b ∈ reductionIdeal q ξ) :
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → ℕ) (r : ι → DetLocalizedQuantumQuiverAlgebra q Q d)
      (M : ℕ) (z : ι → ι → ι → FramedCoordinateRing ℂ Q d),
      (∀ i, r i ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * K i)) ∧
      ∀ k, ∀ s ∈ QuantumGlModuleAlgebra.semiInvariants
          (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
        (∀ a, ∃ t, ∑ b, ∑ c, frobeniusEmbedding Q d hℓ hℓ1 hq (z a b c) * r b * s * r c -
          frobeniusEmbedding Q d hℓ hℓ1 hq t ∈ reductionIdeal q ξ) ∧
        ∑ a, (∑ b, ∑ c, frobeniusEmbedding Q d hℓ hℓ1 hq (z a b c) * r b * s * r c) * r a -
          frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ M * s ∈
            reductionIdeal q ξ := by
  let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  have hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      Fr z * a = a * Fr z := fun z a =>
    (Subalgebra.mem_center_iff.1 (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have hgl : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q) := fun w =>
    isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder
      ⟨hord ▸ hℓ1, hord ▸ hℓ, fun i => Nat.coprime_one_right _⟩
  obtain ⟨ι, _, K, r, N, -, hr, hgen⟩ :=
    ShortProofs.QuiverFinite.exists_semiInvariant_generators hℓ hℓ1 hq hgl hc f
  let := Fr.toRingHom.toAlgebra' hc
  let S : Set (DetLocalizedQuantumQuiverAlgebra q Q d) := {s | ∃ k : ℕ,
    s ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k)}
  have hSE : ∀ s ∈ S, s ∈ QuantumGlModuleAlgebra.smallInvariantLifts
      q ξ := fun s ⟨k, hs⟩ v =>
    ⟨(hs.2 v).1, fun p => (hs.2 v).2 p 1 one_ne_zero⟩
  suffices h : ∃ M, (f : FramedCoordinateRing ℂ Q d) ^ M ∈ dualIdeal (reductionIdeal q ξ) S r by
    obtain ⟨M, z, hz⟩ := h
    refine ⟨ι, inferInstance, K, r, M, z, hr, fun k s hs => ?_⟩
    have h := hz s ⟨k, hs⟩
    rw [map_pow] at h
    exact h
  refine exists_pow_mem (ℓ := ℓ) ξ _ _ (fun g hg => ⟨0, fun s hs => ⟨fun a => ⟨0, by simp⟩, ?_⟩⟩)
    fun x hx hf => ?_
  · have h0 : Fr g * s ∈ reductionIdeal q ξ := by
      rw [hc]
      exact Submodule.smul_mem _ s
        (ShortProofs.QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hg)
    convert Submodule.neg_mem _ h0 using 1
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_sub]
    rfl
  have hcomb : ∀ a ∈ QuantumGlModuleAlgebra.smallInvariantLifts
      q ξ,
      ∃ g ∉ RingHom.ker x, ∃ w : ι → FramedCoordinateRing ℂ Q d,
        Fr g * a - ∑ i, Fr (w i) * r i ∈ reductionIdeal q ξ := by
    intro a ha
    obtain ⟨g, hg, b, hb, hab⟩ := h₂ x hx hf a ha
    have hbw : ∃ w : ι → FramedCoordinateRing ℂ Q d,
        Fr (f : FramedCoordinateRing ℂ Q d) ^ N * b - ∑ i, Fr (w i) * r i ∈ reductionIdeal q ξ := by
      clear hab
      induction hb using Submodule.span_induction with
      | zero => exact ⟨0, by simp⟩
      | add y y' _ _ hy hy' =>
        obtain ⟨w, hw⟩ := hy
        obtain ⟨w', hw'⟩ := hy'
        refine ⟨w + w', ?_⟩
        convert Submodule.add_mem _ hw hw' using 1
        simp only [Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]
        abel
      | smul t y _ hy =>
        obtain ⟨w, hw⟩ := hy
        refine ⟨t • w, ?_⟩
        convert Submodule.smul_of_tower_mem _ t hw using 1
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub,
          Finset.smul_sum]
      | mem y hy =>
        obtain ⟨z, k, r', hr', rfl⟩ := hy
        obtain ⟨b', -, hb'⟩ := hgen k r' hr'
        have e : Fr (f : FramedCoordinateRing ℂ Q d) ^ N * (Fr z * r') -
            ∑ i, Fr (z * b' i) * r i = -(Fr z * (∑ i, Fr (b' i) * r i -
              Fr (f : FramedCoordinateRing ℂ Q d) ^ N * r')) := by
          simp only [mul_sub, neg_sub, map_mul, mul_assoc]
          rw [← mul_assoc, ← hc, mul_assoc]
          exact congrArg (_ - ·) (Finset.mul_sum _ _ _).symm
        exact ⟨fun i => z * b' i, e ▸ Submodule.neg_mem _ (Submodule.smul_mem _ (Fr z) hb')⟩
    obtain ⟨w, hw⟩ := hbw
    refine ⟨(f : FramedCoordinateRing ℂ Q d) ^ N * g, ?_, w, ?_⟩
    · rw [RingHom.mem_ker, map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero N hf) hg
    · convert Submodule.add_mem _
        (Submodule.smul_mem _ (Fr (f : FramedCoordinateRing ℂ Q d) ^ N) hab) hw using 1
      simp only [smul_eq_mul, mul_sub, map_mul, map_pow, mul_assoc]
      abel
  obtain ⟨n, u, c, e, g, hg, hu, hce, h⟩ := h₁ x hx hf
  have := RingHom.ker_isPrime x
  obtain ⟨G, hG, hT⟩ := exists_common_combination (N := reductionIdeal q ξ) (m := RingHom.ker x)
    (r := r) (T := Set.range u ∪ (Set.range (fun p : Fin n × Fin n => c p.1 p.2) ∪
      Set.range fun p : Fin n × Fin n => e p.1 p.2))
    ((Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _))) (by
      rintro _ (⟨k, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact hcomb _ (hu k)
      · exact hcomb _ (hce p.1 p.2).1
      · exact hcomb _ (hce p.1 p.2).2)
  choose α hα using fun k => hT (u k) (.inl ⟨k, rfl⟩)
  choose β hβ using fun k i => hT (c k i) (.inr (.inl ⟨(k, i), rfl⟩))
  choose γ hγ using fun k i => hT (e k i) (.inr (.inr ⟨(k, i), rfl⟩))
  refine ⟨G ^ 3 * g, mem_dualIdeal
    (fun s hs y hy => QuiverFrobenius.mul_mem_reductionIdeal (hSE s hs) hy)
    (fun k y hy => QuiverFrobenius.mul_mem_reductionIdeal (hu k) hy)
    (fun k i y hy => QuiverFrobenius.mul_mem_reductionIdeal (hce k i).2 hy)
    (fun s hs => h s (hSE s hs)) hα hβ hγ, ?_⟩
  rw [map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero 3 hG) hg

end FurtherProofs.QuiverAzumaya

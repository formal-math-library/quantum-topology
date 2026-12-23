/-
The quantum bangles and quantum bands of smooth laminations and the official ones.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Main
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Published2.MarkedSurface.QuantumBangle

/-!
# Quantum bangles and quantum bands of laminations

The proofs attach to an integer lamination elements of the algebra of links of a marked surface:
ordered products over its curves, normalised by a power of `v`.  The official elements live in the
skein algebra of marked tangles.  The isomorphism of the two algebras that sends a link to the class
of its lifts carries the quantum bangle and the quantum band of every lamination of the proofs to
the official quantum bangle and quantum band of its curves.

## Main results

* `Published2.Links.MarkedSurface.isWeightedClass_weightedImage`: the same for every rule by which
  loops enter the product.
* `Published2.Links.MarkedSurface.exists_algEquiv_quantumBangle`: quantum bangles and bands agree.
-/

noncomputable section

open Set Polynomial
open Canon.MarkedSurface
open Skein.MullerSkein.IsQuantumBracelet
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} (X : IntegerLamination S) {R : Type*} [CommRing R] {v : Rˣ}

/-- **The weighted products agree**: a homomorphism that sends a link to the class of its lifts
sends the product over the curves of a lamination, in which a loop of weight `a` enters by the
value of `p a`, to the official class of the lamination for this rule. -/
theorem isWeightedClass_weightedImage (p : ℕ → R[X]) (hS : S.BoundaryMarked)
    (ψ : MullerAlgebra S R v →ₐ[R] Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) R (v ^ 2))
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) =
      liftValue hS (Manifold.Orientation.ofOther S.orientation) v L)
    (hne : ∀ i j, i ≠ j → ¬ _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier)
      (X.component i) (X.component j)) :
    Published2.MarkedSurface.IsWeightedClass (Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) R v (fun z a => aeval z (p a)) X.weightedImage
      (ψ (X.quantumProduct R v p)) := by
  classical
  have hex := hasLiftExchange hS v
  refine ⟨⟨by simp, S.marked.finite_toSet, hS⟩, X.isIntegerLamination_weightedImage hne, ?_, ?_⟩
  · choose γ η r T hγ hT using X.exists_isBandOver hS
    refine ⟨_, _, X.numCurves, X.component, γ, η, r, T, ?_, fun i => ⟨hγ i, hT i⟩, rfl, rfl⟩
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 X.component_injective)
      (Finset.nodup_toList _)).2 fun C => ?_
    simp [List.mem_ofFn, IntegerLamination.support_weightedImage]
  rintro n y ⟨k, C, γ, η, r, T, hperm, hC, rfl, rfl⟩
  have hmem : ∀ j, ∃ i, C j = X.component i := fun j => by
    have h := hperm.mem_iff.1 (List.mem_ofFn.2 ⟨j, rfl⟩)
    rw [Finset.mem_toList, IntegerLamination.support_weightedImage, Finset.mem_image] at h
    obtain ⟨i, -, hi⟩ := h
    exact ⟨i, hi.symm⟩
  choose e he using hmem
  obtain rfl : C = fun j => X.component (e j) := funext he
  have he' : Function.Injective e := fun a b h =>
    List.nodup_ofFn.1 (hperm.nodup_iff.2 (Finset.nodup_toList _)) (congrArg X.component h)
  have hperm' : (List.ofFn (id : Fin X.numCurves → _)).Perm (List.ofFn e) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 Function.injective_id)
      (List.nodup_ofFn.2 he')).2 fun i => ?_
    simp only [List.mem_ofFn]
    refine ⟨fun _ => ?_, fun _ => ⟨i, rfl⟩⟩
    have h : X.component i ∈ X.weightedImage.support.toList := by
      simp [IntegerLamination.support_weightedImage]
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 (hperm.mem_iff.2 h)
    exact ⟨j, X.component_injective hj⟩
  -- the factor of a curve, by a band over it and by the link of the curve
  have hfac : ∀ j, (if X.component (e j) ∩ (S.marked : Set S.carrier) = ∅ then
      aeval (Skein.MullerSkein.mk (Manifold.Orientation.ofOther S.orientation) _ R (v ^ 2) (T j))
        (p (X.weightedImage (X.component (e j))))
      else Skein.MullerSkein.mk (Manifold.Orientation.ofOther S.orientation) _ R (v ^ 2) (T j) ^
        X.weightedImage (X.component (e j))) =
      ((v ^ (-((X.weight (e j) : ℤ) * selfExponent (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) (γ j) (η j))) : Rˣ) : R) • ψ (X.factor p (e j)) := fun j => by
    have hmk := X.mk_eq_smul_liftValue (R := R) hS hex (hC j).2 (hC j).1
    rw [← hψ] at hmk
    rw [X.weightedImage_component, IntegerLamination.factor]
    have hiff := X.component_inter_marked_eq_empty_iff (e j)
    cases hi : X.isArc (e j)
    · have hself : selfExponent (Manifold.Orientation.ofOther S.orientation)
          (S.marked : Set S.carrier) (γ j) (η j) = 0 :=
        if_neg fun h => X.notMem_marked_of_loop hi (hC j).1 (by simp) h.1
      rw [hself, neg_zero, zpow_zero, Units.val_one, one_smul] at hmk
      rw [if_pos (hiff.2 hi), hself, mul_zero, neg_zero, zpow_zero, Units.val_one, one_smul,
        cond_false, ← aeval_algHom_apply, hmk]
    · rw [if_neg fun h => Bool.noConfusion (hi.symm.trans (hiff.1 h)), hmk, cond_true,
        _root_.smul_pow, ← map_pow, map_pow (aeval _), aeval_X]
      refine congrArg (· • _) ?_
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, neg_mul, mul_comm]
  have hexp : exponent (Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier)
      (fun j => (X.weightedImage (X.component (e j)) : ℤ)) γ η =
      ∑ j, (X.weight (e j) : ℤ) * selfExponent (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) (γ j) (η j) -
        pairSum (fun a b => (X.weight a * X.weight b : ℤ) * X.pairTwist a b) (List.ofFn e) := by
    rw [exponent, pairSum_ofFn, Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by rw [X.weightedImage_component])
      (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [X.weightedImage_component, X.weightedImage_component,
      X.crossExponent_eq hS (he'.ne (Finset.mem_Ioi.1 hb).ne) (hC a).2 (hC a).1 (hC b).2 (hC b).1]
    ring
  simp only [hfac]
  rw [X.quantumProduct_eq_pairSum,
    twisted_prod_eq_of_perm _ (X.factor p) (fun a b hab => X.factor_mul_factor hS p hab)
      (fun a b hab => by rw [X.pairTwist_swap hS hab]; ring) hperm',
    map_smul, map_list_prod, List.map_map, List.map_ofFn, hexp]
  have hsmul := prod_map_zpow_smul v (fun j => -((X.weight (e j) : ℤ) *
    selfExponent (Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) (γ j)
      (η j))) (fun j => ψ (X.factor p (e j))) (List.ofFn id)
  simp only [List.map_ofFn, Function.comp_def, id, List.sum_ofFn, Finset.sum_neg_distrib] at hsmul
  rw [hsmul, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- A lamination has at most one class for a given rule by which loops enter the product. -/
theorem isWeightedClass_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {P : Set M}
    {F : Skein.MullerSkein o P R (v ^ 2) → ℕ → Skein.MullerSkein o P R (v ^ 2)} {μ : Set M →₀ ℕ}
    {x y : Skein.MullerSkein o P R (v ^ 2)}
    (hx : Published2.MarkedSurface.IsWeightedClass o P R v F μ x)
    (hy : Published2.MarkedSurface.IsWeightedClass o P R v F μ y) : x = y := by
  obtain ⟨n, z, hz⟩ := hx.2.2.1
  rw [hx.2.2.2 n z hz, hy.2.2.2 n z hz]

/-- **Quantum bangles and quantum bands agree.**  On a triangulated marked surface with its marked
points on the boundary there is an isomorphism of the algebra of links of the proofs with the
official skein algebra of marked tangles, which sends a link to the class of its lifts.  An element
is the quantum bangle, or the quantum band, of an integer lamination of the proofs exactly if its
image is the official quantum bangle, or quantum band, of the weighted curves of the lamination. -/
theorem exists_algEquiv_quantumBangle (hS : S.BoundaryMarked) (𝒯 : Canon.IdealTriangulation S)
    (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ ψ : MullerAlgebra S R v ≃ₐ[R] Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) R (v ^ 2),
      (∀ L, ψ (MullerAlgebra.mk R v L) =
        liftValue hS (Manifold.Orientation.ofOther S.orientation) v L) ∧
      ∀ (μ : IntegerLamination S) (x : MullerAlgebra S R v),
        (Published2.MarkedSurface.IsQuantumBangle (Manifold.Orientation.ofOther S.orientation)
          (S.marked : Set S.carrier) R v μ.weightedImage (ψ x) ↔ x = μ.quantumBangle R v) ∧
        (Published2.MarkedSurface.IsQuantumBand (Manifold.Orientation.ofOther S.orientation)
          (S.marked : Set S.carrier) R v μ.weightedImage (ψ x) ↔ x = μ.quantumBand R v) := by
  obtain ⟨ψ, hb, hψ⟩ := 𝒯.exists_bijective_algHom_liftValue hS v
  refine ⟨AlgEquiv.ofBijective ψ hb, hψ, fun μ x => ?_⟩
  have key := fun p => isWeightedClass_weightedImage μ p hS ψ hψ fun _ _ h =>
    μ.not_ambientIsotopic_component hS 𝒯 h
  have h₁ := key fun a => X ^ a
  simp only [map_pow, aeval_X] at h₁
  have h₂ : Published2.MarkedSurface.IsQuantumBand (Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) R v μ.weightedImage (ψ (μ.quantumBand R v)) := by
    refine Eq.subst (motive := fun F => Published2.MarkedSurface.IsWeightedClass _ _ R v F _ _)
      (funext₂ fun z a => ?_) (key fun a => Chebyshev.S R a)
    rw [← Chebyshev.map_S (algebraMap ℤ R), aeval_map_algebraMap]
    rfl
  exact ⟨⟨fun h => hb.1 (isWeightedClass_unique h h₁), fun h => h ▸ h₁⟩,
    fun h => hb.1 (isWeightedClass_unique h h₂), fun h => h ▸ h₂⟩

end Published2.Links.MarkedSurface

end

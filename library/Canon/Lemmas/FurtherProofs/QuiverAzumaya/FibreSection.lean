/-
Sections over base changes of the quantised algebra of a quiver.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FibreMap
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.ProjectiveFibre

/-!
# Sections over a base change

Let `B` be the base change of the quantised algebra of a quiver along a point with values in `T`.
A tangent vector at the point gives a self-extension of `B`.  If the point deforms in enough
directions, then every surjection of modules onto `B` that commutes with the moment matrices at some
vertices has a section that commutes with them.

## Main results

* `FurtherProofs.QuiverAzumaya.IsFibre.exists_deformation`: the self-extensions.
* `FurtherProofs.QuiverAzumaya.IsFibre.exists_section`: the sections.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius
open scoped DualNumber

namespace FurtherProofs.QuiverAzumaya

variable {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₀] [Fintype P.I₁]
  [LinearOrder P.I₁] {d : P.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ}
  {hq : IsPrimitiveRoot (q : ℂ) ℓ} {T B : Type} [CommRing T] [Algebra ℂ T] [Ring B] [Algebra ℂ B]
  [Algebra T B] {y : FramedCoordinateRing ℂ P d →ₐ[ℂ] T}
  {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B}

set_option backward.isDefEq.respectTransparency false in
/-- A tangent vector at the point gives a self-extension of the base change. -/
theorem IsFibre.exists_deformation (h : IsFibre hℓ hℓ1 hq y j)
    {y' : FramedCoordinateRing ℂ P d →ₐ[ℂ] T[ε]} (hy' : ∀ z, (y' z).fst = y z) :
    letI := Module.compHom B j.toRingHom
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (DetLocalizedQuantumQuiverAlgebra q P d) W)
      (ι : B →ₗ[DetLocalizedQuantumQuiverAlgebra q P d] W)
      (p : W →ₗ[DetLocalizedQuantumQuiverAlgebra q P d] B),
      Function.Injective ι ∧ Function.Surjective p ∧ Function.Exact ι p ∧
        ∀ z (c r : ℂ), y z = algebraMap ℂ T c → (y' z).snd = algebraMap ℂ T r → ∀ w,
          frobeniusEmbedding P d hℓ hℓ1 hq z • w =
            algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q P d) c • w +
              algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q P d) r • ι (p w) := by
  let := Module.compHom B j.toRingHom
  obtain ⟨W, _, _, _, j', hj'⟩ := exists_isFibre hℓ hℓ1 hq y'
  obtain ⟨p, hpj, hpT, hps, hpk⟩ := hj'.exists_map h (TrivSqZeroExt.fstHom ℂ T T)
    (AlgHom.ext hy') TrivSqZeroExt.fst_surjective
  let := Module.compHom W j'.toRingHom
  set e := algebraMap T[ε] W DualNumber.eps
  have hec : ∀ w, e * w = w * e := Algebra.commutes _
  have hp0 : ∀ w, p w = 0 ↔ ∃ w', w = e * w' := fun w => by
    rw [hpk]
    refine ⟨fun hw => ?_, ?_⟩
    · induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨r, hr, rfl⟩ := hw
        refine ⟨algebraMap T[ε] W (TrivSqZeroExt.inl r.snd), ?_⟩
        rw [← map_mul]
        refine congrArg _ (TrivSqZeroExt.ext ?_ ?_)
        · simpa using hr
        · simp
      | zero => exact ⟨0, (mul_zero e).symm⟩
      | add w w' _ _ hw hw' =>
        obtain ⟨u, rfl⟩ := hw
        obtain ⟨u', rfl⟩ := hw'
        exact ⟨u + u', (mul_add e u u').symm⟩
      | smul x w _ hw =>
        obtain ⟨u, rfl⟩ := hw
        exact ⟨x * u, by rw [smul_eq_mul, ← mul_assoc, ← hec, mul_assoc]⟩
    · rintro ⟨w', rfl⟩
      rw [hec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, DualNumber.fst_eps, rfl⟩)
  have he0 : ∀ w, e * w = 0 ↔ p w = 0 := fun w => by
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · let b := Module.Basis.mk hj'.linearIndependent hj'.span.ge
      have hw' : DualNumber.eps • w = 0 := (Algebra.smul_def _ _).trans hw
      have h0 : ∀ m, (b.repr w m).fst = 0 := fun m => by
        have := DFunLike.congr_fun (congrArg b.repr hw') m
        rw [map_smul, Finsupp.smul_apply, map_zero, Finsupp.zero_apply, smul_eq_mul] at this
        simpa using congrArg TrivSqZeroExt.snd this
      rw [← b.sum_repr w, map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [Algebra.smul_def, map_mul, hpT]
      exact (congrArg (algebraMap T B · * p (b m)) (h0 m)).trans (by rw [map_zero, zero_mul])
    · obtain ⟨w', rfl⟩ := (hp0 w).1 hw
      rw [← mul_assoc, ← map_mul, DualNumber.eps_mul_eps, map_zero, zero_mul]
  have hι : ∀ w, e * Function.surjInv hps (p w) = e * w := fun w => by
    rw [← sub_eq_zero, ← mul_sub, he0, map_sub, Function.surjInv_eq hps, sub_self]
  let ι : B →ₗ[DetLocalizedQuantumQuiverAlgebra q P d] W :=
    { toFun := fun b => e * Function.surjInv hps b
      map_add' := fun b b' => by
        obtain ⟨w, rfl⟩ := hps b
        obtain ⟨w', rfl⟩ := hps b'
        rw [← map_add, hι, hι, hι, mul_add]
      map_smul' := fun a b => by
        obtain ⟨w, rfl⟩ := hps b
        have : a • p w = p (j' a * w) := by
          rw [map_mul, hpj]
          rfl
        rw [this, hι, hι, ← mul_assoc, hec, mul_assoc]
        rfl }
  let pL : W →ₗ[DetLocalizedQuantumQuiverAlgebra q P d] B :=
    { toFun := p
      map_add' := map_add p
      map_smul' := fun a w => by
        show p (j' a * w) = j a * p w
        rw [map_mul, hpj] }
  refine ⟨W, inferInstance, inferInstance, ι, pL, fun b b' hb => ?_, hps, fun w => ?_,
    fun z c r hc hr w => ?_⟩
  · obtain ⟨w, rfl⟩ := hps b
    obtain ⟨w', rfl⟩ := hps b'
    have := (hι w).symm.trans (hb.trans (hι w'))
    rwa [← sub_eq_zero, ← mul_sub, he0, map_sub, sub_eq_zero] at this
  · refine (hp0 w).trans ⟨?_, ?_⟩
    · rintro ⟨w', rfl⟩
      exact ⟨p w', hι w'⟩
    · rintro ⟨b, rfl⟩
      exact ⟨_, rfl⟩
  · have e₁ : y' z = algebraMap ℂ T[ε] c + algebraMap ℂ T[ε] r * DualNumber.eps := by
      rw [TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.algebraMap_eq_inl']
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hy', hc]
      · simp [hr]
    show j' _ * w = j' _ * w + j' _ * (e * Function.surjInv hps (p w))
    rw [hι, hj'.frobenius, e₁, map_add, map_mul, hj'.algebraMap_algebraMap,
      hj'.algebraMap_algebraMap, add_mul, j'.commutes, j'.commutes, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Sections over a base change**: if the moment matrices at the vertices `v w` have the constant
values `ξ w ^ ℓ` at the point, and the point deforms in all directions that are traceless with these
weights, then every surjection onto the base change that commutes with the quantised moment matrices
at these vertices has a section that does. -/
theorem IsFibre.exists_section (h : IsFibre hℓ hℓ1 hq y j) {V : Type} [Fintype V] [DecidableEq V]
    {v : V → P.I₀} (hv : Function.Injective v) {ξ : V → ℂˣ}
    (hy : ∀ w i k, y (FramedCoordinateRing.momentMap ℂ P d (v w) i k) =
      algebraMap ℂ T (if i = k then (ξ w : ℂ) ^ ℓ else 0))
    (hdef : ∀ r : ∀ w, Matrix (Fin (d (v w))) (Fin (d (v w))) ℂ,
      ∑ w, ((ξ w : ℂ) ^ ℓ)⁻¹ * (r w).trace = 0 →
        ∃ y' : FramedCoordinateRing ℂ P d →ₐ[ℂ] T[ε], (∀ z, (y' z).fst = y z) ∧
          ∀ w i k, (y' (FramedCoordinateRing.momentMap ℂ P d (v w) i k)).snd =
            algebraMap ℂ T (r w i k))
    {M : Type} [AddCommGroup M] [Module (DetLocalizedQuantumQuiverAlgebra q P d) M]
    (hM : ∀ w i k (m : M), frobeniusEmbedding P d hℓ hℓ1 hq
        (FramedCoordinateRing.momentMap ℂ P d (v w) i k) • m =
      algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q P d)
        (if i = k then (ξ w : ℂ) ^ ℓ else 0) • m)
    (π : M →+ B) (hπ : Function.Surjective π)
    (hπc : ∀ (c : ℂ) m, π (algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q P d) c • m) = c • π m)
    (hπμ : ∀ w i k m, π (DetLocalizedQuantumQuiverAlgebra.momentMap q P d (v w) i k • m) =
      j (DetLocalizedQuantumQuiverAlgebra.momentMap q P d (v w) i k) * π m) :
    ∃ s : B →+ M, (∀ b, π (s b) = b) ∧
      (∀ (c : ℂ) b, s (c • b) = algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q P d) c • s b) ∧
      ∀ w i k b, s (j (DetLocalizedQuantumQuiverAlgebra.momentMap q P d (v w) i k) * b) =
        DetLocalizedQuantumQuiverAlgebra.momentMap q P d (v w) i k • s b := by
  choose N hN hNc using ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding (Q := P)
    (d := d) hℓ hℓ1 hq
  replace hN : ∀ v i j, N v (reflGen q _ i j) =
      DetLocalizedQuantumQuiverAlgebra.momentMap q P d v i j := fun v i j =>
    congrFun (congrFun (hN v) i) j
  replace hNc : ∀ v i j, N v (reflectionCoeff q _ ℓ i j) = frobeniusEmbedding P d hℓ hℓ1 hq
      (FramedCoordinateRing.momentMap ℂ P d v i j) := fun v i j =>
    congrFun (congrFun (hNc v) i) j
  let := Module.compHom B j.toRingHom
  have hj : ∀ (c : ℂ) (b : B),
      algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q P d) c • b = c • b := fun c b =>
    (congrArg (· * b) (j.commutes c)).trans (Algebra.smul_def c b).symm
  obtain ⟨s, hsπ, hsc, hsN⟩ := exists_section_of_tangent hℓ hℓ1 hq ξ (fun w => N (v w))
    (fun w w' h i k i' k' => by
      rw [hN, hN]
      exact commute_momentMap (hv.ne h) i k i' k')
    (F := B) (M := M)
    (fun w i k b => by
      rw [hNc]
      refine congrArg (· * b) ?_
      show j _ = j _
      rw [h.frobenius, hy, h.algebraMap_algebraMap, j.commutes])
    (fun w i k m => by
      rw [hNc]
      exact hM w i k m)
    (fun r hr => by
      obtain ⟨y', hy', hr'⟩ := hdef r hr
      obtain ⟨W, _, _, ι, p, hι, hp, hex, hW⟩ := h.exists_deformation hy'
      refine ⟨W, inferInstance, inferInstance, ι, p, hι, hp, hex, fun w i k x => ?_⟩
      rw [hNc]
      exact hW _ _ _ (hy w i k) (hr' w i k) x)
    π hπ (fun c m => (hπc c m).trans (hj c _).symm)
    (fun w i k m => by
      rw [hN]
      exact hπμ w i k m)
  refine ⟨s, hsπ, fun c b => ?_, fun w i k b => ?_⟩
  · rw [← hj]
    exact hsc c b
  · rw [← hN]
    exact hsN w i k b

end FurtherProofs.QuiverAzumaya

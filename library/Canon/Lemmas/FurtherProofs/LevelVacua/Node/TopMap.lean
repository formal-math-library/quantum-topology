/-
Highest forms at one branch of a node come from the top levels of modules.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.FiniteRepresentation
import Canon.Lemmas.FurtherProofs.LevelVacua.Node.Branch
import Canon.Lemmas.FurtherProofs.LevelVacua.TopLevel

/-!
# Highest forms and top levels

The functions at a new point act on the forms killed by those which vanish there, as the Lie
algebra.  A highest weight vector of this representation of finite dimension extends to a joint
form with the module of a label, and so it is the image of the highest vector under a map from the
top level of this module.

## Main definitions

* `LevelVacua.BranchForms`: the forms killed by the families which vanish at the new point.

## Main results

* `LevelVacua.pow_f_apply_eq_zero`: the relations of highest weight vectors.
* `LevelVacua.exists_topMap`: the map from the top level.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent Module FarTopology.ConformalBlocks

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData)

/-- A loop with the value one at zero acts on the top level as the constant one. -/
theorem op_eq_op_one {a : D.Label} {u : D.module a} (hu : u ∈ topSpace (D.rep a))
    {f : LaurentSeries ℂ} (hf : VanishesBelow 1 (f - HahnSeries.single 0 1)) (x : D.algebra) :
    op (D.rep a) f x u = op (D.rep a) 1 x u := by
  have h := mem_topSpace.1 hu _ hf x
  rwa [op, TensorProduct.sub_tmul, map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h

/-- The relations of an integrable module hold for highest weight vectors of finite-dimensional
representations. -/
theorem pow_f_apply_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (R : D.algebra →ₗ⁅ℂ⁆ End ℂ W) {θ : W} {n : ℕ} {i : D.index} (he : R (D.datum.gen.e i) θ = 0)
    (hh : R (D.datum.gen.h i) θ = (n : ℂ) • θ) : (R (D.datum.gen.f i) ^ (n + 1)) θ = 0 := by
  rcases eq_or_ne θ 0 with rfl | h0
  · rw [map_zero]
  · obtain ⟨m, hm, h⟩ := D.datum.gen.exists_nat_of_highest R h0 he hh
    rwa [Nat.cast_injective hm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : ι → D.Label)
  {O : Submodule ℂ (Option ι → LaurentSeries ℂ)}

/-- The forms killed by the families vanishing at the new point. -/
abbrev BranchForms (O : Submodule ℂ (Option ι → LaurentSeries ℂ)) : Type _ :=
  Dual ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸
    tupleRelations (fun i => D.rep (lab i)) (vanishingPart O 1))

/-- **Highest forms at a branch come from top levels.** -/
theorem exists_topMap (hO : IsExpansionIdeal O)
    (hfin : ∃ T : Submodule ℂ (⨂[ℂ] i, D.module (lab i)), T.FG ∧ T ⊔ Submodule.span ℂ
      {w | ∃ (c : O) (x : D.algebra) (v : ⨂[ℂ] i, D.module (lab i)), VanishesBelow 2 (newPart O c) ∧
        w = tupleAction (fun i => D.rep (lab i)) (oldPart O c) x v} = ⊤)
    (hjet : ∃ c ∈ O, VanishesBelow 2 (c none - HahnSeries.single (1 : ℤ) (1 : ℂ)))
    [FiniteDimensional ℂ (BranchForms D lab O)]
    {R : D.algebra →ₗ⁅ℂ⁆ End ℂ (BranchForms D lab O)} {c : O}
    (hc : VanishesBelow 1 (newPart O c - HahnSeries.single 0 1))
    (hR : ∀ x ψ t, R x ψ (Submodule.Quotient.mk t) =
      -ψ (Submodule.Quotient.mk (tupleAction (fun i => D.rep (lab i)) (oldPart O c) x t)))
    {θ : BranchForms D lab O} (h0 : θ ≠ 0) {w : D.index → ℂ}
    (hθ : ∀ i, R (D.datum.gen.e i) θ = 0 ∧ R (D.datum.gen.h i) θ = w i • θ) :
    ∃ (a : D.Label) (f : topSpace (D.rep a) →ₗ[ℂ] BranchForms D lab O),
      f (D.topVector a) = θ ∧ ∀ x u, f (topAction (D.rep a) x u) = R x (f u) := by
  choose n hn hpow using fun i =>
    D.datum.gen.exists_nat_of_highest R h0 (hθ i).1 (hθ i).2
  obtain rfl : w = fun i => (n i : ℂ) := funext hn
  set N := tupleRelations (fun i => D.rep (lab i)) (vanishingPart O 1)
  have hkill : ∀ (ψ : BranchForms D lab O) (d : O), VanishesBelow 1 (newPart O d) → ∀ x t,
      ψ (Submodule.Quotient.mk (tupleAction (fun i => D.rep (lab i)) (oldPart O d) x t)) = 0 :=
    fun ψ d hd x t => by
      have h : oldPart O d ∈ vanishingPart O 1 := ⟨d.1, d.2, hd, fun i => rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero N).2 (tupleAction_apply_mem_tupleRelations _ h x t),
        map_zero]
  have hborel : ∀ x ∈ D.datum.borel, R x θ = D.datum.weightForm (fun i => n i) x • θ := fun x hx =>
    AffineDatum.eqOn_borel (F := LinearMap.applyₗ θ ∘ₗ R.toLinearMap)
      (G := (D.datum.weightForm fun i => n i).smulRight θ)
      (fun x hx => D.datum.gen.apply_upper R (fun i => (hθ i).1) hx)
      (fun x hx => by simp [AffineDatum.weightForm_eq_zero _ hx])
      (fun i => (hθ i).2.trans (by simp [AffineDatum.weightForm_h])) hx
  have hpow' : ∀ x k t, (R x ^ k) θ (Submodule.Quotient.mk t) = (-1) ^ k * θ (Submodule.Quotient.mk
      ((tupleAction (fun i => D.rep (lab i)) (oldPart O c) x ^ k) t)) := fun x k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro t
      rw [pow_succ', Module.End.mul_apply, hR, ih, pow_succ, pow_succ, Module.End.mul_apply]
      ring
  have hblock : IsHighestBlock (fun i => D.rep (lab i)) O D.datum.borel
      (D.datum.weightForm fun i => n i) (θ ∘ₗ N.mkQ) := by
    refine ⟨fun d hd x => LinearMap.ext (hkill θ d hd x), fun d hd x hx => ?_⟩
    refine LinearMap.ext fun t => ?_
    have h1 := hkill θ (d - c) (by
      have h2 := hd.sub hc
      rwa [sub_sub_sub_cancel_right] at h2) x t
    rw [map_sub (oldPart O), map_sub (tupleAction _), LinearMap.sub_apply, LinearMap.sub_apply,
      Submodule.Quotient.mk_sub, map_sub, sub_eq_zero] at h1
    have h2 := hR x θ t
    rw [hborel x hx, ← h1] at h2
    exact (neg_eq_iff_eq_neg.2 h2).symm
  have hrel : ∀ i, (θ ∘ₗ N.mkQ) ∘ₗ
      (tupleAction (fun i => D.rep (lab i)) (oldPart O c) (D.datum.gen.f i) ^ (n i + 1)) = 0 := by
    refine fun i => LinearMap.ext fun t => ?_
    have h1 := hpow' (D.datum.gen.f i) (n i + 1) t
    rw [hpow, LinearMap.zero_apply, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  obtain ⟨a, -, Φ, ⟨hΦ, hΦv⟩, -⟩ := exists_jointBlock D lab hO hfin hjet
    (fun h => h0 (Submodule.linearMap_qext N h)) hblock fun i => ⟨c, hc, hrel i⟩
  have hann : ∀ u ∈ topSpace (D.rep a), Φ u ∈ N.dualAnnihilator := fun u hu => by
    rw [mem_dualAnnihilator_tupleRelations]
    rintro d ⟨e, he, he1, hed⟩ x
    have h1 := hΦ ⟨e, he⟩ x u
    rw [mem_topSpace.1 hu (newPart O ⟨e, he⟩) he1, map_zero, zero_add] at h1
    rwa [show d = oldPart O ⟨e, he⟩ from funext fun i => (hed i).symm]
  let f : topSpace (D.rep a) →ₗ[ℂ] BranchForms D lab O := N.dualQuotEquivDualAnnihilator.symm ∘ₗ
    (Φ ∘ₗ (topSpace (D.rep a)).subtype).codRestrict _ fun u => hann u.1 u.2
  refine ⟨a, f, Submodule.linearMap_qext N hΦv, fun x u =>
    Submodule.linearMap_qext N (LinearMap.ext fun t => ?_)⟩
  have h1 := LinearMap.congr_fun (hΦ c x u) t
  rw [op_eq_op_one D u.2 hc] at h1
  exact (eq_neg_of_add_eq_zero_left h1).trans (hR x (f u) t).symm

end LevelVacua

end

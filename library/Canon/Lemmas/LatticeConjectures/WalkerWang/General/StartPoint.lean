/-
Moving the starts of plaquette curves along the curves, for every theory.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Bridge
import Canon.Lemmas.LatticeConjectures.WalkerWang.Restart

/-!
# The start of a curve for an arbitrary braided theory

A net knows of its curves only which points they pass and in which direction. As a loop operator
on admissible configurations is a rescaled net, a start may be moved along its curve.

## Main results

* `LatticeConjectures.Modular.netOperator_restart`: the nets are the same.
* `LatticeConjectures.Modular.plaquetteOp_restart_forward`: so are the loop operators and
  plaquette operators on admissible vectors, and the ground space.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) {T : FusionTheory M}
  (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
  {start' : P → Γ.SidePoint L.mid L.corner}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Moved along their curves, the starts name the same curves and the same directions. -/
theorem pointLabel_restart {S : Type*} (hmid : ∀ p, (start' p).2.1 = false)
    (hfwd : ∀ p, ∃ n, L.next^[n] (L.start p) = start' p) (lab : P → S) :
    pointLabel (L.restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl) lab =
      pointLabel L lab ∧
    pointCurve (L.restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl) = pointCurve L := by
  have he : ∀ p x, EntersAt L.chord joinPoint start' p x ↔
      EntersAt L.chord joinPoint L.start p x := fun p x => L.exists_iterate_next_iff (hfwd p) x
  have hc : ∀ x, pointCurve (L.restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl) x =
      pointCurve L x := fun x => eq_pointCurve
    ((entersAt_pointCurve (L := L) x).imp (he _ _).2 (he _ _).2)
  refine ⟨funext fun x => Prod.ext (congrArg lab (hc x)) ?_, funext hc⟩
  simp only [pointLabel, isExit, hc]
  exact decide_eq_decide.2 ((iff_of_eq (congrArg
    (fun p => EntersAt L.chord joinPoint start' p (L.chord x)) (hc x))).trans (he _ _))

/-- The nets see the starts of the curves only in the directions. -/
theorem netOperator_restart (hmid : ∀ p, (start' p).2.1 = false)
    (hfwd : ∀ p, ∃ n, L.next^[n] (L.start p) = start' p) (act : P → Bool) (lab : P → M) :
    netOperator (T := T) (L.restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl) act lab B b =
      netOperator (T := T) L act lab B b := by
  obtain ⟨hl, hc⟩ := pointLabel_restart L hmid hfwd lab
  obtain ⟨tri, mid, corner, chord, start, h1, h2, h3, h4, h5, h6, h7⟩ := L
  dsimp only [PlaquetteCurves.restart] at *
  unfold netOperator netKernels netFamily netBundle vertexCups vertexWord cornerSheet cornerWord
    bundleWord selectPoints
  unfold vertexChord sheetPair sideWord edgeWord sideWord
  dsimp only
  generalize_proofs at *
  generalize hf : pointLabel (PlaquetteCurves.mk _ _ _ _ start' _ _ _ _ _ _ _) lab = f₁ at *
  generalize hg : pointCurve (PlaquetteCurves.mk _ _ _ _ start' _ _ _ _ _ _ _) = g₁ at *
  subst hl hc
  rfl

/-- Moving the start along the curve changes neither the plaquette operators on admissible
vectors nor, with them, the ground space. -/
theorem plaquetteOp_restart_forward (hmid : ∀ p, (start' p).2.1 = false)
    (hfwd : ∀ p, ∃ n, L.next^[n] (L.start p) = start' p) :
    let L' := L.restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl
    (∀ p s, (L'.loopOp T B b p s).toLinearMap * admissibleProjection T b =
        (L.loopOp T B b p s).toLinearMap * admissibleProjection T b) ∧
      (∀ p w, (∀ v, T.vertexProj Γ b v w = w) →
        L'.plaquetteOp T B b p w = L.plaquetteOp T B b p w) ∧
      L'.groundSpace T B b = L.groundSpace T B b := by
  classical
  intro L'
  have hl : ∀ p s, (L'.loopOp T B b p s).toLinearMap * admissibleProjection T b =
      (L.loopOp T B b p s).toLinearMap * admissibleProjection T b := fun p s => by
    rw [loopOp_mul_admissibleProjection_eq L.trivalent p s,
      loopOp_mul_admissibleProjection_eq L.trivalent p s, netOperator_restart L B b hmid hfwd]
  have hP : ∀ p w, (∀ v, T.vertexProj Γ b v w = w) →
      L'.plaquetteOp T B b p w = L.plaquetteOp T B b p w := fun p w hw => by
    have hs : ∀ s, L'.loopOp T B b p s w = L.loopOp T B b p s w := fun s => by
      have h := LinearMap.congr_fun (hl p s) w
      rwa [Module.End.mul_apply, Module.End.mul_apply,
        (admissibleProjection_apply_eq_iff T b w).2 hw] at h
    simp only [PlaquetteCurves.plaquetteOp, smul_apply, _root_.sum_apply, hs]
  refine ⟨hl, hP, Submodule.ext fun w => ?_⟩
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe]
  refine and_congr_right fun hw => forall_congr' fun p => ?_
  rw [hP p w hw]

end LatticeConjectures.Modular

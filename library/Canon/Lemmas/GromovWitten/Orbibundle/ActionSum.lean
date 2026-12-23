/-
Euler classes of linear actions on external sums of finitely many orbibundles.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ActionNatural

/-!
# Euler classes of external sums of a family

The multiplicative group acts by linear maps on finitely many orbibundles.  The Euler class of their
external sum is the product of the Euler classes.

## Main definitions

* `GromovWitten.Orbibundle.LinearAction.pi`: the action on an external sum.

## Main results

* `GromovWitten.Orbibundle.isFibrewise_of_centre`: maps that are linear isomorphisms on the fibres.
* `GromovWitten.Orbibundle.LinearAction.euler_pi`: the Euler class of an external sum.
-/

open Set AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten

/-- Polynomials pull back along two maps together. -/
theorem map_pullback_map {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (a : (ComplexCohomology Z)[X]) :
    (a.map (ComplexCohomology.pullback g).toRingHom).map (ComplexCohomology.pullback f).toRingHom =
      a.map (ComplexCohomology.pullback (g.comp f)).toRingHom :=
  (Polynomial.map_map ..).trans (congrArg (Polynomial.map · a) (RingHom.ext fun _ =>
    pullback_pullback ..))

namespace Orbibundle

/-- A map which is a linear isomorphism on the fibres at the centres of the charts is fibrewise. -/
theorem isFibrewise_of_centre {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] [Nonempty B]
    {D D' v v' : ℕ} {chart : B → OrbifoldChart D B} {chart' : B' → OrbifoldChart D' B'}
    {w : Fin v → ℕ} {w' : Fin v' → ℕ} {E : Orbibundle chart w} {F : Orbibundle chart' w'}
    {Φ : C(E.Total, F.Total)} {f : C(B, B')} (h : ∀ b, ∃ L : (Fin v → ℂ) ≃ₗ[ℂ] (Fin v' → ℂ), ∀ y,
      Φ ((E.chartAt b).toFun (0, y)) = (F.chartAt (f b)).toFun (0, L y)) : IsFibrewise E F f Φ where
  rank_eq := by
    obtain ⟨L, -⟩ := h (Classical.arbitrary B)
    simpa using L.finrank_eq
  proj_apply x := by
    obtain ⟨y, hy⟩ := E.exists_eq x
    obtain ⟨L, hL⟩ := h (E.proj x)
    rw [← hy, hL, (F.chartAt _).proj_apply 0 (F.chartAt _).zero_mem, F.apply_zero,
      (E.chartAt _).proj_apply 0 (E.chartAt _).zero_mem, E.apply_zero]
  isFibreLinear b u hu := by
    let c := (chart b).toFun u
    obtain ⟨A, hA⟩ := E.exists_linear b c u hu 0 (E.chartAt c).zero_mem (E.apply_zero c).symm
    obtain ⟨L, hL⟩ := h c
    exact ⟨f c, 0, (F.chartAt _).zero_mem, L.toLinearMap ∘ₗ A.toLinearMap,
      fun y => (congrArg Φ (hA y)).trans (hL _)⟩
  mem_range_zero x hx := by
    obtain ⟨y, hy⟩ := E.exists_eq x
    obtain ⟨L, hL⟩ := h (E.proj x)
    rw [← hy, hL, F.toFun_mem_range_zero (F.chartAt _).zero_mem, L.map_eq_zero_iff] at hx
    exact hy ▸ (E.toFun_mem_range_zero (E.chartAt _).zero_mem).2 hx

namespace LinearAction

/-- The action on an external sum of finitely many orbibundles. -/
def pi {N : ℕ} {B : Fin N → Type} [∀ i, TopologicalSpace (B i)] {D r : Fin N → ℕ}
    {chart : ∀ i, B i → OrbifoldChart (D i) (B i)} {w : ∀ i, Fin (r i) → ℕ}
    {E : ∀ i, Orbibundle (chart i) (w i)} (ρ : ∀ i, LinearAction (E i)) :
    LinearAction (Orbibundle.pi E) where
  act t x i := (ρ i).act t (x i)
  continuous_act := continuous_pi fun i => (ρ i).continuous_act.comp
    (f := fun p : ℂˣ × (∀ i, (E i).Total) => (p.1, p.2 i)) (by fun_prop)
  one_act x := funext fun i => (ρ i).one_act (x i)
  mul_act s t x := funext fun i => (ρ i).mul_act s t (x i)
  exists_linear b u hu t := by
    choose L hL using fun i => (ρ i).exists_linear (b i) _ (hu i trivial) t
    refine ⟨((piCoord r).trans (.piCongrRight L)).trans (piCoord r).symm, fun y => funext fun i =>
      (hL i _).trans (congrArg (fun y => ((E i).chartAt (b i)).toFun (_, y)) ?_)⟩
    exact (congrFun ((piCoord r).apply_symm_apply fun i => L i (piCoord r y i)) i).symm

/-- **The Euler class of an external sum** is the product of those of the summands. -/
theorem euler_pi : ∀ {N : ℕ} {B : Fin N → Type} [∀ i, TopologicalSpace (B i)]
    [∀ i, CompactSpace (B i)] [∀ i, Nonempty (B i)] {D r : Fin N → ℕ}
    {chart : ∀ i, B i → OrbifoldChart (D i) (B i)} {w : ∀ i, Fin (r i) → ℕ}
    {E : ∀ i, Orbibundle (chart i) (w i)} (ρ : ∀ i, LinearAction (E i)),
    (pi ρ).euler = (List.ofFn fun i => (ρ i).euler.map (ComplexCohomology.pullback
      ⟨fun x : ∀ i, B i => x i, continuous_apply i⟩).toRingHom).prod
  | 0, _, _, _, _, _, _, _, _, E, _ => (Orbibundle.pi E).euler_scaleAction
  | N + 1, B, _, _, _, _, r, _, w, E, ρ => by
    rw [List.ofFn_succ, List.prod_cons]
    let t : C(∀ i, B i, ∀ i : Fin N, B i.succ) := ⟨fun x i => x i.succ, by fun_prop⟩
    let T : C(∀ i, (E i).Total, ∀ i : Fin N, (E i.succ).Total) := ⟨fun x i => x i.succ, by fun_prop⟩
    have h : IsFibrewise (Orbibundle.pi E) ((E 0).prod (Orbibundle.pi fun i => E i.succ))
        (.prodMk ⟨fun x => x 0, continuous_apply 0⟩ t)
          (.prodMk ⟨fun x => x 0, continuous_apply 0⟩ T) := isFibrewise_of_centre fun b =>
      ⟨(piCoord r).toLinearEquiv ≪≫ₗ (Fin.consLinearEquiv ℂ fun i => Fin (r i) → ℂ).symm ≪≫ₗ
        (LinearEquiv.refl ℂ _).prodCongr (piCoord fun i => r i.succ).symm.toLinearEquiv ≪≫ₗ
          (splitCoord _ _).symm.toLinearEquiv, fun y => by
      have h := (splitCoord (r 0) (∑ i : Fin N, r i.succ)).apply_symm_apply (piCoord r y 0,
        (piCoord fun i => r i.succ).symm fun i => piCoord r y i.succ)
      refine Prod.ext ?_ (funext fun i => ?_)
      · exact congrArg (fun y => ((E 0).chartAt (b 0)).toFun (0, y)) (congrArg Prod.fst h).symm
      · refine congrArg (fun y => ((E i.succ).chartAt (b i.succ)).toFun (0, y)) ?_
        exact (congrFun ((piCoord fun i => r i.succ).apply_symm_apply fun i => piCoord r y i.succ)
          i).symm.trans (congrArg (fun z => piCoord (fun i => r i.succ) z.2 i) h.symm)⟩
    rw [← h.map_euler (ρ := pi ρ) (ρ₁ := (ρ 0).prod (pi fun i => ρ i.succ)) fun _ _ => rfl,
      euler_prod, euler_pi, Polynomial.map_mul, map_pullback_map, map_pullback_map]
    refine congrArg (_ * ·) ((map_list_prod (mapRingHom _) _).trans ?_)
    rw [List.map_ofFn]
    exact congrArg (fun l => List.prod (List.ofFn l)) (funext fun i => map_pullback_map ..)

end LinearAction

end Orbibundle

end GromovWitten

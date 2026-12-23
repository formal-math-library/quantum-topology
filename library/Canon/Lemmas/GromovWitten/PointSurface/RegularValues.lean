/-
Regular functions on a nodal Riemann surface with given values.
-/
import Canon.Lemmas.GromovWitten.PointSurface.Interpolation
import Canon.Lemmas.GromovWitten.PointSurface.RegularFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.MarkedTails

/-!
# Values of regular functions

On a part of a nodal Riemann surface there are functions without poles with a given order at one
point and zeros of high order at finitely many others.  So they take all values at finitely many
points, and the regular functions on the part separate its points, the two branches of a node
excepted.

## Main results

* `GromovWitten.LineCoordinate.exists_meromorphicOn_order_eq`: functions with given orders.
* `GromovWitten.LineCoordinate.exists_meromorphicOn_eqOn`: functions with given values.
* `GromovWitten.LineCoordinate.evalRegular_eq_iff`: the values at two points agree exactly if the
  points are equal or the branches of a node.
-/

open Set StableMappingClass.Moduli
open scoped Manifold

namespace GromovWitten.LineCoordinate

variable {n : ℕ} {N : NodalCurve n} (c : LineCoordinate N) {i : Fin 2}

/-- **Functions with given orders.**  On a part there is a function without poles with a given order
at one point and zeros of high order at finitely many others, which is zero on all components that
do not contain the point. -/
theorem exists_meromorphicOn_order_eq {T : Set N.carrier} (hT : T.Finite) (hTi : T ⊆ c.part i)
    {x : N.carrier} (hx : x ∈ c.part i) (hxT : x ∉ T) (r m : ℕ) :
    ∃ F : N.carrier → ℂ, RiemannSurface.MeromorphicOn F univ ∧
      RiemannSurface.order F x = (r : ℤ) ∧ (∀ y ∈ T, (m : ℤ) ≤ RiemannSurface.order F y) ∧
      (∀ y ∉ connectedComponent x, F y = 0) ∧
      ∀ y ∈ c.part i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y := by
  obtain ⟨p, hp, hpi⟩ := c.exists_order_neg i x
  have hpn : p ∉ c.part i := hpi.not_ge
  obtain ⟨F, h1, h2, h3, h4, h5, h6⟩ := exists_meromorphicOn_order_eq_of_pole hT hxT hp
    (fun h => hpn (h ▸ hx)) (fun h => hpn (hTi h)) r m
  refine ⟨F, h1, h2, h3, h4, fun y hy => h5 y ?_⟩
  by_cases hyx : y = x
  · rw [hyx, h2]
    exact_mod_cast r.cast_nonneg
  · exact h6 y (fun h => hpn (h ▸ hy)) hyx

/-- **Functions with given values.**  On a part there is a function without poles that has given
values at finitely many points. -/
theorem exists_meromorphicOn_eqOn {T : Set N.carrier} (hT : T.Finite) (hTi : T ⊆ c.part i)
    (v : N.carrier → ℂ) : ∃ F : N.carrier → ℂ, RiemannSurface.MeromorphicOn F univ ∧
      (∀ y ∈ c.part i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) ∧ EqOn F v T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ _ => MeromorphicAt.const 0 _, fun _ _ => mdifferentiableAt_const,
      eqOn_empty _ _⟩
  | @insert a T ha hT ih =>
    rw [insert_subset_iff] at hTi
    obtain ⟨F, h1, h2, h3⟩ := ih hTi.2
    obtain ⟨G, g1, g2, g3, -, g5⟩ := c.exists_meromorphicOn_order_eq hT hTi.2 hTi.1 ha 0 1
    have hGa : G a ≠ 0 := fun h => by
      have := (g1.order_pos_iff (g5 a hTi.1)).2 h
      simp [g2] at this
    have hG {y} (hy : y ∈ T) : G y = 0 :=
      (g1.order_pos_iff (g5 y (hTi.2 hy))).1 (zero_lt_one.trans_le (by exact_mod_cast g3 y hy))
    have hK : RiemannSurface.MeromorphicOn ((fun _ => (v a - F a) / G a) * G) univ := fun y _ =>
      (MeromorphicAt.const ((v a - F a) / G a) _).mul (g1 y trivial)
    have hm : RiemannSurface.MeromorphicOn (F + (fun _ => (v a - F a) / G a) * G) univ :=
      fun y _ => (h1 y trivial).add (hK y trivial)
    refine ⟨_, hm, fun y hy => (h2 y hy).add (mdifferentiableAt_const.mul (g5 y hy)),
      fun y hy => ?_⟩
    obtain rfl | hy := hy
    · simp [hGa]
    · simp [hG hy, h3 hy]

/-- **Regular functions separate points.**  The values at two points of a part agree exactly if the
points are equal or the two branches of a node. -/
theorem evalRegular_eq_iff {x y : c.part i} :
    evalRegular (N := N) x = evalRegular y ↔ x = y ∨ s(x.1, y.1) ∈ N.nodePairs := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · let v (z : N.carrier) : ℂ := if x.1 = z ∨ s(x.1, z) ∈ N.nodePairs then 1 else 0
    have hv {z w : N.carrier} (hzw : s(z, w) ∈ N.nodePairs)
        (hz : x.1 = z ∨ s(x.1, z) ∈ N.nodePairs) : x.1 = w ∨ s(x.1, w) ∈ N.nodePairs := by
      obtain rfl | hz := hz
      · exact .inr hzw
      · have := N.eq_of_mem_nodePairs hz hzw (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
        rw [Sym2.eq_swap, Sym2.congr_right] at this
        exact .inl this
    obtain ⟨F, h1, h2, h3⟩ := c.exists_meromorphicOn_eqOn (i := i)
      (T := (N.branchSet ∩ c.part i) ∪ {x.1, y.1})
      (((finite_range _).inter_of_left _).union (toFinite _))
      (union_subset inter_subset_right (pair_subset x.2 y.2)) v
    let f : regularFunctions N (c.part i) := ⟨fun z => F z, ⟨F, h1, fun z => ⟨h2 z z.2, rfl⟩⟩,
      fun z w hzw => by
        obtain ⟨hz, hw⟩ := mem_branchSet_of_mem_nodePairs hzw
        refine (h3 (.inl ⟨hz, z.2⟩)).trans (.trans ?_ (h3 (.inl ⟨hw, w.2⟩)).symm)
        exact if_congr ⟨hv hzw, hv (Sym2.eq_swap ▸ hzw)⟩ rfl rfl⟩
    have hf : F x = F y := congrArg (· f) h
    rw [h3 (.inr (mem_insert _ _)), h3 (.inr (mem_insert_of_mem _ rfl))] at hf
    by_contra hxy
    rw [← Subtype.coe_inj] at hxy
    simp [v, hxy] at hf
  · rintro (rfl | h)
    exacts [rfl, AlgHom.ext fun f => f.2.2 x y h]

end GromovWitten.LineCoordinate

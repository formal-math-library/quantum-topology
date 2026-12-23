/-
The complex points of a family of curves near a node are the family `x y = t`.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.FamilyNodes
import Canon.Lemmas.GromovWitten.BehrendFantechi.NodeChart
import Canon.Lemmas.GromovWitten.BehrendFantechi.SquareCompletion

/-!
# Charts of a family of curves near a node

Near a node of a fibre the complex points of a flat family of curves are the family `x y = t p` of
nodes over the base, where `t` is a continuous function of the point `p` of the base.  On each fibre
the coordinates `x` and `y` are holomorphic functions of two regular functions.

## Main results

* `GromovWitten.IsNodeFrame.exists_nodeChart`: the chart.
-/

open Filter Topology

noncomputable section

attribute [local instance] Algebra.pointTopology

namespace GromovWitten.IsNodeFrame

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra ℂ R] {x : R →ₐ[ℂ] ℂ}
  {s w : R}

/-- **Near a node of a fibre a family of curves is the family** `x y = t` of nodes. -/
theorem exists_nodeChart [Algebra ℂ A] [IsScalarTower ℂ A R] [IsNoetherianRing A]
    [Algebra.FiniteType A R] [Module.Flat A R] (h : IsNodeFrame A x s w) :
    ∃ (t : (A →ₐ[ℂ] ℂ) → ℂ) (e : OpenPartialHomeomorph (R →ₐ[ℂ] ℂ)
        {q : (Bool → ℂ) × (A →ₐ[ℂ] ℂ) // q.1 false * q.1 true = t q.2}),
      ContinuousAt t (x.comp (IsScalarTower.toAlgHom ℂ A R)) ∧ x ∈ e.source ∧ (e x).1.1 = 0 ∧
      ∀ y ∈ e.source, (e y).1.2 = y.comp (IsScalarTower.toAlgHom ℂ A R) ∧
        ∀ β, ∃ G : ℂ × ℂ → ℂ, DifferentiableAt ℂ G (y s, y w) ∧ ∀ y' ∈ e.source,
          y'.comp (IsScalarTower.toAlgHom ℂ A R) = y.comp (IsScalarTower.toAlgHom ℂ A R) →
            (e y').1.1 β = G (y' s, y' w) := by
  obtain ⟨M, D, e, hD, h2, hM, hx, he⟩ := h.exists_openPartialHomeomorph
  obtain ⟨m, t, V, hm0, ht0, hmt, hV⟩ := exists_square_completion (hD.mono fun q h => h.2.1)
    (hD.mono fun q h => h.2.2.2.differentiableAt) h2
  obtain ⟨e', he'₀, he'⟩ := exists_nodeChart_of_eq hm0 ht0 (hmt.mono fun p h => h.1) hV
  obtain ⟨N, hN, hNo, hN₀⟩ := mem_nhds_iff.1 hD
  have hc : Continuous fun y : R →ₐ[ℂ] ℂ => (y s, y.comp (IsScalarTower.toAlgHom ℂ A R)) :=
    (Algebra.continuous_apply_point s).prodMk Algebra.continuous_comp_toAlgHom
  have hex : (e x).1 = (0, 0, x.comp (IsScalarTower.toAlgHom ℂ A R)) := by
    rw [he x hx, h.apply_fst, h.apply_snd, hM, sub_zero]
  have key (y) (hy : y ∈ e.source) (hy' : e y ∈ e'.source) :
      let p := y.comp (IsScalarTower.toAlgHom ℂ A R)
      V (y s, p) ≠ 0 ∧ DifferentiableAt ℂ (fun s => V (s, p)) (y s) ∧
        (e' (e y)).1 = (fun b => y s - m p +
          (bif b then -1 else 1) * ((y w - M (y s, p)) / V (y s, p)), p) := by
    have := he' _ hy'
    rwa [he y hy] at this
  refine ⟨t, (e.trans e').restrOpen _ (hNo.preimage hc), hmt.self_of_nhds.2, ?_, ?_, fun y hy => ?_⟩
  · refine ⟨⟨hx, (he'₀ _ hex).1⟩, ?_⟩
    rwa [Set.mem_preimage, h.apply_fst]
  · exact congrArg Prod.fst (he'₀ _ hex).2
  · obtain ⟨h1, h2, h3⟩ := key y hy.1.1 hy.1.2
    refine ⟨congrArg Prod.snd h3, fun β => ?_⟩
    let p := y.comp (IsScalarTower.toAlgHom ℂ A R)
    refine ⟨fun q => q.1 - m p + (bif β then -1 else 1) * ((q.2 - M (q.1, p)) / V (q.1, p)), ?_,
      fun y' hy' e'' => ?_⟩
    · have h4 : DifferentiableAt ℂ (fun s => M (s, p)) (y s) := (hN hy.2).2.2.1.differentiableAt
      have h5 : DifferentiableAt ℂ (fun q : ℂ × ℂ => M (q.1, p)) (y s, y w) :=
        h4.comp (y s, y w) (f := Prod.fst) differentiableAt_fst
      have h6 : DifferentiableAt ℂ (fun q : ℂ × ℂ => V (q.1, p)) (y s, y w) :=
        h2.comp (y s, y w) (f := Prod.fst) differentiableAt_fst
      simp only [div_eq_mul_inv]
      exact (differentiableAt_fst.sub_const _).add
        (((differentiableAt_snd.sub h5).mul (h6.inv h1)).const_mul _)
    · have h4 := congrFun (congrArg Prod.fst (key y' hy'.1.1 hy'.1.2).2.2) β
      rw [e''] at h4
      exact h4

end GromovWitten.IsNodeFrame

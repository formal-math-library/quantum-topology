/-
Surgery on the great circle of the 3-sphere: the fundamental group of the result maps onto the
integers modulo the framing.  Surgery on a knot: the fundamental group of the result does not
depend on the tube; for the trefoil it is commutative exactly for the framings 5 and 7.
-/
import Canon.Lemmas.DehnSurgery.ConjugateCorePair
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Kirby.HopfSurgery
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.ZeroFramedSurgery
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TorusKnotMeridian
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# Surgery on the great circle: the framing read in the fundamental group

Let `T` be a tube of the great circle `x₂ = x₃ = 0` of the 3-sphere and let `n` be the linking
number of the great circle with the parallel of `T`.  The boundary of the trace along `T` is the
union of the exterior of `T` and of a new solid torus `D² × S¹`, whose meridian is glued to the
parallel of `T`.

The angle of the last two coordinates is a map of the complement of the great circle to the
unit circle.  Along the boundary torus it is `(a, b) ↦ a ^ n * b ^ q * exp (ψ (a, b))` with
`q = ±1` and `ψ` a continuous real function: it winds `n` times along the parallel and once along
the meridian of `T`.  So it extends to the complement of the core of the new solid torus, and
there it differs from the map `(a, b) ↦ b ^ q` of the open new solid torus by an `n`-th power
times a map with a logarithm.  By the theorem of Seifert and van Kampen the winding numbers of
these two maps, reduced modulo `n`, are a homomorphism of the fundamental group of the boundary
of the trace to the integers modulo `|n|`, and it takes the value `1`.

Hence for `|n| ≠ 1` the boundary of the trace is homeomorphic to no simply connected space:
surgery on the great circle gives the 3-sphere only for the framings `1` and `-1`.

## Main results

* `FundamentalGroup.exists_monoidHom_zmod_of_isOpen_union`: a homomorphism to the integers modulo
  `n` from two circle-valued maps on the pieces of an open cover that differ by an `n`-th power.
* `Knot.SphereTube.exists_torus_lift_linking`: the angle along the boundary torus of a tube of the
  great circle.
* `Kirby.exists_monoidHom_boundary_zmod`: the homomorphism of the fundamental group of the
  boundary of the trace to the integers modulo the framing.
* `Kirby.isEmpty_homeomorph_boundary_of_natAbs_sphereLinkingNumber_ne_one`,
  `Kirby.isEmpty_homeomorph_sphere_boundary_of_sphereLinkingNumber_ne`: for a framing other than
  `±1` the boundary of the trace is not simply connected, and is not the 3-sphere.

## Surgery on a knot: the group does not depend on the tube

Let `T₀` be a tube of a knot `K` of the 3-sphere that preserves orientation, with meridian `m`
and parallel `l`, and let `a` be the linking number of `K` with the parallel of `T₀`.  For every
tube `T` of `K`, whose parallel has linking number `f` with `K`, the fundamental group of the
boundary of the trace along `T` is the group of the knot modulo the normal closure of
`l * m ^ (f - a)` (`Kirby.Trace.exists_mulEquiv_quotient_normalClosure_of_homeomorph`): the tube
may be conjugated so as to preserve orientation, without changing its solid torus or its
parallel; the group of a surgery is the knot group modulo the slope; and the meridian and, up to
meridians, the parallel of a tube do not depend on the tube.  So boundaries of traces along two
tubes with the same linking number have isomorphic fundamental groups
(`Kirby.Trace.exists_fundamentalGroup_mulEquiv_of_homeomorph`).

## The trefoil

For the trefoil `T(2, 3)`, whose group is `⟨x, y | x² = y³⟩`, the parallel in the Clifford torus
is `x ^ 2` and has linking number `6` with the knot, and the meridian is `x ^ i * y ^ j` with `i`
odd and `j` prime to `3`.  So the fundamental group of the boundary of the trace along a tube
with linking number `f` is `⟨x, y | x² = y³, x ^ 2 * (x ^ i * y ^ j) ^ (f - 6)⟩`
(`Kirby.Trace.exists_mulEquiv_presentedGroup_of_homeomorph_trefoil`).  It is commutative for
`f = 5` and `f = 7` (`Kirby.Trace.mul_comm_of_homeomorph_boundary_trefoil`), and for no other
`f` (`Kirby.Trace.exists_mul_ne_mul_of_homeomorph_boundary_trefoil`), since it then maps onto a
quotient of the triangle group `(2, 3, f - 6)` that is not commutative.  In particular the
framings `5` and `-5` never give homeomorphic spaces: the result of surgery sees the sign of the
framing.

The attaching maps `(a, b) ↦ T i (arg a, b)` of the handles are written out, so that the file
does not depend on the definition of surgery on a framed link.
-/

open scoped Manifold ContDiff
open unitInterval Metric Set

/-! ### Continuity on disjoint unions and quotients -/

/-- A function on a disjoint union is continuous on a set as soon as its two parts are continuous
on the parts of the set. -/
theorem ContinuousOn.sumElim {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] {f : A → Y} {g : B → Y} {s : Set (A ⊕ B)}
    (hf : ContinuousOn f (Sum.inl ⁻¹' s)) (hg : ContinuousOn g (Sum.inr ⁻¹' s)) :
    ContinuousOn (Sum.elim f g) s := by
  rintro (a | b) hz
  · have h := hf a hz
    unfold ContinuousWithinAt at h ⊢
    rw [← Topology.IsOpenEmbedding.map_nhdsWithin_preimage_eq Topology.IsOpenEmbedding.inl,
      Filter.tendsto_map'_iff]
    exact h
  · have h := hg b hz
    unfold ContinuousWithinAt at h ⊢
    rw [← Topology.IsOpenEmbedding.map_nhdsWithin_preimage_eq Topology.IsOpenEmbedding.inr,
      Filter.tendsto_map'_iff]
    exact h

/-- A function on the source of a quotient map that is continuous on the preimage of an open set
`W` and constant on the fibres over `W` descends to a function that is continuous on `W`. -/
theorem Topology.IsQuotientMap.exists_continuousOn_comp_eq {S X Y : Type*} [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace Y] {q : S → X} (hq : Topology.IsQuotientMap q)
    {W : Set X} (hW : IsOpen W) {f : S → Y} (hf : ContinuousOn f (q ⁻¹' W))
    (hfib : ∀ z z', q z ∈ W → q z' = q z → f z' = f z) :
    ∃ g : X → Y, ContinuousOn g W ∧ ∀ z, q z ∈ W → g (q z) = f z := by
  have key : ∀ z, q z ∈ W → f (Function.surjInv hq.surjective (q z)) = f z := fun z hz =>
    hfib z _ hz (Function.surjInv_eq hq.surjective (q z))
  refine ⟨fun y => f (Function.surjInv hq.surjective y), ?_, key⟩
  rw [hq.continuousOn_isOpen_iff hW]
  exact hf.congr fun z hz => key z hz

/-- The map `a ↦ a / |a|` of the punctured plane to the unit circle, written as
`a ↦ exp (arg a)`, is continuous. -/
theorem Circle.continuousOn_exp_arg :
    ContinuousOn (fun a : ℂ => Circle.exp (Complex.arg a)) {a | a ≠ 0} := by
  have hind : Topology.IsInducing (Subtype.val : Circle → ℂ) := Topology.IsInducing.subtypeVal
  have h : ContinuousOn (fun a : ℂ => a / (‖a‖ : ℂ)) {a | a ≠ 0} :=
    continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun a ha => by
        have : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
        exact_mod_cast this
  refine hind.continuousOn_iff.2 (h.congr fun a ha => ?_)
  have hn : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  show ((Circle.exp (Complex.arg a) : Circle) : ℂ) = a / (‖a‖ : ℂ)
  rw [Circle.coe_exp, eq_div_iff hn, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I a

/-! ### A homomorphism to the integers modulo `n` -/

namespace FundamentalGroup

/-- **A homomorphism to a finite cyclic group from two circle-valued maps.**  Let the space `X`
be the union of two open path-connected subsets `U` and `V` with path-connected intersection.
Let `ρ` and `τ` be maps to the unit circle, continuous on `U` and on `V`, such that on `U ∩ V`
the map `ρ` is `τ` times the `n`-th power of a continuous map to the circle times the exponential
of a continuous real function.  Then there is a homomorphism from the fundamental group of `X`
to the integers modulo `n` that sends every loop in `U` to its winding number under `ρ`: if `Θ`
is a continuous logarithm of `ρ` along the loop with `Θ 1 = Θ 0 + 2πk`, the loop goes to `k`. -/
theorem exists_monoidHom_zmod_of_isOpen_union {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V)) {ρ τ α : X → Circle} {ψ : X → ℝ}
    (hρ : ContinuousOn ρ U) (hτ : ContinuousOn τ V) (hα : ContinuousOn α (U ∩ V))
    (hψ : ContinuousOn ψ (U ∩ V)) (n : ℤ)
    (hrel : ∀ x ∈ U ∩ V, ρ x = τ x * α x ^ n * Circle.exp (ψ x)) {x₀ : X} (hx₀U : x₀ ∈ U)
    (hx₀V : x₀ ∈ V) :
    ∃ h : FundamentalGroup X x₀ →* Multiplicative (ZMod n.natAbs),
      ∀ (γ : Path x₀ x₀) (Θ : C(I, ℝ)) (k : ℤ), (∀ s, γ s ∈ U) →
        (∀ s, Circle.exp (Θ s) = ρ (γ s)) → Θ 1 = Θ 0 + k * (2 * Real.pi) →
          h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
            Multiplicative.ofAdd (k : ZMod n.natAbs) := by
  let ρU : C(U, Circle) := ⟨U.domRestrict ρ, continuousOn_iff_continuous_domRestrict.1 hρ⟩
  let τV : C(V, Circle) := ⟨V.domRestrict τ, continuousOn_iff_continuous_domRestrict.1 hτ⟩
  let αW : C(↥(U ∩ V), Circle) :=
    ⟨(U ∩ V).domRestrict α, continuousOn_iff_continuous_domRestrict.1 hα⟩
  let ψW : C(↥(U ∩ V), ℝ) :=
    ⟨(U ∩ V).domRestrict ψ, continuousOn_iff_continuous_domRestrict.1 hψ⟩
  let toZ : Multiplicative ℤ →* Multiplicative (ZMod n.natAbs) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n.natAbs))
  let f : FundamentalGroup U ⟨x₀, hx₀U⟩ →* Multiplicative (ZMod n.natAbs) :=
    toZ.comp ((Circle.fundamentalGroupEquiv _).toMonoidHom.comp
      (FundamentalGroup.map ρU ⟨x₀, hx₀U⟩))
  let g : FundamentalGroup V ⟨x₀, hx₀V⟩ →* Multiplicative (ZMod n.natAbs) :=
    toZ.comp ((Circle.fundamentalGroupEquiv _).toMonoidHom.comp
      (FundamentalGroup.map τV ⟨x₀, hx₀V⟩))
  -- the values of the two homomorphisms from continuous logarithms
  have hf : ∀ (l : Path (⟨x₀, hx₀U⟩ : U) ⟨x₀, hx₀U⟩) (Θ : C(I, ℝ)) (k : ℤ),
      (∀ s, Circle.exp (Θ s) = ρ (l s)) → Θ 1 = Θ 0 + k * (2 * Real.pi) →
        f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
          Multiplicative.ofAdd (k : ZMod n.natAbs) := by
    intro l Θ k hΘ hk
    have h1 := (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map ρU.continuous) Θ hΘ k).2 hk
    show toZ (Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (l.map ρU.continuous)))) = _
    rw [h1]
    rfl
  have hg : ∀ (l : Path (⟨x₀, hx₀V⟩ : V) ⟨x₀, hx₀V⟩) (Θ : C(I, ℝ)) (k : ℤ),
      (∀ s, Circle.exp (Θ s) = τ (l s)) → Θ 1 = Θ 0 + k * (2 * Real.pi) →
        g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
          Multiplicative.ofAdd (k : ZMod n.natAbs) := by
    intro l Θ k hΘ hk
    have h1 := (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map τV.continuous) Θ hΘ k).2 hk
    show toZ (Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (l.map τV.continuous)))) = _
    rw [h1]
    rfl
  have hn0 : ((n : ℤ) : ZMod n.natAbs) = 0 :=
    (CharP.intCast_eq_zero_iff (ZMod n.natAbs) n.natAbs n).2 (Int.natAbs_dvd.2 dvd_rfl)
  -- the two homomorphisms agree on the loops of the intersection
  have hfg : ∀ c : FundamentalGroup ↥(U ∩ V) ⟨x₀, hx₀U, hx₀V⟩,
      f (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ c) =
        g (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ c) := by
    intro c
    induction c using Quotient.inductionOn with
    | _ l =>
      let lU : Path (⟨x₀, hx₀U⟩ : U) ⟨x₀, hx₀U⟩ :=
        l.map (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V))).continuous
      let lV : Path (⟨x₀, hx₀V⟩ : V) ⟨x₀, hx₀V⟩ :=
        l.map (ContinuousMap.inclusion (inter_subset_right (s := U) (t := V))).continuous
      obtain ⟨Θτ, hΘτ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (lV.map τV.continuous)
      obtain ⟨Θα, hΘα⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (l.map αW.continuous)
      have hl1 : l 1 = l 0 := by rw [l.target, l.source]
      obtain ⟨kτ, hkτ⟩ : ∃ k : ℤ, Θτ 1 = Θτ 0 + k * (2 * Real.pi) := by
        refine Circle.exp_eq_exp.1 ?_
        rw [hΘτ, hΘτ]
        simp
      obtain ⟨kα, hkα⟩ : ∃ k : ℤ, Θα 1 = Θα 0 + k * (2 * Real.pi) := by
        refine Circle.exp_eq_exp.1 ?_
        rw [hΘα, hΘα]
        simp
      let Θρ : C(I, ℝ) := ⟨fun s => Θτ s + n * Θα s + ψW (l s), by fun_prop⟩
      have hΘρ : ∀ s, Circle.exp (Θρ s) = ρ (lU s) := by
        intro s
        show Circle.exp (Θτ s + n * Θα s + ψW (l s)) = ρ (l s)
        rw [Circle.exp_add, Circle.exp_add, Circle.exp_intCast_mul, hΘτ, hΘα, hrel _ (l s).2]
        rfl
      have hkρ : Θρ 1 = Θρ 0 + (kτ + n * kα : ℤ) * (2 * Real.pi) := by
        show Θτ 1 + n * Θα 1 + ψW (l 1) = Θτ 0 + n * Θα 0 + ψW (l 0) + _
        rw [hkτ, hkα, hl1]
        push_cast
        ring
      have h1 := hf lU Θρ _ hΘρ hkρ
      have h2 := hg lV Θτ kτ (fun s => hΘτ s) hkτ
      show f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lU)) =
        g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lV))
      rw [h1, h2]
      congr 1
      push_cast
      rw [hn0, zero_mul, add_zero]
  obtain ⟨h, ⟨hhf, -⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hUVc
    hx₀U hx₀V f g hfg
  refine ⟨h, fun γ Θ k hγ hΘ hk => ?_⟩
  have h1 := hf (γ.subtypeMk hγ) Θ k (fun s => hΘ s) hk
  rw [← hhf] at h1
  exact h1

end FundamentalGroup

/-! ### The angle along the boundary torus of a tube -/

namespace Knot.SphereTube

/-- For every tube `T` of the great circle, the angle of the last two coordinates along the
boundary torus is `exp (n u + q v + Ψ (u, v))`, where `n` is the linking number of the great
circle with the parallel of `T`, the integer `q` is `1` or `-1`, and `Ψ` is a continuous function
of the plane of period `2π` in each variable. -/
theorem exists_lift_tubeAngle_linking (T : Tube greatCircle) :
    ∃ (Ψ : C(ℝ × ℝ, ℝ)) (q : ℤ), (q = 1 ∨ q = -1) ∧
      (∀ u v, Ψ (u + 2 * Real.pi, v) = Ψ (u, v)) ∧ (∀ u v, Ψ (u, v + 2 * Real.pi) = Ψ (u, v)) ∧
        ∀ u v, Circle.exp (((T.corePair 0).sphereLinkingNumber 0 1 : ℤ) * u + q * v + Ψ (u, v)) =
          tubeAngle T (u, v) := by
  obtain ⟨Φ, p, hΦ, hp⟩ := exists_lift_tubeAngle_add T
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hQ : ∀ x : ℝ × ℝ, Circle.exp (Φ (x.1, x.2 + 2 * Real.pi)) = Circle.exp (Φ x) := by
    intro x
    rw [hΦ, hΦ, tubeAngle_apply, tubeAngle_apply]
    have h : Complex.exp (((x.2 + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((x.2 : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [h]
  obtain ⟨q, hq⟩ := Circle.exists_int_forall_eq_add
    (f := fun x : ℝ × ℝ => Φ (x.1, x.2 + 2 * Real.pi)) (g := Φ)
    (Φ.continuous.comp (by fun_prop)) Φ.continuous hQ
  -- the period in the first variable is the linking number
  have hpn : p = (T.corePair 0).sphereLinkingNumber 0 1 := by
    have h1 := groupEquivOfEq_parallelLoop_eq_sphereLinkingNumber T
    rw [Sphere3.groupEquivOfEq_mk] at h1
    let Θ : C(I, ℝ) := ⟨fun s => Φ (2 * Real.pi * s, 0), by fun_prop⟩
    have hΘ : ∀ s, Circle.exp (Θ s) = Sphere3.toCircle
        (((T.parallelLoop 0).map (Sphere3.complHomeomorph (range_greatCircle 0)).continuous)
          s) := by
      intro s
      show Circle.exp (Φ (2 * Real.pi * s, 0)) = _
      rw [hΦ, tubeAngle_apply]
      congr 1
      apply Subtype.ext
      show T 0 (2 * Real.pi * s, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) =
        T 0 (2 * Real.pi * s, 1)
      simp
    have h2 : Sphere3.fundamentalGroupGreatCircleCompl _
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((T.parallelLoop 0).map (Sphere3.complHomeomorph (range_greatCircle 0)).continuous))) =
        Multiplicative.ofAdd p := by
      refine (Sphere3.fundamentalGroupGreatCircleCompl_eq_iff _ Θ hΘ p).2 ?_
      show Φ (2 * Real.pi * ((1 : I) : ℝ), 0) =
        Φ (2 * Real.pi * ((0 : I) : ℝ), 0) + p * (2 * Real.pi)
      have h := hp 0 0
      simpa using h
    rw [h2] at h1
    exact Multiplicative.ofAdd.injective h1
  -- the period in the second variable is the integer of the meridian
  have hq1 : q = 1 ∨ q = -1 := by
    let x₀ : greatCircle.complement := ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩
    let γ : Path x₀ x₀ :=
      { toFun := fun s => ⟨T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)),
          T.mem_complement 0 0 (Complex.exp_ne_zero _)⟩
        continuous_toFun := Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _
        source' := by
          apply Subtype.ext
          show T 0 (0, Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) = T 0 (0, 1)
          simp
        target' := by
          apply Subtype.ext
          show T 0 (0, Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I)) = T 0 (0, 1)
          simp [Complex.exp_two_pi_mul_I] }
    let Θ : C(I, ℝ) := ⟨fun s => Φ (0, 2 * Real.pi * s), by fun_prop⟩
    have hΘ : ∀ s, Circle.exp (Θ s) = Sphere3.toCircle
        ((γ.map (Sphere3.complHomeomorph carrier_greatCircle).continuous) s) := by
      intro s
      show Circle.exp (Φ (0, 2 * Real.pi * s)) = _
      rw [hΦ, tubeAngle_apply]
      congr 1
      apply Subtype.ext
      show T 0 (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)) =
        T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))
      push_cast
      rfl
    have h2 : groupEquiv x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd q := by
      refine (Sphere3.fundamentalGroupGreatCircleCompl_eq_iff
        (γ.map (Sphere3.complHomeomorph carrier_greatCircle).continuous) Θ hΘ q).2 ?_
      show Φ (0, 2 * Real.pi * ((1 : I) : ℝ)) =
        Φ (0, 2 * Real.pi * ((0 : I) : ℝ)) + q * (2 * Real.pi)
      have h := hq (0, 0)
      simpa using h
    rcases groupEquiv_meridian_eq_or T γ (fun s => rfl) with h1 | h1
    · rw [h2] at h1
      exact Or.inl (Multiplicative.ofAdd.injective h1)
    · rw [h2] at h1
      exact Or.inr (Multiplicative.ofAdd.injective h1)
  refine ⟨⟨fun x => Φ x - p * x.1 - q * x.2, by fun_prop⟩, q, hq1, fun u v => ?_, fun u v => ?_,
    fun u v => ?_⟩
  · have h := hp u v
    show Φ (u + 2 * Real.pi, v) - p * (u + 2 * Real.pi) - q * v = Φ (u, v) - p * u - q * v
    rw [h]
    ring
  · have h := hq (u, v)
    simp only at h
    show Φ (u, v + 2 * Real.pi) - p * u - q * (v + 2 * Real.pi) = Φ (u, v) - p * u - q * v
    rw [h]
    ring
  · show Circle.exp (((T.corePair 0).sphereLinkingNumber 0 1 : ℤ) * u + q * v +
      (Φ (u, v) - p * u - q * v)) = _
    rw [← hΦ, ← hpn]
    congr 1
    ring

/-- For every tube `T` of the great circle, the angle of the last two coordinates at the point
`T 0 (arg a, b)` of the boundary torus, for `a` and `b` on the unit circle, is
`a ^ n * b ^ q * exp (ψ (a, b))`, where `n` is the linking number of the great circle with the
parallel of `T`, the integer `q` is `1` or `-1`, and `ψ` is a continuous real function on the
torus. -/
theorem exists_torus_lift_linking (T : Tube greatCircle) :
    ∃ (ψ : C(Circle × Circle, ℝ)) (q : ℤ), (q = 1 ∨ q = -1) ∧ ∀ a b : Circle,
      a ^ ((T.corePair 0).sphereLinkingNumber 0 1) * b ^ q * Circle.exp (ψ (a, b)) =
        Sphere3.toCircle ⟨T 0 (Complex.arg (a : ℂ), (b : ℂ)),
          tube_notMem_greatCircle T _ b.coe_ne_zero⟩ := by
  obtain ⟨Ψ, q, hq, h1, h2, h3⟩ := exists_lift_tubeAngle_linking T
  have hexp : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  have hquot : Topology.IsQuotientMap (Prod.map Circle.exp Circle.exp) :=
    (hexp.prodMap hexp).isQuotientMap
  have h1' : ∀ (m : ℤ) (u v : ℝ), Ψ (u + m * (2 * Real.pi), v) = Ψ (u, v) := fun m u v =>
    (Function.Periodic.int_mul (f := fun u => Ψ (u, v)) (fun u => h1 u v) m) u
  have h2' : ∀ (m : ℤ) (u v : ℝ), Ψ (u, v + m * (2 * Real.pi)) = Ψ (u, v) := fun m u v =>
    (Function.Periodic.int_mul (f := fun v => Ψ (u, v)) (fun v => h2 u v) m) v
  have harg : ∀ u v : ℝ, Ψ (Complex.arg (Circle.exp u : ℂ), Complex.arg (Circle.exp v : ℂ)) =
      Ψ (u, v) := by
    intro u v
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp u))
    obtain ⟨m', hm'⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp v))
    rw [hm, hm', h1', h2']
  let ψ₀ : Circle × Circle → ℝ := fun z => Ψ (Complex.arg (z.1 : ℂ), Complex.arg (z.2 : ℂ))
  have hψ : Continuous ψ₀ := by
    rw [hquot.continuous_iff]
    have h : ψ₀ ∘ Prod.map Circle.exp Circle.exp = Ψ := funext fun x => harg x.1 x.2
    rw [h]
    exact Ψ.continuous
  refine ⟨⟨ψ₀, hψ⟩, q, hq, fun a b => ?_⟩
  have h4 := h3 (Complex.arg (a : ℂ)) (Complex.arg (b : ℂ))
  rw [Circle.exp_add, Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul,
    Circle.exp_arg, Circle.exp_arg, tubeAngle_apply] at h4
  show a ^ ((T.corePair 0).sphereLinkingNumber 0 1) * b ^ q *
    Circle.exp (Ψ (Complex.arg (a : ℂ), Complex.arg (b : ℂ))) = _
  rw [h4]
  congr 1
  apply Subtype.ext
  have h5 : Complex.exp ((Complex.arg (b : ℂ) : ℂ) * Complex.I) = (b : ℂ) := by
    rw [← Circle.coe_exp, Circle.exp_arg]
  show T 0 (Complex.arg (a : ℂ), Complex.exp ((Complex.arg (b : ℂ) : ℂ) * Complex.I)) = _
  rw [h5]

end Knot.SphereTube

/-! ### The boundary of the trace -/

namespace Kirby

open Knot Knot.SphereTube

namespace Trace

/-- The radius function on the boundary of the trace of jointly injective continuous attaching
maps with closed exterior: it is `1` on the part that comes from the sphere and `|a|` at the
point `(a, b)` of the part `D² × ∂D²` of a handle. -/
theorem exists_continuousMap_radius {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (ht : ∀ i, Continuous (t i)) (hE : IsClosed (exterior t))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) :
    ∃ r : C(↥(surgeredSphere t), ℝ), (∀ x, r (boundaryMk t (Sum.inl x)) = 1) ∧
      ∀ i a b, r (boundaryMk t (Sum.inr (i, a, b))) = ‖(a : ℂ)‖ := by
  let G : ↥(exterior t) ⊕ Fin m × closedBall (0 : ℂ) 1 × Circle → ℝ :=
    Sum.elim (fun _ => 1) (fun p => ‖(p.2.1 : ℂ)‖)
  have hG : Continuous G := continuous_sum_dom.2
    ⟨continuous_const, continuous_norm.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))⟩
  have hquot := isQuotientMap_boundaryMk t ht hE
  have hglue : ∀ (x : ↥(exterior t)) (i : Fin m) (a : closedBall (0 : ℂ) 1) (b : Circle),
      boundaryMk t (Sum.inl x) = boundaryMk t (Sum.inr (i, a, b)) → (1 : ℝ) = ‖(a : ℂ)‖ := by
    intro x i a b h
    obtain ⟨ha, -⟩ := (boundaryMk_inl_eq_inr_iff _).1 h
    exact ha.symm
  have hfac : Function.FactorsThrough G (boundaryMk t) := by
    rintro (x | ⟨i, a, b⟩) (y | ⟨j, a', b'⟩) h
    · rfl
    · exact hglue x j a' b' h
    · exact (hglue y i a b h.symm).symm
    · rw [(boundaryMk_inr_eq_inr_iff _ hinj).1 h]
  let r : C(↥(surgeredSphere t), ℝ) :=
    hquot.lift (f := ⟨boundaryMk t, continuous_boundaryMk _⟩) ⟨G, hG⟩ hfac
  have hr : ∀ z, r (boundaryMk t z) = G z := fun z =>
    congrArg (fun φ : C(_, ℝ) => φ z)
      (hquot.lift_comp (f := ⟨boundaryMk t, continuous_boundaryMk _⟩) ⟨G, hG⟩ hfac)
  exact ⟨r, fun x => hr (Sum.inl x), fun i a b => hr (Sum.inr (i, a, b))⟩

end Trace

/-- For a tube `T` of the great circle, the three pieces of the boundary of the trace along `T`
cut out by the radius function are path connected: the complement of the core of the new solid
torus, the open new solid torus, and their intersection.  The radius function is any function
that is `1` on the part that comes from the sphere and `|a|` at the point `(a, b)` of the
handle. -/
theorem Trace.isPathConnected_boundary_tube (T : Tube greatCircle) :
    ∀ r : ↥(Trace.surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) → ℝ,
      (∀ x, r (Trace.boundaryMk _ (Sum.inl x)) = 1) →
      (∀ i a b, r (Trace.boundaryMk _ (Sum.inr (i, a, b))) = ‖(a : ℂ)‖) →
        IsPathConnected {y | 0 < r y} ∧ IsPathConnected {y | r y < 1} ∧
          IsPathConnected ({y | 0 < r y} ∩ {y | r y < 1}) := by
  set t : Fin 1 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i p => T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) with ht
  intro r h1 h2
  have hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q := Trace.tube_arg_injective T
  -- the handle in polar coordinates
  have hnorm : ∀ p : ℝ × ℝ × ℝ, ‖((Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) : ℂ) *
      Complex.exp (p.2.1 * Complex.I)‖ = (Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) := by
    intro p
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one p.1).2.1]
  have hmem : ∀ p : ℝ × ℝ × ℝ, ((Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) : ℂ) *
      Complex.exp (p.2.1 * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
    intro p
    rw [mem_closedBall_zero_iff, hnorm]
    exact (Set.projIcc (0 : ℝ) 1 zero_le_one p.1).2.2
  let P : ℝ × ℝ × ℝ → ↥(Trace.surgeredSphere t) := fun p =>
    Trace.boundaryMk t (Sum.inr (0, ⟨_, hmem p⟩, Circle.exp p.2.2))
  have hP : Continuous P := by
    refine (Trace.continuous_boundaryMk t).comp (continuous_inr.comp ?_)
    refine continuous_const.prodMk ((Continuous.subtype_mk ?_ _).prodMk ?_)
    · exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_fst))).mul (by fun_prop)
    · exact Circle.exp.continuous.comp (continuous_snd.comp continuous_snd)
  have hrP : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → r (P p) = p.1 := by
    intro p hp
    rw [h2]
    show ‖((Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) : ℂ) *
      Complex.exp (p.2.1 * Complex.I)‖ = p.1
    rw [hnorm, Set.projIcc_of_mem _ hp]
  have hcases : ∀ y : ↥(Trace.surgeredSphere t), (∃ x, y = Trace.boundaryMk t (Sum.inl x)) ∨
      ∃ p : ℝ × ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 ∧ y = P p := by
    intro y
    obtain ⟨z, rfl⟩ := Trace.surjective_boundaryMk t y
    rcases z with x | ⟨i, a, b⟩
    · exact Or.inl ⟨x, rfl⟩
    · have ha : ‖(a : ℂ)‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, mem_closedBall_zero_iff.1 a.2⟩
      refine Or.inr ⟨(‖(a : ℂ)‖, Complex.arg (a : ℂ), Complex.arg (b : ℂ)), ha, ?_⟩
      show _ = Trace.boundaryMk t (Sum.inr (0, ⟨_, _⟩, Circle.exp _))
      refine congrArg (Trace.boundaryMk t) (congrArg Sum.inr ?_)
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subtype.ext ?_) ?_)
      · show (a : ℂ) = ((Set.projIcc (0 : ℝ) 1 zero_le_one ‖(a : ℂ)‖ : ℝ) : ℂ) *
          Complex.exp (Complex.arg (a : ℂ) * Complex.I)
        rw [Set.projIcc_of_mem _ ha]
        exact (Complex.norm_mul_exp_arg_mul_I _).symm
      · exact (Circle.exp_arg b).symm
  have hconv : ∀ s : Set ℝ, Convex ℝ s → s.Nonempty →
      IsPathConnected {p : ℝ × ℝ × ℝ | p.1 ∈ s} := by
    intro s hs hne
    have h : {p : ℝ × ℝ × ℝ | p.1 ∈ s} = s ×ˢ (univ : Set (ℝ × ℝ)) := by
      ext p
      simp
    rw [h]
    exact (hs.prod convex_univ).isPathConnected (hne.prod univ_nonempty)
  -- the three sets as images
  have hV : {y | r y < 1} = P '' {p | p.1 ∈ Ico (0 : ℝ) 1} := by
    ext y
    constructor
    · intro hy
      rcases hcases y with ⟨x, rfl⟩ | ⟨p, hp, rfl⟩
      · have hy' : r (Trace.boundaryMk t (Sum.inl x)) < 1 := hy
        rw [h1] at hy'
        exact absurd hy' (lt_irrefl _)
      · have hy' : r (P p) < 1 := hy
        rw [hrP p hp] at hy'
        exact ⟨p, ⟨hp.1, hy'⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      show r (P p) < 1
      rw [hrP p ⟨hp.1, hp.2.le⟩]
      exact hp.2
  have hW : {y | 0 < r y} ∩ {y | r y < 1} = P '' {p | p.1 ∈ Ioo (0 : ℝ) 1} := by
    ext y
    constructor
    · rintro ⟨hy0, hy⟩
      rcases hcases y with ⟨x, rfl⟩ | ⟨p, hp, rfl⟩
      · have hy' : r (Trace.boundaryMk t (Sum.inl x)) < 1 := hy
        rw [h1] at hy'
        exact absurd hy' (lt_irrefl _)
      · have hy' : r (P p) < 1 := hy
        have hy0' : 0 < r (P p) := hy0
        rw [hrP p hp] at hy' hy0'
        exact ⟨p, ⟨hy0', hy'⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have h := hrP p ⟨hp.1.le, hp.2.le⟩
      have h0 : 0 < r (P p) := by rw [h]; exact hp.1
      have h1' : r (P p) < 1 := by rw [h]; exact hp.2
      exact ⟨h0, h1'⟩
  have hU : {y | 0 < r y} = range (fun x => Trace.boundaryMk t (Sum.inl x)) ∪
      P '' {p | p.1 ∈ Ioc (0 : ℝ) 1} := by
    ext y
    constructor
    · intro hy
      rcases hcases y with ⟨x, rfl⟩ | ⟨p, hp, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · have hy' : 0 < r (P p) := hy
        rw [hrP p hp] at hy'
        exact Or.inr ⟨p, ⟨hy', hp.2⟩, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨p, hp, rfl⟩)
      · show 0 < r _
        rw [h1]
        exact one_pos
      · show 0 < r (P p)
        rw [hrP p ⟨hp.1.le, hp.2⟩]
        exact hp.1
  -- the exterior of the tube is path connected
  have hEc : PathConnectedSpace ↥(Trace.exterior t) := by
    have h3 : PathConnectedSpace ↥T.exterior :=
      Function.Surjective.pathConnectedSpace (f := T.exteriorRetraction)
        (fun x => ⟨T.exteriorInclusion x, T.exteriorRetraction_exteriorInclusion x⟩)
        T.exteriorRetraction.continuous
    have h4 : IsPathConnected (Trace.exterior t) := by
      rw [ht, Trace.exterior_tube_arg T]
      exact isPathConnected_iff_pathConnectedSpace.2 h3
    exact isPathConnected_iff_pathConnectedSpace.1 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [hU]
    refine IsPathConnected.union
      (isPathConnected_range ((Trace.continuous_boundaryMk t).comp continuous_inl))
      ((hconv _ (convex_Ioc 0 1) ⟨1, by norm_num⟩).image hP) ?_
    -- a point of the boundary torus lies in both pieces
    let a₁ : closedBall (0 : ℂ) 1 := ⟨_, hmem (1, 0, 0)⟩
    have ha₁ : ‖(a₁ : ℂ)‖ = 1 := by
      have h := hrP (1, 0, 0) ⟨zero_le_one, le_rfl⟩
      rw [h2] at h
      exact h
    let x₁ : ↥(Trace.exterior t) :=
      ⟨t 0 (⟨a₁, mem_sphere_zero_iff_norm.2 ha₁⟩,
        ⟨Circle.exp 0, mem_closedBall_zero_iff.2 (Circle.exp 0).norm_coe.le⟩),
        Trace.tube_mem_exterior t hinj 0 _ (Circle.exp 0).norm_coe⟩
    have hx₁ : Trace.boundaryMk t (Sum.inl x₁) = P (1, 0, 0) :=
      (Trace.boundaryMk_inl_eq_inr_iff t).2 ⟨ha₁, rfl⟩
    exact ⟨P (1, 0, 0), ⟨x₁, hx₁⟩, ⟨(1, 0, 0), ⟨one_pos, le_rfl⟩, rfl⟩⟩
  · rw [hV]
    exact (hconv _ (convex_Ico 0 1) ⟨0, by norm_num⟩).image hP
  · rw [hW]
    exact (hconv _ (convex_Ioo 0 1) ⟨1 / 2, by norm_num⟩).image hP

/-- **The fundamental group of the result of surgery on the great circle maps onto the integers
modulo the framing.**  Let `T` be a tube of the great circle of the 3-sphere and let `n` be the
linking number of the great circle with the parallel of `T`.  Then the fundamental group of the
boundary of the trace along `T`, at a suitable base point, has a homomorphism to the integers
modulo `|n|` that takes the value `1`.

The homomorphism is glued by the theorem of Seifert and van Kampen.  On the complement of the
core of the new solid torus it is the winding number of the last two coordinates, reduced modulo
`n`; there the parallel of `T`, which bounds a disc of the new solid torus, winds `n` times. -/
theorem exists_monoidHom_boundary_zmod (T : Tube greatCircle) :
    ∃ (x₀ : ↥(Trace.surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))))
      (h : FundamentalGroup _ x₀ →*
        Multiplicative (ZMod ((T.corePair 0).sphereLinkingNumber 0 1).natAbs))
      (c : FundamentalGroup _ x₀), h c = Multiplicative.ofAdd 1 := by
  obtain ⟨ψ, q', hq', hA⟩ := exists_torus_lift_linking T
  generalize (T.corePair 0).sphereLinkingNumber 0 1 = n at hA ⊢
  set t : Fin 1 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i p => T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) with ht
  have hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q := Trace.tube_arg_injective T
  have htc : ∀ i, Continuous (t i) := Trace.continuous_tube_arg T
  have hE : IsClosed (Trace.exterior t) := Trace.isClosed_exterior_tube_arg T
  have hquot := Trace.isQuotientMap_boundaryMk t htc hE
  obtain ⟨r, hr1, hr2⟩ := Trace.exists_continuousMap_radius t htc hE hinj
  obtain ⟨hUc, hVc, hUVc⟩ := Trace.isPathConnected_boundary_tube T r hr1 hr2
  have hU : IsOpen {y | 0 < r y} := isOpen_lt continuous_const r.continuous
  have hV : IsOpen {y | r y < 1} := isOpen_lt r.continuous continuous_const
  have hUV : {y | 0 < r y} ∪ {y | r y < 1} = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases lt_or_ge 0 (r y) with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt h one_pos)
  have hmem : ∀ x : ↥(Trace.exterior t), x.1 ∉ Sphere3.greatCircle := fun x =>
    notMem_greatCircle_of_mem_exterior T (by rw [← Trace.exterior_tube_arg T]; exact x.2)
  let dir : ℂ → Circle := fun a => Circle.exp (Complex.arg a)
  have hdir : ContinuousOn (fun p : Fin 1 × closedBall (0 : ℂ) 1 × Circle => dir p.2.1)
      {p | (p.2.1 : ℂ) ≠ 0} :=
    Circle.continuousOn_exp_arg.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousOn
      (fun p hp => hp)
  have hsnd : Continuous fun p : Fin 1 × closedBall (0 : ℂ) 1 × Circle => p.2.2 :=
    continuous_snd.comp continuous_snd
  have hpos : ∀ (i : Fin 1) (a : closedBall (0 : ℂ) 1) (b : Circle),
      0 < r (Trace.boundaryMk t (Sum.inr (i, a, b))) → (a : ℂ) ≠ 0 := by
    intro i a b h
    rw [hr2] at h
    exact norm_pos_iff.1 h
  have hnotlt : ∀ x : ↥(Trace.exterior t), ¬ r (Trace.boundaryMk t (Sum.inl x)) < 1 := by
    intro x h
    rw [hr1] at h
    exact lt_irrefl _ h
  -- the winding map on the complement of the core of the new solid torus
  let ρ₀ : ↥(Trace.exterior t) ⊕ Fin 1 × closedBall (0 : ℂ) 1 × Circle → Circle :=
    Sum.elim (fun x => Sphere3.toCircle ⟨x.1, hmem x⟩)
      (fun p => dir p.2.1 ^ n * p.2.2 ^ q' * Circle.exp (ψ (dir p.2.1, p.2.2)))
  have hρ₀ : ContinuousOn ρ₀ (Trace.boundaryMk t ⁻¹' {y | 0 < r y}) := by
    refine ContinuousOn.sumElim ?_ ?_
    · exact (Sphere3.toCircle.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _)).continuousOn
    · have hsub : Sum.inr ⁻¹' (Trace.boundaryMk t ⁻¹' {y | 0 < r y}) ⊆
          {p : Fin 1 × closedBall (0 : ℂ) 1 × Circle | (p.2.1 : ℂ) ≠ 0} := by
        rintro ⟨i, a, b⟩ hp
        exact hpos i a b hp
      refine ContinuousOn.mono ?_ hsub
      exact ((hdir.zpow n).mul (hsnd.zpow q').continuousOn).mul
        (Circle.exp.continuous.comp_continuousOn
          (ψ.continuous.comp_continuousOn (hdir.prodMk hsnd.continuousOn)))
  have hglue : ∀ (x : ↥(Trace.exterior t)) (i : Fin 1) (a : closedBall (0 : ℂ) 1) (b : Circle),
      Trace.boundaryMk t (Sum.inl x) = Trace.boundaryMk t (Sum.inr (i, a, b)) →
        ρ₀ (Sum.inl x) = ρ₀ (Sum.inr (i, a, b)) := by
    intro x i a b h
    obtain ⟨ha, hx⟩ := (Trace.boundaryMk_inl_eq_inr_iff _).1 h
    have hd : dir (a : ℂ) = ⟨a, mem_sphere_zero_iff_norm.2 ha⟩ :=
      Circle.exp_arg ⟨a, mem_sphere_zero_iff_norm.2 ha⟩
    show Sphere3.toCircle ⟨x.1, hmem x⟩ = dir a ^ n * b ^ q' * Circle.exp (ψ (dir a, b))
    rw [hd, hA ⟨a, mem_sphere_zero_iff_norm.2 ha⟩ b]
    congr 1
    apply Subtype.ext
    rw [hx, Fin.fin_one_eq_zero i]
  have hρfib : ∀ z z', Trace.boundaryMk t z ∈ {y | 0 < r y} →
      Trace.boundaryMk t z' = Trace.boundaryMk t z → ρ₀ z' = ρ₀ z := by
    rintro (x | ⟨i, a, b⟩) (y | ⟨j, a', b'⟩) - h
    · rw [(Trace.boundaryMk_inl_eq_inl_iff _).1 h]
    · exact (hglue x j a' b' h.symm).symm
    · exact hglue y i a b h
    · rw [(Trace.boundaryMk_inr_eq_inr_iff _ hinj).1 h]
  obtain ⟨ρ, hρ, hρv⟩ := hquot.exists_continuousOn_comp_eq hU hρ₀ hρfib
  -- over the open new solid torus the fibres are points
  have hfibV : ∀ z z', Trace.boundaryMk t z ∈ {y | r y < 1} →
      Trace.boundaryMk t z' = Trace.boundaryMk t z → z' = z := by
    rintro (x | ⟨i, a, b⟩) z' hz h
    · exact absurd hz (hnotlt x)
    · rcases z' with y | ⟨j, a', b'⟩
      · have h3 : r (Trace.boundaryMk t (Sum.inr (i, a, b))) < 1 := hz
        rw [← h] at h3
        exact absurd h3 (hnotlt y)
      · rw [(Trace.boundaryMk_inr_eq_inr_iff _ hinj).1 h]
  -- the angle of the circle factor of the new solid torus
  let τ₀ : ↥(Trace.exterior t) ⊕ Fin 1 × closedBall (0 : ℂ) 1 × Circle → Circle :=
    Sum.elim (fun _ => 1) (fun p => p.2.2 ^ q')
  have hτ₀ : Continuous τ₀ := continuous_sum_dom.2 ⟨continuous_const, hsnd.zpow q'⟩
  obtain ⟨τ, hτ, hτv⟩ := hquot.exists_continuousOn_comp_eq hV hτ₀.continuousOn
    (fun z z' hz h => by rw [hfibV z z' hz h])
  -- the direction of the disc coordinate and the remaining logarithm, on the intersection
  have hsubW : Sum.inr ⁻¹' (Trace.boundaryMk t ⁻¹' ({y | 0 < r y} ∩ {y | r y < 1})) ⊆
      {p : Fin 1 × closedBall (0 : ℂ) 1 × Circle | (p.2.1 : ℂ) ≠ 0} := by
    rintro ⟨i, a, b⟩ hp
    exact hpos i a b hp.1
  let α₀ : ↥(Trace.exterior t) ⊕ Fin 1 × closedBall (0 : ℂ) 1 × Circle → Circle :=
    Sum.elim (fun _ => 1) (fun p => dir p.2.1)
  have hα₀ : ContinuousOn α₀ (Trace.boundaryMk t ⁻¹' ({y | 0 < r y} ∩ {y | r y < 1})) :=
    ContinuousOn.sumElim continuousOn_const (hdir.mono hsubW)
  obtain ⟨α, hα, hαv⟩ := hquot.exists_continuousOn_comp_eq (hU.inter hV) hα₀
    (fun z z' hz h => by rw [hfibV z z' hz.2 h])
  let ψ₀ : ↥(Trace.exterior t) ⊕ Fin 1 × closedBall (0 : ℂ) 1 × Circle → ℝ :=
    Sum.elim (fun _ => 0) (fun p => ψ (dir p.2.1, p.2.2))
  have hψ₀ : ContinuousOn ψ₀ (Trace.boundaryMk t ⁻¹' ({y | 0 < r y} ∩ {y | r y < 1})) :=
    ContinuousOn.sumElim continuousOn_const
      ((ψ.continuous.comp_continuousOn (hdir.prodMk hsnd.continuousOn)).mono hsubW)
  obtain ⟨ψ', hψ', hψ'v⟩ := hquot.exists_continuousOn_comp_eq (hU.inter hV) hψ₀
    (fun z z' hz h => by rw [hfibV z z' hz.2 h])
  have hrel : ∀ y ∈ {y | 0 < r y} ∩ {y | r y < 1},
      ρ y = τ y * α y ^ n * Circle.exp (ψ' y) := by
    intro y hy
    obtain ⟨z, rfl⟩ := Trace.surjective_boundaryMk t y
    rcases z with x | ⟨i, a, b⟩
    · exact absurd hy.2 (hnotlt x)
    · rw [hρv _ hy.1, hτv _ hy.2, hαv _ hy, hψ'v _ hy]
      show dir a ^ n * b ^ q' * Circle.exp (ψ (dir a, b)) =
        b ^ q' * dir a ^ n * Circle.exp (ψ (dir a, b))
      rw [mul_comm (dir (a : ℂ) ^ n)]
  -- the base point and the loop along the circle factor of the new solid torus
  have ha₀ : ((1 / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real]
    norm_num
  let a₀ : closedBall (0 : ℂ) 1 := ⟨((1 / 2 : ℝ) : ℂ), ha₀⟩
  have hra₀ : ∀ b, r (Trace.boundaryMk t (Sum.inr (0, a₀, b))) = 1 / 2 := by
    intro b
    rw [hr2]
    show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2
    rw [Complex.norm_real]
    norm_num
  have hdir₀ : dir (a₀ : ℂ) = 1 := by
    show Circle.exp (Complex.arg ((1 / 2 : ℝ) : ℂ)) = 1
    rw [Complex.arg_ofReal_of_nonneg (by norm_num), Circle.exp_zero]
  have hmemU : ∀ b, Trace.boundaryMk t (Sum.inr (0, a₀, b)) ∈ {y | 0 < r y} := by
    intro b
    show 0 < r _
    rw [hra₀]
    norm_num
  have hmemV : ∀ b, Trace.boundaryMk t (Sum.inr (0, a₀, b)) ∈ {y | r y < 1} := by
    intro b
    show r _ < 1
    rw [hra₀]
    norm_num
  obtain ⟨h, hh⟩ := FundamentalGroup.exists_monoidHom_zmod_of_isOpen_union hU hV hUV hUc hVc
    hUVc hρ hτ hα hψ' n hrel (hmemU 1) (hmemV 1)
  let γ : Path (Trace.boundaryMk t (Sum.inr (0, a₀, 1)))
      (Trace.boundaryMk t (Sum.inr (0, a₀, 1))) :=
    { toFun := fun s => Trace.boundaryMk t (Sum.inr (0, a₀, Circle.exp (2 * Real.pi * s)))
      continuous_toFun := by
        refine (Trace.continuous_boundaryMk t).comp (continuous_inr.comp ?_)
        exact continuous_const.prodMk (continuous_const.prodMk
          (Circle.exp.continuous.comp (by fun_prop)))
      source' := by simp
      target' := by simp }
  let Θ : C(I, ℝ) :=
    ⟨fun s => q' * (2 * Real.pi * s) + ψ (1, Circle.exp (2 * Real.pi * s)), by fun_prop⟩
  have hΘ : ∀ s, Circle.exp (Θ s) = ρ (γ s) := by
    intro s
    have h1 : γ s = Trace.boundaryMk t (Sum.inr (0, a₀, Circle.exp (2 * Real.pi * s))) := rfl
    rw [h1, hρv _ (hmemU _)]
    show Circle.exp (q' * (2 * Real.pi * s) + ψ (1, Circle.exp (2 * Real.pi * s))) =
      dir a₀ ^ n * Circle.exp (2 * Real.pi * s) ^ q' *
        Circle.exp (ψ (dir a₀, Circle.exp (2 * Real.pi * s)))
    rw [hdir₀, one_zpow, one_mul, Circle.exp_add, Circle.exp_intCast_mul]
  have hΘ1 : Θ 1 = Θ 0 + q' * (2 * Real.pi) := by
    show q' * (2 * Real.pi * ((1 : I) : ℝ)) + ψ (1, Circle.exp (2 * Real.pi * ((1 : I) : ℝ))) =
      q' * (2 * Real.pi * ((0 : I) : ℝ)) + ψ (1, Circle.exp (2 * Real.pi * ((0 : I) : ℝ))) +
        q' * (2 * Real.pi)
    have e1 : Circle.exp (2 * Real.pi * ((1 : I) : ℝ)) = 1 := by simp
    have e0 : Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) = 1 := by simp
    rw [e1, e0]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero]
    ring
  have hval := hh γ Θ q' (fun s => hmemU _) hΘ hΘ1
  rcases hq' with rfl | rfl
  · exact ⟨_, h, _, by rw [hval]; simp⟩
  · refine ⟨_, h, (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹, ?_⟩
    rw [map_inv, hval]
    simp

/-- **Surgery on the great circle with a framing other than `±1` gives no simply connected
space.**  Let `T` be a tube of the great circle of the 3-sphere whose parallel has linking number
`n` with the great circle, where `|n| ≠ 1`.  Then no simply connected space is homeomorphic to the
boundary of the trace along `T`: its fundamental group maps onto the integers modulo `|n|`. -/
theorem isEmpty_homeomorph_boundary_of_natAbs_sphereLinkingNumber_ne_one (T : Tube greatCircle)
    (hT : ((T.corePair 0).sphereLinkingNumber 0 1).natAbs ≠ 1)
    (Z : Type*) [TopologicalSpace Z] [SimplyConnectedSpace Z] :
    IsEmpty (Z ≃ₜ ↥(Trace.surgeredSphere
      (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x₀, h, c, hc⟩ := exists_monoidHom_boundary_zmod T
  have hc1 : c = 1 := by
    induction c using Quotient.inductionOn with
    | _ l =>
      have h1 := SimplyConnectedSpace.paths_homotopic (l.map e.symm.continuous) (Path.refl _)
      have h2 := h1.map ⟨e, e.continuous⟩
      have h3 : l.Homotopic (Path.refl x₀) :=
        Path.Homotopic.of_forall_eq (fun t => by simp) (fun t => by simp) h2
      exact Quotient.sound h3
  rw [hc1, map_one] at hc
  have h0 : (1 : ZMod ((T.corePair 0).sphereLinkingNumber 0 1).natAbs) = 0 :=
    Multiplicative.ofAdd.injective hc.symm
  exact hT ((ZMod.one_eq_zero_iff).1 h0)

/-- **Surgery on the great circle with a framing other than `±1` does not give the 3-sphere.**
Let `T` be a tube of the great circle of the 3-sphere whose parallel has linking number different
from `1` and from `-1` with the great circle.  Then the 3-sphere is not homeomorphic to the
boundary of the trace along `T`. -/
theorem isEmpty_homeomorph_sphere_boundary_of_sphereLinkingNumber_ne (T : Tube greatCircle)
    (h1 : (T.corePair 0).sphereLinkingNumber 0 1 ≠ 1)
    (h2 : (T.corePair 0).sphereLinkingNumber 0 1 ≠ -1) :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      ↥(Trace.surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))) :=
  haveI := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  isEmpty_homeomorph_boundary_of_natAbs_sphereLinkingNumber_ne_one T (by omega) _

end Kirby

/-! ### Surgery on a knot: the group does not depend on the tube -/

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The loop of the link complement that runs once along the parallel of the `i`-th component
of a tube. -/
theorem coe_gridLoop_torusMap_one_zero [T2Space M] (T : Tube L) (i : Fin n) (s : I) :
    ((FundamentalGroup.gridLoop (T.continuous_torusMap i) (T.torusMap_add_one_left i)
      (T.torusMap_add_one_right i) (rfl : T.torusMap i (0, 0) = T.torusMap i (0, 0)) 1 0 s :
        L.complement) : M) = T i (2 * Real.pi * s, 1) := by
  rw [FundamentalGroup.gridLoop_apply]
  show T i (2 * Real.pi * ((0 : ℝ) + s * ((1 : ℤ) : ℝ)),
    Complex.exp (2 * Real.pi * (((0 : ℝ) + s * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) = _
  congr 2
  · simp
  · simp

/-- The loop of the link complement that runs once along the meridian of the `i`-th component
of a tube. -/
theorem coe_gridLoop_torusMap_zero_one [T2Space M] (T : Tube L) (i : Fin n) (s : I) :
    ((FundamentalGroup.gridLoop (T.continuous_torusMap i) (T.torusMap_add_one_left i)
      (T.torusMap_add_one_right i) (rfl : T.torusMap i (0, 0) = T.torusMap i (0, 0)) 0 1 s :
        L.complement) : M) = T i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
  rw [FundamentalGroup.gridLoop_apply]
  show T i (2 * Real.pi * ((0 : ℝ) + s * ((0 : ℤ) : ℝ)),
    Complex.exp (2 * Real.pi * (((0 : ℝ) + s * ((1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) = _
  congr 2
  · simp
  · simp

end Tube

end Knot

namespace Knot.TrefoilMeridian

/-- A group generated by two elements `x` and `y` with `x ^ 2 = y ^ 3` in which
`x ^ 2 * (x ^ i * y ^ j) ^ n` is trivial, where `n` is `1` or `-1` and `j` is prime to `3`, is
commutative: `y ^ j` and `y ^ 3` are powers of `x` up to inversion, hence `y` commutes with
`x`. -/
theorem mul_comm_of_closure_eq_top {G : Type*} [Group G] {x y : G}
    (hG : Subgroup.closure {x, y} = ⊤) (hxy : x ^ 2 = y ^ 3) {i j n : ℤ}
    (hn : n = 1 ∨ n = -1) (hj : ¬ (3 : ℤ) ∣ j)
    (hr : x ^ 2 * (x ^ i * y ^ j) ^ n = 1) (g g' : G) : g * g' = g' * g := by
  have hz : Commute x (x ^ i * y ^ j) := by
    rcases hn with rfl | rfl
    · rw [zpow_one] at hr
      rw [eq_inv_of_mul_eq_one_right hr]
      exact ((Commute.refl x).pow_right 2).inv_right
    · rw [zpow_neg_one] at hr
      rw [← mul_inv_eq_one.1 hr]
      exact (Commute.refl x).pow_right 2
  have hyj : Commute x (y ^ j) := by
    have h1 : y ^ j = (x ^ i)⁻¹ * (x ^ i * y ^ j) := by group
    rw [h1]
    exact ((Commute.refl x).zpow_right i).inv_right.mul_right hz
  have hy3 : Commute x (y ^ (3 : ℤ)) := by
    have h1 : y ^ (3 : ℤ) = x ^ 2 := by
      rw [hxy]
      exact_mod_cast rfl
    rw [h1]
    exact (Commute.refl x).pow_right 2
  have hy : Commute x y := by
    have hcop : IsCoprime j 3 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h3 : Nat.Prime 3 := by norm_num
      have h4 : ¬ (3 : ℕ) ∣ j.natAbs := fun h => hj (Int.natCast_dvd.2 h)
      rw [Int.gcd_comm]
      exact (Nat.Prime.coprime_iff_not_dvd h3).2 h4
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : y = (y ^ j) ^ u * (y ^ (3 : ℤ)) ^ v := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add]
      have h2 : j * u + 3 * v = 1 := by linarith
      rw [h2, zpow_one]
    rw [h1]
    exact (hyj.zpow_right u).mul_right (hy3.zpow_right v)
  have hcomm : ∀ a ∈ ({x, y} : Set G), ∀ b ∈ ({x, y} : Set G), a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl)
    · rfl
    · exact hy.eq
    · exact hy.eq.symm
    · rfl
  have hc := Subgroup.isMulCommutative_closure hcomm
  have hg : g ∈ Subgroup.closure {x, y} := hG ▸ Subgroup.mem_top g
  have hg' : g' ∈ Subgroup.closure {x, y} := hG ▸ Subgroup.mem_top g'
  exact congrArg Subtype.val (hc.is_comm.comm (⟨g, hg⟩ : Subgroup.closure {x, y}) ⟨g', hg'⟩)

/-- A quotient of the group `⟨x, y | x² = y³⟩` in which `x ^ 2 * (x ^ i * y ^ j) ^ n` is trivial
is commutative when `n` is `1` or `-1` and `j` is prime to `3`. -/
theorem mul_comm_quotient_of_mem {i j n : ℤ} (hn : n = 1 ∨ n = -1) (hj : ¬ (3 : ℤ) ∣ j)
    {N : Subgroup (PresentedGroup {FreeGroup.zpowRelator 2 3})} [N.Normal]
    (hN : (PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3}) ^ 2 *
      (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^ n ∈ N)
    (g g' : PresentedGroup {FreeGroup.zpowRelator 2 3} ⧸ N) : g * g' = g' * g := by
  refine mul_comm_of_closure_eq_top (x := QuotientGroup.mk' N (PresentedGroup.of 0))
    (y := QuotientGroup.mk' N (PresentedGroup.of 1)) (i := i) ?_ ?_ hn hj ?_ g g'
  · refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective N a
    exact PresentedGroup.generated_by {FreeGroup.zpowRelator 2 3}
      ((Subgroup.closure ({QuotientGroup.mk' N (PresentedGroup.of 0),
        QuotientGroup.mk' N (PresentedGroup.of 1)} : Set _)).comap (QuotientGroup.mk' N))
      (fun k => by
        fin_cases k
        · exact Subgroup.subset_closure (Set.mem_insert _ _)
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) w
  · rw [← map_pow, ← map_pow]
    have h := PresentedGroup.of_zero_zpow_eq_of_one_zpow 2 3
    have h' : (PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3}) ^ 2 =
        PresentedGroup.of 1 ^ 3 := by exact_mod_cast h
    rw [h']
  · rw [← map_pow, ← map_zpow, ← map_zpow, ← map_mul, ← map_zpow, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 hN

/-- The quotient of the group `⟨x, y | x² = y³⟩` by the normal closure of
`x ^ 2 * (x ^ i * y ^ j) ^ n` is not commutative when `n` is neither `1` nor `-1`, `i` is odd
and `j` is prime to `3`: it maps onto a quotient of the triangle group `(2, 3, n)` that is not
commutative. -/
theorem exists_mul_ne_mul_quotient_normalClosure {i j n : ℤ} (hn : n ≠ 1) (hn' : n ≠ -1)
    (hi : Odd i) (hj : ¬ (3 : ℤ) ∣ j) :
    ∃ g g' : PresentedGroup {FreeGroup.zpowRelator 2 3} ⧸ Subgroup.normalClosure
      {(PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3}) ^ 2 *
        (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^ n}, g * g' ≠ g' * g := by
  obtain ⟨G, _, a, b, ha, hb, hab, hne⟩ :=
    exists_sq_eq_one_and_cube_eq_one_and_zpow_eq_one hn hn'
  obtain ⟨φ, hφ0, hφ1⟩ := exists_monoidHom_of_sq_eq_one ha hb
  have hker : Subgroup.normalClosure
      {(PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3}) ^ 2 *
        (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^ n} ≤ φ.ker := by
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    show φ _ = 1
    rw [map_mul, map_pow, map_zpow, map_mul, map_zpow, map_zpow, hφ0, hφ1, ha, one_mul]
    exact zpow_mul_zpow_zpow_eq_one ha hb hab hi hj
  refine ⟨QuotientGroup.mk' _ (PresentedGroup.of 0), QuotientGroup.mk' _ (PresentedGroup.of 1),
    fun h => hne ?_⟩
  have h1 := congrArg (QuotientGroup.lift _ φ hker) h
  rw [map_mul, map_mul] at h1
  change φ _ * φ _ = φ _ * φ _ at h1
  rwa [hφ0, hφ1] at h1

end Knot.TrefoilMeridian

namespace Kirby

namespace Trace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

open FundamentalGroup in
/-- **The fundamental group of a surgery on a knot does not depend on the tube.**  Let `T₀` be a
tube of a knot `K` in the 3-sphere that preserves the standard orientation, with meridian `m` and
parallel `l`, loops of the knot complement with `m s = T₀ 0 (0, e^{2πis})` and
`l s = T₀ 0 (2πs, 1)`, and let `a` be the linking number of `K` with the parallel of `T₀`.  Let
`T` be any tube of `K`, and `f` the linking number of `K` with the parallel of `T`.  Then the
fundamental group of every space homeomorphic to the boundary of the trace along `T`, at some
base point, is the group of the knot modulo the normal closure of `l * m ^ (f - a)`. -/
theorem exists_mulEquiv_quotient_normalClosure_of_homeomorph (T₀ T : Knot.Tube K)
    (hT₀ : T₀.PreservesOrientation (Manifold.sphereOrientation 3))
    {b : K.complement} (m l : Path b b)
    (hm : ∀ s : I, (m s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T₀ 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T₀ 0 (2 * Real.pi * s, 1))
    {M : Type*} [TopologicalSpace M]
    (h : M ≃ₜ surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) :
    ∃ x : M, Nonempty (FundamentalGroup M x ≃* FundamentalGroup K.complement b ⧸
      Subgroup.normalClosure {fromPath (Path.Homotopic.Quotient.mk l) *
        fromPath (Path.Homotopic.Quotient.mk m) ^
          ((T.corePair 0).sphereLinkingNumber 0 1 -
            (T₀.corePair 0).sphereLinkingNumber 0 1)}) := by
  -- an orientation-preserving tube with the solid torus and the parallel of `T`
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  have hD : Manifold3.IsDehnSurgery (T.conjOn c) (fun _ => 0) (fun _ => 1) M :=
    (isDehnSurgery_of_homeomorph_boundary_tube T h).conjOn c
  obtain ⟨N, _, _, _, oN, hs, ⟨g⟩⟩ :=
    hD.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) hc
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hKpc : IsPathConnected
      (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Knot.Tube.coe_complement_eq_compl_range K]
    exact (T.conjOn c).isPathConnected_compl_range 0
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1 hKpc
  -- the parallel and the meridian of the new tube
  let y : K.complement := (T.conjOn c).torusMap 0 (0, 0)
  let l' : Path y y := gridLoop ((T.conjOn c).continuous_torusMap 0)
    ((T.conjOn c).torusMap_add_one_left 0) ((T.conjOn c).torusMap_add_one_right 0) rfl 1 0
  let m' : Path y y := gridLoop ((T.conjOn c).continuous_torusMap 0)
    ((T.conjOn c).torusMap_add_one_left 0) ((T.conjOn c).torusMap_add_one_right 0) rfl 0 1
  have hl' : ∀ s : I, ((l' s : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (T.conjOn c) 0 (2 * Real.pi * s, 1) := fun s =>
    (T.conjOn c).coe_gridLoop_torusMap_one_zero 0 s
  have hm' : ∀ s : I, ((m' s : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (T.conjOn c) 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)) := fun s =>
    (T.conjOn c).coe_gridLoop_torusMap_zero_one 0 s
  have hc' : ∀ t : I, ((l' t : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (T.conjOn c) 0 (((fun _ : Fin 1 => (1 : ℤ)) 0 : ℤ) * (2 * Real.pi * t),
        Complex.exp (((fun _ : Fin 1 => (0 : ℤ)) 0 : ℤ) * (2 * Real.pi * t) * Complex.I)) := by
    intro t
    rw [hl' t]
    congr 2
    · simp
    · simp
  obtain ⟨x, ⟨E⟩⟩ := hs.exists_mulEquiv_quotient_normalClosure l' hc'
  obtain ⟨x₀, rfl⟩ := g.surjective x
  -- the framing numbers
  have ha : T₀.HasFraming 0 ((T₀.corePair 0).sphereLinkingNumber 0 1) :=
    (T₀.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
      ((Knot.Tube.preservesOrientation_sphere_iff _).1 hT₀ 0 (0, 0)) (T₀.parallelLoop 0)
      (T₀.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) _).2 rfl
  have ha' : (T.conjOn c).HasFraming 0 ((T.corePair 0).sphereLinkingNumber 0 1) :=
    ((T.conjOn c).abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
      ((Knot.Tube.preservesOrientation_sphere_iff _).1 hc 0 (0, 0)) ((T.conjOn c).parallelLoop 0)
      ((T.conjOn c).meridianLoop 0) (fun _ => rfl) (fun _ => rfl) _).2
        (by rw [Knot.Tube.corePair_conjOn])
  obtain ⟨γ, -, hγl⟩ := T₀.exists_path_meridian_parallel_sphere (T.conjOn c) hT₀ hc 0 ha ha'
    m l m' l' hm hl hm' hl'
  -- the change of base point
  have hmap : Subgroup.map (fundamentalGroupMulEquivOfPath γ).toMonoidHom
      (Subgroup.normalClosure {fromPath (Path.Homotopic.Quotient.mk l')}) =
      Subgroup.normalClosure {fromPath (Path.Homotopic.Quotient.mk l) *
        fromPath (Path.Homotopic.Quotient.mk m) ^
          ((T.corePair 0).sphereLinkingNumber 0 1 -
            (T₀.corePair 0).sphereLinkingNumber 0 1)} := by
    rw [Subgroup.map_normalClosure _ _ (fundamentalGroupMulEquivOfPath γ).surjective,
      Set.image_singleton]
    exact congrArg (fun z => Subgroup.normalClosure {z}) hγl
  exact ⟨x₀, ⟨((MulEquiv.ofBijective (FundamentalGroup.map (g : C(M, N)) x₀)
    (FundamentalGroup.map_homeomorph_bijective g x₀)).trans E).trans
      (QuotientGroup.congr _ _ (fundamentalGroupMulEquivOfPath γ) hmap)⟩⟩

end Trace

end Kirby

namespace Kirby

namespace Trace

open FundamentalGroup Knot Knot.TorusKnotTube in
/-- **The fundamental group of a surgery on the trefoil.**  Let `T` be any tube of the trefoil
`T(2, 3)` in the 3-sphere and let `f` be the linking number of the knot with the parallel of
`T`.  The fundamental group of every space homeomorphic to the boundary of the trace along `T`,
at some base point, is the quotient of the group `⟨x, y | x² = y³⟩` by the normal closure of
`x ^ 2 * (x ^ i * y ^ j) ^ (f - 6)`, for an odd integer `i` and an integer `j` prime to `3`:
here `x ^ 2` is the parallel of the knot in the Clifford torus, which has linking number `6`
with the knot, and `x ^ i * y ^ j` is the meridian. -/
theorem exists_mulEquiv_presentedGroup_of_homeomorph_trefoil (h23 : Int.gcd 2 3 = 1)
    (T : Knot.Tube (torusKnot 2 3 h23)) {M : Type*} [TopologicalSpace M]
    (h : M ≃ₜ surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) :
    ∃ i j : ℤ, Odd i ∧ ¬ (3 : ℤ) ∣ j ∧ ∃ x : M, Nonempty (FundamentalGroup M x ≃*
      PresentedGroup {FreeGroup.zpowRelator 2 3} ⧸ Subgroup.normalClosure
        {(PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3}) ^ 2 *
          (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^
            ((T.corePair 0).sphereLinkingNumber 0 1 - 6)}) := by
  set T₀ := tube 2 3 h23 0 with hT₀
  have hpres : T₀.PreservesOrientation (Manifold.sphereOrientation 3) :=
    preservesOrientation_tube 2 3 h23 0
  -- the parallel and the meridian of the untwisted tube
  let b : (torusKnot 2 3 h23).complement := T₀.torusMap 0 (0, 0)
  let l : Path b b := gridLoop (T₀.continuous_torusMap 0) (T₀.torusMap_add_one_left 0)
    (T₀.torusMap_add_one_right 0) rfl 1 0
  let m : Path b b := gridLoop (T₀.continuous_torusMap 0) (T₀.torusMap_add_one_left 0)
    (T₀.torusMap_add_one_right 0) rfl 0 1
  have hl : ∀ s : I, ((l s : (torusKnot 2 3 h23).complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T₀ 0 (2 * Real.pi * s, 1) := fun s =>
    T₀.coe_gridLoop_torusMap_one_zero 0 s
  have hm : ∀ s : I, ((m s : (torusKnot 2 3 h23).complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T₀ 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)) := fun s =>
    T₀.coe_gridLoop_torusMap_zero_one 0 s
  -- the linking number of the knot with its parallel in the Clifford torus
  have h6 : (T₀.corePair 0).sphereLinkingNumber 0 1 = 6 := by
    have h1 := hasFraming_tube 2 3 h23 0
    have h2 := (T₀.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
      ((Knot.Tube.preservesOrientation_sphere_iff _).1 hpres 0 (0, 0)) (T₀.parallelLoop 0)
      (T₀.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) (2 * 3 + 0)).1 h1
    rw [h2]
    norm_num
  obtain ⟨x, ⟨E₁⟩⟩ := exists_mulEquiv_quotient_normalClosure_of_homeomorph T₀ T hpres m l hm hl h
  rw [h6] at E₁
  -- the group of the trefoil
  let Φ : (torusKnot 2 3 h23).complement ≃ₜ ↥(Set.range (torusKnot 2 3 h23 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range (torusKnot 2 3 h23))
  obtain ⟨Θ, hΘl, i, j, hi, hj, hΘm⟩ := exists_mulEquiv_presentedGroup_meridian_two_three h23
    (l.map Φ.continuous) (m.map Φ.continuous)
    (fun s => congrArg Subtype.val (hl s)) (fun s => congrArg Subtype.val (hm s))
  let E : FundamentalGroup (torusKnot 2 3 h23).complement b ≃*
      FundamentalGroup ↥(Set.range (torusKnot 2 3 h23 0))ᶜ (Φ b) :=
    MulEquiv.ofBijective (FundamentalGroup.map
      (Φ : C((torusKnot 2 3 h23).complement, ↥(Set.range (torusKnot 2 3 h23 0))ᶜ)) b)
      (FundamentalGroup.map_homeomorph_bijective Φ b)
  have hEl : E (fromPath (Path.Homotopic.Quotient.mk l)) =
      fromPath (Path.Homotopic.Quotient.mk (l.map Φ.continuous)) := rfl
  have hEm : E (fromPath (Path.Homotopic.Quotient.mk m)) =
      fromPath (Path.Homotopic.Quotient.mk (m.map Φ.continuous)) := rfl
  have hmap : Subgroup.map (E.trans Θ).toMonoidHom
      (Subgroup.normalClosure {fromPath (Path.Homotopic.Quotient.mk l) *
        fromPath (Path.Homotopic.Quotient.mk m) ^
          ((T.corePair 0).sphereLinkingNumber 0 1 - 6)}) =
      Subgroup.normalClosure
        {(PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3}) ^ 2 *
          (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^
            ((T.corePair 0).sphereLinkingNumber 0 1 - 6)} := by
    rw [Subgroup.map_normalClosure _ _ (E.trans Θ).surjective, Set.image_singleton]
    refine congrArg (fun z => Subgroup.normalClosure {z}) ?_
    show Θ (E (fromPath (Path.Homotopic.Quotient.mk l) *
      fromPath (Path.Homotopic.Quotient.mk m) ^ ((T.corePair 0).sphereLinkingNumber 0 1 - 6))) = _
    rw [map_mul, map_zpow, hEl, hEm, map_mul, map_zpow, hΘl, hΘm]
  exact ⟨i, j, hi, hj, x, ⟨E₁.trans (QuotientGroup.congr _ _ (E.trans Θ) hmap)⟩⟩

open Knot in
/-- **Surgery on the trefoil with framing `5` or `7` has a commutative fundamental group.**  Let
`T` be a tube of the trefoil `T(2, 3)` in the 3-sphere whose parallel has linking number `5` or
`7` with the knot.  The fundamental group of every space homeomorphic to the boundary of the
trace along `T` is commutative, at every base point: the space is a lens space. -/
theorem mul_comm_of_homeomorph_boundary_trefoil (h23 : Int.gcd 2 3 = 1)
    (T : Knot.Tube (torusKnot 2 3 h23))
    (hf : (T.corePair 0).sphereLinkingNumber 0 1 = 5 ∨
      (T.corePair 0).sphereLinkingNumber 0 1 = 7) {M : Type*} [TopologicalSpace M]
    (h : M ≃ₜ surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) (x : M) (g g' : FundamentalGroup M x) :
    g * g' = g' * g := by
  obtain ⟨i, j, -, hj, x₀, ⟨E⟩⟩ := exists_mulEquiv_presentedGroup_of_homeomorph_trefoil h23 T h
  have := (isDehnSurgery_of_homeomorph_boundary_tube T h).pathConnectedSpace_of_sphere
  have hn : (T.corePair 0).sphereLinkingNumber 0 1 - 6 = 1 ∨
      (T.corePair 0).sphereLinkingNumber 0 1 - 6 = -1 := by
    rcases hf with hf | hf <;> rw [hf] <;> norm_num
  have key : ∀ q q' : PresentedGroup {FreeGroup.zpowRelator 2 3} ⧸ Subgroup.normalClosure
      {(PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3}) ^ 2 *
        (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^
          ((T.corePair 0).sphereLinkingNumber 0 1 - 6)}, q * q' = q' * q := fun q q' =>
    Knot.TrefoilMeridian.mul_comm_quotient_of_mem hn hj
      (Subgroup.subset_normalClosure (Set.mem_singleton _)) q q'
  have hx₀ : ∀ a a' : FundamentalGroup M x₀, a * a' = a' * a := fun a a' => by
    apply E.injective
    rw [map_mul, map_mul]
    exact key _ _
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath x x₀)).injective
  rw [map_mul, map_mul]
  exact hx₀ _ _

open Knot in
/-- **Surgery on the trefoil with a framing other than `5` and `7` has a fundamental group that
is not commutative.**  Let `T` be a tube of the trefoil `T(2, 3)` in the 3-sphere whose parallel
has a linking number with the knot other than `5` and `7`.  In the fundamental group of every
space homeomorphic to the boundary of the trace along `T`, at some base point, two elements do
not commute. -/
theorem exists_mul_ne_mul_of_homeomorph_boundary_trefoil (h23 : Int.gcd 2 3 = 1)
    (T : Knot.Tube (torusKnot 2 3 h23))
    (hf : (T.corePair 0).sphereLinkingNumber 0 1 ≠ 5)
    (hf' : (T.corePair 0).sphereLinkingNumber 0 1 ≠ 7) {M : Type*} [TopologicalSpace M]
    (h : M ≃ₜ surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) :
    ∃ (x : M) (g g' : FundamentalGroup M x), g * g' ≠ g' * g := by
  obtain ⟨i, j, hi, hj, x₀, ⟨E⟩⟩ := exists_mulEquiv_presentedGroup_of_homeomorph_trefoil h23 T h
  obtain ⟨q, q', hq⟩ := Knot.TrefoilMeridian.exists_mul_ne_mul_quotient_normalClosure
    (n := (T.corePair 0).sphereLinkingNumber 0 1 - 6) (fun h1 => hf' (by omega))
    (fun h1 => hf (by omega)) hi hj
  refine ⟨x₀, E.symm q, E.symm q', fun h1 => hq ?_⟩
  have h2 := congrArg E h1
  rwa [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h2

/-- **The fundamental group of a surgery on a framed knot does not depend on the choices.**  Let
`T` and `T'` be two tubes of a knot in the 3-sphere whose parallels have the same linking number
with the knot.  Spaces homeomorphic to the boundaries of the traces along `T` and along `T'` have
isomorphic fundamental groups, at suitable base points. -/
theorem exists_fundamentalGroup_mulEquiv_of_homeomorph
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T T' : Knot.Tube K)
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = (T'.corePair 0).sphereLinkingNumber 0 1)
    {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
    (h' : M' ≃ₜ surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T' i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) :
    ∃ (x : M) (x' : M'), Nonempty (FundamentalGroup M x ≃* FundamentalGroup M' x') := by
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨x, ⟨E⟩⟩ := exists_mulEquiv_quotient_normalClosure_of_homeomorph (T.conjOn c) T hc
    (FundamentalGroup.gridLoop ((T.conjOn c).continuous_torusMap 0)
      ((T.conjOn c).torusMap_add_one_left 0) ((T.conjOn c).torusMap_add_one_right 0) rfl 0 1)
    (FundamentalGroup.gridLoop ((T.conjOn c).continuous_torusMap 0)
      ((T.conjOn c).torusMap_add_one_left 0) ((T.conjOn c).torusMap_add_one_right 0) rfl 1 0)
    (fun s => (T.conjOn c).coe_gridLoop_torusMap_zero_one 0 s)
    (fun s => (T.conjOn c).coe_gridLoop_torusMap_one_zero 0 s) h
  obtain ⟨x', ⟨E'⟩⟩ := exists_mulEquiv_quotient_normalClosure_of_homeomorph (T.conjOn c) T' hc
    (FundamentalGroup.gridLoop ((T.conjOn c).continuous_torusMap 0)
      ((T.conjOn c).torusMap_add_one_left 0) ((T.conjOn c).torusMap_add_one_right 0) rfl 0 1)
    (FundamentalGroup.gridLoop ((T.conjOn c).continuous_torusMap 0)
      ((T.conjOn c).torusMap_add_one_left 0) ((T.conjOn c).torusMap_add_one_right 0) rfl 1 0)
    (fun s => (T.conjOn c).coe_gridLoop_torusMap_zero_one 0 s)
    (fun s => (T.conjOn c).coe_gridLoop_torusMap_one_zero 0 s) h'
  rw [← hlk] at E'
  exact ⟨x, x', ⟨E.trans E'.symm⟩⟩

end Trace

end Kirby

/-
Families of transversal closed curves and Goldman's bracket along them.
-/
import Canon.Lemmas.Goldman.Loops.GenericFamily
import Canon.Lemmas.Goldman.Loops.Jacobi
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of transversal closed curves

In a smooth family of closed curves of a surface immersion and transversality of two curves are
open conditions on the parameter, by compactness of the circle.  Along a family of pairs of
immersed transversal curves Goldman's bracket is constant, because it only depends on the class
of one curve when the other is fixed.

* `Goldman.closedCurveOf`: the closed curve of a smooth curve of period one.
* `Goldman.eventually_immersed`, `Goldman.eventually_areTransverse`: openness.
* `Goldman.loopBracket_eq_of_family`: the bracket along a family.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

section Curves

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A closed curve is determined by its curve of period one. -/
theorem circleCurve_injective :
    Function.Injective (circleCurve : C^∞⟮𝓡 1, Circle; J, S⟯ → ℝ → S) := by
  intro a b h
  ext z
  obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
  exact congrFun h t

/-- The closed curve of a smooth curve of period one. -/
def closedCurveOf (γ : ℝ → S) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (hper : Function.Periodic γ 1) :
    C^∞⟮𝓡 1, Circle; J, S⟯ :=
  ⟨Manifold.circleDescent fun t => γ (t / (2 * π)),
    Manifold.contMDiff_circleDescent (hγ.comp (contDiff_id.div_const _).contMDiff) fun t => by
      rw [show (t + 2 * π) / (2 * π) = t / (2 * π) + 1 by field_simp, hper]⟩

/-- The curve of period one of that closed curve is the given curve. -/
theorem circleCurve_closedCurveOf (γ : ℝ → S) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ)
    (hper : Function.Periodic γ 1) : circleCurve (closedCurveOf γ hγ hper) = γ := by
  funext t
  show Manifold.circleDescent (fun t => γ (t / (2 * π))) (Circle.exp (2 * π * t)) = γ t
  refine (Manifold.circleDescent_exp (fun t => ?_) _).trans ?_
  · rw [show (t + 2 * π) / (2 * π) = t / (2 * π) + 1 by field_simp, hper]
  · rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- A family of closed curves whose curves of period one depend continuously on parameter and
point depends continuously on them. -/
theorem continuous_family_apply {P : Type*} [TopologicalSpace P]
    {A : P → C^∞⟮𝓡 1, Circle; J, S⟯} (hA : Continuous fun q : P × ℝ => circleCurve (A q.1) q.2) :
    Continuous fun q : P × Circle => A q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro q₀
  have e : (fun q : P × Circle => A q.1 q.2) =
      fun q => circleCurve (A q.1) (Manifold.circleSection q₀.2 q.2 / (2 * π)) := by
    funext q
    rw [circleCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne', Manifold.circleExp_circleSection]
  rw [e]
  exact hA.continuousAt.comp (continuousAt_fst.prodMk
    ((((Manifold.contMDiffAt_circleSection (n := 0) q₀.2).continuousAt).comp
      continuousAt_snd).div_const _))

/-- The curves of a continuous family are homotopic. -/
theorem mk_eq_mk_of_family {A : ℝ → C^∞⟮𝓡 1, Circle; J, S⟯}
    (hA : Continuous fun q : ℝ × ℝ => circleCurve (A q.1) q.2) (u v : ℝ) :
    FreeLoopClass.mk (⟨A u, (A u).contMDiff.continuous⟩ : C(Circle, S)) =
      FreeLoopClass.mk ⟨A v, (A v).contMDiff.continuous⟩ :=
  Quotient.sound ⟨{
    toFun := fun q => A ((1 - (q.1 : ℝ)) * u + (q.1 : ℝ) * v) q.2
    continuous_toFun := (continuous_family_apply hA).comp
      (Continuous.prodMk (by fun_prop) continuous_snd)
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp }⟩

/-- A generic pair can be read in the other order. -/
theorem IsGenericPair.symm {α β : C^∞⟮𝓡 1, Circle; J, S⟯} (h : IsGenericPair α β) :
    IsGenericPair β α := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ∀ a, Sum.elim (⇑β) (⇑α) a = Sum.elim (⇑α) (⇑β) a.swap := by rintro (a | a) <;> rfl
  have e' : ∀ a, Sum.elim (circleVelocity β) (circleVelocity α) a =
      Sum.elim (circleVelocity α) (circleVelocity β) a.swap := by rintro (a | a) <;> rfl
  refine ⟨h2, h1, fun p => ?_, fun a b hab heq => ?_⟩
  · have hpre : Sum.elim (⇑β) (⇑α) ⁻¹' {p} = Sum.swap '' (Sum.elim (⇑α) (⇑β) ⁻¹' {p}) := by
      ext a
      simp only [mem_preimage, mem_singleton_iff, mem_image]
      constructor
      · exact fun ha => ⟨a.swap, (e a).symm.trans ha, Sum.swap_swap a⟩
      · rintro ⟨b, hb, rfl⟩
        rw [e, Sum.swap_swap]
        exact hb
    rw [hpre]
    exact (encard_image_le _ _).trans (h3 p)
  · rw [e, e] at heq
    rw [e', e']
    exact h4 _ _ (fun hc => hab (by simpa using congrArg Sum.swap hc)) heq

end Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The curves of a generic pair are transversal. -/
theorem IsGenericPair.areTransverse {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (h : IsGenericPair α β) :
    AreTransverse α β := fun s t e => h.2.2.2 (.inl s) (.inr t) Sum.inl_ne_inr e

/-- Two curves of a diagram are transversal. -/
theorem IsDiagram.areTransverse {k : ℕ} {c : Fin k → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (h : IsDiagram (𝓡 2) fun i => circleCurve (c i)) {i j : Fin k} (hij : i ≠ j) :
    AreTransverse (c i) (c j) :=
  fun _ _ e => h.linearIndependent_circleVelocity e (Or.inl hij)

variable [IsManifold (𝓡 2) ∞ S]

/-- The derivative in a chart of a family of curves depends continuously on parameter and point,
and its non-vanishing, resp. independence, passes to the velocities. -/
theorem exists_chartDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hA : ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun q : P × ℝ => circleCurve (A q.1) q.2) {x : S}
    {q₀ : P × ℝ} (hx : circleCurve (A q₀.1) q₀.2 = x) :
    ∃ D : P × ℝ → EuclideanSpace ℝ (Fin 2), ContinuousAt D q₀ ∧
      ∀ᶠ q in 𝓝 q₀, circleCurve (A q.1) q.2 ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source ∧
        D q = tangentCoordChange (𝓡 2) (circleCurve (A q.1) q.2) x (circleCurve (A q.1) q.2)
          (pathVelocity (𝓡 2) (circleCurve (A q.1)) q.2) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x with hφ
  set U : Set (P × ℝ) := (fun q : P × ℝ => circleCurve (A q.1) q.2) ⁻¹' φ.source with hU
  have hUo : IsOpen U := φ.open_source.preimage hA.continuous
  have hq₀ : q₀ ∈ U := by
    change circleCurve (A q₀.1) q₀.2 ∈ φ.source
    rw [hx]
    exact mem_chart_source _ x
  have hG : ContDiffOn ℝ ∞ (fun q : P × ℝ => φ (circleCurve (A q.1) q.2)) U :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chart (I := 𝓡 2) (x := x) (n := ∞)).comp hA.contMDiffOn fun q hq => hq)
  refine ⟨fun q => fderiv ℝ (fun q : P × ℝ => φ (circleCurve (A q.1) q.2)) q (0, 1),
    (((hG.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply continuousOn_const).continuousAt
      (hUo.mem_nhds hq₀)), ?_⟩
  filter_upwards [hUo.mem_nhds hq₀] with q hq
  refine ⟨hq, ?_⟩
  have h1 := hasDerivAt_chart_comp (g := circleCurve (A q.1)) (τ := q.2) (p := x)
    ((contMDiff_circleCurve _).mdifferentiableAt (by simp)) hq
  have hline : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : P), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have h2 := (((hG.contDiffAt (hUo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    ).comp_hasDerivAt q.2 hline
  exact h2.unique h1

/-- **Immersion is open.**  In a smooth family of closed curves the immersed ones form an open
set of parameters. -/
theorem eventually_immersed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hA : ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun q : P × ℝ => circleCurve (A q.1) q.2) {p₀ : P}
    (h : ∀ z, circleVelocity (A p₀) z ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, ∀ z, circleVelocity (A p) z ≠ 0 := by
  suffices hs : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ (univ : Set Circle), circleVelocity (A p) z ≠ 0 from
    hs.mono fun p hp z => hp z (mem_univ z)
  refine isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun p z => circleVelocity (A p) z ≠ 0) fun z₀ _ => ?_
  set s₀ : ℝ := Manifold.circleSection z₀ z₀ / (2 * π) with hs₀
  have hz₀ : Circle.exp (2 * π * s₀) = z₀ := by
    rw [hs₀, mul_div_cancel₀ _ Real.two_pi_pos.ne', Manifold.circleExp_circleSection]
  obtain ⟨D, hDc, hD⟩ := exists_chartDeriv hA (q₀ := (p₀, s₀)) (x := A p₀ z₀) (congrArg _ hz₀)
  have hD0 : D (p₀, s₀) ≠ 0 := by
    rw [(hD.self_of_nhds).2]
    have e : circleCurve (A p₀) s₀ = A p₀ z₀ := congrArg _ hz₀
    simp only [e]
    rw [tangentCoordChange_self (mem_extChartAt_source _), pathVelocity_circleCurve, hz₀]
    exact smul_ne_zero Real.two_pi_pos.ne' (h z₀)
  have hσ : ContinuousAt (fun q : P × Circle =>
      (q.1, Manifold.circleSection z₀ q.2 / (2 * π))) (p₀, z₀) :=
    continuousAt_fst.prodMk ((((Manifold.contMDiffAt_circleSection (n := 0)
      z₀).continuousAt).comp (continuousAt_snd (p := (p₀, z₀)))).div_const _)
  filter_upwards [hσ.eventually (hD.and (hDc.eventually_ne hD0))] with q hq h0
  refine hq.2 ?_
  rw [hq.1.2, pathVelocity_circleCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne',
    Manifold.circleExp_circleSection, h0, smul_zero, map_zero]

/-- Transversality of a closed curve, on a compact set of its points, to another is open. -/
theorem eventually_transverseOn [T2Space S] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A B : P → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hA : ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun q : P × ℝ => circleCurve (A q.1) q.2)
    (hB : ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun q : P × ℝ => circleCurve (B q.1) q.2) {p₀ : P}
    {K : Set Circle} (hK : IsCompact K)
    (h : ∀ z ∈ K, ∀ w, A p₀ z = B p₀ w →
      LinearIndependent ℝ ![circleVelocity (A p₀) z, circleVelocity (B p₀) w]) :
    ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K, ∀ w, A p z = B p w →
      LinearIndependent ℝ ![circleVelocity (A p) z, circleVelocity (B p) w] := by
  suffices hs : ∀ᶠ p in 𝓝 p₀, ∀ zw ∈ K ×ˢ (univ : Set Circle), A p zw.1 = B p zw.2 →
      LinearIndependent ℝ ![circleVelocity (A p) zw.1, circleVelocity (B p) zw.2] from
    hs.mono fun p hp z hz w => hp (z, w) ⟨hz, mem_univ _⟩
  refine (hK.prod isCompact_univ).eventually_forall_of_forall_eventually
    (P := fun p (zw : Circle × Circle) => A p zw.1 = B p zw.2 →
      LinearIndependent ℝ ![circleVelocity (A p) zw.1, circleVelocity (B p) zw.2]) ?_
  rintro ⟨z₀, w₀⟩ ⟨hz₀K, -⟩
  by_cases heq : A p₀ z₀ = B p₀ w₀
  · set x := A p₀ z₀ with hxdef
    set s₀ : ℝ := Manifold.circleSection z₀ z₀ / (2 * π) with hs₀
    set t₀ : ℝ := Manifold.circleSection w₀ w₀ / (2 * π) with ht₀
    have hz₀ : Circle.exp (2 * π * s₀) = z₀ := by
      rw [hs₀, mul_div_cancel₀ _ Real.two_pi_pos.ne', Manifold.circleExp_circleSection]
    have hw₀ : Circle.exp (2 * π * t₀) = w₀ := by
      rw [ht₀, mul_div_cancel₀ _ Real.two_pi_pos.ne', Manifold.circleExp_circleSection]
    obtain ⟨DA, hDAc, hDA⟩ := exists_chartDeriv hA (q₀ := (p₀, s₀)) (x := x) (congrArg _ hz₀)
    obtain ⟨DB, hDBc, hDB⟩ := exists_chartDeriv hB (q₀ := (p₀, t₀)) (x := x)
      ((congrArg _ hw₀).trans heq.symm)
    have hd0 : planeDet (DA (p₀, s₀)) (DB (p₀, t₀)) ≠ 0 := by
      rw [(hDA.self_of_nhds).2, (hDB.self_of_nhds).2]
      have eA : circleCurve (A p₀) s₀ = x := congrArg _ hz₀
      have eB : circleCurve (B p₀) t₀ = x := (congrArg _ hw₀).trans heq.symm
      simp only [eA, eB]
      rw [tangentCoordChange_self (mem_extChartAt_source x),
        tangentCoordChange_self (mem_extChartAt_source x)]
      refine planeDet_ne_zero_of_linearIndependent ?_
      rw [pathVelocity_circleCurve, pathVelocity_circleCurve, hz₀, hw₀]
      have h1 := h z₀ hz₀K w₀ heq
      rw [LinearIndependent.pair_iff] at h1 ⊢
      intro a b hab
      rw [smul_smul, smul_smul] at hab
      obtain ⟨ha, hb⟩ := h1 _ _ hab
      exact ⟨(mul_eq_zero.1 ha).resolve_right Real.two_pi_pos.ne',
        (mul_eq_zero.1 hb).resolve_right Real.two_pi_pos.ne'⟩
    have hσ : ContinuousAt (fun q : P × Circle × Circle =>
        (q.1, Manifold.circleSection z₀ q.2.1 / (2 * π))) (p₀, z₀, w₀) :=
      continuousAt_fst.prodMk ((((Manifold.contMDiffAt_circleSection (n := 0)
        z₀).continuousAt).comp' (x := (p₀, z₀, w₀)) (f := fun q : P × Circle × Circle => q.2.1)
        (continuous_fst.comp continuous_snd).continuousAt).div_const _)
    have hτ : ContinuousAt (fun q : P × Circle × Circle =>
        (q.1, Manifold.circleSection w₀ q.2.2 / (2 * π))) (p₀, z₀, w₀) :=
      continuousAt_fst.prodMk ((((Manifold.contMDiffAt_circleSection (n := 0)
        w₀).continuousAt).comp' (x := (p₀, z₀, w₀)) (f := fun q : P × Circle × Circle => q.2.2)
        (continuous_snd.comp continuous_snd).continuousAt).div_const _)
    have hdet : ContinuousAt (fun q : P × Circle × Circle => planeDet
        (DA (q.1, Manifold.circleSection z₀ q.2.1 / (2 * π)))
        (DB (q.1, Manifold.circleSection w₀ q.2.2 / (2 * π)))) (p₀, z₀, w₀) := by
      have h1 : ContinuousAt (fun q : P × Circle × Circle =>
          DA (q.1, Manifold.circleSection z₀ q.2.1 / (2 * π))) (p₀, z₀, w₀) :=
        ContinuousAt.comp (g := DA) (x := (p₀, z₀, w₀)) hDAc hσ
      have h2 : ContinuousAt (fun q : P × Circle × Circle =>
          DB (q.1, Manifold.circleSection w₀ q.2.2 / (2 * π))) (p₀, z₀, w₀) :=
        ContinuousAt.comp (g := DB) (x := (p₀, z₀, w₀)) hDBc hτ
      simp only [planeDet]
      fun_prop
    filter_upwards [hσ.eventually hDA, hτ.eventually hDB, hdet.eventually_ne hd0]
      with q hqA hqB hq0 hqeq
    rw [hqA.2, hqB.2] at hq0
    have eA : circleCurve (A q.1) (Manifold.circleSection z₀ q.2.1 / (2 * π)) = A q.1 q.2.1 := by
      rw [circleCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne', Manifold.circleExp_circleSection]
    have eB : circleCurve (B q.1) (Manifold.circleSection w₀ q.2.2 / (2 * π)) = A q.1 q.2.1 := by
      rw [circleCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne', Manifold.circleExp_circleSection,
        hqeq]
    simp only [eA, eB] at hq0
    rw [planeDet_map, pathVelocity_circleCurve, pathVelocity_circleCurve,
      mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne',
      Manifold.circleExp_circleSection, Manifold.circleExp_circleSection] at hq0
    have hne := Diagram.linearIndependent_of_planeDet_ne_zero (mul_ne_zero_iff.1 hq0).2
    rw [LinearIndependent.pair_iff] at hne ⊢
    intro a b hab
    refine hne a b ?_
    rw [smul_comm a, smul_comm b, ← smul_add, hab, smul_zero]
  · have hcA : Continuous fun q : P × Circle × Circle => A q.1 q.2.1 :=
      (continuous_family_apply hA.continuous).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hcB : Continuous fun q : P × Circle × Circle => B q.1 q.2.2 :=
      (continuous_family_apply hB.continuous).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    filter_upwards [(isOpen_ne_fun hcA hcB).mem_nhds
      (show (p₀, z₀, w₀) ∈ {q : P × Circle × Circle | A q.1 q.2.1 ≠ B q.1 q.2.2} from heq)]
      with q hq hqeq
    exact absurd hqeq hq

/-- **Transversality is open.**  In two smooth families of closed curves the parameters at which
they are transversal form an open set. -/
theorem eventually_areTransverse [T2Space S] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A B : P → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hA : ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun q : P × ℝ => circleCurve (A q.1) q.2)
    (hB : ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun q : P × ℝ => circleCurve (B q.1) q.2) {p₀ : P}
    (h : AreTransverse (A p₀) (B p₀)) : ∀ᶠ p in 𝓝 p₀, AreTransverse (A p) (B p) :=
  (eventually_transverseOn hA hB isCompact_univ fun z _ w => h z w).mono
    fun _ hp z w => hp z (mem_univ z) w

/-- **The bracket along a family.**  Along a smooth family of pairs of immersed transversal
closed curves Goldman's bracket does not change. -/
theorem loopBracket_eq_of_family [T2Space S] [PathConnectedSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {A B : ℝ → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q : ℝ × ℝ => circleCurve (A q.1) q.2)
    (hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q : ℝ × ℝ => circleCurve (B q.1) q.2)
    (hAi : ∀ u z, circleVelocity (A u) z ≠ 0) (hBi : ∀ u z, circleVelocity (B u) z ≠ 0)
    (htr : ∀ u, AreTransverse (A u) (B u)) :
    loopBracket o (A 0) (B 0) = loopBracket o (A 1) (B 1) := by
  have hBconst : ∀ u₀ : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      fun q : ℝ × ℝ => circleCurve (B u₀) q.2 :=
    fun u₀ => (contMDiff_circleCurve (B u₀)).comp contDiff_snd.contMDiff
  have hloc : IsLocallyConstant fun u => loopBracket o (A u) (B u) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ => ?_
    filter_upwards [eventually_areTransverse hA (hBconst u₀) (p₀ := u₀) (B := fun _ => B u₀)
      (htr u₀)] with v hv
    have h1 : loopBracket o (A v) (B u₀) = loopBracket o (A u₀) (B u₀) := by
      rw [← classBracket_mk_eq_loopBracket o (hBi u₀) hv,
        ← classBracket_mk_eq_loopBracket o (hBi u₀) (htr u₀), mk_eq_mk_of_family hA.continuous v u₀]
    rw [← h1, loopBracket_swap o (B v) (A v), loopBracket_swap o (B u₀) (A v),
      ← classBracket_mk_eq_loopBracket o (hAi v) (htr v).symm,
      ← classBracket_mk_eq_loopBracket o (hAi v) hv.symm, mk_eq_mk_of_family hB.continuous v u₀]
  exact hloc.apply_eq_of_preconnectedSpace 0 1

end Goldman

end

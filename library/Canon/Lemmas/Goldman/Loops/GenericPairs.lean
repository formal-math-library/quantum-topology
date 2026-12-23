/-
Goldman's bracket of generic pairs of homotopic curves on a connected surface without boundary.
-/
import Canon.Lemmas.Goldman.Loops.TransverseFamily
import Canon.Lemmas.Skein.Fibred.PositionStep
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Independence of the generic pair

On a connected oriented surface without boundary two generic pairs of homotopic curves have the
same bracket.  The four curves are lifted to disjoint knots of the thickened surface and moved to
knots whose shadows are a diagram, through knots whose shadows keep the two pairs immersed and
transversal; so both brackets are kept.  In a diagram all four curves are transversal to each
other, and the bracket only depends on the class of one curve when the other is fixed.

* `Goldman.exists_isCoreSystem_lift`: closed curves with double points as shadows of knots.
* `Goldman.loopBracket_eq_of_isGenericPair`: independence of the generic pair.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Goldman

section Lift

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The first curve of a generic pair through interior points is a diagram. -/
theorem IsGenericPair.isDiagram_left {α β : C^∞⟮𝓡 1, Circle; J, S⟯} (h : IsGenericPair α β)
    (hint : ∀ z, J.IsInteriorPoint (α z)) :
    IsDiagram J fun _ : Fin 1 => circleCurve α := by
  have hexp : ∀ s t : ℝ, Circle.exp (2 * π * s) = Circle.exp (2 * π * t) →
      SameParam (0 : Fin 1) s 0 t := fun s t e => ⟨rfl, exp_two_pi_mul_eq_iff.1 e⟩
  refine
    { contMDiff := fun _ => contMDiff_circleCurve α
      periodic := fun _ t => by
        show α (Circle.exp (2 * π * (t + 1))) = α (Circle.exp (2 * π * t))
        rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
      velocity_ne_zero := fun _ t => ?_
      isInteriorPoint := fun _ t => hint _
      transverse := fun i t j t' heq hne => ?_
      eq_or_eq := fun i t j t' l t'' h1 h2 hne => ?_ }
  · rw [pathVelocity_circleCurve]
    exact smul_ne_zero Real.two_pi_pos.ne' (h.1 _)
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hne
    have h4 := h.2.2.2 (.inl (Circle.exp (2 * π * t))) (.inl (Circle.exp (2 * π * t')))
      (fun e => hne (hexp t t' (Sum.inl_injective e))) heq
    rw [pathVelocity_circleCurve, pathVelocity_circleCurve]
    rw [LinearIndependent.pair_iff] at h4 ⊢
    intro a b hab
    rw [smul_smul, smul_smul] at hab
    obtain ⟨ha, hb⟩ := h4 _ _ hab
    exact ⟨(mul_eq_zero.1 ha).resolve_right Real.two_pi_pos.ne',
      (mul_eq_zero.1 hb).resolve_right Real.two_pi_pos.ne'⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : l = 0 := Subsingleton.elim _ _
    by_contra hcon
    rw [not_or] at hcon
    have hsub : ({.inl (Circle.exp (2 * π * t)), .inl (Circle.exp (2 * π * t')),
        .inl (Circle.exp (2 * π * t''))} : Set (Circle ⊕ Circle)) ⊆
          Sum.elim α β ⁻¹' {α (Circle.exp (2 * π * t))} := by
      rintro a (rfl | rfl | rfl)
      · rfl
      · exact h1.symm
      · exact h2.symm
    have h3 := (encard_le_encard hsub).trans (h.2.2.1 _)
    rw [encard_insert_of_notMem, encard_pair] at h3
    · norm_num at h3
    · exact fun e => hcon.2 (hexp t' t'' (Sum.inl_injective e))
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun e => hne (hexp t t' (Sum.inl_injective e)),
        fun e => hcon.1 (hexp t t'' (Sum.inl_injective e))⟩

variable [IsManifold J ∞ S] [T2Space S]

/-- **Lifting to knots.**  Closed curves each of which has only transverse double points are the
shadows of a system of disjoint knots of the thickened surface: the heights of the `i`-th curve
are `cos (2π (s - θ)) + 3 i`, for a `θ` at which no double point has equal heights. -/
theorem exists_isCoreSystem_lift {k : ℕ} (c : Fin k → C^∞⟮𝓡 1, Circle; J, S⟯)
    (hc : ∀ i, IsDiagram J fun _ : Fin 1 => circleCurve (c i)) :
    ∃ d : Fin k → ℝ → S × ℝ, Skein.Fibred.IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) d ∧
      ∀ i s, (d i s).1 = circleCurve (c i) s := by
  have hθ : ∀ i, ∃ θ : ℝ, ∀ t t', circleCurve (c i) t = circleCurve (c i) t' →
      ¬ SameParam (0 : Fin 1) t 0 t' →
      Real.cos (2 * π * (t - θ)) ≠ Real.cos (2 * π * (t' - θ)) := by
    intro i
    set P : Set (ℝ × ℝ) := ⋃ n : ℕ, {q : ℝ × ℝ | q ∈ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n ∧
      circleCurve (c i) q.1 = circleCurve (c i) q.2 ∧ ¬ SameParam (0 : Fin 1) q.1 0 q.2} with hP
    have hPc : P.Countable :=
      countable_iUnion fun n => ((hc i).finite_meetings 0 0 (-(n : ℝ)) n).countable
    set B : Set ℝ := (fun q : (ℝ × ℝ) × ℤ => (q.1.1 + q.1.2) / 2 + q.2 / 2) '' (P ×ˢ univ) with hB
    have hBc : B.Countable := (hPc.prod countable_univ).image _
    obtain ⟨θ, hθ⟩ : ∃ θ, θ ∉ B := by
      by_contra hall
      push Not at hall
      exact Cardinal.not_countable_real (hBc.mono fun x _ => hall x)
    refine ⟨θ, fun t t' heq hne hcos => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max |t| |t'|)
    have hmem : (t, t') ∈ P := mem_iUnion.2 ⟨n, ⟨⟨abs_le.1 ((le_max_left _ _).trans hn),
      abs_le.1 ((le_max_right _ _).trans hn)⟩, heq, hne⟩⟩
    obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.1 hcos
    · refine hne ⟨rfl, m, ?_⟩
      have h1 : 2 * π * (t' - t - m) = 0 := by linarith
      linarith [(mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne']
    · refine hθ ⟨((t, t'), -m), ⟨hmem, mem_univ _⟩, ?_⟩
      have h1 : 2 * π * (t + t' - 2 * θ - m) = 0 := by linarith
      have h2 := (mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne'
      push_cast
      linarith
  choose θ hθ using hθ
  set g : Fin k → ℝ → ℝ := fun i s => Real.cos (2 * π * (s - θ i)) + 3 * (i : ℕ) with hg
  refine ⟨fun i s => (circleCurve (c i) s, g i s), ⟨fun i => ?_, fun i s => ?_, fun i s => ?_,
    fun i j s s' heq => ?_, fun i s => ?_⟩, fun i s => rfl⟩
  · exact (contMDiff_circleCurve (c i)).prodMk
      (ContDiff.contMDiff (f := g i) (by simp only [hg]; fun_prop))
  · refine Prod.ext ((hc i).periodic 0 s) ?_
    simp only [hg]
    rw [show 2 * π * (s + 1 - θ i) = 2 * π * (s - θ i) + 2 * π by ring, Real.cos_add_two_pi]
  · set d : ℝ → S × ℝ := fun s => (circleCurve (c i) s, g i s) with hd
    have hds : ContMDiff 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) ∞ d :=
      (contMDiff_circleCurve (c i)).prodMk
        (ContDiff.contMDiff (f := g i) (by simp only [hg]; fun_prop))
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) J (circleCurve (c i)) s) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      change (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ) J (circleCurve (c i)) s) (show ℝ from v) = 0 at hv
      rw [show (show ℝ from v) = (show ℝ from v) • (1 : ℝ) from (mul_one _).symm, map_smul,
        smul_eq_zero] at hv
      exact hv.resolve_right ((hc i).velocity_ne_zero 0 s)
    intro v w hvw
    refine h1 ?_
    have h2 : ∀ u, mfderiv 𝓘(ℝ, ℝ) J (circleCurve (c i)) s u =
        mfderiv (J.prod 𝓘(ℝ, ℝ)) J Prod.fst (d s) (mfderiv 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) d s u) :=
      fun u => mfderiv_comp_apply (f := d) (g := (Prod.fst : S × ℝ → S)) s
        (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp)) (hds.mdifferentiableAt (by simp)) u
    rw [h2 v, h2 w]
    exact congrArg _ hvw
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
    simp only [hg] at h2
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact hθ i s s' h1 (fun hs => hne hs.2) (by linarith)
    · exfalso
      have hij' : (i : ℕ) ≠ (j : ℕ) := fun e => hij (Fin.ext e)
      have h3 := Real.abs_cos_sub_cos_le (2 * π * (s - θ i)) (2 * π * (s' - θ j))
      have b1 := Real.neg_one_le_cos (2 * π * (s - θ i))
      have b2 := Real.cos_le_one (2 * π * (s - θ i))
      have b3 := Real.neg_one_le_cos (2 * π * (s' - θ j))
      have b4 := Real.cos_le_one (2 * π * (s' - θ j))
      rcases lt_or_gt_of_ne hij' with hlt | hlt
      · have h5 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
        linarith
      · have h5 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
        linarith
  · change (circleCurve (c i) s, g i s) ∈ (J.prod 𝓘(ℝ, ℝ)).interior (S × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨(hc i).isInteriorPoint 0 s, BoundarylessManifold.isInteriorPoint⟩

end Lift

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [T2Space F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n S D : ℕ} {c : Fin n → ℝ → M} {x₀ : EuclideanSpace ℝ (Fin 2)}

open Skein.Fibred Reidemeister.Smooth in
/-- The pushed cores depend smoothly on the coefficients and the parameter. -/
theorem contMDiff_pushCore_coeff (h : Skein.Fibred.IsFibreChart o p e ψ)
    (hp : Skein.Fibred.IsFibred o p) (hc : Skein.Fibred.IsCoreSystem I c) (i : Fin n) :
    ContMDiff 𝓘(ℝ, (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) I ∞
      fun q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        pushCore p e ψ S D x₀ c q.1 i q.2 := by
  have hθ := fun i => h.contDiff_damp (x₀ := x₀) hp hc i
  have hG := fun i => h.contDiff_chartCore (x₀ := x₀) hp hc i
  have hlift := contDiff_staticLift S D hθ hG i
  intro q
  by_cases hs : p (c i q.2) ∈ chartDisc e x₀ (7 / 4)
  · obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hs
    have hev : (fun q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        pushCore p e ψ S D x₀ c q.1 i q.2) =ᶠ[𝓝 q] fun q =>
        ψ (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) q.1 i q.2) := by
      filter_upwards [continuousAt_snd.eventually (hp.eventually_mem_disc hc h1
        (by linarith : dist (e (p (c i q.2))) x₀ < 3))] with q' hq'
      exact h.pushCore_eq hc hq'.1 hq'.2.le
    exact (h.contMDiff.contMDiffAt.comp q hlift.contMDiff.contMDiffAt).congr_of_eventuallyEq hev
  · have hev : (fun q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        pushCore p e ψ S D x₀ c q.1 i q.2) =ᶠ[𝓝 q] fun q => c i q.2 := by
      filter_upwards [continuousAt_snd.eventually
        ((hp.continuous_comp_core hc i).continuousAt.preimage_mem_nhds
          ((h.isClosed_chartDisc x₀ (7 / 4)).isOpen_compl.mem_nhds hs))] with q' hq'
      exact h.pushCore_of_notMem hq'
    exact (((hc.1 i).comp contDiff_snd.contMDiff) q).congr_of_eventuallyEq hev

open Skein.Fibred Reidemeister.Smooth in
omit [T2Space F] [IsManifold I ∞ M] in
/-- The pushed cores have period one. -/
theorem periodic_pushCore (hc : Skein.Fibred.IsCoreSystem I c)
    (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    Function.Periodic (pushCore p e ψ S D x₀ c b i) 1 := by
  intro t
  have h1 := periodic_damp (p := p) (e := e) (x₀ := x₀) hc i t
  have h2 := periodic_chartCore (p := p) (e := e) (ψ := ψ) (x₀ := x₀) hc i t
  simp only [pushCore, staticLift, h1, h2, hc.2.1 i t]

end Push

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]

/-- The four shadows are immersed, and the first two and the last two are transversal. -/
def KeepsPairs (d : Fin 4 → ℝ → S × ℝ) : Prop :=
  ∀ γ : Fin 4 → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, (∀ i t, circleCurve (γ i) t = (d i t).1) →
    (∀ i z, circleVelocity (γ i) z ≠ 0) ∧ AreTransverse (γ 0) (γ 1) ∧ AreTransverse (γ 2) (γ 3)

omit [PathConnectedSpace S] in
/-- Small pushes keep the two pairs. -/
theorem eventually_keepsPairs {o : Manifold.Orientation (𝓡 2) S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (h : Skein.Fibred.IsFibreChart (Skein.thickenedOrientation o) Prod.fst e ψ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {d : Fin 4 → ℝ → S × ℝ}
    (hd : Skein.Fibred.IsCoreSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) d) (hQ : KeepsPairs d) :
    ∀ᶠ a in 𝓝 (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)),
      ∀ u ∈ Icc (0 : ℝ) 1,
        KeepsPairs (Skein.Fibred.pushCore Prod.fst e ψ 43 23 x₀ d (u • a)) := by
  have hp : Skein.Fibred.IsFibred (Skein.thickenedOrientation o) (Prod.fst : S × ℝ → S) :=
    Skein.Fibred.isFibred_fst finrank_euclideanSpace_fin o
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) (𝓡 2) ∞
      fun q : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        (Skein.Fibred.pushCore Prod.fst e ψ 43 23 x₀ d q.1 i q.2).1 := fun i =>
    contMDiff_fst.comp (contMDiff_pushCore_coeff h hp hd i)
  let A : Fin 4 → (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) →
      C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯ := fun i b =>
    closedCurveOf (fun t => (Skein.Fibred.pushCore Prod.fst e ψ 43 23 x₀ d b i t).1)
      ((hsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff)
      fun t => congrArg Prod.fst (periodic_pushCore hd b i t)
  have hA : ∀ i b, circleCurve (A i b) =
      fun t => (Skein.Fibred.pushCore Prod.fst e ψ 43 23 x₀ d b i t).1 := fun i b =>
    circleCurve_closedCurveOf _ _ _
  have hAs : ∀ i, ContMDiff 𝓘(ℝ, (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) (𝓡 2) ∞
      fun q : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        circleCurve (A i q.1) q.2 := fun i => by
    simp only [hA]
    exact hsm i
  obtain ⟨him, h01, h23⟩ := hQ (fun i => A i 0) fun i t => by
    rw [hA, h.pushCore_zero hd]
  have hev : ∀ᶠ b in 𝓝 (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)),
      KeepsPairs (Skein.Fibred.pushCore Prod.fst e ψ 43 23 x₀ d b) := by
    filter_upwards [eventually_all.2 fun i => eventually_immersed (hAs i) (him i),
      eventually_areTransverse (hAs 0) (hAs 1) h01,
      eventually_areTransverse (hAs 2) (hAs 3) h23] with b hb hb01 hb23
    intro γ hγ
    have e1 : γ = fun i => A i b :=
      funext fun i => circleCurve_injective (funext fun t => by rw [hA, hγ])
    subst e1
    exact ⟨hb, hb01, hb23⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun a ha u hu => hball (lt_of_le_of_lt ?_ ha)⟩
  rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hu.2

/-- **Independence of the generic pair.**  On a connected surface without boundary two generic
pairs of homotopic curves have the same bracket. -/
theorem loopBracket_eq_of_isGenericPair (o : Manifold.Orientation (𝓡 2) S)
    {α β α' β' : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (h : IsGenericPair α β) (h' : IsGenericPair α' β')
    (hα : FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S)) =
      FreeLoopClass.mk ⟨α', α'.contMDiff.continuous⟩)
    (hβ : FreeLoopClass.mk (⟨β, β.contMDiff.continuous⟩ : C(Circle, S)) =
      FreeLoopClass.mk ⟨β', β'.contMDiff.continuous⟩) :
    loopBracket o α β = loopBracket o α' β' := by
  have hint : ∀ x : S, (𝓡 2).IsInteriorPoint x := fun _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨d, hd, hdc⟩ := exists_isCoreSystem_lift ![α, β, α', β'] fun i => by
    fin_cases i
    · exact h.isDiagram_left fun _ => hint _
    · exact h.symm.isDiagram_left fun _ => hint _
    · exact h'.isDiagram_left fun _ => hint _
    · exact h'.symm.isDiagram_left fun _ => hint _
  have hQd : KeepsPairs d := by
    intro γ hγ
    have e1 : γ = ![α, β, α', β'] := funext fun i => circleCurve_injective
      (funext fun t => (hγ i t).trans (hdc i t))
    subst e1
    refine ⟨fun i => ?_, h.areTransverse, h'.areTransverse⟩
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h'.1
    · exact h'.2.1
  obtain ⟨C, hC, hC0, hreg, -, hQC⟩ :=
    Skein.Fibred.exists_isCoreFamily_isRegularOver_of_eventually
      (Skein.Fibred.isFibred_fst finrank_euclideanSpace_fin o) hd isOpen_univ
      (fun _ _ => mem_univ _) (Q := KeepsPairs) hQd
      fun e ψ he x₀ d' hd' hQ' => eventually_keepsPairs he x₀ hd' hQ'
  -- the family, reparametrised so that it is defined for all times
  have hst : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      fun q : ℝ × ℝ => (C (Real.smoothTransition q.1) i q.2).1 := fun i =>
    contMDiff_fst.comp ((hC.1 i).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff)
  let A : Fin 4 → ℝ → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯ := fun i u =>
    closedCurveOf (fun t => (C (Real.smoothTransition u) i t).1)
      ((hsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff)
      fun t => congrArg Prod.fst ((hC.2 _ (hst u)).2.1 i t)
  have hA : ∀ i u, circleCurve (A i u) = fun t => (C (Real.smoothTransition u) i t).1 :=
    fun i u => circleCurve_closedCurveOf _ _ _
  have hAs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q : ℝ × ℝ => circleCurve (A i q.1) q.2 :=
    fun i => by
      simp only [hA]
      exact hsm i
  have hkeep := fun u => hQC _ (hst u) (fun i => A i u) fun i t => congrFun (hA i u) t
  have hA0 : ∀ i, A i 0 = ![α, β, α', β'] i := fun i => circleCurve_injective <| by
    rw [hA, Real.smoothTransition.zero, hC0]
    exact funext (hdc i)
  have e01 : loopBracket o α β = loopBracket o (A 0 1) (A 1 1) := by
    have e := loopBracket_eq_of_family o (hAs 0) (hAs 1) (fun u => (hkeep u).1 0)
      (fun u => (hkeep u).1 1) fun u => (hkeep u).2.1
    rw [hA0, hA0] at e
    exact e
  have e23 : loopBracket o α' β' = loopBracket o (A 2 1) (A 3 1) := by
    have e := loopBracket_eq_of_family o (hAs 2) (hAs 3) (fun u => (hkeep u).1 2)
      (fun u => (hkeep u).1 3) fun u => (hkeep u).2.2
    rw [hA0, hA0] at e
    exact e
  have hdiag : IsDiagram (𝓡 2) fun i => circleCurve (A i 1) := by
    simp only [hA, Real.smoothTransition.one]
    exact isDiagram_of_isRegularOver o (hC.2 1 (right_mem_Icc.2 zero_le_one)) hreg
  have hcls : ∀ i, FreeLoopClass.mk (⟨A i 1, (A i 1).contMDiff.continuous⟩ : C(Circle, S)) =
      FreeLoopClass.mk ⟨![α, β, α', β'] i, (![α, β, α', β'] i).contMDiff.continuous⟩ := fun i =>
    (mk_eq_mk_of_family (hAs i).continuous 1 0).trans
      (congrArg (fun γ : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯ =>
        FreeLoopClass.mk (⟨γ, γ.contMDiff.continuous⟩ : C(Circle, S))) (hA0 i))
  have himm := fun i => hdiag.circleVelocity_ne_zero i
  have hc02 := ((hcls 0).trans hα).trans (hcls 2).symm
  have hc13 := ((hcls 1).trans hβ).trans (hcls 3).symm
  rw [e01, e23, ← classBracket_mk_eq_loopBracket o (himm 1) (hdiag.areTransverse (by decide)),
    hc02, classBracket_mk_eq_loopBracket o (himm 1) (hdiag.areTransverse (by decide)),
    loopBracket_swap o (A 1 1) (A 2 1), loopBracket_swap o (A 3 1) (A 2 1),
    ← classBracket_mk_eq_loopBracket o (himm 2) (hdiag.areTransverse (by decide)), hc13,
    classBracket_mk_eq_loopBracket o (himm 2) (hdiag.areTransverse (by decide))]

end Goldman

end

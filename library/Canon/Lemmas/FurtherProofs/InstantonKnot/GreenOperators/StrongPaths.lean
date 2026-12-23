/-
Signs of operators over a line while their limits move only strongly.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyLegs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums

/-!
# Limits which move strongly

The sections over a family of closed manifolds are carried along by diffeomorphisms, and bounded
operators on them then move only strongly, not in norm.  But the Green operators of static operators
have values in the image of a compact operator.  So the operators `1 + b R` move in norm, and signs
which agree with complex ones do not jump.

## Main definition

* `FurtherProofs.InstantonKnot.HasCompactValues R`: the values are in the image of a compact
  operator.

## Main results

* `FurtherProofs.InstantonKnot.AreLinearSignsOver.eq_of_strong`: **signs do not jump** while the
  limits move strongly.
* `FurtherProofs.InstantonKnot.AreCopiesSigns.agreeAlong_of_strong`: the same for two copies.
-/

open Filter MeasureTheory Set Topology
open AffineMap (lineMap lineMap_apply_module')
open FurtherProofs.PropertyP

open private operatorEquiv_refl from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns

noncomputable section

namespace FurtherProofs.InstantonKnot

section Values

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- The values of `R f` are in the image of a compact operator. -/
def HasCompactValues (R : PathOperator H) : Prop :=
  ∃ G ∈ approximable H H, ∃ S : PathOperator H, R = G.compLpL 2 volume ∘L S

/-- **Static operators** with a compact inverse. -/
theorem IsStatic.hasCompactValues [CompleteSpace H] {a : ℝ} {R : PathOperator H}
    (h : IsStatic a R) : HasCompactValues R := by
  obtain ⟨G, hG, hc, -, rfl⟩ := h
  refine ⟨G, mem_approximable_of_isCompactOperator hc, a • staticInverse G,
    ContinuousLinearMap.ext fun f => ?_⟩
  exact (congrArg (a • ·) (timeGreen_apply hG f)).trans (map_smul _ _ _).symm

/-- **Direct sums.** -/
theorem HasCompactValues.sum {R : PathOperator H} {R' : PathOperator H'} (h : HasCompactValues R)
    (h' : HasCompactValues R') : HasCompactValues (greenSum R R') := by
  obtain ⟨G, hG, S, rfl⟩ := h
  obtain ⟨G', hG', S', rfl⟩ := h'
  refine ⟨termSum G G', comp_mem_approximable _ (mem_approximable_comp
    (prodMap_mem_approximable hG hG') _), greenSum S S',
      ContinuousLinearMap.ext fun f => (lpProd H H' volume).injective ?_⟩
  have h1 := lpProd_compLpL_termSum G G' (greenSum S S' f)
  rw [lpProd_greenSum] at h1 ⊢
  exact h1.symm

/-- The values are almost in a space of finite dimension. -/
private theorem HasCompactValues.mem_closure {R : PathOperator H} (h : HasCompactValues R) :
    R ∈ closure ((fun P : H →L[ℝ] H => P.compLpL 2 volume ∘L R) '' finiteRank H H) := by
  obtain ⟨G, hG, S, rfl⟩ := h
  have h1 : Continuous fun K : H →L[ℝ] H => K.compLpL 2 (volume : Measure ℝ) ∘L S :=
    (ContinuousLinearMap.compLpL₂ 2 volume (.id ℝ (H →L[ℝ] H))).continuous.clm_comp
      continuous_const
  have h2 : G ∈ closure ((fun P : H →L[ℝ] H => P ∘L G) '' finiteRank H H) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨F, hF, h⟩ := Metric.mem_closure_iff.1 hG ε hε
    have := mem_finiteRank_iff.1 hF
    refine ⟨_, ⟨F.range.starProjection, mem_finiteRank_iff.2 ?_, rfl⟩, lt_of_le_of_lt ?_ h⟩
    · rw [Submodule.range_starProjection]
      infer_instance
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    refine le_trans ?_ ((G - F).le_opNorm x)
    change ‖G x - F.range.starProjection (G x)‖ ≤ ‖G x - F x‖
    rw [Submodule.starProjection_minimal]
    refine ciInf_le ⟨0, ?_⟩ (⟨F x, x, rfl⟩ : F.range)
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _
  refine map_mem_closure (f := fun K : H →L[ℝ] H => K.compLpL 2 (volume : Measure ℝ) ∘L S) h1 h2 ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨P, hP, ContinuousLinearMap.ext fun f => compLpL_compLpL P G (S f)⟩

end Values

section Single

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The path `p` after the operator `P`, up to a term such that it leads to a complex linear limit,
too. -/
private def finitePath (J C P : H →L[ℝ] H) (p : unitInterval → H →L[ℝ] H) (z : unitInterval) :
    H →L[ℝ] H :=
  p 0 + (p z - p 0) ∘L P + (z : ℝ) •
    (linearTerm J C 1 (p 0 + (p 1 - p 0) ∘L P) - (p 0 + (p 1 - p 0) ∘L P))

private theorem finitePath_sub {J C : H →L[ℝ] H} {p : unitInterval → H →L[ℝ] H}
    (hp : conjugateTerm J C (p 1) = p 1) (P : H →L[ℝ] H) (z : unitInterval) :
    finitePath J C P p z - p z = (p z - p 0) ∘L (P - .id ℝ H) - (z / 2 : ℝ) •
      ((p 1 - p 0) ∘L (P - .id ℝ H) + J ∘L (p 1 - p 0) ∘L (P - .id ℝ H) ∘L J) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : -(J (p 1 (J x)) + J (C x)) = p 1 x := DFunLike.congr_fun hp x
  have h2 : J (C x) = -(p 1 x + J (p 1 (J x))) := by
    rw [← h1]
    abel
  simp only [finitePath, linearTerm, conjugateTerm, AffineMap.lineMap_apply_module', add_apply,
    sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, h2,
    ContinuousLinearMap.id_apply, Set.Icc.coe_one]
  module

private theorem conjugateTerm_lineMap (J C a b : H →L[ℝ] H) (s : ℝ) :
    conjugateTerm J C (lineMap a b s) =
      lineMap (conjugateTerm J C a) (conjugateTerm J C b) s := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [conjugateTerm, lineMap_apply_module', add_apply, neg_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul]
  module

private theorem greenOperator_const (R : PathOperator H) (β : H →L[ℝ] H) :
    greenOperator R (.const ℝ β) = .id ℝ (SquarePaths H) + β.compLpL 2 volume ∘L R :=
  ContinuousLinearMap.ext fun f => congrArg (f + ·) (fibreMul_const β (R f))

/-- **Paths of static operators** may be replaced by such of finite rank. -/
private theorem exists_isInvertible_finitePath [CompleteSpace H] {R : PathOperator H}
    {J C : H →L[ℝ] H} (hJ : IsComplexFor R J C) (hR : HasCompactValues R)
    {p : unitInterval → H →L[ℝ] H} (hp : IsLinearPath R J C p) :
    ∃ P ∈ finiteRank H H, ∀ s z : unitInterval, (greenOperator R
      (.const ℝ (lineMap (p z) (finitePath J C P p z) (s : ℝ)))).IsInvertible := by
  let c : (H →L[ℝ] H) →L[ℝ] PathOperator H := .compLpL₂ 2 volume (.id ℝ (H →L[ℝ] H))
  let D (Q : PathOperator H) (z : unitInterval) : PathOperator H :=
    c (p z - p 0) ∘L (Q - R) - (z / 2 : ℝ) •
      (c (p 1 - p 0) ∘L (Q - R) + c J ∘L c (p 1 - p 0) ∘L (Q - R) ∘L onUnknowns R J C)
  have hp' := hp.continuous
  have hD : Continuous fun y : PathOperator H × (unitInterval × unitInterval) =>
      greenOperator R (.const ℝ (p y.2.2)) + (y.2.1 : ℝ) • D y.1 y.2.2 := by
    have h1 := continuous_greenOperator_const (R := fun _ : unitInterval => R) continuous_const hp'
    have h2 : Continuous fun y : PathOperator H × (unitInterval × unitInterval) => D y.1 y.2.2 := by
      simp only [D]
      fun_prop
    exact (h1.comp (continuous_snd.comp continuous_snd)).add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul h2)
  have h1 : ∀ᶠ Q in 𝓝 R, ∀ y ∈ univ (α := unitInterval × unitInterval),
      (greenOperator R (.const ℝ (p y.2)) + (y.1 : ℝ) • D Q y.2).IsInvertible := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    refine hD.continuousAt.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds ?_)
    have h1 : D R y.2 = 0 := by
      simp only [D, sub_self, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
        add_zero, smul_zero]
    change (greenOperator R (.const ℝ (p y.2)) + (y.1 : ℝ) • D R y.2).IsInvertible
    rw [h1, smul_zero, add_zero]
    exact hp.isInvertible y.2
  obtain ⟨_, h2, P, hP, rfl⟩ := mem_closure_iff_nhds.1 hR.mem_closure _ h1
  refine ⟨P, hP, fun s z => ?_⟩
  have h3 := h2 (s, z) (mem_univ _)
  have h4 (β : H →L[ℝ] H) : greenOperator R (.const ℝ β) = .id ℝ (SquarePaths H) + c β ∘L R :=
    greenOperator_const R β
  have h5 (f : SquarePaths H) : c (P - .id ℝ H) f = P.compLpL 2 volume f - f :=
    (sub_compLpL P (.id ℝ H) f).trans (congrArg (P.compLpL 2 volume f - ·)
      (Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)))
  have h6 : D (P.compLpL 2 volume ∘L R) z = c (finitePath J C P p z - p z) ∘L R := by
    refine ContinuousLinearMap.ext fun f => ?_
    have h7 (A B : H →L[ℝ] H) (f : SquarePaths H) : c (A ∘L B) f = c A (c B f) :=
      (compLpL_compLpL A B f).symm
    have h8 : R (onUnknowns R J C f) = c J (R f) := hJ.apply_onUnknowns f
    rw [finitePath_sub hp.conjugateTerm_one, map_sub, map_smul, map_add]
    simp only [D, ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, h7, h5, h8]
  have h7 : greenOperator R (.const ℝ (lineMap (p z) (finitePath J C P p z) (s : ℝ))) =
      greenOperator R (.const ℝ (p z)) + (s : ℝ) • (c (finitePath J C P p z - p z) ∘L R) := by
    rw [h4, h4, lineMap_apply_module', map_add, map_smul, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.smul_comp]
    abel
  rw [h7, ← h6]
  exact h3

end Single

section Strong

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Maps of finite rank turn strong continuity into continuity. -/
private theorem continuous_comp_finiteRank {Y : Type*} [TopologicalSpace Y] {X : Y → K →L[ℝ] K}
    (hX : ∀ k, Continuous fun y => X y k) {P : K →L[ℝ] K} (hP : P ∈ finiteRank K K) :
    Continuous fun y => X y ∘L P := by
  obtain ⟨n, φ, u, rfl⟩ := exists_eq_sum_smulRight hP
  have h1 : Continuous fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ K K (φ i) (X y (u i)) :=
    continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ K K (φ i)).continuous.comp (hX (u i))
  refine h1.congr fun y => ContinuousLinearMap.ext fun k => ?_
  simp

/-- **Limits which move strongly** move in norm after operators with compact values. -/
private theorem continuous_compLpL_comp [CompleteSpace K] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {X : Y → K →L[ℝ] K} (hX : ∀ k, Continuous fun y => X y k)
    {R : Y → PathOperator K} (hR : Continuous R) (hR' : ∀ y, HasCompactValues (R y)) :
    Continuous fun y => (X y).compLpL 2 volume ∘L R y := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := X) fun k => by
    obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (hX k).continuousOn
    exact ⟨c, fun y => hc y (mem_univ y)⟩
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h1 : Tendsto (fun y => (X y).compLpL 2 volume ∘L R y₀) (𝓝 y₀)
      (𝓝 ((X y₀).compLpL 2 volume ∘L R y₀)) := by
    obtain ⟨G, hG, S, hS⟩ := hR' y₀
    have h1 := tendsto_comp_of_mem_approximable hG (.of_forall hC) fun k => (hX k).tendsto y₀
    have h2 : Continuous fun T : K →L[ℝ] K => T.compLpL 2 (volume : Measure ℝ) ∘L S :=
      (ContinuousLinearMap.compLpL₂ 2 volume (.id ℝ (K →L[ℝ] K))).continuous.clm_comp
        continuous_const
    have h3 (y) : (X y).compLpL 2 volume ∘L R y₀ = (X y ∘L G).compLpL 2 volume ∘L S := by
      rw [hS]
      exact ContinuousLinearMap.ext fun f => compLpL_compLpL (X y) G (S f)
    simp only [h3]
    exact (h2.tendsto _).comp h1
  have h2 : Tendsto (fun y => (X y).compLpL 2 volume ∘L (R y - R y₀)) (𝓝 y₀) (𝓝 0) := by
    refine squeeze_zero_norm (E := PathOperator K) (a := fun y => C * ‖R y - R y₀‖) (fun y => ?_) ?_
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_compLpL_le _).trans (hC y)) (norm_nonneg _))
    · have h3 : Continuous fun y => C * ‖R y - R y₀‖ :=
        continuous_const.mul ((continuous_norm (E := PathOperator K)).comp
          (hR.sub (continuous_const (y := R y₀))))
      have h3 := h3.tendsto y₀
      rwa [sub_self, ContinuousLinearMap.opNorm_zero, mul_zero] at h3
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3.congr fun y => by rw [← ContinuousLinearMap.comp_add, add_sub_cancel]

variable {J C : unitInterval → K →L[ℝ] K} {X : unitInterval → unitInterval → K →L[ℝ] K}

/-- Paths of finite rank move in norm. -/
private theorem continuous_finitePath (hJ : Continuous J) (hC : Continuous C)
    (hX : ∀ k, Continuous fun y : unitInterval × unitInterval => X y.1 y.2 k)
    (hX₀ : Continuous fun v => X v 0) {P : K →L[ℝ] K} (hP : P ∈ finiteRank K K) :
    Continuous fun y : unitInterval × unitInterval => finitePath (J y.1) (C y.1) P (X y.1) y.2 := by
  have h1 : Continuous fun y : unitInterval × unitInterval => (X y.1 y.2 - X y.1 0) ∘L P :=
    continuous_comp_finiteRank (fun k => (hX k).sub ((hX k).comp (f := fun y => (y.1, 0))
      (by fun_prop))) hP
  have h2 : Continuous fun v => (X v 1 - X v 0) ∘L P := h1.comp (f := fun v => (v, 1)) (by fun_prop)
  have h3 : Continuous fun v => X v 0 + (X v 1 - X v 0) ∘L P := hX₀.add h2
  have h4 {γ : unitInterval → K →L[ℝ] K} (hγ : Continuous γ) :
      Continuous fun v => linearTerm (J v) (C v) 1 (γ v) := by
    simp only [linearTerm, conjugateTerm, lineMap_apply_module']
    fun_prop
  exact ((hX₀.comp continuous_fst).add h1).add ((continuous_subtype_val.comp continuous_snd).smul
    (((h4 h3).sub h3).comp continuous_fst))

/-- **Limits which move strongly** may be replaced by such which move in norm. -/
private theorem exists_eventually_isLinearPath [CompleteSpace K] {R : unitInterval → PathOperator K}
    (hR : Continuous R) (hJ : Continuous J) (hC : Continuous C)
    (hJC : ∀ v, IsComplexFor (R v) (J v) (C v)) (hR' : ∀ v, HasCompactValues (R v))
    (hX : ∀ k, Continuous fun y : unitInterval × unitInterval => X y.1 y.2 k)
    (hX₀ : Continuous fun v => X v 0) (hp : ∀ v, IsLinearPath (R v) (J v) (C v) (X v))
    (v₀ : unitInterval) : ∃ P ∈ finiteRank K K, ∀ᶠ v in 𝓝 v₀, ∀ s : unitInterval,
      IsLinearPath (R v) (J v) (C v) fun z =>
        lineMap (X v z) (finitePath (J v) (C v) P (X v) z) (s : ℝ) := by
  obtain ⟨P, hP, h1⟩ := exists_isInvertible_finitePath (hJC v₀) (hR' v₀) (hp v₀)
  refine ⟨P, hP, ?_⟩
  have h2 := continuous_finitePath hJ hC hX hX₀ hP
  have h3 : Continuous fun y : unitInterval × (unitInterval × unitInterval) =>
      greenOperator (R y.1) (.const ℝ (lineMap (X y.1 y.2.2)
        (finitePath (J y.1) (C y.1) P (X y.1) y.2.2) (y.2.1 : ℝ))) := by
    have h3 := (continuous_compLpL_comp hX (hR.comp continuous_fst) fun y => hR' y.1).const_add
      (.id ℝ (SquarePaths K))
    have h4 := continuous_greenOperator_const (hR.comp continuous_fst) h2
    have h5 (y : unitInterval × (unitInterval × unitInterval)) : greenOperator (R y.1) (.const ℝ
        (lineMap (X y.1 y.2.2) (finitePath (J y.1) (C y.1) P (X y.1) y.2.2) (y.2.1 : ℝ))) =
          lineMap (.id ℝ (SquarePaths K) + (X y.1 y.2.2).compLpL 2 volume ∘L R y.1)
            (greenOperator (R y.1) (.const ℝ (finitePath (J y.1) (C y.1) P (X y.1) y.2.2)))
              (y.2.1 : ℝ) := by
      rw [← greenOperator_const, ← greenOperator_lineMap]
      rfl
    have h6 : Continuous fun y : unitInterval × (unitInterval × unitInterval) => (y.1, y.2.2) := by
      fun_prop
    exact (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul
      ((h4.comp h6).sub (h3.comp h6))).add (h3.comp h6)).congr fun y =>
        (lineMap_apply_module' _ _ _).symm.trans (h5 y).symm
  have h4 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := v₀)
    (P := fun v (y : unitInterval × unitInterval) => (greenOperator (R v) (.const ℝ
      (lineMap (X v y.2) (finitePath (J v) (C v) P (X v) y.2) (y.1 : ℝ)))).IsInvertible)
    fun y _ => h3.continuousAt.eventually (h1 y.1 y.2).eventually_nhds
  filter_upwards [h4] with v h4 s
  refine ⟨?_, fun z => h4 (s, z) (mem_univ _), ?_⟩
  · have h5 := (hp v).continuous
    have h6 := h2.comp (f := fun z => (v, z)) (by fun_prop)
    simp only [lineMap_apply_module']
    exact ((h6.sub h5).const_smul (s : ℝ)).add h5
  · have h5 : finitePath (J v) (C v) P (X v) 1 =
        linearTerm (J v) (C v) 1 (X v 0 + (X v 1 - X v 0) ∘L P) := by
      simp [finitePath]
    have h6 := (hJC v).conjugateTerm_linearTerm (X v 0 + (X v 1 - X v 0) ∘L P)
    have h7 := (hp v).conjugateTerm_one
    rw [h5, conjugateTerm_lineMap, h6, h7]

end Strong

section Signs

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem HasCompactValues.congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : PathOperator H} (h : HasCompactValues R) (A : H ≃L[ℝ] K) :
    HasCompactValues (operatorEquiv A R) := by
  obtain ⟨G, hG, S, rfl⟩ := h
  refine ⟨A.arrowCongr A G, comp_mem_approximable _ (mem_approximable_comp hG _),
    operatorEquiv A S, ContinuousLinearMap.ext fun f => ?_⟩
  obtain ⟨f, rfl⟩ := (pathEquiv A).surjective f
  have h1 : A.arrowCongr A G ∘L A = A ∘L G :=
    ContinuousLinearMap.ext fun x => congrArg (fun x => A (G x)) (A.symm_apply_apply x)
  refine (operatorEquiv_apply_pathEquiv A f).trans (Eq.trans ?_
    (congrArg ((A.arrowCongr A G).compLpL 2 volume) (operatorEquiv_apply_pathEquiv A f).symm))
  exact (compLpL_compLpL (A : H →L[ℝ] K) G (S f)).trans ((congrArg (fun L : H →L[ℝ] K =>
    L.compLpL 2 volume (S f)) h1).symm.trans (compLpL_compLpL _ _ _).symm)

private theorem IsLinearPath.of_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : PathOperator H} {J C : H →L[ℝ] H} (A : H ≃L[ℝ] K) {p : unitInterval → H →L[ℝ] H}
    {p' : unitInterval → K →L[ℝ] K}
    (h : IsLinearPath (operatorEquiv A R) (A.arrowCongr A J) (A.arrowCongr A C) p')
    (hp : ∀ z, A.symm.arrowCongr A.symm (p' z) = p z) : IsLinearPath R J C p := by
  have h1 := h.congr A.symm
  have h2 (L : H →L[ℝ] H) : A.symm.arrowCongr A.symm (A.arrowCongr A L) = L :=
    (A.arrowCongr A).symm_apply_apply L
  have h3 : operatorEquiv A.symm (operatorEquiv A R) = R := (operatorEquiv A).symm_apply_apply R
  rwa [h2, h2, h3, funext hp] at h1

variable [CompleteSpace K] {W : Type*} [TopologicalSpace W] {S : W → Type*}
  [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] {A : ∀ w, S w ≃L[ℝ] K} {σ : ℝ}
  {hσ : σ * σ = 1} {R : ∀ w, PathOperator (S w)} {J C r : ∀ w, S w →L[ℝ] S w}
  {f : ∀ w, (unitInterval → S w →L[ℝ] S w) →
    BorderFunction (SquarePaths (S w)) (SquarePaths (S w))}

/-- **Signs do not jump** if the limits between both ends of the paths move only strongly. -/
theorem AreLinearSignsOver.eq_of_strong (hf : AreLinearSignsOver A hσ R J C r f)
    {ℓ : unitInterval → W} (hℓ : Continuous ℓ)
    (hR : Continuous fun v => operatorEquiv (A (ℓ v)) (R (ℓ v)))
    (hR' : ∀ v, HasCompactValues (R (ℓ v)))
    (hJ : Continuous fun v => (A (ℓ v)).arrowCongr (A (ℓ v)) (J (ℓ v)))
    (hC : Continuous fun v => (A (ℓ v)).arrowCongr (A (ℓ v)) (C (ℓ v)))
    (hJC : ∀ v, IsComplexFor (R (ℓ v)) (J (ℓ v)) (C (ℓ v)))
    {x : ∀ v, unitInterval → S (ℓ v) →L[ℝ] S (ℓ v)}
    (hx : ∀ k, Continuous fun y : unitInterval × unitInterval =>
      (A (ℓ y.1)).arrowCongr (A (ℓ y.1)) (x y.1 y.2) k)
    (hx₀ : Continuous fun v => (A (ℓ v)).arrowCongr (A (ℓ v)) (x v 0))
    (hp : ∀ v, IsLinearPath (R (ℓ v)) (J (ℓ v)) (C (ℓ v)) (x v)) {p q : ℕ}
    {T : ∀ v, SquarePaths (S (ℓ v)) × (Fin p → ℝ) →L[ℝ] SquarePaths (S (ℓ v)) × (Fin q → ℝ)}
    (hT : Continuous fun v => carried (pathEquiv (A (ℓ v))) (pathEquiv (A (ℓ v))) (T v))
    (hT' : ∀ v, corner (T v) ∈ greenHull σ (R (ℓ v)) (r (ℓ v)) (x v 0))
    (hTi : ∀ v, (T v).IsInvertible) : f (ℓ 0) (x 0) (T 0) = f (ℓ 1) (x 1) (T 1) := by
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  suffices h : IsLocallyConstant fun v => f (ℓ v) (x v) (T v) from
    h.apply_eq_of_preconnectedSpace 0 1
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun v₀ => ?_
  obtain ⟨P, hP, h1⟩ := exists_eventually_isLinearPath hR hJ hC (fun v => (hJC v).congr (A (ℓ v)))
    (fun v => (hR' v).congr (A (ℓ v))) hx hx₀ (fun v => (hp v).congr (A (ℓ v))) v₀
  let X (v z : unitInterval) : K →L[ℝ] K := (A (ℓ v)).arrowCongr (A (ℓ v)) (x v z)
  let X' (v : unitInterval) : unitInterval → K →L[ℝ] K := finitePath
    ((A (ℓ v)).arrowCongr (A (ℓ v)) (J (ℓ v))) ((A (ℓ v)).arrowCongr (A (ℓ v)) (C (ℓ v))) P (X v)
  let y (v s z : unitInterval) : S (ℓ v) →L[ℝ] S (ℓ v) :=
    (A (ℓ v)).symm.arrowCongr (A (ℓ v)).symm (lineMap (X v z) (X' v z) (s : ℝ))
  have h2 : ∀ᶠ v in 𝓝 v₀, ∀ s, IsLinearPath (R (ℓ v)) (J (ℓ v)) (C (ℓ v)) (y v s) :=
    h1.mono fun v h s => .of_congr (A (ℓ v)) (h s) fun _ => rfl
  have h3 (v z) : y v 0 z = x v z := by
    change (A (ℓ v)).symm.arrowCongr (A (ℓ v)).symm (lineMap (X v z) (X' v z) (0 : ℝ)) = _
    rw [AffineMap.lineMap_apply_zero]
    exact ((A (ℓ v)).arrowCongr (A (ℓ v))).symm_apply_apply _
  have h4 (v s) : y v s 0 = x v 0 := by
    have h4 : X' v 0 = X v 0 := by simp [X', finitePath]
    refine Eq.trans ?_ (h3 v 0)
    simp only [y, h4, AffineMap.lineMap_same_apply]
  have h5 (v s z) : (A (ℓ v)).arrowCongr (A (ℓ v)) (y v s z) = lineMap (X v z) (X' v z) (s : ℝ) :=
    ((A (ℓ v)).arrowCongr (A (ℓ v))).apply_symm_apply _
  have h6 := continuous_finitePath (X := X) hJ hC hx hx₀ hP
  -- the limits are replaced
  have h7 : ∀ᶠ v in 𝓝 v₀, f (ℓ v) (x v) (T v) = f (ℓ v) (y v 1) (T v) := by
    filter_upwards [h2] with v h2
    have h7 := hf.eq_of_continuous (ℓ := fun _ => ℓ v) continuous_const (x := y v)
      (T := fun _ => T v) ?_ continuous_const h2 (fun s => (h4 v s).symm ▸ hT' v) fun _ => hTi v
    · rwa [funext (h3 v)] at h7
    · have h8 : Continuous (X v) :=
        ((A (ℓ v)).arrowCongr (A (ℓ v))).continuous.comp (hp v).continuous
      have h9 : Continuous (X' v) := h6.comp (f := fun z => (v, z)) (by fun_prop)
      simp only [h5, lineMap_apply_module']
      fun_prop
  -- the new limits move in norm
  obtain ⟨V, ⟨hV, hVc⟩, hV'⟩ := (path_connected_basis v₀).mem_iff.1 h2
  filter_upwards [hV, h7] with v hv h8
  obtain ⟨γ, hγ⟩ := hVc.joinedIn v₀ (mem_of_mem_nhds hV) v hv
  have h9 := hf.eq_of_continuous (hℓ.comp γ.continuous) (x := fun u => y (γ u) 1)
    (T := fun u => T (γ u)) ?_ (hT.comp γ.continuous) (fun u => hV' (hγ u) 1)
      (fun u => (h4 (γ u) 1).symm ▸ hT' (γ u)) fun u => hTi (γ u)
  · replace h9 : f (ℓ (γ 0)) (y (γ 0) 1) (T (γ 0)) = f (ℓ (γ 1)) (y (γ 1) 1) (T (γ 1)) := h9
    rw [γ.source, γ.target] at h9
    exact h8.trans (h9.symm.trans h7.self_of_nhds.symm)
  · refine (h6.comp (f := fun y : unitInterval × unitInterval => (γ y.1, y.2))
      (by fun_prop)).congr fun u => ?_
    refine Eq.trans ?_ (h5 (γ u.1) 1 u.2).symm
    exact (AffineMap.lineMap_apply_one _ _).symm

/-- **Signs agree along a path** if the limits move strongly. -/
theorem AreLinearSignsOver.agreeAlong_of_strong (hf : AreLinearSignsOver A hσ R J C (fun _ => 0) f)
    {ℓ : unitInterval → W} (hℓ : Continuous ℓ)
    (hR : Continuous fun v => operatorEquiv (A (ℓ v)) (R (ℓ v)))
    (hR' : ∀ v, HasCompactValues (R (ℓ v)))
    (hJ : Continuous fun v => (A (ℓ v)).arrowCongr (A (ℓ v)) (J (ℓ v)))
    (hC : Continuous fun v => (A (ℓ v)).arrowCongr (A (ℓ v)) (C (ℓ v)))
    (hJC : ∀ v, IsComplexFor (R (ℓ v)) (J (ℓ v)) (C (ℓ v)))
    {x : ∀ v, unitInterval → S (ℓ v) →L[ℝ] S (ℓ v)}
    (hx : ∀ k, Continuous fun y : unitInterval × unitInterval =>
      (A (ℓ y.1)).arrowCongr (A (ℓ y.1)) (x y.1 y.2) k)
    (hx₀ : Continuous fun v => (A (ℓ v)).arrowCongr (A (ℓ v)) (x v 0))
    (hp : ∀ v, IsLinearPath (R (ℓ v)) (J (ℓ v)) (C (ℓ v)) (x v)) :
    AgreeAlong (fun v => A (ℓ v)) σ (fun v => R (ℓ v)) (fun v => x v 0) (f (ℓ 0) (x 0))
      (f (ℓ 1) (x 1)) := by
  intro p q T hT hT' hTi
  rw [hf.eq_of_strong hℓ hR hR' hJ hC hJC hx hx₀ hp hT hT' hTi]
  exact ((hf.areLinearSigns (ℓ 1)).orients (hp 1)).mul_self (hT' 1) (hTi 1)

end Signs

section Copies

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K']
  [CompleteSpace K'] {W : Type*} [TopologicalSpace W] {S S' : W → Type*}
  [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)]
  [∀ w, NormedAddCommGroup (S' w)] [∀ w, InnerProductSpace ℝ (S' w)] [∀ w, CompleteSpace (S' w)]

/-- **Signs for two copies** agree along a path if the limits move strongly. -/
theorem AreCopiesSigns.agreeAlong_of_strong {A : ∀ w, S w ≃L[ℝ] K} {A' : ∀ w, S' w ≃L[ℝ] K'}
    {σ : ℝ} {hσ : σ * σ = 1} {R : PathOperator H} {G : ∀ w, PathOperator (S w)}
    {R' : PathOperator H'} {G' : ∀ w, PathOperator (S' w)}
    {J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)}
    {f : ∀ w, (unitInterval → Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)) →
      BorderFunction (SquarePaths (Copies H (S w) H' (S' w)))
        (SquarePaths (Copies H (S w) H' (S' w)))}
    (hf : AreCopiesSigns A A' hσ R G R' G' J C f) (hJ : AreCopiesStructures A A' R G R' G' J C)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hR : IsStatic a R) (hG : ∀ w, IsStatic b (G w))
    (hR' : IsStatic a R') (hG' : ∀ w, IsStatic b (G' w))
    (hGc : Continuous fun w => operatorEquiv (A w) (G w))
    (hGc' : Continuous fun w => operatorEquiv (A' w) (G' w)) {ℓ : unitInterval → W}
    (hℓ : Continuous ℓ)
    {x : ∀ v, unitInterval → Copies H (S (ℓ v)) H' (S' (ℓ v)) →L[ℝ]
      Copies H (S (ℓ v)) H' (S' (ℓ v))}
    (hx : ∀ k, Continuous fun y : unitInterval × unitInterval =>
      (copiesEquiv H H' (A (ℓ y.1)) (A' (ℓ y.1))).arrowCongr
        (copiesEquiv H H' (A (ℓ y.1)) (A' (ℓ y.1))) (x y.1 y.2) k)
    (hx₀ : Continuous fun v => (copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))).arrowCongr
      (copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))) (x v 0))
    (hp : ∀ v, IsLinearPath (copiesGreen R (G (ℓ v)) R' (G' (ℓ v))) (J (ℓ v)) (C (ℓ v)) (x v)) :
    AgreeAlong (fun v => copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))) σ
      (fun v => copiesGreen R (G (ℓ v)) R' (G' (ℓ v))) (fun v => x v 0) (f (ℓ 0) (x 0))
        (f (ℓ 1) (x 1)) := by
  have h1 := continuous_greenSum (continuous_greenSum (continuous_const (y := R)) (hGc.comp hℓ))
    (continuous_greenSum (continuous_const (y := R')) (hGc'.comp hℓ))
  refine AreLinearSignsOver.agreeAlong_of_strong hf hℓ (h1.congr fun v => ?_)
    (fun v => (hR.hasCompactValues.sum (hG _).hasCompactValues).sum
      (hR'.hasCompactValues.sum (hG' _).hasCompactValues)) (hJ.continuous_structure.comp hℓ)
    (hJ.continuous_term.comp hℓ)
    (fun v => (hJ.isCopiesStructure _).isComplexFor ha hb hR (hG _) hR' (hG' _)) hx hx₀ hp
  rw [operatorEquiv_greenSum, operatorEquiv_greenSum, operatorEquiv_greenSum, operatorEquiv_refl,
    operatorEquiv_refl]
  rfl

end Copies

end FurtherProofs.InstantonKnot

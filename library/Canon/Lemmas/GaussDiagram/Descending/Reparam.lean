/-
Changes of parameter of descending lifts.
-/
import Canon.Lemmas.GaussDiagram.Descending.Heights
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Analysis.PointPush
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Basic

/-!
# Changes of parameter

A change of parameter of the line, the identity far out, moves the double points of a long curve
and keeps it a descending lift over a curve of a descending diagram; the changes between it and
the identity give an isotopy.  Chord ends in the same order are carried to each other by such a
change, so two long curves may be assumed to have the same ends.

## Main definitions and results

* `Descending.ChordTimes.pullback`: the chord ends in the new parameter.
* `Descending.ChordTimes.SameOrder`: the chord ends come in the same order.
* `Descending.exists_reparam`: chord ends in the same order may be assumed equal.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Descending

variable {k : ℕ}

/-- The chord ends read through a strictly increasing change `ψ` of parameter. -/
def ChordTimes.pullback (τ : ChordTimes k) (ψ : ℝ → ℝ) (hψ : StrictMono ψ) : ChordTimes k where
  L i := ψ (τ.L i)
  R i := ψ (τ.R i)
  lt i := hψ (τ.lt i)
  mono := hψ.comp τ.mono
  R_ne_L i j h := τ.R_ne_L i j (hψ.injective h)
  R_injective := hψ.injective.comp τ.R_injective

/-- The ends of the two chord diagrams come in the same order on the line. -/
def ChordTimes.SameOrder (τ τ' : ChordTimes k) : Prop :=
  (∀ i j, τ.R i < τ.L j ↔ τ'.R i < τ'.L j) ∧ ∀ i j, τ.R i < τ.R j ↔ τ'.R i < τ'.R j

/-- Chord ends are determined by the left and right ends. -/
theorem ChordTimes.ext {τ τ' : ChordTimes k} (hL : τ.L = τ'.L) (hR : τ.R = τ'.R) : τ = τ' := by
  cases τ; cases τ'
  cases hL; cases hR
  rfl

/-- The ends in the new parameter are the images of the ends. -/
theorem ChordTimes.ends_pullback (τ : ChordTimes k) {ψ : ℝ → ℝ} (hψ : StrictMono ψ) :
    (τ.pullback ψ hψ).ends = τ.ends.image ψ := by
  classical
  ext t
  simp only [Finset.mem_image, ChordTimes.mem_ends]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨τ.L i, ⟨i, Or.inl rfl⟩, h.symm⟩
    · exact ⟨τ.R i, ⟨i, Or.inr rfl⟩, h.symm⟩
  · rintro ⟨a, ⟨i, ha | ha⟩, hat⟩
    · exact ⟨i, Or.inl (by rw [← hat, ha]; rfl)⟩
    · exact ⟨i, Or.inr (by rw [← hat, ha]; rfl)⟩

/-- A change of parameter that fixes `-M` respects the point before a left end. -/
theorem ChordTimes.prev_pullback (τ : ChordTimes k) {ψ : ℝ → ℝ} (hψ : StrictMono ψ) {M : ℝ}
    (hM : ψ (-M) = -M) (i : Fin k) : (τ.pullback ψ hψ).prev M i = ψ (τ.prev M i) := by
  classical
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx => ?_) ?_
  · rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx, ← hM]
      exact hψ.monotone (τ.neg_le_prev M i)
    · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      rw [τ.ends_pullback hψ] at hx1
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx1
      exact hψ.monotone (τ.le_prev ha (hψ.lt_iff_lt.1 hx2))
  · rcases τ.prev_eq_or M i with h | ⟨h, hlt⟩
    · rw [h, hM]
      exact ChordTimes.neg_le_prev _ M i
    · refine ChordTimes.le_prev _ ?_ (hψ hlt)
      rw [τ.ends_pullback hψ]
      exact Finset.mem_image_of_mem ψ h

variable {τ τ' : ChordTimes k} {ε : Fin k → ℝ} {M η : ℝ} {p : ℝ → ℝ × ℝ} {z θ ψ : ℝ → ℝ}

/-- The inverse of an increasing change of parameter is increasing. -/
theorem strictMono_inverse (hθ : StrictMono θ) (h : ∀ x, θ (ψ x) = x) : StrictMono ψ :=
  fun a b hab => hθ.lt_iff_lt.1 (by rwa [h, h])

/-- A change of parameter carries pairs of chord ends to pairs. -/
theorem isPair_pullback (hψ : StrictMono ψ) (hψθ : ∀ t, ψ (θ t) = t) {t s : ℝ}
    (h : IsPair τ (θ t) (θ s)) : IsPair (τ.pullback ψ hψ) t s := by
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨i, Or.inl ⟨by rw [← hψθ t, h1]; rfl, by rw [← hψθ s, h2]; rfl⟩⟩
  · exact ⟨i, Or.inr ⟨by rw [← hψθ t, h1]; rfl, by rw [← hψθ s, h2]; rfl⟩⟩

/-- The velocity of a curve in a new parameter. -/
theorem deriv_reparam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hθ : ContDiff ℝ ∞ θ) (t : ℝ) :
    deriv (fun t => f (θ t)) t = deriv θ t • deriv f (θ t) :=
  ((hf.differentiable (by simp) _).hasDerivAt.scomp t
    (hθ.differentiable (by simp) t).hasDerivAt).deriv

/-- The area is homogeneous in each vector. -/
theorem det2_smul (a b : ℝ) (u v : ℝ × ℝ) : det2 (a • u) (b • v) = a * b * det2 u v := by
  simp [det2]
  ring

/-- A change of parameter keeps descending lifts. -/
theorem IsDescendingLift.comp (h : IsDescendingLift τ ε M p z) (hθ : ContDiff ℝ ∞ θ)
    (hθd : ∀ t, 0 < deriv θ t) (hψ : StrictMono ψ) (hθψ : ∀ x, θ (ψ x) = x)
    (hψθ : ∀ t, ψ (θ t) = t) {M' : ℝ} (hM : M ≤ M') (hfix : ∀ t, M' ≤ |t| → θ t = t) :
    IsDescendingLift (τ.pullback ψ hψ) ε M' (fun t => p (θ t)) (fun t => z (θ t)) := by
  have hM0 : 0 < M' := h.within.1.trans_le hM
  have hψfix : ∀ t, M' ≤ |t| → ψ t = t := fun t ht => by
    conv_lhs => rw [← hfix t ht]
    exact hψθ t
  have h1 : ψ (-M') = -M' := hψfix _ (le_abs.2 (Or.inr (by rw [neg_neg])))
  have h2 : ψ M' = M' := hψfix _ (le_abs_self M')
  have hw := h.within.mono hM
  refine ⟨h.contDiff_proj.comp hθ, h.contDiff_height.comp hθ,
    ⟨hM0, fun i => ⟨?_, ?_⟩⟩, fun t ht => ?_, fun i => ?_, fun i => ?_,
    fun t s hts he => ?_, fun t => ?_⟩
  · rw [← h1]; exact hψ (hw.2 i).1
  · rw [← h2]; exact hψ (hw.2 i).2
  · rw [hfix t ht]; exact h.eq_axis t (hM.trans ht)
  · simpa [ChordTimes.pullback, hθψ] using h.eq_pair i
  · rw [deriv_reparam h.contDiff_proj hθ, deriv_reparam h.contDiff_proj hθ, det2_smul]
    simp only [ChordTimes.pullback, hθψ]
    have h3 := mul_pos (mul_pos (hθd (ψ (τ.L i))) (hθd (ψ (τ.R i)))) (h.sign_pos i)
    linarith
  · exact (h.lt_of_lt (θ t) (θ s) (strictMono_of_deriv_pos hθd hts) he).imp_left
      (isPair_pullback hψ hψθ)
  · rw [deriv_reparam h.contDiff_proj hθ, deriv_reparam h.contDiff_height hθ]
    rcases h.deriv_neg (θ t) with h3 | h3
    · exact Or.inl (smul_ne_zero (hθd t).ne' h3)
    · exact Or.inr (by rw [smul_eq_mul]; exact mul_neg_of_pos_of_neg (hθd t) h3)

/-- A change of parameter keeps curves of descending diagrams. -/
theorem IsDescPlane.comp (h : IsDescPlane τ ε M η p) (hθ : ContDiff ℝ ∞ θ)
    (hθd : ∀ t, 0 < deriv θ t) (hψ : StrictMono ψ) (hθψ : ∀ x, θ (ψ x) = x)
    (hψθ : ∀ t, ψ (θ t) = t) (hfix : ∀ t, M ≤ |t| → θ t = t) :
    ∃ η', IsDescPlane (τ.pullback ψ hψ) ε M η' (fun t => p (θ t)) := by
  have hθm := strictMono_of_deriv_pos hθd
  have hψfix : ∀ t, M ≤ |t| → ψ t = t := fun t ht => by
    conv_lhs => rw [← hfix t ht]
    exact hψθ t
  have h1 : ψ (-M) = -M := hψfix _ (le_abs.2 (Or.inr (by rw [neg_neg])))
  have h2 : ψ M = M := hψfix _ (le_abs_self M)
  obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -M - 1) (b := M + 1)).uniformContinuousOn_of_continuous
      hθ.continuous.continuousOn) η h.pos
  set η' := min (d / 2) 1 with hη'
  have hη'0 : 0 < η' := lt_min (half_pos hd) one_pos
  have hclose : ∀ x ∈ Icc (-M) M, θ x - η ≤ θ (x - η') ∧ θ (x + η') ≤ θ x + η := by
    intro x hx
    have hη'1 : η' ≤ 1 := min_le_right _ _
    have hη'd : η' ≤ d / 2 := min_le_left _ _
    have hxm : x ∈ Icc (-M - 1) (M + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have a := huc (x - η') ⟨by linarith [hx.1], by linarith [hx.2]⟩ x hxm
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have b := huc (x + η') ⟨by linarith [hx.1], by linarith [hx.2]⟩ x hxm
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at a b
    constructor <;> linarith
  have hM0 := h.within.1
  have hmemψ : ∀ x ∈ Icc (-M) M, ψ x ∈ Icc (-M) M := fun x hx =>
    ⟨h1 ▸ hψ.monotone hx.1, h2 ▸ hψ.monotone hx.2⟩
  have hsub : ∀ t ∈ (τ.pullback ψ hψ).prohibited M η', θ t ∈ τ.prohibited M η := by
    have hend : ∀ i, τ.prev M i ∈ Icc (-M) M ∧ τ.L i ∈ Icc (-M) M ∧ τ.R i ∈ Icc (-M) M := fun i =>
      ⟨⟨τ.neg_le_prev M i, by linarith [τ.prev_lt h.within i, τ.lt i, (h.within.2 i).2]⟩,
        ⟨(h.within.2 i).1.le, by linarith [τ.lt i, (h.within.2 i).2]⟩,
        ⟨by linarith [τ.lt i, (h.within.2 i).1], (h.within.2 i).2.le⟩⟩
    rintro t (ht | ht | ⟨i, ht | ht⟩)
    · refine Or.inl ?_
      have a := (hclose (-M) ⟨le_rfl, by linarith⟩).2
      rw [hfix (-M) (le_abs.2 (Or.inr (by rw [neg_neg])))] at a
      linarith [hθm.monotone ht]
    · refine Or.inr (Or.inl ?_)
      have a := (hclose M ⟨by linarith, le_rfl⟩).1
      rw [hfix M (le_abs_self M)] at a
      linarith [hθm.monotone ht]
    · refine Or.inr (Or.inr ⟨i, Or.inl ⟨?_, ?_⟩⟩)
      · rw [τ.prev_pullback hψ h1] at ht
        have a := (hclose _ (hmemψ _ (hend i).1)).1
        rw [hθψ] at a
        linarith [hθm.monotone ht.1]
      · have a := (hclose _ (hmemψ _ (hend i).2.1)).2
        rw [hθψ] at a
        exact (hθm.monotone ht.2).trans a
    · refine Or.inr (Or.inr ⟨i, Or.inr ⟨?_, ?_⟩⟩)
      · have a := (hclose _ (hmemψ _ (hend i).2.2)).1
        rw [hθψ] at a
        exact a.trans (hθm.monotone ht.1)
      · have a := (hclose _ (hmemψ _ (hend i).2.2)).2
        rw [hθψ] at a
        exact (hθm.monotone ht.2).trans a
  refine ⟨η', h.contDiff.comp hθ, hη'0, ⟨hM0, fun i => ⟨?_, ?_⟩⟩, fun t ht => ?_, fun i => ?_,
    fun i => ?_, fun t ht s he => ?_, fun t ht => ?_⟩
  · rw [← h1]; exact hψ (h.within.2 i).1
  · rw [← h2]; exact hψ (h.within.2 i).2
  · rw [hfix t ht]; exact h.eq_axis t ht
  · simpa [ChordTimes.pullback, hθψ] using h.eq_pair i
  · rw [deriv_reparam h.contDiff hθ, deriv_reparam h.contDiff hθ, det2_smul]
    simp only [ChordTimes.pullback, hθψ]
    have h3 := mul_pos (mul_pos (hθd (ψ (τ.L i))) (hθd (ψ (τ.R i)))) (h.sign_pos i)
    linarith
  · exact (h.unique (θ t) (hsub t ht) (θ s) he).imp (fun h' => hθm.injective h')
      (isPair_pullback hψ hψθ)
  · rw [deriv_reparam h.contDiff hθ]
    exact smul_ne_zero (hθd t).ne' (h.deriv_ne_zero _ (hsub t ht))

/-- A change of parameter that is the identity far out gives an isotopic curve. -/
theorem isotopic_comp (h : IsDescendingLift τ ε M p z) (hθ : ContDiff ℝ ∞ θ)
    (hθd : ∀ t, 0 < deriv θ t) (hψ : StrictMono ψ) (hθψ : ∀ x, θ (ψ x) = x)
    (hfix : ∀ t, M ≤ |t| → θ t = t) :
    Isotopic ε ⟨τ, p, z⟩ ⟨τ.pullback ψ hψ, fun t => p (θ t), fun t => z (θ t)⟩ := by
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  set φ : ℝ → ℝ → ℝ := fun s t => (1 - σ s) * t + σ s * θ t with hφdef
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hφd : ∀ s t, 0 < deriv (φ s) t := fun s t => by
    have hD : HasDerivAt (φ s) ((1 - σ s) * 1 + σ s * deriv θ t) t :=
      ((hasDerivAt_id t).const_mul _).add ((hθ.differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [hD.deriv]
    rcases (hσI s).1.eq_or_lt with h0 | h0
    · simp [← h0]
    · have h3 := mul_pos h0 (hθd t)
      linarith [(hσI s).2]
  have hφs : ContDiff ℝ ∞ fun x : ℝ × ℝ => φ x.1 x.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hθ.comp contDiff_snd))
  have hφfix : ∀ s t, t ∉ Icc (-M) M → φ s t = t := fun s t ht => by
    have h3 : θ t = t := hfix t (by
      by_contra hc
      exact ht (abs_le.1 (not_le.1 hc).le))
    simp only [hφdef, h3]; ring
  have hφfix' : ∀ s t, M ≤ |t| → φ s t = t := fun s t ht => by
    simp only [hφdef, hfix t ht]; ring
  have hiso : CompactFamily.IsIsotopy (Icc (-M) M) φ := by
    refine ⟨hφs, fun t => by simp [hφdef, hσ, Real.smoothTransition.zero_of_nonpos le_rfl],
      isCompact_Icc, hφfix, fun s => ⟨(strictMono_of_deriv_pos (hφd s)).injective, ?_⟩,
      fun s t => ?_⟩
    · refine CompactFamily.surjective_of_eq_self (hφs.comp ((contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ fun t : ℝ => (s, t)))) (fun t => ?_) isCompact_Icc (hφfix s)
      rw [← toSpanSingleton_deriv, ContinuousLinearMap.det, LinearMap.det_ring]
      simpa using (hφd s t).ne'
    · rw [← toSpanSingleton_deriv, ContinuousLinearMap.det, LinearMap.det_ring]
      simpa using hφd s t
  set χ : ℝ → ℝ → ℝ := fun s => Function.invFun (φ s) with hχdef
  have hχ : ∀ s x, φ s (χ s x) = x := fun s => Function.rightInverse_invFun (hiso.bijective s).2
  have hχ' : ∀ s t, χ s (φ s t) = t := fun s => Function.leftInverse_invFun (hiso.bijective s).1
  have hχm : ∀ s, StrictMono (χ s) := fun s =>
    strictMono_inverse (strictMono_of_deriv_pos (hφd s)) (hχ s)
  have hlift : ∀ s, IsDescendingLift (τ.pullback (χ s) (hχm s)) ε M (fun t => p (φ s t))
      (fun t => z (φ s t)) := fun s =>
    h.comp (hφs.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (s, t))))
      (hφd s) (hχm s) (hχ s) (hχ' s) le_rfl fun t ht => hφfix' s t ht
  have hchi : ∀ x, ContDiff ℝ ∞ fun s => χ s x := fun x =>
    hiso.inverse.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hφ1 : φ 1 = θ := funext fun t => by simp [hφdef, hσ]
  have hφ0 : φ 0 = id := funext fun t => hiso.zero t
  have hχ1 : χ 1 = ψ := funext fun x => (hiso.bijective 1).1 (by rw [hχ, hφ1, hθψ])
  have hχ0 : χ 0 = id := funext fun x => (hiso.bijective 0).1 (by rw [hχ, hφ0]; rfl)
  refine Relation.EqvGen.rel _ _
    ⟨M, fun s => ⟨τ.pullback (χ s) (hχm s), fun t => p (φ s t), fun t => z (φ s t)⟩,
      ⟨h.contDiff_proj.comp hφs, h.contDiff_height.comp hφs, fun i => hchi (τ.L i),
        fun i => hchi (τ.R i), fun s => (hlift s).isSingularLong⟩, ?_, ?_⟩
  · simp only [hφ0, LongCurve.mk.injEq, id_eq]
    exact ⟨ChordTimes.ext (by ext i; exact congrFun hχ0 _) (by ext i; exact congrFun hχ0 _),
      trivial, trivial⟩
  · simp only [hφ1, LongCurve.mk.injEq]
    exact ⟨ChordTimes.ext (by ext i; exact congrFun hχ1 _) (by ext i; exact congrFun hχ1 _),
      trivial, trivial⟩

/-- Chord ends in the same order are carried to each other by a change of parameter that is the
identity outside `(-M, M)`. -/
theorem exists_changeOfParameter (hM : τ.Within M) (hM' : τ'.Within M) (h : τ.SameOrder τ') :
    ∃ (θ ψ : ℝ → ℝ) (hψ : StrictMono ψ), ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ x, θ (ψ x) = x) ∧ (∀ t, ψ (θ t) = t) ∧ (∀ t, M ≤ |t| → θ t = t) ∧
      τ.pullback ψ hψ = τ' := by
  classical
  set g : Fin k ⊕ Fin k → ℝ := Sum.elim τ.L τ.R with hg
  set g' : Fin k ⊕ Fin k → ℝ := Sum.elim τ'.L τ'.R with hg'
  have hginj : ∀ σ : ChordTimes k, Function.Injective (Sum.elim σ.L σ.R) := fun σ =>
    σ.mono.injective.sumElim σ.R_injective fun i j => (σ.R_ne_L j i).symm
  have hord : ∀ a b, g' a < g' b → g a < g b := by
    rintro (i | i) (j | j) hab
    · exact τ.mono (τ'.mono.lt_iff_lt.1 hab)
    · rcases lt_trichotomy (τ.L i) (τ.R j) with h' | h' | h'
      · exact h'
      · exact absurd h'.symm (τ.R_ne_L j i)
      · exact absurd ((h.1 j i).1 h') (not_lt.2 (le_of_lt hab))
    · exact (h.1 i j).2 hab
    · exact (h.2 i j).2 hab
  set S := Finset.univ.image g' with hS
  have hcard : S.card = k + k := by
    rw [hS, Finset.card_image_of_injective _ (hginj τ'), Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
  set e := S.orderIsoOfFin hcard with he
  choose a ha using fun n : Fin (k + k) => Finset.mem_image.1 (e n).2
  have ha' : ∀ n, g' (a n) = (e n : ℝ) := fun n => (ha n).2
  have hbound : ∀ σ : ChordTimes k, σ.Within M → ∀ x, Sum.elim σ.L σ.R x ∈ Ioo (-M) M := by
    rintro σ hσ (i | i)
    · exact hσ.mem_Ioo (σ.mem_ends.2 ⟨i, Or.inl rfl⟩)
    · exact hσ.mem_Ioo (σ.mem_ends.2 ⟨i, Or.inr rfl⟩)
  obtain ⟨θ, hθ, hθd, hθa, hθb, hθp⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq
    (p := fun n => (e n : ℝ)) (q := fun n => g (a n)) (a := -M) (b := M)
    (fun m n hmn => e.strictMono hmn)
    (fun m n hmn => hord _ _ (by rw [ha', ha']; exact e.strictMono hmn))
    (fun n => by rw [← ha']; exact (hbound τ' hM' _).1)
    (fun n => by rw [← ha']; exact (hbound τ' hM' _).2)
    (fun n => (hbound τ hM _).1) (fun n => (hbound τ hM _).2)
  have hval : ∀ x, θ (g' x) = g x := by
    intro x
    have hx : g' x ∈ S := Finset.mem_image_of_mem g' (Finset.mem_univ x)
    set n := e.symm ⟨g' x, hx⟩
    have hen : (e n : ℝ) = g' x := by simp [n]
    have hax : a n = x := hginj τ' ((ha' n).trans hen)
    rw [← hen, hθp n, hax]
  have hfix : ∀ t, M ≤ |t| → θ t = t := fun t ht => by
    rcases le_abs.1 ht with h' | h'
    · exact hθb t h'
    · exact hθa t (by linarith)
  have hθm := strictMono_of_deriv_pos hθd
  have hsurj : Function.Surjective θ := by
    refine CompactFamily.surjective_of_eq_self hθ (fun t => ?_) (isCompact_Icc (a := -M) (b := M))
      fun t ht => hfix t ?_
    · rw [← toSpanSingleton_deriv, ContinuousLinearMap.det, LinearMap.det_ring]
      simpa using (hθd t).ne'
    · by_contra hc
      exact ht (abs_le.1 (not_le.1 hc).le)
  set ψ := Function.invFun θ
  have hθψ : ∀ x, θ (ψ x) = x := Function.rightInverse_invFun hsurj
  have hψθ : ∀ t, ψ (θ t) = t := Function.leftInverse_invFun hθm.injective
  refine ⟨θ, ψ, strictMono_inverse hθm hθψ, hθ, hθd, hθψ, hψθ, hfix, ChordTimes.ext ?_ ?_⟩
  · ext i
    exact (congrArg ψ (hval (Sum.inl i)).symm).trans (hψθ _)
  · ext i
    exact (congrArg ψ (hval (Sum.inr i)).symm).trans (hψθ _)

end Descending

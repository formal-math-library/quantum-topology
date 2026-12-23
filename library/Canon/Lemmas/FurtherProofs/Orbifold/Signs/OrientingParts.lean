/-
The self-dual parts of orienting two-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PulledForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StaticForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Self-dual parts of orienting two-forms

An orienting two-form on a bordism has a self-dual part for every metric.  If the metric is a
product on the ends, it has complex structures of the forms, and on the ends it is given by the
one-forms of the slices.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.IsPartOf.isSmooth`,
  `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.IsPartOf.eq`,
  `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.IsPartOf.trans`: the self-dual part is smooth,
  unique and natural.
* `FurtherProofs.Orbifold.Bordism.OrientingForm.exists_isPartOf`,
  `FurtherProofs.Orbifold.Bordism.OrientingForm.isAtEnds`: **the self-dual part.**
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (fieldForm)
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open MetricBundle (trivial)
open MetricFrame (tensor)

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {a : M → Matrix (Fin 4) (Fin 4) ℝ}

/-- The self-dual part of a smooth two-form is smooth. -/
private theorem isSmooth_selfDual (ha : (trivial T ℝ).forms.forms.IsSmooth fun x => tensor (a x))
    (h : ∀ x, (a x)ᵀ = -a x) :
    (trivial T ℝ).values.IsSmooth fun x => fieldForm (WithLp.toLp 2 (selfDual (a x))) := by
  have h1 := ((isParallelSymbol_iff.1 (trivial T ℝ).isParallelSymbol_valueSymbol).isSmooth
    ha).const_smul 2⁻¹
  refine (congrArg (trivial T ℝ).values.IsSmooth (funext fun x => ?_)).mp h1
  have h2 (i j) : a x i j = -a x j i := by simpa using congrFun (congrFun (h x) j) i
  ext i
  simp only [ContinuousLinearMap.coe_coe, InstantonKnot.symbolMap_apply, Fin.sum_univ_four,
    PiLp.smul_apply, PiLp.add_apply, InstantonKnot.valueSymbol_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [InstantonKnot.symbolMatrix, tensor, fieldForm]
    linarith [h2 0 0, h2 1 1, h2 2 2, h2 3 3]
  · change _ = selfDual (a x) i
    fin_cases i <;> simp [InstantonKnot.symbolMatrix, tensor, selfDual] <;>
      linarith [h2 1 0, h2 2 0, h2 3 0, h2 2 1, h2 3 1, h2 3 2]

/-- Self-dual two-forms without zeros stay smooth if they are made of length one. -/
theorem isSmooth_normalize {s : M → PiLp 2 fun _ : Fin 3 => ℝ}
    (hs : (trivial T ℝ).values.IsSmooth fun x => fieldForm (s x)) (h0 : ∀ x, s x ≠ 0) :
    (trivial T ℝ).values.IsSmooth fun x => fieldForm (NormedSpace.normalize (s x)) := by
  have h1 : IsSmoothFunction I fun x => ‖s x‖⁻¹ := fun y => by
    have h2 : IsSmoothFunction I fun x => ‖s x‖ ^ 2 := (congrArg (IsSmoothFunction I) (funext
      fun x => (real_inner_self_eq_norm_sq _).trans
        (congrArg (· ^ 2) (InstantonKnot.norm_headForm (s x))))).mp (hs.contMDiff_inner hs)
    have h3 := pow_pos (norm_pos_iff.2 (h0 (proj y))) 2
    have h4 := ((Real.contDiffAt_sqrt (n := ∞) h3.ne').inv (Real.sqrt_pos.2 h3).ne').contMDiffAt
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h4.comp y (h2 y)
  exact (congrArg (trivial T ℝ).values.IsSmooth (funext fun x =>
    (map_smul (InstantonKnot.headForm 3 ℝ) _ _).symm)).mp (hs.smul h1)

/-- The self-dual part of an orienting two-form, made of length one, is smooth. -/
private theorem MetricFrame.IsOrientingForm.exists_isSmooth (ha : T.IsOrientingForm a) :
    ∃ w : M → PiLp 2 fun _ : Fin 3 => ℝ, (trivial T ℝ).values.IsSmooth (fun x => fieldForm (w x)) ∧
      ∀ x, ‖w x‖ = 1 ∧ ∃ c > (0 : ℝ), ∀ i, selfDual (a x) i = c * w x i := by
  set s : M → PiLp 2 fun _ : Fin 3 => ℝ := fun x => WithLp.toLp 2 (selfDual (a x))
  have hs (x : M) : s x ≠ 0 := fun h => ha.selfDual_ne_zero x (congrArg WithLp.ofLp h)
  exact ⟨_, isSmooth_normalize (isSmooth_selfDual ha.isSmooth ha.transpose_eq) hs, fun x =>
    ⟨NormedSpace.norm_normalize (hs x), ‖s x‖, norm_pos_iff.2 (hs x), fun i =>
      (mul_inv_cancel_left₀ (norm_ne_zero_iff.2 (hs x)) _).symm⟩⟩

end Parts

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M']
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M']
  {T' : MetricFrame I' M' 4} {F : QuaternionBundle T'} {j : OpenPartialHomeomorph M' M}
  {a : M → Matrix (Fin 4) (Fin 4) ℝ} {w w' : F.TwoForm}

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M'] in
/-- The self-dual part of the pull-back of an orienting two-form, made of length one, is smooth. -/
private theorem MetricFrame.IsPositive.exists_isSmooth [I'.Boundaryless] (hj : T'.IsPositive T j)
    (hs : j.source = univ) (ha : T.IsOrientingForm a) :
    ∃ w : M' → PiLp 2 fun _ : Fin 3 => ℝ,
      (trivial T' ℝ).values.IsSmooth (fun x => fieldForm (w x)) ∧ (∀ x, ‖w x‖ = 1) ∧
        ∀ x, ∃ b, IsPulledBackAt T' T j a x b ∧ ∀ i, selfDual b i = w x i := by
  obtain ⟨b, hb, hba⟩ := hj.exists_isPulledBackAt hs ha
  obtain ⟨w, hw, hwb⟩ := hb.exists_isSmooth
  refine ⟨w, hw, fun x => (hwb x).1, fun x => ?_⟩
  obtain ⟨c, hc, h⟩ := (hwb x).2
  obtain ⟨e, he, d, hd, h'⟩ := hba x
  refine ⟨c⁻¹ • b x, ⟨e, he, d * c, mul_pos hd hc, ?_⟩, fun i => ?_⟩
  · rw [mul_smul, smul_inv_smul₀ hc.ne']
    exact h'
  · rw [← inv_mul_cancel_left₀ hc.ne' (w x i), ← h]
    simp [selfDual, mul_add]

namespace QuaternionBundle.TwoForm.IsPartOf

/-- **The self-dual part** of an orienting two-form is smooth. -/
theorem isSmooth [I'.Boundaryless] (hw : w.IsPartOf T j a) (ha : T.IsOrientingForm a)
    (hj : T'.IsPositive T j) (hs : j.source = univ) :
    (trivial T' ℝ).values.IsSmooth fun x => fieldForm (w.toFun x) := by
  obtain ⟨v, hv, hv', h⟩ := hj.exists_isSmooth hs ha
  obtain rfl : v = w.toFun := funext fun x => by
    obtain ⟨b, hb, h1⟩ := h x
    obtain ⟨b', hb', h2⟩ := hw x (hs ▸ mem_univ x)
    exact hb.eq_of_norm_eq_one hb' hj ha (hv' x) (w.norm_eq_one x) h1 h2
  exact hv

/-- **The self-dual part** of an orienting two-form is unique. -/
theorem eq [I'.Boundaryless] [T2Space M'] (ha : T.IsOrientingForm a) (hj : T'.IsPositive T j)
    (hs : j.source = univ) (hw : w.IsPartOf T j a) (hw' : w'.IsPartOf T j a) : w = w' := by
  refine TwoForm.ext_toFun (funext fun x => ?_)
  obtain ⟨b, hb, h1⟩ := hw x (hs ▸ mem_univ x)
  obtain ⟨b', hb', h2⟩ := hw' x (hs ▸ mem_univ x)
  exact hb.eq_of_norm_eq_one hb' hj ha (w.norm_eq_one x) (w'.norm_eq_one x) h1 h2

/-- **Self-dual parts of pull-backs.** -/
theorem trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*}
    [TopologicalSpace M''] [OrbifoldSpace I'' M''] {T'' : MetricFrame I'' M'' 4}
    {i : OpenPartialHomeomorph M' M''} {j : OpenPartialHomeomorph M'' M}
    {b : M'' → Matrix (Fin 4) (Fin 4) ℝ} (hw : w.IsPartOf T'' i b)
    (hb : ∀ y ∈ j.source, IsPulledBackAt T'' T j a y (b y)) : w.IsPartOf T (i.trans j) a :=
  fun x hx => by
    obtain ⟨c, hc, h1⟩ := hw x hx.1
    exact ⟨c, hc.trans (hb _ hx.2), h1⟩

end QuaternionBundle.TwoForm.IsPartOf

end Uniqueness

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry}

open Bordism in
/-- **The self-dual part** of an orienting two-form for a metric with cylindrical ends. -/
theorem Bordism.OrientingForm.exists_isPartOf [Finite ι] [Finite κ] (a : X.OrientingForm S S')
    (m : X.Model) : ∃ w : m.bundle.TwoForm, w.IsPartOf X.frame (.refl X.Space) a.toFun ∧
      m.ends.IsAtEnds (fun e => (normalSigns S S' e).unitForm) w := by
  have hj : m.frame.IsPositive X.frame (.refl X.Space) := m.agreesAlong.isPositive.symm
  obtain ⟨w, hw, hw1, h1⟩ := hj.exists_isSmooth rfl a.isOrientingForm
  choose b' hb' hw' using h1
  have h2 {N : FloerSlice} (S : N.Symmetry) {ε r r' : ℝ} (φ : m.bundle.EndAt N.datum ε)
      {i : OpenPartialHomeomorph (ℝ × N.Space) X.Space} (hi : N.frame.cylinder.IsPositive X.frame i)
      (hs : ∀ p : ℝ × N.Space, 0 < ε * p.1 → p ∈ i.source)
      (h : ∀ p : ℝ × N.Space, r < ε * p.1 → φ.map p = i p)
      (h' : ∀ p : ℝ × N.Space, r' < ε * p.1 → S.IsFormAt X.frame i a.toFun p) :
      ∃ R, ∀ p : ℝ × N.Space, R < ε * p.1 → w (φ.map p) = S.signs.unitForm.toFun p.2 := by
    refine ⟨max (max r r') 0, fun p hp => ?_⟩
    simp only [max_lt_iff] at hp
    obtain ⟨c, hc, -, h3⟩ := h' p hp.1.2
    have h4 := (φ.isIdentification.toIsIdentification.isPulledBackAt
      ((φ.mem_source_map p).2 hp.2)).trans (hb' (φ.map p))
    rw [OpenPartialHomeomorph.trans_refl] at h4
    have h5 : ∀ᶠ q : ℝ × N.Space in 𝓝 p, r < ε * q.1 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp.1.1
    exact (h4.congr (hs p hp.2) (h5.mono fun q hq => (h q hq).symm)).eq_of_norm_eq_one hc hi
      a.isOrientingForm (hw1 _) (S.signs.unitForm.norm_eq_one _) (hw' _) h3
  have h3 (e : ι ⊕ κ) : ∃ r, ∀ p : ℝ × (slice N N' e).Slice, r < endSign ι κ e * p.1 →
      w ((m.ends.endAt e).map p) = (normalSigns S S' e).unitForm.toFun p.2 := by
    obtain i | k := e
    · obtain ⟨r, h4⟩ := m.exists_incoming i
      obtain ⟨r', h5⟩ := a.exists_incoming i
      exact h2 (S i) (m.ends.endAt (.inl i)) (X.agreesAlong_incoming i).isPositive
        (fun p hp => (X.source_incoming i).symm.subset (by simpa [endSign] using hp))
        (fun p hp => h4 p (by simpa [endSign, lt_neg] using hp))
        fun p hp => h5 p (by simpa [endSign, lt_neg] using hp)
    · obtain ⟨r, h4⟩ := m.exists_outgoing k
      obtain ⟨r', h5⟩ := a.exists_outgoing k
      exact h2 (S' k) (m.ends.endAt (.inr k)) (X.agreesAlong_outgoing k).isPositive
        (fun p hp => (X.source_outgoing k).symm.subset (by simpa [endSign] using hp))
        (fun p hp => h4 p (by simpa [endSign] using hp))
        fun p hp => h5 p (by simpa [endSign] using hp)
  choose r hr using h3
  obtain ⟨R, hR⟩ := (finite_range r).bddAbove
  obtain ⟨w', rfl, h4⟩ := m.ends.exists_isAtEnds hw hw1
    ⟨R, fun e p hp => hr e p ((hR (mem_range_self e)).trans_lt hp)⟩
  exact ⟨w', fun x _ => ⟨b' x, hb' x, hw' x⟩, h4⟩

open Bordism in
/-- **Far out** the self-dual part of an orienting two-form is given by the one-forms of the
slices. -/
theorem Bordism.OrientingForm.isAtEnds [Finite ι] [Finite κ] (a : X.OrientingForm S S')
    {m : X.Model} {w : m.bundle.TwoForm} (hw : w.IsPartOf X.frame (.refl X.Space) a.toFun) :
    m.ends.IsAtEnds (fun e => (normalSigns S S' e).unitForm) w := by
  obtain ⟨v, hv, hV⟩ := a.exists_isPartOf m
  exact hw.eq a.isOrientingForm m.agreesAlong.isPositive.symm rfl hv ▸ hV

end FurtherProofs.Orbifold

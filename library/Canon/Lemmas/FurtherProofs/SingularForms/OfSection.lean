/-
Sections over the three-sphere with a cone metric as pairs on the complement of the link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series
import Canon.Lemmas.FurtherProofs.SingularForms.SphereOrders

/-!
# Sections over the three-sphere as pairs on the complement of a link

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  A smooth
section over it is determined by the pair of a function and a one-form which it gives on the
complement of the link and the arc, and this pair is smooth in the sense of orbifolds.

## Main results

* `FurtherProofs.Orbifold.IsSphere.eq_of_eqOn`: smooth sections are determined over the
  complement.
* `FurtherProofs.Orbifold.IsSphere.toSection_eq`,
  `FurtherProofs.Orbifold.IsSphere.readPair_ofSection`,
  `FurtherProofs.Orbifold.IsSphere.ofSection_toSection`,
  `FurtherProofs.Orbifold.IsSphere.toSection_ofSection`: sections and pairs are inverse to each
  other.
* `FurtherProofs.Orbifold.IsSphere.isOrbifoldSmooth_ofSection`,
  `FurtherProofs.Orbifold.IsSphere.add_ofForm_mem`: the pairs and connections of smooth sections.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Set Manifold
open FurtherProofs.InstantonKnot (readPair readForm)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A matrix and its inverse as changes of coordinates. -/
theorem sum_smul_sum_smul {M N : Matrix (Fin 3) (Fin 3) ℝ} (h : M * N = 1)
    (v : Fin 3 → ℍ[ℝ]) (i : Fin 3) : ∑ d, M i d • ∑ j, N d j • v j = v i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

namespace IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]} {x : X}
  {f : X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  [MeasurableSpace E] [BorelSpace E]

/-- The values of the function of a section. -/
theorem ofSection_fst (h : IsSphere V G A₀ R F r) (hx : r x ∈ V) :
    (ofSection V R r f).1 (r x) = (f x).fst :=
  (indicator_of_mem hx _).trans (h.injective.extend_apply _ _ x)

/-- The values of a one-form. -/
theorem ofForm_apply (h : IsSphere V G A₀ R F r) (i : Fin 3) (hx : r x ∈ V) :
    ofForm V R r a i (r x) = ∑ j, (R (r x))⁻¹ i j • a x j := by
  rw [ofForm, indicator_of_mem hx, h.injective.extend_apply]

/-- The one-form of a section in the orthonormal frame. -/
theorem readForm_ofForm (h : IsSphere V G A₀ R F r) (a) (hx : r x ∈ V) :
    readForm R r (ofForm V R r a) x = a x := by
  refine PiLp.ext fun i => ?_
  simp only [readForm, h.ofForm_apply _ hx]
  exact sum_smul_sum_smul (Matrix.mul_nonsing_inv _ (h.isReading.det_pos hx).ne'.isUnit) _ i

/-- **The pair of a section** in the orthonormal frame. -/
theorem readPair_ofSection (h : IsSphere V G A₀ R F r) (f) (hx : r x ∈ V) :
    readPair R r (ofSection V R r f) x = f x :=
  WithLp.ofLp_injective 2 (Prod.ext (h.ofSection_fst hx) (h.readForm_ofForm _ hx))

/-- The one-form of the section of a one-form. -/
theorem ofForm_toForm (h : IsSphere V G A₀ R F r) (b : Form) (i : Fin 3) {q : ℍ[ℝ]} (hq : q ∈ V) :
    ofForm V R r (toForm V R r F b) i q = b i q := by
  obtain ⟨x, rfl⟩ := h.subset_range hq
  rw [h.ofForm_apply _ hq, toForm_apply _ hq]
  exact sum_smul_sum_smul (Matrix.nonsing_inv_mul _ (h.isReading.det_pos hq).ne'.isUnit)
    (fun a => b a (r x)) i

/-- **The pair of the section of a pair.** -/
theorem ofSection_toSection (h : IsSphere V G A₀ R F r) (u : Pair) {q : ℍ[ℝ]} (hq : q ∈ V) :
    (ofSection V R r (toSection V R r F u)).1 q = u.1 q ∧
      ∀ a, (ofSection V R r (toSection V R r F u)).2 a q = u.2 a q := by
  obtain ⟨x, rfl⟩ := h.subset_range hq
  refine ⟨?_, fun i => ?_⟩
  · rw [h.ofSection_fst hq, toSection_apply _ hq]
    rfl
  · refine (h.ofForm_apply i hq).trans ?_
    rw [toSection_apply _ hq]
    exact sum_smul_sum_smul (Matrix.nonsing_inv_mul _ (h.isReading.det_pos hq).ne'.isUnit)
      (fun a => u.2 a (r x)) i

variable [I.Boundaryless]

/-- The pair of a smooth section is smooth over the complement. -/
theorem smoothOn_ofSection (h : IsSphere V G A₀ R F r) (hf : (F.prod F.forms).IsSmooth f) :
    SmoothOn (ofSection V R r f).1 V ∧ ∀ a, SmoothOn ((ofSection V R r f).2 a) V := by
  obtain ⟨h1, h2⟩ := MetricBundle.isSmooth_prod.1 hf
  have hV : V ⊆ range (r ∘ proj : Cover I X → ℍ[ℝ]) := fun q hq =>
    let ⟨x, hx⟩ := h.subset_range hq
    ⟨lift x, (congrArg r (proj_lift x)).trans hx⟩
  refine ⟨h.isReading.smoothOn_of_isSmoothAt hV fun y hy => ?_,
    fun i => h.isReading.smoothOn_of_isSmoothAt hV fun y hy => ?_⟩
  · obtain ⟨k, hk, hT⟩ := h.isReading.exists_gauge hy
    refine (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt h1 y).congr_of_eventuallyEq ?_
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using
      h.ofSection_fst (hT z hz).1
  · obtain ⟨k, hk, hT⟩ := h.isReading.exists_gauge hy
    have h3 := (InstantonKnot.MetricBundle.isSmoothAt_iff (F := F.onCover.forms) hk).1
      (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt h2 y)
    have h4 (j : Fin 3) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (f (proj z)).snd j) y := by
      refine ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) j).contMDiff.contMDiffAt.comp y
        h3).congr_of_eventuallyEq ?_
      filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
      refine Eq.symm ((F.onCover.forms_turn_apply k z _ j).trans ?_)
      simp [(hT z hz).2.1, (hT z hz).2.2.1, Matrix.one_apply]
    have h5 := (smoothOn_sqrt_det h.isReading.smoothOn fun q hq => h.isReading.det_pos hq).2.2
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 ((contMDiffAt_finsetSum
      (t := Finset.univ) fun j _ => (h.isReading.contMDiffAt_comp (h5 i j) hy).smul
        (h4 j)).congr_of_eventuallyEq ?_)
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
    exact ((hT z hz).2.2.1 _).trans (h.ofForm_apply i (hT z hz).1)

/-- **Smooth sections are determined over the complement** of the link and the arc. -/
theorem eq_of_eqOn (h : IsSphere V G A₀ R F r)
    {f f' : X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} (hf : (F.prod F.forms).IsSmooth f)
    (hf' : (F.prod F.forms).IsSmooth f') (e : ∀ x, r x ∈ V → f x = f' x) : f = f' := by
  have h1 := (InstantonKnot.MetricBundle.IsSmooth.continuous_norm (hf.sub hf')).ext_on
    h.isThin.dense_compl continuous_const fun y hy => norm_eq_zero.2 (sub_eq_zero.2
      (e (proj y) (not_not.1 hy)))
  funext x
  have h2 := congrFun h1 (lift x)
  rw [norm_eq_zero, Function.comp_apply, proj_lift] at h2
  exact sub_eq_zero.1 h2

/-- **The smooth section of a pair.** -/
theorem toSection_eq (h : IsSphere V G A₀ R F r) (hf : (F.prod F.forms).IsSmooth f) {u : Pair}
    (e : ∀ x, r x ∈ V → f x = readPair R r u x) : toSection V R r F u = f := by
  have h1 : ∃ g, (F.prod F.forms).IsSmooth g ∧ ∀ x, r x ∈ V → g x = readPair R r u x := ⟨f, hf, e⟩
  rw [toSection, dif_pos h1]
  exact h.eq_of_eqOn h1.choose_spec.1 hf fun x hx => (h1.choose_spec.2 x hx).trans (e x hx).symm

/-- **The section of the pair of a section.** -/
theorem toSection_ofSection (h : IsSphere V G A₀ R F r) (hf : (F.prod F.forms).IsSmooth f) :
    toSection V R r F (ofSection V R r f) = f :=
  h.toSection_eq hf fun _ hx => (h.readPair_ofSection f hx).symm

omit [TopologicalSpace X] in
/-- A one-form as a section. -/
private theorem ofSection_zero_snd (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    ofSection V R r (fun x => WithLp.toLp 2 (0, a x)) = (0, ofForm V R r a) := by
  refine Prod.ext ?_ rfl
  show V.indicator (Function.extend r (fun _ => 0) 0) = 0
  rw [show Function.extend r (fun _ : X => (0 : ℍ[ℝ])) 0 = 0 from Function.extend_const r 0,
    indicator_zero']

/-- The section of the one-form of a one-form. -/
theorem toForm_ofForm (h : IsSphere V G A₀ R F r) (ha : F.IsConnection a) :
    toForm V R r F (ofForm V R r a) = a := by
  have h1 := h.toSection_ofSection (f := fun x => WithLp.toLp 2 (0, a x))
    (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, ha.1⟩)
  rw [ofSection_zero_snd] at h1
  exact funext fun x => congrArg WithLp.snd (congrFun h1 x)

variable [CompactSpace (Cover I X)]

/-- Pairs which are smooth sections over the orbifold. -/
theorem isOrbifoldSmooth_of_isSmooth (h : IsSphere V G A₀ R F r) (hf : (F.prod F.forms).IsSmooth f)
    {u : Pair} (h1 : SmoothOn u.1 V) (h2 : ∀ a, SmoothOn (u.2 a) V)
    (h0 : ∀ q ∈ V, (u.1 q).re = 0 ∧ ∀ a, (u.2 a q).re = 0)
    (e : ∀ x, r x ∈ V → f x = readPair R r u x) : IsOrbifoldSmooth V G A₀ u := by
  have hp : Function.Surjective (proj : Cover I X → X) := fun x => ⟨lift x, proj_lift x⟩
  have := hp.compactSpace continuous_proj
  refine ⟨h1, h2, h0, fun l => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_hasHessianBound l
  obtain ⟨K, hK⟩ := hf.exists_orderSize_le_of_isCompact isCompact_univ l
  exact ⟨C * K, hC f hf u h1 h2 e K (fun x => hK x (mem_univ x)) l le_rfl⟩

/-- **The pair of a smooth section.** -/
theorem isOrbifoldSmooth_ofSection (h : IsSphere V G A₀ R F r) (hf : (F.prod F.forms).IsSmooth f)
    (h0 : ∀ x, (f x).fst.re = 0 ∧ ∀ i, ((f x).snd i).re = 0) :
    IsOrbifoldSmooth V G A₀ (ofSection V R r f) := by
  obtain ⟨h1, h2⟩ := h.smoothOn_ofSection hf
  refine h.isOrbifoldSmooth_of_isSmooth hf h1 h2 (fun q hq => ?_)
    fun x hx => (h.readPair_ofSection f hx).symm
  obtain ⟨x, rfl⟩ := h.subset_range hq
  refine ⟨by rw [h.ofSection_fst hq, (h0 x).1], fun i => ?_⟩
  refine (congrArg (fun q : ℍ[ℝ] => q.re) (h.ofForm_apply i hq)).trans ?_
  simp [Fin.sum_univ_three, (h0 x).2]

/-- The connections of the configuration space. -/
theorem add_ofForm_mem (h : IsSphere V G A₀ R F r) (ha : F.IsConnection a) :
    A₀ + ofForm V R r a ∈ configurationSpace V G A₀ := by
  show IsOrbifoldSmooth V G A₀ (0, A₀ + ofForm V R r a - A₀)
  rw [add_sub_cancel_left, ← ofSection_zero_snd]
  exact h.isOrbifoldSmooth_ofSection
    (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, ha.1⟩) fun x => ⟨rfl, ha.2 x⟩

end IsSphere

end FurtherProofs.Orbifold

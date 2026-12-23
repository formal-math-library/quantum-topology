/-
Solutions over the product cobordism as instantons over the cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherNotions.HopfInstanton.ProductCobordism
import Canon.Lemmas.FurtherNotions.ProductSolutions.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Constant
import Canon.Lemmas.FurtherProofs.SingularCobordism.SelfDual
import Canon.Lemmas.FurtherProofs.SingularForms.FlowLines

/-!
# Solutions over the product cobordism

Over the product cobordism of a link with an arc, without perturbations, the solutions of the
equation of anti-self-duality are the instantons over the cylinder over an orbifold.

## Main definition

* `FurtherProofs.Orbifold.toPath`: a one-form over `ℝ × S³` as a form over the cylinder.

## Main results

* `FurtherProofs.Orbifold.IsSphere.selfDualCurvature_toPath`: the self-dual part of the
  curvature.
* `FurtherProofs.Orbifold.SliceTerm.IsSolutionOn.isInstanton_of_norm_le`: solutions with
  exponential decay are instantons.
* `FurtherNotions.HopfInstanton.isInstanton_toPath`: solutions over the product cobordism are instantons
  over the cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory SingularInstanton
open FurtherProofs.InstantonKnot (IsSmoothOver consForm pathForm readForm readPair readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3}

/-- The one-form over the cylinder over the orbifold `X` which is `u` over the part `V` of the
sphere. -/
def toPath (V : Set ℍ[ℝ]) (R : Gram) (r : X → ℍ[ℝ]) (F : QuaternionBundle T) (u : PairPath)
    (p : ℝ × X) : FormSpace :=
  consForm 3 ℍ[ℝ] (toSection V R r F (u p.1) p.2)

variable {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]}
  {u : PairPath} {t : ℝ} {x : X}

theorem toPath_apply (u : PairPath) {p : ℝ × X} (hp : r p.2 ∈ V) :
    toPath V R r F u p = readPath (fun _ x => productGram (R x)) (Prod.map id r) u p := by
  rw [toPath, toSection_apply _ hp, InstantonKnot.readPath_productGram]

variable [MeasurableSpace E] [BorelSpace E]

namespace IsSphere

/-- The norm of a one-form. -/
theorem norm_toPath (h : IsSphere V G A₀ R F r) (u : PairPath) (hx : r x ∈ V) :
    ‖toPath V R r F u (t, x)‖ = formNorm (fun _ x => productGram (G x)) u t (r x) := by
  have h1 := h.isReading.norm_readPair (u t) (y := lift x) (by
    rwa [Function.comp_apply, proj_lift])
  simp only [readPair, readForm, Function.comp_apply, proj_lift] at h1
  rw [toPath, LinearIsometryEquiv.norm_map, toSection_apply _ hx]
  refine h1.trans ?_
  simp only [pairNorm, formNorm,
    (EndFraming.inv_det_symbol_productGram (h.det_gram_pos hx).ne'.isUnit).1]
  simp [productGram]

variable [I.Boundaryless]

/-- Bounds of sections over the complement hold on each slice of the cylinder. -/
theorem norm_slice_le_of_forall (h : IsSphere V G A₀ R F r) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {F' : MetricBundle T.cylinder W} {a : ℝ × X → W} (ha : F'.IsSmooth a)
    {K : ℝ} (e : ∀ x, r x ∈ V → ‖a (t, x)‖ ≤ K) (x : X) : ‖a (t, x)‖ ≤ K := by
  have h1 : IsClosed {y : Cover I X | ‖a (t, proj y)‖ ≤ K} :=
    isClosed_le ((InstantonKnot.MetricBundle.IsSmooth.continuous_norm ha).comp
      (Continuous.prodMk_right t)) continuous_const
  have h2 := h1.closure_subset_iff.2 (fun y hy => e (proj y) hy) (h.dense (lift x))
  rwa [mem_ofPred_eq, proj_lift] at h2

/-- **The self-dual part of the curvature** of a connection over the cylinder. -/
theorem selfDualCurvature_toPath (h : IsSphere V G A₀ R F r)
    (hu : ∀ ν, IsSmoothOver (fun _ => V) (InstantonKnot.component u ν))
    (hs : F.cylinder.forms.IsSmooth (toPath V R r F u)) (hx : r x ∈ V) (i : Fin 3) :
    F.cylinder.selfDualCurvature (toPath V R r F u) i (t, x) = ∑ a : Fin 3, R (r x) i a •
      selfDualPart (fun _ x => productGram (G x)) (curvatureElectric ((fun _ => (0, A₀)) + u))
        (fun s => curvatureForm (((fun _ => (0, A₀)) + u : PairPath) s).2) t a (r x) := by
  set y : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X) := (t, lift x)
  have hy : r (proj (lift x : Cover I X)) ∈ V := by rwa [proj_lift]
  have h1 : toPath V R r F u ∘ (proj : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X) → ℝ × X) =ᶠ[𝓝 y]
      readPath (fun _ x => productGram (R x)) (Prod.map id r ∘
        (proj : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X) → ℝ × X)) u := by
    filter_upwards [(h.isThin.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
      (not_not.2 hy)] with z hz
    exact toPath_apply u (not_not.1 hz)
  have h2 := h.isCobordismReading_cylinder.selfDualCurvature_readPath (u := u) (y := y)
    (Fin.cases contDiffOn_const fun a => (h.smoothOn a).comp contDiff_snd.contDiffOn fun _ hq => hq)
    hu hy i
  have h3 := QuaternionBundle.selfDualCurvature_proj (y := y) (hs.isDiffAt _) i
  have h4 : (proj y : ℝ × X) = (t, x) := Prod.ext rfl (proj_lift x)
  rw [h4] at h3
  rw [← h3]
  simp only [InstantonKnot.QuaternionBundle.selfDualCurvature,
    InstantonKnot.QuaternionBundle.curvature_congr h1] at h2 ⊢
  refine h2.trans ((one_smul ℝ _).trans ?_)
  show ∑ a : Fin 3, R (r (proj (lift x : Cover I X))) i a •
    selfDualPart _ _ _ t a (r (proj (lift x : Cover I X))) = _
  rw [proj_lift]

variable [CompactSpace (Cover I X)]

/-- The connection over the cylinder. -/
theorem isConnection_toPath (h : IsSphere V G A₀ R F r)
    (hu : ∀ ν, IsSmoothOver (fun _ => V) (InstantonKnot.component u ν))
    (h0 : ∀ ν t, ∀ q ∈ V, (InstantonKnot.component u ν t q).re = 0)
    (hs : (F.prod F.forms).cylinder.IsSmooth fun p : ℝ × X => toSection V R r F (u p.1) p.2) :
    F.cylinder.IsConnection (toPath V R r F u) := by
  have h1 (t : ℝ) (ν : Fin 4) : SmoothOn (InstantonKnot.component u ν t) V :=
    (hu ν).comp (contDiff_prodMk_right t).contDiffOn fun _ hq => hq
  have h2 (t : ℝ) : IsOrbifoldSmooth V G A₀ (u t) :=
    h.isOrbifoldSmooth_of_isSmooth (hs.slice t) (h1 t 0) (fun a => h1 t a.succ)
      (fun q hq => ⟨h0 0 t q hq, fun a => h0 a.succ t q hq⟩) fun x hx => toSection_apply _ hx
  refine ⟨F.isParallel_consForm.isSmooth hs, fun p => Fin.cases (h.re_toSection (h2 p.1) p.2).1
    (h.re_toSection (h2 p.1) p.2).2⟩

/-- The distance to a connection which does not depend on the time. -/
theorem norm_toPath_sub_le (h : IsSphere V G A₀ R F r) {b : Form}
    (hb : A₀ + b ∈ configurationSpace V G A₀) (hs : F.cylinder.forms.IsSmooth (toPath V R r F u))
    {K : ℝ} (e : ∀ q ∈ V,
      formNorm (fun _ x => productGram (G x)) (u - fun _ => (0, b)) t q ≤ K) (x : X) :
    ‖toPath V R r F u (t, x) - pathForm (fun _ => toForm V R r F b) (t, x)‖ ≤ K := by
  have h1 := h.isConnection_toForm hb
  rw [add_sub_cancel_left] at h1
  refine h.norm_slice_le_of_forall (hs.sub h1.path.isConnection_pathForm.1) (fun x hx => ?_) x
  refine Eq.trans_le ?_ (e _ hx)
  rw [← h.norm_toPath _ hx]
  refine congrArg norm (sub_eq_iff_eq_add.2 ?_)
  rw [toPath_apply _ hx, toPath_apply _ hx]
  have h2 := InstantonKnot.readPath_add (fun _ x => productGram (R x)) (Prod.map id r)
    (u - fun _ => (0, b)) (fun _ => (0, b)) (t, x)
  rw [sub_add_cancel] at h2
  rw [h2]
  refine congrArg (_ + ·) ?_
  rw [InstantonKnot.readPath_productGram]
  refine PiLp.ext (Fin.cases rfl fun i => ?_)
  exact congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (toForm_apply b hx).symm

variable [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace (Cover I X)] in
/-- **Solutions over the complement** are solutions over the cylinder. -/
theorem isSolutionOn_toPath (h : IsSphere V G A₀ R F r)
    (hu : ∀ ν, IsSmoothOver (fun _ => V) (InstantonKnot.component u ν))
    (hc : F.cylinder.IsConnection (toPath V R r F u))
    (e : ∀ t a, ∀ q ∈ V, selfDualPart (fun _ x => productGram (G x))
      (curvatureElectric ((fun _ => (0, A₀)) + u))
        (fun s => curvatureForm (((fun _ => (0, A₀)) + u : PairPath) s).2) t a q = 0) :
    (0 : SliceTerm F).IsSolutionOn univ (toPath V R r F u) := by
  refine ⟨hc, fun t _ x i => (add_zero _).trans ?_⟩
  have h1 := h.norm_slice_le_of_forall (t := t) (K := 0)
    (QuaternionBundle.isSmooth_selfDualCurvature hc.1) (fun x hx => ?_) x
  · exact congrArg (fun a : FormSpace => a i.succ) (norm_le_zero_iff.1 h1)
  · refine (norm_eq_zero.2 (PiLp.ext (Fin.cases rfl fun i => ?_))).le
    exact (h.selfDualCurvature_toPath hu hc.1 hx i).trans
      (Finset.sum_eq_zero fun a _ => by rw [e t a _ hx, smul_zero])

end IsSphere

variable [I.Boundaryless] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {S : SliceTerm F} {A : ℝ × X → FormSpace} {B B' : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [T2Space X] in
/-- A solution with exponential decay to a connection on one half of the cylinder. -/
theorem SliceTerm.IsSolutionOn.hasLimit (hA : S.IsSolutionOn univ A) (hB : F.IsConnection B)
    {ε s δ C : ℝ} (hε : ε * ε = 1) (hδ : 0 < δ) (h : ∀ t y, s ≤ ε * t →
      ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ≤ C * Real.exp (-δ * |t|)) :
    S.HasLimit ε s A B where
  toIsSolutionOn := hA.mono (subset_univ _)
  mul_self := hε
  isConnection_limit := hB
  exists_norm_le := by
    refine ⟨|C|, fun t y ht => (h t y ht).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_))
    nlinarith [abs_nonneg t]
  integrableOn := by
    have h1 : Continuous fun p => ‖A p - pathForm (fun _ => B) p‖ ^ 2 :=
      (hA.isConnection.1.sub hB.path.isConnection_pathForm.1).continuous_norm.pow 2
    have h2 : Continuous fun t => ∫ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 ∂T.volume := by
      simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
        (f := fun t y => ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2) h1 isCompact_univ
    have h3 : Integrable fun t : ℝ => Real.exp (-(2 * δ) * |t|) :=
      InstantonKnot.integrable_exp_neg_mul_abs (by positivity)
    refine (((h3.const_mul (C ^ 2)).mul_const (T.volume.real univ)).integrableOn).mono'
      h2.aestronglyMeasurable ?_
    refine (ae_restrict_iff' ?_).2 (.of_forall fun t ht => ?_)
    · exact measurableSet_le measurable_const (measurable_const.mul measurable_id)
    · refine norm_integral_le_of_norm_le_const (.of_forall fun y => ?_)
      rw [norm_pow, norm_norm]
      refine (pow_le_pow_left₀ (norm_nonneg _) (h t y ht) 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf

/-- **A solution with exponential decay** to connections at both ends is a bounded instanton. -/
theorem SliceTerm.IsSolutionOn.isInstanton_of_norm_le (hA : S.IsSolutionOn univ A)
    (hB : F.IsConnection B) (hB' : F.IsConnection B') {s δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ t y, t ≤ -s → ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ≤ C * Real.exp (-δ * |t|))
    (h' : ∀ t y, s ≤ t → ‖A (t, y) - pathForm (fun _ => B') (t, y)‖ ≤ C * Real.exp (-δ * |t|)) :
    S.IsInstanton A ∧ ∃ K, ∀ p, ‖A p‖ ≤ K := by
  have h1 : S.HasLimit (-1) s A B :=
    hA.hasLimit hB (by norm_num) hδ fun t y ht => h t y (by linarith)
  have h2 : S.HasLimit 1 s A B' :=
    hA.hasLimit hB' (by norm_num) hδ fun t y ht => h' t y (by linarith)
  have h3 : univ = {t : ℝ | s ≤ -1 * t} ∪ {t | s ≤ 1 * t} ∪ Icc (-s) s := by
    refine (eq_univ_of_forall fun t => ?_).symm
    rcases le_total t (-s) with h1 | h1
    · exact .inl (.inl (by rw [mem_ofPred_eq]; linarith))
    · rcases le_total s t with h2 | h2
      exacts [.inl (.inr (by rw [mem_ofPred_eq]; linarith)), .inr ⟨h1, h2⟩]
  refine ⟨⟨hA, ?_⟩, ?_⟩
  · rw [← integrableOn_univ, h3]
    exact (h1.integrableOn_sliceEnergy.union h2.integrableOn_sliceEnergy).union
      hA.isConnection.continuous_sliceEnergy.integrableOn_Icc
  have key {ε : ℝ} {D : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hD : S.HasLimit ε s A D) :
      ∃ K, ∀ t y, s ≤ ε * t → ‖A (t, y)‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hD.isConnection_limit.path.isConnection_pathForm.1.continuous_norm.comp
        (Continuous.prodMk_right (0 : ℝ))).continuousOn
    obtain ⟨C, hC⟩ := hD.exists_norm_le
    exact ⟨C + K, fun t y ht => (norm_le_norm_sub_add _ _).trans
      (add_le_add (hC t y ht) ((le_abs_self _).trans (hK y trivial)))⟩
  obtain ⟨K₁, k1⟩ := key h1
  obtain ⟨K₂, k2⟩ := key h2
  obtain ⟨K₃, k3⟩ := ((isCompact_Icc (a := -s) (b := s)).prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn
      hA.isConnection.1.continuous_norm.continuousOn
  refine ⟨max (max K₁ K₂) K₃, fun p => ?_⟩
  rcases h3.subset (mem_univ p.1) with (hp | hp) | hp
  · exact (k1 _ p.2 hp).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (k2 _ p.2 hp).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (le_abs_self _).trans ((k3 p ⟨hp, trivial⟩).trans (le_max_right _ _))

end FurtherProofs.Orbifold

namespace FurtherNotions.HopfInstanton

open FurtherProofs.Orbifold FurtherProofs.InstantonKnot

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {R : Gram} {ζ : SimpleFunction} {T : FurtherProofs.Orbifold.MetricFrame (𝓡 3) (ConeSphere ζ) 3}
  {F : FurtherProofs.Orbifold.QuaternionBundle T} [MeasurableSpace (ConeSphere ζ)]
  [BorelSpace (ConeSphere ζ)]

/-- **Solutions over the product cobordism** without perturbations are bounded instantons over the
cylinder over the orbifold. -/
theorem isInstanton_toPath (a : AuxData Γ M) (h0 : a.perturbation = fun _ => 0)
    (hζ : IsDefiningFunction Γ ζ.toFun) {g : ConeMetric ζ} (hg : g.gram = a.metric)
    (h : IsSphere Γ.complement a.metric M R F fun x : ConeSphere ζ => x.1) {β₁ β₀ : Form}
    (h₁ : β₁ ∈ configurationSpace Γ.complement a.metric M)
    (h₀ : β₀ ∈ configurationSpace Γ.complement a.metric M) {A : PairPath}
    (hA : a.productCobordism.IsInstanton β₁ β₀ A) :
    (0 : SliceTerm F).IsInstanton (toPath Γ.complement R (fun x => x.1) F (A - fun _ => (0, M))) ∧
      ∃ K, ∀ p, ‖toPath Γ.complement R (fun x => x.1) F (A - fun _ => (0, M)) p‖ ≤ K := by
  obtain ⟨ho, hi, he⟩ := hA
  rw [a.complement_productCobordism] at ho hi he
  obtain ⟨⟨hi1, hi2, hi3⟩, ⟨δ, hδ, C, hC⟩, -⟩ := hi
  set u : PairPath := A - fun _ => (0, M) with hu
  set d : PairPath := fun t => SingularInstanton.restrict Γ.complement
    (A t - reference a.productCobordism.model M M β₁ β₀ t) with hd
  have e1 (t : ℝ) {q : ℍ[ℝ]} (hq : q ∈ Γ.complement) : (u t).1 q = (d t).1 q := by
    simp [hd, hu, SingularInstanton.restrict, reference, hq, AuxData.productCobordism]
  have e2 (t : ℝ) (k : Fin 3) {q : ℍ[ℝ]} (hq : q ∈ Γ.complement) : (u t).2 k q =
      (d t).2 k q + (Real.smoothTransition (-t) • (β₁ - M) k q +
        Real.smoothTransition (t - 1) • (β₀ - M) k q) := by
    simp [hd, hu, SingularInstanton.restrict, reference, hq, AuxData.productCobordism]
    abel
  have h2 (ν : Fin 4) : IsSmoothOver (fun _ => Γ.complement) (component u ν) := by
    refine Fin.cases (hi1.congr fun p hp => e1 _ hp) (fun k => ?_) ν
    refine ContDiffOn.congr ((hi2 k).add ((ContDiffOn.smul
      (Real.smoothTransition.contDiff.comp contDiff_fst.neg).contDiffOn
        ((h₁.2.1 k).comp contDiff_snd.contDiffOn fun _ hp => hp)).add (ContDiffOn.smul
      (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffOn
        ((h₀.2.1 k).comp contDiff_snd.contDiffOn fun _ hp => hp)))) fun p hp => e2 _ k hp
  have h3 (ν : Fin 4) (t : ℝ) (q) (hq : q ∈ Γ.complement) : (component u ν t q).re = 0 := by
    refine Fin.cases ?_ (fun k => ?_) ν
    · exact (congrArg (fun q : ℍ[ℝ] => q.re) (e1 t hq)).trans (hi3 t q).1
    · refine (congrArg (fun q : ℍ[ℝ] => q.re) (e2 t k hq)).trans ?_
      have h4 : ((β₁ - M) k q).re = 0 := (h₁.2.2.1 q hq).2 k
      have h5 : ((β₀ - M) k q).re = 0 := (h₀.2.2.1 q hq).2 k
      rw [Quaternion.re_add, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, h4, h5,
        ((hi3 t q).2.2 k).1, smul_zero, smul_zero, add_zero, add_zero]
  have : CompactSpace (OrbifoldSpace.Cover (𝓡 3) (ConeSphere ζ)) :=
    inferInstanceAs (CompactSpace (DoubleCover ζ))
  have hc := h.isConnection_toPath h2 h3
    ((hg ▸ h).isSmooth_toSection_of_isOrbifoldForm hζ g (h2 0) (fun k => h2 k.succ) (hg ▸ ho))
  have hP (t : ℝ) (B : Form) (k : Fin 3) (q : ℍ[ℝ]) :
      a.productCobordism.perturbation t B k q = 0 := by
    obtain ⟨c, hc⟩ := exists_endPerturbation_eq Γ a.metric a.perturbation t
    refine (hc B k q).trans ?_
    rw [h0, variation_const Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter 0 B]
    simp [starTwo]
  have hA : (fun _ => (0, M)) + u = A := add_sub_cancel _ _
  have hs := h.isSolutionOn_toPath h2 hc fun t k q hq => by
    rw [hA, ← he t k q hq, hP, add_zero]
    rfl
  have key {b : Form} {t : ℝ} (hb : b ∈ configurationSpace Γ.complement a.metric M)
      (e : ∀ k q, Real.smoothTransition (-t) • (β₁ - M) k q +
        Real.smoothTransition (t - 1) • (β₀ - M) k q = (b - M) k q) (y : ConeSphere ζ) :=
    h.norm_toPath_sub_le (t := t) (b := b - M) (by rwa [add_sub_cancel]) hc.1 (fun q hq => by
      refine Eq.trans_le ?_ (hC t q hq)
      have h1 : ((u - fun _ => (0, b - M) : PairPath) t).1 q = (d t).1 q :=
        (sub_zero _).trans (e1 t hq)
      have h4 (k : Fin 3) : ((u - fun _ => (0, b - M) : PairPath) t).2 k q = (d t).2 k q :=
        sub_eq_iff_eq_add.2 ((e2 t k hq).trans (congrArg (_ + ·) (e k q)))
      simp only [formNorm, h1, h4]
      rfl) y
  refine hs.isInstanton_of_norm_le (s := 2) (h.isConnection_toForm h₁) (h.isConnection_toForm h₀) hδ
    (fun t y ht => key h₁ (fun k q => ?_) y) fun t y ht => key h₀ (fun k q => ?_) y
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), one_smul, zero_smul, add_zero]
  · rw [Real.smoothTransition.one_of_one_le (x := t - 1) (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), one_smul, zero_smul, zero_add]

end FurtherNotions.HopfInstanton

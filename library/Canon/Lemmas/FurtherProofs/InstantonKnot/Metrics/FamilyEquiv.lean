/-
Isomorphisms of a bundle with the bundles for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.FieldMap

/-!
# Isomorphisms with the bundles of a family

Let `B s` be bundles for the metrics of a smooth family, which are equal to the given metric off a
compact set.  Isomorphisms of a bundle `F` with the bundles `B s` which are smooth in the parameter
and the point together, and which are the identity off the compact set, give isomorphisms of the
bundles of one-forms.  So sections of class `L²_1` and of class `L²_2` of `F` and of `B s`
correspond, with one constant for all parameters near a given one.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.formEquiv`: one-forms for two metrics.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamilyEquiv`: isomorphisms with a family of bundles.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsFamilyEquiv.forms`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsFamilyEquiv.prod`: one-forms and sums.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamilyEquiv.exists_isJetField`: class `L²_1`.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamilyEquiv.exists_isSecondJetField`: class `L²_2`.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An isomorphism of the fibres of a bundle, acting on one-forms in the frames of another
metric. -/
def MetricFrame.Stretch.formEquiv (G : T.Stretch) (Y : M → V ≃L[ℝ] V) (x : M) :
    (PiLp 2 fun _ : Fin n => V) ≃L[ℝ] PiLp 2 fun _ : Fin n => V :=
  .equivOfInverse (G.componentMap V x ∘L (mapForm n (Y x : V →ₗ[ℝ] V)).toContinuousLinearMap)
    ((mapForm n ((Y x).symm : V →ₗ[ℝ] V)).toContinuousLinearMap ∘L G.inv.componentMap V x)
    (fun a => by
      have h := congrFun (G.components_inv fun _ => mapForm n (Y x : V →ₗ[ℝ] V) a) x
      rw [← G.inv.componentMap_apply, ← G.componentMap_apply] at h
      refine PiLp.ext fun i => (congrArg (fun b => (Y x).symm (b i)) h).trans ?_
      exact (Y x).symm_apply_apply (a i))
    fun a => by
      have h := congrFun (G.components_components_inv fun _ => a) x
      rw [← G.componentMap_apply, ← G.inv.componentMap_apply] at h
      refine Eq.trans (congrArg (G.componentMap V x) (PiLp.ext fun i => ?_)) h
      exact (Y x).apply_symm_apply _

/-- The components of the image. -/
theorem MetricFrame.Stretch.formEquiv_apply (G : T.Stretch) (Y : M → V ≃L[ℝ] V) (x : M)
    (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) :
    G.formEquiv Y x a i = ∑ j, G.toFun x i j • Y x (a j) := by
  show G.componentMap V x (mapForm n (Y x : V →ₗ[ℝ] V) a) i = _
  rw [G.componentMap_apply fun _ => mapForm n (Y x : V →ₗ[ℝ] V) a, G.components_apply]
  rfl

namespace MetricBundle

/-- The isomorphisms `Y s` of the fibres of `F` with those of the bundles `B s` for the metrics of a
smooth family are smooth in the parameter and the point together, and nothing changes off the closed
set `K`. -/
structure IsFamilyEquiv (K : Set M) (F : MetricBundle T V)
    (B : ∀ s, MetricBundle (T.stretch (G s)) V) (Y : P → M → V ≃L[ℝ] V) : Prop where
  isFamily : IsFamily B
  contMDiffOn (k : T.Index) (p : V) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M =>
    (B z.1).turn k z.2 (Y z.1 z.2 ((F.turn k z.2).symm p))) (univ ×ˢ T.source k)
  eq_refl (s : P) {x : M} : x ∉ K → Y s x = .refl ℝ V
  isIdentification (s : P) (hK : IsClosed K) : F.IsIdentification (B s) (.ofSet Kᶜ hK.isOpen_compl)

/-- **Functions** with values in a fixed space. -/
theorem isFamilyEquiv_trivial [CompleteSpace E] {K : Set M}
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) : IsFamilyEquiv K (trivial T V)
      (fun s => trivial (T.stretch (G s)) V) fun _ _ => .refl ℝ V where
  isFamily k i p := (contMDiffOn_const (c := 0)).congr fun z _ =>
    ((trivial (T.stretch (G z.1)) V).gaugeForm_apply k i z.2 p).trans
      (Finset.sum_eq_zero fun _ _ => smul_zero _)
  contMDiffOn _ _ := contMDiffOn_const
  eq_refl _ _ _ := rfl
  isIdentification s hK :=
    ((trivial T V).isIdentification_stretch hK.isOpen_compl (h s)).toIsIdentification.trivial

namespace IsFamilyEquiv

variable {K : Set M} {F : MetricBundle T V} {B : ∀ s, MetricBundle (T.stretch (G s)) V}
  {Y : P → M → V ≃L[ℝ] V} (hY : IsFamilyEquiv K F B Y)
include hY

/-- The inverse isomorphisms are smooth. -/
theorem contMDiffOn_symm (k : T.Index) (p : V) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
    (fun z : P × M => F.turn k z.2 ((Y z.1 z.2).symm (((B z.1).turn k z.2).symm p)))
      (univ ×ˢ T.source k) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let A (z : P × M) : V ≃L[ℝ] V := ((F.turn k z.2).symm.toContinuousLinearEquiv.trans
    (Y z.1 z.2)).trans ((B z.1).turn k z.2).toContinuousLinearEquiv
  intro z hz
  have h1 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun z => (A z : V →L[ℝ] V)) z :=
    contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun p => (hY.contMDiffOn k p).contMDiffAt
      ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds hz)
  have h2 := ((contDiffAt_map_inverse (n := ∞) (A z)).contMDiffAt.comp z h1).clm_apply
    (contMDiffAt_const (c := p))
  refine (h2.congr_of_eventuallyEq (.of_forall fun y => ?_)).contMDiffWithinAt
  simp [A, ContinuousLinearMap.inverse_equiv]

/-- Nothing changes off the set `K`. -/
theorem gradient_eq (hK : IsClosed K) (s : P) {x : M} (hx : x ∉ K) {u : M → V} (hu : F.IsSmooth u) :
    (B s).gradient (fun y => Y s y (u y)) x = F.gradient u x := by
  have h1 := hY.isIdentification s hK
  have h2 : (fun y => Y s y (u y)) =ᶠ[𝓝 x] u := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    rw [hY.eq_refl s hy]
    rfl
  rw [gradient_congr h2]
  exact (h1.gradient_comp hx ((h1.isDiffAt_comp_iff hx).1 (hu.isDiffAt x))).symm

theorem gradient_symm_eq (hK : IsClosed K) (s : P) {x : M} (hx : x ∉ K) {u : M → V}
    (hu : (B s).IsSmooth u) : F.gradient (fun y => (Y s y).symm (u y)) x = (B s).gradient u x := by
  have h1 := hY.isIdentification s hK
  have h2 : (fun y => (Y s y).symm (u y)) =ᶠ[𝓝 x] u := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    rw [hY.eq_refl s hy]
    rfl
  rw [gradient_congr h2]
  exact h1.gradient_comp hx (hu.isDiffAt x)

/-- **Sums of bundles.** -/
theorem prod {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {F' : MetricBundle T V'} {B' : ∀ s, MetricBundle (T.stretch (G s)) V'}
    {Y' : P → M → V' ≃L[ℝ] V'} (hY' : IsFamilyEquiv K F' B' Y') :
    IsFamilyEquiv K (F.prod F') (fun s => (B s).prod (B' s)) fun s x =>
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V V').trans ((Y s x).prodCongr (Y' s x))).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ V V').symm where
  isFamily k i p := ((WithLp.prodContinuousLinearEquiv 2 ℝ V V').symm.contDiff.contMDiff
    |>.comp_contMDiffOn ((hY.isFamily k i p.fst).prodMk_space (hY'.isFamily k i p.snd))).congr
      fun z _ => by
        refine (((B z.1).prod (B' z.1)).gaugeForm_apply k i z.2 p).trans
          (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
        · exact (map_sum (WithLp.fstL 2 ℝ V V') _ _).trans
            ((B z.1).gaugeForm_apply k i z.2 p.fst).symm
        · exact (map_sum (WithLp.sndL 2 ℝ V V') _ _).trans
            ((B' z.1).gaugeForm_apply k i z.2 p.snd).symm
  contMDiffOn k p := (WithLp.prodContinuousLinearEquiv 2 ℝ V V').symm.contDiff.contMDiff
    |>.comp_contMDiffOn ((hY.contMDiffOn k p.fst).prodMk_space (hY'.contMDiffOn k p.snd))
  eq_refl s x hx := by
    rw [hY.eq_refl s hx, hY'.eq_refl s hx]
    rfl
  isIdentification s hK := (hY.isIdentification s hK).prod (hY'.isIdentification s hK)

variable [FiniteDimensional ℝ E]

omit hY in
/-- The isomorphisms of one-forms in a gauge. -/
private theorem turn_formEquiv {G : T.Stretch} (F : MetricBundle T V)
    (B : MetricBundle (T.stretch G) V) (Y : M → V ≃L[ℝ] V) (k : T.Index) (x : M)
    (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) : B.forms.turn k x (G.formEquiv Y x a) i =
      ∑ l, G.turned k x i l • B.turn k x (Y x ((F.turn k x).symm (F.forms.turn k x a l))) := by
  have h1 : B.forms.turn k x (G.formEquiv Y x a) i =
      ∑ j, T.turn k x i j • ∑ m, G.toFun x j m • B.turn k x (Y x (a m)) := by
    refine (B.forms_turn_apply k x _ i).trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
    rw [G.formEquiv_apply, map_sum]
    exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  rw [h1, sum_smul_sum_smul, ← G.turned_mul_turn, ← sum_smul_sum_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
  simp only [F.forms_turn_apply, map_sum, map_smul, LinearIsometryEquiv.symm_apply_apply]

/-- **The isomorphisms of one-forms.** -/
theorem forms (hG : MetricFrame.IsSmoothFamily G) (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) :
    IsFamilyEquiv K F.forms (fun s => (B s).forms) fun s => (G s).formEquiv (Y s) where
  isFamily := hY.isFamily.forms hG
  contMDiffOn k p := by
    refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2
      fun i => contMDiffOn_finsetSum (t := Finset.univ) fun l _ => (hG k i l).smul
        (hY.contMDiffOn k (p l)))).congr fun z _ => PiLp.ext fun i => ?_
    rw [turn_formEquiv F, LinearIsometryEquiv.apply_symm_apply]
    rfl
  eq_refl s x hx := by
    refine ContinuousLinearEquiv.ext (funext fun a => PiLp.ext fun i => ?_)
    rw [(G s).formEquiv_apply, h s x hx, hY.eq_refl s hx]
    simp [Matrix.one_apply]
  isIdentification s hK := (hY.isIdentification s hK).forms

/-- The isomorphisms in a gauge. -/
private def gaugeMap (F : MetricBundle T V) (B : ∀ s, MetricBundle (T.stretch (G s)) V)
    (Y : P → M → V ≃L[ℝ] V) (k : T.Index) (s : P) (y : M) : V →L[ℝ] V :=
  ((B s).turn k y).toContinuousLinearEquiv.toContinuousLinearMap ∘L (Y s y : V →L[ℝ] V) ∘L
    (F.turn k y).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The term of order zero in the covariant derivatives of images is smooth in the parameter and the
point together. -/
private theorem contMDiffOn_term [T2Space M] (hG : MetricFrame.IsSmoothFamily G)
    {R : P → M → V →L[ℝ] PiLp 2 fun _ : Fin n => V} (hR : ∀ s u, F.IsSmooth u → ∀ x,
      (B s).gradient (fun y => Y s y (u y)) x =
        (G s).formEquiv (Y s) x (F.gradient u x) + R s x (u x)) (k : T.Index) (p : V) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞ (fun z : P × M =>
      (B z.1).forms.turn k z.2 (R z.1 z.2 ((F.turn k z.2).symm p))) (univ ×ˢ T.source k) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set Z := gaugeMap F B Y k
  have hO := (isOpen_univ (X := P)).prod (T.isOpen_source k)
  have hZ {z : P × M} (hz : z ∈ (univ ×ˢ T.source k : Set (P × M))) :
      ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun z : P × M => Z z.1 z.2) z :=
    contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun p => (hY.contMDiffOn k p).contMDiffAt
      (hO.mem_nhds hz)
  have hZ' {z : P × M} (hz : z ∈ (univ ×ˢ T.source k : Set (P × M))) :
      MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] V) (Z z.1) z.2 :=
    ((hZ hz).comp z.2 (f := fun y => (z.1, y)) (contMDiffAt_const.prodMk
      contMDiffAt_id)).mdifferentiableAt (by simp)
  have key {z : P × M} (hz : z ∈ (univ ×ˢ T.source k : Set (P × M))) (i : Fin n) :
      (B z.1).forms.turn k z.2 (R z.1 z.2 ((F.turn k z.2).symm p)) i =
        frameDeriv ((T.stretch (G z.1)).gauge k) i (fun y => Z z.1 y p) z.2 +
          (B z.1).gaugeForm k i z.2 (Z z.1 z.2 p) -
            ∑ l, (G z.1).turned k z.2 i l • Z z.1 z.2 (F.gaugeForm k l z.2 p) := by
    obtain ⟨s, x⟩ := z
    obtain ⟨u, hu, hp⟩ := F.exists_read_eventuallyEq hz.2 p
    have h1 : F.read k u x = p := hp.self_of_nhds
    have h2 : (F.turn k x).symm p = u x := by
      rw [← h1]
      exact (F.turn k x).symm_apply_apply _
    have h3 := read_gradient_field (T' := T.stretch (G s)) (F := F) (F' := B s) (k := k) (k' := k)
      (Y := fun y => (Y s y : V →L[ℝ] V)) (Z := Z s) (S := (G s).turned k x) hz.2 hz.2
        (fun i => (G s).gauge_stretch k i x) (hZ' hz) (.of_forall fun y p => by simp [Z, gaugeMap])
          (hu.isDiffAt x) i
    have h4 : (B s).forms.turn k x ((B s).gradient (fun y => Y s y (u y)) x) i =
        ∑ l, (G s).turned k x i l • Z s x (F.forms.turn k x (F.gradient u x) l) +
          (B s).forms.turn k x (R s x (u x)) i := by
      rw [hR s u hu x, map_add, PiLp.add_apply, turn_formEquiv F]
      rfl
    have h5 := add_left_cancel (h4.symm.trans h3)
    rw [h1] at h5
    rw [h2]
    refine h5.trans (congrArg (· + _ - _) ?_)
    exact (frameDeriv_clm_apply _ _ (ContinuousLinearMap.apply ℝ V p) (hZ' hz)).symm
  refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2
    fun i => ((hG.contMDiffOn_frameDeriv (hY.contMDiffOn k p) i).add ?_).sub
      (contMDiffOn_finsetSum (t := Finset.univ) fun l _ => (hG k i l).smul ?_))).congr
        fun z hz => PiLp.ext fun i => key hz i
  · exact fun z hz => ((contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun q =>
      (hY.isFamily k i q).contMDiffAt (hO.mem_nhds hz)).clm_apply
        ((hY.contMDiffOn k p).contMDiffAt (hO.mem_nhds hz))).contMDiffWithinAt
  · exact fun z hz => ((hZ hz).clm_apply (((F.contMDiffAt_gaugeForm hz.2 l).comp z
      contMDiffAt_snd).clm_apply contMDiffAt_const)).contMDiffWithinAt

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] (hG : MetricFrame.IsSmoothFamily G)
  (hK : IsCompact K) (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (s₀ : P)
include hG hK h

/-- **Sections of class `L²_1`** correspond, with one constant. -/
theorem exists_isJetField : ∃ C, ∀ᶠ s in 𝓝 s₀, IsJetField F (B s) (fun x => (Y s x : V →L[ℝ] V)) C ∧
    IsJetField (B s) F (fun x => ((Y s x).symm : V →L[ℝ] V)) C := by
  have h1 (s) (x) (hx : x ∉ K) :
      ‖(Y s x : V →L[ℝ] V)‖ ≤ 1 ∧ ‖((Y s x).symm : V →L[ℝ] V)‖ ≤ 1 := by
    rw [hY.eq_refl s hx]
    exact ⟨ContinuousLinearMap.norm_id_le, ContinuousLinearMap.norm_id_le⟩
  obtain ⟨C, hC⟩ := hY.isFamily.exists_isJetField hG hK h s₀ F (Y := fun s x => (Y s x : V →L[ℝ] V))
    hY.contMDiffOn fun s x hx => ⟨(h1 s x hx).1, fun u hu =>
      congrArg norm (hY.gradient_eq hK.isClosed s hx hu)⟩
  obtain ⟨C', hC'⟩ := hY.isFamily.exists_isJetField' hG hK h s₀ F
    (Y := fun s x => ((Y s x).symm : V →L[ℝ] V)) hY.contMDiffOn_symm fun s x hx =>
      ⟨(h1 s x hx).2, fun u hu => congrArg norm (hY.gradient_symm_eq hK.isClosed s hx hu)⟩
  exact ⟨max C C', (hC.and hC').mono fun s hs =>
    ⟨hs.1.mono (le_max_left _ _), hs.2.mono (le_max_right _ _)⟩⟩

/-- **The covariant derivatives of images**: a term of order zero which acts on sections of class
`L²_1`. -/
private theorem exists_term : ∃ R : P → M → V →L[ℝ] PiLp 2 fun _ : Fin n => V,
    (∀ s u, F.IsSmooth u → ∀ x, (B s).gradient (fun y => Y s y (u y)) x =
      (G s).formEquiv (Y s) x (F.gradient u x) + R s x (u x)) ∧
    ∃ C, ∀ᶠ s in 𝓝 s₀, IsJetField F (B s).forms (R s) C := by
  have h1 (s : P) : ∃ R : Fin n → M → V →L[ℝ] V, ∀ x u, F.IsDiffAt u x → ∀ i,
      (B s).deriv i (fun y => Y s y (u y)) x =
        ∑ l, (G s).toFun x i l • Y s x (F.deriv l u x) + R i x (u x) := by
    obtain ⟨C, hC⟩ := hY.exists_isJetField hG hK h s
    obtain ⟨R, -, -, hR⟩ := exists_deriv_field (T' := T.stretch (G s)) (F := F) (F' := B s)
      (S := (G s).toFun) (fun _ _ => rfl) (G s).stronglyMeasurable_apply
      (fun _ => (G s).exists_abs_le)
      (Y := fun x => (Y s x : V →L[ℝ] V)) fun u hu => hC.self_of_nhds.1.isSmooth hu
    exact ⟨R, fun x u hu => (hR x u hu).2⟩
  choose R hR using h1
  let Q (s : P) (x : M) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i => R s i x
  have hQ (s : P) (u : M → V) (hu : F.IsSmooth u) (x : M) :
      (B s).gradient (fun y => Y s y (u y)) x =
        (G s).formEquiv (Y s) x (F.gradient u x) + Q s x (u x) := PiLp.ext fun i => by
    rw [gradient_apply, hR s x u (hu.isDiffAt x), PiLp.add_apply, (G s).formEquiv_apply]
    rfl
  have h0 (s : P) {x : M} (hx : x ∉ K) : Q s x = 0 := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨u, hu, hp⟩ := F.exists_read_eventuallyEq (T.mem_source_index x)
      (F.turn (T.index x) x p)
    have h2 : u x = p := (F.turn (T.index x) x).injective hp.self_of_nhds
    have h3 := hQ s u hu x
    rw [hY.gradient_eq hK.isClosed s hx hu, (hY.forms hG h).eq_refl s hx, h2] at h3
    exact left_eq_add.1 h3
  obtain ⟨C, hC⟩ := (hY.isFamily.forms hG).exists_norm_gradient_le hG F
    (hY.contMDiffOn_term hG hQ) hK s₀
  obtain ⟨C₁, hC₁⟩ := hY.exists_isJetField hG hK h s₀
  obtain ⟨C₂, hC₂⟩ := (hY.forms hG h).exists_isJetField hG hK h s₀
  refine ⟨Q, hQ, C₁ + C, (hC.and (hC₁.and hC₂)).mono fun s ⟨hs, hs₁, hs₂⟩ => ?_⟩
  have e := hs₁.1.mono (le_self_add : C₁ ≤ C₁ + C)
  have e' : (C : ℝ) ≤ (C₁ + C : ℝ≥0) := NNReal.coe_le_coe.2 le_add_self
  refine ⟨e.volume_le, e.one_le, fun {u} hu => ?_, fun x => ?_, fun {u} x hu => ?_⟩
  · rw [show (fun x => Q s x (u x)) = fun x => (B s).gradient (fun y => Y s y (u y)) x -
      (G s).formEquiv (Y s) x (F.gradient u x) from
        funext fun x => eq_sub_of_add_eq' (hQ s u hu x).symm]
    exact (isSmooth_gradient (hs₁.1.isSmooth hu)).sub (hs₂.1.isSmooth (isSmooth_gradient hu))
  · by_cases hx : x ∈ K
    · exact (hs x hx).1.trans e'
    · rw [h0 s hx, norm_zero]
      exact NNReal.coe_nonneg _
  · by_cases hx : x ∈ K
    · exact ((hs x hx).2 u (hu.isDiffAt x)).trans (mul_le_mul_of_nonneg_right e' (by positivity))
    · rw [gradient_eq_zero_of_notMem_tsupport, norm_zero]
      · positivity
      · refine notMem_tsupport_iff_eventuallyEq.2 ?_
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        rw [h0 s hy]
        rfl

/-- **Sections of class `L²_2`** correspond, with one constant. -/
theorem exists_isSecondJetField : ∃ C, ∀ᶠ s in 𝓝 s₀,
    IsSecondJetField F (B s) (fun x => (Y s x : V →L[ℝ] V)) C ∧
      IsSecondJetField (B s) F (fun x => ((Y s x).symm : V →L[ℝ] V)) C := by
  obtain ⟨R, hR, C₀, hC₀⟩ := hY.exists_term hG hK h s₀
  obtain ⟨C₁, hC₁⟩ := hY.exists_isJetField hG hK h s₀
  obtain ⟨C₂, hC₂⟩ := (hY.forms hG h).exists_isJetField hG hK h s₀
  set C := C₀ + C₁ + C₂
  have e₀ : C₀ ≤ C := le_self_add.trans le_self_add
  have e₁ : C₁ ≤ C := le_add_self.trans le_self_add
  have e₂ : C₂ ≤ C := le_add_self
  refine ⟨2 * (C * (2 * (C * C))) + C, (hC₀.and (hC₁.and hC₂)).mono fun s ⟨h₀, h₁, h₂⟩ =>
    ⟨⟨h₁.1.mono (e₁.trans le_add_self), _, _, h₂.1.mono (e₂.trans le_add_self),
      h₀.mono (e₀.trans le_add_self), hR s⟩, h₁.2.mono (e₁.trans le_add_self), _, _,
        h₂.2.mono (e₂.trans le_add_self), (((h₂.2.mono e₂).comp ((h₀.mono e₀).comp
          (h₁.2.mono e₁))).neg.mono le_self_add), fun u hu x => ?_⟩⟩
  have h3 := hR s _ (h₁.2.isSmooth hu) x
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h3
  rw [h3]
  simp

end IsFamilyEquiv

end MetricBundle

end FurtherProofs.InstantonKnot

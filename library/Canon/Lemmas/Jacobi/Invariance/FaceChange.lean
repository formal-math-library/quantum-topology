/-
The change of variables from a wall to a face.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceConverse
import Canon.Lemmas.Jacobi.Invariance.FaceLimit
import Canon.Lemmas.Jacobi.Invariance.FaceTransversal

/-!
# From a wall to a face

The points of a wall of a chart at which exactly the vertices of a set run together are
parametrised once by the points of the window of a face with this set.  So their integral of the
form on the wall is an integral of the form on the face.

## Main definitions

* `Jacobi.Invariance.EdgeChart.stratum`: the part of a wall where a given set runs together.
* `Jacobi.Invariance.Face.wallWindow`: the points of the window that lie on a wall.

## Main results

* `Jacobi.Invariance.Face.setIntegral_stratum`
* `Jacobi.Invariance.EdgeChart.mem_stratum_or_pole`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis)
open Compactification (Ambient BlowupSpace pole)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ} {V : Variation Γ u₀} {D : Diagram (Fin t) (Fin s)}

/-- A set cut out of an open set by a measurable condition on continuous values is measurable. -/
theorem measurableSet_inter_preimage {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {W : Set X}
    (hW : IsOpen W) {f : X → Y} (hf : ContinuousOn f W) {S : Set Y} (hS : MeasurableSet S) :
    MeasurableSet (W ∩ f ⁻¹' S) := by
  have h : MeasurableSet ((W.restrict f) ⁻¹' S) := hf.restrict.measurable hS
  have he : W ∩ f ⁻¹' S = Subtype.val '' ((W.restrict f) ⁻¹' S) := by
    ext x
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩⟩
  rw [he]
  exact (MeasurableEmbedding.subtype_coe hW.measurableSet).measurableSet_image.2 h

namespace EdgeChart

variable (K : EdgeChart V D)

/-- The interior points of a wall. -/
def wallPoints (j : HalfEdge (Fin t) (Fin s)) : Set ({i // i ≠ j} → ℝ) :=
  {y | ∀ i, 0 < y i} ∩ (fun y => insertAt j 0 y) ⁻¹' K.U

/-- The part of a wall where exactly the vertices of `A` run together, away from infinity. -/
def stratum (j : HalfEdge (Fin t) (Fin s)) (A : Finset (Fin t ⊕ Fin s)) :
    Set ({i // i ≠ j} → ℝ) :=
  K.wallPoints j ∩ (fun y => (K.e (insertAt j 0 y)).1) ⁻¹'
    {p | (∀ v, p (some v) ≠ pole) ∧
      ∀ v w, (p (some v) = p (some w) ↔ v = w ∨ (v ∈ A ∧ w ∈ A))}

theorem isOpen_wallPoints (j : HalfEdge (Fin t) (Fin s)) : IsOpen (K.wallPoints j) := by
  refine IsOpen.inter ?_ (K.isOpen_U.preimage
    ((continuous_insertAt j).comp (continuous_const.prodMk continuous_id)))
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem continuousOn_places (j : HalfEdge (Fin t) (Fin s)) :
    ContinuousOn (fun y => (K.e (insertAt j 0 y)).1) (K.wallPoints j) :=
  continuous_fst.comp_continuousOn (K.contDiffOn_e.continuousOn.comp
    ((continuous_insertAt j).comp (continuous_const.prodMk continuous_id)).continuousOn
    fun _ hy => hy.2)

theorem measurableSet_stratum (j : HalfEdge (Fin t) (Fin s)) (A : Finset (Fin t ⊕ Fin s)) :
    MeasurableSet (K.stratum j A) := by
  refine measurableSet_inter_preimage (K.isOpen_wallPoints j) (K.continuousOn_places j) ?_
  simp only [ofPred_and, ofPred_forall]
  refine (MeasurableSet.iInter fun v => ?_).inter
    (MeasurableSet.iInter fun v => MeasurableSet.iInter fun w => ?_)
  · exact ((isClosed_eq (continuous_apply (some v)) continuous_const).isOpen_compl).measurableSet
  · by_cases h : v = w ∨ (v ∈ A ∧ w ∈ A)
    · simp only [h, iff_true]
      exact (isClosed_eq (continuous_apply (some v)) (continuous_apply (some w))).measurableSet
    · simp only [h, iff_false]
      exact (isClosed_eq (continuous_apply (some v))
        (continuous_apply (some w))).isOpen_compl.measurableSet

theorem card_zero_insertAt {j : HalfEdge (Fin t) (Fin s)} {y : {i // i ≠ j} → ℝ}
    (hy : y ∈ K.wallPoints j) :
    (Finset.univ.filter fun h => insertAt j 0 y h = 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨j, Finset.ext fun i => ?_⟩
  by_cases hi : i = j
  · simp [hi]
  · have h : insertAt j 0 y i = y ⟨i, hi⟩ := dif_neg hi
    simp [h, hi, (hy.1 ⟨i, hi⟩).ne']

/-- A point of a wall is at infinity or in a stratum. -/
theorem mem_stratum_or_pole {j : HalfEdge (Fin t) (Fin s)} {y : {i // i ≠ j} → ℝ}
    (hy : y ∈ K.wallPoints j) :
    (∃ v, (K.e (insertAt j 0 y)).1 (some v) = pole) ∨
      ∃ A : Finset (Fin t ⊕ Fin s), 2 ≤ A.card ∧ y ∈ K.stratum j A := by
  by_cases hp : ∃ v, (K.e (insertAt j 0 y)).1 (some v) = pole
  · exact Or.inl hp
  refine Or.inr ?_
  rcases exists_face_point K.toCornerChart hy.2
    ((insertAt_mem_orthant j 0 y).2 ⟨le_rfl, fun i => (hy.1 i).le⟩) (K.card_zero_insertAt hy) with
    h | ⟨A, h2, hA, -⟩
  · exact absurd h hp
  · exact ⟨A, h2, hy, fun v h => hp ⟨v, h⟩, hA⟩

/-- The strata of different sets are disjoint. -/
theorem eq_of_mem_stratum {j : HalfEdge (Fin t) (Fin s)} {A B : Finset (Fin t ⊕ Fin s)}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) {y : {i // i ≠ j} → ℝ} (hyA : y ∈ K.stratum j A)
    (hyB : y ∈ K.stratum j B) : A = B := by
  have key : ∀ {A B : Finset (Fin t ⊕ Fin s)}, 2 ≤ A.card → y ∈ K.stratum j A →
      y ∈ K.stratum j B → A ⊆ B := fun {A B} hA hyA hyB v hv => by
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) v
    rcases (hyB.2.2 v w).1 ((hyA.2.2 v w).2 (Or.inr ⟨hv, hw⟩)) with e | e
    · exact absurd e hne.symm
    · exact e.1
  exact (key hA hyA hyB).antisymm (key hB hyB hyA)

end EdgeChart

namespace Face

variable (F : Face t s) (K : EdgeChart V D)

/-- The points of a window that lie on a wall of a chart. -/
def wallWindow (ρ : Config t s → ℝ) (j : HalfEdge (Fin t) (Fin s)) : Set (Config t s) :=
  F.window (Γ.curve u₀) ρ ∩
    (F.chartPoints K.toCornerChart ∩ {c | F.coordinates K.toCornerChart c j = 0})

/-- The coordinates on a wall with the gauge for the coordinate of the wall. -/
def gaugedCoordinates (ρ : Config t s → ℝ) (j : HalfEdge (Fin t) (Fin s)) (c : Config t s) :
    Config t s :=
  configVec.symm (Function.update (F.coordinates K.toCornerChart c) j (ρ c))

variable {F K}

theorem measurableSet_window {γ : ℝ → Space} (hopen : IsOpen (F.domain γ)) {ρ : Config t s → ℝ}
    (hρ : F.IsGauge γ ρ) : MeasurableSet (F.window γ ρ) := by
  have h1 : IsOpen (F.domain γ ∩ ρ ⁻¹' Ioo 0 1) :=
    (show ContinuousOn ρ (F.domain γ) from fun c hc =>
      (hρ.smooth c hc).continuousAt.continuousWithinAt).isOpen_inter_preimage hopen isOpen_Ioo
  have he : F.window γ ρ = (F.domain γ ∩ ρ ⁻¹' Ioo 0 1) ∩
      {c | ∀ l, Sum.inr l ∉ F.moving → c.1 l ∈ Ico 0 (2 * Real.pi)} := by
    ext c
    simp only [window, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  rw [he]
  refine h1.measurableSet.inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply l).comp measurable_fst) measurableSet_Ico

theorem measurableSet_wallWindow {ρ : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ)
    (j : HalfEdge (Fin t) (Fin s)) : MeasurableSet (F.wallWindow K ρ j) := by
  refine (measurableSet_window (F.isOpen_domain Γ u₀) hρ).inter ?_
  exact measurableSet_inter_preimage isOpen_chartPoints (f := fun c =>
    F.coordinates K.toCornerChart c j)
    (fun c hc => ((continuous_apply j).continuousAt.comp
      (contDiffAt_coordinates hc).continuousAt).continuousWithinAt) (measurableSet_singleton 0)

theorem hasFDerivAt_gaugedCoordinates {ρ : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ)
    {j : HalfEdge (Fin t) (Fin s)} {c : Config t s} (hc : c ∈ F.chartPoints K.toCornerChart) :
    HasFDerivAt (F.gaugedCoordinates K ρ j) (F.gaugedDerivative K.toCornerChart ρ j c) c := by
  refine (configVec (t := t) (s := s)).symm.hasFDerivAt.comp c
    (f := fun c => Function.update (F.coordinates K.toCornerChart c) j (ρ c))
    (hasFDerivAt_pi.2 fun b => ?_)
  by_cases hb : b = j
  · subst hb
    simp only [Function.update_self, if_true]
    exact ((hρ.smooth c hc.1).differentiableAt (by simp)).hasFDerivAt
  · simp only [Function.update_of_ne hb, if_neg hb]
    exact HasFDerivAt.comp (g := fun y : HalfEdge (Fin t) (Fin s) → ℝ => y b)
      (f := F.coordinates K.toCornerChart) c (hasFDerivAt_apply b _)
      ((contDiffAt_coordinates hc).differentiableAt (by simp)).hasFDerivAt

/-- A point of a face has a representative in the window. -/
theorem exists_window_point {ρ : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ)
    {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ c' ∈ F.window (Γ.curve u₀) ρ,
      F.point Γ u₀ (0, c') = F.point Γ u₀ (0, c) ∧ ρ c' = r := by
  set k : Fin s → ℤ := fun l =>
    if Sum.inr l ∈ F.moving then 0 else -toIcoDiv Real.two_pi_pos 0 (c.1 l)
  have hk : ∀ l, Sum.inr l ∈ F.moving → k l = 0 := fun l hl => if_pos hl
  set c₁ : Config t s := c + ((fun l => k l * (2 * Real.pi)), 0)
  have hc₁ : c₁ ∈ F.domain (Γ.curve u₀) := F.add_periods_mem_domain hk hc
  have hμ : 0 < Real.exp (r - ρ c₁) := Real.exp_pos _
  have hr' : ρ (F.scale (Real.exp (r - ρ c₁)) c₁) = r := by
    rw [hρ.scale _ hc₁ _ hμ, Real.log_exp, add_sub_cancel]
  refine ⟨F.scale (Real.exp (r - ρ c₁)) c₁, ⟨F.scale_mem_domain hμ.ne' hc₁, fun l hl => ?_,
    hr'.symm ▸ hr⟩, ?_, hr'⟩
  · simp only [scale, if_neg hl, c₁, k, Prod.fst_add, Pi.add_apply, Int.cast_neg, neg_mul,
      ← sub_eq_add_neg]
    have h := toIcoMod_mem_Ico' Real.two_pi_pos (c.1 l)
    rwa [toIcoMod, zsmul_eq_mul] at h
  · rw [F.point_scale Γ u₀ hμ, F.point_zero_add_periods hk]

/-- Two points of a window are equal if their points of the face and their gauges are. -/
theorem eq_of_window {ρ : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ) {c c' : Config t s}
    (hc : c ∈ F.window (Γ.curve u₀) ρ) (hc' : c' ∈ F.window (Γ.curve u₀) ρ)
    (hp : F.point Γ u₀ (0, c) = F.point Γ u₀ (0, c')) (hr : ρ c = ρ c') : c = c' := by
  obtain ⟨μ, hμ, k, hk, he⟩ := (F.point_zero_eq_iff hc.1 hc'.1).1 hp
  have hk0 : k = 0 := funext fun l => by
    by_cases hl : Sum.inr l ∈ F.moving
    · exact hk l hl
    · have h1 := hc.2.1 l hl
      have h2 : c.1 l + k l * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
        simpa [he, scale, hl] using hc'.2.1 l hl
      have h3 : (-1 : ℝ) < k l ∧ (k l : ℝ) < 1 := by
        constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, Real.two_pi_pos]
      have h4 : -1 < k l ∧ k l < 1 := ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
      show k l = 0
      omega
  have he' : c' = F.scale μ c := by
    rw [he, hk0]
    exact Prod.ext (funext fun l => by simp) (add_zero _)
  rw [he', hρ.scale c hc.1 μ hμ, left_eq_add] at hr
  rw [he', Real.eq_one_of_pos_of_log_eq_zero hμ hr, scale_one]

theorem injOn_gaugedCoordinates {ρ : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ)
    (j : HalfEdge (Fin t) (Fin s)) :
    InjOn (F.gaugedCoordinates K ρ j) (F.wallWindow K ρ j) := by
  intro c hc c' hc' he
  have he' := configVec.symm.injective he
  have hr : ρ c = ρ c' := by simpa using congrFun he' j
  refine eq_of_window hρ hc.1 hc'.1 ?_ hr
  have hY : F.coordinates K.toCornerChart c = F.coordinates K.toCornerChart c' := funext fun b => by
    by_cases hb : b = j
    · rw [hb, hc.2.2, hc'.2.2]
    · simpa [hb] using congrFun he' b
  rw [← K.e_g _ (mem_chart hc.2.1), ← K.e_g _ (mem_chart hc'.2.1)]
  exact congrArg K.e hY

theorem image_gaugedCoordinates {ρ : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ)
    (j : HalfEdge (Fin t) (Fin s)) :
    F.gaugedCoordinates K ρ j '' F.wallWindow K ρ j = configVec ⁻¹'
      (coordSplit j ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ K.stratum j F.A)) := by
  ext x
  constructor
  · rintro ⟨c, ⟨hw, hc, hj⟩, rfl⟩
    simp only [gaugedCoordinates, mem_preimage, ContinuousLinearEquiv.apply_symm_apply,
      coordSplit_apply, mem_prod, Function.update_self]
    refine ⟨hw.2.2, ?_⟩
    obtain ⟨j', hj', hpos⟩ := exists_wall hc
    have hjj : j' = j := by_contra fun h => (hpos j (Ne.symm h)).ne' hj
    subst hjj
    have hx : insertAt j' 0 (fun i : {i // i ≠ j'} =>
        Function.update (F.coordinates K.toCornerChart c) j' (ρ c) i.1) =
        F.coordinates K.toCornerChart c := funext fun b => by
      by_cases hb : b = j'
      · subst hb
        simpa using hj.symm
      · simp [insertAt, hb]
    have hz : K.e (F.coordinates K.toCornerChart c) = F.point Γ u₀ (0, c) :=
      K.e_g _ (mem_chart hc)
    refine ⟨⟨fun i => by simpa [Function.update_of_ne i.2] using hpos i.1 i.2, ?_⟩, ?_⟩
    · rw [mem_preimage, hx]
      exact (K.g_mem _ (mem_chart hc)).1
    · simp only [mem_preimage, hx, hz, mem_ofPred_eq, point, spherePosition,
        F.position_config_zero]
      refine ⟨fun v => Knot.stereoInv_ne_pole _, fun v w => ⟨fun h => hc.1.2 v w
        (Knot.stereoInv_injective (Subtype.ext h)), ?_⟩⟩
      rintro (rfl | ⟨hv, hw'⟩)
      · rfl
      · simp [collapsed, hv, hw']
  · rintro ⟨hr, hy⟩
    set y : {i // i ≠ j} → ℝ := fun i => configVec x i.1
    obtain ⟨hy0, hpole, hA⟩ := hy
    rcases exists_face_point K.toCornerChart hy0.2
      ((insertAt_mem_orthant j 0 y).2 ⟨le_rfl, fun i => (hy0.1 i).le⟩)
      (K.card_zero_insertAt hy0) with ⟨v, hv⟩ | ⟨A', h2, hA', hex⟩
    · exact absurd hv (hpole v)
    have hAA : F.A = A' :=
      K.eq_of_mem_stratum F.two_le h2 ⟨hy0, hpole, hA⟩ ⟨hy0, hpole, hA'⟩
    obtain ⟨c, hc, hpc⟩ := hex F hAA
    obtain ⟨c', hw, hpc', hr'⟩ := exists_window_point hρ hc hr
    obtain ⟨hmem, hg⟩ := K.e_mem _ hy0.2
      ((insertAt_mem_orthant j 0 y).2 ⟨le_rfl, fun i => (hy0.1 i).le⟩)
    have hY : F.coordinates K.toCornerChart c' = insertAt j 0 y := by
      show K.g (F.point Γ u₀ (0, c')) = _
      rw [hpc', hpc]
      exact hg
    refine ⟨c', ⟨hw, ⟨hw.1, ?_⟩, ?_⟩, ?_⟩
    · rw [hpc', hpc]
      exact hmem.2
    · show F.coordinates K.toCornerChart c' j = 0
      rw [hY, insertAt_self]
    · rw [gaugedCoordinates, hY, hr']
      refine (congrArg configVec.symm (funext fun b => ?_)).trans (configVec.symm_apply_apply x)
      by_cases hb : b = j
      · subst hb
        simp [coordSplit_apply]
      · simp [insertAt, hb, y]

theorem setIntegral_cylinder (j : HalfEdge (Fin t) (Fin s)) {S : Set ({i // i ≠ j} → ℝ)}
    (g : ({i // i ≠ j} → ℝ) → ℝ) :
    ∫ x in configVec ⁻¹' (coordSplit j ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ S)),
        g (coordSplit j (configVec (t := t) (s := s) x)).2 = ∫ y in S, g y := by
  rw [measurePreserving_configVec.setIntegral_preimage_emb measurableEmbedding_configVec
      (fun x => g (coordSplit j x).2),
    (measurePreserving_coordSplit j).setIntegral_preimage_emb (coordSplit j).measurableEmbedding
      (fun q => g q.2), Measure.volume_eq_prod,
    show (fun q : ℝ × ({i // i ≠ j} → ℝ) => g q.2) = fun q => (1 : ℝ) * g q.2 from
      funext fun q => (one_mul _).symm,
    setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ)) g]
  simp

theorem integrableOn_cylinder (j : HalfEdge (Fin t) (Fin s)) {S : Set ({i // i ≠ j} → ℝ)}
    {g : ({i // i ≠ j} → ℝ) → ℝ} (hg : IntegrableOn g S) :
    IntegrableOn (fun x => g (coordSplit j (configVec (t := t) (s := s) x)).2)
      (configVec ⁻¹' (coordSplit j ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ S))) := by
  refine (measurePreserving_configVec.integrableOn_comp_preimage
    measurableEmbedding_configVec (f := fun x => g (coordSplit j x).2)).2 ?_
  refine ((measurePreserving_coordSplit j).integrableOn_comp_preimage
    (coordSplit j).measurableEmbedding (f := fun q => g q.2)).2 ?_
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  exact (h1.mul_prod hg).congr (Eventually.of_forall fun q => one_mul _)

variable {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- **From a stratum of a wall to a face.** -/
theorem setIntegral_stratum (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T) {ρ : Config t s → ℝ}
    (hρ : F.IsGauge (Γ.curve u₀) ρ) (P : BlowupSpace t s → ℝ)
    (j : HalfEdge (Fin t) (Fin s))
    (hint : IntegrableOn (fun y => P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y))
      (K.stratum j F.A)) :
    IntegrableOn (fun c => P (F.point Γ u₀ (0, c)) * F.density V D hT ρ c)
        (F.wallWindow K ρ j) ∧
      ∫ c in F.wallWindow K ρ j, P (F.point Γ u₀ (0, c)) * F.density V D hT ρ c =
        K.ε * ∫ y in K.stratum j F.A,
          P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  set g : ({i // i ≠ j} → ℝ) → ℝ := fun y =>
    P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y)
  set S := F.wallWindow K ρ j
  have hS : MeasurableSet S := measurableSet_wallWindow hρ j
  have hd : ∀ c ∈ S, HasFDerivWithinAt (F.gaugedCoordinates K ρ j)
      (F.gaugedDerivative K.toCornerChart ρ j c) S c := fun c hc =>
    (hasFDerivAt_gaugedCoordinates hρ hc.2.1).hasFDerivWithinAt
  have hinj := injOn_gaugedCoordinates (K := K) hρ j
  have hval : ∀ c ∈ S,
      (fun c => |(F.gaugedDerivative K.toCornerChart ρ j c).det| •
        (K.ε * g (coordSplit j (configVec (F.gaugedCoordinates K ρ j c))).2)) c =
          P (F.point Γ u₀ (0, c)) * F.density V D hT ρ c := by
    intro c hc
    have hy : insertAt j 0 (coordSplit j (configVec (F.gaugedCoordinates K ρ j c))).2 =
        F.coordinates K.toCornerChart c := funext fun b => by
      simp only [gaugedCoordinates, ContinuousLinearEquiv.apply_symm_apply, coordSplit_apply]
      by_cases hb : b = j
      · subst hb
        simpa using hc.2.2.symm
      · simp [insertAt, hb]
    simp only [g, hy, smul_eq_mul]
    rw [coordinates, K.e_g _ (mem_chart hc.2.1), F.density_chart hD hT K hc.2.1 ρ hc.2.2]
    have hpos := det_gaugedDerivative_pos K.toKnotChart hc.2.1 hc.2.2 hρ
    rcases K.ε_eq with e | e
    · simp only [e, one_mul] at hpos ⊢
      rw [abs_of_pos hpos, coordinates]
      ring
    · simp only [e, neg_one_mul, neg_pos] at hpos ⊢
      rw [abs_of_neg hpos, coordinates]
      ring
  have himg : IntegrableOn (fun x => K.ε * g (coordSplit j (configVec x)).2)
      (F.gaugedCoordinates K ρ j '' S) := by
    rw [image_gaugedCoordinates hρ j]
    exact (integrableOn_cylinder j hint).const_mul _
  refine ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd hinj _).1
    himg).congr_fun hval hS, ?_⟩
  rw [← setIntegral_congr_fun hS hval,
    ← integral_image_eq_integral_abs_det_fderiv_smul volume hS hd hinj
      (fun x => K.ε * g (coordSplit j (configVec x)).2),
    image_gaugedCoordinates hρ j, integral_const_mul, setIntegral_cylinder j g]

end Face

end Jacobi.Invariance

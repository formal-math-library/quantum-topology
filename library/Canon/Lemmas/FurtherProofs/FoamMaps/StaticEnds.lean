/-
Connections over a cobordism between webs which do not depend on the time on the ends.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedConnection
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm

/-!
# Connections which are static on the ends

A marked bundle over a cobordism which is a product on the ends has connections which are there
equal to given connections on the slices.

## Main result

* `InstantonWeb.CylinderCobordism.exists_isAsymptotic_withForm`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.WebProductCylinder FurtherProofs.FoamMaps
open FurtherProofs.Orbifold.Official (IsConnectionIn IsFrameChange IsPullBack
  exists_isConnection_of_charts)

noncomputable section

namespace InstantonWeb.ProductEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A₃ : BifoldAtlas 3 I M S} {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ} (e : ProductEnd g g₃ T)
  {P : BifoldBundle A} {Q : BifoldBundle A₃} {B : FrameOneForm A₃}
include e

/-- A connection on the slices has one reading in each chart of the end. -/
theorem form_eq {t : ℝ} (ht : t ∈ T) (hP : IsPullBack P Q T e.index) (hB : Q.IsConnection B)
    {i j : A₃.Index} (h : e.index i = e.index j) : B i = B j := by
  have h1 : A₃.domain i = A₃.domain j := Set.ext fun x => by
    have h2 (i) : timeCons t x ∈ A.domain (e.index i) ↔ x ∈ A₃.domain i := by
      rw [e.domain_index]
      exact and_iff_right ht
    rw [← h2 i, ← h2 j, h]
  have h2 : A₃.axes i = A₃.axes j := Finset.map_injective (Fin.succEmb 3) (by
    rw [← e.axes_index, ← e.axes_index, h])
  have h3 {x} (hx : x ∈ A₃.domain i) : A₃.chart i x = A₃.chart j x := by
    have h4 := e.chart_index i t ht x hx
    rw [h, e.chart_index j t ht x (h1 ▸ hx)] at h4
    exact (congrArg Prod.snd h4).symm
  have h4 : IsFrameChange Q i j (A₃.domain i) id fun _ => 1 :=
    { isLift := ⟨A₃.isOpen_domain i, Subset.rfl, fun x hx => h1 ▸ hx, contDiffOn_id,
        fun x hx => (h3 hx).symm⟩
      contDiffOn := contDiffOn_const
      apply_eq := fun {x} hx hf => by
        have h5 : A.IsRegularPoint (e.index i) (timeCons t x) :=
          ⟨(e.domain_index i).superset ⟨ht, hx⟩, (e.axes_index i).symm ▸ isFree_map.2 hf⟩
        exact (P.transition_self _ _ h5).symm.trans ((congrArg (P.transition (e.index i) · _ _)
          h).trans (hP i j x x ⟨hx, hf⟩ ⟨h1 ▸ hx, h2 ▸ hf⟩ (h3 hx) t ht)) }
  funext x μ
  by_cases hx : x ∈ A₃.domain i
  · have h5 := h4.mul_connection hB hx μ
    simpa [jacobian, pderiv, ite_smul, FlatModel.zero_smul_end] using h5.symm
  · rw [hB.2.1 i x hx, hB.2.1 j x (h1 ▸ hx)]

/-- A connection on the slices is a connection in the charts of the end. -/
theorem exists_isConnectionIn (hT : IsOpen T) (hT' : T.Nonempty) (hP : IsPullBack P Q T e.index)
    (hB : Q.IsConnection B) : ∃ F, IsConnectionIn P (range e.index) F ∧
      ∀ i, F (e.index i) = form B (none, i) := by
  obtain ⟨t, ht⟩ := hT'
  let b (i : A₃.Index) : Coord 4 → Fin 4 → End3 := form B (none, i)
  have h0 : b.FactorsThrough e.index := fun i j h => by
    funext z μ
    simp only [b, form, e.form_eq ht hP hB h]
  let F : FrameOneForm A := Function.extend e.index b 0
  have h1 (i) : F (e.index i) = form B (none, i) := h0.extend_apply 0 i
  refine ⟨F, (isLocalCharts_neck (e.isPiece hT)).isConnectionIn (isConnection_form hB)
    (fun {i j x y} hx hy h => ?_) h1, h1⟩
  have h2 {i x} (hx : A.IsRegularPoint (e.index i) x) : x 0 ∈ T ∧
      A₃.IsRegularPoint i (spacePart x) ∧
        A.chart (e.index i) x = (x 0, A₃.chart i (spacePart x)) := by
    have h3 := (e.domain_index i).subset hx.1
    exact ⟨h3.1, ⟨h3.2, isFree_map.1 (e.axes_index i ▸ hx.2)⟩,
      chart_of_isPiece (e.isPiece hT) h3.1 h3.2⟩
  obtain ⟨h3, h4, h5⟩ := h2 hx
  obtain ⟨h6, h7, h8⟩ := h2 hy
  rw [h5, h8, Prod.mk_inj] at h
  have h9 (z : Coord 4) : timeCons (z 0) (spacePart z) = z := joinTime_spaceProj z
  have h10 := hP i j _ _ h4 h7 h.2 _ h3
  rwa [h9, h.1, h9] at h10

/-- The charts of the end cover it. -/
theorem exists_chart {m : ℝ × M} (hm : m.1 ∈ T) :
    ∃ i ∈ range e.index, ∃ x ∈ A.domain i, A.chart i x = m := by
  obtain ⟨j, x, hx, h⟩ := A₃.exists_chart m.2
  exact ⟨_, ⟨j, rfl⟩, timeCons m.1 x, (e.domain_index j).superset ⟨hm, hx⟩,
    (e.chart_index j _ hm x hx).trans (Prod.ext rfl h)⟩

/-- A smooth function of the time. -/
theorem contDiffOn_time (hT : IsOpen T) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ t ∉ T, f =ᶠ[𝓝 t] fun _ => f t) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun x => f (A.chart i x).1) (A.domain i) := by
  intro x hx
  by_cases ht : (A.chart i x).1 ∈ T
  · obtain ⟨j, z, hz, hy⟩ := A₃.exists_chart (A.chart i x).2
    have h1 : A.chart (e.index j) (timeCons (A.chart i x).1 z) = A.chart i x :=
      (e.chart_index j _ ht z hz).trans (Prod.ext rfl hy)
    obtain ⟨V, ψ, hV, hxV, -, -, hm, hψ, hc⟩ :=
      A.exists_lift i _ x hx (timeCons (A.chart i x).1 z) ((e.domain_index j).superset ⟨ht, hz⟩)
        h1.symm
    refine (((hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).comp_contDiffOn
      hψ).congr fun y hy => ?_).contDiffAt (hV.mem_nhds hxV) |>.contDiffWithinAt
    have h1 := (e.domain_index j).subset (hm hy)
    rw [← hc y hy, chart_of_isPiece (e.isPiece hT) h1.1 h1.2]
    rfl
  · refine (contDiffAt_const (c := f (A.chart i x).1)).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    exact (continuous_fst.continuousAt.comp ((A.continuousOn_chart i).continuousAt
      ((A.isOpen_domain i).mem_nhds hx))).eventually (h _ ht)

/-- A one-form which is static on the far part of the end tends to its slices. -/
theorem isExpSmall_of_static {F : FrameOneForm A} {J T' : Set ℝ} (hJ : IsOpen J) (hT' : T' ⊆ J)
    (h : ∀ i, ∀ t ∈ J, ∀ x ∈ A₃.domain i,
      F (e.index i) (timeCons t x) = form B (none, i) (timeCons t x)) :
    IsExpSmall T' fun t => e.oneFormPath F t - ((0 : FrameZeroForm A₃), B) := by
  refine ⟨1, one_pos, fun i C _ hC k => ⟨0, fun t ht x hx => ?_⟩⟩
  have h1 : ∀ᶠ p : ℝ × Coord 3 in 𝓝 (t, x), p.1 ∈ J ∧ p.2 ∈ A₃.domain i :=
    (hJ.prod (A₃.isOpen_domain i)).mem_nhds ⟨hT' ht, hC hx⟩
  have h2 {f : ℝ × Coord 3 → End3} (h : f =ᶠ[𝓝 (t, x)] 0) :
      ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ 0 * Real.exp (-1 * |t|) := by
    rw [(h.iteratedFDeriv ℝ k).self_of_nhds, Pi.zero_def, iteratedFDeriv_fun_zero]
    simp
  have h3 (s : ℝ) (y : Coord 3) := form_apply B (p := (none, i)) (z := timeCons s y) (mem_univ _)
  refine ⟨h2 ?_, fun μ => h2 ?_⟩ <;> filter_upwards [h1] with p hp
  · exact (sub_zero _).trans ((congrFun (h i _ hp.1 _ hp.2) 0).trans (h3 _ _).1)
  · exact sub_eq_zero.2 ((congrFun (h i _ hp.1 _ hp.2) μ.succ).trans ((h3 _ _).2 μ))

end InstantonWeb.ProductEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {g : BifoldMetric A} {π : Perturbation A U w} {g' : BifoldMetric A'} {π' : Perturbation A' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)} (X : CylinderCobordism g π g' π' S₄ U₄ w₄)

/-- **Connections which are static on the ends** exist on each marked bundle which is a product
there. -/
theorem InstantonWeb.CylinderCobordism.exists_isAsymptotic_withForm
    {c : MarkedConnection X.atlas U₄ w₄} {α : MarkedConnection A U w}
    {β : MarkedConnection A' U' w'} (hα : IsMarkedPullBack c α (Iio 0) X.left.index)
    (hβ : IsMarkedPullBack c β (Ioi 1) X.right.index) :
    ∃ B, X.left.IsAsymptotic (c.withForm B) α (Iic (-1)) ∧
      X.right.IsAsymptotic (c.withForm B) β (Ici 2) := by
  let φ (t : ℝ) : ℝ := Real.smoothTransition (-4 * t - 2)
  let ψ (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 6)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ0 {t : ℝ} (ht : -(1 / 2) ≤ t) : φ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ0 {t : ℝ} (ht : t ≤ 3 / 2) : ψ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ1 {t : ℝ} (ht : t ≤ -(3 / 4)) : φ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hψ1 {t : ℝ} (ht : 7 / 4 ≤ t) : ψ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hφ' := X.left.contDiffOn_time isOpen_Iio hφ fun t ht => by
    have h : -(1 / 2) < t := by linarith [notMem_Iio.1 ht]
    filter_upwards [lt_mem_nhds h] with s hs
    rw [hφ0 hs.le, hφ0 h.le]
  have hψ' := X.right.contDiffOn_time isOpen_Ioi hψ fun t ht => by
    have h : t < 3 / 2 := by linarith [notMem_Ioi.1 ht]
    filter_upwards [gt_mem_nhds h] with s hs
    rw [hψ0 hs.le, hψ0 h.le]
  have hφt {m : ℝ × M} (hm : m ∈ tsupport fun m : ℝ × M => φ m.1) : m.1 < 0 := by
    have h : m.1 ≤ -(1 / 2) := closure_minimal (s := Function.support fun m : ℝ × M => φ m.1)
      (t := {m | m.1 ≤ -(1 / 2)}) (fun m hm => le_of_not_ge fun h => hm (hφ0 h))
        (isClosed_le continuous_fst continuous_const) hm
    linarith
  have hψt {m : ℝ × M} (hm : m ∈ tsupport fun m : ℝ × M => ψ m.1) : 1 < m.1 := by
    have h : 3 / 2 ≤ m.1 := closure_minimal (s := Function.support fun m : ℝ × M => ψ m.1)
      (t := {m | 3 / 2 ≤ m.1}) (fun m hm => le_of_not_ge fun h => hm (hψ0 h))
        (isClosed_le continuous_const continuous_fst) hm
    linarith
  obtain ⟨F, hF, hF'⟩ :=
    X.left.exists_isConnectionIn isOpen_Iio nonempty_Iio hα.1 α.isConnection
  obtain ⟨G, hG, hG'⟩ :=
    X.right.exists_isConnectionIn isOpen_Ioi nonempty_Ioi hβ.1 β.isConnection
  obtain ⟨B, hB, h⟩ := exists_isConnection_of_charts (P := c.bundle) (κ := Fin 3)
    (K := ![univ, range X.left.index, range X.right.index]) (B := ![c.form, F, G])
    (ρ := ![fun m => 1 - φ m.1 - ψ m.1, fun m => φ m.1, fun m => ψ m.1]) (fun a => by
      fin_cases a
      exacts [⟨fun _ => c.isConnection.1 _, fun _ => c.isConnection.2.2.1 _,
        fun _ _ h hr hf μ => c.isConnection.2.2.2 _ _ _ _ h _ hr hf μ⟩, hF, hG])
    (fun a i => by
      fin_cases a
      exacts [(contDiffOn_const.sub (hφ' i)).sub (hψ' i), hφ' i, hψ' i])
    (fun m => by simp [Fin.sum_univ_three, add_assoc]) (fun a m hm => by
      fin_cases a
      · exact (X.atlas.exists_chart m).imp fun i h => ⟨mem_univ i, h⟩
      · exact X.left.exists_chart (hφt hm)
      · exact X.right.exists_chart (hψt hm))
  refine ⟨⟨B, hB⟩, ⟨hα.1, hα.2.1, hα.2.2, ?_⟩, ⟨hβ.1, hβ.2.1, hβ.2.2, ?_⟩⟩
  · refine X.left.isExpSmall_of_static (isOpen_Iio (a := -(3 / 4)))
      (Iic_subset_Iio.2 (by norm_num)) fun i t ht x hx => ?_
    have h1 : t < 0 := by linarith [mem_Iio.1 ht]
    refine (h 1 _ ⟨i, rfl⟩ (timeCons t x) ((X.left.domain_index i).superset ⟨h1, hx⟩)
      fun a ha => ?_).trans (congrFun (hF' i) _)
    rw [X.left.chart_index i t h1 x hx]
    fin_cases a
    · simp [hφ1 (le_of_lt ht), hψ0 (show t ≤ 3 / 2 by linarith)]
    · exact (ha rfl).elim
    · exact hψ0 (show t ≤ 3 / 2 by linarith)
  · refine X.right.isExpSmall_of_static (isOpen_Ioi (a := 7 / 4))
      (Ici_subset_Ioi.2 (by norm_num)) fun i t ht x hx => ?_
    have h1 : 1 < t := by linarith [mem_Ioi.1 ht]
    refine (h 2 _ ⟨i, rfl⟩ (timeCons t x) ((X.right.domain_index i).superset ⟨h1, hx⟩)
      fun a ha => ?_).trans (congrFun (hG' i) _)
    rw [X.right.chart_index i t h1 x hx]
    fin_cases a
    · simp [hψ1 (le_of_lt ht), hφ0 (show -(1 / 2) ≤ t by linarith)]
    · exact hφ0 (show -(1 / 2) ≤ t by linarith)
    · exact (ha rfl).elim

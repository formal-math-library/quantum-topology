/-
The covariant derivatives of pairs on the cylinder and the derivatives of paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderShift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupSize

/-!
# Derivatives of paths

A pair on the cylinder over a closed three-manifold is a path of functions and a path of pairs on
the slices.  The covariant derivatives of the pair at a point, up to a given order, and the
derivatives of the paths along the frame of the cylinder bound each other, with constants which do
not depend on the point.

## Main results

* `FurtherProofs.MonopoleKnot.exists_orderSize_field_le_supSize`,
  `FurtherProofs.MonopoleKnot.exists_supSize_field_le_orderSize`: sections and functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_orderSize_pathEquiv_le`,
  `FurtherProofs.MonopoleKnot.SliceDatum.exists_supSize_le_orderSize`: pairs on the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_orderSize_targets_le`: values of the equations.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot hiding cylinderFrame isLocalFrameOn_cylinderFrame

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- A derivative along a word of the frame at a point. -/
theorem enorm_foldr_le_supSize {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ι → (x : M) → TangentSpace I x} {f : M → W} (x : M) {m : ℕ} {l : List ι}
    (hl : l.length ≤ m) : ‖l.foldr (frameDeriv e) f x‖ₑ ≤ supSize e {x} m f := by
  refine (enorm_le_supSize (k := 0) (mem_singleton x)).trans ((supSize_foldr_le 0 l f).trans ?_)
  rw [zero_add]
  exact monotone_nat_of_le_succ (f := fun j => supSize e {x} j f) (fun _ => supSize_le_succ) hl

/-- The norm at a point is bounded by the derivatives along the words of the frame. -/
theorem supSize_singleton_le {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ι → (x : M) → TangentSpace I x} {f : M → W} {x : M} {m : ℕ} {B : ℝ≥0∞}
    (h : ∀ l : List ι, l.length ≤ m → ‖l.foldr (frameDeriv e) f x‖ₑ ≤ B) :
    supSize e {x} m f ≤ (1 + Fintype.card ι) ^ m * B := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero, one_mul]
    exact iSup₂_le fun y hy => by simpa [mem_singleton_iff.1 hy] using h [] le_rfl
  | succ m ih =>
    rw [supSize_succ, pow_succ', mul_assoc, add_mul, one_mul]
    refine add_le_add (ih fun l hl => h l (by omega)) ((Finset.sum_le_sum fun i _ =>
      ih (f := frameDeriv e i f) fun l hl => ?_).trans_eq (by simp))
    simpa using h (l ++ [i]) (by simpa using hl)

variable [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (hT : ∀ k x, T.turn k x = 1) (he : IsLocalFrameOn I E ∞ T.frame univ)
include hT he

/-- If the gauges are the frame, derivatives along them are those along the frame. -/
private theorem foldr_frameDeriv_gaugeFrame {f : M → W} (hf : ContMDiff I 𝓘(ℝ, W) ∞ f)
    (k : T.Index) (l : List (Fin n)) :
    l.foldr (frameDeriv (T.gaugeFrame k)) (fun y : T.piece k => f y) =
      fun y : T.piece k => l.foldr (frameDeriv T.frame) f y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext y
    rw [List.foldr_cons, ih, T.frameDeriv_gaugeFrame k
      ((contMDiff_foldr_frameDeriv he hf l).mdifferentiableAt (by simp))]
    simp [hT, Matrix.one_apply]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {F : MetricBundle T V} {K : Set M}

/-- **Sections given by functions**: on compact sets the covariant derivatives of the section are
bounded by the derivatives of the function along the frame. -/
theorem exists_orderSize_field_le_supSize [FiniteDimensional ℝ W] {Y : M → W →L[ℝ] V}
    (hY : ∀ u : M → W, ContMDiff I 𝓘(ℝ, W) ∞ u → F.IsSmooth fun x => Y x (u x))
    (hK : IsCompact K) (m : ℕ) : ∃ C : ℝ≥0, ∀ u : M → W, ContMDiff I 𝓘(ℝ, W) ∞ u → ∀ x ∈ K,
      F.orderSize m (fun y => Y y (u y)) x ≤ C * supSize T.frame {x} m u := by
  refine hK.induction_on (p := fun s => ∃ C : ℝ≥0, ∀ u : M → W, ContMDiff I 𝓘(ℝ, W) ∞ u → ∀ x ∈ s,
      F.orderSize m (fun y => Y y (u y)) x ≤ C * supSize T.frame {x} m u)
    ⟨0, by simp⟩ (fun s s' hs ⟨C, hC⟩ => ⟨C, fun u hu x hx => hC u hu x (hs hx)⟩)
    (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C + C', fun u hu x hx => ?_⟩) fun x₀ _ => ?_
  · rw [ENNReal.coe_add, add_mul]
    exact hx.elim (fun h => (hC u hu x h).trans le_self_add)
      fun h => (hC' u hu x h).trans le_add_self
  set k := T.index x₀
  have : LocallyCompactSpace (T.piece k) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hx₀⟩ := exists_compact_mem_nhds (⟨x₀, T.mem_source_index x₀⟩ : T.piece k)
  have hΦ : ContMDiff I 𝓘(ℝ, W →L[ℝ] V) ∞ fun x : T.piece k =>
      (F.turn k x).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y x := fun x =>
    contMDiffAt_clm_of_apply fun p => contMDiffAt_subtype_iff.2 <|
      (hY _ (contMDiff_const (c := p)) k).contMDiffAt ((T.isOpen_source k).mem_nhds x.2)
  obtain ⟨D, hD⟩ := exists_enorm_foldr_field_le (T.isLocalFrameOn_gaugeFrame k) hL m hΦ
  obtain ⟨P, hP⟩ := F.exists_orderSize_le_of_read hL m
  refine ⟨Subtype.val '' L, mem_nhdsWithin_of_mem_nhds
    ((T.isOpen_source k).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hx₀), P * D, ?_⟩
  rintro u hu _ ⟨x, hx, rfl⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine hP _ (hY u hu) x hx _ (hD (fun y => u y) (hu.comp contMDiff_subtype_val) x hx _
    fun l hl => ?_)
  rw [foldr_frameDeriv_gaugeFrame hT he hu]
  exact enorm_foldr_le_supSize (x : M) hl

/-- **Functions given by sections**: on compact sets the derivatives of the function along the frame
are bounded by the covariant derivatives of the section. -/
theorem exists_supSize_field_le_orderSize [T2Space M] {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → ContMDiff I 𝓘(ℝ, W) ∞ fun x => Y x (u x))
    (hK : IsCompact K) (m : ℕ) : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      supSize T.frame {x} m (fun y => Y y (u y)) ≤ C * F.orderSize m u x := by
  refine hK.induction_on (p := fun s => ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ s,
      supSize T.frame {x} m (fun y => Y y (u y)) ≤ C * F.orderSize m u x)
    ⟨0, by simp⟩ (fun s s' hs ⟨C, hC⟩ => ⟨C, fun u hu x hx => hC u hu x (hs hx)⟩)
    (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C + C', fun u hu x hx => ?_⟩) fun x₀ _ => ?_
  · rw [ENNReal.coe_add, add_mul]
    exact hx.elim (fun h => (hC u hu x h).trans le_self_add)
      fun h => (hC' u hu x h).trans le_add_self
  set k := T.index x₀
  have : LocallyCompactSpace (T.piece k) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hx₀⟩ := exists_compact_mem_nhds (⟨x₀, T.mem_source_index x₀⟩ : T.piece k)
  have hΦ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x : T.piece k =>
      Y x ∘L (F.turn k x).symm.toContinuousLinearEquiv.toContinuousLinearMap := fun x => by
    refine contMDiffAt_clm_of_apply fun p => ?_
    obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq x.2 p
    refine (contMDiffAt_subtype_iff.2 ((hY u hu) x)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
    rw [← hy]
    simp [MetricBundle.read]
  obtain ⟨D, hD⟩ := exists_enorm_foldr_field_le (T.isLocalFrameOn_gaugeFrame k) hL m hΦ
  obtain ⟨P, hP⟩ := F.exists_enorm_foldr_read_le hL m
  refine ⟨Subtype.val '' L, mem_nhdsWithin_of_mem_nhds
    ((T.isOpen_source k).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hx₀),
      (1 + n) ^ m * (D * P), ?_⟩
  rintro u hu _ ⟨x, hx, rfl⟩
  have h1 := hD (fun y => F.read k u y) (fun y => contMDiffAt_subtype_iff.2
    ((hu k).contMDiffAt ((T.isOpen_source k).mem_nhds y.2))) x hx _ (hP u hu x hx)
  have h2 : (fun y : T.piece k => (Y y ∘L
      (F.turn k y).symm.toContinuousLinearEquiv.toContinuousLinearMap) (F.read k u y)) =
        fun y : T.piece k => Y y (u y) := funext fun y => by simp [MetricBundle.read]
  rw [h2] at h1
  refine (supSize_singleton_le (B := D * (P * F.orderSize m u x)) fun l hl => ?_).trans_eq ?_
  · exact (congrArg (‖·‖ₑ) (congrFun (foldr_frameDeriv_gaugeFrame hT he (hY u hu) k l)
      x)).symm.trans_le (h1 l hl)
  · push_cast
    rw [Fintype.card_fin]
    ring

end Frame

namespace SliceDatum

variable (D : SliceDatum)

/-- The values of a path at a point are those of the pair on the cylinder. -/
private def valueEquiv (p : ℝ × D.Slice) : (ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ≃L[ℝ] PairSpace :=
  let h := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero p.2
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => D.pathEquiv (fun _ _ => w.1, fun _ => (fun _ => w.2.1, fun _ => w.2.2)) p
      map_add' := fun w w' => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i =>
        Fin.cases rfl (fun i => add_div _ _ _) i) (add_mul _ _ _))
      map_smul' := fun c w => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i =>
        Fin.cases rfl (fun i => mul_div_assoc _ _ _) i) (smul_mul_assoc c _ _))
      invFun := fun v => (v.fst 0, (fun i => 2 * v.fst i.succ), v.snd * star (h.choose : ℍ[ℝ]))
      left_inv := fun w => by
        refine Prod.ext rfl (Prod.ext (funext fun i => mul_div_cancel₀ _ two_ne_zero) ?_)
        refine (congrArg (· * star (h.choose : ℍ[ℝ])) (h.choose_spec.2 fun _ => w.2.2)).trans ?_
        rw [mul_assoc, Unitary.mul_star_self_of_mem h.choose.2, mul_one]
      right_inv := fun v => by
        refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
        · exact Fin.cases rfl (fun i => mul_div_cancel_left₀ _ two_ne_zero) i
        · refine (h.choose_spec.2 fun _ => v.snd * star (h.choose : ℍ[ℝ])).trans ?_
          rw [mul_assoc, Unitary.star_mul_self_of_mem h.choose.2, mul_one]
          rfl }

/-- The values do not depend on the time. -/
private theorem valueEquiv_apply (w : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice))
    (s t : ℝ) (y : D.Slice) :
    D.valueEquiv (s, y) (w.1 t y, (w.2 t).1 y, (w.2 t).2 y) = D.pathEquiv w (t, y) :=
  rfl

/-- The gauges of the cylinder are the frame. -/
private theorem turn_cylinder (k : D.metric.cylinder.Index) (p : ℝ × D.Slice) :
    D.metric.cylinder.turn k p = 1 := by
  refine (congrArg cylinderTurn
    (sliceCover_turn D.isLocalFrameOn D.contMDiff_field D.field_ne_zero k p.2)).trans ?_
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · simp [Matrix.one_apply]

/-- The pairs on the cylinder are the same at all times. -/
theorem isIdentification_pairs (a : ℝ) :
    D.spinc.pairs.IsIdentification D.spinc.pairs (translate D.Slice a) :=
  (D.metric.isIdentification_translate a).trivial.forms.prod
    ((sliceSpinors D.isLocalFrameOn D.contMDiff_field
      D.field_ne_zero).toMetricBundle.isIdentification_translate a)

variable {D} in
/-- Shifts of the time in the norm at a point. -/
private theorem supSize_comp_add {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × D.Slice → W} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ f) (m : ℕ) (s : ℝ)
    (p : ℝ × D.Slice) : supSize (cylinderFrame D.frame) {p} m (fun q => f (q.1 + s, q.2)) =
      supSize (cylinderFrame D.frame) {(p.1 + s, p.2)} m f := by
  induction m generalizing f with
  | zero => simp [supSize]
  | succ m ih =>
    rw [supSize_succ, supSize_succ, ih hf]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (isLocalFrameOn_cylinderFrame D.isLocalFrameOn) i) hf)]
    exact congrArg _ (funext fun q => frameDeriv_comp_add s hf i q)

variable {D} {w : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice)}

/-- Smooth functions give smooth pairs. -/
private theorem isSmooth_valueEquiv {u : ℝ × D.Slice → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} :
    D.spinc.pairs.IsSmooth (fun p => D.valueEquiv p (u p)) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞ u :=
  isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (c := fun t y => (u (t, y)).1)
    (z := fun t => (fun y => (u (t, y)).2.1, fun y => (u (t, y)).2.2))

/-- **Smooth pairs on the cylinder** are smooth paths. -/
theorem isSmooth_pathEquiv : D.spinc.pairs.IsSmooth (D.pathEquiv w) ↔
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2) :=
  isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (c := w.1) (z := w.2)

/-- Smooth values of the equations on the cylinder are smooth pairs. -/
theorem isSmooth_targets {v : ℝ × D.Slice → PairSpace} :
    D.spinc.targets.IsSmooth v ↔ D.spinc.pairs.IsSmooth v := by
  refine forall_congr' fun k => iff_of_eq (congrArg (fun f => ContMDiffOn _ _ ∞ f _) ?_)
  funext p
  have h1 := forms_turn_cylinder D.isLocalFrameOn D.contMDiff_field D.field_ne_zero k p (v p).fst
  have h2 : PropertyP.valueTurn (D.metric.cylinder.turn k p) = 1 := by
    rw [turn_cylinder, valueTurn_eq_sum (one_mem _)]
    simp [Matrix.one_apply, symbolMatrix]
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => Eq.trans ?_
    (congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i) h1).symm) rfl)
  refine ((MetricBundle.trivial D.metric.cylinder ℝ).values_turn_apply k p (v p).fst i).trans ?_
  rw [h2]
  simp [Matrix.one_apply]

/-- Sizes at a point after a shift of the time. -/
theorem orderSize_comp_add {v : ℝ × D.Slice → PairSpace} (hv : D.spinc.pairs.IsSmooth v)
    (m : ℕ) (s : ℝ) (p : ℝ × D.Slice) :
    D.spinc.pairs.orderSize m (fun q => v (q.1 + s, q.2)) p =
      D.spinc.pairs.orderSize m v (p.1 + s, p.2) :=
  (D.isIdentification_pairs s).orderSize_comp m (mem_univ p) (hv.isSmoothAt _)

variable (D)

private theorem isCompact_slice : IsCompact ({0} ×ˢ univ : Set (ℝ × D.Slice)) :=
  isCompact_singleton.prod isCompact_univ

/-- Covariant derivatives in a bundle which is the same at all times. -/
private theorem exists_orderSize_le {F : MetricBundle D.metric.cylinder PairSpace}
    (hF : ∀ a, F.IsIdentification F (translate D.Slice a))
    (hs : ∀ v, D.spinc.pairs.IsSmooth v → F.IsSmooth v) (m : ℕ) : ∃ C : ℝ≥0,
    ∀ w : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        (fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2)) → ∀ p,
        F.orderSize m (D.pathEquiv w) p ≤ C * supSize (cylinderFrame D.frame) {p} m
          fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2) := by
  obtain ⟨C, hC⟩ := exists_orderSize_field_le_supSize (F := F) D.turn_cylinder
    (isLocalFrameOn_cylinderFrame D.isLocalFrameOn)
    (Y := fun p => (D.valueEquiv p).toContinuousLinearMap)
    (fun u hu => hs _ (isSmooth_valueEquiv.2 hu)) D.isCompact_slice m
  refine ⟨C, fun w hw p => ?_⟩
  have hv := isSmooth_pathEquiv.2 hw
  have h1 := hC _ (contMDiff_comp_add p.1 hw) (0, p.2) (mk_mem_prod rfl (mem_univ _))
  have h2 := (hF p.1).orderSize_comp m (x := (0, p.2)) (mem_univ _) ((hs _ hv).isSmoothAt _)
  have h3 := supSize_comp_add hw m p.1 (0, p.2)
  have h4 : (fun q : ℝ × D.Slice => (D.valueEquiv q).toContinuousLinearMap
      (w.1 (q.1 + p.1) q.2, (w.2 (q.1 + p.1)).1 q.2, (w.2 (q.1 + p.1)).2 q.2)) =
        D.pathEquiv w ∘ translate D.Slice p.1 :=
    funext fun q => D.valueEquiv_apply w q.1 (q.1 + p.1) q.2
  have h5 : translate D.Slice p.1 (0, p.2) = p := Prod.ext (zero_add p.1) rfl
  rw [zero_add] at h3
  rw [h4, h2, h5] at h1
  exact h1.trans_eq (congrArg ((C : ℝ≥0∞) * ·) h3)

/-- **Covariant derivatives of pairs on the cylinder** are bounded by the derivatives of the
paths. -/
theorem exists_orderSize_pathEquiv_le (m : ℕ) : ∃ C : ℝ≥0,
    ∀ w : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        (fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2)) → ∀ p,
        D.spinc.pairs.orderSize m (D.pathEquiv w) p ≤ C * supSize (cylinderFrame D.frame) {p} m
          fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2) :=
  D.exists_orderSize_le D.isIdentification_pairs (fun _ hv => hv) m

/-- **Covariant derivatives of values of the equations on the cylinder** are bounded by the
derivatives of the paths. -/
theorem exists_orderSize_targets_le (m : ℕ) : ∃ C : ℝ≥0,
    ∀ w : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        (fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2)) → ∀ p,
        D.spinc.targets.orderSize m (D.pathEquiv w) p ≤ C * supSize (cylinderFrame D.frame) {p} m
          fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2) :=
  D.exists_orderSize_le (fun a => (D.metric.isIdentification_translate a).trivial.values.prod
    ((sliceSpinors D.isLocalFrameOn D.contMDiff_field
      D.field_ne_zero).toMetricBundle.isIdentification_translate a))
    (fun _ hv => isSmooth_targets.2 hv) m

/-- **Derivatives of paths** are bounded by the covariant derivatives of the pair on the
cylinder. -/
theorem exists_supSize_le_orderSize (m : ℕ) : ∃ C : ℝ≥0,
    ∀ w : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        (fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2)) → ∀ p,
        supSize (cylinderFrame D.frame) {p} m
          (fun p : ℝ × D.Slice => (w.1 p.1 p.2, (w.2 p.1).1 p.2, (w.2 p.1).2 p.2)) ≤
            C * D.spinc.pairs.orderSize m (D.pathEquiv w) p := by
  obtain ⟨C, hC⟩ := exists_supSize_field_le_orderSize (F := D.spinc.pairs) D.turn_cylinder
    (isLocalFrameOn_cylinderFrame D.isLocalFrameOn)
    (Y := fun p => (D.valueEquiv p).symm.toContinuousLinearMap)
    (fun u hu => isSmooth_valueEquiv.1 (by simpa using hu)) D.isCompact_slice m
  refine ⟨C, fun w hw p => ?_⟩
  have hv := isSmooth_pathEquiv.2 hw
  have h1 := hC _ (isSmooth_valueEquiv.2 (contMDiff_comp_add p.1 hw)) (0, p.2)
    (mk_mem_prod rfl (mem_univ _))
  have h2 := orderSize_comp_add hv m p.1 (0, p.2)
  have h3 := supSize_comp_add hw m p.1 (0, p.2)
  have h4 : (fun q : ℝ × D.Slice => D.valueEquiv q
      (w.1 (q.1 + p.1) q.2, (w.2 (q.1 + p.1)).1 q.2, (w.2 (q.1 + p.1)).2 q.2)) =
        fun q => D.pathEquiv w (q.1 + p.1, q.2) :=
    funext fun q => D.valueEquiv_apply w q.1 (q.1 + p.1) q.2
  rw [zero_add] at h2 h3
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1
  rw [h4, h2] at h1
  exact h3.symm.trans_le h1

end SliceDatum

end FurtherProofs.MonopoleKnot

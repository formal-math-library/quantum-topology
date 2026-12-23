/-
Pairs on a neck as functions on the cylinder, and their limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FrameLimits

/-!
# Limits on necks

On a neck of a four-manifold a pair of a one-form and a spinor is a path of pairs on the slice with
a time component.  It is a function on the cylinder, and pairs converge with all derivatives if and
only if the functions do.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.tendstoSmoothlyAt_comp_iff`:
  identifications.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.tendstoSmoothlyAt_iff`: the comparison.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.tendsto_supSize_slabField`: convergence on slabs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_tendstoSmoothlyAt`: Cauchy sequences.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold Filter SmoothConvergence

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.MetricBundle

variable {α : Type*} {l : Filter α} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {j : OpenPartialHomeomorph N M} {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : MetricBundle T V} {F' : MetricBundle T' V}
  {u : α → M → V} {v : M → V} {x : N}

private theorem tendstoSmoothlyAt_of_comp (h : F'.IsIdentification F j) (hx : x ∈ j.source)
    (hu : F'.TendstoSmoothlyAt l (fun a => u a ∘ j) (v ∘ j) x) :
    F.TendstoSmoothlyAt l u v (j x) := by
  set k := T.index (j x)
  set k' := T'.index x
  have hO : IsOpen (j.source ∩ j ⁻¹' T.source k ∩ T'.source k') :=
    (j.isOpen_inter_preimage (T.isOpen_source k)).inter (T'.isOpen_source k')
  have h1 : TendstoNearM I' l (fun _ => F'.transition F j k k') (F'.transition F j k k') x :=
    tendstoNearM_const hO ⟨⟨hx, T.mem_source_index _⟩, T'.mem_source_index x⟩ fun y hy =>
      (h.contMDiffAt_transition hy.1.1 hy.1.2 hy.2).contMDiffWithinAt
  have h2 := h1.comp₂ hu (Φ := fun A p => A p) isBoundedBilinearMap_apply.contDiff
  have h3 (f : M → V) : EqOn (F.read k f) ((fun y => F'.transition F j k k' y
      (F'.read k' (f ∘ j) y)) ∘ j.symm) j.target := fun y hy =>
    (congrArg (F.read k f) (j.right_inv hy).symm).trans (transition_read f k k' (j.symm y)).symm
  exact (TendstoNearM.comp_right j.open_target (j.map_source hx) h.contMDiffOn_symm
    (by rwa [j.left_inv hx])).congr (j.open_target.mem_nhds (j.map_source hx))
      (Eventually.of_forall fun a => h3 (u a)) (h3 v)

/-- **Identifications** carry convergent sections to convergent sections. -/
theorem IsIdentification.tendstoSmoothlyAt_comp_iff (h : F'.IsIdentification F j)
    (hx : x ∈ j.source) : F'.TendstoSmoothlyAt l (fun a => u a ∘ j) (v ∘ j) x ↔
      F.TendstoSmoothlyAt l u v (j x) := by
  refine ⟨tendstoSmoothlyAt_of_comp h hx, fun hu => ?_⟩
  have h1 := tendstoSmoothlyAt_of_comp (l := l) (u := fun a => u a ∘ j) (v := v ∘ j) h.symm
    (j.map_source hx) (hu.congr (j.open_target.mem_nhds (j.map_source hx))
      (Eventually.of_forall fun a y hy => congrArg (u a) (j.right_inv hy))
      fun y hy => congrArg v (j.right_inv hy))
  rwa [j.left_inv hx] at h1

end InstantonKnot.MetricBundle

namespace MonopoleKnot

open InstantonKnot

section Path

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

/-- The form of a pair times `s` and its spinor times `r`. -/
private def rescale (s : ℝ) (w : PairSpace) (r : ℍ[ℝ]) : PairSpace :=
  WithLp.toLp 2 (s • w.fst, w.snd * r)

private theorem contDiff_rescale (s : ℝ) :
    ContDiff ℝ ∞ fun p : PairSpace × ℍ[ℝ] => rescale s p.1 p.2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).symm.contDiff.comp
    ((((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp contDiff_fst).const_smul
      s).prodMk (((WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp
        contDiff_fst).mul contDiff_snd))

/-- In a gauge a pair on the cylinder is the function of its path, up to a constant factor of the
form and a unit quaternion. -/
private theorem exists_read_toPath (p : ℝ × Y) :
    ∃ (b : Bool) (R : ℝ × Y → ℍ[ℝ]), p ∈ (sliceCover he hu h0).toMetricFrame.cylinder.source b ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ R
        ((sliceCover he hu h0).toMetricFrame.cylinder.source b) ∧ (∀ q, R q * star (R q) = 1) ∧
      ∀ c z, ∀ q ∈ (sliceCover he hu h0).toMetricFrame.cylinder.source b,
        (cylinderSpinors he hu h0).pairs.read b (toPath he hu h0 c z) q =
          rescale 2⁻¹ (slabField (fun t y => 2 * c t y) z q) (R q) := by
  obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).exists_mem_source p.2
  set F := (sliceSpinors he hu h0).toMetricBundle
  set s := toSpinor he hu h0 1
  have hs : F.IsSmooth s := (isSmooth_toSpinor he hu h0).2 contMDiff_const
  refine ⟨b, fun q => F.read b s q.2, hb, (hs b).comp contMDiff_snd.contMDiffOn fun _ hq => hq,
    fun q => ?_, fun c z q hq => ?_⟩
  · have h : ‖F.read b s q.2‖ = 1 := ((F.turn b q.2).norm_map _).trans
      ((norm_toSpinor he hu h0).trans norm_one)
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h, mul_one,
      Quaternion.coe_one]
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · refine (forms_turn_cylinder he hu h0 b q _).trans (PiLp.ext fun i => ?_)
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (inv_mul_cancel_left₀ two_ne_zero _).symm
      · exact (inv_mul_eq_div _ _).symm
    · obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 q.2
      obtain ⟨w, hw⟩ := exists_sliceSpinors_turn_eq he hu h0 hq
      have h : s q.2 = r := (hr 1).trans (one_mul _)
      refine (hw _).trans (Eq.trans ?_ (congrArg ((z q.1).2 q.2 * ·) (hw (s q.2))).symm)
      show phase w (toSpinor he hu h0 (z q.1).2 q.2) = _
      rw [hr, h, phase_apply, phase_apply, mul_assoc]

/-- **Pairs on the cylinder** converge if and only if the functions of their paths do. -/
theorem tendstoSmoothlyAt_toPath_iff {α : Type*} {l : Filter α} {c : α → ℝ → Y → ℝ}
    {z : α → ℝ → MonopoleFloer.Field Y} {c₀ : ℝ → Y → ℝ} {z₀ : ℝ → MonopoleFloer.Field Y}
    {p : ℝ × Y} : (cylinderSpinors he hu h0).pairs.TendstoSmoothlyAt l
        (fun a => toPath he hu h0 (c a) (z a)) (toPath he hu h0 c₀ z₀) p ↔
      TendstoNearM (𝓘(ℝ, ℝ).prod (𝓡 3)) l (fun a => slabField (fun t y => 2 * c a t y) (z a))
        (slabField (fun t y => 2 * c₀ t y) z₀) p := by
  obtain ⟨b, R, hb, hR, hR1, h⟩ := exists_read_toPath he hu h0 p
  have hO := (sliceCover he hu h0).toMetricFrame.cylinder.isOpen_source b
  have hR' : TendstoNearM (𝓘(ℝ, ℝ).prod (𝓡 3)) l (fun _ => R) R p := tendstoNearM_const hO hb hR
  have hS : TendstoNearM (𝓘(ℝ, ℝ).prod (𝓡 3)) l (fun _ q => star (R q)) (fun q => star (R q)) p :=
    hR'.comp isOpen_univ SeibergWitten.starQuaternionCLM.contDiff.contDiffOn (mem_univ _)
  rw [MetricBundle.tendstoSmoothlyAt_iff hb]
  have h' (c z) (q : ℝ × Y) (hq : q ∈ (sliceCover he hu h0).toMetricFrame.cylinder.source b) :
      slabField (fun t y => 2 * c t y) z q =
        rescale 2 ((cylinderSpinors he hu h0).pairs.read b (toPath he hu h0 c z) q)
          (star (R q)) := by
    rw [h _ _ q hq]
    refine WithLp.ofLp_injective 2 (Prod.ext (smul_inv_smul₀ two_ne_zero _).symm ?_)
    exact ((mul_assoc _ _ _).trans ((congrArg _ (hR1 q)).trans (mul_one _))).symm
  exact ⟨fun hz => (hz.comp₂ hS (contDiff_rescale 2)).congr (hO.mem_nhds hb)
    (Eventually.of_forall fun a q hq => h' _ _ q hq) fun q hq => h' _ _ q hq,
    fun hz => (hz.comp₂ hR' (contDiff_rescale 2⁻¹)).congr (hO.mem_nhds hb)
      (Eventually.of_forall fun a q hq => h _ _ q hq) fun q hq => h _ _ q hq⟩

end Path

namespace SpincBundle.Neck

variable {α : Type*} {l : Filter α} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck) {a b t : ℝ} {v : M → PairSpace}

private theorem tendstoSmoothlyAt_iff_of_eventuallyEq {u : α → M → PairSpace} (ht : t ∈ N.times)
    (y : N.datum.Slice) {c : ℝ → N.datum.Slice → ℝ} {z : ℝ → MonopoleFloer.Field N.datum.Slice}
    (hv : v ∘ N.map =ᶠ[𝓝 (t, y)] toPath N.datum.isLocalFrameOn N.datum.contMDiff_field
      N.datum.field_ne_zero c z) :
    S.pairs.TendstoSmoothlyAt l u v (N.map (t, y)) ↔ TendstoNearM (𝓘(ℝ, ℝ).prod (𝓡 3)) l
      (fun a => slabField (fun t y => 2 * N.time (u a) t y) (N.slice (u a)))
      (slabField (fun t y => 2 * c t y) z) (t, y) := by
  have hp := (N.isIdentification_plus.toIsIdentification.trivial (V := ℝ)).forms.prod
    N.isIdentification_plus
  have h (v : M → PairSpace) : toPath N.datum.isLocalFrameOn N.datum.contMDiff_field
      N.datum.field_ne_zero (N.time v) (N.slice v) = v ∘ N.map := funext (N.toPath_time_slice v)
  rw [← hp.tendstoSmoothlyAt_comp_iff (N.source_map ▸ ⟨ht, trivial⟩),
    ← tendstoSmoothlyAt_toPath_iff N.datum.isLocalFrameOn N.datum.contMDiff_field
      N.datum.field_ne_zero]
  simp only [h]
  exact ⟨fun hu => hu.congr hv (Eventually.of_forall fun _ _ _ => rfl) fun _ hq => hq.symm,
    fun hu => hu.congr hv (Eventually.of_forall fun _ _ _ => rfl) fun _ hq => hq⟩

/-- **Convergence on necks**: pairs converge near a point if and only if the functions of their
paths do. -/
theorem tendstoSmoothlyAt_iff {u : α → M → PairSpace} (ht : t ∈ N.times) (y : N.datum.Slice) :
    S.pairs.TendstoSmoothlyAt l u v (N.map (t, y)) ↔ TendstoNearM (𝓘(ℝ, ℝ).prod (𝓡 3)) l
      (fun a => slabField (fun t y => 2 * N.time (u a) t y) (N.slice (u a)))
      (slabField (fun t y => 2 * N.time v t y) (N.slice v)) (t, y) :=
  N.tendstoSmoothlyAt_iff_of_eventuallyEq ht y
    (Eventually.of_forall fun p => (N.toPath_time_slice v p).symm)

variable {N}

/-- **Pairs which converge on a slab** of a neck converge as functions on the cylinder. -/
theorem tendsto_supSize_slabField (hN : Icc a b ⊆ N.times) {u : ℕ → M → PairSpace}
    (h : ∀ t ∈ Icc a b, ∀ y, S.pairs.TendstoSmoothlyAt atTop u v (N.map (t, y))) (k : ℕ) :
    Tendsto (fun n => supSize (InstantonFloer.cylinderFrame N.datum.frame) (Icc a b ×ˢ univ) k
      (slabField (fun t y => 2 * N.time (u n) t y) (N.slice (u n)) -
        slabField (fun t y => 2 * N.time v t y) (N.slice v))) atTop (𝓝 0) :=
  isSupClose_of_tendstoNearM (InstantonFloer.isLocalFrameOn_cylinderFrame N.datum.isLocalFrameOn)
    (isCompact_Icc.prod isCompact_univ) (fun p hp => (N.tendstoSmoothlyAt_iff (hN hp.1) p.2).1
      (h p.1 hp.1 p.2)) k

/-- **Pairs whose functions are a Cauchy sequence** on the compact subsets of a slab converge
there. -/
theorem exists_tendstoSmoothlyAt (hN : Ioo a b ⊆ N.times) {u : ℕ → M → PairSpace}
    (hu : ∀ n, ∀ t ∈ Ioo a b, ∀ y, S.pairs.IsSmoothAt (u n) (N.map (t, y)))
    (h : ∀ k, ∀ K ⊆ Ioo a b ×ˢ univ, IsCompact K → Tendsto (fun p : ℕ × ℕ =>
      sobolevSize (InstantonFloer.cylinderFrame N.datum.frame) K k
        (slabField (fun t y => 2 * N.time (u p.1) t y) (N.slice (u p.1)) -
          slabField (fun t y => 2 * N.time (u p.2) t y) (N.slice (u p.2)))) atTop (𝓝 0)) :
    ∃ v, ∀ t ∈ Ioo a b, ∀ y, S.pairs.TendstoSmoothlyAt atTop u v (N.map (t, y)) := by
  have hO : IsOpen (Ioo a b ×ˢ (univ : Set N.datum.Slice)) := isOpen_Ioo.prod isOpen_univ
  have hs : Ioo a b ×ˢ univ ⊆ N.map.source := N.source_map ▸ prod_mono hN subset_rfl
  obtain ⟨g, hg⟩ := exists_tendstoNearM
    (f := fun n => slabField (fun t y => 2 * N.time (u n) t y) (N.slice (u n)))
    (InstantonFloer.isLocalFrameOn_cylinderFrame N.datum.isLocalFrameOn) hO (fun n p hp => by
      have h1 : S.pairs.TendstoSmoothlyAt (atTop : Filter ℕ) (fun _ => u n) (u n) (N.map p) := by
        refine tendstoNearM_const ((N.map.isOpen_image_of_subset_source hO hs).inter
          (T.isOpen_source (T.index (N.map p)))) ⟨mem_image_of_mem _ hp, T.mem_source_index _⟩ ?_
        rintro _ ⟨⟨q, hq, rfl⟩, hq'⟩
        exact ((MetricBundle.isSmoothAt_iff hq').1 (hu n q.1 hq.1 q.2)).contMDiffWithinAt
      obtain ⟨O, hO, hpO, -, h2⟩ :=
        ((N.tendstoSmoothlyAt_iff (hN hp.1) p.2).1 h1).exists_contMDiffOn
      exact h2.contMDiffAt (hO.mem_nhds hpO)) h
  set c : ℝ → N.datum.Slice → ℝ := fun t y => (g (t, y)).fst 0 / 2
  set z : ℝ → MonopoleFloer.Field N.datum.Slice :=
    fun t => (fun y i => (g (t, y)).fst i.succ, fun y => (g (t, y)).snd)
  have hcz : slabField (fun t y => 2 * c t y) z = g := funext fun p =>
    WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i =>
      Fin.cases (mul_div_cancel₀ _ two_ne_zero) (fun _ => rfl) i) rfl)
  refine ⟨toPath N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero c z ∘
    N.map.symm, fun t ht y => (N.tendstoSmoothlyAt_iff_of_eventuallyEq (hN ht) y ?_).2
      (hcz ▸ hg (t, y) ⟨ht, trivial⟩)⟩
  filter_upwards [hO.mem_nhds ⟨ht, trivial⟩] with p hp
  exact congrArg _ (N.map.left_inv (hs hp))

end SpincBundle.Neck

end MonopoleKnot

end FurtherProofs

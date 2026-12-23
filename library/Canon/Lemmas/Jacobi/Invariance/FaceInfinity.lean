/-
The faces of the compactified configurations at infinity.
-/
import Canon.Lemmas.Jacobi.Invariance.EdgeChart
import Canon.Lemmas.Jacobi.Invariance.FaceConverse
import Canon.Lemmas.Jacobi.Invariance.PairForm

/-!
# Faces at infinity

Where a wall of the compactified configurations has vertices at infinity, the maps of space do not
move these vertices, and the directions of their edges depend on fewer coordinates than they have
half-edges, those of the screen at infinity up to scale.  So the form with the parameter in the
place of the vanishing coordinate vanishes.

## Main definitions

* `Jacobi.Invariance.invertedChord`: the screen at infinity in blow-up coordinates.

## Main results

* `Jacobi.Invariance.EdgeChart.flux_eq_zero_of_pole`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter NormedSpace
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)
open Compactification (Ambient BlowupSpace pole spatial spread clusterSet mem_clusterSet)

variable {Γ : CurveFamily} {u₀ : ℝ} {t s : ℕ} {B : Finset (Option (Fin t ⊕ Fin s))}
  {z : BlowupSpace t s}

/-- The chord from the pole of a vertex among the directions of a set, inverted at the pole. -/
def invertedChord (B : Finset (Option (Fin t ⊕ Fin s))) (z : BlowupSpace t s)
    (v : Fin t ⊕ Fin s) : Ambient :=
  (‖z.2 B (some v) - z.2 B none‖ ^ 2)⁻¹ • (z.2 B (some v) - z.2 B none)

theorem continuousAt_invertedChord {v : Fin t ⊕ Fin s} (h : z.2 B (some v) ≠ z.2 B none) :
    ContinuousAt (fun z : BlowupSpace t s => invertedChord B z v) z := by
  have hd : ∀ i, Continuous fun z : BlowupSpace t s => z.2 B i := fun i =>
    (continuous_apply i).comp ((continuous_apply B).comp continuous_snd)
  exact ((((hd _).sub (hd _)).continuousAt.norm.pow 2).inv₀
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h)))).smul ((hd _).sub (hd _)).continuousAt

theorem continuous_spread (B : Finset (Option (Fin t ⊕ Fin s))) :
    Continuous fun z : BlowupSpace t s => spread B z.1 :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    ((Compactification.contDiff_centred B i).continuous.comp continuous_fst).norm.pow 2)

theorem spread_eq_zero (h : ∀ i ∈ B, ∀ j ∈ B, z.1 i = z.1 j) : spread B z.1 = 0 := by
  refine Real.sqrt_eq_zero'.2 (le_of_eq (Finset.sum_eq_zero fun i hi => ?_))
  rw [Compactification.centred_eq_sum_sub ⟨i, hi⟩,
    Finset.sum_eq_zero fun l hl => sub_eq_zero.2 (h i hi l hl), smul_zero]
  simp

/-- At a configuration the inverted chord is its place up to the scale. -/
theorem invertedChord_blow (hB : none ∈ B) {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition (Γ.curve u₀) c)) {v : Fin t ⊕ Fin s}
    (hv : some v ∈ B) :
    0 < spread B (blow Γ u₀ c).1 ∧
      spatial (invertedChord B (blow Γ u₀ c) v) =
        (spread B (blow Γ u₀ c).1 / 2) • Diagram.knotPosition (Γ.curve u₀) c v ∧
      invertedChord B (blow Γ u₀ c) v 3 = -(spread B (blow Γ u₀ c).1 / 2) := by
  obtain ⟨-, hinj, hz2⟩ := isBlowupPoint_blow hc
  set σ := spread B (blow Γ u₀ c).1
  have hσ : 0 < σ := Compactification.spread_pos ⟨_, hv, _, hB, hinj.ne (by simp)⟩
  set x := Diagram.knotPosition (Γ.curve u₀) c v
  set a : Ambient := (Knot.stereoInv x : Ambient) - pole
  have ha : a ≠ 0 := sub_ne_zero.2 (Knot.stereoInv_ne_pole x)
  have hδ : (blow Γ u₀ c).2 B (some v) - (blow Γ u₀ c).2 B none = σ⁻¹ • a := by
    rw [hz2, Compactification.direction_sub hv hB]
    rfl
  have hι : invertedChord B (blow Γ u₀ c) v = σ • ((‖a‖ ^ 2)⁻¹ • a) := by
    rw [invertedChord, hδ, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), smul_smul,
      smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.2 ha]
  obtain ⟨h1, h2⟩ := Compactification.inverted_stereoInv x
  refine ⟨hσ, ?_, ?_⟩
  · rw [hι, map_smul, h1, smul_smul]
    ring_nf
  · rw [hι, PiLp.smul_apply, h2, smul_eq_mul]
    ring

/-- Functions continuous near a limit that agree at the configurations near it agree there. -/
theorem eq_of_eventually_eq_blow {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : BlowupSpace t s → E} (hz : z ∈ compactified Γ u₀ t s) (hf : ContinuousAt f z)
    (hg : ContinuousAt g z)
    (h : ∀ᶠ w in 𝓝 z, ∀ c, Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) →
      blow Γ u₀ c = w → f w = g w) : f z = g z := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hz
  refine tendsto_nhds_unique_of_eventuallyEq
    (l := 𝓝[blow Γ u₀ '' knotTupleDomain (Γ.curve u₀)] z)
    (hf.mono_left nhdsWithin_le_nhds) (hg.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw ⟨c, hc, he⟩
  exact hw c hc.2 he

/-- The screen at infinity lies in the tangent space at the pole. -/
theorem apply_three_eq_zero (hz : z ∈ compactified Γ u₀ t s) (hB : none ∈ B)
    (hne : ∀ v, some v ∈ B → z.2 B (some v) ≠ z.2 B none)
    (hplace : ∀ i ∈ B, ∀ j ∈ B, z.1 i = z.1 j) (h2 : 2 ≤ B.card) :
    ∀ i ∈ B, z.2 B i 3 = 0 := by
  have hsame : ∀ i ∈ B, z.2 B i 3 = z.2 B none 3 := by
    rintro (_ | v) hv
    · rfl
    have h3 : invertedChord B z v 3 = -(spread B z.1 / 2) :=
      eq_of_eventually_eq_blow (f := fun w => invertedChord B w v 3)
        (g := fun w => -(spread B w.1 / 2)) hz
        ((EuclideanSpace.proj (3 : Fin 4)).continuous.continuousAt.comp
          (continuousAt_invertedChord (hne v hv)))
        (((continuous_spread B).div_const 2).neg.continuousAt)
        (Eventually.of_forall fun w c hc he => he ▸ (invertedChord_blow hB hc hv).2.2)
    rw [spread_eq_zero hplace, zero_div, neg_zero, invertedChord, PiLp.smul_apply, smul_eq_mul,
      mul_eq_zero, inv_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at h3
    exact sub_eq_zero.1 (by simpa using h3.resolve_left (hne v hv))
  obtain ⟨-, -, hnorm, -⟩ :=
    Compactification.closure_facts (Γ.contDiff_curve u₀) (Γ.periodic u₀) hz
  have hsum := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) (hnorm B h2).1
  simp only [map_sum, map_zero, PiLp.proj_apply, Finset.sum_congr rfl hsame, Finset.sum_const,
    nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at hsum
  intro i hi
  rw [hsame i hi, hsum.resolve_left (by omega)]

/-- Subtraction of points of the tangent space at the pole in its coordinates. -/
theorem norm_spatial_sub {p q : Ambient} (hp : p 3 = 0) (hq : q 3 = 0) :
    ‖spatial p - spatial q‖ = ‖p - q‖ := by
  rw [← map_sub, Compactification.norm_spatial (by simp [hp, hq])]

variable (V : Variation Γ u₀)

/-- The maps of space do not move the vertices near infinity. -/
theorem eventually_still (hB : none ∈ B) (hplace : ∀ i ∈ B, ∀ j ∈ B, z.1 i = z.1 j) (u : ℝ)
    {v : Fin t ⊕ Fin s} (hv : some v ∈ B) (hne : z.2 B (some v) ≠ z.2 B none)
    (hfar : spatial (invertedChord B z v) ≠ 0) :
    ∀ᶠ y in 𝓝 z, ∀ c, Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) →
      blow Γ u₀ c = y → 0 < spread B y.1 ∧
        spatial (invertedChord B y v) =
          (spread B y.1 / 2) • Diagram.knotPosition (Γ.curve u₀) c v ∧
        V.move u (Diagram.knotPosition (Γ.curve u₀) c v) =
          Diagram.knotPosition (Γ.curve u₀) c v := by
  have hf : ContinuousAt (fun y : BlowupSpace t s => V.R * spread B y.1) z :=
    continuousAt_const.mul (continuous_spread B).continuousAt
  have hg : ContinuousAt
      (fun y : BlowupSpace t s => 2 * ‖spatial (invertedChord B y v)‖) z :=
    continuousAt_const.mul (spatial.continuous.continuousAt.comp
      (continuousAt_invertedChord hne)).norm
  have hlt : V.R * spread B z.1 < 2 * ‖spatial (invertedChord B z v)‖ := by
    rw [spread_eq_zero hplace, mul_zero]
    exact mul_pos two_pos (norm_pos_iff.2 hfar)
  filter_upwards [hf.eventually_lt hg hlt] with y hy c hc he
  obtain ⟨hσ, hι, -⟩ := invertedChord_blow hB hc hv
  subst he
  refine ⟨hσ, hι, V.move_eq_self (lt_of_mul_lt_mul_right (hy.trans_le (le_of_eq ?_)) hσ.le)⟩
  rw [hι, norm_smul, Real.norm_of_nonneg (div_pos hσ two_pos).le]
  ring

/-- The direction between two vertices near infinity, at infinity. -/
theorem direction_both_at_pole (hz : z ∈ compactified Γ u₀ t s) (hB : none ∈ B)
    (hplace : ∀ i ∈ B, ∀ j ∈ B, z.1 i = z.1 j) (u : ℝ) {a b : Fin t ⊕ Fin s}
    (ha : some a ∈ B) (hb : some b ∈ B) (hna : z.2 B (some a) ≠ z.2 B none)
    (hnb : z.2 B (some b) ≠ z.2 B none) (hfa : spatial (invertedChord B z a) ≠ 0)
    (hfb : spatial (invertedChord B z b) ≠ 0)
    (hab : spatial (invertedChord B z b) ≠ spatial (invertedChord B z a))
    {G : BlowupSpace t s → Space} (hG : ContinuousAt G z)
    (hval : ∀ᶠ y in 𝓝 z, ∀ c, Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) →
      blow Γ u₀ c = y → G y = ‖Diagram.knotPosition (Γ.curve u₀) c b -
        Diagram.knotPosition (Γ.curve u₀) c a‖⁻¹ •
          (V.move u (Diagram.knotPosition (Γ.curve u₀) c b) -
            V.move u (Diagram.knotPosition (Γ.curve u₀) c a))) :
    G z = normalize (spatial (invertedChord B z b) - spatial (invertedChord B z a)) := by
  have hd : ContinuousAt (fun y : BlowupSpace t s =>
      spatial (invertedChord B y b) - spatial (invertedChord B y a)) z :=
    (spatial.continuous.continuousAt.comp (continuousAt_invertedChord hnb)).sub
      (spatial.continuous.continuousAt.comp (continuousAt_invertedChord hna))
  have hn : ContinuousAt (fun y : BlowupSpace t s =>
      normalize (spatial (invertedChord B y b) - spatial (invertedChord B y a))) z :=
    (hd.norm.inv₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hab))).smul hd
  refine eq_of_eventually_eq_blow hz hG hn ?_
  filter_upwards [eventually_still V hB hplace u ha hna hfa,
    eventually_still V hB hplace u hb hnb hfb, hval] with y h1 h2 hy c hc he
  obtain ⟨hσ, e1, m1⟩ := h1 c hc he
  obtain ⟨-, e2, m2⟩ := h2 c hc he
  rw [hy c hc he, m1, m2, e1, e2, ← smul_sub]
  exact (normalize_smul_of_pos (div_pos hσ two_pos) _).symm

/-- The direction from a vertex near infinity to another one, at infinity. -/
theorem direction_at_pole (hz : z ∈ compactified Γ u₀ t s) (hB : none ∈ B)
    (hplace : ∀ i ∈ B, ∀ j ∈ B, z.1 i = z.1 j) (u : ℝ) {a b : Fin t ⊕ Fin s}
    (ha : some a ∈ B) (hna : z.2 B (some a) ≠ z.2 B none)
    (hfa : spatial (invertedChord B z a) ≠ 0) (hb : z.1 (some b) 3 ≠ 1)
    {G : BlowupSpace t s → Space} (hG : ContinuousAt G z)
    (hval : ∀ᶠ y in 𝓝 z, ∀ c, Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) →
      blow Γ u₀ c = y → G y = ‖Diagram.knotPosition (Γ.curve u₀) c b -
        Diagram.knotPosition (Γ.curve u₀) c a‖⁻¹ •
          (V.move u (Diagram.knotPosition (Γ.curve u₀) c b) -
            V.move u (Diagram.knotPosition (Γ.curve u₀) c a))) :
    G z = -normalize (spatial (invertedChord B z a)) := by
  have hab : a ≠ b := by
    rintro rfl
    rw [hplace _ ha _ hB, (Compactification.closure_facts (Γ.contDiff_curve u₀) (Γ.periodic u₀)
      hz).1 none] at hb
    exact hb (by simp [pole])
  set σ : BlowupSpace t s → ℝ := fun y => spread B y.1
  set ι : BlowupSpace t s → Space := fun y => spatial (invertedChord B y a)
  have hσ : ContinuousAt σ z := (continuous_spread B).continuousAt
  have hι : ContinuousAt ι z :=
    spatial.continuous.continuousAt.comp (continuousAt_invertedChord hna)
  have hP : ContinuousAt (fun y : BlowupSpace t s => placeInSpace y b) z :=
    (contDiffOn_placeInSpace b).continuousOn.continuousAt ((isOpen_finite b).mem_nhds hb)
  have hM : ContinuousAt (fun y : BlowupSpace t s => V.move u (placeInSpace y b)) z :=
    ContinuousAt.comp (g := V.move u) (V.contDiff_move_apply u).continuous.continuousAt hP
  have h2ι : ContinuousAt (fun y : BlowupSpace t s => (2 : ℝ) • ι y) z := hι.const_smul (2 : ℝ)
  have hl : ContinuousAt (fun y : BlowupSpace t s =>
      ‖σ y • placeInSpace y b - (2 : ℝ) • ι y‖ • G y) z := ((hσ.smul hP).sub h2ι).norm.smul hG
  have hr : ContinuousAt (fun y : BlowupSpace t s =>
      σ y • V.move u (placeInSpace y b) - (2 : ℝ) • ι y) z := (hσ.smul hM).sub h2ι
  have key : ‖σ z • placeInSpace z b - (2 : ℝ) • ι z‖ • G z =
      σ z • V.move u (placeInSpace z b) - (2 : ℝ) • ι z := by
    refine eq_of_eventually_eq_blow hz hl hr ?_
    filter_upwards [eventually_still V hB hplace u ha hna hfa, hval] with y h1 hy c hc he
    obtain ⟨hσy, e1, m1⟩ := h1 c hc he
    rw [hy c hc he, m1]
    subst he
    simp only [σ, ι, e1, blow, placeInSpace_knotBlowupMap, smul_smul,
      mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), ← smul_sub, norm_smul,
      Real.norm_of_nonneg hσy.le]
    congr 1
    field_simp [norm_ne_zero_iff.2 (sub_ne_zero.2 (hc.ne hab.symm))]
  rw [show σ z = 0 from spread_eq_zero hplace] at key
  simp only [zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_two] at key
  refine smul_right_injective Space
    (mul_ne_zero (two_ne_zero (α := ℝ)) (norm_ne_zero_iff.2 hfa)) ?_
  refine key.trans ?_
  simp only [ι, smul_neg, mul_smul, NormedSpace.norm_smul_normalize]

omit V in
/-- The screen at infinity along a wall: it lies in the space of the three coordinates, has zero
sum and unit square, and distinct points have distinct inverted chords. -/
theorem wall_screen (hz : z ∈ compactified Γ u₀ t s) (hB : none ∈ B) (h2 : 2 ≤ B.card)
    (hinj : InjOn (z.2 B) B) (hplace : ∀ i ∈ B, ∀ j ∈ B, z.1 i = z.1 j) :
    ∑ i ∈ B, spatial (z.2 B i) = 0 ∧ ∑ i ∈ B, ‖spatial (z.2 B i)‖ ^ 2 = 1 ∧
      (∀ v, some v ∈ B → spatial (z.2 B (some v)) - spatial (z.2 B none) ≠ 0 ∧
        spatial (invertedChord B z v) =
          (‖spatial (z.2 B (some v)) - spatial (z.2 B none)‖ ^ 2)⁻¹ •
            (spatial (z.2 B (some v)) - spatial (z.2 B none)) ∧
        spatial (invertedChord B z v) ≠ 0) ∧
      ∀ v w, some v ∈ B → some w ∈ B → v ≠ w →
        spatial (invertedChord B z w) ≠ spatial (invertedChord B z v) := by
  have hne : ∀ v, some v ∈ B → z.2 B (some v) ≠ z.2 B none := fun v hv e => by
    simpa using hinj hv hB e
  have h3 := apply_three_eq_zero hz hB hne hplace h2
  obtain ⟨-, -, hnorm, -⟩ :=
    Compactification.closure_facts (Γ.contDiff_curve u₀) (Γ.periodic u₀) hz
  have hscreen : ∀ v, some v ∈ B → spatial (z.2 B (some v)) - spatial (z.2 B none) ≠ 0 ∧
      spatial (invertedChord B z v) =
        (‖spatial (z.2 B (some v)) - spatial (z.2 B none)‖ ^ 2)⁻¹ •
          (spatial (z.2 B (some v)) - spatial (z.2 B none)) ∧
      spatial (invertedChord B z v) ≠ 0 := by
    intro v hv
    have hn := norm_spatial_sub (h3 _ hv) (h3 _ hB)
    have h0 : spatial (z.2 B (some v)) - spatial (z.2 B none) ≠ 0 := fun e => by
      rw [e, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at hn
      exact hne v hv hn
    have he : spatial (invertedChord B z v) =
        (‖spatial (z.2 B (some v)) - spatial (z.2 B none)‖ ^ 2)⁻¹ •
          (spatial (z.2 B (some v)) - spatial (z.2 B none)) := by
      rw [invertedChord, map_smul, map_sub, hn]
    exact ⟨h0, he, he ▸ smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))) h0⟩
  refine ⟨?_, ?_, hscreen, fun v w hv hw hvw e => hvw ?_⟩
  · rw [← map_sum, (hnorm B h2).1, map_zero]
  · exact (Finset.sum_congr rfl fun i hi => by
      rw [Compactification.norm_spatial (h3 i hi)]).trans (hnorm B h2).2
  · obtain ⟨a0, ea, -⟩ := hscreen v hv
    obtain ⟨b0, eb, -⟩ := hscreen w hw
    set p := spatial (z.2 B (some v)) - spatial (z.2 B none)
    set q := spatial (z.2 B (some w)) - spatial (z.2 B none)
    have hback : ∀ r : Space, r ≠ 0 →
        (‖(‖r‖ ^ 2)⁻¹ • r‖ ^ 2)⁻¹ • ((‖r‖ ^ 2)⁻¹ • r) = r := fun r hr => by
      have := norm_ne_zero_iff.2 hr
      rw [norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
      field_simp
      exact one_smul _ _
    have hpq : p = q := by rw [← hback p a0, ← hback q b0, ← ea, ← eb, e]
    have hd := norm_spatial_sub (h3 _ hv) (h3 _ hw)
    rw [show spatial (z.2 B (some v)) = spatial (z.2 B (some w)) from sub_left_inj.1 hpq, sub_self,
      norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at hd
    exact Option.some_injective _ (hinj hv hw hd)

namespace EdgeChart

variable {V} {D : Diagram (Fin t) (Fin s)} (K : EdgeChart V D)
  {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)

/-- The moved directions at a limit where the vertices of `B` are at the pole. -/
theorem G_at_pole (hB : none ∈ B) (h2 : 2 ≤ B.card) (hz : z ∈ compactified Γ u₀ t s)
    (hzW : z ∈ K.W) (hinj : InjOn (z.2 B) B) (hplace : ∀ i ∈ B, ∀ j ∈ B, z.1 i = z.1 j)
    (hfin : ∀ w, some w ∉ B → z.1 (some w) 3 ≠ 1) (hD : D.IsLoopFree)
    (h : HalfEdge (Fin t) (Fin s))
    (hQ : some (Diagram.vertexOf h) ∈ B ∨ some (Diagram.vertexOf (D.pair h)) ∈ B)
    {u : ℝ} (hu : u ∈ V.J) :
    K.G h (u, z) =
      if some (Diagram.vertexOf h) ∈ B then
        if some (Diagram.vertexOf (D.pair h)) ∈ B then
          normalize (spatial (invertedChord B z (Diagram.vertexOf (D.pair h))) -
            spatial (invertedChord B z (Diagram.vertexOf h)))
        else -normalize (spatial (invertedChord B z (Diagram.vertexOf h)))
      else normalize (spatial (invertedChord B z (Diagram.vertexOf (D.pair h)))) := by
  obtain ⟨-, -, hscreen, hdist⟩ := wall_screen hz hB h2 hinj hplace
  have hne : ∀ v, some v ∈ B → z.2 B (some v) ≠ z.2 B none := fun v hv e => by
    simpa using hinj hv hB e
  have hG : ContinuousAt (fun z => K.G h (u, z)) z :=
    ((K.contDiffOn_G h).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨hu, hy⟩).continuousAt (K.isOpen_W.mem_nhds hzW)
  have hW : ∀ᶠ y in 𝓝 z, y ∈ K.W := K.isOpen_W.mem_nhds hzW
  split_ifs with hv hw
  · refine direction_both_at_pole V hz hB hplace u hv hw (hne _ hv) (hne _ hw) (hscreen _ hv).2.2
      (hscreen _ hw).2.2 (hdist _ _ hv hw (hD h).symm) hG ?_
    filter_upwards [hW] with y hy c hc he
    rw [← he] at hy ⊢
    exact K.G_value h u c hc hy
  · refine direction_at_pole V hz hB hplace u hv (hne _ hv) (hscreen _ hv).2.2 (hfin _ hw) hG ?_
    filter_upwards [hW] with y hy c hc he
    rw [← he] at hy ⊢
    exact K.G_value h u c hc hy
  · have hw := hQ.resolve_left hv
    rw [← neg_inj]
    refine direction_at_pole V hz hB hplace u hw (hne _ hw) (hscreen _ hw).2.2 (hfin _ hv)
      hG.neg ?_
    filter_upwards [hW] with y hy c hc he
    rw [← he] at hy ⊢
    rw [Pi.neg_apply, K.G_value h u c hc hy, ← smul_neg, Variation.edgeDiff, neg_sub, norm_sub_rev]

/-- **Faces at infinity do not contribute.** -/
theorem flux_eq_zero_of_pole (hD : D.IsLoopFree) {x : HalfEdge (Fin t) (Fin s) → ℝ}
    (hx : x ∈ K.U) (hxp : x ∈ orthant (HalfEdge (Fin t) (Fin s)))
    (h1 : (Finset.univ.filter fun h => x h = 0).card = 1) {j : HalfEdge (Fin t) (Fin s)}
    (hj : x j = 0) {v₀ : Fin t ⊕ Fin s} (hv₀ : (K.e x).1 (some v₀) = pole) :
    K.flux hT j (u₀, x) = 0 := by
  have hC := (K.e_mem x hx hxp).1.1
  obtain ⟨C₀, r, huniq, hcone, hfib, hwall⟩ := exists_wall_cluster K.toCornerChart hx hxp h1
  obtain ⟨hall, -, -, -⟩ :=
    Compactification.closure_facts (Γ.contDiff_curve u₀) (Γ.periodic u₀) hC
  set B := clusterSet C₀.anc r.1
  have hnone : (K.e x).1 none = pole := hall none
  have hB : none ∈ B := hfib none (some v₀) (by simp) (hnone.trans hv₀.symm)
  have hv₀B : some v₀ ∈ B := hfib (some v₀) none (by simp) (hv₀.trans hnone.symm)
  have hB2 : 2 ≤ B.card := (Finset.mem_filter.1 r.2).2
  have hfin : ∀ w, some w ∉ B → (K.e x).1 (some w) 3 ≠ 1 := fun w hw h3 =>
    hw (hfib (some w) none (by simp) (((Compactification.apply_three_eq_one_iff
      (Compactification.norm_eq_one_of_allowed (hall (some w)))).1 h3).trans hnone.symm))
  have hinl : ∀ v, some v ∈ B → ∃ i, v = Sum.inl i := by
    rintro (i | l) hv
    · exact ⟨i, rfl⟩
    · obtain ⟨θ, hθ⟩ := hall (some (Sum.inr l))
      rw [C₀.place_eq hv, ← C₀.place_eq hB, hnone] at hθ
      exact absurd hθ.symm (Knot.stereoInv_ne_pole _)
  obtain ⟨y₀, hy₀, hey⟩ := wall_directions hC C₀ r huniq hcone
  have hinj : InjOn ((K.e x).2 B) B := fun i hi k hk e => by
    rw [hey B subset_rfl hB2] at e
    have h := Compactification.direction_sub
      (x := fun i => (C₀.coord r.1).dφ (0, 0) (y₀ i)) hi hk
    rw [e, sub_self, eq_comm, smul_eq_zero, inv_eq_zero, sub_eq_zero] at h
    have hs : 0 < spread B fun i => (C₀.coord r.1).dφ (0, 0) (y₀ i) := by
      obtain ⟨a, ha, b, hb, hab⟩ := hy₀.exists_ne subset_rfl hB2
      refine Compactification.spread_pos ⟨a, ha, b, hb, fun e => hab ?_⟩
      simpa [(C₀.coord r.1).dψ_comp_dφ] using
        congrArg ((C₀.coord r.1).dψ ((K.e x).1 r.1, (K.e x).1 r.1)) e
    refine hy₀.injOn hi hk ?_
    simpa [(C₀.coord r.1).dψ_comp_dφ] using congrArg
      ((C₀.coord r.1).dψ ((K.e x).1 r.1, (K.e x).1 r.1)) (h.resolve_left hs.ne')
  -- the wall through the point
  set P : (HalfEdge (Fin t) (Fin s) → ℝ) →L[ℝ] (HalfEdge (Fin t) (Fin s) → ℝ) :=
    ContinuousLinearMap.pi fun i => if i = j then 0 else ContinuousLinearMap.proj i with hPdef
  have hP : ∀ y i, P y i = if i = j then 0 else y i := fun y i => by
    by_cases h : i = j <;> simp [P, h]
  have hPx : P x = x := funext fun i => by
    by_cases h : i = j <;> simp [hP, h, hj]
  have hxpos : ∀ i, i ≠ j → 0 < x i := fun i hi => (hxp i).lt_of_ne fun e => hi
    (Finset.card_le_one.1 h1.le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm⟩) j
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
  have hcz : ContinuousAt (fun y => K.e (P y)) x :=
    ContinuousAt.comp (g := K.e) (by
      rw [hPx]
      exact K.contDiffOn_e.continuousOn.continuousAt (K.isOpen_U.mem_nhds hx))
      P.continuous.continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, K.e (P y) ∈ compactified Γ u₀ t s ∧ K.e (P y) ∈ K.W ∧
      InjOn ((K.e (P y)).2 B) B ∧ (∀ i ∈ B, ∀ k ∈ B, (K.e (P y)).1 i = (K.e (P y)).1 k) ∧
      ∀ w, some w ∉ B → (K.e (P y)).1 (some w) 3 ≠ 1 := by
    have hpos : ∀ᶠ y in 𝓝 x, P y ∈ orthant (HalfEdge (Fin t) (Fin s)) := by
      have : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ j → 0 < y i := eventually_all.2 fun i =>
        eventually_imp_distrib_left.2 fun hi => (continuous_apply i).continuousAt.eventually
          (isOpen_Ioi.mem_nhds (hxpos i hi))
      filter_upwards [this] with y hy i
      rw [hP]
      split_ifs with h
      exacts [le_rfl, (hy i h).le]
    have hPU : ∀ᶠ y in 𝓝 x, P y ∈ K.U :=
      P.continuous.continuousAt.preimage_mem_nhds (K.isOpen_U.mem_nhds (by rwa [hPx]))
    have hapart : ∀ i k, i ∈ B → k ∈ B → i ≠ k →
        ∀ᶠ y in 𝓝 x, (K.e (P y)).2 B i ≠ (K.e (P y)).2 B k := fun i k hi hk hik => by
      have hd : ∀ i, Continuous fun z : BlowupSpace t s => z.2 B i := fun i =>
        (continuous_apply i).comp ((continuous_apply B).comp continuous_snd)
      have hc : Continuous fun z : BlowupSpace t s => z.2 B i - z.2 B k := (hd i).sub (hd k)
      have := (hc.continuousAt.comp hcz).eventually_ne
        (show ((K.e (P x)).2 B i - (K.e (P x)).2 B k : Ambient) ≠ 0 from by
          rw [hPx, sub_ne_zero]
          exact fun e => hik (hinj hi hk e))
      exact this.mono fun y hy => sub_ne_zero.1 hy
    have hinj' : ∀ᶠ y in 𝓝 x, InjOn ((K.e (P y)).2 B) B := by
      have : ∀ᶠ y in 𝓝 x, ∀ i k, i ∈ B → k ∈ B → i ≠ k →
          (K.e (P y)).2 B i ≠ (K.e (P y)).2 B k :=
        eventually_all.2 fun i => eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hi =>
          eventually_imp_distrib_left.2 fun hk => eventually_imp_distrib_left.2 fun hik =>
            hapart i k hi hk hik
      exact this.mono fun y hy i hi k hk e => by_contra fun hik => hy i k hi hk hik e
    have hfin' : ∀ᶠ y in 𝓝 x, ∀ w, some w ∉ B → (K.e (P y)).1 (some w) 3 ≠ 1 :=
      eventually_all.2 fun w => eventually_imp_distrib_left.2 fun hw =>
        hcz.eventually ((isOpen_finite w).mem_nhds (show K.e (P x) ∈ _ by
          rw [hPx]; exact hfin w hw))
    filter_upwards [hpos, hPU, (P.continuous.continuousAt.tendsto.eventually
      (by rw [hPx]; exact hwall)), hinj', hfin'] with y hy hyU hyw hyi hyf
    exact ⟨(K.e_mem _ hyU hy).1.1, K.e_mem_W _ hyU, hyi, hyw hy ⟨j, by simp [hP]⟩, hyf⟩
  -- the coordinates of the screen
  set A : Finset (Fin t ⊕ Fin s) := Finset.univ.filter fun v => some v ∈ B
  have hA : ∀ v, v ∈ A ↔ some v ∈ B := fun v => by simp [A]
  have hsumB : ∀ {X : Type} [AddCommMonoid X] (g : Option (Fin t ⊕ Fin s) → X),
      ∑ i ∈ B, g i = g none + ∑ v : A, g (some v.1) := fun g => by
    rw [← Finset.add_sum_erase B g hB, Finset.sum_coe_sort A fun v => g (some v)]
    congr 1
    refine Finset.sum_bij' (fun i hi => i.get (Option.isSome_iff_ne_none.2
      (Finset.mem_erase.1 hi).1)) (fun v _ => some v) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [hA, Option.some_get]
      exact Finset.mem_of_mem_erase hi
    · exact fun v hv => Finset.mem_erase.2 ⟨by simp, (hA v).1 hv⟩
    · exact fun i _ => Option.some_get _
    · exact fun v _ => rfl
    · exact fun i _ => by rw [Option.some_get]
  set Φ : BlowupSpace t s → A → Space := fun z v => spatial (z.2 B (some v.1))
  set Ψ : (HalfEdge (Fin t) (Fin s) → ℝ) → A → Space := fun y => Φ (K.e (P y))
  set ι : (A → Space) → Fin t ⊕ Fin s → Space := fun d v =>
    (‖(if h : v ∈ A then d ⟨v, h⟩ else 0) + ∑ w, d w‖ ^ 2)⁻¹ •
      ((if h : v ∈ A then d ⟨v, h⟩ else 0) + ∑ w, d w)
  set f : HalfEdge (Fin t) (Fin s) → (A → Space) → Space := fun h d =>
    if some (Diagram.vertexOf h) ∈ B then
      if some (Diagram.vertexOf (D.pair h)) ∈ B then
        normalize (ι d (Diagram.vertexOf (D.pair h)) - ι d (Diagram.vertexOf h))
      else -normalize (ι d (Diagram.vertexOf h))
    else normalize (ι d (Diagram.vertexOf (D.pair h)))
  have hsq : ∀ᶠ y in 𝓝 x, ∑ v, ‖Ψ y v‖ ^ 2 + ‖∑ v, Ψ y v‖ ^ 2 = 1 ∧
      ∀ v, some v ∈ B → spatial (invertedChord B (K.e (P y)) v) = ι (Ψ y) v := by
    filter_upwards [hnear] with y ⟨hyC, _, hyi, hyp, _⟩
    obtain ⟨hs0, hs1, hscr, -⟩ := wall_screen hyC hB hB2 hyi hyp
    rw [hsumB] at hs0 hs1
    have hn : spatial ((K.e (P y)).2 B none) = -∑ v, Ψ y v := eq_neg_of_add_eq_zero_left hs0
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hn, norm_neg, add_comm] at hs1
      exact hs1
    · rw [(hscr v hv).2.1]
      simp only [ι, dif_pos ((hA v).2 hv), hn, sub_neg_eq_add]
      rfl
  have hxnear := hnear.self_of_nhds
  obtain ⟨hxC, hxW, hxi, hxpl, hxf⟩ := hxnear
  obtain ⟨hx1, hxι⟩ := hsq.self_of_nhds
  obtain ⟨-, -, hxscr, hxdist⟩ := wall_screen hxC hB hB2 hxi hxpl
  have hιd : ∀ v, some v ∈ B → DifferentiableAt ℝ (fun d => ι d v) (Ψ x) ∧ ι (Ψ x) v ≠ 0 := by
    intro v hv
    have h0 : ι (Ψ x) v ≠ 0 := hxι v hv ▸ (hxscr v hv).2.2
    refine ⟨?_, h0⟩
    have hd : DifferentiableAt ℝ
        (fun d : A → Space => d ⟨v, (hA v).2 hv⟩ + ∑ w, d w) (Ψ x) := by fun_prop
    have hne : Ψ x ⟨v, (hA v).2 hv⟩ + ∑ w, Ψ x w ≠ 0 := fun e => h0 (by
      simp only [ι, dif_pos ((hA v).2 hv)]
      rw [e, smul_zero])
    simp only [ι, dif_pos ((hA v).2 hv)]
    exact (((hd.norm ℝ hne).pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))).smul hd
  have hfd : ∀ h, some (Diagram.vertexOf h) ∈ B ∨ some (Diagram.vertexOf (D.pair h)) ∈ B →
      DifferentiableAt ℝ (f h) (Ψ x) := by
    intro h hQ
    have hnd : ∀ {g : (A → Space) → Space}, DifferentiableAt ℝ g (Ψ x) → g (Ψ x) ≠ 0 →
        DifferentiableAt ℝ (fun d => normalize (g d)) (Ψ x) := fun hg h0 =>
      ((hg.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hg
    simp only [f]
    split_ifs with hv hw
    · refine hnd ((hιd _ hw).1.sub (hιd _ hv).1) (sub_ne_zero.2 ?_)
      rw [← hxι _ hw, ← hxι _ hv]
      exact hxdist _ _ hv hw (hD h).symm
    · exact (hnd (hιd _ hv).1 (hιd _ hv).2).neg
    · exact hnd (hιd _ (hQ.resolve_left hv)).1 (hιd _ (hQ.resolve_left hv)).2
  have hΨd : DifferentiableAt ℝ Ψ x := by
    have he : DifferentiableAt ℝ K.e (P x) :=
      (K.contDiffOn_e.contDiffAt (K.isOpen_U.mem_nhds (by rwa [hPx]))).differentiableAt (by simp)
    refine differentiableAt_pi.2 fun v => ?_
    have hc : ContDiff ℝ ∞ fun z : BlowupSpace t s => spatial (z.2 B (some v.1)) :=
      spatial.contDiff.comp (((contDiff_apply ℝ Ambient (some v.1)).comp
        (contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Ambient) B)).comp contDiff_snd)
    exact DifferentiableAt.comp (g := fun z : BlowupSpace t s => spatial (z.2 B (some v.1))) x
      ((hc.differentiable (by simp)) (K.e (P x))) (he.comp x P.differentiableAt)
  set W : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →L[ℝ] ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod (P.comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hWx : W (u₀, x) = (u₀, x) := by simp [W, hPx]
  -- the derivatives along the wall go through the screen
  have hker : ∀ h, some (Diagram.vertexOf h) ∈ B ∨ some (Diagram.vertexOf (D.pair h)) ∈ B →
      ∀ a, fderiv ℝ (K.dir h) (u₀, x) (W a) = fderiv ℝ (f h) (Ψ x) (fderiv ℝ Ψ x a.2) := by
    intro h hQ a
    have heq : (K.dir h) ∘ W =ᶠ[𝓝 (u₀, x)] fun q => f h (Ψ q.2) := by
      filter_upwards [continuousAt_snd.eventually (hnear.and hsq),
        continuousAt_fst.eventually (V.isOpen_J.mem_nhds V.mem_J)] with q
        ⟨⟨hyC, hyW, hyi, hyp, hyf⟩, _, hyι⟩ hu
      change K.G h (q.1, K.e (P q.2)) = _
      rw [K.G_at_pole hB hB2 hyC hyW hyi hyp hyf hD h hQ hu]
      simp only [f]
      split_ifs with hv hw
      · rw [hyι _ hv, hyι _ hw]
      · rw [hyι _ hv]
      · rw [hyι _ (hQ.resolve_left hv)]
    have h1 : HasFDerivAt ((K.dir h) ∘ W) ((fderiv ℝ (K.dir h) (u₀, x)).comp W) (u₀, x) := by
      refine HasFDerivAt.comp _ ?_ W.hasFDerivAt
      rw [hWx]
      exact (((K.contDiffOn_dir h).contDiffAt
        (K.isOpen_dom.mem_nhds ⟨V.mem_J, hx⟩)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) => f h (Ψ q.2))
        ((fderiv ℝ (f h) (Ψ x)).comp ((fderiv ℝ Ψ x).comp (ContinuousLinearMap.snd ℝ ℝ _)))
        (u₀, x) :=
      (hfd h hQ).hasFDerivAt.comp (u₀, x) (f := fun q : ℝ × _ => Ψ q.2)
        (hΨd.hasFDerivAt.comp (u₀, x) (f := Prod.snd) hasFDerivAt_snd)
    exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq heq)) a
  -- the screen moves in a hyperplane
  set ℓ : (A → Space) →L[ℝ] ℝ := ∑ v, (innerSL ℝ (Ψ x v)).comp (ContinuousLinearMap.proj v) +
    (innerSL ℝ (∑ v, Ψ x v)).comp (∑ v, ContinuousLinearMap.proj v)
  have hℓapp : ∀ d, ℓ d = ∑ v, ⟪Ψ x v, d v⟫ + ⟪∑ v, Ψ x v, ∑ v, d v⟫ := fun d => by
    simp only [ℓ, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.proj_apply]
  have hℓ : ∀ a, ℓ (fderiv ℝ Ψ x a) = 0 := by
    intro a
    have hv : ∀ v, HasFDerivAt (fun y => Ψ y v)
        ((ContinuousLinearMap.proj v).comp (fderiv ℝ Ψ x)) x :=
      hasFDerivAt_pi'.1 hΨd.hasFDerivAt
    have hd := (HasFDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) => (hv v).norm_sq).add
      ((HasFDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) => hv v).norm_sq)
    have h0 := DFunLike.congr_fun (hd.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
      (hsq.mono fun y hy => hy.1))) a
    simp only [_root_.add_apply, _root_.sum_apply, two_nsmul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
      _root_.zero_apply, Finset.sum_add_distrib] at h0
    rw [hℓapp]
    linarith
  have hsurj : Function.Surjective ℓ.toLinearMap := fun a => ⟨a • Ψ x, by
    have h : ℓ (Ψ x) = 1 := by
      rw [hℓapp]
      simpa [real_inner_self_eq_norm_sq] using hx1
    simp [h]⟩
  have hdim : Module.finrank ℝ (LinearMap.ker ℓ.toLinearMap) + 1 = A.card * 3 := by
    have h := ℓ.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi_fintype] at h
    simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul] at h
    omega
  set Λ : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] LinearMap.ker ℓ.toLinearMap :=
    ((fderiv ℝ Ψ x).comp (ContinuousLinearMap.snd ℝ ℝ _)).toLinearMap.codRestrict _
      fun a => hℓ a.2
  have hframe : ∀ b, W (Function.update frame j (1, 0) b) =
      Function.update frame j (1, 0) b := fun b => by
    rcases eq_or_ne b j with rfl | hb
    · simp [W]
    · rw [Function.update_of_ne hb]
      refine Prod.ext rfl (funext fun i => ?_)
      simp only [frame, W, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', hP]
      split_ifs with hi
      · subst hi
        rw [Pi.single_eq_of_ne (Ne.symm hb)]
      · rfl
  rw [flux, formValue, mul_eq_zero]
  right
  rw [Convergence.pairForm_congr _ _ (y' := fun h => K.dir h (u₀, x))
    (L' := fun h => (fderiv ℝ (K.dir h) (u₀, x) :
      ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space).comp W.toLinearMap) _ (fun _ _ => rfl)
    fun h _ b => (congrArg (fderiv ℝ (K.dir h) (u₀, x)) (hframe b)).symm]
  refine Convergence.pairForm_eq_zero_of_rank (Q := fun h =>
    some (Diagram.vertexOf h) ∈ B ∨ some (Diagram.vertexOf (D.pair h)) ∈ B) _ _ _ _ _
    (fun h hQ => by rw [D.pair_pair]; exact hQ.symm) Λ ?_ fun h _ hQ a ha => ?_
  · choose idx hidx using fun v : A => hinl v.1 ((hA v.1).1 v.2)
    have hcard := Fintype.card_le_of_injective
      (fun p : A × Fin 3 => (⟨Sum.inl (idx p.1, p.2), Or.inl (by
        rw [show Diagram.vertexOf (Sum.inl (idx p.1, p.2) : HalfEdge (Fin t) (Fin s)) =
          Sum.inl (idx p.1) from rfl, ← hidx]
        exact (hA _).1 p.1.2)⟩ : {h : HalfEdge (Fin t) (Fin s) //
          some (Diagram.vertexOf h) ∈ B ∨ some (Diagram.vertexOf (D.pair h)) ∈ B}))
      (fun p q e => by
        simp only [Subtype.mk.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
        exact Prod.ext (Subtype.ext (by rw [hidx p.1, hidx q.1, e.1])) e.2)
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
    have : 0 < A.card := Finset.card_pos.2 ⟨v₀, (hA v₀).2 hv₀B⟩
    omega
  · have h0 : fderiv ℝ Ψ x a.2 = 0 := congrArg Subtype.val ha
    change fderiv ℝ (K.dir h) (u₀, x) (W a) = 0
    rw [hker h hQ a, h0, map_zero]

end EdgeChart

end Jacobi.Invariance

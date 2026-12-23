/-
Continuous paths of two-forms on parts of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ContinuousForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# Paths of two-forms on parts

A continuous path of two-forms on a part of a four-orbifold which is constant off a compact set
extends to a path on the whole orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsFormPath.exists_extension`
-/

open Filter Set
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M'] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' M' n}

/-- A path of fields of matrices, in a gauge. -/
private def reading (T : MetricFrame I M n) (k : T.cover.Index)
    (a : ℝ → M → Matrix (Fin n) (Fin n) ℝ) (q : ℝ × Cover I M) : Matrix (Fin n) (Fin n) ℝ :=
  T.cover.turn k q.2 * a q.1 (proj q.2) * (T.cover.turn k q.2)ᵀ

private theorem tendsto_conj {α : Type*} {l : Filter α} {P R : α → Matrix (Fin n) (Fin n) ℝ}
    {P₀ R₀ : Matrix (Fin n) (Fin n) ℝ} (hP : Tendsto P l (𝓝 P₀)) (hR : Tendsto R l (𝓝 R₀)) :
    Tendsto (fun x => P x * R x * (P x)ᵀ) l (𝓝 (P₀ * R₀ * P₀ᵀ)) := by
  have h : Tendsto (fun x => (P x)ᵀ) l (𝓝 P₀ᵀ) :=
    (continuous_id.matrix_transpose.tendsto P₀).comp hP
  exact (hP.mul hR).mul h

/-- Paths of fields of matrices which correspond by a partial diffeomorphism are continuous at the
same points. -/
private theorem continuousWithinAt_pull {d : OpenPartialHomeomorph (Cover I' M') (Cover I M)}
    (hd : ContMDiffOn I' I ∞ d d.source) (hd' : ContMDiffOn I I' ∞ d.symm d.target)
    (hr : ∀ z ∈ d.source, z ∈ regular → d z ∈ regular) {y : Cover I' M'} (hy : y ∈ d.source)
    {k : T.cover.Index} {l : T'.cover.Index} (hk : d y ∈ T.cover.source k)
    (hl : y ∈ T'.cover.source l) {S : Set ℝ} {s : ℝ} (hs : s ∈ S)
    {a : ℝ → M → Matrix (Fin n) (Fin n) ℝ} {a' : ℝ → M' → Matrix (Fin n) (Fin n) ℝ}
    (ha : ContinuousWithinAt (reading T k a) (S ×ˢ regular) (s, d y))
    (h : ∀ᶠ z in 𝓝[insert y regular] y, ∀ t ∈ S, a' t (proj z) = pullMatrix T' T (a t) d z) :
    ContinuousWithinAt (reading T' l a') (S ×ˢ regular) (s, y) := by
  set p : Cover I' M' → Matrix (Fin n) (Fin n) ℝ :=
    fun z => T'.cover.pushMatrix T.cover d k l (d z)
  have h1 : ContinuousAt p y := by
    have h2 : d.target ∩ d.symm ⁻¹' T'.cover.source l ∩ T.cover.source k ∈ 𝓝 (d y) :=
      ((d.isOpen_inter_preimage_symm (T'.cover.isOpen_source l)).inter
        (T.cover.isOpen_source k)).mem_nhds
          ⟨⟨d.map_source hy, by rwa [mem_preimage, d.left_inv hy]⟩, hk⟩
    exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun m =>
      ((InstantonKnot.MetricFrame.contMDiffOn_pushMatrix hd hd' k l i m).contMDiffAt
        h2).continuousAt.comp (d.continuousAt hy)
  have h3 : ContinuousWithinAt (fun q : ℝ × Cover I' M' => (q.1, d q.2)) (S ×ˢ regular) (s, y) :=
    (continuousAt_fst.prodMk ((d.continuousAt hy).comp continuousAt_snd)).continuousWithinAt
  have h4 : ContinuousWithinAt (fun q : ℝ × Cover I' M' => reading T k a (q.1, d q.2))
      (S ×ˢ regular) (s, y) := by
    refine ContinuousWithinAt.comp_of_preimage_mem_nhdsWithin (g := reading T k a)
      (t := S ×ˢ regular) (f := fun q : ℝ × Cover I' M' => (q.1, d q.2)) ha h3 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuousAt_snd.preimage_mem_nhds (d.open_source.mem_nhds hy))] with q hq hq'
      using ⟨hq.1, hr _ hq' hq.2⟩
  have h5 : ContinuousWithinAt (fun q : ℝ × Cover I' M' => p q.2 * reading T k a (q.1, d q.2) *
      (p q.2)ᵀ) (S ×ˢ regular) (s, y) := by
    have h6 : Tendsto (fun q : ℝ × Cover I' M' => p q.2) (𝓝[S ×ˢ regular] (s, y)) (𝓝 (p y)) :=
      h1.tendsto.comp (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds)
    exact tendsto_conj h6 h4
  have h7 : ∀ᶠ z in 𝓝[insert y regular] y, ∀ t ∈ S,
      reading T' l a' (t, z) = p z * reading T k a (t, d z) * (p z)ᵀ := by
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds
      ((d.isOpen_inter_preimage (T.cover.isOpen_source k)).mem_nhds ⟨hy, hk⟩)] with z hz hz' t ht
    exact (congrArg (fun A => T'.cover.turn l z * A * (T'.cover.turn l z)ᵀ) (hz t ht)).trans
      (turn_mul_pullMatrix_mul (a t) l hz'.1 hz'.2)
  refine h5.congr_of_eventuallyEq ?_ (h7.self_of_nhdsWithin (mem_insert _ _) s hs)
  rw [nhdsWithin_prod_eq]
  filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := S)).prod_mk
    (h7.filter_mono (nhdsWithin_mono _ (subset_insert _ _)))] with q hq using hq.2 _ hq.1

/-- Continuity at the other points over a point of an orbifold. -/
private theorem continuousWithinAt_of_lift {a : ℝ → M → Matrix (Fin n) (Fin n) ℝ} {y : Cover I M}
    {k : T.cover.Index} (hk : y ∈ T.cover.source k) {S : Set ℝ} {s : ℝ} (hs : s ∈ S)
    (h : ContinuousWithinAt (reading T (T.cover.index (lift (proj y))) a)
      (S ×ˢ regular) (s, lift (proj y))) :
    ContinuousWithinAt (reading T k a) (S ×ˢ regular) (s, y) := by
  have hm := isMatched_base y
  have hl := T.cover.mem_source_index (lift (proj y))
  have hl' := T.mem_source_carry hm.1 hl
  have h1 := map_move_nhdsWithin hm.1
  have h2 : reading T (T.carry (base y) (T.cover.index (lift (proj y)))) a
      (s, move (base y) (lift (proj y))) =
        reading T (T.cover.index (lift (proj y))) a (s, lift (proj y)) := by
    simp only [reading, T.turn_carry hm hl, proj_move _ hm.1]
  rw [move_base] at hl' h1 h2
  refine continuousWithinAt_pull (d := .refl _) contMDiffOn_id contMDiffOn_id (fun _ _ h => h)
    (mem_univ y) hl' hk hs (a := a) ?_ (.of_forall fun z t _ => ?_)
  · show Tendsto _ (𝓝[S ×ˢ regular] (s, y)) _
    rw [nhdsWithin_prod_eq, ← h1, prod_map_right, tendsto_map'_iff]
    have h3 : Tendsto _ (𝓝[S ×ˢ regular] (s, lift (proj y))) _ := h
    rw [nhdsWithin_prod_eq, ← h2] at h3
    have h4 : ∀ᶠ z in 𝓝[regular] lift (proj y), ∀ t,
        reading T (T.cover.index (lift (proj y))) a (t, z) =
          reading T (T.carry (base y) (T.cover.index (lift (proj y)))) a
            (t, move (base y) z) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (((move (base y)).open_source.inter (T.cover.isOpen_source _)).mem_nhds ⟨hm.1, hl⟩)]
        with z hz hz' t
      simp only [reading, T.turn_carry ⟨hz'.1, .inl hz⟩ hz'.2, proj_move _ hz'.1]
    exact h3.congr' ((h4.prod_inr _).mono fun q hq => hq q.1)
  · have h3 : T.cover.derivMatrix T.cover (OpenPartialHomeomorph.refl (Cover I M)) z = 1 :=
      InstantonKnot.MetricFrame.derivMatrix_eq_one .rfl
    rw [pullMatrix, h3, one_mul, Matrix.transpose_one, mul_one]
    rfl

/-- The pull-back of a path of fields of matrices is continuous. -/
private theorem continuousWithinAt_pull_lift {i : OpenPartialHomeomorph M' M}
    {D : M' → Matrix (Fin n) (Fin n) ℝ} (hD : ∀ x ∈ i.source, ∃ d, IsLift i x d ∧
      D x = T'.cover.derivMatrix T.cover d (lift x)) {S : Set ℝ} {s : ℝ} (hs : s ∈ S)
    {a : ℝ → M → Matrix (Fin n) (Fin n) ℝ} (ha : ∀ k, ∀ y ∈ T.cover.source k,
      ContinuousWithinAt (reading T k a) (S ×ˢ regular) (s, y))
    {y : Cover I' M'} (hy : proj y ∈ i.source) {l : T'.cover.Index} (hl : y ∈ T'.cover.source l) :
    ContinuousWithinAt (reading T' l fun t x => D x * a t (i x) * (D x)ᵀ) (S ×ˢ regular)
      (s, y) := by
  obtain ⟨d, hd, hD'⟩ := hD _ hy
  refine continuousWithinAt_of_lift hl hs ?_
  refine continuousWithinAt_pull hd.contMDiffOn hd.contMDiffOn_symm
    (fun z hz => (hd.mem_regular_iff hz).2) hd.lift_mem_source (T.cover.mem_source_index _)
    (T'.cover.mem_source_index _) hs (ha _ _ (T.cover.mem_source_index _)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (d.open_source.mem_nhds hd.lift_mem_source)] with z hz hzd t _
  have h1 : D (proj z) = T'.cover.derivMatrix T.cover d z := by
    obtain rfl | hz := hz
    · rw [proj_lift, hD']
    · obtain ⟨e, he, h2⟩ := hD _ (hd.proj_mem_source hzd)
      exact h2.trans (hd.derivMatrix_eq T' T hzd hz he).symm
  rw [h1, pullMatrix, hd.proj_apply hzd]

/-- Smooth fields of matrices are continuous in a gauge. -/
private theorem continuousAt_of_isSmooth {b : M → Matrix (Fin n) (Fin n) ℝ}
    (hb : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth fun x => MetricFrame.tensor (b x))
    {k : T.cover.Index} {y : Cover I M} (hk : y ∈ T.cover.source k) : ContinuousAt
      (fun z => T.cover.turn k z * b (proj z) * (T.cover.turn k z)ᵀ) y := by
  have h1 : ContinuousAt (fun z => MetricFrame.tensor
      (T.cover.turn k z * b (proj z) * (T.cover.turn k z)ᵀ)) y := by
    have h2 := ((hb k).contMDiffAt ((T.cover.isOpen_source k).mem_nhds hk)).continuousAt
    exact h2.congr (.of_forall fun z => MetricFrame.read_tensor k (fun z => b (proj z)) z)
  exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun m =>
    (PiLp.proj 2 (fun _ : Fin n => ℝ) m : _ →L[ℝ] ℝ).continuous.continuousAt.comp
      ((PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) i :
        _ →L[ℝ] _).continuous.continuousAt.comp h1)

namespace MetricFrame

variable [I.Boundaryless] [T2Space M] {T : MetricFrame I M 4} {T' : MetricFrame I' M' 4}

/-- **Paths on parts** which are constant off a compact set extend. -/
theorem IsFormPath.exists_extension {j : OpenPartialHomeomorph M' M} (hj : T'.IsPositive T j)
    {K : Set M'} (hK : IsCompact K) (hKj : K ⊆ j.source) {a : ℝ → M' → Matrix (Fin 4) (Fin 4) ℝ}
    (ha : T'.IsFormPath K a) (haK : ∀ s, ∀ x ∉ K, a s x = a 0 x)
    {b : M → Matrix (Fin 4) (Fin 4) ℝ} (hb : T.IsOrientingForm b)
    (h : ∀ x ∈ j.source, IsPulledBackAt T' T j b x (a 0 x)) :
    ∃ a' : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ, T.IsFormPath (j '' K) a' ∧ a' 0 = b ∧
      (∀ s, ∀ x ∉ j '' K, a' s x = b x) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ j.source, IsPulledBackAt T' T j (a' s) x (a s x) := by
  classical
  have h1 (z : M) : ∃ (D : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ), z ∈ j.target → 0 < c ∧
      c • b z = D * a 0 (j.symm z) * Dᵀ ∧
        ∃ d, OrbifoldSpace.IsLift j.symm z d ∧
          D = T.cover.derivMatrix T'.cover d (lift z) := by
    by_cases hz : z ∈ j.target
    · have h2 := (h _ (j.map_target hz)).symm (j.map_target hz) hj hb
      rw [j.right_inv hz] at h2
      obtain ⟨d, hd, c, hc, h3⟩ := h2
      exact ⟨_, c, fun _ => ⟨hc, h3, d, hd, rfl⟩⟩
    · exact ⟨1, 1, fun h => absurd h hz⟩
  choose D c h1 using h1
  let a' (s : ℝ) (z : M) : Matrix (Fin 4) (Fin 4) ℝ :=
    if z ∈ j.target then (c z)⁻¹ • (D z * a s (j.symm z) * (D z)ᵀ) else b z
  have h2 (s : ℝ) {z : M} (hz : z ∈ j.target) :
      a' s z = (c z)⁻¹ • (D z * a s (j.symm z) * (D z)ᵀ) := if_pos hz
  have h3 : a' 0 = b := by
    funext z
    by_cases hz : z ∈ j.target
    · rw [h2 0 hz, ← (h1 z hz).2.1, inv_smul_smul₀ (h1 z hz).1.ne']
    · exact if_neg hz
  have h4 (s : ℝ) {z : M} (hz : z ∉ j '' K) : a' s z = b z := by
    by_cases hz' : z ∈ j.target
    · rw [← h3, h2 s hz', h2 0 hz', haK s]
      exact fun h => hz ⟨_, h, j.right_inv hz'⟩
    · exact if_neg hz'
  have h5 {z : M} (hz : z ∈ j.target) : 0 < (D z).det := by
    obtain ⟨d, hd, h6⟩ := (h1 z hz).2.2
    rw [h6]
    exact hj.symm.det_pos hd hd.lift_mem_source
  refine ⟨a', ⟨fun {k s y} hs hk => ?_, fun {s} z hs => ?_, fun {s} z hs => ?_, fun {s} z hs => ?_,
    fun {s z} _ hz => ?_⟩, h3, fun s z => h4 s, fun s hs x hx => ?_⟩
  · have hbk := continuousAt_of_isSmooth hb.isSmooth hk
    by_cases hy : proj y ∈ j.target
    · have hP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousWithinAt (reading T k
          fun t z => D z * a t (j.symm z) * (D z)ᵀ) (Icc 0 1 ×ˢ regular) (t, y) :=
        continuousWithinAt_pull_lift (i := j.symm) (fun z hz => (h1 z hz).2.2) ht
          (fun k y hk => ha.continuousWithinAt ht hk) hy hk
      set R := reading T k fun t z => D z * a t (j.symm z) * (D z)ᵀ
      set B : Cover I M → Matrix (Fin 4) (Fin 4) ℝ :=
        fun z => T.cover.turn k z * b (proj z) * (T.cover.turn k z)ᵀ
      have h6 (z : Cover I M) (hz : proj z ∈ j.target) : R (0, z) = c (proj z) • B z := by
        simp only [R, B, reading, ← (h1 _ hz).2.1, Matrix.mul_smul, Matrix.smul_mul]
      have h7 : R (0, y) ≠ 0 := by
        rw [h6 y hy, smul_ne_zero_iff_right (h1 _ hy).1.ne']
        have hu : IsUnit (T.cover.turn k y) := .of_mul_eq_one_right _
          (InstantonKnot.transpose_mul_of_mem (T.cover.turn_mem k y))
        rw [Ne, ((Matrix.isUnit_transpose _).2 hu).mul_left_eq_zero, hu.mul_right_eq_zero]
        exact hb.ne_zero _
      obtain ⟨i, m, him⟩ : ∃ i m, R (0, y) i m ≠ 0 := by
        by_contra! h8
        exact h7 (Matrix.ext h8)
      have h8 : ContinuousWithinAt (fun q : ℝ × Cover I M => R (0, q.2) i m) (Icc 0 1 ×ˢ regular)
          (s, y) := by
        have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
        have h9 := ContinuousWithinAt.comp (g := R) (f := fun q : ℝ × Cover I M => ((0 : ℝ), q.2))
          (s := Icc 0 1 ×ˢ regular) (x := (s, y)) (hP 0 h0)
          (continuous_const.prodMk continuous_snd).continuousWithinAt fun q hq => ⟨h0, hq.2⟩
        exact continuousWithinAt_pi.1 (continuousWithinAt_pi.1 h9 i) m
      have h9 : ContinuousWithinAt (fun q : ℝ × Cover I M => B q.2 i m) (Icc 0 1 ×ˢ regular)
          (s, y) :=
        (ContinuousAt.comp (f := Prod.snd) (x := (s, y))
          (continuousAt_pi.1 (continuousAt_pi.1 hbk i) m) continuousAt_snd).continuousWithinAt
      have h10 (z : Cover I M) (hz : proj z ∈ j.target) (h : R (0, z) i m ≠ 0) (t : ℝ) :
          T.cover.turn k z * a' t (proj z) * (T.cover.turn k z)ᵀ =
            (B z i m / R (0, z) i m) • R (t, z) := by
        rw [h6 z hz, Matrix.smul_apply, smul_eq_mul] at h ⊢
        rw [div_mul_cancel_right₀ (right_ne_zero_of_mul h), h2 t hz]
        simp only [R, reading, Matrix.mul_smul, Matrix.smul_mul]
      refine ((h9.div h8 him).smul (hP s hs)).congr_of_eventuallyEq ?_ (h10 y hy him s)
      filter_upwards [h8.eventually_ne him, mem_nhdsWithin_of_mem_nhds
        ((continuous_proj.comp continuous_snd).continuousAt.preimage_mem_nhds (x := (s, y))
          (j.open_target.mem_nhds hy))] with q hq hq' using h10 q.2 hq' hq q.1
    · have h6 : (j '' K)ᶜ ∈ 𝓝 (proj y) :=
        (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed.isOpen_compl.mem_nhds
          fun ⟨x, hx, h⟩ => hy (h ▸ j.map_source (hKj hx))
      refine ((ContinuousAt.comp (f := Prod.snd) (x := (s, y)) hbk continuousAt_snd).congr
        ?_).continuousWithinAt
      filter_upwards [(continuous_proj.comp continuous_snd).continuousAt.preimage_mem_nhds
        (x := (s, y)) h6] with q hq
      rw [h4 q.1 (z := proj q.2) hq]
      rfl
  · by_cases hz : z ∈ j.target
    · simp [h2 s hz, Matrix.transpose_mul, ha.transpose_eq _ hs, Matrix.mul_assoc]
    · exact (congrArg _ (if_neg hz)).trans ((hb.transpose_eq z).trans
        (congrArg _ (if_neg hz).symm))
  · by_cases hz : z ∈ j.target
    · have h6 := pfaffian_mul_mul_transpose (B := D z) (ha.transpose_eq (j.symm z) hs)
      have h7 := mul_nonneg (sq_nonneg (c z)⁻¹) (mul_nonneg (h5 hz).le (ha.nonneg (j.symm z) hs))
      simp only [h2 s hz, Matrix.smul_apply, smul_eq_mul]
      rw [← h6] at h7
      exact h7.trans_eq (by ring)
    · have h6 : a' s z = b z := if_neg hz
      rw [h6]
      exact hb.nonneg z
  · by_cases hz : z ∈ j.target
    · have hu : IsUnit (D z) := (Matrix.isUnit_iff_isUnit_det _).2 (h5 hz).ne'.isUnit
      rw [h2 s hz, smul_ne_zero_iff_right (inv_ne_zero (h1 z hz).1.ne'), Ne,
        ((Matrix.isUnit_transpose _).2 hu).mul_left_eq_zero, hu.mul_right_eq_zero]
      exact ha.ne_zero _ hs
    · have h6 : a' s z = b z := if_neg hz
      rw [h6]
      exact hb.ne_zero z
  · rw [h4 s hz, ← h4 0 hz]
    exact left_mem_segment ℝ _ _
  · have hz := j.map_source hx
    obtain ⟨d, hd, h6⟩ := (h1 _ hz).2.2
    have h7 := hd.symm
    rw [j.left_inv hx, j.symm_symm] at h7
    refine ⟨_, h7, (c (j x))⁻¹, inv_pos.2 (h1 _ hz).1, ?_⟩
    have hx' := h7.lift_mem_source
    have h8 : T'.cover.derivMatrix T.cover d.symm (lift x) * D (j x) = 1 := by
      rw [h6, ← h7.apply_lift, ← InstantonKnot.MetricFrame.derivMatrix_comp
        ((hd.contMDiffAt (d.map_target hx')).mdifferentiableAt (by simp))
        ((h7.contMDiffAt hx').mdifferentiableAt (by simp))]
      refine InstantonKnot.MetricFrame.derivMatrix_eq_one ?_
      filter_upwards [d.open_target.mem_nhds hx'] with y hy using d.right_inv hy
    have h9 := congrArg Matrix.transpose h8
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h9
    simp only [h2 s hz, j.left_inv hx, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, h9, mul_one]
    rw [← Matrix.mul_assoc, h8, one_mul]

end MetricFrame

end FurtherProofs.Orbifold

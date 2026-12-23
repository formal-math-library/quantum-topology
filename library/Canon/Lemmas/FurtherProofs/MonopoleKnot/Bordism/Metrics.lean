/-
Spin-c structures on bordisms with other metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Pull

/-!
# Bordisms with other metrics

A diffeomorphism carries the metric of one bordism to another one on the second, which has stretched
and turned frames.  So the spin-c structures of the bordisms correspond.  If the diffeomorphism is
the identity far out on the ends, the data at the ends stay the same.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsDiffeomorphism.exists_structure`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The rotations back. -/
private def SpinTurn.symm {M : Type*} [TopologicalSpace M] (A : SpinTurn M) : SpinTurn M where
  matrix x := (A.matrix x)ᵀ
  mem x := transpose_mem (A.mem x)
  measurable_matrix i j := A.measurable_matrix j i
  left x := star (A.left x)
  measurable_left := by
    borelize M ℍ[ℝ]
    exact continuous_star.measurable.comp A.measurable_left
  right x := star (A.right x)
  measurable_right := by
    borelize M ℍ[ℝ]
    exact continuous_star.measurable.comp A.measurable_right
  toQuaternion_mulVec x v := by
    have h1 := A.toQuaternion_mulVec x (WithLp.toLp 2 ((A.matrix x)ᵀ.mulVec v))
    have h2 : A.matrix x * (A.matrix x)ᵀ = 1 := transpose_mul_of_mem (transpose_mem (A.mem x))
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h1
    have h3 := Unitary.star_mul_self_of_mem (A.left x).2
    have h4 := Unitary.star_mul_self_of_mem (A.right x).2
    show toQuaternion _ = star (A.left x : ℍ[ℝ]) * toQuaternion v * star (star (A.right x : ℍ[ℝ]))
    rw [show toQuaternion v = _ from h1, star_star, mul_assoc (A.left x : ℍ[ℝ]), ← mul_assoc, h3,
      one_mul, mul_assoc, h4, mul_one]

/-- Combinations with two inverse matrices. -/
private theorem sum_smul_sum_smul_of_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : A * B = 1) (v : Fin 4 → V) (i : Fin 4) :
    ∑ l, A i l • ∑ q, B l q • v q = v i := by
  rw [← sum_mul_smul, h]
  simp [Matrix.one_apply]

section Agrees

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {j : OpenPartialHomeomorph M' M}

omit [FiniteDimensional ℝ E'] in
/-- The metric of a diffeomorphic manifold is a stretched one, up to rotations. -/
private theorem exists_stretch (h : T'.IsPositive T j) (hs : j.source = univ)
    (ht : j.target = univ) : ∃ (G : T.Stretch) (A : SpinTurn M), (∀ x, (G.toFun x).PosDef) ∧
      T'.IsIdentification ((T.stretch G).regauge A.matrix A.mem A.measurable_matrix) j ∧
      ∀ x, (∀ i, mfderiv I' I j x (T'.frame i x) = T.frame i (j x)) →
        G.toFun (j x) = 1 ∧ A.matrix (j x) = 1 ∧ A.left (j x) = 1 ∧ A.right (j x) = 1 := by
  have hs (x : M') : x ∈ j.source := hs ▸ mem_univ x
  have ht (x : M) : x ∈ j.target := ht ▸ mem_univ x
  have hj : IsLocalDiffeomorph I I' ∞ j.symm := fun x => ⟨⟨j.symm.toPartialEquiv, j.open_target,
    j.open_source, h.contMDiffOn_symm, h.contMDiffOn⟩, ht x, fun _ _ => rfl⟩
  have h1 := T'.isIdentification_pull hj (e := j.symm) fun _ _ => rfl
  obtain ⟨G, A, hG, hA, h2⟩ := exists_stretch_regauge ((h1.isPositive.trans h).of_eqOnSource
    (j' := .refl M) ⟨.symm (eq_univ_of_forall fun x => ⟨ht x, hs _⟩), fun x _ =>
      (j.right_inv (ht x)).symm⟩)
  refine ⟨G, A, hG, ?_, fun x hx => h2 _ fun i => ?_⟩
  · have h3 := (h1.symm.trivial (V := ℝ)).trans hA.trivial
    rw [OpenPartialHomeomorph.trans_refl] at h3
    exact h3.toIsIdentification
  · exact (h1.symm.mfderiv_frame i x (hs x)).symm.trans (hx i)

/-- Spin-c structures are carried along isometries. -/
private theorem exists_isIso_one (hs : j.source = univ) (S : SpincBundle T)
    (h : T'.IsIdentification T j) : ∃ S' : SpincStructure T', S'.bundle.IsIso S j 1 := by
  have hj : IsLocalDiffeomorph I' I ∞ j := fun x => ⟨⟨j.toPartialEquiv, j.open_source,
    j.open_target, h.contMDiffOn, h.contMDiffOn_symm⟩, hs ▸ mem_univ x, fun _ _ => rfl⟩
  refine ⟨⟨T.pull hj, MetricFrame.isIdentification_refl_iff.2 (funext₂ fun i x => ?_),
    S.pull hj⟩, S.isIso_pull hj fun _ _ => rfl⟩
  have hx : x ∈ j.source := hs ▸ mem_univ x
  rw [← h.mfderiv_symm_mfderiv hx ((T.pull hj).frame i x), T.mfderiv_frame_pull hj i x,
    ← h.mfderiv_frame i x hx, h.mfderiv_symm_mfderiv hx]

/-- Structures for a stretched and turned metric come from the given one. -/
private theorem exists_isIso_stretch_regauge {G : T.Stretch} {A : SpinTurn M}
    (S : SpincStructure ((T.stretch G).regauge A.matrix A.mem A.measurable_matrix)) :
    ∃ (S' : SpincStructure T) (G' : S'.frame.Stretch), G'.toFun = G.toFun ∧
      S.bundle.IsIso ((S'.bundle.stretch G').regauge A) (.refl M) 1 := by
  have hS := MetricFrame.isIdentification_refl_iff.1 S.isIdentification
  have hB : (S.frame.regauge A.symm.matrix A.symm.mem A.symm.measurable_matrix).frame =
      (T.stretch G).frame := funext₂ fun i x => by
    show ∑ l, (A.matrix x)ᵀ i l • S.frame.frame l x = _
    rw [hS]
    exact sum_smul_sum_smul_of_mul (transpose_mul_of_mem (A.mem x))
      (fun q => (T.stretch G).frame q x) i
  obtain ⟨G₂, hG₂⟩ := MetricFrame.exists_stretch_eq hB G.inv
  have hT : ((S.frame.regauge A.symm.matrix A.symm.mem A.symm.measurable_matrix).stretch
      G₂).frame = T.frame := funext₂ fun i x => by
    show ∑ l, G₂.toFun x i l • (S.frame.regauge _ _ _).frame l x = _
    rw [hB, hG₂]
    exact sum_smul_sum_smul_of_mul (Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit)
      (fun q => T.frame q x) i
  obtain ⟨G', hG'⟩ := MetricFrame.exists_stretch_eq hT G
  refine ⟨⟨_, MetricFrame.isIdentification_refl_iff.2 hT, (S.bundle.regauge A.symm).stretch G₂⟩, G',
    hG', MetricFrame.isIdentification_refl_iff.2 ?_, fun _ _ => norm_one, fun φ x _ => ?_⟩
  · rw [hS]
    funext i x
    show _ = ∑ l, A.matrix x i l • ∑ q, G'.toFun x l q • (MetricFrame.stretch _ G₂).frame q x
    rw [hG', hT]
    rfl
  · have h1 : ((((S.bundle.regauge A.symm).stretch G₂).stretch G').regauge A).plus.IsSmoothAt φ x ↔
        S.bundle.plus.IsSmoothAt (fun y => star (star (A.left y : ℍ[ℝ])) *
          (star (A.left y : ℍ[ℝ]) * φ y)) x := Iff.rfl
    refine .trans (Eq.to_iff (congrArg (S.bundle.plus.IsSmoothAt · x) (funext fun y => ?_))) h1.symm
    rw [star_star, ← mul_assoc, Unitary.mul_star_self_of_mem (A.left y).2, one_mul]
    exact phase_one _

variable {G : T.Stretch} {A : SpinTurn M}

/-- The structure `S'` is `S` for another metric, in turned frames. -/
private def IsStretched (G : T.Stretch) (A : SpinTurn M) (j : OpenPartialHomeomorph M' M)
    (S' : SpincStructure T') (S : SpincStructure T) : Prop :=
  ∃ (G' : S.frame.Stretch) (g : M' → ℂ), G'.toFun = G.toFun ∧
    S'.bundle.IsIso ((S.bundle.stretch G').regauge A) j g

private theorem exists_isStretched (hs : j.source = univ)
    (hA : T'.IsIdentification ((T.stretch G).regauge A.matrix A.mem A.measurable_matrix) j)
    (S : SpincStructure T) : ∃ S' : SpincStructure T', IsStretched G A j S' S := by
  have hS := MetricFrame.isIdentification_refl_iff.1 S.isIdentification
  obtain ⟨G', hG'⟩ := MetricFrame.exists_stretch_eq hS G
  obtain ⟨S', hS'⟩ := exists_isIso_one hs ((S.bundle.stretch G').regauge A)
    ⟨hA.1, hA.2, fun i x hx => (hA.3 i x hx).trans (by
      show _ = ∑ l, A.matrix (j x) i l • ∑ q, G'.toFun (j x) l q • S.frame.frame q (j x)
      rw [hG', hS]
      rfl)⟩
  exact ⟨S', G', 1, hG', hS'⟩

private theorem exists_isStretched_right (ht : j.target = univ)
    (hA : T'.IsIdentification ((T.stretch G).regauge A.matrix A.mem A.measurable_matrix) j)
    (S' : SpincStructure T') : ∃ S : SpincStructure T, IsStretched G A j S' S := by
  obtain ⟨S₁, h1⟩ := exists_isIso_one (j := j.symm) ht S'.bundle (S'.isIdentification_frame hA.symm)
  obtain ⟨S, G', hG', h2⟩ := exists_isIso_stretch_regauge S₁
  have h3 := h1.symm.trans h2
  rw [OpenPartialHomeomorph.trans_refl] at h3
  exact ⟨S, G', _, hG', h3⟩

/-- Isomorphisms do not depend on the metric. -/
private theorem IsStretched.isIso_iff (hs : j.source = univ) (ht : j.target = univ)
    {S₁' S₂' : SpincStructure T'} {S₁ S₂ : SpincStructure T} (h₁ : IsStretched G A j S₁' S₁)
    (h₂ : IsStretched G A j S₂' S₂) : (∃ g, S₁'.bundle.IsIso S₂'.bundle (.refl M') g) ↔
      ∃ g, S₁.bundle.IsIso S₂.bundle (.refl M) g := by
  have hs (x : M') : x ∈ j.source := hs ▸ mem_univ x
  have ht (x : M) : x ∈ j.target := ht ▸ mem_univ x
  obtain ⟨G₁, g₁, hG₁, hg₁⟩ := h₁
  obtain ⟨G₂, g₂, hG₂, hg₂⟩ := h₂
  have h1 (g : M → ℂ) := isIso_stretch_regauge_iff (S' := S₁.bundle) (S := S₂.bundle) (A := A)
    (g := g) isOpen_univ ((MetricFrame.isIdentification_refl_iff.1 S₁.isIdentification).trans
      (MetricFrame.isIdentification_refl_iff.1 S₂.isIdentification).symm) (hG₁.trans hG₂.symm)
  rw [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h1
  refine ⟨fun ⟨g, hg⟩ => ⟨_, (h1 _).1 ((hg₁.symm.trans (hg.trans hg₂)).mono (fun x _ =>
    ⟨ht x, trivial, hs _⟩) fun x _ => (j.right_inv (ht x)).symm)⟩, fun ⟨g, hg⟩ => ⟨_,
      (hg₁.trans (((h1 g).2 hg).trans hg₂.symm)).mono (fun x _ => ⟨hs x, trivial, ht _⟩)
        fun x _ => (j.left_inv (hs x)).symm⟩⟩

/-- Structures which are isomorphic on a part of a neck have the same field. -/
private theorem hasField_of_isIso {S' : SpincBundle T'} {S : SpincBundle T} {g : M' → ℂ}
    (h : S'.IsIso S j g) {Y : FramedSlice} {c' : OpenPartialHomeomorph (ℝ × Y.Slice) M'}
    {c : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O s : Set ℝ} (hO : O.OrdConnected)
    (hc : c.source = O ×ˢ univ) (h1 : Y.metric.cylinder.IsIdentification T c) (hs : IsOpen s)
    (hsO : (s ∩ O).Nonempty)
    (hj : ∀ p ∈ c.source, p.1 ∈ s → p ∈ c'.source ∧ c' p ∈ j.source ∧ c p = j (c' p))
    {v : (y : Y.Slice) → TangentSpace (𝓡 3) y} (hv : S'.HasField c' v) : S.HasField c v := by
  obtain ⟨hv, h0, f, hf⟩ := hv
  exact .of_restrOpen hO hc h1 hs hsO ⟨hv, h0, _, (hf.trans h).mono
    (fun p hp => ⟨(hj p hp.1 hp.2).1, (hj p hp.1 hp.2).2.1⟩) fun p hp => (hj p hp.1 hp.2).2.2⟩

/-- Far out on an end nothing is stretched or turned, and the fields are the same. -/
private theorem IsStretched.hasField_iff {S' : SpincStructure T'} {S : SpincStructure T}
    (h : IsStretched G A j S' S) (hs : j.source = univ)
    (h1 : ∀ x, (∀ i, mfderiv I' I j x (T'.frame i x) = T.frame i (j x)) →
      G.toFun (j x) = 1 ∧ A.matrix (j x) = 1 ∧ A.left (j x) = 1 ∧ A.right (j x) = 1)
    {Y : FramedSlice} {ε r : ℝ} (hε : ε * ε = 1) {e' : Y.EndOf T' ε} {e : Y.EndOf T ε}
    (hr : 0 ≤ r) (hj : ∀ p, r < ε * p.1 → j (e'.map p) = e.map p)
    {v : (y : Y.Slice) → TangentSpace (𝓡 3) y} :
    S'.bundle.HasField e'.map v ↔ S.bundle.HasField e.map v := by
  have hs (x : M') : x ∈ j.source := hs ▸ mem_univ x
  obtain ⟨G', g, hG', hg⟩ := h
  have ho : IsOpen {t : ℝ | r < ε * t} := isOpen_lt continuous_const (continuous_const_mul ε)
  have hO : {t : ℝ | 0 < ε * t}.OrdConnected := ⟨fun a ha b hb t ht => by
    rcases le_total 0 ε with h0 | h0
    · exact ha.trans_le (mul_le_mul_of_nonneg_left ht.1 h0)
    · exact hb.trans_le (mul_le_mul_of_nonpos_left ht.2 h0)⟩
  have hne : ({t : ℝ | r < ε * t} ∩ {t | 0 < ε * t}).Nonempty := ⟨ε * (r + 1), by
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, ← mul_assoc, hε]
    constructor <;> linarith⟩
  have h2 (p : ℝ × Y.Slice) (hp : r < ε * p.1) : p ∈ e'.map.source ∧ p ∈ e.map.source :=
    ⟨(e'.mem_source_map p).2 (hr.trans_lt hp), (e.mem_source_map p).2 (hr.trans_lt hp)⟩
  have h3 := (e'.isIdentification.symm.trivial (V := ℝ)).trans e.isIdentification.trivial
  have h4 (p : ℝ × Y.Slice) (hp : r < ε * p.1) (i : Fin 4) :
      mfderiv I' I j (e'.map p) (T'.frame i (e'.map p)) = T.frame i (j (e'.map p)) := by
    have h5 : e'.map.symm.trans e.map =ᶠ[𝓝 (e'.map p)] j := by
      filter_upwards [(e'.map.isOpen_inter_preimage_symm (ho.preimage continuous_fst)).mem_nhds
        ⟨e'.map.map_source (h2 p hp).1, by rwa [mem_preimage, e'.map.left_inv (h2 p hp).1]⟩]
        with y hy
      exact (hj _ hy.2).symm.trans (congrArg j (e'.map.right_inv hy.1))
    have h6 := h3.mfderiv_frame i (e'.map p) ⟨e'.map.map_source (h2 p hp).1,
      (congrArg (· ∈ e.map.source) (e'.map.left_inv (h2 p hp).1)).mpr (h2 p hp).2⟩
    rw [h5.mfderiv_eq] at h6
    exact h6.trans (congrArg (fun y => (T.frame i y : E)) h5.self_of_nhds)
  have hD := e.map.isOpen_inter_preimage_symm (ho.preimage (continuous_fst (Y := Y.Slice)))
  have h5 : S.bundle.IsIso ((S.bundle.stretch G').regauge A) (.ofSet _ hD) 1 :=
    .of_isIdentification (isIdentification_stretch_regauge hD fun x hx => by
      have h6 := h1 _ (h4 _ hx.2)
      rwa [hj _ hx.2, e.map.right_inv hx.1, ← hG'] at h6).1
  have h6 (p : ℝ × Y.Slice) (hp : r < ε * p.1) :
      e.map p ∈ e.map.target ∩ e.map.symm ⁻¹' (Prod.fst ⁻¹' {t | r < ε * t}) :=
    ⟨e.map.map_source (h2 p hp).2, by rwa [mem_preimage, e.map.left_inv (h2 p hp).2]⟩
  have h7 {F : Set (ℝ × Y.Slice)} (hF : ∀ p, p ∈ F ↔ 0 < ε * p.1) :
      F = {t : ℝ | 0 < ε * t} ×ˢ univ := Set.ext fun p => (hF p).trans (and_iff_left trivial).symm
  constructor
  · exact hasField_of_isIso (hg.trans h5.symm) hO (h7 e.mem_source_map)
      (S.isIdentification_frame e.isIdentification) ho hne fun p _ hp => ⟨(h2 p hp).1,
        ⟨hs _, (congrArg (· ∈ e.map.target ∩ _) (hj p hp)).mpr (h6 p hp)⟩, (hj p hp).symm⟩
  · exact hasField_of_isIso (h5.trans hg.symm) hO (h7 e'.mem_source_map)
      (S'.isIdentification_frame e'.isIdentification) ho hne fun p _ hp => ⟨(h2 p hp).2,
        ⟨h6 p hp, (congrArg (· ∈ j.target) (hj p hp)).mp (j.map_source (hs _))⟩,
        (j.left_inv (hs _)).symm.trans (congrArg j.symm (hj p hp))⟩

end Agrees

/-- **Other metrics.**  A diffeomorphism of bordisms which is the identity far out on the ends
carries the spin-c structures along. -/
theorem Bordism.IsDiffeomorphism.exists_structure {m n : ℕ} {Y : Fin m → FramedSlice}
    {Y' : Fin n → FramedSlice} {X X' : Bordism Y Y'} {j : OpenPartialHomeomorph X.Space X'.Space}
    (h : X.IsDiffeomorphism X' j) (N : ∀ i, (Y i).FloerData) (N' : ∀ i, (Y' i).FloerData) :
    ∃ F : X'.Structure N N' → X.Structure N N', (∀ S, (F S).bundle.AgreesAlong S.bundle j) ∧
      (∀ S S' : X'.Structure N N', (F S).IsEquiv (F S') ↔ S.IsEquiv S') ∧
      ∀ S : X.Structure N N', ∃ S', S.IsEquiv (F S') := by
  obtain ⟨G, A, hG, hA, h1⟩ := exists_stretch h.toIsPositive h.source_eq h.target_eq
  have hin {S' : SpincStructure X.frame} {S : SpincStructure X'.frame}
      (hS : IsStretched G A j S' S) (i : Fin m) :
      S'.bundle.HasField (X.incoming i).map (N i).field ↔
        S.bundle.HasField (X'.incoming i).map (N i).field := by
    obtain ⟨r, hr, hj⟩ := h.exists_incoming i
    exact hS.hasField_iff h.source_eq h1 (by norm_num) hr fun p hp => hj p (by linarith)
  have hout {S' : SpincStructure X.frame} {S : SpincStructure X'.frame}
      (hS : IsStretched G A j S' S) (i : Fin n) :
      S'.bundle.HasField (X.outgoing i).map (N' i).field ↔
        S.bundle.HasField (X'.outgoing i).map (N' i).field := by
    obtain ⟨r, hr, hj⟩ := h.exists_outgoing i
    exact hS.hasField_iff h.source_eq h1 (by norm_num) hr fun p hp => hj p (by linarith)
  choose F hF using exists_isStretched (T' := X.frame) h.source_eq hA
  refine ⟨fun S => ⟨F S.toSpincStructure, fun i => (hin (hF _) i).2 (S.incoming i),
    fun i => (hout (hF _) i).2 (S.outgoing i)⟩, fun S => ?_, fun S S' =>
      (hF _).isIso_iff h.source_eq h.target_eq (hF _), fun S => ?_⟩
  · obtain ⟨G', g, hG', hg⟩ := hF S.toSpincStructure
    exact ⟨G', A, g, fun x => hG' ▸ hG x, hg⟩
  · obtain ⟨S', hS'⟩ := exists_isStretched_right h.target_eq hA S.toSpincStructure
    exact ⟨⟨S', fun i => (hin hS' i).1 (S.incoming i), fun i => (hout hS' i).1 (S.outgoing i)⟩,
      (hS'.isIso_iff h.source_eq h.target_eq (hF S')).2
        ⟨1, .of_isIdentification (MetricBundle.isIdentification_refl _)⟩⟩

end FurtherProofs.MonopoleKnot

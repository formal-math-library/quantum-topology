/-
The Pontryagin number of a framing is the same for homotopic framings.
-/
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.StandardFraming.Smoothing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TriangularFactors
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Homotopic framings have the same Pontryagin number

A homotopy of framings of a closed three-manifold is a path of maps into the matrices of positive
determinant.  Smooth maps close to one point of the path differ by a change of frame with positive
leading minors, so the framings which they define have the same Pontryagin numbers; and what is
close to one point of the path is close to its neighbours.

## Main results

* `FurtherProofs.KuperbergFramed.isFramingNumber_of_framingHomotopic`: homotopic smooth framings
  have the same Pontryagin numbers.
* `FurtherProofs.KuperbergFramed.exists_smooth_framingHomotopic`: every framing is homotopic to
  a smooth one.
-/

open Set Filter Module Manifold Manifold3.KKT Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The ends of a segment. -/
theorem segment_ends {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    (1 - ((0 : unitInterval) : ℝ)) • a + ((0 : unitInterval) : ℝ) • b = a ∧
      (1 - ((1 : unitInterval) : ℝ)) • a + ((1 : unitInterval) : ℝ) • b = b := by
  simp

/-- Pairs of positive endomorphisms whose quotient has positive leading minors. -/
def closePairs : Set (EndThree × EndThree) :=
  {P | 0 < P.1.det ∧ 0 < P.2.det ∧ Ring.inverse P.1 * P.2 ∈ positiveMinors}

/-- The determinant is continuous. -/
theorem continuous_det : Continuous fun X : EndThree => X.det := by
  simp only [← det_endMatrix, Matrix.det_fin_three]
  have := continuous_endMatrix
  fun_prop

/-- A positive endomorphism is a unit. -/
theorem isUnit_of_det_pos {X : EndThree} (h : 0 < X.det) : IsUnit X :=
  ContinuousLinearMap.isUnit_iff_bijective.2 (bijective_of_det_pos h)

/-- The pairs form an open set. -/
theorem isOpen_closePairs : IsOpen closePairs := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨B, C⟩ ⟨hB, hC, hm⟩
  have h1 : ∀ᶠ P : EndThree × EndThree in 𝓝 (B, C), 0 < P.1.det :=
    (continuous_det.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hB)
  have h2 : ∀ᶠ P : EndThree × EndThree in 𝓝 (B, C), 0 < P.2.det :=
    (continuous_det.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hC)
  have h3 : ContinuousAt (fun P : EndThree × EndThree => Ring.inverse P.1 * P.2) (B, C) := by
    obtain ⟨u, rfl⟩ := isUnit_of_det_pos hB
    exact ((NormedRing.inverse_continuousAt u).comp (x := ((u : EndThree), C))
      continuousAt_fst).mul continuousAt_snd
  filter_upwards [h1, h2, h3.eventually (isOpen_positiveMinors.mem_nhds hm)] with P a b c
  exact ⟨a, b, c⟩

/-- The segment between two continuous maps is continuous. -/
theorem continuous_segment {X : Type*} [TopologicalSpace X] {g h : X → EndThree}
    (hg : Continuous g) (hh : Continuous h) :
    Continuous fun q : unitInterval × X => (1 - (q.1 : ℝ)) • g q.2 + (q.1 : ℝ) • h q.2 := by
  have h1 : Continuous fun q : unitInterval × X => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub h1).smul (hg.comp continuous_snd)).add
    (h1.smul (hh.comp continuous_snd))

/-- The end of a segment of positive endomorphisms is positive. -/
theorem det_pos_of_segment {X : Type*} {g h : X → EndThree}
    (hseg : ∀ (t : unitInterval) x, 0 < ((1 - (t : ℝ)) • g x + (t : ℝ) • h x).det) (x : X) :
    0 < (h x).det := by
  have h4 := hseg 1 x
  rwa [(segment_ends (g x) (h x)).2] at h4

/-- Near a compact set of positive endomorphisms all pairs are close. -/
theorem exists_forall_mem_closePairs {K : Set EndThree} (hK : IsCompact K)
    (hdet : ∀ A ∈ K, 0 < A.det) :
    ∃ ε > 0, ∀ A ∈ K, ∀ B C, dist B A < ε → dist C A < ε → (B, C) ∈ closePairs := by
  obtain ⟨ε, hε, h⟩ := (hK.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open
    isOpen_closePairs (by
      rintro _ ⟨A, hA, rfl⟩
      have h1 : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A (isUnit_of_det_pos (hdet A hA))
      exact ⟨hdet A hA, hdet A hA, by simpa [h1] using one_mem_positiveMinors⟩)
  exact ⟨ε, hε, fun A hA B C hB hC => h (mem_thickening_iff.2 ⟨(A, A), ⟨A, hA, rfl⟩, by
    simpa [Prod.dist_eq] using ⟨hB, hC⟩⟩)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {τ τ' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {g h : M → EndThree}

/-- The change between a framing and a continuous family of frames is continuous. -/
theorem continuous_frameRatio {X : Type*} [TopologicalSpace X]
    {G : X → (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hG : Continuous fun q : (X × M) × VecThree =>
      (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) (hτ : IsFraming o τ) :
    Continuous fun q : X × M => frameRatio τ (G q.1) q.2 := by
  rw [continuous_clm_apply]
  intro v
  simp only [frameRatio_apply]
  exact hτ.continuous_symm.comp (hG.comp (continuous_id.prodMk continuous_const))

/-- A frame with continuous vectors and of the given orientation is a framing. -/
theorem isFraming_of_continuous {σ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hσ : ∀ i, Continuous fun x =>
      (⟨x, σ x (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M))
    (ho : ∀ x, _root_.Orientation.map (Fin (finrank ℝ VecThree)) (σ x)
      ((Orientation.euclidean 3).toFun 0) = o.toFun x) : IsFraming o σ := by
  refine ⟨?_, ho⟩
  have hc : ∀ i : Fin 3, Continuous fun q : M × VecThree => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have hv : ∀ i, Continuous fun q : M × VecThree =>
      (⟨q.1, σ q.1 (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M) := fun i =>
    (hσ i).comp continuous_fst
  have h1 := Bundle.continuous_totalSpace_smul_add_smul continuous_fst (continuous_const (y := 1))
    (hc 2) (Bundle.continuous_totalSpace_smul_add_smul continuous_fst (hc 0) (hc 1) (hv 0) (hv 1))
    (hv 2)
  refine h1.congr fun q => ?_
  have h2 : q.2 = q.2 0 • EuclideanSpace.single 0 (1 : ℝ) + q.2 1 • EuclideanSpace.single 1 1 +
      q.2 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  have h3 : σ q.1 q.2 = q.2 0 • σ q.1 (EuclideanSpace.single 0 1) +
      q.2 1 • σ q.1 (EuclideanSpace.single 1 1) + q.2 2 • σ q.1 (EuclideanSpace.single 2 1) := by
    conv_lhs => rw [h2]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
  rw [h3, one_smul]

/-- A path of positive changes of a framing is a homotopy of framings. -/
theorem framingHomotopic_frameMul (hτ : IsFraming o τ) {k : unitInterval × M → EndThree}
    (hk : Continuous k) (hdet : ∀ q, 0 < (k q).det) :
    FramingHomotopic o (frameMul τ fun x => k (0, x)) (frameMul τ fun x => k (1, x)) := by
  refine ⟨fun t => frameMul τ fun x => k (t, x), ?_, fun t =>
    isFraming_frameMul hτ (hk.comp (Continuous.prodMk_right t)) fun x => hdet (t, x), rfl, rfl⟩
  have h1 : Continuous fun q : (unitInterval × M) × VecThree => k q.1 q.2 :=
    (hk.comp continuous_fst).clm_apply continuous_snd
  refine (hτ.1.comp ((continuous_snd.comp continuous_fst).prodMk h1)).congr fun q => ?_
  simp only [Function.comp_apply]
  rw [frameMul_apply (M := M) τ (fun x => k (q.1.1, x)) (bijective_of_det_pos (hdet q.1))]

/-- Homotopic framings changed by one positive map are homotopic. -/
theorem framingHomotopic_frameMul_const (hτ : FramingHomotopic o τ τ') (hg : Continuous g)
    (hdet : ∀ x, 0 < (g x).det) : FramingHomotopic o (frameMul τ g) (frameMul τ' g) := by
  obtain ⟨G, hG, hfr, rfl, rfl⟩ := hτ
  refine ⟨fun t => frameMul (G t) g, ?_, fun t => isFraming_frameMul (hfr t) hg hdet, rfl, rfl⟩
  have h2 : Continuous fun q : (unitInterval × M) × VecThree => g q.1.2 q.2 :=
    (hg.comp (continuous_snd.comp continuous_fst)).clm_apply continuous_snd
  refine (hG.comp (continuous_fst.prodMk h2)).congr fun q => ?_
  simp only [Function.comp_apply]
  rw [frameMul_apply (M := M) (G q.1.1) g (bijective_of_det_pos (hdet q.1.2))]

/-- A segment of positive changes of a framing is a homotopy of framings. -/
theorem framingHomotopic_frameMul_segment (hτ : IsFraming o τ) (hg : Continuous g)
    (hh : Continuous h)
    (hseg : ∀ (t : unitInterval) x, 0 < ((1 - (t : ℝ)) • g x + (t : ℝ) • h x).det) :
    FramingHomotopic o (frameMul τ g) (frameMul τ h) := by
  have hpath := framingHomotopic_frameMul hτ (continuous_segment hg hh) fun q => hseg q.1 q.2
  have h2 : (fun x => (1 - ((0 : unitInterval) : ℝ)) • g x +
      ((0 : unitInterval) : ℝ) • h x) = g := funext fun x => (segment_ends _ _).1
  have h3 : (fun x => (1 - ((1 : unitInterval) : ℝ)) • g x +
      ((1 : unitInterval) : ℝ) • h x) = h := funext fun x => (segment_ends _ _).2
  simp only [h2, h3] at hpath
  exact hpath

variable [T2Space M] [CompactSpace M]

/-- Close smooth changes of a framing give the same Pontryagin numbers. -/
theorem isFramingNumber_frameMul_of_close (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ h) (hc : ∀ x, (g x, h x) ∈ closePairs) {p : ℝ}
    (hp : IsFramingNumber o (frameMul τ g) p) : IsFramingNumber o (frameMul τ h) p := by
  have hu : ∀ x, IsUnit (g x) := fun x => isUnit_of_det_pos (hc x).1
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ fun x => Ring.inverse (g x) * h x := by
    have hi : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ fun x => Ring.inverse (g x) := fun x => by
      obtain ⟨u, hu'⟩ := hu x
      have h1 : ContDiffAt ℝ ∞ (Ring.inverse : EndThree → EndThree) (g x) :=
        hu' ▸ contDiffAt_ringInverse ℝ u
      exact h1.contMDiffAt.comp x (hg x)
    exact hi.clm_comp hh
  have h1 := isFramingNumber_frameMul_of_mem hs (fun x => (hc x).2.2) hp
  rw [frameMul_frameMul (fun x => bijective_of_det_pos (hc x).1)
    fun x => bijective_of_det_pos (hc x).2.2.2.2] at h1
  have h2 : (fun x => g x * (Ring.inverse (g x) * h x)) = h := funext fun x => by
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hu x), one_mul]
  rwa [h2] at h1

/-- **Homotopic smooth framings have the same Pontryagin numbers.** -/
theorem isFramingNumber_of_framingHomotopic (hh : FramingHomotopic o τ τ')
    (hτ' : IsLocalFrameOn (𝓡 3) VecThree ∞ (fun i x => τ' x (EuclideanSpace.single i 1)) univ)
    {p : ℝ} (hp : IsFramingNumber o τ p) : IsFramingNumber o τ' p := by
  obtain ⟨G, hG, hfr, h0, h1⟩ := hh
  have hτ : IsFraming o τ := hp.1
  have hc := continuous_frameRatio hG hτ
  have hdet : ∀ (t : unitInterval) (x : M), 0 < (frameRatio τ (G t) x).det := fun t x =>
    det_frameRatio_pos (hτ.2 x) ((hfr t).2 x)
  obtain ⟨ε, hε, hclose⟩ := exists_forall_mem_closePairs (isCompact_range hc) (by
    rintro _ ⟨q, rfl⟩
    exact hdet q.1 q.2)
  have hclose' : ∀ (t : unitInterval) (x : M) B C, dist B (frameRatio τ (G t) x) < ε →
      dist C (frameRatio τ (G t) x) < ε → (B, C) ∈ closePairs := fun t x B C =>
    hclose _ ⟨(t, x), rfl⟩ B C
  -- the points of the path near which all smooth maps give the number
  let A : Set unitInterval := {t | ∀ h : M → EndThree, ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ h →
    (∀ x, dist (h x) (frameRatio τ (G t) x) < ε) → IsFramingNumber o (frameMul τ h) p}
  have hnear : ∀ t : unitInterval, ∀ᶠ s in 𝓝 t, ∀ x : M,
      dist (frameRatio τ (G s) x) (frameRatio τ (G t) x) < ε / 2 := fun t => by
    have h2 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t) (K := (univ : Set M))
      (P := fun s x => dist (frameRatio τ (G s) x) (frameRatio τ (G t) x) < ε / 2) fun x _ => by
        have h3 : Continuous fun q : unitInterval × M =>
            dist (frameRatio τ (G q.1) q.2) (frameRatio τ (G t) q.2) :=
          hc.dist (hc.comp (continuous_const.prodMk continuous_snd))
        refine h3.continuousAt.eventually (gt_mem_nhds ?_)
        simpa using half_pos hε
    simpa using h2
  have hstep : ∀ s t : unitInterval,
      (∀ x : M, dist (frameRatio τ (G s) x) (frameRatio τ (G t) x) < ε / 2) →
      t ∈ A → s ∈ A := fun s t hst ht h' hh' hc' => by
    obtain ⟨k, hk, -⟩ := (hc.comp (Continuous.prodMk_right s)).exists_contMDiff_approx (𝓡 3) ⊤
      (ε := fun _ => ε / 2) continuous_const fun _ => half_pos hε
    refine isFramingNumber_frameMul_of_close k.contMDiff hh' (fun x => hclose' s x _ _
      ((hk x).trans (half_lt_self hε)) (hc' x)) (ht k k.contMDiff fun x => ?_)
    calc dist (k x) (frameRatio τ (G t) x)
        ≤ dist (k x) (frameRatio τ (G s) x) +
          dist (frameRatio τ (G s) x) (frameRatio τ (G t) x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hk x) (hst x)
      _ = ε := add_halves ε
  have hclopen : IsClopen A := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [hnear t] with s hs hsA
      exact ht (hstep t s (fun x => by rw [dist_comm]; exact hs x) hsA)
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [hnear t] with s hs
      exact hstep s t hs ht
  have h0A : (0 : unitInterval) ∈ A := fun h' hh' hc' => by
    have h2 : frameRatio τ (G 0) = fun _ => 1 := funext fun x => by
      rw [h0]
      ext v : 1
      simp [frameRatio_apply]
    refine isFramingNumber_frameMul_of_close (g := fun _ => 1) contMDiff_const hh'
      (fun x => hclose' 0 x _ _ ?_ (hc' x)) ?_
    · rw [h2]
      simpa using hε
    · have h3 : frameMul τ (fun _ => 1) = τ := funext fun x => frameMul_eq_self rfl
      rwa [h3]
  have h1A : (1 : unitInterval) ∈ A := (hclopen.eq_univ ⟨0, h0A⟩) ▸ mem_univ _
  have h4 := h1A (frameRatio τ τ') (fun x => contMDiffAt_frameRatio hp.2.1 hτ' isOpen_univ
    (mem_univ x)) fun x => by simpa [h1] using hε
  rwa [frameMul_frameRatio] at h4

omit [CompactSpace M] in
/-- A positive change with values in a compact set is joined by a segment of positive changes to a
smooth one, which is equal to it on a closed set near which it is smooth. -/
theorem exists_smooth_segment [SigmaCompactSpace M] (hg : Continuous g)
    {C : Set EndThree} (hC : IsCompact C) (hgC : ∀ x, g x ∈ C) (hdet : ∀ A ∈ C, 0 < A.det)
    {S U : Set M} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hgU : ContMDiffOn (𝓡 3) 𝓘(ℝ, EndThree) ∞ g U) :
    ∃ h : M → EndThree, ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ h ∧ EqOn h g S ∧
      ∀ (t : unitInterval) x, 0 < ((1 - (t : ℝ)) • g x + (t : ℝ) • h x).det := by
  obtain ⟨ε, hε, hclose⟩ := hC.exists_thickening_subset_open
    (isOpen_lt continuous_const continuous_det) hdet
  obtain ⟨h, hh, hSh, -⟩ := hg.exists_contMDiff_approx_and_eqOn (𝓡 3) ⊤ (ε := fun _ => ε)
    continuous_const (fun _ => hε) hS hU hgU
  refine ⟨h, h.contMDiff, hSh, fun t x => hclose (mem_thickening_iff.2 ⟨g x, hgC x, ?_⟩)⟩
  have h1 : (1 - (t : ℝ)) • g x + (t : ℝ) • h x ∈ ball (g x) ε :=
    convex_ball _ _ (mem_ball_self hε) (mem_ball.2 (hh x)) (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  exact mem_ball.1 h1

/-- **Every framing is homotopic to a smooth one.** -/
theorem exists_smooth_framingHomotopic [PreconnectedSpace M] (hτ : IsFraming o τ) :
    ∃ σ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x, FramingHomotopic o τ σ ∧
      IsLocalFrameOn (𝓡 3) VecThree ∞ (fun i x => σ x (EuclideanSpace.single i 1)) univ := by
  obtain ⟨σ, hσ, ho⟩ := exists_smooth_positive_frame o
    (fun x => ((τ x).symm : TangentSpace (𝓡 3) x →ₗ[ℝ] VecThree))
    (fun x => (τ x).symm.bijective) hτ.continuous_symm
  have hσf : IsFraming o σ := isFraming_of_continuous (fun i => (hσ _).continuous) ho
  have hσl : IsLocalFrameOn (𝓡 3) VecThree ∞ (fun i x => σ x (EuclideanSpace.single i 1)) univ :=
    { linearIndependent := fun {x} _ => by
        have hb := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)).linearIndependent
        convert! hb using 2 with i
        simp
      generating := fun {x} _ => by
        have hb := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)).span_eq
        refine le_of_eq (hb.symm.trans ?_)
        congr 1
        ext v
        simp
      contMDiffOn := fun i => (hσ _).contMDiffOn }
  -- the change from the smooth frame to the framing, and a smooth map close to it
  have hc : Continuous (frameRatio σ τ) :=
    (continuous_frameRatio (X := Unit) (G := fun _ => τ) (hτ.1.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) hσf).comp
      (Continuous.prodMk_right ())
  obtain ⟨h, hh, -, hseg⟩ := exists_smooth_segment hc (isCompact_range hc) mem_range_self (by
      rintro _ ⟨x, rfl⟩
      exact det_frameRatio_pos (ho x) (hτ.2 x)) isClosed_empty (mem_nhdsSet_empty (s := ∅))
    contMDiffOn_empty
  refine ⟨frameMul σ h, ?_, isLocalFrameOn_frameMul σ hσl hh
    fun x => bijective_of_det_pos (det_pos_of_segment hseg x)⟩
  have hpath := framingHomotopic_frameMul_segment hσf hc hh.continuous hseg
  rwa [frameMul_frameRatio] at hpath

end FurtherProofs.KuperbergFramed

end

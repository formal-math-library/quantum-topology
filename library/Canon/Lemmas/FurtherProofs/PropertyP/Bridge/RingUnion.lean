/-
Flat connections on unions of two halves of rings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuarterShell
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingHull
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPush
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingSides
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.JoinedFrames
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SideFrames
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TubeFrame

/-!
# Flat connections on unions of halves of rings

Two halves of coverings of a ring are put together to a twisted space.  One covering has two sides
near odd tori, and the other one is pushed to one of the sides.  So every flat connection on the
space is carried to zero by a gauge transformation with two values.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isDoubleGauge_of_ringHull`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A₀ A₁ : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A₀ c} {R : TwistedHalf f' A₁ c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}
  {A : Fin 4 → X → ℍ[ℝ]} {F₁ F₂ : RingHole} {m : ℕ} {s : smoothRing.piece m → ℝ}
  {y : smoothRing.piece m → N} {v w : ℂ × ℂ → ℝ}

/-- Near the boundary of the ring the covering is cut into two connected parts. -/
private theorem isPreconnected_halfShell (m : ℕ)
    (hv : (∀ q, v q = q.2.im) ∨ ∀ q, v q = Real.log ‖q.1‖) (ε : ℤˣ) :
    IsPreconnected {x : smoothRing.piece m |
      4 < ringHeight (smoothRing.base m x) ∧ 0 ≤ (ε : ℤ) * v (smoothRing.base m x)} := by
  obtain ⟨x₀, h4, h0, h0'⟩ := exists_mem_quarterShell m
  have h1 (ε : ℤˣ) : ((ε : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast Int.units_coe_mul_self ε ▸ sq (ε : ℤ)
  have h2 (r : ℝ) : 0 ≤ ((1 : ℤˣ) : ℤ) * r ∨ 0 ≤ ((-1 : ℤˣ) : ℤ) * r := by
    simpa using le_total 0 r
  rcases hv with hv | hv
  · convert (isPreconnected_quarterShell m (h1 ε) (h1 1)).union x₀ ?_ ?_
      (isPreconnected_quarterShell m (h1 ε) (h1 (-1))) using 1
    · ext x
      constructor
      · rintro ⟨h3, h5⟩
        rw [hv] at h5
        exact (h2 (Real.log ‖(smoothRing.base m x).1‖)).imp (⟨h3, h5, ·⟩) (⟨h3, h5, ·⟩)
      · rintro (h3 | h3) <;> exact ⟨h3.1, (hv _).symm ▸ h3.2.1⟩
    all_goals exact ⟨h4, by simp [h0], by simp [h0']⟩
  · convert (isPreconnected_quarterShell m (h1 1) (h1 ε)).union x₀ ?_ ?_
      (isPreconnected_quarterShell m (h1 (-1)) (h1 ε)) using 1
    · ext x
      constructor
      · rintro ⟨h3, h5⟩
        rw [hv] at h5
        exact (h2 (smoothRing.base m x).2.im).imp (⟨h3, ·, h5⟩) (⟨h3, ·, h5⟩)
      · rintro (h3 | h3) <;> exact ⟨h3.1, (hv _).symm ▸ h3.2.2⟩
    all_goals exact ⟨h4, by simp [h0], by simp [h0']⟩

/-- A frame on the covering of the ring extends to the piece, up to sign. -/
private theorem TwistedHalf.RingHull.exists_isDoubleFrame (S : L.RingHull F₁ m T s y)
    (hA : IsFlatConnection X A) {Ψ : S.space → X} (hΨ : Continuous Ψ)
    (hΨg : ∀ (g : Fin 2 → ℤˣ) z, Ψ (g • z) = g • Ψ z) {u : F₁.piece m → unitary ℍ[ℝ]}
    (hu : IsTwistedFrame (𝓡 4) X.frame pairTwist A (Ψ ∘ S.ring) univ u) :
    ∃ w, IsDoubleFrame (𝓡 4) X.frame pairTwist A Ψ univ w ∧
      ∀ x, w (S.ring x) = u x ∨ w (S.ring x) = -u x := by
  have hl := S.isPart_ring
  rcases S.exists_isTubeCover with h | ⟨_, _, h⟩
  · obtain ⟨w, hw, hwu⟩ := hu.exists_image isOpen_univ (fun _ _ _ => trivial)
      hl.injective.injOn (fun z _ => (hl.isOpenEmbedding.map_nhds_eq z).ge)
        fun g z _ => hl.map_smul g z
    rw [image_univ, h.range_eq] at hw
    exact ⟨w, hw.isDoubleFrame, fun x => .inl (hwu x trivial)⟩
  · exact h.exists_isDoubleFrame (he := X.isLocalFrameOn) hl hΨ hΨg X.isTwist hA.isConnection
      (fun _ => .of_forall fun y i j => hA.curvature_eq_zero i j y) hu

/-- **Flat connections on the union of two halves of rings** are carried to zero by gauge
transformations with two values. -/
theorem TwistedHalf.IsUnion.exists_isDoubleGauge_of_ringHull [PreconnectedSpace N]
    (h : L.IsUnion R X i k T) (S₁ : L.RingHull F₁ m T s y) (S₂ : R.RingHull F₂ m T s y)
    (hs : Continuous s) {x₁ : smoothRing.piece m} (hx₁ : s x₁ < T)
    (hv : (∀ q, v q = q.2.im) ∨ ∀ q, v q = Real.log ‖q.1‖) {O : ℤˣ → Set (F₁.piece m)}
    (hO : IsRingSides v w O) {P : ℝ × F₂.piece m → F₂.piece m} (hP : IsRingPush v P)
    (hA : IsFlatConnection X A) : ∃ w, IsDoubleGauge X.frame pairTwist w 0 A := by
  have hT := h.one_le
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hn (y : N) : i (L.neck (T, y)) = k (R.neck (T, y)) := by
    rw [h.apply_neck T y (by linarith) (by linarith), show 2 * T - T = T by ring]
  have hi1 {x : L.toPiece} (hx : L.neckTime x ≤ T) : L.neckTime x < 2 * T :=
    hx.trans_lt (by linarith)
  have hk1 {x : R.toPiece} (hx : R.neckTime x ≤ T) : R.neckTime x < 2 * T :=
    hx.trans_lt (by linarith)
  have hi : Continuous (i ∘ S₁.retract) := i.continuousOn.comp_continuous S₁.continuous_retract
    fun z => hσ.left.source_eq.superset (hi1 (S₁.neckTime_le z))
  have hk : Continuous (k ∘ S₂.retract) := k.continuousOn.comp_continuous S₂.continuous_retract
    fun z => hσ.right.source_eq.superset (hk1 (S₂.neckTime_le z))
  have hig (g : Fin 2 → ℤˣ) (z : S₁.space) : i (S₁.retract (g • z)) = g • i (S₁.retract z) := by
    rw [S₁.retract_smul, hσ.left.map_smul g _ (hi1 (S₁.neckTime_le z))]
  have hkg (g : Fin 2 → ℤˣ) (z : S₂.space) : k (S₂.retract (g • z)) = g • k (S₂.retract z) := by
    rw [S₂.retract_smul, hσ.right.map_smul g _ (hk1 (S₂.neckTime_le z))]
  have hl₁ := S₁.isPart_ring
  have hl₂ := S₂.isPart_ring
  -- the coverings near the boundary of the ring
  have hsh₁ {z : F₁.piece m} (hz : 4 < ringHeight (F₁.base m z)) :
      4 < ringHeight (smoothRing.base m (S₁.shell z)) :=
    S₁.target_eq.subset (S₁.shell.map_source (S₁.source_eq.superset hz))
  have hsh₂ {z : F₂.piece m} (hz : 4 < ringHeight (F₂.base m z)) :
      4 < ringHeight (smoothRing.base m (S₂.shell z)) :=
    S₂.target_eq.subset (S₂.shell.map_source (S₂.source_eq.superset hz))
  have hs₁ {x : smoothRing.piece m} (hx : 4 < ringHeight (smoothRing.base m x)) :
      4 < ringHeight (F₁.base m (S₁.shell.symm x)) ∧ S₁.shell (S₁.shell.symm x) = x :=
    ⟨S₁.source_eq.subset (S₁.shell.map_target (S₁.target_eq.superset hx)),
      S₁.shell.right_inv (S₁.target_eq.superset hx)⟩
  have hs₂ {x : smoothRing.piece m} (hx : 4 < ringHeight (smoothRing.base m x)) :
      4 < ringHeight (F₂.base m (S₂.shell.symm x)) ∧ S₂.shell (S₂.shell.symm x) = x :=
    ⟨S₂.source_eq.subset (S₂.shell.map_target (S₂.target_eq.superset hx)),
      S₂.shell.right_inv (S₂.target_eq.superset hx)⟩
  have hv₁ {z : F₁.piece m} (hz : 4 < ringHeight (F₁.base m z)) :
      v (smoothRing.base m (S₁.shell z)) = v (F₁.base m z) := by
    rcases hv with hv | hv
    · rw [hv, hv, S₁.im_eq z hz]
    · rw [hv, hv, S₁.log_eq z hz]
  have hv₂ {z : F₂.piece m} (hz : 4 < ringHeight (F₂.base m z)) :
      v (smoothRing.base m (S₂.shell z)) = v (F₂.base m z) := by
    rcases hv with hv | hv
    · rw [hv, hv, S₂.im_eq z hz]
    · rw [hv, hv, S₂.log_eq z hz]
  let κ (z : F₂.piece m) : F₁.piece m := S₁.shell.symm (S₂.shell z)
  have hκ {z : F₂.piece m} (hz : 4 < ringHeight (F₂.base m z)) :
      4 < ringHeight (F₁.base m (κ z)) ∧ S₁.shell (κ z) = S₂.shell z := hs₁ (hsh₂ hz)
  have hκv {z : F₂.piece m} (hz : 4 < ringHeight (F₂.base m z)) :
      v (F₁.base m (κ z)) = v (F₂.base m z) := by
    rw [← hv₁ (hκ hz).1, (hκ hz).2, hv₂ hz]
  let S (ε : ℤˣ) : Set (F₂.piece m) :=
    {z | 4 < ringHeight (F₂.base m z) ∧ 0 ≤ (ε : ℤ) * v (F₂.base m z)}
  have : LocallyPathConnectedSpace (F₁.piece m) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) _
  have : LocallyPathConnectedSpace (F₂.piece m) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) _
  have : ContinuousConstSMul (Fin 2 → ℤˣ) (F₂.piece m) :=
    ⟨fun g => ((F₂.piece m).isTwist.contMDiff_smul g).continuous⟩
  have hΨ₁ : Continuous ((i ∘ S₁.retract) ∘ S₁.ring) := hi.comp hl₁.contMDiff.continuous
  have hΨ₂ : Continuous ((k ∘ S₂.retract) ∘ S₂.ring) := hk.comp hl₂.contMDiff.continuous
  have hu (ε : ℤˣ) := (hO.hasTorusCover ε).exists_isTwistedFrame (he := X.isLocalFrameOn)
    hΨ₁.continuousOn (fun g z _ => by simp only [Function.comp_apply, hl₁.map_smul, hig]) X.isTwist
      hA.isConnection fun _ _ => .of_forall fun x i j => hA.curvature_eq_zero i j x
  have hκΨ : ∀ z, 4 < ringHeight (F₂.base m z) →
      ((i ∘ S₁.retract) ∘ S₁.ring) (κ z) = ((k ∘ S₂.retract) ∘ S₂.ring) z := fun z hz => by
    simp only [Function.comp_apply]
    rw [← S₁.outer_shell _ (hκ hz).1, ← S₂.outer_shell z hz, (hκ hz).2,
      S₁.retract_outer _ (S₂.le_time z hz), S₂.retract_outer _ (S₂.le_time z hz), hn]
  have hC : IsOpen {z | 4 < ringHeight (F₂.base m z)} := S₂.source_eq ▸ S₂.shell.open_source
  have hκc : ContinuousOn κ {z | 4 < ringHeight (F₂.base m z)} :=
    S₁.shell.continuousOn_symm.comp (S₂.shell.continuousOn.mono S₂.source_eq.superset)
      fun z hz => S₁.target_eq.superset (hsh₂ hz)
  have hκg (g : Fin 2 → ℤˣ) (z) (hz : 4 < ringHeight (F₂.base m z)) : κ (g • z) = g • κ z := by
    have h1 : 4 < ringHeight (F₂.base m (g • z)) := by rwa [RingHole.base_smul]
    have h2 : 4 < ringHeight (F₁.base m (g • κ z)) := by
      rw [RingHole.base_smul]
      exact (hκ hz).1
    refine S₁.shell.injOn (S₁.source_eq.superset (hκ h1).1) (S₁.source_eq.superset h2) ?_
    rw [(hκ h1).2, S₂.shell_smul g z hz, S₁.shell_smul g _ (hκ hz).1, (hκ hz).2]
  have hS (ε : ℤˣ) : IsPreconnected (S ε) := by
    convert (isPreconnected_halfShell m hv ε).image S₂.shell.symm (S₂.shell.continuousOn_symm.mono
      fun x hx => S₂.target_eq.superset hx.1) using 1
    ext z
    constructor
    · intro hz
      exact ⟨S₂.shell z, ⟨hsh₂ hz.1, (hv₂ hz.1).symm ▸ hz.2⟩,
        S₂.shell.left_inv (S₂.source_eq.superset hz.1)⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(hs₂ hx.1).1, ?_⟩
      rw [← hv₂ (hs₂ hx.1).1, (hs₂ hx.1).2]
      exact hx.2
  have hP1 (z) : P (1, z) ∈ S 1 := ⟨hP.lt_ringHeight z, by simpa using (hP.pos z).le⟩
  have hj : ∀ z ∈ O 1 ∩ O (-1), ∃ x ∈ S 1 ∩ S (-1), JoinedIn (O 1 ∩ O (-1)) z (κ x) := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨x, hx, -, h4, hzx⟩ := hO.exists_joinedIn 1 hz hz'
    have h1 := hs₂ (hsh₁ h4)
    have h2 : κ (S₂.shell.symm (S₁.shell x)) = x := by
      simp only [κ]
      rw [h1.2, S₁.shell.left_inv (S₁.source_eq.superset h4)]
    have h3 : v (F₂.base m (S₂.shell.symm (S₁.shell x))) = 0 := by
      rw [← hκv h1.1, h2, hx]
    exact ⟨_, ⟨⟨h1.1, by simp [h3]⟩, h1.1, by simp [h3]⟩, h2.symm ▸ hzx⟩
  obtain ⟨u, u', hu, hu', huu⟩ := exists_isTwistedFrame_of_sides (he := X.isLocalFrameOn)
    X.isTwist hA.isConnection hA.curvature_eq_zero isUnitPair_pairTwist hΨ₁ hΨ₂ (fun g z => by
      simp only [Function.comp_apply, hl₂.map_smul, hkg]) (fun z =>
        (le_total 0 (v (F₁.base m z))).imp (fun h => hO.mem 1 (by simpa using h))
          fun h => hO.mem (-1) (by simpa using h)) hO.isOpen
    (fun ε g z => hO.smul_mem ε g) hu hC hκc (fun g z hz => by
      rwa [Set.mem_ofPred_eq, RingHole.base_smul]) hκg hκΨ (fun ε z hz => hz.1)
    (fun ε z hz => hO.mem ε (by rw [hκv hz.1]; exact hz.2)) hS
    (fun ε g z hz => by rwa [Set.mem_ofPred_eq, RingHole.base_smul]) hP.contMDiff.continuous
      hP.apply_zero hP.apply_smul hP1 hj
  obtain ⟨w₁, hw₁, hwu₁⟩ := S₁.exists_isDoubleFrame hA hi hig hu
  obtain ⟨w₂, hw₂, hwu₂⟩ := S₂.exists_isDoubleFrame hA hk hkg hu'
  have := preconnectedSpace_smoothRing m
  obtain ⟨x₀, hx₀, -⟩ := exists_mem_quarterShell m
  obtain ⟨h4, h5⟩ := hs₂ hx₀
  set z₀ := S₂.shell.symm x₀
  have h6 : u (κ z₀) = u' z₀ := by
    rcases le_total 0 (v (F₂.base m z₀)) with h | h
    · exact huu 1 z₀ ⟨h4, by simpa using h⟩
    · exact huu (-1) z₀ ⟨h4, by simpa using h⟩
  obtain ⟨w, hw⟩ := h.exists_isDoubleFrame_of_maps (fun i => (hA.isConnection i).2.1)
    S₁.continuous_retract S₁.neckTime_le hw₁ hw₂ S₁.isPart_inner.contMDiff.continuous
    S₂.isPart_inner.contMDiff.continuous S₁.isPart_inner.map_smul S₂.isPart_inner.map_smul
    S₁.retract_inner S₂.retract_inner hs S₁.continuousOn_outer S₂.continuousOn_outer S₁.outer_smul
    S₂.outer_smul (fun x hx => ⟨y x, S₁.retract_outer x hx, S₂.retract_outer x hx⟩)
    (fun x hx => ⟨y x, S₁.outer_eq x hx, S₂.outer_eq x hx⟩) (x₀ := x₀) (h5 ▸ S₂.le_time z₀ h4) (by
      have h7 : S₁.outer x₀ = S₁.ring (κ z₀) := by rw [← S₁.outer_shell _ (hκ h4).1, (hκ h4).2, h5]
      have h8 : S₂.outer x₀ = S₂.ring z₀ := by rw [← S₂.outer_shell z₀ h4, h5]
      rw [h7, h8]
      rcases hwu₁ (κ z₀) with h9 | h9 <;> rcases hwu₂ z₀ with h10 | h10 <;> simp [h9, h10, h6]) hx₁
  exact ⟨_, hw.isDoubleGauge X.isTwist.ne_zero⟩

end FurtherProofs.PropertyP

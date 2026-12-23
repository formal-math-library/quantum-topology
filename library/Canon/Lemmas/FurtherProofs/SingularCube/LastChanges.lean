/-
Other equations of the last changes of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.CubeMetrics
import Canon.Lemmas.FurtherProofs.SingularCube.OneChange

/-!
# Other equations of the last changes

After all changes but the last one in each ball, the surface of all changes of a cube of links may
have other local equations than those of the cube.  If these stand still where the surface does,
both systems differ by a diffeomorphism which does not move the time there.

## Main definition

* `FurtherProofs.SingularCube.lateRegion`: the places and times after all but the last changes.

## Main result

* `FurtherProofs.SingularCube.IsSaddleCube.exists_diffeomorph_surface`
-/

open Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace FurtherProofs.SingularCube

open Orbifold

section

variable {N m : ℕ} {i : Fin N} {t : ℝ}

/-- After all changes a ball shows the picture `0`. -/
private theorem mem_closure_restTimes_zero (h : ∀ j : Fin m, eventTime i j + 1 ≤ t) :
    t ∈ closure (restTimes i (0 : Fin (m + 1))) := by
  have h1 : Ioi t ⊆ restTimes i (0 : Fin (m + 1)) := fun s hs j =>
    ⟨fun _ => (h j).trans_lt hs, fun hj => absurd (hj.trans_lt' (Fin.succ_pos j)) (lt_irrefl _)⟩
  exact closure_mono h1 (by rw [closure_Ioi]; exact self_mem_Ici)

/-- After all changes but the last one a ball shows the picture `1`. -/
private theorem mem_closure_restTimes_one {a : Fin (m + 1)} (ha : (a : ℕ) = 1)
    (h : ∀ j : Fin m, 1 ≤ (j : ℕ) → eventTime i j + 1 < t)
    (h0 : ∀ j : Fin m, (j : ℕ) = 0 → t ≤ eventTime i j) : t ∈ closure (restTimes i a) := by
  have h1 : {s | ∀ j : Fin m, 1 ≤ (j : ℕ) → eventTime i j + 1 < s} ∩ Iio t ⊆ restTimes i a := by
    refine fun s hs j => ⟨fun hj => hs.1 j ?_, fun hj => ?_⟩
    · simpa [ha] using Fin.le_def.1 hj
    · refine (show s < t from hs.2).trans_le (h0 j ?_)
      simpa [ha] using Fin.le_def.1 hj
  refine closure_mono h1 (IsOpen.inter_closure ?_ ⟨h, ?_⟩)
  · have h2 : {s : ℝ | ∀ j : Fin m, 1 ≤ (j : ℕ) → eventTime i j + 1 < s} =
        ⋂ j : Fin m, {s | 1 ≤ (j : ℕ) → eventTime i j + 1 < s} := Set.ofPred_forall _
    rw [h2]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases hj : 1 ≤ (j : ℕ) <;> simp only [hj, true_implies, false_implies, ofPred_true,
      isOpen_univ]
    exact isOpen_Ioi
  · rw [closure_Iio]
    exact self_mem_Iic

end

variable {Y : Type} {N m : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- The places and times after all changes but the last one in each ball. -/
def lateRegion (m : ℕ) (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) : Set (ℝ × Y) :=
  {p | ∀ i, p.2 ∈ φ i '' closedBall 0 1 → ∀ j : Fin m, 1 ≤ (j : ℕ) → eventTime i j + 1 < p.1}

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : (Fin N → Fin 3) → Set Y}

/-- Where a surface stands still it shows one link. -/
private theorem mem_agreeSet_of_mem_stillSet {C C' : ConeStructure (𝓡 3) Y}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} {p : ℝ × Y} (h : p ∈ C.stillSet D)
    (h' : p ∈ C'.stillSet D) : p.2 ∈ C.agreeSet C' := by
  obtain ⟨k, l, hk, hl, h1⟩ := h
  obtain ⟨k', l', hk', hl', h2⟩ := h'
  exact ⟨k, k', hk, hk', (h2.symm.trans ((D.isEquationSystem.isConformalAt hl' hl).trans h1)).comp
    (x := p.2) (φ := fun y => (p.1, y)) (contMDiff_const.prodMk contMDiff_id)⟩

theorem isOpen_lateRegion [T2Space Y] (h : IsSaddleCube L φ) : IsOpen (lateRegion m φ) := by
  have h1 : lateRegion m φ = ⋂ i, ⋂ j : Fin m, ((Prod.snd ⁻¹' (φ i '' closedBall 0 1))ᶜ ∪
      {p | 1 ≤ (j : ℕ) → eventTime i j + 1 < p.1}) := by
    ext p
    simp only [lateRegion, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage,
      ← imp_iff_not_or]
    exact forall_congr' fun i => imp_forall_iff
  rw [h1]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.union ?_ ?_
  · exact (((isCompact_closedBall 0 1).image
      (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed.preimage continuous_snd).isOpen_compl
  · by_cases hj : 1 ≤ (j : ℕ) <;> simp only [hj, true_implies, false_implies, ofPred_true,
      isOpen_univ]
    exact isOpen_lt continuous_const continuous_fst

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **Other equations of the last changes** in the balls of a cube differ by a diffeomorphism, which
does not move the time where nothing changes. -/
theorem IsSaddleCube.exists_diffeomorph_surface (h : IsSaddleCube L φ) {T : SaddleEquations}
    (Z : CubeEquations T L φ) (hm : 0 < m) {C : (Fin N → Fin (m + 1)) → ConeStructure (𝓡 3) Y}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    (hC : ∀ v, (∀ i, (v i : ℕ) ≤ 1) → (C v).zeros = L (pictures v) ∧
      (⋃ i, φ i '' ball 0 1)ᶜ ⊆ (Z.cone (pictures v)).agreeSet (C v) ∧
        ∀ p, (∀ i, p.2 ∈ φ i '' ball 0 1 → p.1 ∈ closure (restTimes i (v i))) →
          p ∈ (C v).stillSet D)
    (hD : ∀ p ∈ lateRegion m φ, p ∈ D.zeros ↔ p ∈ totalSurface m L φ) :
    ∃ (Ψ : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y))
      (χ : (Fin N → Fin (m + 1)) → Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y),
      (∀ p, p.2 ∉ ⋃ i, φ i '' closedBall 0 1 → Ψ p = p) ∧
      (∀ p i, (Ψ p).2 ∈ φ i '' closedBall 0 1 ↔ p.2 ∈ φ i '' closedBall 0 1) ∧
      (∃ r < 1, ∀ v y, (∀ i, y ∉ φ i '' closedBall 0 r) → χ v y = y) ∧
      (∀ v, (∀ i, (v i : ℕ) ≤ 1) → (∀ p ∈ stillRegion φ v, Ψ p = (p.1, χ v p.2)) ∧
        ∀ y k, χ v y ∈ (C v).source k →
          IsConformalAt (𝓡 3) ((C v).equation k ∘ χ v) (Z.equation (pictures v)) y) ∧
      ∀ p ∈ lateRegion m φ, ∀ k l, p ∈ (Z.surface h m).source k → Ψ p ∈ D.source l →
        IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation l ∘ Ψ)
          ((Z.surface h m).equation k) p := by
  -- the last changes
  let v₁ : Fin N → Fin (m + 1) := fun _ => ⟨1, by omega⟩
  let v₀ : Fin N → Fin (m + 1) := fun _ => 0
  obtain ⟨hC₁, hA₁, hS₁⟩ := hC v₁ fun _ => le_rfl
  obtain ⟨hC₀, hA₀, hS₀⟩ := hC v₀ fun _ => Nat.zero_le 1
  let e (i : Fin N) : ℝ := eventTime i (⟨0, hm⟩ : Fin m)
  have he (i : Fin N) (j : Fin m) (hj : 1 ≤ (j : ℕ)) : eventTime i j + 1 < e i := by
    have h1 := eventTime_add_period_le (i := i) (Fin.lt_def.2 hj : (⟨0, hm⟩ : Fin m) < j)
    linarith [twenty_le_period m i]
  have he' (i : Fin N) (j : Fin m) : eventTime i j ≤ e i := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · exact (congrArg (eventTime i) (Fin.ext hj)).le
    · linarith [he i j hj]
  have hin {i j : Fin N} {y : Y} (hi : y ∈ φ i '' closedBall 0 1) (hj : y ∈ φ j '' closedBall 0 1) :
      i = j := by_contra fun hij =>
    disjoint_left.1 (h.disjoint hij) (image_mono (closedBall_subset_closedBall one_le_two) hi)
      (image_mono (closedBall_subset_closedBall one_le_two) hj)
  have hrest₁ {i : Fin N} {t : ℝ} {a : Fin (m + 1)} (ha : (a : ℕ) = 1)
      (ht : ∀ j : Fin m, 1 ≤ (j : ℕ) → eventTime i j + 1 < t) (ht' : t ≤ e i) :
      t ∈ closure (restTimes i a) :=
    mem_closure_restTimes_one ha ht fun j hj =>
      ht'.trans (congrArg (eventTime i) (Fin.ext hj.symm)).le
  have hrest₀ {i : Fin N} {t : ℝ} (ht : e i + 1 ≤ t) :
      t ∈ closure (restTimes i (0 : Fin (m + 1))) :=
    mem_closure_restTimes_zero fun j => (add_le_add_left (he' i j) 1).trans ht
  obtain ⟨r, hr, γ, hγ, Ψ, hΨ, hΨφ, hΨγ, hΨR⟩ := h.exists_isBallTurn_diffeomorph
    (E := Z.surface h m) hC₁ hC₀ (fun y hy => ⟨hA₁ hy, hA₀ hy⟩) (isOpen_lateRegion h) (e := e)
    (fun i t ht y hy j hj k hk => by
      rw [← hin hy hj]
      exact (he i k hk).trans_le ht.1)
    (fun i t y hy hR z hz j hj => by
      rw [← hin hz hj]
      exact hR i hy) hD
    (fun p hp ht => by
      have h1 : ∀ i, p.2 ∈ φ i '' ball 0 1 → p.1 ∈ closure (restTimes i (v₁ i)) := fun i hi =>
        hrest₁ rfl (hp i (image_mono ball_subset_closedBall hi)) (ht i hi)
      exact ⟨hS₁ p h1, Z.mem_stillSet h h1⟩)
    fun p hp ht => by
      have h1 : ∀ i, p.2 ∈ φ i '' ball 0 1 → p.1 ∈ closure (restTimes i (v₀ i)) := fun i hi =>
        hrest₀ (ht i hi)
      exact ⟨hS₀ p h1, Z.mem_stillSet h h1⟩
  choose χ hχ hχr using fun v : Fin N → Fin (m + 1) =>
    hγ.exists_diffeomorph h hr.le fun i => if v i = 0 then 1 else 0
  refine ⟨Ψ, χ, fun p hp => hΨ p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩), hΨφ, ⟨r, hr, hχr⟩,
    fun v hv => ⟨fun p hp => ?_, fun y k hk => ?_⟩, hΨR⟩
  · by_cases h1 : ∃ i, p.2 ∈ φ i '' closedBall 0 1
    · obtain ⟨i, hi⟩ := h1
      have h2 := hp i hi ⟨0, hm⟩
      rw [hχ v i _ hi]
      rcases eq_or_ne (v i) 0 with h3 | h3
      · rw [if_pos h3]
        exact (hΨγ i p hi).2 (h2.1 (h3 ▸ Fin.zero_le _)).le
      · rw [if_neg h3]
        exact (hΨγ i p hi).1
          (h2.2 (Fin.le_def.2 (Nat.one_le_iff_ne_zero.2 fun h4 => h3 (Fin.ext h4)))).le
    · push Not at h1
      rw [hΨ p h1, hχr v _ fun i hi => h1 i (image_mono (closedBall_subset_closedBall hr.le) hi)]
  · by_cases hy : ∃ i, y ∈ φ i '' ball 0 1
    · obtain ⟨i, hi⟩ := hy
      have hγi (s : ℝ) := hγ.apply_mem h hr.le s (image_mono ball_subset_closedBall hi)
      -- a link which shows the same picture
      have key {w : Fin N → Fin (m + 1)} (hw : w i = v i) {s t : ℝ}
          (hs : (if v i = 0 then 1 else 0) = s) (ht : t ∈ closure (restTimes i (v i)))
          (hst : (t, γ s y) ∈ (C w).stillSet D)
          (hg : ∀ b c, y ∈ (Z.cone (pictures w)).source b → γ s y ∈ (C w).source c →
            IsConformalAt (𝓡 3) ((C w).equation c ∘ γ s) ((Z.cone (pictures w)).equation b) y) :
          IsConformalAt (𝓡 3) ((C v).equation k ∘ χ v) (Z.equation (pictures v)) y := by
        have h1 : ∀ᶠ z in 𝓝 y, χ v z = γ s z := by
          filter_upwards [((h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball).mem_nhds hi] with z hz
          rw [hχ v i z (image_mono ball_subset_closedBall hz), hs]
        have h2 := mem_agreeSet_of_mem_stillSet hst ((hC v hv).2.2 (t, γ s y) fun j hj => by
          rwa [← hin (hγi s) (image_mono ball_subset_closedBall hj)])
        obtain ⟨c, hc⟩ := (C w).exists_mem_source (γ s y)
        rw [h1.self_of_nhds] at hk
        have h3 := (ConeStructure.isConformalAt_of_mem_agreeSet h2 hc hk).comp (x := y)
          (γ s).contMDiff
        exact ((h3.congr (h1.mono fun z hz => congrArg ((C v).equation k) hz) .rfl).trans
          (hg () c trivial hc)).trans (Z.isConformalAt_of_eq h (by rw [pictures, pictures, hw])
            (image_mono (ball_subset_ball (by norm_num)) hi))
      have hstill {a : Fin (m + 1)} {s t : ℝ} (ht : t ∈ closure (restTimes i a)) :
          ∀ j, γ s y ∈ φ j '' ball 0 1 → t ∈ closure (restTimes j a) := fun j hj => by
        rwa [← hin (hγi s) (image_mono ball_subset_closedBall hj)]
      rcases eq_or_ne (v i) 0 with h1 | h1
      · have h2 : e i + 1 ∈ closure (restTimes i (v i)) := h1 ▸ hrest₀ le_rfl
        exact key (w := v₀) h1.symm (if_pos h1) h2
          (hS₀ (e i + 1, γ 1 y) (hstill (hrest₀ le_rfl))) (hγ.isConformalAt' y)
      · have h2 : (v i : ℕ) = 1 :=
          le_antisymm (hv i) (Nat.one_le_iff_ne_zero.2 fun h3 => h1 (Fin.ext h3))
        exact key (w := v₁) (Fin.ext h2.symm) (if_neg h1) (hrest₁ h2 (he i) le_rfl)
          (hS₁ (e i, γ 0 y) (hstill (hrest₁ rfl (he i) le_rfl))) (hγ.isConformalAt y)
    · push Not at hy
      have h1 (i) (hi : y ∈ φ i '' closedBall 0 r) : False :=
        hy i (image_mono (closedBall_subset_ball hr) hi)
      have h2 : ∀ᶠ z in 𝓝 y, χ v z = z := by
        filter_upwards [(isClosed_iUnion_of_finite fun i => ((isCompact_closedBall 0 r).image
          (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed).isOpen_compl.mem_nhds (x := y)
            fun h2 => (mem_iUnion.1 h2).elim h1] with z hz
        exact hχr v z fun i hi => hz (mem_iUnion.2 ⟨i, hi⟩)
      rw [h2.self_of_nhds] at hk
      exact (ConeStructure.isConformalAt_of_mem_agreeSet ((hC v hv).2.1 fun h3 =>
        (mem_iUnion.1 h3).elim hy) (k := ()) trivial hk).congr
          (h2.mono fun z hz => congrArg ((C v).equation k) hz) .rfl

end FurtherProofs.SingularCube

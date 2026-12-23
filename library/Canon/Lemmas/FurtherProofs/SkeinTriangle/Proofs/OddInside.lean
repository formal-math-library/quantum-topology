/-
The inside of a neck round the last two changes of the example.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.PlaceMap
import Canon.Lemmas.FurtherProofs.SkeinTriangle.BetweenHosts
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ExampleNeck
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ExampleParity
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ExampleSweeps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Proofs.ChangeBack
import Canon.Lemmas.FurtherProofs.SkeinTriangle.StaticNeck
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusChange

/-!
# The inside of a neck round the last two changes of the example

The example of the three changes is an odd bordism.  It is cut along a neck round the last two
changes and along a static neck round the former.  The outside of the static neck is even.  Between
the two necks only the first change takes place.  There it may be followed by the way back, with a
map which is not zero, so this part is even too.  Hence the inside of the given neck is odd.

## Main result

* `FurtherProofs.SkeinTriangle.IsAngular.exists_isPart_inside`
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open GaugeAnalysis.CubePages SingularInstanton
open InstantonKnot.Join (earlyEnd lateEnd)
open SingularCube Orbifold OrbifoldSpace Bordism SliceType

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

-- shortcuts
local instance : IsManifold (𝓡 3) ∞ CircleSphere := inferInstance
local instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × CircleSphere) := inferInstance
local instance : IsManifold (𝓡 3) ∞ S3 := inferInstance
local instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × S3) := inferInstance

/-- The equations of the three changes are those of the first change, which is undone later, except
for the times of the last two changes in the unit ball. -/
private theorem isConformalAt_changes {Y Y' : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {Q : SaddleEquations} {d : ZMod 3} {ε m : ℝ}
    {τ : Fin 3 → ℝ} (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} {Ψ : Circle × ℂ → Y}
    (h : ShowsChanges Q d D ε m Ψ τ) {D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y')}
    {Ψ' : Circle × ℂ → Y'}
    (h' : ∀ t p k, t < τ 1 → ‖p‖ ≤ m → (t, Ψ' (tonguePoint ε p)) ∈ D'.source k →
      IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (fun x => D'.equation k (x.1, Ψ' (tonguePoint ε x.2)))
        (fun x => Q.moving (d - 1) (x.1 - τ 2, x.2)) (t, p))
    (h'' : ∀ t p k, τ 0 + 1 < t ∨ 1 < ‖p‖ → ‖p‖ ≤ m → (t, Ψ' (tonguePoint ε p)) ∈ D'.source k →
      IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (fun x => D'.equation k (x.1, Ψ' (tonguePoint ε x.2)))
        (fun x => Q.still (d - 1) x.2) (t, p)) {t : ℝ} (ht : t ∈ Ioo (τ 2 - 4) (τ 0 + 1 + 4))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) (hp' : t ∈ Icc (τ 1) (τ 0 + 1) → 1 < ‖p‖) {k l}
    (hk : (t, Ψ (tonguePoint ε p)) ∈ D.source k) (hl : (t, Ψ' (tonguePoint ε p)) ∈ D'.source l) :
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun x => D.equation k (x.1, Ψ (tonguePoint ε x.2)))
      (fun x => D'.equation l (x.1, Ψ' (tonguePoint ε x.2))) (t, p) := by
  have ht' : t ∈ Ioo (τ 2 - 6) (τ 0 + 7) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases lt_or_ge t (τ 1) with h1 | h1
  · have h2 := h 2 t p k ht' (fun l => by fin_cases l <;> simp <;> linarith) hp hk
    rw [show d + ((2 : Fin 3) : ℕ) = d - 1 from
      (by decide : ∀ d : ZMod 3, d + ((2 : Fin 3) : ℕ) = d - 1) d] at h2
    exact h2.trans (h' t p l h1 hp hl).symm
  have h2 : τ 0 + 1 < t ∨ 1 < ‖p‖ := by
    by_contra! h2
    exact (hp' ⟨h1, h2.1⟩).not_ge h2.2
  refine IsConformalAt.trans ?_ (h'' t p l h2 hp hl).symm
  have h3 (i : Fin 3) (h3 : 1 ≤ t - τ i ∨ 1 ≤ ‖p‖) := (Q.isConformalAt_late (d + (i : ℕ))
    (x := (t - τ i, p)) h3).comp (φ := fun x : ℝ × EuclideanSpace ℝ (Fin 3) => (x.1 - τ i, x.2))
      (x := (t, p)) (ContDiff.contMDiff (by fun_prop))
  rcases lt_or_ge t (τ 0) with h4 | h4
  · have h5 := h2.resolve_left (by linarith)
    refine (h 1 t p k ht' (fun l => by fin_cases l <;> simp <;> linarith) hp hk).trans
      ((h3 1 (.inr h5.le)).trans ?_)
    exact (Q.isConformalAt_still _ (d - 1) h5.le).comp (φ := Prod.snd)
      (x := ((t, p) : ℝ × EuclideanSpace ℝ (Fin 3))) contDiff_snd.contMDiff
  · have h5 := (h 0 t p k ht' (fun l => by fin_cases l <;> simp <;> linarith) hp hk).trans
      (h3 0 (h2.imp (by intro; linarith) le_of_lt))
    rwa [show d + ((0 : Fin 3) : ℕ) - 1 = d - 1 by simp] at h5

/-- A closed set between two times does not come near to them. -/
private theorem exists_abs_le {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {P : Set (ℝ × Y)}
    (hP : IsClosed P) {μ s₀ s₁ : ℝ} (h : s₀ < s₁) (hP' : ∀ x ∈ P, |x.1 - μ| < s₁) :
    ∃ s, s₀ ≤ s ∧ s < s₁ ∧ ∀ x ∈ P, |x.1 - μ| ≤ s := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨s₀, le_rfl, h, fun _ => False.elim⟩
  have h1 : IsCompact P := ((isCompact_closedBall μ s₁).prod isCompact_univ).of_isClosed_subset hP
    fun x hx => ⟨mem_closedBall.2 (hP' x hx).le, mem_univ _⟩
  obtain ⟨x, hx, h2⟩ := h1.exists_isMaxOn hne (f := fun x => |x.1 - μ|) (by fun_prop)
  exact ⟨max s₀ |x.1 - μ|, le_max_left _ _, max_lt h (hP' x hx),
    fun y hy => (h2 hy).trans (le_max_right _ _)⟩

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations}

/-- **Between two necks** in a host of the three changes the parity is even, if the last two changes
take place inside of both of them. -/
private theorem IsAngular.exists_hasParity_between (hQ : IsAngular h U f Q) (d : ZMod 3) {m : ℝ}
    (hm : 5 ≤ m) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {Z : Type} [TopologicalSpace Z]
        [OrbifoldSpace (𝓡 3) Z] {T : MetricFrame (𝓡 3) Z 3} {F : QuaternionBundle T}
        {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {C : ConeStructure (𝓡 3) Y} {q : Z ≃ₜ Y}
        {Ψ : Circle × ℂ → Y} {τ : Fin 3 → ℝ}
        {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
        {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
        {G : QuaternionBundle R} (_ : IsHost F S C q ε m Ψ) (_ : ShowsPicture Q d C ε m Ψ)
        (_ : ShowsChanges Q d D ε m Ψ τ) (_ : IsHostChange F G S q ε m Ψ (τ 2) (τ 0 + 1))
        (_ : τ 2 + 1 < τ 1) (_ : τ 1 + 1 < τ 0)
        -- the inner neck
        {J : FloerSlice} (_ : J.IsEven) {c : OpenPartialHomeomorph (ℝ × J.Space) (ConeManifold D)}
        {l φ} (_ : IsLevelNeck G J c l φ)
        (_ : ∀ t ∈ Icc (τ 1) (τ 0 + 1), ∀ p, ‖p‖ ≤ 1 → φ (t, Ψ (tonguePoint ε p)) < -1)
        {u u' : ℝ} (_ : τ 2 - 4 < u) (_ : u' < τ 0 + 5),
        ∃ O : Set (Circle × ℂ), IsOpen O ∧ place ε m ⊆ O ∧ ∀ {K : FloerSlice} (_ : K.IsEven)
          {e : OpenPartialHomeomorph (ℝ × K.Space) (ConeManifold D)} {n ψ}
          (_ : IsLevelNeck G K e n ψ), (∀ x, φ x < 1 → ψ x ≤ -1) →
          (∀ p, ψ p < 1 → p.1 ∈ Icc u u' ∧ p.2 ∈ Ψ '' O) → Nonempty J.Generator ∧
            Nonempty K.Generator ∧ ∀ {B : Bordism (Sum.elim (fun _ : Unit => J) noSlice)
              (Sum.elim noSlice fun _ : Unit => K)} {a S},
              B.IsPart G ({x | 0 < φ x} ∩ {x | ψ x < 0})
                (Sum.rec (fun _ => earlyEnd c) fun k => k.elim)
                (Sum.rec (fun k => k.elim) fun _ => lateEnd e)
                (Sum.rec (fun _ p => l ((1 - p.1)⁻¹, p.2)) fun k => k.elim)
                (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S →
              B.HasParity 0 := by
  obtain ⟨ε₀, hε₀, h1⟩ := hQ.exists_isHostChange_isMap d hm
  refine ⟨min ε₀ (1 / (4 * m)), by positivity, fun ε hε hε' => ?_⟩
  obtain ⟨hε₁, hε₂⟩ := le_min_iff.1 hε'
  have hεm : 2 * ε * m < 1 := by
    rw [le_div_iff₀ (by positivity)] at hε₂
    linarith
  intro Y _ _ _ _ _ Z _ _ T F S C q Ψ τ D R G hΨ hC hD hG h₁ h₀ J hJ c l φ hc hφ u u' hu hu'
  obtain ⟨N, C', q', Ψ', hΨ', hC', h1⟩ := h1 ε hε hε₁
  obtain ⟨D', R', G', hG', hD₁, hD₂, X, i, g, hi, hi', hX, hin, hout, hg, hg0⟩ :=
    h1 (a := τ 2) (b := τ 1) (c := τ 0 + 1) (s := τ 2 - 6) (s' := τ 0 + 7) (by linarith) h₁
      (by linarith) (by linarith)
  obtain ⟨e, V, he⟩ := hΨ.exists_isPlaceMap hε (by linarith) hεm hΨ' fun p hp k l hk hl =>
    (hC p k hp hk).trans (hC' p l hp hl).symm
  obtain ⟨ρ, hρ⟩ := (isCompact_place hε m).exists_bound_of_continuousOn (f := Prod.snd)
    continuousOn_snd
  have hW : IsClosed (Icc (τ 1) (τ 0 + 1) ×ˢ (tonguePoint ε '' closedBall 0 1)) := by
    refine isClosed_Icc.prod ((isCompact_closedBall _ _).image ?_).isClosed
    rw [← funext (tonguePoint_smul ε)]
    exact contMDiff_tonguePoint.continuous.comp (continuous_const_smul ε)
  exact SkeinTriangle.exists_hasParity_between hε (by linarith) he hΨ hΨ' hG hG' hW
    (fun t ht p hp hW k l => isConformalAt_changes h₁ h₀ hD hD₁ hD₂ ht hp fun h => not_le.1
      fun h' => hW ⟨h, mem_image_of_mem _ (mem_closedBall_zero_iff.2 h')⟩) (by linarith)
    (by linarith) hi hi' hX hin hout hg hg0 hJ hc (by
      rintro ⟨t, _⟩ ⟨ht, p, hp, rfl⟩
      exact hφ t ht p (mem_closedBall_zero_iff.1 hp)) hu (by linarith) (r := ρ + 1)
    fun x hx => by linarith [hρ x hx]

/-- **The inside of a neck round the last two changes** of the example is odd.  The neck lies in the
inner part of the place of the changes. -/
theorem IsAngular.exists_isPart_inside (hQ : IsAngular h U f Q) (c : ZMod 3) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
        {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
        {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
        {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
        {G : QuaternionBundle R}
        {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
        (_ : IsTripleStep Q B S τ G j) (_ : IsTorusBall B)
        (_ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
        (_ : S.IsOriented torusOrientation) (_ : τ 2 + 1 < τ 1) (_ : τ 1 + 1 < τ 0)
        {C : ConeStructure (𝓡 3) CircleSphere}
        (_ : ∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y)
        {Ψ : Circle × ℂ → CircleSphere} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
        (_ : IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ)
        (_ : IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ ρ)
        (_ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
        -- the neck
        {J : FloerSlice} (_ : J.IsEven) {e : OpenPartialHomeomorph (ℝ × J.Space) (ConeManifold D)}
        {n φ} (_ : IsLevelNeck G J e n φ)
        (_ : ∀ x, φ x ≤ 1 → x.1 ∈ Ioo (τ 1 - 4) (τ 0 + 5) ∧ x.2 ∈ Ψ '' innerPlace ε)
        (_ : ∀ x, x.1 ∈ Icc (τ 1) (τ 0 + 1) → x.2 ∈ B '' closedBall 0 1 → φ x < -1),
        ∃ (A : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)) (a : _)
          (V : _), A.IsPart G {x | φ x < 0} (Sum.rec (fun k => k.elim) fun k => k.elim)
            (Sum.rec (fun k => k.elim) fun _ => lateEnd e)
            (Sum.rec (fun k => k.elim) fun k => k.elim)
            (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a V ∧ A.HasParity 1 := by
  obtain ⟨m₀, hm₀, h1⟩ := exists_isInnerNeck_of_isHost Q (-c - 1)
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  have hm5 : 5 ≤ m := hm₀.le.trans hm
  obtain ⟨ε₁, hε₁, h1⟩ := h1 m hm
  obtain ⟨ε₂, hε₂, h2⟩ := hQ.exists_hasParity_between (-c - 1) hm5
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε' => ?_⟩
  obtain ⟨hε₁', hε₂'⟩ := le_min_iff.1 hε'
  intro B S τ D R G j hG hB hBQ hS h₁ h₀ C hC Ψ ρ hΨ hρ c₀ J hJ e n φ he hφ hφ'
  obtain ⟨hC₁, hC₂, hGh⟩ := hG.isHostChange hQ hB hBQ hC (by linarith) hΨ hρ (a := τ 2)
    (b := τ 0 + 1) le_rfl le_rfl
  -- the ball in the place
  have hBΨ (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ 1) :
      Ψ (tonguePoint ε p) = B (Knot.saddleTurn c p) := by
    have h3 := hρ.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 (by linarith))
    rwa [hρ.eq_one hp, one_smul] at h3
  -- the times
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (τ 2 + τ 0 + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨s, hs₀, hs₁, hs⟩ := exists_abs_le (Y := CircleSphere) (P := {x | φ x ≤ 1})
    (isClosed_le he.continuous continuous_const) (μ := μ) (s₀ := (τ 0 + 1 - τ 2) / 2)
    (s₁ := (τ 0 - τ 2 + 9) / 2) (by linarith) fun x hx => by
      have h4 := (hφ x hx).1
      rw [abs_lt]
      constructor <;> linarith [h4.1, h4.2]
  obtain ⟨β, hβ⟩ : ∃ β, β = (s + (τ 0 - τ 2 + 9) / 2) / 2 := ⟨_, rfl⟩
  obtain ⟨O, hO, hO', h2⟩ := h2 ε hε hε₂' hΨ hC₁ hC₂ hGh h₁ h₀ hJ he (fun t ht p hp => hφ' _ ht
    (hBΨ p hp ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2
      ((Knot.saddleTurn c).norm_map p ▸ hp)))) (u := μ - β) (u' := μ + β) (by linarith)
        (by linarith)
  -- a static neck round the given one
  have hΨ₀ : IsHost torusFloer.bundle S C (.refl CircleSphere) ε m Ψ := hΨ
  obtain ⟨K, k, l, ψ, δ, hk, hK, -, hψ₁, hψ₂⟩ := h1 ε hε hε₁' hΨ₀ hC₁ hO hO' (s := s) (β := β)
    (by linarith) (by linarith)
  have h4 := hG.exists_isLevelNeck hk hK (μ := μ) fun t ht y hy => by
    obtain ⟨q, hq, rfl⟩ := hy
    have h4 : ‖(Knot.saddleTurn c).symm q‖ ≤ 1 :=
      ((Knot.saddleTurn c).symm.norm_map q).trans_le (mem_closedBall_zero_iff.1 hq)
    have h5 := hψ₂ _ (image_closedBall_subset_innerPlace
      (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h4))) (t - μ) (abs_le.2 ⟨by linarith [ht.1],
        by linarith [ht.2]⟩)
    rwa [hBΨ _ h4, LinearIsometryEquiv.apply_symm_apply] at h5
  obtain ⟨d, hd, hZ⟩ := h4
  have hφψ (x : ℝ × CircleSphere) (hx : φ x < 1) : ψ (x.1 - μ, x.2) ≤ -1 := by
    obtain ⟨y, hy, h4⟩ := (hφ x hx.le).2
    exact h4 ▸ hψ₂ y hy _ (hs x hx.le)
  obtain ⟨hJg, hKg, hBe⟩ := h2 hK hd hφψ fun p hp => by
    have h4 := abs_lt.1 (hk.abs_fst_lt _ hp)
    refine ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, ?_⟩
    by_contra h5
    exact (hψ₁ _ _ h5).not_gt hp
  -- the example as a bordism
  have h5 := hG.exists_isPart_hasParity hQ hB hBQ hS h₁ h₀ c₀
  obtain ⟨b₀, h5⟩ := h5
  obtain ⟨Y, i, W, hY, hYi, hYo, hY1⟩ := h5 (max b₀ (β + |μ|)) (le_max_left _ _)
  have hb := le_max_right b₀ (β + |μ|)
  have h6 := hY.exists_nested he hd hφψ (fun _ _ => trivial) (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨A, B', Z, a, _, _, V, _, _, hA, hB', hZ', h6⟩ := h6
    obtain ⟨p, hp⟩ := A.exists_hasParity
    have h7 := (h6 hp (hBe hB') (hZ hb hZ')).eq hY1 (fun _ => inferInstance) fun _ => inferInstance
    rw [add_zero, add_zero] at h7
    exact ⟨A, a, V, hA, h7 ▸ hp⟩
  · rw [hYi p hp]
    exact hk.one_le (le_abs'.2 (.inl (by linarith [neg_abs_le μ]))) _
  · rw [hYo p hp]
    exact hk.one_le (le_abs'.2 (.inr (by linarith [le_abs_self μ]))) _

end FurtherProofs.SkeinTriangle

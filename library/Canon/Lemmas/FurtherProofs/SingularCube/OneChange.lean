/-
Two surfaces which stand still but for one change in each of several balls.
-/
import Canon.Lemmas.Manifold.EquationSystem.TwoSystems
import Canon.Lemmas.Manifold.IsotopyParts
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Equations
import Canon.Lemmas.FurtherProofs.SingularCube.Changes

/-!
# One change in each ball

A surface in the line times a 3-manifold stands still but for one change in each of several disjoint
balls, at different times.  Two systems of local equations of it which do not depend on the time
where the surface stands still differ by a diffeomorphism which does not move the time there.

## Main definition

* `FurtherProofs.SingularCube.IsBallTurn`: diffeomorphisms in the balls, before and after the
  change.

## Main results

* `FurtherProofs.SingularCube.IsBallTurn.exists_diffeomorph`: the balls at different stages.
* `FurtherProofs.SingularCube.IsSaddleCube.exists_isBallTurn_diffeomorph`: the two systems.
-/

open Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace FurtherProofs.SingularCube

open Orbifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Where two surfaces stand still, they agree if the links do. -/
private theorem isConformalAt_of_still {B C : ConeStructure (𝓡 3) Y}
    {E D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} {Φ : ℝ × Y → ℝ × Y} {g : Y → Y}
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) {p : ℝ × Y} (hΦ : ∀ᶠ q in 𝓝 p, Φ q = (q.1, g q.2))
    (hE : p ∈ B.stillSet E) (hD : (p.1, g p.2) ∈ C.stillSet D)
    (hBC : ∀ k l, p.2 ∈ B.source k → g p.2 ∈ C.source l →
      IsConformalAt (𝓡 3) (C.equation l ∘ g) (B.equation k) p.2)
    {k : E.Index} {l : D.Index} (hk : p ∈ E.source k) (hl : Φ p ∈ D.source l) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation l ∘ Φ) (E.equation k) p := by
  obtain ⟨b, k', hb, hk', h1⟩ := hE
  obtain ⟨c, l', hc, hl', h2⟩ := hD
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × Y => (q.1, g q.2)) := contMDiff_fst.prodMk (hg.comp contMDiff_snd)
  rw [hΦ.self_of_nhds] at hl
  have h3 := ((D.isEquationSystem.isConformalAt hl hl').trans h2).comp (x := p) hG
  have h4 : IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((C.equation c ∘ g) ∘ Prod.snd)
      (B.equation b ∘ Prod.snd) p := (hBC b c hb hc).comp contMDiff_snd
  exact ((h3.congr (hΦ.mono fun q hq => congrArg (D.equation l) hq) .rfl).trans h4).trans
    (h1.symm.trans (E.isEquationSystem.isConformalAt hk' hk))

variable {N : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y} {r : ℝ}
  {B C B' C' : ConeStructure (𝓡 3) Y} {γ : ℝ → Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y}
  {L : (Fin N → Fin 3) → Set Y}

/-- **A family of diffeomorphisms** in the balls of radius `r`.  It carries the equations `C` to `B`
at the time `0` and the equations `C'` to `B'` at the time `1`. -/
structure IsBallTurn (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) (r : ℝ)
    (B C B' C' : ConeStructure (𝓡 3) Y) (γ : ℝ → Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × Y => γ q.1 q.2
  apply_eq (s : ℝ) {y : Y} : (∀ i, y ∉ φ i '' closedBall 0 r) → γ s y = y
  apply_mem_iff (s : ℝ) {y : Y} {i : Fin N} :
    γ s y ∈ φ i '' closedBall 0 r ↔ y ∈ φ i '' closedBall 0 r
  isConformalAt (y : Y) (k : B.Index) (l : C.Index) : y ∈ B.source k → γ 0 y ∈ C.source l →
    IsConformalAt (𝓡 3) (C.equation l ∘ γ 0) (B.equation k) y
  isConformalAt' (y : Y) (k : B'.Index) (l : C'.Index) : y ∈ B'.source k → γ 1 y ∈ C'.source l →
    IsConformalAt (𝓡 3) (C'.equation l ∘ γ 1) (B'.equation k) y

/-- The unit balls are kept, too. -/
theorem IsBallTurn.apply_mem (hγ : IsBallTurn φ r B C B' C' γ) (h : IsSaddleCube L φ)
    (hr : r ≤ 1) (s : ℝ) {y : Y} {i : Fin N} (hy : y ∈ φ i '' closedBall 0 1) :
    γ s y ∈ φ i '' closedBall 0 1 := by
  by_cases h1 : ∃ j, y ∈ φ j '' closedBall 0 r
  · obtain ⟨j, hj⟩ := h1
    have h2 {t : ℝ} (ht : t ≤ 2) (k : Fin N) : φ k '' closedBall 0 t ⊆ φ k '' closedBall 0 2 :=
      image_mono (closedBall_subset_closedBall ht)
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (h.disjoint hij) (h2 one_le_two i hy) (h2 (hr.trans one_le_two) j hj)
    exact image_mono (closedBall_subset_closedBall hr) ((hγ.apply_mem_iff s).2 hj)
  · push Not at h1
    rwa [hγ.apply_eq s h1]

/-- Functions which are constant on the balls are kept. -/
private theorem IsBallTurn.apply_eq_apply (hγ : IsBallTurn φ r B C B' C' γ) (h : IsSaddleCube L φ)
    (hr : r ≤ 1) {τ : Y → ℝ} {w : Fin N → ℝ}
    (hτ : ∀ i, ∀ y ∈ φ i '' closedBall 0 1, τ y = w i) (s : ℝ) (y : Y) : τ (γ s y) = τ y := by
  by_cases hy : ∃ i, y ∈ φ i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := hy
    rw [hτ i _ hi, hτ i _ (hγ.apply_mem h hr s hi)]
  · push Not at hy
    rw [hγ.apply_eq s fun i hi => hy i (image_mono (closedBall_subset_closedBall hr) hi)]

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- There are smooth functions with given values on the balls. -/
private theorem exists_eq_of_mem_ball (h : IsSaddleCube L φ) (w : Fin N → ℝ) :
    ∃ τ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ ∧ ∀ i, ∀ y ∈ φ i '' closedBall 0 1, τ y = w i := by
  obtain ⟨τ, hτ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) (𝓡 3)
    (t := fun y => {c : ℝ | ∀ i, y ∈ φ i '' closedBall 0 1 → c = w i})
    (fun y a ha b hb s t _ _ hst i hi => by
      rw [ha i hi, hb i hi, ← add_smul, hst, one_smul]) fun x => by
    by_cases hx : ∃ i, x ∈ φ i '' closedBall 0 1
    · obtain ⟨i, q, hq, rfl⟩ := hx
      refine ⟨w i, ?_⟩
      filter_upwards [((h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball).mem_nhds
        ⟨q, closedBall_subset_ball one_lt_two hq, rfl⟩] with y hy j hj
      by_contra hij
      exact disjoint_left.1 (h.disjoint (ne_of_apply_ne w hij)) (image_mono ball_subset_closedBall
        hy) (image_mono (closedBall_subset_closedBall one_le_two) hj)
    · push Not at hx
      refine ⟨0, ?_⟩
      filter_upwards [(isClosed_iUnion_of_finite fun i => ((isCompact_closedBall 0 1).image
        (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed).isOpen_compl.mem_nhds
          (x := x) fun hx' => (mem_iUnion.1 hx').elim hx] with y hy i hi
        using absurd (mem_iUnion.2 ⟨i, hi⟩) hy
  exact ⟨τ, τ.contMDiff, fun i y hy => hτ y i hy⟩

namespace IsBallTurn

/-- **The balls at different stages.** -/
theorem exists_diffeomorph (hγ : IsBallTurn φ r B C B' C' γ) (h : IsSaddleCube L φ) (hr : r ≤ 1)
    (w : Fin N → ℝ) : ∃ χ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y,
      (∀ i, ∀ y ∈ φ i '' closedBall 0 1, χ y = γ (w i) y) ∧
        ∀ y, (∀ i, y ∉ φ i '' closedBall 0 r) → χ y = y := by
  obtain ⟨τ, h1, h2⟩ := exists_eq_of_mem_ball h w
  obtain ⟨χ, hχ⟩ := exists_diffeomorph_apply_self hγ.contMDiff h1 (hγ.apply_eq_apply h hr h2)
  exact ⟨χ, fun i y hy => by rw [hχ, h2 i y hy], fun y hy => by rw [hχ, hγ.apply_eq _ hy]⟩

/-- The balls turn at different times. -/
private theorem exists_diffeomorph_prod (hγ : IsBallTurn φ r B C B' C' γ) (h : IsSaddleCube L φ)
    (hr : r ≤ 1) (e : Fin N → ℝ) :
    ∃ Φ : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y),
      (∀ i, ∀ p, p.2 ∈ φ i '' closedBall 0 1 → Φ p = (p.1, γ (p.1 - e i) p.2)) ∧
        ∀ p, (∀ i, p.2 ∉ φ i '' closedBall 0 r) → Φ p = p := by
  obtain ⟨τ, h1, h2⟩ := exists_eq_of_mem_ball h e
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_apply_self (M := ℝ × Y)
    (θ := fun s => (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr (γ s)) (u := fun p => p.1 - τ p.2)
    ((contMDiff_fst.comp contMDiff_snd).prodMk
      (hγ.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
    (contMDiff_fst.sub (h1.comp contMDiff_snd))
    fun s p => congrArg (p.1 - ·) (hγ.apply_eq_apply h hr h2 s p.2)
  refine ⟨Φ, fun i p hp => ?_, fun p hp => ?_⟩
  · rw [hΦ, h2 i _ hp]
    rfl
  · rw [hΦ]
    exact Prod.ext rfl (hγ.apply_eq _ hp)

end IsBallTurn

/-- **Two systems of equations of a link** which agree off smaller balls differ by an isotopy in
these balls. -/
private theorem exists_isotopy_link (h : IsSaddleCube L φ) (hBC : C.zeros = B.zeros)
    (hr : (⋃ i, φ i '' ball 0 r)ᶜ ⊆ B.agreeSet C) :
    ∃ α : ℝ → Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, IsCompactlySupportedIsotopy (𝓡 3) α ∧
      (∀ t y, (∀ i, y ∉ φ i '' closedBall 0 r) → α t y = y) ∧ (∀ t, ∀ y ∈ B.zeros, α t y = y) ∧
      ∀ y k l, y ∈ B.source k → α 1 y ∈ C.source l →
        IsConformalAt (𝓡 3) (C.equation l ∘ α 1) (B.equation k) y := by
  have hK : IsCompact (⋃ i, φ i '' closedBall 0 r) := isCompact_iUnion fun i =>
    (isCompact_closedBall 0 r).image (h.isLocalDiffeomorph i).contMDiff.continuous
  obtain ⟨α, h1, h2, h3⟩ := B.isEquationSystem.exists_isotopy_of_isOpen
    (hBC ▸ C.isEquationSystem) B.isClosed_zeros (fun y _ => mem_iUnion.2 (B.exists_mem_source y))
    (fun y _ => mem_iUnion.2 (C.exists_mem_source y)) (B.isOpen_agreeSet C) hK
    (fun y hy => hr fun hy' => hy.2 (interior_maximal
      (iUnion_mono fun i => image_mono ball_subset_closedBall)
      (isOpen_iUnion fun i => (h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball) hy'))
    fun k l y hy hk hl => ConeStructure.isConformalAt_of_mem_agreeSet hy hk hl
  exact ⟨α, h1, fun t y hy => h2 t y (.inl fun hy' => (mem_iUnion.1 hy').elim hy),
    fun t y hy => h2 t y (.inr hy), fun y k l => h3 k l y⟩

/-- The first isotopy is undone before the second one begins. -/
private theorem exists_isTurn (h : IsSaddleCube L φ) (hC : C.zeros = B.zeros)
    (hC' : C'.zeros = B'.zeros) (hr1 : r < 1)
    (hr : (⋃ i, φ i '' ball 0 r)ᶜ ⊆ B.agreeSet C ∩ B'.agreeSet C') {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    ∃ γ, IsBallTurn φ r B C B' C' γ ∧ (∀ s ≤ ε / 3, γ s = γ 0) ∧ (∀ s, 1 - ε / 3 ≤ s → γ s = γ 1) ∧
      (∀ s y, ε ≤ s → s ≤ 1 - ε → γ s y = y) ∧ (∀ s ≤ ε, ∀ y, γ s y ∈ B.zeros ↔ y ∈ B.zeros) ∧
        ∀ s, 1 - ε ≤ s → ∀ y, γ s y ∈ B'.zeros ↔ y ∈ B'.zeros := by
  obtain ⟨α, hα, h1, h2, h3⟩ := exists_isotopy_link h hC fun y hy => (hr hy).1
  obtain ⟨α', hα', h1', h2', h3'⟩ := exists_isotopy_link h hC' fun y hy => (hr hy).2
  have hcl (i) : IsClosed (φ i '' closedBall 0 r) :=
    ((isCompact_closedBall 0 r).image (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed
  have hd : Pairwise (Disjoint on fun i => φ i '' closedBall 0 r) := fun i j hij =>
    (h.disjoint hij).mono (image_mono (closedBall_subset_closedBall (by linarith)))
      (image_mono (closedBall_subset_closedBall (by linarith)))
  let κ (s : ℝ) : ℝ := Real.smoothTransition (2 - 3 * s / ε)
  have hκ : ContDiff ℝ ∞ κ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hκ1 {s : ℝ} (hs : s ≤ ε / 3) : κ s = 1 := Real.smoothTransition.one_of_one_le (by
    rw [le_sub_comm, div_le_iff₀ hε]
    linarith)
  have hκ0 {s : ℝ} (hs : ε ≤ s) : κ s = 0 := Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, le_div_iff₀ hε]
    linarith)
  let γ (s : ℝ) : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y := (α' (κ (1 - s))).trans (α (κ s))
  have hγ {s : ℝ} (hs : s ≤ 1 - ε) : γ s = α (κ s) := Diffeomorph.ext fun y => by
    show α (κ s) (α' (κ (1 - s)) y) = _
    rw [hκ0 (s := 1 - s) (by linarith), hα'.2.1]
    rfl
  have hγ' {s : ℝ} (hs : ε ≤ s) : γ s = α' (κ (1 - s)) := Diffeomorph.ext fun y => by
    show α (κ s) (α' (κ (1 - s)) y) = _
    rw [hκ0 hs, hα.2.1]
    rfl
  have hz {S : Set Y} {f : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y} (hf : ∀ y ∈ S, f y = y) (y : Y) :
      f y ∈ S ↔ y ∈ S :=
    ⟨fun hy => f.injective (hf _ hy) ▸ hy, fun hy => (hf y hy).symm ▸ hy⟩
  refine ⟨γ, ⟨?_, fun s y hy => ?_, fun s y i => ?_, ?_, ?_⟩, fun s hs => ?_, fun s hs => ?_,
    fun s y hs hs' => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact hα.1.comp ((hκ.contMDiff.comp contMDiff_fst).prodMk (hα'.1.comp
      (((hκ.comp (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)))
  · show α (κ s) (α' (κ (1 - s)) y) = y
    rw [h1' _ y hy, h1 _ y hy]
  · exact (hα.apply_mem_iff hcl hd h1 _).trans (hα'.apply_mem_iff hcl hd h1' _)
  · rw [hγ (by linarith), hκ1 (by linarith)]
    exact h3
  · rw [hγ' (by linarith), hκ1 (by linarith)]
    exact h3'
  · rw [hγ (by linarith), hγ (by linarith), hκ1 hs, hκ1 (by linarith)]
  · rw [hγ' (by linarith), hγ' (by linarith), hκ1 (by linarith), hκ1 (by linarith)]
  · rw [hγ hs', hκ0 hs, hα.2.1]
    rfl
  · rw [hγ (by linarith)]
    exact hz (h2 _)
  · rw [hγ' (by linarith)]
    exact hz (h2' _)

/-- What holds near the unit sphere holds in a shell. -/
private theorem exists_shell {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ q, ‖q‖ = 1 → ∀ᶠ y in 𝓝 q, P y) :
    ∃ r < 1, ∀ q, r ≤ ‖q‖ → ‖q‖ ≤ 1 → P q := by
  have h1 : ∀ᶠ c : ℝ in 𝓝 1, ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, P (c • u) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun u hu => ?_
    have h2 : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.1 • z.2) (𝓝 (1, u)) (𝓝 u) := by
      simpa only [one_smul] using (continuous_smul.tendsto ((1 : ℝ), u))
    exact h2.eventually (hP u (mem_sphere_zero_iff_norm.1 hu))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨max (1 / 2) (1 - δ / 2), max_lt (by norm_num) (by linarith), fun q hq hq' => ?_⟩
  have h2 := (le_max_left _ _).trans hq
  have h3 := (le_max_right _ _).trans hq
  have h0 : ‖q‖ ≠ 0 := by linarith
  have h4 := h1 (y := ‖q‖) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) (‖q‖⁻¹ • q)
    (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
  rwa [smul_smul, mul_inv_cancel₀ h0, one_smul] at h4

/-- What holds at a time holds near it. -/
private theorem exists_time {X : Type*} [TopologicalSpace X] {K : Fin N → Set X}
    (hK : ∀ i, IsCompact (K i)) {W : Set (ℝ × X)} (hW : IsOpen W) {e : Fin N → ℝ}
    (he : ∀ i, ∀ y ∈ K i, (e i, y) ∈ W) :
    ∃ ε > 0, ∀ i, ∀ y ∈ K i, ∀ t, |t - e i| < ε → (t, y) ∈ W := by
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, ∀ y ∈ K i, (e i + s, y) ∈ W := eventually_all.2 fun i =>
    (hK i).eventually_forall_of_forall_eventually fun y hy =>
      ContinuousAt.eventually_mem (f := fun z : ℝ × X => (e i + z.1, z.2)) (by fun_prop)
        (hW.mem_nhds (by simpa only [add_zero] using he i y hy))
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, hε, fun i y hy t ht => ?_⟩
  have h2 := h1 (y := t - e i) (by rwa [Real.dist_eq, sub_zero]) i y hy
  rwa [add_sub_cancel] at h2

/-- **Two systems of equations of a surface with one change in each ball**, from the time `e i` to
the time `e i + 1`.  If they do not depend on the time where the surface stands still in the region
`R`, they differ there by a diffeomorphism, which does not move the time where it stands still. -/
theorem IsSaddleCube.exists_isBallTurn_diffeomorph (h : IsSaddleCube L φ)
    {D E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} (hC : C.zeros = B.zeros)
    (hC' : C'.zeros = B'.zeros)
    (hA : (⋃ i, φ i '' ball 0 1)ᶜ ⊆ B.agreeSet C ∩ B'.agreeSet C') {R : Set (ℝ × Y)}
    (hR : IsOpen R) {e : Fin N → ℝ}
    (hRe : ∀ i, ∀ t ∈ Icc (e i) (e i + 1), ∀ y ∈ φ i '' closedBall 0 1, (t, y) ∈ R)
    (hRφ : ∀ i t, ∀ y ∈ φ i '' closedBall 0 1, (t, y) ∈ R →
      ∀ z ∈ φ i '' closedBall 0 1, (t, z) ∈ R)
    (hD : ∀ p ∈ R, p ∈ D.zeros ↔ p ∈ E.zeros)
    (h₁ : ∀ p ∈ R, (∀ i, p.2 ∈ φ i '' ball 0 1 → p.1 ≤ e i) → p ∈ C.stillSet D ∩ B.stillSet E)
    (h₀ : ∀ p ∈ R, (∀ i, p.2 ∈ φ i '' ball 0 1 → e i + 1 ≤ p.1) →
      p ∈ C'.stillSet D ∩ B'.stillSet E) :
    ∃ r < 1, ∃ γ, IsBallTurn φ r B C B' C' γ ∧
      ∃ Ψ : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y),
        (∀ p, (∀ i, p.2 ∉ φ i '' closedBall 0 1) → Ψ p = p) ∧
        (∀ p i, (Ψ p).2 ∈ φ i '' closedBall 0 1 ↔ p.2 ∈ φ i '' closedBall 0 1) ∧
        (∀ i p, p.2 ∈ φ i '' closedBall 0 1 → (p.1 ≤ e i → Ψ p = (p.1, γ 0 p.2)) ∧
          (e i + 1 ≤ p.1 → Ψ p = (p.1, γ 1 p.2))) ∧
        ∀ p ∈ R, ∀ k l, p ∈ E.source k → Ψ p ∈ D.source l →
          IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation l ∘ Ψ) (E.equation k) p := by
  have hcomp (r : ℝ) (i : Fin N) : IsCompact (φ i '' closedBall 0 r) :=
    (isCompact_closedBall 0 r).image (h.isLocalDiffeomorph i).contMDiff.continuous
  have hin {i j : Fin N} {y : Y} (hi : y ∈ φ i '' closedBall 0 1) (hj : y ∈ φ j '' closedBall 0 1) :
      i = j := by_contra fun hij =>
    disjoint_left.1 (h.disjoint hij) (image_mono (closedBall_subset_closedBall one_le_two) hi)
      (image_mono (closedBall_subset_closedBall one_le_two) hj)
  -- where nothing changes
  let W₁ := C.stillSet D ∩ B.stillSet E
  let W₀ := C'.stillSet D ∩ B'.stillSet E
  have hW₁ : IsOpen W₁ := (C.isOpen_stillSet D).inter (B.isOpen_stillSet E)
  have hW₀ : IsOpen W₀ := (C'.isOpen_stillSet D).inter (B'.isOpen_stillSet E)
  have hrest₁ {i : Fin N} {t : ℝ} {y : Y} (hy : y ∈ φ i '' closedBall 0 1) (hR : (t, y) ∈ R)
      (ht : t ≤ e i) : (t, y) ∈ W₁ := h₁ _ hR fun j hj =>
    hin hy (image_mono ball_subset_closedBall hj) ▸ ht
  have hrest₀ {i : Fin N} {t : ℝ} {y : Y} (hy : y ∈ φ i '' closedBall 0 1) (hR : (t, y) ∈ R)
      (ht : e i + 1 ≤ t) : (t, y) ∈ W₀ := h₀ _ hR fun j hj =>
    hin hy (image_mono ball_subset_closedBall hj) ▸ ht
  -- nothing changes near the spheres
  obtain ⟨r, hr1, hr⟩ := exists_shell (P := fun q => ∀ i, φ i q ∈ B.agreeSet C ∩ B'.agreeSet C' ∧
      ∀ t ∈ Icc (e i) (e i + 1), (t, φ i q) ∈ W₁) fun q hq => eventually_all.2 fun i => by
    have hqi : ∀ j, φ i q ∉ φ j '' ball 0 1 := fun j hj => by
      obtain rfl := hin (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hq.le))
        (image_mono ball_subset_closedBall hj)
      obtain ⟨q', hq', h3⟩ := hj
      rw [mem_ball_zero_iff] at hq'
      rw [h.injOn i (mem_closedBall_zero_iff.2 (by linarith))
        (mem_closedBall_zero_iff.2 (by linarith)) h3, hq] at hq'
      exact lt_irrefl _ hq'
    have hc := (h.isLocalDiffeomorph i).contMDiff.continuous
    refine (hc.continuousAt.eventually_mem (((B.isOpen_agreeSet C).inter
      (B'.isOpen_agreeSet C')).mem_nhds (hA fun h1 => (mem_iUnion.1 h1).elim hqi))).and
        (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_)
    exact ContinuousAt.eventually_mem (f := fun z : EuclideanSpace ℝ (Fin 3) × ℝ => (z.2, φ i z.1))
      (by fun_prop) (hW₁.mem_nhds (h₁ _ (hRe i t ht _ (mem_image_of_mem _
        (mem_closedBall_zero_iff.2 hq.le))) fun j hj => (hqi j hj).elim))
  have hr11 (i : Fin N) : φ i '' closedBall 0 r ⊆ φ i '' closedBall 0 1 :=
    image_mono (closedBall_subset_closedBall hr1.le)
  have hr' : (⋃ i, φ i '' ball 0 r)ᶜ ⊆ B.agreeSet C ∩ B'.agreeSet C' := fun y hy => by
    by_cases h1 : y ∈ ⋃ i, φ i '' ball 0 1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h1
      exact (hr q (not_lt.1 fun h2 => hy (mem_iUnion.2 ⟨i, q, mem_ball_zero_iff.2 h2, rfl⟩))
        (mem_ball_zero_iff.1 hq).le i).1
    · exact hA h1
  -- nothing changes shortly after the beginning and before the end
  obtain ⟨ε₁, hε₁, hearly⟩ := exists_time (hcomp 1) hW₁ (e := e) fun i y hy =>
    hrest₁ hy (hRe i _ (left_mem_Icc.2 (by linarith)) y hy) le_rfl
  obtain ⟨ε₀, hε₀, hlate⟩ := exists_time (hcomp 1) hW₀ (e := fun i => e i + 1) fun i y hy =>
    hrest₀ hy (hRe i _ (right_mem_Icc.2 (by linarith)) y hy) le_rfl
  obtain ⟨ε, hε, hε', hεε₁, hεε₀⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ ε < ε₁ ∧ ε < ε₀ :=
    ⟨min (1 / 4) (min (ε₁ / 2) (ε₀ / 2)), by positivity, min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₁),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₀)⟩
  replace hearly {i : Fin N} {t : ℝ} {y : Y} (hy : y ∈ φ i '' closedBall 0 1) (hR : (t, y) ∈ R)
      (ht : t - e i ≤ ε) : (t, y) ∈ W₁ := by
    rcases le_total t (e i) with h1 | h1
    · exact hrest₁ hy hR h1
    · exact hearly i y hy t (by rw [abs_lt]; constructor <;> linarith)
  replace hlate {i : Fin N} {t : ℝ} {y : Y} (hy : y ∈ φ i '' closedBall 0 1) (hR : (t, y) ∈ R)
      (ht : 1 - ε ≤ t - e i) : (t, y) ∈ W₀ := by
    rcases le_total (e i + 1) t with h1 | h1
    · exact hrest₀ hy hR h1
    · exact hlate i y hy t (by rw [abs_lt]; constructor <;> linarith)
  -- the balls at the beginning and at the end
  obtain ⟨γ, hγ, hγ0, hγ1, hγε, hγB, hγB'⟩ := exists_isTurn h hC hC' hr1 hr' hε hε'
  obtain ⟨Φ, hΦ, hΦr⟩ := hγ.exists_diffeomorph_prod h hr1.le e
  have hγi (s : ℝ) {i : Fin N} {p : ℝ × Y} (hi : p.2 ∈ φ i '' closedBall 0 1) (hp : p ∈ R) :
      γ s p.2 ∈ φ i '' closedBall 0 1 ∧ (p.1, γ s p.2) ∈ R :=
    ⟨hγ.apply_mem h hr1.le s hi, hRφ i p.1 p.2 hi hp _ (hγ.apply_mem h hr1.le s hi)⟩
  have hz {p : ℝ × Y} (hp : p ∈ R) : Φ p ∈ D.zeros ↔ p ∈ E.zeros := by
    by_cases h1 : ∃ i, p.2 ∈ φ i '' closedBall 0 1
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨h2, h3⟩ := hγi (p.1 - e i) hi hp
      rw [hΦ i p hi]
      rcases le_total (p.1 - e i) ε with h1 | h1
      · rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (hearly h2 h3 h1).1, hC]
        exact (hγB _ h1 _).trans
          (ConeStructure.mem_zeros_iff_of_mem_stillSet (hearly hi hp h1).2).symm
      · rcases le_total (1 - ε) (p.1 - e i) with h4 | h4
        · rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (hlate h2 h3 h4).1, hC']
          exact (hγB' _ h4 _).trans
            (ConeStructure.mem_zeros_iff_of_mem_stillSet (hlate hi hp h4).2).symm
        · rw [hγε _ _ h1 h4]
          exact hD p hp
    · push Not at h1
      rw [hΦr p fun i hi => h1 i (hr11 i hi)]
      exact hD p hp
  -- the equations agree off the boxes of the changes
  have hs (p : ℝ × Y) :
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p) :=
    ((Φ.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).surjective
  let D' := D.comap Φ.contMDiff hs
  have hkey {p : ℝ × Y} (hp : p ∈ R)
      (hpK : ∀ i, p.2 ∈ φ i '' closedBall 0 r → p.1 - e i ≤ ε / 4 ∨ 1 - ε / 4 ≤ p.1 - e i) :
      p ∈ E.agreeSet D' := by
    obtain ⟨k, hk⟩ := E.exists_mem_source p
    obtain ⟨l, hl⟩ := D.exists_mem_source (Φ p)
    refine ⟨k, l, hk, hl, ?_⟩
    by_cases h1 : ∃ i, p.2 ∈ φ i '' closedBall 0 r
    · obtain ⟨i, hi⟩ := h1
      have h2 : ∀ᶠ q : ℝ × Y in 𝓝 p, q.2 ∈ φ i '' closedBall 0 1 :=
        (continuous_snd.continuousAt.eventually_mem (((h.isLocalDiffeomorph i).isOpenMap _
          isOpen_ball).mem_nhds (image_mono (closedBall_subset_ball hr1) hi))).mono
            fun q hq => image_mono ball_subset_closedBall hq
      have h3 : Tendsto (fun q : ℝ × Y => q.1 - e i) (𝓝 p) (𝓝 (p.1 - e i)) :=
        (continuous_fst.sub continuous_const).continuousAt
      rcases hpK i hi with h4 | h4
      · obtain ⟨h5, h6⟩ := hγi 0 (hr11 i hi) hp
        refine isConformalAt_of_still (γ 0).contMDiff ?_ (hearly (hr11 i hi) hp (by linarith)).2
          (hearly h5 h6 (by linarith)).1 (hγ.isConformalAt p.2) hk hl
        filter_upwards [h2, h3.eventually_lt_const (show p.1 - e i < ε / 3 by linarith)] with q hq
          hq'
        rw [hΦ i q hq, hγ0 _ hq'.le]
      · obtain ⟨h5, h6⟩ := hγi 1 (hr11 i hi) hp
        refine isConformalAt_of_still (γ 1).contMDiff ?_ (hlate (hr11 i hi) hp (by linarith)).2
          (hlate h5 h6 (by linarith)).1 (hγ.isConformalAt' p.2) hk hl
        filter_upwards [h2, h3.eventually_const_lt (show 1 - ε / 3 < p.1 - e i by linarith)] with q
          hq hq'
        rw [hΦ i q hq, hγ1 _ hq'.le]
    · push Not at h1
      have h2 : ∀ᶠ q : ℝ × Y in 𝓝 p, Φ q = (q.1, id q.2) := by
        filter_upwards [continuous_snd.continuousAt.eventually_mem ((isClosed_iUnion_of_finite
          fun i => (hcomp r i).isClosed).isOpen_compl.mem_nhds (x := p.2)
            fun h2 => (mem_iUnion.1 h2).elim h1)] with q hq
        exact hΦr q fun i hi => hq (mem_iUnion.2 ⟨i, hi⟩)
      have h3 : p.2 ∉ ⋃ i, φ i '' ball 0 r := fun h3 =>
        (mem_iUnion.1 h3).elim fun i hi => h1 i (image_mono ball_subset_closedBall hi)
      have h4 : p ∈ W₁ ∨ p ∈ W₀ := by
        by_cases h4 : ∃ i, p.2 ∈ φ i '' ball 0 1
        · obtain ⟨i, hi⟩ := h4
          have hi1 := image_mono ball_subset_closedBall hi
          rcases le_total p.1 (e i) with h5 | h5
          · exact .inl (hrest₁ hi1 hp h5)
          · rcases le_total (e i + 1) p.1 with h6 | h6
            · exact .inr (hrest₀ hi1 hp h6)
            · obtain ⟨q, hq, hqp⟩ := hi
              have h7 := (hr q (not_lt.1 fun h7 => h3 (mem_iUnion.2 ⟨i, q, mem_ball_zero_iff.2 h7,
                hqp⟩)) (mem_ball_zero_iff.1 hq).le i).2 p.1 ⟨h5, h6⟩
              rw [hqp] at h7
              exact .inl h7
        · push Not at h4
          exact .inl (h₁ p hp fun i hi => (h4 i hi).elim)
      rcases h4 with h4 | h4
      · exact isConformalAt_of_still contMDiff_id h2 h4.2 h4.1
          (fun b c hb hc => ConeStructure.isConformalAt_of_mem_agreeSet (hr' h3).1 hb hc) hk hl
      · exact isConformalAt_of_still contMDiff_id h2 h4.2 h4.1
          (fun b c hb hc => ConeStructure.isConformalAt_of_mem_agreeSet (hr' h3).2 hb hc) hk hl
  -- an isotopy in the boxes
  let K (i : Fin N) : Set (ℝ × Y) :=
    Icc (e i + ε / 4) (e i + 1 - ε / 4) ×ˢ (φ i '' closedBall 0 ((1 + r) / 2))
  have hKc (i : Fin N) : IsCompact (K i) := isCompact_Icc.prod (hcomp _ i)
  have hK1 {i : Fin N} {p : ℝ × Y} (hp : p ∈ K i) : p.2 ∈ φ i '' closedBall 0 1 :=
    image_mono (closedBall_subset_closedBall (by linarith)) hp.2
  have hKR {i : Fin N} {p : ℝ × Y} (hp : p ∈ K i) : p ∈ R :=
    hRe i p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2 (hK1 hp)
  obtain ⟨ψ, hψ, hψK, hψD⟩ := E.isEquationSystem.exists_isotopy_of_isClosed
    (V := fun l => R ∩ D'.source l) (f := D'.equation) (w := ∅) (A := E.agreeSet D')
    (K := ⋃ i, K i) (C := Rᶜ)
    { isOpen := fun l => hR.inter (D'.isEquationSystem.isOpen l)
      contMDiffOn := fun l => (D'.isEquationSystem.contMDiffOn l).mono inter_subset_right
      eq_zero_iff := fun hp => (D'.isEquationSystem.eq_zero_iff hp.2).trans (hz hp.1)
      surjective := fun hp h0 => D'.isEquationSystem.surjective hp.2 ((hz hp.1).2 h0)
      isConformalAt := fun hp hp' => D'.isEquationSystem.isConformalAt hp.2 hp'.2 }
    E.isClosed_zeros hR.isClosed_compl (fun p _ => mem_iUnion.2 (E.exists_mem_source p))
    (fun p hp => mem_iUnion.2 ((D'.exists_mem_source p).imp fun l hl => ⟨not_not.1 hp.2, hl⟩))
    (E.isOpen_agreeSet D') (isCompact_iUnion hKc)
    (disjoint_left.2 fun p hp hp' => hp' ((mem_iUnion.1 hp).elim fun i hi => hKR hi))
    (fun p hp => hkey (not_not.1 hp.1.2) fun i hi => by
      by_contra! h1
      refine hp.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset ((isOpen_Ioo.prod
        ((h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball)).mem_nhds (x := p)
          ⟨(?_ : p.1 ∈ Ioo (e i + ε / 4) (e i + 1 - ε / 4)),
            image_mono (closedBall_subset_ball (by linarith : r < (1 + r) / 2)) hi⟩)
        (subset_iUnion_of_subset i (prod_mono Ioo_subset_Icc_self
          (image_mono ball_subset_closedBall)))))
      constructor <;> linarith)
    (fun k l p hp hk hl => ConeStructure.isConformalAt_of_mem_agreeSet hp hk hl.2)
    fun p hp => by
      obtain ⟨k, hk⟩ := E.exists_mem_source p
      refine ⟨E.equation k, ?_, E.isEquationSystem.surjective hk hp.1⟩
      filter_upwards [(E.isEquationSystem.isOpen k).mem_nhds hk, E.eventually_contMDiffAt hk] with
        q hq hq' using ⟨hq', E.isEquationSystem.eq_zero_iff hq, False.elim⟩
  have hψ1 {p : ℝ × Y} (hp : ∀ i, p ∉ K i) : ψ 1 p = p :=
    hψK 1 p (.inl fun h => (mem_iUnion.1 h).elim hp)
  have hψi {p : ℝ × Y} {i : Fin N} : ψ 1 p ∈ K i ↔ p ∈ K i :=
    hψ.apply_mem_iff (fun i => (hKc i).isClosed)
      (fun i j hij => disjoint_left.2 fun p hp hp' => hij (hin (hK1 hp) (hK1 hp')))
      (fun t p hp => hψK t p (.inl fun h => (mem_iUnion.1 h).elim hp)) 1
  have hball {y z : Y} (hy : z = y ∨ ∃ j, y ∈ φ j '' closedBall 0 1 ∧ z ∈ φ j '' closedBall 0 1)
      (i : Fin N) : z ∈ φ i '' closedBall 0 1 ↔ y ∈ φ i '' closedBall 0 1 := by
    obtain rfl | ⟨j, h1, h2⟩ := hy
    · rfl
    · exact ⟨fun h3 => hin h2 h3 ▸ h1, fun h3 => hin h1 h3 ▸ h2⟩
  refine ⟨r, hr1, γ, hγ, (ψ 1).trans Φ, fun p hp => ?_, fun p i => ?_, fun i p hi =>
    ⟨fun ht => ?_, fun ht => ?_⟩, fun p hp k l hk hl => hψD k l p (not_not.2 hp) hk ⟨?_, hl⟩⟩
  · show Φ (ψ 1 p) = p
    rw [hψ1 fun i hi => hp i (hK1 hi), hΦr p fun i hi => hp i (hr11 i hi)]
  · show (Φ (ψ 1 p)).2 ∈ _ ↔ _
    refine (hball (y := (ψ 1 p).2) ?_ i).trans (hball ?_ i)
    · by_cases h1 : ∃ j, (ψ 1 p).2 ∈ φ j '' closedBall 0 1
      · obtain ⟨j, hj⟩ := h1
        refine .inr ⟨j, hj, ?_⟩
        rw [hΦ j _ hj]
        exact hγ.apply_mem h hr1.le _ hj
      · push Not at h1
        exact .inl (congrArg Prod.snd (hΦr _ fun i hi => h1 i (hr11 i hi)))
    · by_cases h1 : ∃ j, p ∈ K j
      · obtain ⟨j, hj⟩ := h1
        exact .inr ⟨j, hK1 hj, hK1 (hψi.2 hj)⟩
      · push Not at h1
        exact .inl (congrArg Prod.snd (hψ1 h1))
  · show Φ (ψ 1 p) = _
    rw [hψ1 fun j hj => ?_, hΦ i p hi, hγ0 _ (by linarith)]
    obtain rfl := hin hi (hK1 hj)
    linarith [hj.1.1]
  · show Φ (ψ 1 p) = _
    rw [hψ1 fun j hj => ?_, hΦ i p hi, hγ1 _ (by linarith)]
    obtain rfl := hin hi (hK1 hj)
    linarith [hj.1.2]
  · by_cases h1 : ∃ j, p ∈ K j
    · obtain ⟨j, hj⟩ := h1
      exact hKR (hψi.2 hj)
    · push Not at h1
      rwa [hψ1 h1]

end FurtherProofs.SingularCube

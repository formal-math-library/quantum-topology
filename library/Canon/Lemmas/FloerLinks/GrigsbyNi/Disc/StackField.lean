/-
A field that crosses the discs of a stack upwards and follows its lines.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StackOrder
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The field of a stack

Below the bottom disc, in each layer and above the top disc a height without critical points is
given; the directions in which all heights present at a point grow form a nonempty convex cone,
which contains the velocities of the lines.  A partition of unity gives one field in these cones
that is vertical near the side and far away and tangent to the segments of the lines between the
outer discs.

## Main definitions and results

* `FloerLinks.GrigsbyNi.IsStackField`
* `FloerLinks.GrigsbyNi.IsLayerStack.exists_field`
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

variable {ι : Type*}

/-- The parameters between the crossings of the outer discs. -/
def innerSegment (γ : ι → ℝ → ℂ × ℝ) (τ : ℕ → ℝ) (N : ℕ) (G : ℕ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (i : ι) :
    Set ℝ :=
  {u | τ 0 ≤ flatHeight (G 0) (γ i u) ∧ flatHeight (G N) (γ i u) ≤ τ N}

/-- Flattenings `G`, heights `F` of the layers and a field `X` along which all of them grow, which
is vertical outside the box of radius `ρ` and height `M` and tangent to the lines between the
outer discs. -/
structure IsStackField (γ : ι → ℝ → ℂ × ℝ) (τ : ℕ → ℝ) (D : ℕ → ℂ → ℂ × ℝ) (N : ℕ)
    (G : ℕ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (F : ℕ → ℂ × ℝ → ℝ) (ρ M : ℝ) (X : ℂ × ℝ → ℂ × ℝ) :
    Prop where
  flattening : ∀ j ≤ N, IsFlattening (τ j) (D j) (G j)
  contDiff_height : ∀ j < N, ContDiff ℝ ∞ (F j)
  height_mem : ∀ j < N, ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → τ j ≤ flatHeight (G j) p →
    flatHeight (G (j + 1)) p ≤ τ (j + 1) → F j p ∈ Icc (τ j) (τ (j + 1))
  rho_lt : ρ < 1
  flat : ∀ j ≤ N, ∀ p : ℂ × ℝ, ρ ≤ ‖p.1‖ ∨ M ≤ |p.2| → flatHeight (G j) p = p.2
  level_lt : ∀ j ≤ N, |τ j| < M
  contDiff : ContDiff ℝ ∞ X
  vertical : ∀ p : ℂ × ℝ, ρ ≤ ‖p.1‖ ∨ M ≤ |p.2| → X p = (0, 1)
  bottom : ∀ p, flatHeight (G 0) p ≤ τ 0 → 0 < fderiv ℝ (flatHeight (G 0)) p (X p)
  top : ∀ p, τ N ≤ flatHeight (G N) p → 0 < fderiv ℝ (flatHeight (G N)) p (X p)
  layer : ∀ j < N, ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → τ j ≤ flatHeight (G j) p →
    flatHeight (G (j + 1)) p ≤ τ (j + 1) → 0 < fderiv ℝ (F j) p (X p)
  disc : ∀ j ≤ N, ∀ p, flatHeight (G j) p = τ j → 0 < fderiv ℝ (flatHeight (G j)) p (X p)
  tangent : ∀ i, ∀ u ∈ innerSegment γ τ N G i,
    ‖(γ i u).1‖ < ρ ∧ ∃ c : ℝ, X (γ i u) = c • deriv (γ i) u

/-- Positivity at a point where it is asked on a closed set spreads to a neighbourhood. -/
theorem eventually_imp_pos {α : Type*} [TopologicalSpace α] {A : Set α} (hA : IsClosed A)
    {f : α → ℝ} {p : α} (hf : ContinuousAt f p) (h : p ∈ A → 0 < f p) :
    ∀ᶠ q in 𝓝 p, q ∈ A → 0 < f q := by
  by_cases hp : p ∈ A
  · exact (hf.eventually (eventually_gt_nhds (h hp))).mono fun q hq _ => hq
  · exact (hA.isOpen_compl.eventually_mem hp).mono fun q hq h' => absurd h' hq

/-- Convexity of a positivity condition. -/
theorem convex_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Prop) (L : E →L[ℝ] ℝ) :
    Convex ℝ {v | P → 0 < L v} := by
  intro x hx y hy a b ha hb hab hP
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [show b = 1 by linarith] using hy hP
  · nlinarith [mul_pos ha' (hx hP), mul_nonneg hb (hy hP).le]

/-- A closed range of parameters of immersed curves has a smooth field near a point extending the
velocities. -/
theorem exists_velocity_near [Finite ι] {γ : ι → ℝ → ℂ × ℝ} (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hne : ∀ i u, deriv (γ i) u ≠ 0) (hinj : Injective fun p : ι × ℝ => γ p.1 p.2)
    {I : ι → Set ℝ} (hI : ∀ i, IsCompact (I i)) {i₀ : ι} {u₀ : ℝ} :
    ∃ Y : ℂ × ℝ → ℂ × ℝ, ∃ U ∈ 𝓝 (γ i₀ u₀), ContDiffOn ℝ ∞ Y U ∧
      Y (γ i₀ u₀) = deriv (γ i₀) u₀ ∧ ∀ i, ∀ u ∈ I i, γ i u ∈ U → Y (γ i u) = deriv (γ i) u := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hne i₀ u₀)
  set f : ℝ → ℝ := fun u => ℓ (γ i₀ u) with hf
  have hfs : ContDiff ℝ ∞ f := ℓ.contDiff.comp (hγ i₀)
  have hd : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) u₀ := by
    have h1 := ℓ.hasFDerivAt.comp_hasDerivAt u₀ ((hγ i₀).differentiable (by simp) u₀).hasDerivAt
    rw [hℓ] at h1
    refine h1.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  set ψ := hfs.contDiffAt.localInverse hd (by simp)
  have hψs : ContDiffAt ℝ ∞ ψ (f u₀) := hfs.contDiffAt.to_localInverse hd (by simp)
  have hψl : ∀ᶠ u in 𝓝 u₀, ψ (f u) = u :=
    (hfs.contDiffAt.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
  set Y : ℂ × ℝ → ℂ × ℝ := fun q => deriv (γ i₀) (ψ (ℓ q))
  have hYs : ∀ᶠ q in 𝓝 (γ i₀ u₀), ∀ m : ℕ, ContDiffAt ℝ m ψ (ℓ q) := by
    have hev : ∀ᶠ y in 𝓝 (f u₀), ∀ m : ℕ, ContDiffAt ℝ m ψ y := by
      obtain ⟨e, he, heq⟩ : ∃ e : OpenPartialHomeomorph ℝ ℝ, u₀ ∈ e.source ∧ ⇑e = f :=
        ⟨hfs.contDiffAt.toOpenPartialHomeomorph f hd (by simp),
          hfs.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), rfl⟩
      have hψe : ∀ᶠ u in 𝓝 u₀, ψ (e u) = u ∧ deriv f u ≠ 0 := by
        refine (heq ▸ hψl).and ?_
        have hd1 : deriv f u₀ = 1 := by
          simpa using hd.hasDerivAt.deriv
        exact (hfs.continuous_deriv (by simp)).continuousAt.eventually_ne (by rw [hd1]; exact one_ne_zero)
      obtain ⟨W, hW, hWo, hW0⟩ := _root_.eventually_nhds_iff.1 hψe
      have hopen : IsOpen (e '' (W ∩ e.source)) :=
        e.isOpen_image_of_subset_source (hWo.inter e.open_source) inter_subset_right
      refine Filter.eventually_of_mem (hopen.mem_nhds ⟨u₀, ⟨hW0, he⟩, congrFun heq u₀⟩) ?_
      rintro y ⟨u, ⟨huW, hus⟩, rfl⟩ m
      obtain ⟨hu, hud⟩ := hW u huW
      have hsymm : ψ =ᶠ[𝓝 (e u)] e.symm := by
        filter_upwards [hopen.mem_nhds ⟨u, ⟨huW, hus⟩, rfl⟩] with y ⟨v, ⟨hv, hvs⟩, hvy⟩
        rw [← hvy, (hW v hv).1, e.left_inv hvs]
      refine (e.contDiffAt_symm_deriv hud (e.map_source hus) ?_ ?_).congr_of_eventuallyEq hsymm
      · rw [e.left_inv hus, heq]
        exact (hfs.differentiable (by simp) u).hasDerivAt
      · rw [e.left_inv hus, heq]
        exact hfs.contDiffAt.of_le (by exact_mod_cast le_top)
    exact (ℓ.continuous.tendsto (γ i₀ u₀)).eventually hev
  have hYl : ∀ i, ∀ᶠ q in 𝓝 (γ i₀ u₀), ∀ u ∈ I i, γ i u = q → Y q = deriv (γ i) u := fun i => by
    refine (hI i).eventually_forall_of_forall_eventually
      (P := fun q u => γ i u = q → Y q = deriv (γ i) u) fun u _ => ?_
    by_cases he : γ i u = γ i₀ u₀
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj (a₁ := (i, u)) (a₂ := (i₀, u₀)) he)
      filter_upwards [continuous_snd.continuousAt.eventually (p := fun v => ψ (f v) = v) hψl]
        with w hw hwe
      show deriv (γ i) (ψ (ℓ w.1)) = deriv (γ i) w.2
      rw [← hwe, show ℓ (γ i w.2) = f w.2 from rfl, hw]
    · exact ((isOpen_ne_fun ((hγ i).continuous.comp continuous_snd) continuous_fst).eventually_mem
        (show ((γ i₀ u₀, u) : (ℂ × ℝ) × ℝ) ∈ _ from he)).mono fun w hw hwe => absurd hwe hw
  refine ⟨Y, _, hYs.and (eventually_all.2 hYl), fun q hq => ContDiffAt.contDiffWithinAt ?_, ?_,
    fun i u hu hm => hm.2 i u hu rfl⟩
  · have hψ' : ContDiffAt ℝ ∞ ψ (ℓ q) := contDiffAt_infty.2 hq.1
    exact ((contDiff_infty_iff_deriv.1 (hγ i₀)).2.contDiffAt).comp q
      (hψ'.comp q ℓ.contDiff.contDiffAt)
  · show deriv (γ i₀) (ψ (f u₀)) = deriv (γ i₀) u₀
    rw [hψl.self_of_nhds]

namespace IsLayerStack

variable [Fintype ι] {γ : ι → ℝ → ℂ × ℝ} {τ : ℕ → ℝ} {D : ℕ → ℂ → ℂ × ℝ} {N : ℕ}

omit [Fintype ι] in
/-- The parameters between the crossings form an interval. -/
theorem innerSegment_eq (h : IsLayerStack γ τ D N) (hN : 0 < N)
    {G : ℕ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : ∀ j ≤ N, IsFlattening (τ j) (D j) (G j)) (i : ι) :
    ∃ u₀ u₁, γ i u₀ ∈ D 0 '' ball 0 1 ∧ γ i u₁ ∈ D N '' ball 0 1 ∧
      innerSegment γ τ N G i = Icc u₀ u₁ := by
  obtain ⟨u₀, h0, -⟩ := h.crossing i 0 (Nat.zero_le N)
  obtain ⟨u₁, h1, huniq⟩ := h.crossing i N le_rfl
  refine ⟨u₀, u₁, h0, h1, ext fun u => and_congr
    (h.le_flatHeight_iff hN (Nat.zero_le N) (hG 0 (Nat.zero_le N)) h0 u) ?_⟩
  rcases lt_trichotomy u u₁ with hlt | rfl | hgt
  · exact iff_of_true (le_of_not_ge fun hle => hlt.not_ge
      ((h.le_flatHeight_iff hN le_rfl (hG N le_rfl) h1 u).1 hle)) hlt.le
  · refine iff_of_true (le_of_eq ?_) le_rfl
    obtain ⟨z, hz, he⟩ := h1
    rw [← he]
    exact ((hG N le_rfl).flatHeight_eq_iff ((h.disc N le_rfl).mapsTo z hz).le).2
      ⟨z, ball_subset_closedBall hz, rfl⟩
  · refine iff_of_false (fun hle => ?_) hgt.not_ge
    have heq : flatHeight (G N) (γ i u) = τ N :=
      le_antisymm hle ((h.le_flatHeight_iff hN le_rfl (hG N le_rfl) h1 u).2 hgt.le)
    exact hgt.ne' (huniq u ((hG N le_rfl).mem_image_ball (h.disc N le_rfl) (h.mapsTo i u) heq))

/-- **The field of a stack exists.** -/
theorem exists_field (h : IsLayerStack γ τ D N) (hN : 0 < N) :
    ∃ G F ρ M X, IsStackField γ τ D N G F ρ M X := by
  have hflat : ∀ j, ∃ G, j ≤ N → IsFlattening (τ j) (D j) G := fun j => by
    by_cases hj : j ≤ N
    · obtain ⟨G, hG, hK⟩ := (h.disc j hj).exists_diffeomorph
      exact ⟨G, fun _ => ⟨hG, hK⟩⟩
    · exact ⟨Diffeomorph.refl _ _ _, fun h' => absurd h' hj⟩
  choose G hG using hflat
  have hheight : ∀ j, ∃ F : ℂ × ℝ → ℝ, j < N → ContDiff ℝ ∞ F ∧ (∀ p, ∃ v, 0 < fderiv ℝ F p v) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F (D j z) = τ j ∧ F (D (j + 1) z) = τ (j + 1)) ∧
      (∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → τ j ≤ flatHeight (G j) p →
        flatHeight (G (j + 1)) p ≤ τ (j + 1) → F p ∈ Icc (τ j) (τ (j + 1))) ∧
      (∀ p : ℂ × ℝ, ‖p.1‖ = 1 → p.2 ∈ Icc (τ j) (τ (j + 1)) →
        F p = p.2 ∧ fderiv ℝ F p (0, 1) = 1) ∧
      ∀ i u, τ j ≤ flatHeight (G j) (γ i u) → flatHeight (G (j + 1)) (γ i u) ≤ τ (j + 1) →
        0 < fderiv ℝ F (γ i u) (deriv (γ i) u) := fun j => by
    by_cases hj : j < N
    · obtain ⟨F, hF⟩ := h.exists_layer_height hj (hG j hj.le) (hG (j + 1) hj)
      exact ⟨F, fun _ => hF⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose F hF using hheight
  have hflat : ∀ j, ∃ ρ < (1 : ℝ), ∃ M : ℝ, j ≤ N → ∀ p : ℂ × ℝ, ρ < ‖p.1‖ ∨ M < |p.2| →
      flatHeight (G j) p = p.2 ∧
        fderiv ℝ (flatHeight (G j)) p = ContinuousLinearMap.snd ℝ ℂ ℝ := fun j => by
    by_cases hj : j ≤ N
    · obtain ⟨ρ, hρ, M, hM⟩ := (hG j hj).exists_support
      exact ⟨ρ, hρ, M, fun _ => hM⟩
    · exact ⟨0, one_pos, 0, fun h' => absurd h' hj⟩
  choose ρ₁ hρ₁ M₁ hM₁ using hflat
  -- the radius at which the layer heights still grow vertically
  set bad : ℕ → Set (ℂ × ℝ) := fun j =>
    {p | ‖p.1‖ ≤ 1 ∧ p.2 ∈ Icc (τ j) (τ (j + 1)) ∧ fderiv ℝ (F j) p (0, 1) ≤ 0}
  have hbad : ∀ j, ∃ r < (1 : ℝ), j < N → ∀ p ∈ bad j, ‖p.1‖ ≤ r := fun j => by
    by_cases hj : j < N
    swap
    · exact ⟨0, one_pos, fun h' => absurd h' hj⟩
    rcases (bad j).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, fun _ p hp => by simp [he] at hp⟩
    have hc : IsCompact (bad j) := by
      refine ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
        ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
          ((isClosed_Icc.preimage continuous_snd).inter
            (isClosed_le (((hF j hj).1.continuous_fderiv (by simp)).clm_apply continuous_const)
              continuous_const))) fun p hp => ⟨mem_closedBall_zero_iff.2 hp.1, hp.2.1⟩
    obtain ⟨q, hq, hmax⟩ := hc.exists_isMaxOn hne (continuous_norm.comp continuous_fst).continuousOn
    refine ⟨‖q.1‖, hq.1.lt_of_ne fun e => ?_, fun _ p hp => hmax hp⟩
    have := ((hF j hj).2.2.2.2.1 q e hq.2.1).2
    linarith [hq.2.2]
  choose r hr hrbad using hbad
  -- the segments of the lines
  have hseg : ∀ i, IsCompact (innerSegment γ τ N G i) := fun i => by
    obtain ⟨a, b, -, -, he⟩ := h.innerSegment_eq hN hG i
    rw [he]
    exact isCompact_Icc
  set S := ⋃ i, γ i '' innerSegment γ τ N G i
  have hS : IsCompact S := isCompact_iUnion fun i => (hseg i).image (h.contDiff i).continuous
  obtain ⟨σ, hσ, B, hSb⟩ : ∃ σ < (1 : ℝ), ∃ B : ℝ, ∀ p ∈ S, ‖p.1‖ ≤ σ ∧ |p.2| ≤ B := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, 0, fun p hp => by simp [he] at hp⟩
    obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn hne (continuous_norm.comp continuous_fst).continuousOn
    obtain ⟨q', -, hmax'⟩ := hS.exists_isMaxOn hne (continuous_abs.comp continuous_snd).continuousOn
    obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hq
    exact ⟨_, h.mapsTo i u, _, fun p hp => ⟨hmax hp, hmax' hp⟩⟩
  -- one radius and one height
  set s := Finset.range (N + 1)
  have hs : s.Nonempty := Finset.nonempty_range_add_one
  set ρ₀ := max σ (max (s.sup' hs ρ₁) (s.sup' hs r))
  have hρ₀ : ρ₀ < 1 := max_lt hσ (max_lt ((Finset.sup'_lt_iff hs).2 fun j _ => hρ₁ j)
    ((Finset.sup'_lt_iff hs).2 fun j _ => hr j))
  set ρ := (ρ₀ + 1) / 2 with hρ
  set M := max |B| (max (s.sup' hs M₁) (s.sup' hs fun j => |τ j|)) + 1 with hM
  have hjs : ∀ {j}, j ≤ N → j ∈ s := fun hj => Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  have hρj : ∀ j ≤ N, ρ₁ j < ρ ∧ r j < ρ := fun j hj => by
    have a1 := Finset.le_sup' ρ₁ (hjs hj)
    have a2 := Finset.le_sup' r (hjs hj)
    have b1 : s.sup' hs ρ₁ ≤ ρ₀ := (le_max_left _ _).trans (le_max_right _ _)
    have b2 : s.sup' hs r ≤ ρ₀ := (le_max_right _ _).trans (le_max_right _ _)
    constructor <;> linarith
  have hMj : ∀ j ≤ N, M₁ j < M ∧ |τ j| < M := fun j hj => by
    have a1 := Finset.le_sup' M₁ (hjs hj)
    have a2 := Finset.le_sup' (fun j => |τ j|) (hjs hj)
    have b1 : s.sup' hs M₁ ≤ max |B| (max (s.sup' hs M₁) (s.sup' hs fun j => |τ j|)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have b2 : s.sup' hs (fun j => |τ j|) ≤ max |B| (max (s.sup' hs M₁) (s.sup' hs fun j => |τ j|)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    constructor <;> linarith
  set Z : Set (ℂ × ℝ) := {p | ρ ≤ ‖p.1‖ ∨ M ≤ |p.2|}
  have hZ : IsClosed Z := (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).union
    (isClosed_le continuous_const (continuous_abs.comp continuous_snd))
  have hZflat : ∀ j ≤ N, ∀ p ∈ Z, flatHeight (G j) p = p.2 ∧
      fderiv ℝ (flatHeight (G j)) p = ContinuousLinearMap.snd ℝ ℂ ℝ := fun j hj p hp =>
    hM₁ j hj p (hp.imp (fun a => (hρj j hj).1.trans_le a) fun a => (hMj j hj).1.trans_le a)
  have hsegρ : ∀ i, ∀ u ∈ innerSegment γ τ N G i, ‖(γ i u).1‖ < ρ ∧ γ i u ∉ Z := by
    intro i u hu
    obtain ⟨a1, a2⟩ := hSb _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hu⟩)
    have b1 : σ ≤ ρ₀ := le_max_left _ _
    have b2 : |B| ≤ max |B| (max (s.sup' hs M₁) (s.sup' hs fun j => |τ j|)) := le_max_left _ _
    refine ⟨by linarith, fun hz => ?_⟩
    rcases hz with hz | hz
    · linarith
    · linarith [le_abs_self B]
  -- the cones
  let Q : ℕ → Set (ℂ × ℝ) := fun j =>
    {p | ‖p.1‖ ≤ 1 ∧ τ j ≤ flatHeight (G j) p ∧ flatHeight (G (j + 1)) p ≤ τ (j + 1)}
  let C : ℂ × ℝ → Set (ℂ × ℝ) := fun p => {v |
    ((flatHeight (G 0) p ≤ τ 0 → 0 < fderiv ℝ (flatHeight (G 0)) p v) ∧
      (τ N ≤ flatHeight (G N) p → 0 < fderiv ℝ (flatHeight (G N)) p v) ∧
      (∀ j < N, p ∈ Q j → 0 < fderiv ℝ (F j) p v) ∧
      (∀ j ≤ N, flatHeight (G j) p = τ j → 0 < fderiv ℝ (flatHeight (G j)) p v)) ∧
    (p ∈ Z → v = (0, 1)) ∧
    ∀ i, ∀ u ∈ innerSegment γ τ N G i, γ i u = p → ∃ c : ℝ, v = c • deriv (γ i) u}
  have hconv : ∀ p, Convex ℝ (C p) := fun p => by
    intro x hx y hy a b ha hb hab
    obtain ⟨⟨x1, x2, x3, x4⟩, x5, x6⟩ := hx
    obtain ⟨⟨y1, y2, y3, y4⟩, y5, y6⟩ := hy
    refine ⟨⟨convex_pos _ _ x1 y1 ha hb hab, convex_pos _ _ x2 y2 ha hb hab,
      fun j hj => convex_pos _ _ (x3 j hj) (y3 j hj) ha hb hab,
      fun j hj => convex_pos _ _ (x4 j hj) (y4 j hj) ha hb hab⟩, fun hp => ?_, fun i u hu hp => ?_⟩
    · rw [x5 hp, y5 hp, ← add_smul, hab, one_smul]
    · obtain ⟨c, hc⟩ := x6 i u hu hp
      obtain ⟨d, hd⟩ := y6 i u hu hp
      exact ⟨a * c + b * d, by rw [hc, hd, smul_smul, smul_smul, ← add_smul]⟩
  -- positive directions spread
  have hspread : ∀ p (Y : ℂ × ℝ → ℂ × ℝ), ContinuousAt Y p →
      ((flatHeight (G 0) p ≤ τ 0 → 0 < fderiv ℝ (flatHeight (G 0)) p (Y p)) ∧
      (τ N ≤ flatHeight (G N) p → 0 < fderiv ℝ (flatHeight (G N)) p (Y p)) ∧
      (∀ j < N, p ∈ Q j → 0 < fderiv ℝ (F j) p (Y p)) ∧
      (∀ j ≤ N, flatHeight (G j) p = τ j → 0 < fderiv ℝ (flatHeight (G j)) p (Y p))) →
      ∀ᶠ q in 𝓝 p, (flatHeight (G 0) q ≤ τ 0 → 0 < fderiv ℝ (flatHeight (G 0)) q (Y q)) ∧
      (τ N ≤ flatHeight (G N) q → 0 < fderiv ℝ (flatHeight (G N)) q (Y q)) ∧
      (∀ j < N, q ∈ Q j → 0 < fderiv ℝ (F j) q (Y q)) ∧
      (∀ j ≤ N, flatHeight (G j) q = τ j → 0 < fderiv ℝ (flatHeight (G j)) q (Y q)) := by
    intro p Y hY ⟨p1, p2, p3, p4⟩
    have hg : ∀ j, Continuous (flatHeight (G j)) := fun j => (contDiff_flatHeight _).continuous
    have hgd : ∀ j, ContinuousAt (fun q => fderiv ℝ (flatHeight (G j)) q (Y q)) p := fun j =>
      ((contDiff_flatHeight _).continuous_fderiv (by simp)).continuousAt.clm_apply hY
    have e1 := eventually_imp_pos (isClosed_le (hg 0) continuous_const) (hgd 0) p1
    have e2 := eventually_imp_pos (isClosed_le continuous_const (hg N)) (hgd N) p2
    have e3 : ∀ j ∈ s, ∀ᶠ q in 𝓝 p, j < N → q ∈ Q j → 0 < fderiv ℝ (F j) q (Y q) := by
      intro j _
      by_cases hj : j < N
      · have hA : IsClosed (Q j) :=
          (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
            ((isClosed_le continuous_const (hg j)).inter (isClosed_le (hg (j + 1)) continuous_const))
        exact (eventually_imp_pos hA (((hF j hj).1.continuous_fderiv (by simp)).continuousAt.clm_apply
          hY) (p3 j hj)).mono fun q hq _ => hq
      · exact Eventually.of_forall fun q h' => absurd h' hj
    have e4 : ∀ j ∈ s, ∀ᶠ q in 𝓝 p,
        flatHeight (G j) q = τ j → 0 < fderiv ℝ (flatHeight (G j)) q (Y q) := fun j hj =>
      eventually_imp_pos (isClosed_eq (hg j) continuous_const) (hgd j)
        (p4 j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
    filter_upwards [e1, e2, (eventually_all_finset s).2 e3, (eventually_all_finset s).2 e4]
      with q a1 a2 a3 a4
    exact ⟨a1, a2, fun j hj => a3 j (hjs hj.le) hj, fun j hj => a4 j (hjs hj)⟩
  have hQne : ∀ {i j}, i < j → j < N → ∀ {p : ℂ × ℝ}, p ∈ Q i → p ∈ Q j →
      j = i + 1 ∧ flatHeight (G j) p = τ j := fun hij hj _ hi hj' =>
    h.layer_unique hG hij hj hi.2.2 hj'.2.1
  have hloc : ∀ p, ∃ U ∈ 𝓝 p, ∃ g : ℂ × ℝ → ℂ × ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ q ∈ U, g q ∈ C q := by
    intro p
    by_cases hpZ : p ∈ Z
    · -- near the side and far away: vertical
      have hpos := hspread p (fun _ => (0, 1)) continuousAt_const ⟨
        fun _ => by rw [(hZflat 0 (Nat.zero_le N) p hpZ).2]; exact one_pos,
        fun _ => by rw [(hZflat N le_rfl p hpZ).2]; exact one_pos, fun j hj hp => ?_,
        fun j hj _ => by rw [(hZflat j hj p hpZ).2]; exact one_pos⟩
      · have hoff : ∀ᶠ q in 𝓝 p, q ∉ S := hS.isClosed.isOpen_compl.eventually_mem fun hpS => by
          obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hpS
          exact (hsegρ i u hu).2 hpZ
        refine ⟨_, hpos.and hoff, fun _ => (0, 1), contDiffOn_const, fun q hq => ?_⟩
        exact ⟨hq.1, fun _ => rfl, fun i u hu e => absurd (show q ∈ S from mem_iUnion.2 ⟨i, u, hu, e⟩) hq.2⟩
      · obtain ⟨hp1, hp2, hp3⟩ := hp
        rw [(hZflat j hj.le p hpZ).1] at hp2
        rw [(hZflat (j + 1) hj p hpZ).1] at hp3
        rcases hpZ with hρp | hMp
        · exact not_le.1 fun hle =>
            absurd (hrbad j hj p ⟨hp1, ⟨hp2, hp3⟩, hle⟩) (not_le.2 ((hρj j hj.le).2.trans_le hρp))
        · rcases le_abs.1 hMp with h' | h'
          · linarith [(abs_lt.1 (hMj (j + 1) hj).2).2]
          · linarith [(abs_lt.1 (hMj j hj.le).2).1]
    have hnotZ : ∀ᶠ q in 𝓝 p, q ∉ Z := hZ.isOpen_compl.eventually_mem hpZ
    by_cases hpS : p ∈ S
    · -- on a segment: its velocity
      obtain ⟨i₀, u₀, hu₀, rfl⟩ := mem_iUnion.1 hpS
      obtain ⟨Y, U, hU, hYs, hY0, hYl⟩ :=
        exists_velocity_near h.contDiff h.deriv_ne_zero h.injective hseg (i₀ := i₀) (u₀ := u₀)
      have hYc : ContinuousAt Y (γ i₀ u₀) := (hYs.continuousOn).continuousAt hU
      have hcross : ∀ j ≤ N, flatHeight (G j) (γ i₀ u₀) = τ j →
          0 < fderiv ℝ (flatHeight (G j)) (γ i₀ u₀) (deriv (γ i₀) u₀) := fun j hj e =>
        h.deriv_pos_of_crossing hN hj (hG j hj)
          ((hG j hj).mem_image_ball (h.disc j hj) (h.mapsTo i₀ u₀) e)
      have hpos := hspread _ Y hYc (by
        rw [hY0]
        exact ⟨fun h' => hcross 0 (Nat.zero_le N) (le_antisymm h' hu₀.1),
          fun h' => hcross N le_rfl (le_antisymm hu₀.2 h'),
          fun j hj hp => (hF j hj).2.2.2.2.2 i₀ u₀ hp.2.1 hp.2.2, hcross⟩)
      refine ⟨_, (hpos.and hnotZ).and hU, Y, hYs.mono fun q hq => hq.2, fun q hq => ?_⟩
      exact ⟨hq.1.1, fun hz => absurd hz hq.1.2, fun i u hu e =>
        ⟨1, by rw [one_smul, ← e]; exact hYl i u hu (e ▸ hq.2)⟩⟩
    have hoff : ∀ᶠ q in 𝓝 p, q ∉ S := hS.isClosed.isOpen_compl.eventually_mem hpS
    have hp1 : ‖p.1‖ < 1 := by
      have : ¬ ρ ≤ ‖p.1‖ := fun h' => hpZ (Or.inl h')
      linarith
    suffices hex : ∃ v, (flatHeight (G 0) p ≤ τ 0 → 0 < fderiv ℝ (flatHeight (G 0)) p v) ∧
        (τ N ≤ flatHeight (G N) p → 0 < fderiv ℝ (flatHeight (G N)) p v) ∧
        (∀ j < N, p ∈ Q j → 0 < fderiv ℝ (F j) p v) ∧
        (∀ j ≤ N, flatHeight (G j) p = τ j → 0 < fderiv ℝ (flatHeight (G j)) p v) by
      obtain ⟨v, hv⟩ := hex
      refine ⟨_, ((hspread p (fun _ => v) continuousAt_const hv).and hnotZ).and hoff, fun _ => v,
        contDiffOn_const, fun q hq => ?_⟩
      exact ⟨hq.1.1, fun hz => absurd hz hq.1.2,
        fun i u hu e => absurd (show q ∈ S from mem_iUnion.2 ⟨i, u, hu, e⟩) hq.2⟩
    by_cases hdisc : ∃ k ≤ N, flatHeight (G k) p = τ k
    · -- on a disc: the vertical of its coordinates
      obtain ⟨k, hk, hkp⟩ := hdisc
      set v := fderiv ℝ (G k) ((G k).symm p) (0, 1)
      have hv : 0 < fderiv ℝ (flatHeight (G k)) p v :=
        (fderiv_flatHeight_vertical (G k) p).symm ▸ one_pos
      obtain ⟨z, hz, hzp⟩ := (hG k hk).mem_image_ball (h.disc k hk) hp1 hkp
      have hcyl : ∀ᶠ q in 𝓝 p, ‖q.1‖ ≤ 1 :=
        ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).eventually_mem hp1).mono
          fun q hq => le_of_lt hq
      refine ⟨v, fun h0 => ?_, fun hN' => ?_, fun j hj hp => ?_, fun j hj e => ?_⟩
      · obtain rfl : k = 0 := by
          by_contra hk0
          exact (h.lt_flatHeight_of_lt hG (Nat.pos_of_ne_zero hk0) hk hkp.ge).not_ge h0
        exact hv
      · obtain rfl : k = N := by
          by_contra hkN
          exact (h.flatHeight_lt_of_lt hG (hk.lt_of_ne hkN) le_rfl hkp.le).not_ge hN'
        exact hv
      · have hjk : k = j ∨ k = j + 1 := by
          rcases lt_trichotomy k j with h1 | h1 | h1
          · exact absurd hp.2.1 (h.flatHeight_lt_of_lt hG h1 hj.le hkp.le).not_ge
          · exact Or.inl h1
          · rcases (Nat.succ_le_of_lt h1).lt_or_eq with h2 | h2
            · exact absurd hp.2.2 (h.lt_flatHeight_of_lt hG h2 hk hkp.ge).not_ge
            · exact Or.inr h2.symm
        subst hzp
        obtain ⟨hFs, hFsub, hFd, hFmem, -⟩ := hF j hj
        rcases hjk with rfl | rfl
        · refine (hG k hk).fderiv_pos_of_side (h.disc k hk) hz hFs (hFsub _)
            (fun w hw => (hFd w (ball_subset_closedBall hw)).1) (Or.inl ?_) hv
          have hlt : flatHeight (G (k + 1)) (D k z) < τ (k + 1) :=
            h.flatHeight_lt_of_lt hG (Nat.lt_succ_self k) hj hkp.le
          filter_upwards [hcyl,
            (contDiff_flatHeight _).continuous.continuousAt.eventually (eventually_lt_nhds hlt)]
            with q hq1 hq2 hq3
          exact (hFmem q hq1 hq3.le hq2.le).1
        · refine (hG (j + 1) hk).fderiv_pos_of_side (h.disc (j + 1) hk) hz hFs (hFsub _)
            (fun w hw => (hFd w (ball_subset_closedBall hw)).2) (Or.inr ?_) hv
          have hlt : τ j < flatHeight (G j) (D (j + 1) z) :=
            h.lt_flatHeight_of_lt hG (Nat.lt_succ_self j) hk hkp.ge
          filter_upwards [hcyl,
            (contDiff_flatHeight _).continuous.continuousAt.eventually (eventually_gt_nhds hlt)]
            with q hq1 hq2 hq3
          exact (hFmem q hq1 hq2.le hq3.le).2
      · obtain rfl := h.eq_of_flatHeight_eq hG hj hk e hkp
        exact hv
    push Not at hdisc
    by_cases h0 : flatHeight (G 0) p ≤ τ 0
    · refine ⟨fderiv ℝ (G 0) ((G 0).symm p) (0, 1), fun _ => ?_, fun hN' => ?_, fun j hj hp => ?_,
        fun j hj e => absurd e (hdisc j hj)⟩
      · rw [fderiv_flatHeight_vertical]; exact one_pos
      · exact absurd hN' (h.flatHeight_lt_of_lt hG hN le_rfl h0).not_ge
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact absurd (le_antisymm h0 hp.2.1) (hdisc 0 (Nat.zero_le N))
        · exact absurd hp.2.1 (h.flatHeight_lt_of_lt hG hj0 hj.le h0).not_ge
    by_cases hN' : τ N ≤ flatHeight (G N) p
    · refine ⟨fderiv ℝ (G N) ((G N).symm p) (0, 1), fun h' => absurd h' h0, fun _ => ?_,
        fun j hj hp => ?_, fun j hj e => absurd e (hdisc j hj)⟩
      · rw [fderiv_flatHeight_vertical]; exact one_pos
      · rcases (Nat.succ_le_of_lt hj).lt_or_eq with h1 | h1
        · exact absurd hp.2.2 (h.lt_flatHeight_of_lt hG h1 le_rfl hN').not_ge
        · have hp3 := hp.2.2
          rw [show j + 1 = N from h1] at hp3
          exact absurd (le_antisymm hp3 hN') (hdisc N le_rfl)
    by_cases hQ : ∃ j < N, p ∈ Q j
    · obtain ⟨j, hj, hjp⟩ := hQ
      obtain ⟨v, hv⟩ := (hF j hj).2.1 p
      refine ⟨v, fun h' => absurd h' h0, fun h' => absurd h' hN', fun i hi hp => ?_,
        fun i hi e => absurd e (hdisc i hi)⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd (hQne hlt hj hp hjp).2 (hdisc j hj.le)
      · exact hv
      · exact absurd (hQne hgt hi hjp hp).2 (hdisc i hi.le)
    · push Not at hQ
      exact ⟨0, fun h' => absurd h' h0, fun h' => absurd h' hN', fun j hj hp => absurd hp (hQ j hj),
        fun j hj e => absurd e (hdisc j hj)⟩
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, ℂ × ℝ)) (n := (⊤ : ℕ∞))
    hconv fun p => by
      obtain ⟨U, hU, g, hg, hgC⟩ := hloc p
      exact ⟨U, hU, g, hg.contMDiffOn, hgC⟩
  exact ⟨G, F, ρ, M, X, ⟨hG, fun j hj => (hF j hj).1, fun j hj => (hF j hj).2.2.2.1,
    by rw [hρ]; linarith, fun j hj p hp => (hZflat j hj p hp).1, fun j hj => (hMj j hj).2,
    X.contMDiff.contDiff, fun p hp => (hX p).2.1 hp, fun p => (hX p).1.1, fun p => (hX p).1.2.1,
    fun j hj p h1 h2 h3 => (hX p).1.2.2.1 j hj ⟨h1, h2, h3⟩, fun j hj p => (hX p).1.2.2.2 j hj,
    fun i u hu => ⟨(hsegρ i u hu).1, (hX _).2.2 i u hu rfl⟩⟩⟩

end IsLayerStack

end GrigsbyNi

end FloerLinks

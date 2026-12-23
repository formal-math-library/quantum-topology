/-
Operators along a path which converge at both ends, with their formal adjoints.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Paths
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Converging terms

Let `K t` be operators on the smooth vectors of a solvable operator, with formal adjoints, such that
both have lifts to every order from the second which are bounded with all derivatives in the time
and converge at both ends.  Such terms form an algebra, which contains the terms of rank one along
converging paths and the terms which depend smoothly on a converging path.  They have order zero,
and their extensions to the completion converge.

## Main definition

* `FurtherProofs.MonopoleKnot.IsConvergingTerm hT K₀ K₁ K₀' K₁' K K'`: the operators `K t` go from
  `K₀` to `K₁`, their formal adjoints `K' t` from `K₀'` to `K₁'`.

## Main results

* `FurtherProofs.MonopoleKnot.IsConvergingTerm.rankOne`, `of_isSmoothTerm`, `mul`: examples.
* `FurtherProofs.MonopoleKnot.IsConvergingTerm.exists_isOrderZero`: terms of order zero.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- The operators `K t` have to every order from the second lifts which are bounded with all
derivatives in the time and tend to lifts of `K₀` early and of `K₁` late. -/
def HasConvergingLifts (hT : SolvableOperator T) (K₀ K₁ : End ℝ S) (K : ℝ → End ℝ S) : Prop :=
  ∀ n, 2 ≤ n → ∃ (L : ℝ → Completion S →L[ℝ] Completion S)
    (L₀ L₁ : Completion S →L[ℝ] Completion S),
    (∀ j, IsBddSmooth j L) ∧ Tendsto L atBot (𝓝 L₀) ∧ Tendsto L atTop (𝓝 L₁) ∧
      ∀ v, (∀ t, L t (hT.embed n v) = hT.embed n (K t v)) ∧
        L₀ (hT.embed n v) = hT.embed n (K₀ v) ∧ L₁ (hT.embed n v) = hT.embed n (K₁ v)

/-- **Converging terms**: the operators `K t` and their formal adjoints `K' t` have converging
lifts. -/
structure IsConvergingTerm (hT : SolvableOperator T) (K₀ K₁ K₀' K₁' : End ℝ S)
    (K K' : ℝ → End ℝ S) : Prop where
  inner_eq (t : ℝ) (v w : S) : ⟪K t v, w⟫ = ⟪v, K' t w⟫
  left : HasConvergingLifts hT K₀ K₁ K
  right : HasConvergingLifts hT K₀' K₁' K'

variable {hT : SolvableOperator T} {K₀ K₁ K₀' K₁' N₀ N₁ N₀' N₁' : End ℝ S} {K K' N N' : ℝ → End ℝ S}

namespace HasConvergingLifts

/-- Terms of rank one. -/
theorem rankOne {x y x' y' : S} {p p' : ℝ → S} (hp : IsConvergingPath hT x y p)
    (hp' : IsConvergingPath hT x' y' p') : HasConvergingLifts hT
      ((innerₗ S x).smulRight x') ((innerₗ S y).smulRight y')
      (fun t => (innerₗ S (p t)).smulRight (p' t)) := fun n _ => by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Completion S →L[ℝ] Completion S →L[ℝ] Completion S →L[ℝ] Completion S,
      ∀ a b v : S, Φ (hT.embed 0 a) (hT.embed n b) (hT.embed n v) =
        hT.embed n ((innerₗ S a).smulRight b v) := by
    refine ⟨ContinuousLinearMap.smulRightL ℝ (Completion S) (Completion S) ∘L
      ((ContinuousLinearMap.compL ℝ (Completion S) (Completion S) ℝ).flip (hT.inclusion ^ n)) ∘L
        (innerSL ℝ : Completion S →L[ℝ] Completion S →L[ℝ] ℝ), fun a b v => ?_⟩
    have h : ⟪(a : Completion S), (hT.inclusion ^ n) (hT.embed n v)⟫ = ⟪a, v⟫ := by
      rw [inclusion_pow_embed_self, Completion.inner_coe]
    rw [LinearMap.smulRight_apply, innerₗ_apply_apply, map_smul, ← h]
    rfl
  have hc : Continuous fun q : Completion S × Completion S => Φ q.1 q.2 :=
    Φ.isBoundedBilinearMap.continuous
  have hl {l : Filter ℝ} {a b : S} (h : Tendsto (fun t => hT.embed 0 (p t)) l (𝓝 (hT.embed 0 a)))
      (h' : Tendsto (fun t => hT.embed n (p' t)) l (𝓝 (hT.embed n b))) :
      Tendsto (fun t => Φ (hT.embed 0 (p t)) (hT.embed n (p' t))) l
        (𝓝 (Φ (hT.embed 0 a) (hT.embed n b))) :=
    (hc.tendsto (hT.embed 0 a, hT.embed n b)).comp (h.prodMk_nhds h')
  refine ⟨fun t => Φ (hT.embed 0 (p t)) (hT.embed n (p' t)), Φ (hT.embed 0 x) (hT.embed n x'),
    Φ (hT.embed 0 y) (hT.embed n y'), fun j => ?_,
    hl (hp.tendsto_atBot 0) (hp'.tendsto_atBot n), hl (hp.tendsto_atTop 0) (hp'.tendsto_atTop n),
    fun v => ⟨fun t => hΦ _ _ v, hΦ _ _ v, hΦ _ _ v⟩⟩
  exact (hp.isBddFieldPath 0 j).bilinear (hp'.isBddFieldPath n j) Φ

/-- Terms which depend smoothly on a vector, along a converging path. -/
theorem of_isSmoothTerm {M : S → End ℝ S} (hM : IsSmoothTerm hT M) {x y : S} {p : ℝ → S}
    (hp : IsConvergingPath hT x y p) :
    HasConvergingLifts hT (M x) (M y) fun t => M (p t) := fun n hn => by
  obtain ⟨Λ, hΛ, h⟩ := hM.exists_lift n hn
  refine ⟨fun t => Λ (hT.embed n (p t)), Λ (hT.embed n x), Λ (hT.embed n y), fun j => ?_,
    (hΛ.continuous.tendsto _).comp (hp.tendsto_atBot n),
    (hΛ.continuous.tendsto _).comp (hp.tendsto_atTop n),
    fun v => ⟨fun t => h (p t) v, h x v, h y v⟩⟩
  obtain ⟨L, hL, hpL⟩ := hp.exists_isCompact n
  refine isBddSmooth_comp (hp.isBddFieldPath n j) hΛ fun k => ?_
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
    (hΛ.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).continuousOn
  exact ⟨C, fun t => hC _ (hpL t)⟩

theorem const {Q : End ℝ S} (hQ : ∀ n, hT.IsScaleBounded n n Q) :
    HasConvergingLifts hT Q Q fun _ => Q := fun n _ => by
  refine ⟨fun _ => SolvableOperator.scaleMap (hQ n), _, _, fun j => ?_, tendsto_const_nhds,
    tendsto_const_nhds, fun v => by simp [SolvableOperator.scaleMap_embed]⟩
  have h := isBddSmooth_of_eventually_const (contDiff_const (c := (1 : ℝ))) (fun _ _ => rfl)
    (fun _ _ => rfl) j
  simpa using h.map (ContinuousLinearMap.toSpanSingleton ℝ (SolvableOperator.scaleMap (hQ n)))

variable (h : HasConvergingLifts hT K₀ K₁ K)
include h

theorem add (h' : HasConvergingLifts hT N₀ N₁ N) :
    HasConvergingLifts hT (K₀ + N₀) (K₁ + N₁) (K + N) := fun n hn => by
  by_contra hG
  obtain ⟨L, L₀, L₁, hL, h0, h1, hv⟩ := h n hn
  obtain ⟨M, M₀, M₁, hM, h0', h1', hv'⟩ := h' n hn
  refine hG ?_
  exact ⟨fun t => L t + M t, L₀ + M₀, L₁ + M₁, fun j => (hL j).add (hM j), h0.add h0', h1.add h1',
    fun v => by simp [hv, hv']⟩

theorem mul (h' : HasConvergingLifts hT N₀ N₁ N) :
    HasConvergingLifts hT (K₀ * N₀) (K₁ * N₁) (K * N) := fun n hn => by
  by_contra hG
  obtain ⟨L, L₀, L₁, hL, h0, h1, hv⟩ := h n hn
  obtain ⟨M, M₀, M₁, hM, h0', h1', hv'⟩ := h' n hn
  exact hG ⟨fun t => L t * M t, L₀ * M₀, L₁ * M₁,
    fun j => (hL j).bilinear (hM j) (ContinuousLinearMap.mul ℝ _), h0.mul h0', h1.mul h1',
    fun v => by simp [hv, hv']⟩

theorem smul {s : ℝ → ℝ} {s₀ s₁ : ℝ} (hs : ∀ j, IsBddSmooth j s) (h₀ : Tendsto s atBot (𝓝 s₀))
    (h₁ : Tendsto s atTop (𝓝 s₁)) :
    HasConvergingLifts hT (s₀ • K₀) (s₁ • K₁) fun t => s t • K t := fun n hn => by
  obtain ⟨L, L₀, L₁, hL, h0, h1, hv⟩ := h n hn
  exact ⟨fun t => s t • L t, s₀ • L₀, s₁ • L₁,
    fun j => (hs j).bilinear (hL j) (ContinuousLinearMap.lsmul ℝ ℝ), h₀.smul h0, h₁.smul h1,
    fun v => by simp [hv]⟩

end HasConvergingLifts

/-- `A` and `A'` are formal adjoints of each other, with the lifts `L` to the second order. -/
structure HasAdjointLifts (hT : SolvableOperator T) (A A' : End ℝ S)
    (L : (Completion S →L[ℝ] Completion S) × (Completion S →L[ℝ] Completion S)) : Prop where
  inner_eq (v w : S) : ⟪A v, w⟫ = ⟪v, A' w⟫
  fst_embed (v : S) : L.1 (hT.embed 2 v) = hT.embed 2 (A v)
  snd_embed (v : S) : L.2 (hT.embed 2 v) = hT.embed 2 (A' v)

namespace HasAdjointLifts

variable {A A' D D' : End ℝ S}
  {L M : (Completion S →L[ℝ] Completion S) × (Completion S →L[ℝ] Completion S)}

theorem sub (h : HasAdjointLifts hT A A' L) (h' : HasAdjointLifts hT D D' M) :
    HasAdjointLifts hT (A - D) (A' - D') (L - M) where
  inner_eq v w := by simp [inner_sub_left, inner_sub_right, h.inner_eq, h'.inner_eq]
  fst_embed v := by simp [h.fst_embed, h'.fst_embed]
  snd_embed v := by simp [h.snd_embed, h'.snd_embed]

/-- **Operators with a formal adjoint** are bounded in order zero by the norms in the second. -/
theorem norm_apply_le (h : HasAdjointLifts hT A A' L) (v : S) : ‖A v‖ ≤ ‖L‖ * ‖v‖ := by
  obtain ⟨C, -, hC⟩ := hT.exists_norm_pow_le (Nat.zero_le 2)
  have h1 : ‖(A' * A) v‖ ≤ ‖L‖ * ‖L‖ * ‖v‖ := by
    refine norm_apply_le_of_isSymmetric (K := A' * A) (fun v w => ?_) (ι := hT.embed 2) (C := C)
      (by positivity) (fun u => ?_) (fun u => ?_) v
    · rw [Module.End.mul_apply, Module.End.mul_apply, real_inner_comm, ← h.inner_eq,
        real_inner_comm, h.inner_eq]
    · rw [Module.End.mul_apply, ← h.snd_embed, ← h.fst_embed, mul_assoc]
      exact (L.2.le_opNorm _).trans (mul_le_mul (norm_snd_le L)
        ((L.1.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_fst_le L) (norm_nonneg _)))
        (norm_nonneg _) (norm_nonneg _))
    · rw [hT.norm_embed]
      exact hC u
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← real_inner_self_eq_norm_sq, h.inner_eq]
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg v)).trans_eq ?_)
  ring

/-- The extension to the completion. -/
def extension (h : HasAdjointLifts hT A A' L) : Completion S →L[ℝ] Completion S :=
  SolvableOperator.scaleMap (hT := hT) (a := 0) (b := 0) ⟨‖L‖, h.norm_apply_le⟩

theorem extension_coe (h : HasAdjointLifts hT A A' L) (v : S) :
    h.extension (v : Completion S) = (A v : Completion S) :=
  SolvableOperator.scaleMap_embed (hT := hT) (a := 0) (b := 0) _ v

/-- The extensions are as near as the lifts. -/
theorem norm_extension_sub_le (h : HasAdjointLifts hT A A' L) (h' : HasAdjointLifts hT D D' M) :
    ‖h.extension - h'.extension‖ ≤ ‖L - M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v =>
    rw [sub_apply, extension_coe, extension_coe, ← Completion.coe_sub, Completion.norm_coe,
      Completion.norm_coe]
    exact (h.sub h').norm_apply_le v

theorem inner_extension (h : HasAdjointLifts hT A A' L) (x : Completion S) (v : S) :
    ⟪h.extension x, (v : Completion S)⟫ = ⟪x, (A' v : Completion S)⟫ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u => rw [extension_coe, Completion.inner_coe, Completion.inner_coe, h.inner_eq]

/-- Limits of operators with formal adjoints, and of their extensions. -/
theorem of_tendsto {l : Filter ℝ} [l.NeBot]
    {P : ℝ → (Completion S →L[ℝ] Completion S) × (Completion S →L[ℝ] Completion S)}
    (h : ∀ t, HasAdjointLifts hT (K t) (K' t) (P t)) (hl : Tendsto P l (𝓝 L))
    (h1 : ∀ v, L.1 (hT.embed 2 v) = hT.embed 2 (A v))
    (h2 : ∀ v, L.2 (hT.embed 2 v) = hT.embed 2 (A' v)) : HasAdjointLifts hT A A' L := by
  refine ⟨fun v w => ?_, h1, h2⟩
  have h3 : Continuous
      fun M : (Completion S →L[ℝ] Completion S) × (Completion S →L[ℝ] Completion S) =>
        ⟪(hT.inclusion ^ 2) (M.1 (hT.embed 2 v)), (w : Completion S)⟫ -
          ⟪(v : Completion S), (hT.inclusion ^ 2) (M.2 (hT.embed 2 w))⟫ := by fun_prop
  have h4 := (h3.tendsto L).comp hl
  simp only [Function.comp_def, (h _).fst_embed, (h _).snd_embed, h1, h2, inclusion_pow_embed_self,
    Completion.inner_coe, (h _).inner_eq, sub_self] at h4
  exact sub_eq_zero.1 (tendsto_nhds_unique h4 tendsto_const_nhds)

end HasAdjointLifts

namespace IsConvergingTerm

/-- Terms of rank one. -/
theorem rankOne {x y x' y' : S} {p p' : ℝ → S} (hp : IsConvergingPath hT x y p)
    (hp' : IsConvergingPath hT x' y' p') : IsConvergingTerm hT
      ((innerₗ S x).smulRight x') ((innerₗ S y).smulRight y') ((innerₗ S x').smulRight x)
      ((innerₗ S y').smulRight y) (fun t => (innerₗ S (p t)).smulRight (p' t))
      (fun t => (innerₗ S (p' t)).smulRight (p t)) where
  inner_eq t v w := by
    simp [real_inner_smul_right, mul_comm, real_inner_comm]
  left := .rankOne hp hp'
  right := .rankOne hp' hp

/-- Terms which depend smoothly on a vector, along a converging path. -/
theorem of_isSmoothTerm {M : S → End ℝ S} (hM : IsSmoothTerm hT M) {x y : S} {p : ℝ → S}
    (hp : IsConvergingPath hT x y p) : IsConvergingTerm hT (M x) (M y) (M x) (M y)
      (fun t => M (p t)) (fun t => M (p t)) where
  inner_eq t := hM.isSymmetric (p t)
  left := .of_isSmoothTerm hM hp
  right := .of_isSmoothTerm hM hp

theorem const {Q Q' : End ℝ S} (hQ : ∀ n, hT.IsScaleBounded n n Q)
    (hQ' : ∀ n, hT.IsScaleBounded n n Q') (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) :
    IsConvergingTerm hT Q Q Q' Q' (fun _ => Q) (fun _ => Q') :=
  ⟨fun _ => hQQ', .const hQ, .const hQ'⟩

variable (h : IsConvergingTerm hT K₀ K₁ K₀' K₁' K K')
include h

theorem symm : IsConvergingTerm hT K₀' K₁' K₀ K₁ K' K :=
  ⟨fun t v w => by rw [real_inner_comm, ← h.inner_eq, real_inner_comm], h.right, h.left⟩

theorem add (h' : IsConvergingTerm hT N₀ N₁ N₀' N₁' N N') :
    IsConvergingTerm hT (K₀ + N₀) (K₁ + N₁) (K₀' + N₀') (K₁' + N₁') (K + N) (K' + N') where
  inner_eq t v w := by simp [inner_add_left, inner_add_right, h.inner_eq, h'.inner_eq]
  left := h.left.add h'.left
  right := h.right.add h'.right

theorem mul (h' : IsConvergingTerm hT N₀ N₁ N₀' N₁' N N') :
    IsConvergingTerm hT (K₀ * N₀) (K₁ * N₁) (N₀' * K₀') (N₁' * K₁') (K * N) (N' * K') where
  inner_eq t v w := by simp [h.inner_eq, h'.inner_eq]
  left := h.left.mul h'.left
  right := h'.right.mul h.right

theorem smul {s : ℝ → ℝ} {s₀ s₁ : ℝ} (hs : ∀ j, IsBddSmooth j s) (h₀ : Tendsto s atBot (𝓝 s₀))
    (h₁ : Tendsto s atTop (𝓝 s₁)) : IsConvergingTerm hT (s₀ • K₀) (s₁ • K₁) (s₀ • K₀') (s₁ • K₁')
      (fun t => s t • K t) (fun t => s t • K' t) where
  inner_eq t v w := by simp [real_inner_smul_left, real_inner_smul_right, h.inner_eq]
  left := h.left.smul hs h₀ h₁
  right := h.right.smul hs h₀ h₁

/-- **Converging terms have order zero**, and their extensions converge. -/
theorem exists_isOrderZero : ∃ (B : ℝ →ᵇ (Completion S →L[ℝ] Completion S))
    (B₀ B₁ : Completion S →L[ℝ] Completion S), IsOrderZero hT K B ∧ Tendsto B atBot (𝓝 B₀) ∧
      Tendsto B atTop (𝓝 B₁) ∧ (∀ v : S, B₀ v = (K₀ v : Completion S)) ∧
      (∀ v : S, B₁ v = (K₁ v : Completion S)) ∧
      ∀ x (v : S), ⟪B₁ x, (v : Completion S)⟫ = ⟪x, (K₁' v : Completion S)⟫ := by
  choose! Λ Λ₀ Λ₁ hΛ h0 h1 hv using h.left
  obtain ⟨M, M₀, M₁, hM, h0', h1', hv'⟩ := h.right 2 le_rfl
  have hp (t : ℝ) : HasAdjointLifts hT (K t) (K' t) (Λ 2 t, M t) :=
    ⟨h.inner_eq t, fun v => (hv 2 le_rfl v).1 t, fun v => (hv' v).1 t⟩
  have hl₀ := (h0 2 le_rfl).prodMk_nhds h0'
  have hl₁ := (h1 2 le_rfl).prodMk_nhds h1'
  have hp₀ : HasAdjointLifts hT K₀ K₀' (Λ₀ 2, M₀) :=
    .of_tendsto hp hl₀ (fun v => (hv 2 le_rfl v).2.1) fun v => (hv' v).2.1
  have hp₁ : HasAdjointLifts hT K₁ K₁' (Λ₁ 2, M₁) :=
    .of_tendsto hp hl₁ (fun v => (hv 2 le_rfl v).2.2) fun v => (hv' v).2.2
  have hlim {l : Filter ℝ} {A A' : End ℝ S} {L} (hA : HasAdjointLifts hT A A' L)
      (hl : Tendsto (fun t => (Λ 2 t, M t)) l (𝓝 L)) :
      Tendsto (fun t => (hp t).extension) l (𝓝 hA.extension) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun t => (hp t).norm_extension_sub_le hA) (tendsto_iff_norm_sub_tendsto_zero.1 hl))
  obtain ⟨C, hC⟩ := (hΛ 2 le_rfl 0).exists_bound
  obtain ⟨C', hC'⟩ := (hM 0).exists_bound
  have hb (t : ℝ) : ‖(Λ 2 t, M t)‖ ≤ max C C' := max_le_max (hC t) (hC' t)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (hp t).extension)
    (continuous_iff_continuousAt.2 fun t => hlim (hp t)
      (((hΛ 2 le_rfl 0).continuous.tendsto t).prodMk_nhds ((hM 0).continuous.tendsto t)))
    (‖(hp 0).extension‖ + (max C C' + max C C')) fun t => ?_, hp₀.extension, hp₁.extension,
    isOrderZero_of_isBddSmooth (fun t => (hp t).extension_coe) hΛ fun n hn t x => ?_,
    hlim hp₀ hl₀, hlim hp₁ hl₁, hp₀.extension_coe, hp₁.extension_coe, hp₁.inner_extension⟩
  · exact (norm_le_insert' _ (hp 0).extension).trans (add_le_add le_rfl
      (((hp t).norm_extension_sub_le (hp 0)).trans ((norm_sub_le _ _).trans
        (add_le_add (hb t) (hb 0)))))
  · refine DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := n)
      (f := (hT.inclusion ^ n).comp (Λ n t))
      (f' := (hp t).extension.comp (hT.inclusion ^ n)) fun u => ?_) x
    simp only [ContinuousLinearMap.comp_apply, (hv n hn u).1 t, inclusion_pow_embed_self,
      HasAdjointLifts.extension_coe]

end IsConvergingTerm

end FurtherProofs.MonopoleKnot

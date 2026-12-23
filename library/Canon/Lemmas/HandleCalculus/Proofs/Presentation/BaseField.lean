/-
The field of a presentation before the closing flow is added.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Frontier
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.RateField

/-!
# The base field of a presentation

A smooth field leaves the hollow ball of a presentation, enters the second one, and in each handle
brings down the first radius away from the core and raises the second away from the cocore; near
the centres of the handles it is linear.

## Main definitions

* `HandleCalculus.Presentation.Data.pureBox`: where the field is linear;
* `HandleCalculus.Presentation.Data.IsBaseField`.

## Main results

* `HandleCalculus.Presentation.Data.exists_baseField`.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Kirby (secondCoord hollowBall)
open HandleCalculus.HollowModel (hollowFun mem_hollowBall_iff contDiff_hollowFun)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}

namespace Data

/-- The part of a handle in which the field is linear. -/
abbrev pureBox : Set (ℂ × ℂ) := closedBall (0 : ℂ) (3 / 4) ×ˢ closedBall (0 : ℂ) (1 / 2)

omit [T2Space M] in
theorem pureBox_subset : pureBox ⊆ bidisc :=
  Set.prod_mono (closedBall_subset_closedBall (by norm_num))
    (closedBall_subset_closedBall (by norm_num))

variable (D : Data M o t c ε)

/-- A smooth field crossing the frontiers of the pieces as wanted, linear near the centres of the
handles. -/
structure IsBaseField (V : M → E4) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M)
  /-- It leaves the hollow ball. -/
  ball_pos : ∀ p ∈ hollowBall (range c) ε, ∀ a, hollowFun c ε a p = 0 →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) (V (D.g p))
  /-- It enters the second hollow ball. -/
  top_neg : ∀ p ∈ hollowBall (range D.c') D.ε', ∀ a, hollowFun D.c' D.ε' a p = 0 →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.topFun a) (D.k p) (V (D.k p)) < 0
  /-- Away from the cores it lowers the first radius. -/
  core_neg : ∀ j, ∀ q ∈ bidisc, 1 / 2 ≤ ‖q.1‖ →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) (D.η j q) (V (D.η j q)) < 0
  /-- Away from the cocores it raises the second radius. -/
  side_pos : ∀ j, ∀ q ∈ bidisc, 1 / 4 ≤ ‖q.2‖ →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) (V (D.η j q))
  /-- Near the centres it is linear. -/
  eq_pure : ∀ j, ∀ q ∈ pureBox,
    V (D.η j q) = differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2)

/-- The linear field of a handle in the manifold. -/
def linPush (j : Fin m) (x : M) : E4 :=
  differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) (D.ηinv j x) (-(D.ηinv j x).1, (D.ηinv j x).2)

omit [T2Space M] in
theorem linPush_apply {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) :
    D.linPush j (D.η j q) = differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2) := by
  rw [linPush, (D.ηinv_spec j).leftInvOn ((D.ηinv_spec j).subset hq)]

omit [T2Space M] in
/-- The rates of the radii along the linear field of a handle. -/
theorem differential_linPush {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) (D.η j q)
        (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2)) = -(2 * ‖q.1‖ ^ 2) ∧
      differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q)
        (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2)) = 2 * ‖q.2‖ ^ 2 := by
  have h : differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (D.ηinv j) (D.η j q)
      (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2)) = (-q.1, q.2) :=
    (D.ηinv_spec j).mfderiv_inv_apply ((D.ηinv_spec j).subset hq) _
  rw [D.differential_coreFun hq, D.differential_sideFun hq, h]
  simp only [inner_neg_right, real_inner_self_eq_norm_sq, mul_neg, and_self]

omit [T2Space M] in
/-- Inside the bidisc a handle is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorphAt_handle {j : Fin m} {q : ℂ × ℂ}
    (hq : q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (D.η j) q :=
  (D.ηinv_spec j).isLocalDiffeomorphAt q
    (interior_maximal (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
      (isOpen_ball.prod isOpen_ball) hq)

omit [T2Space M] in
/-- The image of an open set inside a handle is open. -/
theorem isOpen_handle_image {j : Fin m} {s : Set (ℂ × ℂ)} (hs : IsOpen s) (hsb : s ⊆ bidisc) :
    IsOpen (D.η j '' s) := by
  have h : D.η j '' s = D.η j '' D.handleNhds j ∩ D.ηinv j ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqU := (D.ηinv_spec j).subset (hsb hq)
      exact ⟨mem_image_of_mem _ hqU,
        show D.ηinv j (D.η j q) ∈ s by rwa [(D.ηinv_spec j).leftInvOn hqU]⟩
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      rw [mem_preimage, (D.ηinv_spec j).leftInvOn hq] at hx
      exact ⟨q, hx, rfl⟩
  rw [h]
  exact (D.ηinv_spec j).contMDiffOn_inv.continuousOn.isOpen_inter_preimage
    (D.ηinv_spec j).isOpen_image hs

omit [T2Space M] in
/-- The linear field is smooth inside the handle. -/
theorem contMDiffOn_linPush (j : Fin m) :
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, D.linPush j x⟩ : TangentBundle (𝓡 4) M))
      (D.η j '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) := by
  set B : Set (ℂ × ℂ) := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  have hB : IsOpen B := isOpen_ball.prod isOpen_ball
  have hBb : B ⊆ bidisc := Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hη : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (D.η j) B := fun q hq =>
    ((D.ηinv_spec j).contMDiffAt q (hBb hq)).contMDiffWithinAt
  have hT := hη.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hB.uniqueMDiffOn
  have hs : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
      (fun q => (⟨q, (-q.1, q.2)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))) := fun q =>
    (Bundle.contMDiffAt_section _).2 (by
      simpa using ((contDiff_fst.neg.prodMk contDiff_snd).contDiffAt (x := q)).contMDiffAt)
  have hTs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡 4).tangent ∞
      (fun q => (⟨D.η j q, differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2)⟩ :
        TangentBundle (𝓡 4) M)) B := by
    refine (hT.comp hs.contMDiffOn fun q hq => hq).congr fun q hq => ?_
    show _ = tangentMapWithin 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) B ⟨q, (-q.1, q.2)⟩
    rw [tangentMapWithin_eq_tangentMap (p := ⟨q, (-q.1, q.2)⟩) (hB.uniqueMDiffOn q hq)
      (((D.ηinv_spec j).mdifferentiableAt ((D.ηinv_spec j).subset (hBb hq))))]
    rfl
  rintro _ ⟨q, hq, rfl⟩
  have hqU := (D.ηinv_spec j).subset (hBb hq)
  have h0 : D.ηinv j (D.η j q) = q := (D.ηinv_spec j).leftInvOn hqU
  have h1 := ((hTs q hq).contMDiffAt (hB.mem_nhds hq)).comp_of_eq
    ((D.ηinv_spec j).contMDiffAt_inv q (hBb hq)) h0
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(D.isOpen_handle_image hB hBb).mem_nhds (mem_image_of_mem _ hq)] with x hx
  obtain ⟨q', hq', rfl⟩ := hx
  rw [comp_apply, (D.ηinv_spec j).leftInvOn ((D.ηinv_spec j).subset (hBb hq')),
    D.linPush_apply (hBb hq')]

/-- A base field exists. -/
theorem exists_baseField [CompactSpace M] : ∃ V, D.IsBaseField V := by
  classical
  have hH := Kirby.isCompact_hollowBall (range c) ε
  have hH' := Kirby.isCompact_hollowBall (range D.c') D.ε'
  have hB : IsCompact bidisc := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall _ _)
  let S : (Option (Fin k) ⊕ Option (Fin D.count')) ⊕ (Fin m ⊕ Fin m) → Set M :=
    Sum.elim
      (Sum.elim (fun a => D.g '' (hollowBall (range c) ε ∩ {p | hollowFun c ε a p = 0}))
        fun a => D.k '' (hollowBall (range D.c') D.ε' ∩ {p | hollowFun D.c' D.ε' a p = 0}))
      (Sum.elim (fun j => D.η j '' (bidisc ∩ {q | 1 / 2 ≤ ‖q.1‖}))
        fun j => D.η j '' (bidisc ∩ {q | 1 / 4 ≤ ‖q.2‖}))
  let O : (Option (Fin k) ⊕ Option (Fin D.count')) ⊕ (Fin m ⊕ Fin m) → Set M :=
    Sum.elim (Sum.elim (fun _ => D.g '' D.ballNhds) fun _ => D.k '' D.topNhds)
      (Sum.elim (fun j => D.η j '' D.handleNhds j) fun j => D.η j '' D.handleNhds j)
  let f : (Option (Fin k) ⊕ Option (Fin D.count')) ⊕ (Fin m ⊕ Fin m) → M → ℝ :=
    Sum.elim (Sum.elim D.ballFun fun a => -D.topFun a)
      (Sum.elim (fun j => -D.coreFun j) D.sideFun)
  have hneg : ∀ (u : M → ℝ) x (v : E4), differential (𝓡 4) 𝓘(ℝ, ℝ) (-u) x v =
      -differential (𝓡 4) 𝓘(ℝ, ℝ) u x v := fun u x v => DFunLike.congr_fun mfderiv_neg v
  have hS : ∀ i, IsClosed (S i) := by
    rintro ((a | a) | (j | j))
    · exact ((hH.inter_right (isClosed_eq (contDiff_hollowFun a).continuous continuous_const)
        ).image_of_continuousOn (D.copy.continuousOn_ball.mono inter_subset_left)).isClosed
    · exact ((hH'.inter_right (isClosed_eq (contDiff_hollowFun a).continuous continuous_const)
        ).image_of_continuousOn ((D.kinv_spec.contMDiffOn.continuousOn.mono
          D.kinv_spec.subset).mono inter_subset_left)).isClosed
    · exact ((hB.inter_right (isClosed_le continuous_const continuous_fst.norm)
        ).image_of_continuousOn ((D.copy.continuousOn_handle j).mono inter_subset_left)).isClosed
    · exact ((hB.inter_right (isClosed_le continuous_const continuous_snd.norm)
        ).image_of_continuousOn ((D.copy.continuousOn_handle j).mono inter_subset_left)).isClosed
  have hO : ∀ i, IsOpen (O i) := by
    rintro ((a | a) | (j | j))
    exacts [D.ginv_spec.isOpen_image, D.kinv_spec.isOpen_image, (D.ηinv_spec j).isOpen_image,
      (D.ηinv_spec j).isOpen_image]
  have hSO : ∀ i, S i ⊆ O i := by
    rintro ((a | a) | (j | j))
    exacts [image_mono (inter_subset_left.trans D.ginv_spec.subset),
      image_mono (inter_subset_left.trans D.kinv_spec.subset),
      image_mono (inter_subset_left.trans (D.ηinv_spec j).subset),
      image_mono (inter_subset_left.trans (D.ηinv_spec j).subset)]
  have hf : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 (f i) (O i) := by
    rintro ((a | a) | (j | j))
    exacts [D.contMDiffOn_ballFun a, (D.contMDiffOn_topFun a).neg,
      (D.contMDiffOn_coreFun j).neg, D.contMDiffOn_sideFun j]
  -- a handle point meets only its own conditions and, at an attaching point, that of the sphere
  have hhandle : ∀ j, ∀ q ∈ bidisc, ∀ i, D.η j q ∈ S i →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (f i) (D.η j q)
        (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2)) := by
    intro j q hq
    obtain ⟨hc, hs⟩ := D.differential_linPush hq
    rintro ((a | a) | (i | i)) ⟨p, hp, hpe⟩
    · obtain ⟨hn, hpt⟩ := (D.copy.ball_eq_handle hp.1 hq).1 hpe
      have ha : a = none := by
        rcases a with _ | l
        · rfl
        · exact absurd (hpt ▸ hp.2) ((D.attach_hollowFun j _).2 l).ne
      subst ha
      show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun none) _ _
      rw [D.attach_rate_pos_iff hq hn, hc, hn]
      norm_num
    · exact absurd (hpe ▸ D.top_subset (mem_image_of_mem D.k hp.1)) (D.handle_notMem_interior hq)
    · obtain ⟨rfl, rfl⟩ := D.copy.handle_eq hp.1 hq hpe
      show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (-D.coreFun i) _ _
      rw [hneg, hc]
      have : (1 : ℝ) / 2 ≤ ‖p.1‖ := hp.2
      nlinarith
    · obtain ⟨rfl, rfl⟩ := D.copy.handle_eq hp.1 hq hpe
      show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun i) _ _
      rw [hs]
      have : (1 : ℝ) / 4 ≤ ‖p.2‖ := hp.2
      positivity
  obtain ⟨v, -, hv⟩ := HollowModel.exists_outField D.config D.injective
  obtain ⟨v', -, hv'⟩ := HollowModel.exists_outField D.config' D.injective'
  have hpt : ∀ x, ∃ w : E4, ∀ i, x ∈ S i → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (f i) x w := by
    intro x
    by_cases hxh : ∃ j, x ∈ D.η j '' bidisc
    · obtain ⟨j, q, hq, rfl⟩ := hxh
      exact ⟨_, hhandle j q hq⟩
    by_cases hxb : x ∈ D.g '' hollowBall (range c) ε
    · obtain ⟨p, hp, rfl⟩ := hxb
      refine ⟨differential (𝓡 4) (𝓡 4) D.g p (v p), ?_⟩
      rintro ((a | a) | (i | i)) ⟨q, hq, hqe⟩
      · obtain rfl := D.copy.injOn_ball hq.1 hp hqe
        show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) _ _
        rw [D.differential_ballFun hp, show differential (𝓡 4) (𝓡 4) D.ginv (D.g q)
          (differential (𝓡 4) (𝓡 4) D.g q (v q)) = v q from
          D.ginv_spec.mfderiv_inv_apply (D.ginv_spec.subset hp) _]
        exact hv q hp a hq.2
      · exact absurd (hqe ▸ D.top_subset (mem_image_of_mem D.k hq.1)) (D.ball_notMem_interior hp)
      all_goals exact absurd ⟨i, q, hq.1, hqe⟩ hxh
    by_cases hxt : x ∈ D.k '' hollowBall (range D.c') D.ε'
    · obtain ⟨p, hp, rfl⟩ := hxt
      refine ⟨differential (𝓡 4) (𝓡 4) D.k p (-v' p), ?_⟩
      rintro ((a | a) | (i | i)) ⟨q, hq, hqe⟩
      · exact absurd ⟨q, hq.1, hqe⟩ hxb
      · obtain rfl := D.kinv_spec.injOn (D.kinv_spec.subset hq.1) (D.kinv_spec.subset hp) hqe
        show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (-D.topFun a) _ _
        rw [hneg, show D.topFun a = hollowFun D.c' D.ε' a ∘ D.kinv from rfl,
          D.kinv_spec.differential_comp (D.kinv_spec.subset hp)
            ((contDiff_hollowFun a).differentiable (by simp) _),
          show differential (𝓡 4) (𝓡 4) D.kinv (D.k q)
            (differential (𝓡 4) (𝓡 4) D.k q (-v' q)) = -v' q from
            D.kinv_spec.mfderiv_inv_apply (D.kinv_spec.subset hp) _, map_neg, neg_neg]
        exact hv' q hp a hq.2
      all_goals exact absurd ⟨i, q, hq.1, hqe⟩ hxh
    refine ⟨0, ?_⟩
    rintro ((a | a) | (i | i)) ⟨q, hq, hqe⟩
    exacts [absurd ⟨q, hq.1, hqe⟩ hxb, absurd ⟨q, hq.1, hqe⟩ hxt,
      absurd ⟨i, q, hq.1, hqe⟩ hxh, absurd ⟨i, q, hq.1, hqe⟩ hxh]
  -- the linear field near the centres
  set B₁ : Set (ℂ × ℂ) := ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : ℂ) (5 / 8) with hB₁
  have hB₁b : B₁ ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
    Set.prod_mono (ball_subset_ball (by norm_num)) (ball_subset_ball (by norm_num))
  have hB₁c : B₁ ⊆ bidisc := hB₁b.trans
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  let W : M → E4 := fun x =>
    if h : ∃ j, x ∈ D.η j '' bidisc then D.linPush (Classical.choose h) x else 0
  have hWeq : ∀ j, ∀ x ∈ D.η j '' bidisc, W x = D.linPush j x := by
    rintro j _ ⟨q, hq, rfl⟩
    have h : ∃ i, D.η j q ∈ D.η i '' bidisc := ⟨j, q, hq, rfl⟩
    simp only [W, dif_pos h]
    obtain ⟨q', hq', he⟩ := Classical.choose_spec h
    rw [(D.copy.handle_eq hq' hq he).1]
  obtain ⟨V, hV, hVpos, hVP⟩ := exists_field_of_rates (O' := ⋃ j, D.η j '' B₁) (W := W)
    (P := ⋃ j, D.η j '' pureBox) hS hO hSO hf hpt
    (isClosed_iUnion_of_finite fun j => ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)).image_of_continuousOn
        ((D.copy.continuousOn_handle j).mono pureBox_subset) |>.isClosed)
    (isOpen_iUnion fun j => D.isOpen_handle_image (isOpen_ball.prod isOpen_ball) hB₁c)
    (iUnion_mono fun j => image_mono (Set.prod_mono (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num))))
    (fun x hx => by
      obtain ⟨j, hx⟩ := mem_iUnion.1 hx
      have hev : (fun y => (⟨y, W y⟩ : TangentBundle (𝓡 4) M)) =ᶠ[𝓝 x]
          fun y => ⟨y, D.linPush j y⟩ := by
        filter_upwards [(D.isOpen_handle_image (isOpen_ball.prod isOpen_ball) hB₁c).mem_nhds hx]
          with y hy
        rw [hWeq j y (image_mono hB₁c hy)]
      exact (((D.contMDiffOn_linPush j) x (image_mono hB₁b hx)).contMDiffAt
        ((D.isOpen_handle_image (isOpen_ball.prod isOpen_ball)
          (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)).mem_nhds
            (image_mono hB₁b hx))).congr_of_eventuallyEq hev |>.contMDiffWithinAt)
    (fun i x hxi hx => by
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
      rw [hWeq j _ (mem_image_of_mem _ (hB₁c hq)), D.linPush_apply (hB₁c hq)]
      exact hhandle j q (hB₁c hq) i hxi)
  refine ⟨V, hV, fun p hp a ha => hVpos (.inl (.inl a)) _ ⟨p, ⟨hp, ha⟩, rfl⟩,
    fun p hp a ha => ?_, fun j q hq h => ?_,
    fun j q hq h => hVpos (.inr (.inr j)) _ ⟨q, ⟨hq, h⟩, rfl⟩, fun j q hq => ?_⟩
  · have h : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (-D.topFun a) (D.k p) (V (D.k p)) :=
      hVpos (.inl (.inr a)) _ ⟨p, ⟨hp, ha⟩, rfl⟩
    rw [hneg] at h
    linarith
  · have h : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (-D.coreFun j) (D.η j q) (V (D.η j q)) :=
      hVpos (.inr (.inl j)) _ ⟨q, ⟨hq, h⟩, rfl⟩
    rw [hneg] at h
    linarith
  · rw [hVP (mem_iUnion.2 ⟨j, q, hq, rfl⟩), hWeq j _ (mem_image_of_mem _ (pureBox_subset hq)),
      D.linPush_apply (pureBox_subset hq)]

end Data

end HandleCalculus.Presentation

end

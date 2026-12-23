/-
Diffeomorphisms of closed surfaces that are the identity on a common part.
-/
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.ConnectedSum
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PuncturedBorderedType.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# Surfaces with a common part

Let two closed oriented surfaces of one genus both contain a closed surface `B` without a disc.
Then some diffeomorphism between them is the identity of `B` off a slightly bigger disc.  To see
this the rest of either surface is closed by a disc, and the two closed surfaces so obtained are
compared by their genus and by the disc theorem.

## Main results

* `MonopoleKnot.Sides.IsPunctured.exists_isConnectedSum`: the rest closed by a disc.
* `MonopoleKnot.Sides.IsPunctured.exists_diffeomorph`: the diffeomorphism.
-/

open Set Metric Topology Function TopologicalSpace Surface Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

variable {B S : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- **A surface capped along a part.**  A closed surface `S` that contains a closed surface `B`
without the centre of a disc is a connected sum of `B` and a closed surface, onto which it maps. -/
theorem IsPunctured.exists_isConnectedSum [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace B]
    [T2Space B] {b : EuclideanSpace ℝ (Fin 2) → B} {j : B → S} (h : IsPunctured b j) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) A)
      (_ : IsManifold (𝓡 2) ∞ A) (_ : T2Space A) (a : EuclideanSpace ℝ (Fin 2) → A) (jA : A → S),
      IsConnectedSum a b jA j ∧ (∃ q : S → A, Continuous q ∧ Surjective q) ∧
        (Nonempty (Manifold.Orientation (𝓡 2) S) → Nonempty (Manifold.Orientation (𝓡 2) A)) := by
  classical
  have hbo := h.isOpenEmbedding
  have hb0 : ∀ {v}, v ≠ 0 → b v ≠ b 0 := fun hv e => hv (h.injective e)
  have himg : ∀ {s : Set B}, IsOpen s → b 0 ∈ s → IsClosed (j '' sᶜ) := fun {s} hs h0 =>
    (hs.isClosed_compl.isCompact.image_of_continuousOn (h.continuousOn.mono fun x hx e =>
      hx (mem_of_eq_of_mem e h0))).isClosed
  let V : Opens S := ⟨(j '' (range b)ᶜ)ᶜ, (himg hbo.isOpen_range (mem_range_self 0)).isOpen_compl⟩
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hV : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → j (b v) ∈ V := by
    rintro v hv ⟨x, hx, e⟩
    exact hx ⟨v, (h.injOn (fun e' => hx ⟨0, e'.symm⟩) (hb0 hv) e).symm⟩
  let σ : U → V := fun v => ⟨j (b (invert v)), hV _ (invert_ne_zero v.2)⟩
  have hσi : Injective σ := fun v w e => Subtype.ext (by
    rw [← invert_invert v, h.injective (h.injOn (hb0 (invert_ne_zero v.2))
      (hb0 (invert_ne_zero w.2)) (congrArg Subtype.val e)), invert_invert])
  have hσd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val V (σ v))
      (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (Manifold.isLocalDiffeomorph_subtype_val U v) (isLocalDiffeomorphAt_invert v.2))
          (h.isLocalDiffeomorph _)) (h.isLocalDiffeomorphAt _ (hb0 (invert_ne_zero v.2))))
  obtain ⟨A, _, _, _, _, ja, a, hja, ha, hjad, had, hcov, hglue, hor⟩ :=
    GaugeAnalysis.Closure.exists_euclideanGluing (I := 𝓡 2) (J := 𝓡 2) (n := 2) (by simp) (by simp) U σ
      hσi hσd (fun s w hs hw => by
        obtain rfl : w = 0 := not_not.1 hw
        refine ⟨Subtype.val ⁻¹' (j '' (b '' ball 0 1)ᶜ)ᶜ, ball 0 1,
          (himg (hbo.isOpenMap _ isOpen_ball) ⟨0, mem_ball_self one_pos, rfl⟩).isOpen_compl.preimage
            continuous_subtype_val, isOpen_ball, ?_, mem_ball_self one_pos, fun z hz hP => ?_⟩
        · rintro ⟨x, hx, e⟩
          by_cases hxb : x ∈ range b
          · obtain ⟨v, rfl⟩ := hxb
            have hv : v ≠ 0 := fun e => hx ⟨0, mem_ball_self one_pos, congrArg b e.symm⟩
            exact hs ⟨⟨invert v, invert_ne_zero hv⟩, Subtype.ext
              ((congrArg (fun w => j (b w)) (invert_invert v)).trans e)⟩
          · exact s.2 ⟨x, hxb, e⟩
        · refine hP ⟨_, ?_, rfl⟩
          rw [mem_compl_iff, h.injective.mem_set_image, mem_ball_zero_iff, norm_invert, not_lt]
          exact (one_le_inv₀ (norm_pos_iff.2 z.2)).2 (mem_ball_zero_iff.1 hz).le)
  have hs0 : ∀ s, ja s ≠ a 0 := fun s e => ((hglue _ _).1 e).1 rfl
  have hσa : ∀ v : EuclideanSpace ℝ (Fin 2), ∀ hv : v ≠ 0, a v = ja (σ ⟨v, hv⟩) := fun v hv =>
    ((hglue _ _).2 ⟨hv, rfl⟩).symm
  have hcases : ∀ w, w ≠ a 0 → ∃ s, ja s = w := fun w hw => by
    rcases hcov.ge (mem_univ w) with ⟨s, rfl⟩ | ⟨v, rfl⟩
    · exact ⟨s, rfl⟩
    · exact ⟨_, (hσa v fun e => hw (congrArg a e)).symm⟩
  let jA : A → S := extend ja Subtype.val fun _ => j (b 0)
  have hjA : ∀ s, jA (ja s) = s := fun s => hja.injective.extend_apply _ _ s
  let q : S → A := fun s => if hs : s ∈ V then ja ⟨s, hs⟩ else a 0
  have hqV : ∀ s : V, q s = ja s := fun s => dif_pos s.2
  have hqb : ∀ v ≠ 0, q (j (b v)) = a (invert v) := fun v hv => by
    rw [hσa _ (invert_ne_zero hv)]
    exact (hqV ⟨_, hV v hv⟩).trans (congrArg ja (Subtype.ext
      (congrArg (fun w => j (b w)) (invert_invert v).symm)))
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, a, jA,
    ⟨⟨had, ha.injective, fun w hw w' hw' e => ?_, fun w hw => ?_⟩, h, fun y => ?_,
      fun w hw x hx => ?_⟩, ⟨q, continuous_iff_continuousAt.2 fun s => ?_, fun w => ?_⟩, ?_⟩
  · obtain ⟨s, rfl⟩ := hcases w hw
    obtain ⟨s', rfl⟩ := hcases w' hw'
    rw [hjA, hjA] at e
    exact congrArg ja (Subtype.ext e)
  · obtain ⟨s, rfl⟩ := hcases w hw
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hjad s)
      (Manifold.isLocalDiffeomorph_subtype_val V s) (Eventually.of_forall hjA)
  · by_cases hy : y ∈ V
    · exact Or.inl ⟨ja ⟨y, hy⟩, hs0 _, hjA _⟩
    · obtain ⟨x, hx, rfl⟩ := not_not.1 hy
      exact Or.inr ⟨x, fun e => hx ⟨0, e.symm⟩, rfl⟩
  · obtain ⟨s, rfl⟩ := hcases w hw
    rw [hjA]
    constructor
    · intro e
      obtain ⟨v, rfl⟩ : x ∈ range b := by_contra fun hx' => s.2 ⟨x, hx', e.symm⟩
      have hv : v ≠ 0 := fun e => hx (congrArg b e)
      refine ⟨v, hv, ?_, rfl⟩
      rw [← hqb v hv, ← e, hqV]
    · rintro ⟨v, hv, e, rfl⟩
      rw [← hqb v hv] at e
      rw [← hjA s, ← e]
      exact (congrArg jA (hqV ⟨_, hV v hv⟩)).trans (hjA ⟨_, hV v hv⟩)
  · by_cases hs : s ∈ V
    · exact (V.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨s, hs⟩)).1
        (hja.continuous.continuousAt.congr (Eventually.of_forall fun u => (hqV u).symm))
    · obtain ⟨x, hx, rfl⟩ := not_not.1 hs
      have hx0 : x ≠ b 0 := fun e => hx ⟨0, e.symm⟩
      rw [ContinuousAt, ← (h.isLocalDiffeomorphAt x hx0).map_nhds_eq', tendsto_map'_iff,
        show q (j x) = a 0 from dif_neg hs]
      refine fun O hO => mem_map.2 ?_
      obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (ha.continuous.continuousAt.preimage_mem_nhds hO)
      filter_upwards [((isCompact_closedBall 0 r⁻¹).image
        hbo.continuous).isClosed.isOpen_compl.mem_nhds fun ⟨v, _, e⟩ => hx ⟨v, e⟩] with x' hx'
      by_cases hxb : x' ∈ range b
      · obtain ⟨v, rfl⟩ := hxb
        rw [mem_compl_iff, h.injective.mem_set_image, mem_closedBall_zero_iff, not_le] at hx'
        have hv := norm_pos_iff.1 ((inv_pos.2 hr).trans hx')
        change q (j (b v)) ∈ O
        rw [hqb v hv]
        exact hrO (mem_ball_zero_iff.2 (by rw [norm_invert]; exact inv_lt_of_inv_lt₀ hr hx'))
      · change q (j x') ∈ O
        rw [show q (j x') = a 0 from dif_neg fun h' => h' ⟨x', hxb, rfl⟩]
        exact mem_of_mem_nhds hO
  · rcases eq_or_ne w (a 0) with rfl | hw
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ range b := by
        by_contra! hall
        have := (hbo.toIsEmbedding.toHomeomorphOfSurjective hall).symm.compactSpace
        exact not_compactSpace_iff.2 inferInstance this
      exact ⟨j x, dif_neg fun h' => h' ⟨x, hx, rfl⟩⟩
    · obtain ⟨s, rfl⟩ := hcases w hw
      exact ⟨s, hqV s⟩
  · rintro ⟨o⟩
    have hf : ∀ v ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun v => j (b (invert v))) v := fun v hv =>
      IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_invert hv)
        (h.isLocalDiffeomorph _)) (h.isLocalDiffeomorphAt _ (hb0 (invert_ne_zero hv)))
    obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 2) S, ∀ v ∈ ({0}ᶜ : Set _),
        (Manifold.Orientation.euclidean 2).PreservesAt o' (fun v => j (b (invert v))) v := by
      rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg o (n := ∞)
        (by simp) (isConnected_compl_singleton_of_one_lt_rank (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          norm_num) 0).isPreconnected hf
        with h | h
      · exact ⟨o, h⟩
      · exact ⟨-o, h⟩
    obtain ⟨oA, -⟩ := hor (o'.restrictOpens V) (Manifold.Orientation.euclidean 2) fun v =>
      Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (o'.restrictOpens_preserves V (σ v))
        ((ho' v v.2).comp ((Manifold.Orientation.euclidean 2).restrictOpens_preserves U v)
          ((hf v v.2).contMDiffAt.mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hσd v).contMDiffAt.mdifferentiableAt (by simp))
    exact ⟨oA⟩

/-- Two surjections that identify the same points have targets in bijection. -/
private theorem exists_bijective {X Y Z : Type*} {p : X → Y} {q : X → Z} (hp : Surjective p)
    (hq : Surjective q) (h : ∀ s t, p s = p t ↔ q s = q t) :
    ∃ H : Y → Z, Bijective H ∧ ∀ x, H (p x) = q x := by
  have key : ∀ x, q (surjInv hp (p x)) = q x := fun x => (h _ _).1 (surjInv_eq hp _)
  refine ⟨fun y => q (surjInv hp y), ⟨fun y y' e => ?_, fun z => ?_⟩, key⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨x', rfl⟩ := hp y'
    exact (h _ _).2 ((key x).symm.trans (e.trans (key x')))
  · obtain ⟨x, rfl⟩ := hq z
    exact ⟨p x, key x⟩

variable {A A' S' : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [TopologicalSpace A'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A']
  [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  {a : EuclideanSpace ℝ (Fin 2) → A} {a' : EuclideanSpace ℝ (Fin 2) → A'}
  {b : EuclideanSpace ℝ (Fin 2) → B} {jA : A → S} {jA' : A' → S'} {j : B → S} {j' : B → S'}

/-- A diffeomorphism of the first summands that carries the discs to each other extends by the
identity of the second. -/
theorem IsConnectedSum.exists_diffeomorph [T2Space A] [T2Space B] (h : IsConnectedSum a b jA j)
    (h' : IsConnectedSum a' b jA' j') (φ : A ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A')
    (hφ : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, φ (a v) = a' v) :
    ∃ H : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S', ∀ x ∉ b '' ball 0 1, H (j x) = j' x := by
  have hφ0 : ∀ {x}, φ x = a' 0 ↔ x = a 0 := fun {x} => by
    rw [← hφ 0 (mem_closedBall_self zero_le_one)]
    exact φ.injective.eq_iff
  have h0 : ∀ {X : Type} {d : EuclideanSpace ℝ (Fin 2) → X} {x : X}, x ∉ d '' ball 0 1 → x ≠ d 0 :=
    fun hx e => hx ⟨0, mem_ball_self one_pos, e.symm⟩
  let X := {x : A // x ≠ a 0} ⊕ {x : B // x ∉ b '' ball 0 1}
  let p : X → S := Sum.elim (fun x => jA x) fun x => j x
  let q : X → S' := Sum.elim (fun x => jA' (φ x)) fun x => j' x
  have hp : Surjective p := fun y => by
    rcases h.image_union_image.ge (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨Sum.inl ⟨x, h0 hx⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  have hq : Surjective q := fun y => by
    rcases h'.image_union_image.ge (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · refine ⟨Sum.inl ⟨φ.symm x, fun e => h0 hx ?_⟩, congrArg jA' (φ.apply_symm_apply x)⟩
      rw [← φ.apply_symm_apply x, hφ0.2 e]
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  have hmix : ∀ (x : {x : A // x ≠ a 0}) (y : {x : B // x ∉ b '' ball 0 1}),
      jA x = j y ↔ jA' (φ x) = j' y := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
    have hinv : ∀ {v}, b v = y → φ (a (invert v)) = a' (invert v) := fun {v} hv => by
      rw [← hv, h.right.injective.mem_set_image, mem_ball_zero_iff, not_lt] at hy
      exact hφ _ (mem_closedBall_zero_iff.2 (by rw [norm_invert]; exact inv_le_one_of_one_le₀ hy))
    rw [h.eq_iff x hx y (h0 hy), h'.eq_iff (φ x) (hφ0.not.2 hx) y (h0 hy)]
    refine exists_congr fun v => and_congr_right fun hv => and_congr_left fun e => ?_
    rw [← hinv e]
    exact φ.injective.eq_iff.symm
  obtain ⟨H, hH, hpq⟩ := exists_bijective hp hq fun s t => by
    rcases s with x | x <;> rcases t with y | y
    · refine (h.left.injOn.eq_iff x.2 y.2).trans (Iff.trans ?_
        (h'.left.injOn.eq_iff (hφ0.not.2 x.2) (hφ0.not.2 y.2)).symm)
      exact φ.injective.eq_iff.symm
    · exact hmix x y
    · exact eq_comm.trans ((hmix y x).trans eq_comm)
    · exact (h.right.injOn.eq_iff (h0 x.2) (h0 y.2)).trans
        (h'.right.injOn.eq_iff (h0 x.2) (h0 y.2)).symm
  have hl : ∀ x ≠ a 0, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ H (jA x) := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.left.isLocalDiffeomorphAt x hx)
      ((φ.isLocalDiffeomorph x).comp _ _ (h'.left.isLocalDiffeomorphAt _ (hφ0.not.2 hx)))
      ((eventually_ne_nhds hx).mono fun u hu => hpq (Sum.inl ⟨u, hu⟩))
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ H := fun y => by
    rcases h.cover y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact hl x hx
    · by_cases hxb : x ∈ range b
      · obtain ⟨v, rfl⟩ := hxb
        have hv : v ≠ 0 := fun e => hx (congrArg b e)
        rw [← h.apply_invert hv]
        exact hl _ fun e => invert_ne_zero hv (h.left.injective e)
      · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
          (h.right.isLocalDiffeomorphAt x hx) (h'.right.isLocalDiffeomorphAt x hx) ?_
        filter_upwards [((isCompact_closedBall 0 1).image
          h.right.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
            fun ⟨v, _, e⟩ => hxb ⟨v, e⟩] with u hu
        exact hpq (Sum.inr ⟨u, fun hu' => hu (image_mono ball_subset_closedBall hu')⟩)
  exact ⟨hd.diffeomorphOfBijective hH, fun x hx => hpq (Sum.inr ⟨x, hx⟩)⟩

/-- A closed connected oriented surface has a genus. -/
theorem exists_isOfType [IsManifold (𝓡 2) ∞ A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    (o : Manifold.Orientation (𝓡 2) A) : ∃ g : ℕ, IsOfType A g 0 0 := by
  let Ψ := Manifold.OverHalfSpace.diffeomorph 2 A ∞
  obtain ⟨oK, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Ψ).exists
  have := Ψ.toHomeomorph.t2Space
  have := Ψ.toHomeomorph.compactSpace
  have := Ψ.toHomeomorph.surjective.connectedSpace Ψ.toHomeomorph.continuous
  obtain ⟨x⟩ : Nonempty A := inferInstance
  obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (Ψ x)
  exact ⟨g, hg.of_homeomorph (((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ (Ψ x))).trans
      (Homeomorph.Set.univ _)).trans Ψ.toHomeomorph.symm)⟩

/-- **Surfaces with a marked part.**  Two closed oriented surfaces of one genus, both with a copy of
a closed surface without a disc, are diffeomorphic by a map that is the identity of this copy. -/
theorem IsPunctured.exists_diffeomorph [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S']
    [IsManifold (𝓡 2) ∞ B] {g k : ℕ} (h : IsPunctured b j) (h' : IsPunctured b j')
    (hB : IsOfType B k 0 0) (hS : IsOfType S g 0 0) (hS' : IsOfType S' g 0 0)
    {oB : Manifold.Orientation (𝓡 2) B} {o : Manifold.Orientation (𝓡 2) S}
    {o' : Manifold.Orientation (𝓡 2) S'} {x₀ : B} (hx₀ : x₀ ∉ b '' closedBall 0 1)
    (ho : oB.PreservesAt o j x₀) (ho' : oB.PreservesAt o' j' x₀) :
    ∃ H : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S', o.Preserves o' H ∧ ∀ x ∉ b '' ball 0 1, H (j x) = j' x := by
  have := hB.compactSpace
  have := hB.t2Space
  have := hS.t2Space
  have := hS'.t2Space
  have := hS.compactSpace
  have := hS'.compactSpace
  have := hS.connectedSpace
  have := hS'.connectedSpace
  obtain ⟨A, _, _, _, _, a, jA, hA, ⟨q, hq, hqs⟩, hqo⟩ := h.exists_isConnectedSum
  obtain ⟨A', _, _, _, _, a', jA', hA', ⟨q', hq', hqs'⟩, hqo'⟩ := h'.exists_isConnectedSum
  have := hqs.compactSpace hq
  have := hqs'.compactSpace hq'
  have := hqs.connectedSpace hq
  have := hqs'.connectedSpace hq'
  -- orientations in which the discs are positive
  obtain ⟨oA, hoA⟩ : ∃ oA : Manifold.Orientation (𝓡 2) A,
      (Manifold.Orientation.euclidean 2).Preserves oA a := by
    obtain ⟨oA⟩ := hqo ⟨o⟩
    rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg oA (n := ∞)
      (by simp) isPreconnected_univ (fun v _ => hA.left.isLocalDiffeomorph v) with h | h
    exacts [⟨oA, fun v => h v trivial⟩, ⟨-oA, fun v => h v trivial⟩]
  obtain ⟨oA', hoA'⟩ : ∃ oA' : Manifold.Orientation (𝓡 2) A',
      (Manifold.Orientation.euclidean 2).Preserves oA' a' := by
    obtain ⟨oA'⟩ := hqo' ⟨o'⟩
    rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg oA' (n := ∞)
      (by simp) isPreconnected_univ (fun v _ => hA'.left.isLocalDiffeomorph v) with h | h
    exacts [⟨oA', fun v => h v trivial⟩, ⟨-oA', fun v => h v trivial⟩]
  -- the capped surfaces
  obtain ⟨n, hn⟩ := exists_isOfType oA
  obtain ⟨n', hn'⟩ := exists_isOfType oA'
  obtain rfl : n = n' := by
    have h1 := (hA.isOfType hn hB).genus_unique hS
    have h2 := (hA'.isOfType hn' hB).genus_unique hS'
    omega
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_isOfType oA oA' hn hn'
  obtain ⟨ψ, hψ, -, hψa⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected oA'
    isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (i := φ ∘ a) (i' := a') (fun v => (hA.left.isLocalDiffeomorph v).comp _ _
      (φ.isLocalDiffeomorph _)) (φ.injective.comp hA.left.injective)
    (hφ.comp hoA (φ.contMDiff.mdifferentiable (by simp))
      (hA.left.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp))) (fun _ => trivial)
    hA'.left.isLocalDiffeomorph hA'.left.injective hoA' fun _ => trivial
  obtain ⟨H, hH⟩ := hA.exists_diffeomorph hA' (φ.trans ψ) hψa
  have hx : x₀ ≠ b 0 := fun e => hx₀ ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
  have hHo : o.PreservesAt o' H (j x₀) := by
    refine Manifold.Orientation.PreservesAt.of_comp_right ho (ho'.congr_of_eventuallyEq ?_)
      (H.contMDiff.mdifferentiable (by simp) _)
      ((h.isLocalDiffeomorphAt x₀ hx).contMDiffAt.mdifferentiableAt (by simp))
    filter_upwards [((isCompact_closedBall 0 1).image
      h.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds hx₀] with x hx
    exact (hH x fun h => hx (image_mono ball_subset_closedBall h)).symm
  exact ⟨H, fun y => hHo.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun y _ => H.isLocalDiffeomorph y) trivial trivial, hH⟩

end FurtherProofs.MonopoleKnot.Sides

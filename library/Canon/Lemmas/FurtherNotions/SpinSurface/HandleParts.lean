/-
The open parts of the handles of a 2-handlebody.
-/
import Canon.Lemmas.FundamentalGroup.PuncturedPlaneLoop
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.FurtherNotions.SpinSurface.LoopCharacter

/-!
# Open parts of the handles of a 2-handlebody

Let `η i` be the map of a handle `D² × D²` of a 2-handlebody.  The image of `D × Z`, for an open
part `D` of the open disc and a relatively open part `Z` of the closed disc, is open in the
handlebody, as the handles are attached along `∂D² × D²`.  A character of the fundamental group of
the part without the cocore extends over the cocore when it is trivial on one circle about it.

## Main results

* `FurtherNotions.SpinSurface.isOpen_image_handle`: open parts of the handles.
* `FurtherNotions.SpinSurface.exists_handle_lift`: coordinates in a handle.
* `FurtherNotions.SpinSurface.exists_isLoopPullback_handle`: characters extend over the cocore.
-/

open Metric Set Function TopologicalSpace Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- Every point of a 2-handlebody lies in the 0-handle or in a 2-handle. -/
theorem ball_or_handle_of_isHandleMaps (h : Lasagna.IsHandleMaps oW T b η) (x : W) :
    (∃ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, b p = x) ∨
      ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = x := by
  obtain ⟨φ, hb, hη, -⟩ := h
  rcases Kirby.Trace.exists_ball_or_handle (Kirby.attachingMap T) (φ.symm x) with
    ⟨p, hp⟩ | ⟨i, q, hq⟩
  · exact Or.inl ⟨p, p.2, by rw [hb, hp, φ.apply_symm_apply]⟩
  · exact Or.inr ⟨i, (q.1, q.2), ⟨q.1.2, q.2.2⟩, by rw [hη, hq, φ.apply_symm_apply]⟩

/-- The image of a closed part of a handle is closed. -/
theorem isClosed_image_handle (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m) {s : Set (ℂ × ℂ)}
    (hs : IsClosed s) :
    IsClosed (η i '' ((closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩ s)) := by
  have := h.t2Space
  exact ((((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).inter_right
    hs).image_of_continuousOn ((h.continuousOn_handle i).mono inter_subset_left)).isClosed

/-- The image of an open part of a handle off the attaching region is open. -/
theorem isOpen_image_handle (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m) {s : Set (ℂ × ℂ)}
    (hs : IsOpen s) (hs1 : ∀ q ∈ s, ‖q.1‖ < 1) :
    IsOpen (η i '' ((closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩ s)) := by
  have := h.t2Space
  have hb : IsClosed (b '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn h.continuousOn_ball).isClosed
  have hk : IsClosed (⋃ k, ⋃ _ : k ≠ i, η k '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) :=
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => by
      simpa using isClosed_image_handle h k isClosed_univ
  have hc := (hb.union hk).union (isClosed_image_handle h i hs.isClosed_compl)
  rw [show η i '' ((closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩ s) = ((b '' closedBall 0 1 ∪
    ⋃ k, ⋃ _ : k ≠ i, η k '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) ∪
      η i '' ((closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩ sᶜ))ᶜ from ?_]
  · exact hc.isOpen_compl
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨q, ⟨hq, hqs⟩, rfl⟩ ((⟨p, hp, he⟩ | hx) | ⟨q', ⟨hq', hqs'⟩, he⟩)
    · exact h.ball_ne_handle (mem_closedBall_zero_iff.1 hp) hq (hs1 q hqs) he
    · obtain ⟨k, hk, q', hq', he⟩ := mem_iUnion₂.1 hx
      exact hk ((h.handle_eq_handle_iff hq' hq).1 he).1
    · exact hqs' (h.injOn_handle i hq' hq he ▸ hqs)
  · rcases ball_or_handle_of_isHandleMaps h x with ⟨p, hp, rfl⟩ | ⟨k, q, hq, rfl⟩
    · exact (hx (Or.inl (Or.inl ⟨p, hp, rfl⟩))).elim
    · by_cases hki : k = i
      · subst hki
        by_cases hqs : q ∈ s
        · exact ⟨q, ⟨hq, hqs⟩, rfl⟩
        · exact (hx (Or.inr ⟨q, ⟨hq, hqs⟩, rfl⟩)).elim
      · exact (hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, hki, q, hq, rfl⟩)))).elim

/-- The image of a product of an open part of the open disc and a relatively open part of the closed
disc is open. -/
theorem isOpen_image_prod (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m) {D O : Set ℂ}
    (hD : IsOpen D) (hD1 : D ⊆ ball 0 1) (hO : IsOpen O) :
    IsOpen (η i '' (D ×ˢ (closedBall 0 1 ∩ O))) := by
  have he : D ×ˢ (closedBall 0 1 ∩ O) =
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩ D ×ˢ O := by
    ext q
    exact ⟨fun hq => ⟨⟨ball_subset_closedBall (hD1 hq.1), hq.2.1⟩, hq.1, hq.2.2⟩,
      fun hq => ⟨hq.2.1, hq.1.2, hq.2.2⟩⟩
  rw [he]
  exact isOpen_image_handle h i (hD.prod hO) fun q hq => mem_ball_zero_iff.1 (hD1 hq.1)

/-- A map into a handle has continuous coordinates. -/
theorem exists_handle_lift (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m) {s : Set (ℂ × ℂ)}
    (hs : s ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) {X : Type*} [TopologicalSpace X]
    (f : C(X, W)) (hf : ∀ x, f x ∈ η i '' s) :
    ∃ q : C(X, ℂ × ℂ), ∀ x, q x ∈ s ∧ η i (q x) = f x := by
  have := h.t2Space
  have hK : CompactSpace ↥(closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))
  have hemb : IsClosedEmbedding
      ((closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict (η i)) :=
    (continuousOn_iff_continuous_domRestrict.1 (h.continuousOn_handle i)).isClosedEmbedding
      (injOn_iff_injective.1 (h.injOn_handle i))
  choose q hq hqf using hf
  have hc : Continuous fun x => (⟨q x, hs (hq x)⟩ :
      ↥(closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) :=
    hemb.isInducing.continuous_iff.2 (f.continuous.congr fun x => (hqf x).symm)
  exact ⟨⟨q, continuous_subtype_val.comp hc⟩, fun x => ⟨hq x, hqf x⟩⟩

/-- A connected part of a handle is connected. -/
theorem isPathConnected_image_handle (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m)
    {s : Set (ℂ × ℂ)} (hs : s ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (hc : IsPathConnected s) : IsPathConnected (η i '' s) :=
  hc.image' ((h.continuousOn_handle i).mono hs)

/-- An open handle with its fibres is contractible. -/
theorem contractibleSpace_handle (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m) {Q : Opens W}
    (hQ : ∀ x, x ∈ Q ↔ x ∈ η i '' (ball 0 1 ×ˢ closedBall 0 1)) : ContractibleSpace Q := by
  have hs : ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono ball_subset_closedBall subset_rfl
  have hstar : ∀ (t : unitInterval), ∀ q ∈ ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      (1 - t : ℝ) • q ∈ ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun t q hq => by
    have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by simp
    simpa using ((convex_ball (0 : ℂ) 1).prod (convex_closedBall (0 : ℂ) 1)) h0 hq t.2.1
      (sub_nonneg.2 t.2.2) (by ring)
  obtain ⟨q, hq⟩ := exists_handle_lift h i hs (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, W))
    fun x => (hQ x).1 x.2
  have hmem : ∀ p : unitInterval × Q,
      (1 - p.1 : ℝ) • q p.2 ∈ ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun p => hstar p.1 _ (hq p.2).1
  refine (contractible_iff_id_nullhomotopic Q).2 ⟨⟨η i 0, (hQ _).2 ⟨0, by simp, rfl⟩⟩,
    ⟨⟨⟨fun p => ⟨η i ((1 - p.1 : ℝ) • q p.2), (hQ _).2 ⟨_, hmem p, rfl⟩⟩, Continuous.subtype_mk
      ((h.continuousOn_handle i).comp_continuous (by fun_prop) fun p => hs (hmem p)) _⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩⟩
  · show η i ((1 - ((0 : unitInterval) : ℝ)) • q x) = x
    rw [Icc.coe_zero, sub_zero, one_smul]
    exact (hq x).2
  · show η i ((1 - ((1 : unitInterval) : ℝ)) • q x) = η i 0
    rw [Icc.coe_one, sub_self, zero_smul]

/-- The points of the plane with norm in a connected set of positive numbers are connected. -/
theorem isPathConnected_norm_preimage {R : Set ℝ} (hR : IsPathConnected R) (h0 : ∀ r ∈ R, 0 < r) :
    IsPathConnected {w : ℂ | ‖w‖ ∈ R} := by
  have h := ((isPathConnected_univ (X := Circle)).prod hR).image
    (f := fun p : Circle × ℝ => (p.2 : ℂ) * p.1) (by fun_prop)
  convert h using 1
  ext w
  constructor
  · intro hw
    have hw0 : w ≠ 0 := norm_pos_iff.1 (h0 _ hw)
    refine ⟨(radialPlane ⟨w, hw0⟩, ‖w‖), ⟨mem_univ _, hw⟩, ?_⟩
    show (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) = w
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))
  · rintro ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩
    show ‖(r : ℂ) * u‖ ∈ R
    rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 r hr).le]

/-- **Characters extend over the cocore.**  The part `D × Z` of a handle without the cocore `0 × Z`
has its characters extended over the cocore when they are trivial on one circle about it. -/
theorem exists_isLoopPullback_handle (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m) {Z : Set ℂ}
    (hZ : Z ⊆ closedBall 0 1) (hZc : IsPathConnected Z) {N Q : Opens W}
    [PathConnectedSpace N] (hN : ∀ x, x ∈ N ↔ x ∈ η i '' ((ball 0 1 \ {0}) ×ˢ Z))
    (hQ : ∀ x, x ∈ Q ↔ x ∈ η i '' (ball 0 1 ×ˢ Z)) (hNQ : N ≤ Q) {y : ℂ} (hy : y ∈ Z)
    {c : C(Circle, N)} (hc : ∀ u, (c u : W) = η i ((1 / 2 : ℂ) * u, y)) {x₀ : N}
    (f : FundamentalGroup N x₀ →* ℤˣ) (hf : KillsLoop f c) (y₀ : Q) :
    ∃ g : FundamentalGroup Q y₀ →* ℤˣ, IsLoopPullback (ContinuousMap.inclusion hNQ) f g := by
  have := isPathConnected_iff_pathConnectedSpace.1 hZc
  have hs : ball (0 : ℂ) 1 ×ˢ Z ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono ball_subset_closedBall hZ
  have hs' : (ball (0 : ℂ) 1 \ {0}) ×ˢ Z ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    (prod_mono sdiff_subset subset_rfl).trans hs
  -- coordinates
  obtain ⟨q, hq⟩ := exists_handle_lift h i hs' (⟨Subtype.val, continuous_subtype_val⟩ : C(N, W))
    fun x => (hN x).1 x.2
  obtain ⟨r, hr⟩ := exists_handle_lift h i hs (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, W))
    fun x => (hQ x).1 x.2
  have hmk : ∀ {X : Type} [TopologicalSpace X] (k : C(X, ℂ × ℂ)),
      (∀ x, k x ∈ (ball (0 : ℂ) 1 \ {0}) ×ˢ Z) → ∃ k' : C(X, N), ∀ x, (k' x : W) = η i (k x) :=
    fun k hk => ⟨⟨fun x => ⟨η i (k x), (hN _).2 ⟨_, hk x, rfl⟩⟩, Continuous.subtype_mk
      ((h.continuousOn_handle i).comp_continuous k.continuous fun x => hs' (hk x)) _⟩,
      fun _ => rfl⟩
  have hq0 : ∀ x, (q x).1 ≠ 0 := fun x => (hq x).1.1.2
  have hq1 : ∀ x, ‖(q x).1‖ < 1 := fun x => mem_ball_zero_iff.1 (hq x).1.1.1
  obtain ⟨e, he⟩ := hmk (X := Circle × Z) ⟨fun p => ((1 / 2 : ℂ) * p.1, p.2), by fun_prop⟩
    fun p => ⟨⟨mem_ball_zero_iff.2 (by
      show ‖(1 / 2 : ℂ) * p.1‖ < 1
      rw [norm_mul, Circle.norm_coe]
      norm_num), by simp⟩, p.2.2⟩
  obtain ⟨κ, hκ⟩ := hmk (X := Q) ⟨fun x => (1 / 2, (r x).2), by fun_prop⟩
    fun x => ⟨⟨by simp; norm_num, by simp⟩, (hr x).1.2⟩
  let d : C(N, Circle × Z) := ⟨fun x => (radialPlane ⟨(q x).1, hq0 x⟩, ⟨(q x).2, (hq x).1.2⟩),
    (radialPlane.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).prodMk
      (Continuous.subtype_mk (by fun_prop) _)⟩
  have hn : ∀ (t : unitInterval) x, ‖(((1 - t) / (2 * ‖(q x).1‖) + t : ℝ) : ℂ) * (q x).1‖ =
      (1 - t) / 2 + t * ‖(q x).1‖ := fun t x => by
    have h0 := norm_pos_iff.2 (hq0 x)
    have ht := t.2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (div_nonneg (sub_nonneg.2 ht.2)
      (by positivity)) ht.1)]
    field_simp
  obtain ⟨H, hH⟩ := hmk (X := unitInterval × N)
    ⟨fun p => ((((1 - p.1) / (2 * ‖(q p.2).1‖) + p.1 : ℝ) : ℂ) * (q p.2).1, (q p.2).2), by
      refine Continuous.prodMk (Continuous.mul (Complex.continuous_ofReal.comp
        (Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) (by fun_prop)))
        (by fun_prop)) (by fun_prop)
      exact mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 (hq0 _))⟩
    fun p => by
      have h0 := norm_pos_iff.2 (hq0 p.2)
      have h1 := hq1 p.2
      have ht := p.1.2
      have h2 : 0 < (1 - (p.1 : ℝ)) / 2 + p.1 * ‖(q p.2).1‖ := by
        rcases ht.2.lt_or_eq with h3 | h3
        · have := mul_nonneg ht.1 h0.le
          linarith
        · rw [h3]
          linarith
      have h3 : (1 - (p.1 : ℝ)) / 2 + p.1 * ‖(q p.2).1‖ < 1 := by
        rcases ht.2.lt_or_eq with h3 | h3
        · have := mul_le_of_le_one_right ht.1 h1.le
          linarith
        · rw [h3]
          linarith
      refine ⟨⟨mem_ball_zero_iff.2 ((hn p.1 p.2).trans_lt h3), fun h4 => ?_⟩, (hq p.2).1.2⟩
      exact h2.ne' ((hn p.1 p.2).symm.trans (norm_eq_zero.2 h4))
  refine exists_isLoopPullback_filling (e := e) (d := d) (κ := κ) (y₁ := ⟨y, hy⟩)
    ⟨⟨H, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩ (fun x => Subtype.ext ?_) ?_ y₀
  · refine (hH _).trans (Eq.trans ?_ (he _).symm)
    refine congrArg (η i) (Prod.ext ?_ rfl)
    show (((1 - ((0 : unitInterval) : ℝ)) / (2 * ‖(q x).1‖) + ((0 : unitInterval) : ℝ) : ℝ) : ℂ) *
      (q x).1 = (1 / 2 : ℂ) * ((q x).1 / (‖(q x).1‖ : ℂ))
    have h0 : (‖(q x).1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hq0 x))
    push_cast
    field_simp
    simp
  · have h1 : ((((1 - ((1 : unitInterval) : ℝ)) / (2 * ‖(q x).1‖) + ((1 : unitInterval) : ℝ) : ℝ) :
        ℂ) * (q x).1, (q x).2) = q x := Prod.ext (by simp) rfl
    exact (hH _).trans ((congrArg (η i) h1).trans (hq x).2)
  · rw [hκ, he]
    have hrq : r (ContinuousMap.inclusion hNQ x) = q x := h.injOn_handle i (hs (hr _).1)
      (hs' (hq x).1) ((hr _).2.trans (hq x).2.symm)
    have hrq2 : (r (ContinuousMap.inclusion hNQ x)).2 = (q x).2 := congrArg Prod.snd hrq
    exact congrArg (η i) (Prod.ext (by simp) hrq2)
  · rwa [show e.comp ⟨fun u => (u, ⟨y, hy⟩), _⟩ = c from
      ContinuousMap.ext fun u => Subtype.ext ((he _).trans (hc u).symm)]

end FurtherNotions.SpinSurface

end

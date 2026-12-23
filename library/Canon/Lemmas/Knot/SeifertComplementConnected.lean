/-
The complement of a Seifert surface in `ℝ³` is path connected.
-/
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertCut

/-!
# The complement of a surface with a boundary curve is connected

Let `F` be a closed subset of a connected 3-manifold that is a smooth surface with boundary
curve `C`: near its points off `C` a chart flattens it onto a plane (`Knot.IsSurfaceAt`), and
near the points of `C` onto a closed half-plane with edge `C` (`Knot.IsSurfaceWithEdgeAt`).  If
`C` is not empty and `F \ C` is connected, then the complement of `F` is connected.

The proof goes from local to global.  Near a point off the curve the complement of `F` consists
of two half-balls, each with the surface in its closure; near a point of the curve it is a ball
without a closed half-disc, which is connected.  A component of the complement has a point of
`F` in its closure, as the manifold is connected; hence a point of `F \ C`; hence all of
`F \ C`, since the points of `F \ C` in the closure of the component form an open and closed
subset of the connected set `F \ C`.  So all the components come near any point of the curve,
where there is room for one only.

* `Knot.IsSurfaceAt.exists_isOpen_diff_eq_union`: the two sides near a point off the curve.
* `Knot.IsSurfaceWithEdgeAt.exists_isOpen_isPreconnected_sdiff`: the one side near a point of the
  curve.
* `Knot.isPreconnected_compl_of_isSurfaceWithEdgeAt`: the complement of `F` is connected.
* `Knot.isPathConnected_cutOpen`: for a compact `F` in `ℝ³`, the complement of `F` in the
  complement of the curve, `Knot.cutOpen F C`, is path connected.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

/-- A connected subset of `U` that meets a connected component of `U` lies in that component. -/
theorem IsPreconnected.subset_connectedComponentIn_of_inter_nonempty {X : Type*}
    [TopologicalSpace X] {U S : Set X} {x : X} (hS : IsPreconnected S) (hSU : S ⊆ U)
    (hne : (S ∩ _root_.connectedComponentIn U x).Nonempty) :
    S ⊆ _root_.connectedComponentIn U x := by
  obtain ⟨y, hyS, hy⟩ := hne
  rw [connectedComponentIn_eq hy]
  exact hS.subset_connectedComponentIn hyS hSU

/-- A point `y` of a ball lies in the closure of the part of the ball in a set `S` that contains
the points `y + t • v` for `t > 0`. -/
theorem mem_closure_ball_inter_of_forall_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y₀ y v : E} {ε : ℝ} (hy : y ∈ ball y₀ ε) {S : Set E}
    (hS : ∀ t : ℝ, 0 < t → y + t • v ∈ S) : y ∈ closure (ball y₀ ε ∩ S) := by
  have hcont : Continuous fun t : ℝ => y + t • v := by fun_prop
  have htend : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
    have h := hcont.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ ball y₀ ε :=
    htend.eventually (isOpen_ball.mem_nhds hy)
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ S :=
    eventually_nhdsWithin_of_forall fun t ht => hS t ht
  exact h1.and h2

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-! ### Parts of a ball -/

/-- The part of a ball of `ℝ³` on which a coordinate is positive is convex. -/
theorem convex_ball_inter_pos (y₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : Fin 3) :
    Convex ℝ (ball y₀ ε ∩ {y | 0 < y i}) :=
  (convex_ball _ _).inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)

/-- The part of a ball of `ℝ³` on which a coordinate is negative is convex. -/
theorem convex_ball_inter_neg (y₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : Fin 3) :
    Convex ℝ (ball y₀ ε ∩ {y | y i < 0}) :=
  (convex_ball _ _).inter (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)

/-! ### The complement of a surface near its points -/

/-- Near a point `q` at which `F` is a smooth surface without boundary, the complement of `F` has
two sides: `q` has an open neighbourhood `V` such that `V \ F` is the union of two connected
sets, each of which has the points of `F` in `V` in its closure.  In a flattening chart they
are the two open halves of a ball. -/
theorem IsSurfaceAt.exists_isOpen_diff_eq_union {F : Set M} {q : M} (h : IsSurfaceAt F q) :
    ∃ V W₁ W₂ : Set M, IsOpen V ∧ q ∈ V ∧ IsPreconnected W₁ ∧ IsPreconnected W₂ ∧
      V \ F = W₁ ∪ W₂ ∧ V ∩ F ⊆ closure W₁ ∧ V ∩ F ⊆ closure W₂ := by
  obtain ⟨φ, -, hqφ, hF⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ q) (φ.map_source hqφ)
  have hmemF : ∀ x ∈ φ.source, x ∈ F ↔ (φ x) 0 = 0 := by
    intro x hx
    constructor
    · intro hxF
      have h1 : φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
        hF ▸ mem_image_of_mem φ ⟨hx, hxF⟩
      exact h1.2
    · intro h0
      have h1 : φ x ∈ φ '' (φ.source ∩ F) := hF ▸ ⟨φ.map_source hx, h0⟩
      obtain ⟨x', ⟨hx', hx'F⟩, hxx'⟩ := h1
      rwa [← φ.injOn hx' hx hxx']
  set D₁ : Set (EuclideanSpace ℝ (Fin 3)) := ball (φ q) ε ∩ {y | 0 < y 0} with hD₁
  set D₂ : Set (EuclideanSpace ℝ (Fin 3)) := ball (φ q) ε ∩ {y | y 0 < 0} with hD₂
  have hcl : ∀ x ∈ φ.source, φ x ∈ ball (φ q) ε → x ∈ F →
      x ∈ closure (φ.symm '' D₁) ∧ x ∈ closure (φ.symm '' D₂) := by
    intro x hx hxB hxF
    have h0 := (hmemF x hx).1 hxF
    have hcl₁ : φ x ∈ closure D₁ :=
      mem_closure_ball_inter_of_forall_add_smul hxB (v := EuclideanSpace.single 0 1)
        fun t ht => by simpa [h0] using ht
    have hcl₂ : φ x ∈ closure D₂ :=
      mem_closure_ball_inter_of_forall_add_smul hxB (v := EuclideanSpace.single 0 (-1))
        fun t ht => by simpa [h0] using ht
    have hc : ∀ s, ContinuousWithinAt φ.symm s (φ x) := fun s =>
      (φ.continuousAt_symm (φ.map_source hx)).continuousWithinAt
    have h1 := (hc D₁).mem_closure_image hcl₁
    have h2 := (hc D₂).mem_closure_image hcl₂
    rw [φ.left_inv hx] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ q) ε, φ.symm '' D₁, φ.symm '' D₂,
    φ.isOpen_inter_preimage isOpen_ball, ⟨hqφ, mem_ball_self hε⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (convex_ball_inter_pos _ _ 0).isPreconnected.image _
      (φ.continuousOn_symm.mono fun y hy => hball hy.1)
  · exact (convex_ball_inter_neg _ _ 0).isPreconnected.image _
      (φ.continuousOn_symm.mono fun y hy => hball hy.1)
  · ext x
    constructor
    · rintro ⟨⟨hx, hxB⟩, hxF⟩
      have h0 : (φ x) 0 ≠ 0 := fun h0 => hxF ((hmemF x hx).2 h0)
      rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inr ⟨φ x, ⟨hxB, h⟩, φ.left_inv hx⟩
      · exact Or.inl ⟨φ x, ⟨hxB, h⟩, φ.left_inv hx⟩
    · rintro (⟨y, ⟨hyB, hy⟩, rfl⟩ | ⟨y, ⟨hyB, hy⟩, rfl⟩)
      · have hyt := hball hyB
        refine ⟨⟨φ.map_target hyt, ?_⟩, ?_⟩
        · rw [mem_preimage, φ.right_inv hyt]
          exact hyB
        · rw [hmemF _ (φ.map_target hyt), φ.right_inv hyt]
          exact (ne_of_gt hy)
      · have hyt := hball hyB
        refine ⟨⟨φ.map_target hyt, ?_⟩, ?_⟩
        · rw [mem_preimage, φ.right_inv hyt]
          exact hyB
        · rw [hmemF _ (φ.map_target hyt), φ.right_inv hyt]
          exact (ne_of_lt hy)
  · rintro x ⟨⟨hx, hxB⟩, hxF⟩
    exact (hcl x hx hxB hxF).1
  · rintro x ⟨⟨hx, hxB⟩, hxF⟩
    exact (hcl x hx hxB hxF).2

/-- Near a point `p` of the boundary curve `C` of the surface `F`, the complement of `F` has one
side only: `p` has an open neighbourhood `V` such that `V \ F` is connected and has the points
of `F` in `V` in its closure; moreover `V` contains points of `F` off the curve.  In a
flattening chart `V \ F` is a ball without a closed half-disc. -/
theorem IsSurfaceWithEdgeAt.exists_isOpen_isPreconnected_sdiff {F C : Set M} {p : M}
    (h : IsSurfaceWithEdgeAt F C p) (hp : p ∈ C) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ IsPreconnected (V \ F) ∧ V ∩ F ⊆ closure (V \ F) ∧
      (V ∩ (F \ C)).Nonempty := by
  obtain ⟨φ, -, hpφ, hF, hC⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hpφ)
  have hmemF : ∀ x ∈ φ.source, x ∈ F ↔ (φ x) 0 = 0 ∧ 0 ≤ (φ x) 1 := by
    intro x hx
    constructor
    · intro hxF
      have h1 : φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} :=
        hF ▸ mem_image_of_mem φ ⟨hx, hxF⟩
      exact h1.2
    · intro h0
      have h1 : φ x ∈ φ '' (φ.source ∩ F) := hF ▸ ⟨φ.map_source hx, h0⟩
      obtain ⟨x', ⟨hx', hx'F⟩, hxx'⟩ := h1
      rwa [← φ.injOn hx' hx hxx']
  have hmemC : ∀ x ∈ φ.source, x ∈ C ↔ (φ x) 0 = 0 ∧ (φ x) 1 = 0 := by
    intro x hx
    constructor
    · intro hxC
      have h1 : φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
        hC ▸ mem_image_of_mem φ ⟨hx, hxC⟩
      exact h1.2
    · intro h0
      have h1 : φ x ∈ φ '' (φ.source ∩ C) := hC ▸ ⟨φ.map_source hx, h0⟩
      obtain ⟨x', ⟨hx', hx'C⟩, hxx'⟩ := h1
      rwa [← φ.injOn hx' hx hxx']
  obtain ⟨hp0, hp1⟩ := (hmemC p hpφ).1 hp
  set D₁ : Set (EuclideanSpace ℝ (Fin 3)) := ball (φ p) ε ∩ {y | 0 < y 0} with hD₁
  set D₂ : Set (EuclideanSpace ℝ (Fin 3)) := ball (φ p) ε ∩ {y | y 0 < 0} with hD₂
  set D₃ : Set (EuclideanSpace ℝ (Fin 3)) := ball (φ p) ε ∩ {y | y 1 < 0} with hD₃
  have hε4 : 0 < ε / 4 := by positivity
  have hnorm : ∀ (i : Fin 3) (s : ℝ), |s| = 1 →
      ‖(ε / 4) • (EuclideanSpace.single i s : EuclideanSpace ℝ (Fin 3))‖ = ε / 4 := by
    intro i s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε4]
    simp [hs]
  -- a point moved by `ε / 4` along two coordinate directions stays in the ball
  have hmemB : ∀ (i j : Fin 3) (s t : ℝ), |s| = 1 → |t| = 1 →
      φ p + (ε / 4) • EuclideanSpace.single i s + (ε / 4) • EuclideanSpace.single j t ∈
        ball (φ p) ε := by
    intro i j s t hs ht
    rw [mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    calc _ ≤ ‖(ε / 4) • (EuclideanSpace.single i s : EuclideanSpace ℝ (Fin 3))‖ +
          ‖(ε / 4) • (EuclideanSpace.single j t : EuclideanSpace ℝ (Fin 3))‖ :=
          norm_add_le _ _
      _ < ε := by rw [hnorm i s hs, hnorm j t ht]; linarith
  -- the three convex pieces overlap
  have hpre : IsPreconnected (D₁ ∪ D₃ ∪ D₂) := by
    have h13 : IsPreconnected (D₁ ∪ D₃) := by
      refine IsPreconnected.union
        (φ p + (ε / 4) • EuclideanSpace.single 0 1 + (ε / 4) • EuclideanSpace.single 1 (-1))
        ⟨hmemB 0 1 1 (-1) (by simp) (by simp), ?_⟩ ⟨hmemB 0 1 1 (-1) (by simp) (by simp), ?_⟩
        (convex_ball_inter_pos _ _ 0).isPreconnected (convex_ball_inter_neg _ _ 1).isPreconnected
      · simpa [hp0] using hε4
      · simpa [hp1] using hε4
    refine IsPreconnected.union
      (φ p + (ε / 4) • EuclideanSpace.single 0 (-1) + (ε / 4) • EuclideanSpace.single 1 (-1))
      (Or.inr ⟨hmemB 0 1 (-1) (-1) (by simp) (by simp), ?_⟩)
      ⟨hmemB 0 1 (-1) (-1) (by simp) (by simp), ?_⟩ h13
      (convex_ball_inter_neg _ _ 0).isPreconnected
    · simpa [hp1] using hε4
    · simpa [hp0] using hε4
  have himg : (φ.source ∩ φ ⁻¹' ball (φ p) ε) \ F = φ.symm '' (D₁ ∪ D₃ ∪ D₂) := by
    ext x
    constructor
    · rintro ⟨⟨hx, hxB⟩, hxF⟩
      refine ⟨φ x, ?_, φ.left_inv hx⟩
      by_contra hcon
      simp only [mem_union, not_or] at hcon
      obtain ⟨⟨h1, h3⟩, h2⟩ := hcon
      have h1' : ¬ 0 < (φ x) 0 := fun h => h1 ⟨hxB, h⟩
      have h2' : ¬ (φ x) 0 < 0 := fun h => h2 ⟨hxB, h⟩
      have h3' : ¬ (φ x) 1 < 0 := fun h => h3 ⟨hxB, h⟩
      exact hxF ((hmemF x hx).2 ⟨le_antisymm (not_lt.1 h1') (not_lt.1 h2'), not_lt.1 h3'⟩)
    · rintro ⟨y, hy, rfl⟩
      have hyB : y ∈ ball (φ p) ε := by
        rcases hy with (h | h) | h <;> exact h.1
      have hyt := hball hyB
      refine ⟨⟨φ.map_target hyt, ?_⟩, ?_⟩
      · rw [mem_preimage, φ.right_inv hyt]
        exact hyB
      · rw [hmemF _ (φ.map_target hyt), φ.right_inv hyt]
        rintro ⟨h0, h1⟩
        rcases hy with (h | h) | h
        · exact absurd h.2 (by simp [h0])
        · exact absurd h.2 (by simpa using h1)
        · exact absurd h.2 (by simp [h0])
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) ε, φ.isOpen_inter_preimage isOpen_ball,
    ⟨hpφ, mem_ball_self hε⟩, ?_, ?_, ?_⟩
  · rw [himg]
    refine hpre.image _ (φ.continuousOn_symm.mono fun y hy => hball ?_)
    rcases hy with (h | h) | h <;> exact h.1
  · rintro x ⟨⟨hx, hxB⟩, hxF⟩
    rw [himg]
    have h0 := ((hmemF x hx).1 hxF).1
    have hcl₁ : φ x ∈ closure D₁ :=
      mem_closure_ball_inter_of_forall_add_smul hxB (v := EuclideanSpace.single 0 1)
        fun t ht => by simpa [h0] using ht
    have hc : ContinuousWithinAt φ.symm D₁ (φ x) :=
      (φ.continuousAt_symm (φ.map_source hx)).continuousWithinAt
    have h1 := hc.mem_closure_image hcl₁
    rw [φ.left_inv hx] at h1
    exact closure_mono (image_mono fun y hy => Or.inl (Or.inl hy)) h1
  · have hy1 : φ p + (ε / 4) • EuclideanSpace.single 1 1 ∈ ball (φ p) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm 1 1 (by simp)]
      linarith
    have hyt := hball hy1
    refine ⟨φ.symm (φ p + (ε / 4) • EuclideanSpace.single 1 1), ⟨φ.map_target hyt, ?_⟩, ?_, ?_⟩
    · rw [mem_preimage, φ.right_inv hyt]
      exact hy1
    · rw [hmemF _ (φ.map_target hyt), φ.right_inv hyt]
      constructor
      · simp [hp0]
      · simpa [hp1] using hε4.le
    · rw [hmemC _ (φ.map_target hyt), φ.right_inv hyt]
      rintro ⟨-, h1⟩
      have : (ε / 4 : ℝ) = 0 := by simpa [hp1] using h1
      linarith

/-! ### The complement of the surface -/

/-- **The complement of a surface with a boundary curve is connected.**  Let `F` be a closed
subset of a connected 3-manifold that is a smooth surface with boundary curve `C`, where `C` is
not empty and `F \ C` is connected.  Then the complement of `F` is connected: each of its
components has a point of `F \ C` in its closure, hence all of `F \ C`, as the surface has two
sides locally; and near a point of the curve the complement of `F` is connected. -/
theorem isPreconnected_compl_of_isSurfaceWithEdgeAt [PreconnectedSpace M] {F C : Set M}
    (hF : IsClosed F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hCne : C.Nonempty)
    (hconn : IsPreconnected (F \ C)) : IsPreconnected Fᶜ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨p₀, hp₀⟩ := hCne
  have hCF : C ⊆ F := fun p hp => (hedge p hp).mem hp
  have hKo : ∀ x, IsOpen (connectedComponentIn Fᶜ x) := fun x =>
    hF.isOpen_compl.connectedComponentIn
  have hKF : ∀ x, connectedComponentIn Fᶜ x ⊆ Fᶜ := fun x => connectedComponentIn_subset _ _
  -- a neighbourhood of a point of the closure of a component meets the component off `F`
  have hmeet : ∀ (x q : M) (V : Set M), IsOpen V → q ∈ V →
      q ∈ closure (connectedComponentIn Fᶜ x) →
        ∃ y, y ∈ V \ F ∧ y ∈ connectedComponentIn Fᶜ x := by
    intro x q V hV hqV hq
    obtain ⟨y, hyV, hyK⟩ := mem_closure_iff.1 hq V hV hqV
    exact ⟨y, ⟨hyV, hKF x hyK⟩, hyK⟩
  -- if a point of the curve is in the closure of a component, so is a point of `F \ C`
  have hedge' : ∀ x, ∀ p ∈ C, p ∈ closure (connectedComponentIn Fᶜ x) →
      ∃ q, q ∈ F \ C ∧ q ∈ closure (connectedComponentIn Fᶜ x) := by
    intro x p hp hpK
    obtain ⟨V, hV, hpV, hVpre, hVcl, q, hqV, hq⟩ :=
      (hedge p hp).exists_isOpen_isPreconnected_sdiff hp
    obtain ⟨y, hyV, hyK⟩ := hmeet x p V hV hpV hpK
    have hsub : V \ F ⊆ connectedComponentIn Fᶜ x :=
      hVpre.subset_connectedComponentIn_of_inter_nonempty (fun z hz => hz.2) ⟨y, hyV, hyK⟩
    exact ⟨q, hq, closure_mono hsub (hVcl ⟨hqV, hq.1⟩)⟩
  -- the closure of a component contains the surface off the curve
  have hstar : ∀ x ∈ Fᶜ, F \ C ⊆ closure (connectedComponentIn Fᶜ x) := by
    intro x hx
    -- the closure of the component meets `F`, as the component is not open and closed
    have h1 : ∃ z, z ∈ F ∧ z ∈ closure (connectedComponentIn Fᶜ x) := by
      by_contra hcon
      have hsub : closure (connectedComponentIn Fᶜ x) ⊆ Fᶜ := fun z hz hzF => hcon ⟨z, hzF, hz⟩
      have hcl : closure (connectedComponentIn Fᶜ x) ⊆ connectedComponentIn Fᶜ x :=
        isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hx)) hsub
      have hclopen : IsClopen (connectedComponentIn Fᶜ x) :=
        ⟨closure_subset_iff_isClosed.1 hcl, hKo x⟩
      have huniv := hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩
      have : p₀ ∈ connectedComponentIn Fᶜ x := huniv ▸ mem_univ p₀
      exact hKF x this (hCF hp₀)
    have h2 : ∃ q, q ∈ F \ C ∧ q ∈ closure (connectedComponentIn Fᶜ x) := by
      obtain ⟨z, hzF, hzK⟩ := h1
      by_cases hzC : z ∈ C
      · exact hedge' x z hzC hzK
      · exact ⟨z, ⟨hzF, hzC⟩, hzK⟩
    -- the open set `u` of the points near which `F` lies in the closure of the component
    set u : Set M := ⋃₀ {V | IsOpen V ∧ V ∩ F ⊆ closure (connectedComponentIn Fᶜ x)} with hu
    have huo : IsOpen u := isOpen_sUnion fun V hV => hV.1
    have huF : u ∩ F ⊆ closure (connectedComponentIn Fᶜ x) := by
      rintro z ⟨⟨V, ⟨-, hV⟩, hzV⟩, hzF⟩
      exact hV ⟨hzV, hzF⟩
    have hKu : ∀ q ∈ F \ C, q ∈ closure (connectedComponentIn Fᶜ x) → q ∈ u := by
      intro q hq hqK
      obtain ⟨V, W₁, W₂, hV, hqV, hW₁, hW₂, hVW, hcl₁, hcl₂⟩ :=
        (hint q hq).exists_isOpen_diff_eq_union
      obtain ⟨y, hyV, hyK⟩ := hmeet x q V hV hqV hqK
      have hW₁F : W₁ ⊆ Fᶜ := fun z hz => (hVW ▸ Or.inl hz : z ∈ V \ F).2
      have hW₂F : W₂ ⊆ Fᶜ := fun z hz => (hVW ▸ Or.inr hz : z ∈ V \ F).2
      rw [hVW] at hyV
      rcases hyV with hy | hy
      · exact ⟨V, ⟨hV, hcl₁.trans (closure_mono
          (hW₁.subset_connectedComponentIn_of_inter_nonempty hW₁F ⟨y, hy, hyK⟩))⟩, hqV⟩
      · exact ⟨V, ⟨hV, hcl₂.trans (closure_mono
          (hW₂.subset_connectedComponentIn_of_inter_nonempty hW₂F ⟨y, hy, hyK⟩))⟩, hqV⟩
    by_contra hcon
    obtain ⟨q', hq', hq'K⟩ := not_subset.1 hcon
    obtain ⟨q, hq, hqK⟩ := h2
    obtain ⟨z, hz, hzu, hzv⟩ := hconn u (closure (connectedComponentIn Fᶜ x))ᶜ huo
      isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hzK : z ∈ closure (connectedComponentIn Fᶜ x)
        · exact Or.inl (hKu z hz hzK)
        · exact Or.inr hzK)
      ⟨q, hq, hKu q hq hqK⟩ ⟨q', hq', hq'K⟩
    exact hzv (huF ⟨hzu, hz.1⟩)
  -- near a point of the curve all components meet
  obtain ⟨V, hV, hpV, hVpre, hVcl, q, hqV, hq⟩ :=
    (hedge p₀ hp₀).exists_isOpen_isPreconnected_sdiff hp₀
  have hVK : ∀ x ∈ Fᶜ, (V \ F).Nonempty ∧ V \ F ⊆ connectedComponentIn Fᶜ x := by
    intro x hx
    obtain ⟨y, hyV, hyK⟩ := hmeet x q V hV hqV (hstar x hx hq)
    exact ⟨⟨y, hyV⟩,
      hVpre.subset_connectedComponentIn_of_inter_nonempty (fun z hz => hz.2) ⟨y, hyV, hyK⟩⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨⟨z, hz⟩, hVx⟩ := hVK x hx
  refine ⟨connectedComponentIn Fᶜ x, hKF x, mem_connectedComponentIn hx, ?_,
    isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq (hVx hz), ← connectedComponentIn_eq ((hVK y hy).2 hz)]
  exact mem_connectedComponentIn hy

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- **The complement of a Seifert surface is path connected.**  Let `F` be a compact subset of
`ℝ³` that is a smooth surface with boundary curve `C`, where `C` is not empty and `F \ C` is
connected.  Then the complement of `F` in the complement of `C` is path connected. -/
theorem isPathConnected_cutOpen (hF : IsCompact F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hCne : C.Nonempty)
    (hconn : IsPreconnected (F \ C)) : IsPathConnected (cutOpen F C) := by
  have hpre : IsPreconnected Fᶜ :=
    isPreconnected_compl_of_isSurfaceWithEdgeAt hF.isClosed hint hedge hCne hconn
  have hne : (Fᶜ).Nonempty := nonempty_compl.2 hF.ne_univ
  have hpath : IsPathConnected Fᶜ :=
    (hF.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨hne, hpre⟩
  exact hpath.preimage_coe (compl_subset_compl.2 fun p hp => (hedge p hp).mem hp)

end Knot

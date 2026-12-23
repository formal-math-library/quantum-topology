/-
Arcs moved through the centres of a capped surface, read in discs about the points over them.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Capped
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Charts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Shifts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SlideModel
import Mathlib.Analysis.Complex.Convex

/-!
# Passing the centres

Let diffeomorphisms of the capped surface, one for each choice of a point in each of finitely many
discs, carry the chosen points to the centres.  Where the arcs cross such a disc along its real
diameter at most, the systems moved by any two of them are joined: within a side of the diameter
by an isotopy, and across it by a slide of the arc over the circle of the centre.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsMovedBy`: the moved systems.
* `FloerTheory.BorderedUniqueness.MovesJoined`: systems moved by two maps are joined.
* `FloerTheory.BorderedUniqueness.IsPosition`: the maps which move the system to systems.

## Main results

* `FloerTheory.BorderedUniqueness.movesJoined_of_family`: families keeping the points over the
  centres.
* `FloerTheory.BorderedUniqueness.DiscPositions.movesJoined`: passing the centres.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves Sutured.Slides
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Moves may be undone. -/
theorem AlphaJoined.symm {A A' : AlphaSystem H} (h : AlphaJoined A A') : AlphaJoined A' A := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.head hs.symm

variable {A : AlphaSystem H} (C : Capping A.2.alpha)

/-- The arcs of a system in the capped surface. -/
def capArc (i : Fin (2 * k)) : Set C.Surface :=
  C.incl '' range (A.2.arc i)

/-- A system with the circles of `A` and the arcs that a map carries those of `A` to. -/
def IsMovedBy (Φ : C.Surface → C.Surface) (A₁ : AlphaSystem H) : Prop :=
  A₁.2.alpha = A.2.alpha ∧ ∀ i, C.incl '' range (A₁.2.arc i) = Φ '' capArc C i

/-- The systems moved by the one map and those moved by the other are joined. -/
def MovesJoined (Φ Φ' : C.Surface → C.Surface) : Prop :=
  ∀ A₁ A₂, IsMovedBy C Φ A₁ → IsMovedBy C Φ' A₂ → AlphaJoined A₁ A₂

/-- A diffeomorphism still near the puncture which keeps the arcs off the centres. -/
def IsPosition (Φ : C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface) : Prop :=
  (∃ N ∈ 𝓝 (C.incl H.puncture), ∀ z ∈ N, Φ z = z) ∧
    ∀ i, Disjoint (Φ '' capArc C i) (range C.centre)

variable {C}

/-- A position moves the system. -/
theorem IsPosition.exists_isMovedBy {Φ : C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface}
    (h : IsPosition C Φ) : ∃ A₁, IsMovedBy C Φ A₁ := by
  obtain ⟨⟨N, hN, hfix⟩, hd⟩ := h
  obtain ⟨A₁, h1, h2⟩ := exists_alphaSystem_of_capped A C hN Φ hfix hd
  exact ⟨A₁, h1, fun i => by simp only [capArc, ← range_comp]; exact congrArg range (funext (h2 i))⟩

/-- The relation passes through a position. -/
theorem MovesJoined.trans {Φ Φ'' : C.Surface → C.Surface}
    {Φ' : C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface} (h : MovesJoined C Φ Φ')
    (hp : IsPosition C Φ') (h' : MovesJoined C Φ' Φ'') : MovesJoined C Φ Φ'' := by
  obtain ⟨A', hA'⟩ := hp.exists_isMovedBy
  exact fun A₁ A₂ h₁ h₂ => (h A₁ A' h₁ hA').trans (h' A' A₂ hA' h₂)

/-- The relation is symmetric. -/
theorem MovesJoined.symm {Φ Φ' : C.Surface → C.Surface} (h : MovesJoined C Φ Φ') :
    MovesJoined C Φ' Φ :=
  fun A₁ A₂ h₁ h₂ => (h A₂ A₁ h₂ h₁).symm

/-- The relation only sees the images of the arcs. -/
theorem MovesJoined.congr_right {Φ Φ' Φ'' : C.Surface → C.Surface} (h : MovesJoined C Φ Φ')
    (he : ∀ i, Φ'' '' capArc C i = Φ' '' capArc C i) : MovesJoined C Φ Φ'' :=
  fun A₁ A₂ h₁ h₂ => h A₁ A₂ h₁ ⟨h₂.1, fun i => (h₂.2 i).trans (he i)⟩

/-- **Families with fixed points over the centres.**  A family of diffeomorphisms still near the
puncture which carries constant points to the centres joins the systems moved by its ends. -/
theorem movesJoined_of_family {F : ℝ → C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × C.Surface => F p.1 p.2)
    {N : Set C.Surface} (hN : N ∈ 𝓝 (C.incl H.puncture)) (hFN : ∀ r, ∀ z ∈ N, F r z = z)
    {a : Fin H.alphaCount × Bool → C.Surface} (ha : ∀ r p, F r (a p) = C.centre p) :
    MovesJoined C (F 0) (F 1) := by
  intro A₁ A₂ h₁ h₂
  refine Relation.ReflTransGen.single (Or.inl (Or.inl ?_))
  refine isTurnIsotopic_of_capped C (by rw [h₁.1]) ⟨Equiv.refl _, fun i => by rw [h₁.1, h₂.1]; rfl⟩
    (G := fun r => (F 0).symm.trans (F r)) ?_ (fun z => (F 0).apply_symm_apply z) ?_ hN ?_ ?_
  · exact hF.comp (f := fun p : ℝ × C.Surface => (p.1, (F 0).symm p.2))
      (contMDiff_fst.prodMk ((F 0).symm.contMDiff.comp contMDiff_snd))
  · rintro r _ ⟨p, rfl⟩
    show F r ((F 0).symm _) = _
    rw [← ha 0 p, (F 0).symm_apply_apply, ha, ha]
  · intro r z hz
    show F r ((F 0).symm z) = z
    conv_lhs => rw [← hFN 0 z hz, (F 0).symm_apply_apply]
    exact hFN r z hz
  · intro i
    rw [h₁.2, h₂.2, image_image]
    exact image_congr fun x _ => congrArg (F 1) ((F 0).symm_apply_apply x)

/-- A slide read in the capped surface, for systems with the capped circles. -/
theorem isArcOverCircle_of_chart_of_eq {n : Fin H.alphaCount → Circle → H.Surface} (C : Capping n)
    {A₁ A₂ : AlphaSystem H} (h₁ : A₁.2.alpha = n) (h₂ : A₂.2.alpha = n) (i : Fin (2 * k))
    (l : Fin H.alphaCount × Bool) {V : Set ℂ} (hV : IsOpen V) (h4 : closedBall 0 4 ⊆ V)
    {κ : ℂ → C.Surface} (hκ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ V) (hinj : InjOn κ V)
    (hd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ z)) (h0 : κ 0 = C.centre l)
    (hQ : ∀ p, p ≠ l → C.centre p ∉ κ '' closedBall 0 4)
    (hp : C.incl H.puncture ∉ κ '' closedBall 0 4)
    (hothers : ∀ i', i' ≠ i → C.incl '' range (A₁.2.arc i') = C.incl '' range (A₂.2.arc i') ∧
      Disjoint (κ '' closedBall 0 4) (C.incl '' range (A₂.2.arc i')))
    (hline : C.incl '' range (A₁.2.arc i) ∩ κ '' closedBall 0 4 =
      κ '' (closedBall 0 4 ∩ {z | z.im = 2}))
    (hprof : C.incl '' range (A₂.2.arc i) ∩ κ '' closedBall 0 4 =
      κ '' (closedBall 0 4 ∩ {z | z.im = slideProfile z.re}))
    (hout : C.incl '' range (A₂.2.arc i) \ κ '' closedBall 0 4 =
      C.incl '' range (A₁.2.arc i) \ κ '' closedBall 0 4) :
    IsArcOverCircle A₁ A₂ := by
  subst h₁
  refine isArcOverCircle_of_chart C h₂ i l hV h4 hκ hinj hd h0 hQ hp (fun i' hi' => ?_) hline hprof
    hout
  refine ⟨(C.injOn_incl.image_eq_image_iff ?_ ?_).1 (hothers i' hi').1, (hothers i' hi').2⟩
  · rintro _ ⟨s, rfl⟩; exact A₁.arc_notMem_circles i' s
  · rintro _ ⟨s, rfl⟩; exact h₂ ▸ A₂.arc_notMem_circles i' s

variable (C)

/-- A disc for each centre, met by at most one arc and then along the real diameter, and for each
choice of points in the discs a diffeomorphism which carries them to the centres. -/
structure DiscPositions where
  /-- The discs. -/
  disc : Fin H.alphaCount × Bool → ℂ → C.Surface
  isBallChart : ∀ p, IsBallChart (disc p) 1
  disjoint : Pairwise fun p q => Disjoint (disc p '' ball 0 1) (disc q '' ball 0 1)
  /-- The neighbourhood of the puncture which stays. -/
  still : Set C.Surface
  still_mem : still ∈ 𝓝 (C.incl H.puncture)
  disjoint_still : ∀ p, Disjoint (disc p '' ball 0 1) still
  arcs : ∀ p, (∀ i, Disjoint (disc p '' ball 0 1) (capArc C i)) ∨
    ∃ i, capArc C i ∩ disc p '' ball 0 1 = disc p '' (ball 0 1 ∩ {z | z.im = 0}) ∧
      ∀ i', i' ≠ i → Disjoint (disc p '' ball 0 1) (capArc C i')
  /-- The diffeomorphisms. -/
  pos : (Fin H.alphaCount × Bool → ℂ) → C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface
  contMDiff_pos : ∀ c : ℝ → Fin H.alphaCount × Bool → ℂ, ContDiff ℝ ∞ c →
    (∀ r p, c r p ∈ ball (0 : ℂ) 1) →
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × C.Surface => pos (c q.1) q.2
  pos_still : ∀ c, ∀ z ∈ still, pos c z = z
  pos_disc : ∀ c, (∀ p, c p ∈ ball (0 : ℂ) 1) → ∀ p, pos c (disc p (c p)) = C.centre p

variable {C}

namespace DiscPositions

variable (D : DiscPositions C)

/-- Choices of points off the arcs. -/
def IsGood (c : Fin H.alphaCount × Bool → ℂ) : Prop :=
  ∀ p, c p ∈ ball (0 : ℂ) 1 ∧ ∀ i, D.disc p (c p) ∉ capArc C i

/-- A good choice gives a position. -/
theorem isPosition {c : Fin H.alphaCount × Bool → ℂ} (hc : D.IsGood c) :
    IsPosition C (D.pos c) := by
  refine ⟨⟨_, D.still_mem, D.pos_still c⟩, fun i => disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨p, hp⟩
  rw [← D.pos_disc c (fun q => (hc q).1) p] at hp
  exact (hc p).2 i ((D.pos c).injective hp ▸ hx)

/-- One coordinate changed. -/
theorem isGood_update {c : Fin H.alphaCount × Bool → ℂ} (hc : D.IsGood c)
    {p : Fin H.alphaCount × Bool} {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1)
    (hy' : ∀ i, D.disc p y ∉ capArc C i) : D.IsGood (update c p y) := fun q => by
  rcases eq_or_ne q p with rfl | hq
  · rw [update_self]; exact ⟨hy, hy'⟩
  · rw [update_of_ne hq]; exact hc q

/-- **A point run along a supported family.**  The systems moved at the start are joined with
those moved at the end after the implanted family has run. -/
theorem exists_implant {c : Fin H.alphaCount × Bool → ℂ} (hc : ∀ q, c q ∈ ball (0 : ℂ) 1)
    (p : Fin H.alphaCount × Bool) {κ : ℂ → C.Surface} {R : ℝ} (hR : 0 < R)
    (hκ : IsBallChart κ R) {ℓ : ℂ → ℂ} (hℓ : ContDiff ℝ ∞ ℓ)
    (hℓR : MapsTo ℓ (ball 0 R) (ball 0 1)) (hκℓ : ∀ u ∈ ball (0 : ℂ) R, κ u = D.disc p (ℓ u))
    {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily (ball 0 R) Θ) {u : ℂ} (hu : u ∈ ball 0 R) :
    ∃ Ξ : C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface,
      MovesJoined C (D.pos (update c p (ℓ u))) (Ξ.trans (D.pos (update c p (ℓ (Θ 1 u))))) ∧
      (∀ z ∈ ball (0 : ℂ) R, Ξ (κ z) = κ (Θ 1 z)) ∧ ∀ x ∉ κ '' ball 0 R, Ξ x = x := by
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞout⟩ := exists_family_of_chart hR hκ hΘ
  have hsub : κ '' ball 0 R ⊆ D.disc p '' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hκℓ z hz ▸ mem_image_of_mem _ (hℓR hz)
  let w : ℝ → Fin H.alphaCount × Bool → ℂ := fun r => update c p (ℓ (Θ r u))
  have hwb : ∀ r q, w r q ∈ ball (0 : ℂ) 1 := fun r q => by
    rcases eq_or_ne q p with rfl | hq
    · simpa [w] using hℓR (hΘ.mapsTo r hu)
    · simpa [w, update_of_ne hq] using hc q
  have hw : ContDiff ℝ ∞ w := contDiff_pi.2 fun q => by
    rcases eq_or_ne q p with rfl | hq
    · simp only [w, update_self]
      exact hℓ.comp (hΘ.1.comp (contDiff_id.prodMk contDiff_const))
    · simpa [w, update_of_ne hq] using contDiff_const
  refine ⟨Ξ 1, ?_, hΞq 1, hΞout 1⟩
  have hjoin := movesJoined_of_family (F := fun r => (Ξ r).trans (D.pos (w r)))
    ((D.contMDiff_pos w hw hwb).comp (f := fun q : ℝ × C.Surface => (q.1, Ξ q.1 q.2))
      (contMDiff_fst.prodMk hΞ)) D.still_mem
    (fun r z hz => by
      show D.pos (w r) (Ξ r z) = z
      rw [hΞout r z fun h => disjoint_left.1 (D.disjoint_still p) (hsub h) hz, D.pos_still _ z hz])
    (a := update (fun q => D.disc q (c q)) p (κ u)) (fun r q => by
      show D.pos (w r) (Ξ r _) = _
      rcases eq_or_ne q p with rfl | hq
      · rw [update_self, hΞq r u hu, hκℓ _ (hΘ.mapsTo r hu)]
        conv_rhs => rw [← D.pos_disc (w r) (hwb r) q]
        simp [w]
      · rw [update_of_ne hq, hΞout r _ fun h => disjoint_left.1 (D.disjoint hq)
          (mem_image_of_mem _ (hc q)) (hsub h)]
        conv_rhs => rw [← D.pos_disc (w r) (hwb r) q]
        simp [w, update_of_ne hq])
  intro A₁ A₂ h₁ h₂
  refine hjoin A₁ A₂ ⟨h₁.1, fun i => (h₁.2 i).trans (image_congr fun x _ => ?_)⟩ h₂
  show D.pos (update c p (ℓ u)) x = D.pos (w 0) (Ξ 0 x)
  simp [w, hΞ0, hΘ.2.1]

/-- **Points moved off the arcs.** -/
theorem movesJoined_update {c : Fin H.alphaCount × Bool → ℂ} (hc : ∀ q, c q ∈ ball (0 : ℂ) 1)
    (p : Fin H.alphaCount × Bool) {U : Set ℂ} (hU : IsOpen U) (hUb : U ⊆ ball 0 1)
    (hUc : IsPreconnected U) (hUK : ∀ z ∈ U, ∀ i, D.disc p z ∉ capArc C i) {x y : ℂ} (hx : x ∈ U)
    (hy : y ∈ U) : MovesJoined C (D.pos (update c p x)) (D.pos (update c p y)) := by
  obtain ⟨Θ, hΘ, hxy⟩ := Manifold.exists_isSupportedFamily_apply_eq hU hUc hx hy
  obtain ⟨Ξ, hj, hin, hout⟩ := D.exists_implant hc p one_pos (D.isBallChart p) (ℓ := id) contDiff_id
    (mapsTo_id _) (fun _ _ => rfl) (hΘ.mono hUb) (hUb hx)
  rw [id, id, hxy] at hj
  refine hj.congr_right fun i => image_congr fun z hz => (congrArg (D.pos _) ?_).symm
  by_cases h : z ∈ D.disc p '' ball 0 1
  · obtain ⟨v, hv, rfl⟩ := h
    refine (hin v hv).trans ?_
    rw [hΘ.eq_of_notMem 1 fun hvU => hUK v hvU i hz]
  · exact hout z h

/-- **Crossing an arc.** -/
theorem movesJoined_crossing {c : Fin H.alphaCount × Bool → ℂ} (hc : D.IsGood c)
    (p : Fin H.alphaCount × Bool) {i : Fin (2 * k)}
    (hi : capArc C i ∩ D.disc p '' ball 0 1 = D.disc p '' (ball 0 1 ∩ {z | z.im = 0}))
    (hi' : ∀ i', i' ≠ i → Disjoint (D.disc p '' ball 0 1) (capArc C i')) :
    MovesJoined C (D.pos (update c p ((40 : ℝ)⁻¹ • (3 * Complex.I))))
      (D.pos (update c p ((40 : ℝ)⁻¹ • (-(2 * Complex.I))))) := by
  obtain ⟨Θ, hΘ, hΘ5, hΘ2⟩ := exists_slideMotion
  set ℓ : ℂ → ℂ := fun u => (40 : ℝ)⁻¹ • (u + -(2 * Complex.I))
  have hℓR : MapsTo ℓ (ball 0 30) (ball 0 1) := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    calc ‖ℓ u‖ ≤ 40⁻¹ * (‖u‖ + ‖-(2 * Complex.I)‖) := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 40)]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ < 1 := by
          have : ‖-(2 * Complex.I)‖ = 2 := by simp
          rw [this]; linarith
  set κ : ℂ → C.Surface := fun u => D.disc p (ℓ u)
  have hκ : IsBallChart κ 30 := (D.isBallChart p).affine (by norm_num) hℓR
  have h5 : 5 * Complex.I ∈ ball (0 : ℂ) 30 := by
    rw [mem_ball_zero_iff]; simp; norm_num
  obtain ⟨Ξ, hj, hin, hout⟩ := D.exists_implant (fun q => (hc q).1) p (by norm_num) hκ (ℓ := ℓ)
    ((contDiff_id.add contDiff_const).const_smul _) hℓR (fun _ _ => rfl) hΘ h5
  rw [hΘ5] at hj
  have e3 : ℓ (5 * Complex.I) = (40 : ℝ)⁻¹ • (3 * Complex.I) := by simp only [ℓ]; congr 1; ring
  have e2 : ℓ 0 = (40 : ℝ)⁻¹ • (-(2 * Complex.I)) := by simp [ℓ]
  rw [e3, e2] at hj
  set z₀ := update c p ((40 : ℝ)⁻¹ • (-(2 * Complex.I)))
  set e := D.pos z₀
  have hsub : κ '' ball 0 30 ⊆ D.disc p '' ball 0 1 := image_subset_iff.2 fun u hu =>
    mem_image_of_mem _ (hℓR hu)
  have hcb : closedBall (0 : ℂ) 4 ⊆ ball 0 30 := closedBall_subset_ball (by norm_num)
  have him : ∀ u, (ℓ u).im = 0 ↔ u.im = 2 := fun u => by
    simp [ℓ, sub_eq_zero, ← sub_eq_add_neg]
  have hline : ∀ u ∈ ball (0 : ℂ) 30, κ u ∈ capArc C i ↔ u.im = 2 := fun u hu => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, ⟨hv, hv0⟩, he⟩ := hi.subset ⟨h, mem_image_of_mem _ (hℓR hu)⟩
      rw [(D.isBallChart p).2.1 hv (hℓR hu) he] at hv0
      exact (him u).1 hv0
    · exact (hi.superset ⟨ℓ u, ⟨hℓR hu, (him u).2 h⟩, rfl⟩).1
  have hfix : ∀ i', i' ≠ i → ∀ x ∈ capArc C i', Ξ x = x := fun i' hne x hx =>
    hout x fun h => disjoint_left.1 (hi' i' hne) (hsub h) hx
  have hb : ∀ q, z₀ q ∈ ball (0 : ℂ) 1 := fun q => by
    rcases eq_or_ne q p with rfl | hq
    · simpa [z₀, ← e2] using hℓR (mem_ball_self (by norm_num))
    · simpa [z₀, update_of_ne hq] using (hc q).1
  have h0 : e (κ 0) = C.centre p := by
    rw [show κ 0 = D.disc p (z₀ p) by simp [κ, z₀, ← e2]]
    exact D.pos_disc z₀ hb p
  have hq0 : ∀ q, q ≠ p → e (D.disc q (c q)) = C.centre q := fun q hq => by
    have := D.pos_disc z₀ hb q
    rwa [show z₀ q = c q from update_of_ne hq _ _] at this
  have hpos : IsPosition C (Ξ.trans e) := by
    refine ⟨⟨_, D.still_mem, fun z hz => ?_⟩, fun i' => disjoint_left.2 ?_⟩
    · show e (Ξ z) = z
      rw [hout z fun h => disjoint_left.1 (D.disjoint_still p) (hsub h) hz]
      exact D.pos_still _ z hz
    rintro _ ⟨x, hx, rfl⟩ ⟨q, hq⟩
    replace hq : C.centre q = e (Ξ x) := hq
    rcases eq_or_ne q p with rfl | hne
    · rw [← h0] at hq
      have hx' := e.injective hq
      by_cases hmem : x ∈ κ '' ball 0 30
      · obtain ⟨u, hu, rfl⟩ := hmem
        rw [hin u hu] at hx'
        have hu0 := hκ.2.1 (mem_ball_self (by norm_num)) (hΘ.mapsTo 1 hu) hx'
        have hii : i' = i := by_contra fun h => disjoint_left.1 (hi' i' h)
          (hsub (mem_image_of_mem _ hu)) hx
        obtain ⟨h1, -⟩ := hΘ2 u ((hline u hu).1 (hii ▸ hx))
        have h32 := three_halves_le_norm (z := Θ 1 u) (Or.inr (by simp [h1]))
        rw [← hu0, norm_zero] at h32
        norm_num at h32
      · exact hmem (by rw [← hout x hmem, ← hx']; exact mem_image_of_mem _ (mem_ball_self (by norm_num)))
    · rw [← hq0 q hne] at hq
      have hx' := e.injective hq
      have hxne : D.disc q (c q) ∉ κ '' ball 0 30 := fun h =>
        disjoint_left.1 (D.disjoint hne) (mem_image_of_mem _ (hc q).1) (hsub h)
      rw [← hout _ hxne] at hx'
      exact (hc q).2 i' (Ξ.injective hx' ▸ hx)
  refine hj.trans hpos fun A₁ A₂ h₁ h₂ => AlphaJoined.symm (Relation.ReflTransGen.single
    (Or.inl (Or.inr (Or.inr ?_))))
  have hei : ∀ {S T : Set C.Surface}, e '' S ∩ e '' T = e '' (S ∩ T) := fun {S T} =>
    (image_inter e.injective).symm
  have hed : ∀ {S T : Set C.Surface}, e '' S \ e '' T = e '' (S \ T) := fun {S T} =>
    (image_sdiff e.injective S T).symm
  have hκe : ∀ S : Set ℂ, (fun u => e (κ u)) '' S = e '' (κ '' S) := fun S => (image_image _ _ _).symm
  have hA₁ : ∀ j, C.incl '' range (A₁.2.arc j) = e '' (Ξ '' capArc C j) := fun j => by
    rw [h₁.2, image_image]; rfl
  have hmove : ∀ u ∈ ball (0 : ℂ) 30, u.im = 2 → (Θ 1 u).im = slideProfile (Θ 1 u).re := fun u _ h => by
    simp [(hΘ2 u h).1]
  refine isArcOverCircle_of_chart_of_eq C h₂.1 h₁.1 i p isOpen_ball hcb
    (κ := fun u => e (κ u)) (e.contMDiff.comp_contMDiffOn hκ.1)
    (fun u hu v hv h => hκ.2.1 hu hv (e.injective h)) (fun u hu => ?_) h0 (fun q hne h => ?_) ?_
    (fun i' hne => ?_) ?_ ?_ ?_
  · rw [show (fun u => e (κ u)) = e ∘ κ from rfl, mfderiv_comp u (e.mdifferentiable (by simp) _)
      ((hκ.1.contMDiffAt (isOpen_ball.mem_nhds hu)).mdifferentiableAt (by simp))]
    exact (MOV.injective_mfderiv e _).comp (hκ.2.2 u hu)
  · obtain ⟨u, hu, heu⟩ := h
    rw [← hq0 q hne] at heu
    exact disjoint_left.1 (D.disjoint hne) (mem_image_of_mem _ (hc q).1)
      (e.injective heu ▸ hsub (mem_image_of_mem _ (hcb hu)))
  · rintro ⟨u, hu, heu⟩
    rw [← D.pos_still z₀ _ (mem_of_mem_nhds D.still_mem)] at heu
    exact disjoint_left.1 (D.disjoint_still p) (hsub (mem_image_of_mem _ (hcb hu)))
      (e.injective heu ▸ mem_of_mem_nhds D.still_mem)
  · have hΞi : Ξ '' capArc C i' = capArc C i' := (image_congr (hfix i' hne)).trans (image_id _)
    rw [h₂.2, hA₁, hΞi, hκe]
    exact ⟨rfl, (disjoint_image_iff e.injective).2
      ((hi' i' hne).mono_left ((image_mono hcb).trans hsub))⟩
  · rw [h₂.2, hκe, hκe, hei]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, u, hu, rfl⟩
      exact ⟨u, ⟨hu, (hline u (hcb hu)).1 hx⟩, rfl⟩
    · rintro _ ⟨u, ⟨hu, hu2⟩, rfl⟩
      exact ⟨(hline u (hcb hu)).2 hu2, mem_image_of_mem _ hu⟩
  · rw [hA₁, hκe, hκe, hei]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, v, hv, hvx⟩
      by_cases hmem : x ∈ κ '' ball 0 30
      · obtain ⟨u, hu, rfl⟩ := hmem
        rw [hin u hu] at hvx
        rw [hκ.2.1 (hcb hv) (hΘ.mapsTo 1 hu) hvx] at hv
        exact ⟨Θ 1 u, ⟨hv, hmove u hu ((hline u hu).1 hx)⟩, (hin u hu).symm⟩
      · rw [hout x hmem] at hvx
        exact absurd ⟨v, hcb hv, hvx⟩ hmem
    · rintro _ ⟨v, ⟨hv, hv2⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hΘ2 ⟨v.re, 2⟩ rfl
      have hwv : Θ 1 ⟨v.re, 2⟩ = v := h1.trans (Complex.ext rfl hv2.symm)
      have hw : (⟨v.re, 2⟩ : ℂ) ∈ closedBall (0 : ℂ) 4 := by
        rcases h2 with h | ⟨h, -⟩
        · rwa [← h, hwv]
        · exact h
      refine ⟨⟨κ ⟨v.re, 2⟩, (hline _ (hcb hw)).2 rfl, ?_⟩, mem_image_of_mem _ hv⟩
      rw [hin _ (hcb hw), hwv]
  · rw [hA₁, h₂.2, hκe, hed, hed]
    congr 1
    have hkeep : ∀ x ∈ capArc C i, Ξ x = x ∨
        (x ∈ κ '' closedBall 0 4 ∧ Ξ x ∈ κ '' closedBall 0 4) := fun x hx => by
      by_cases hmem : x ∈ κ '' ball 0 30
      · obtain ⟨u, hu, rfl⟩ := hmem
        rw [hin u hu]
        rcases (hΘ2 u ((hline u hu).1 hx)).2 with h | ⟨h, h'⟩
        · exact Or.inl (congrArg κ h)
        · exact Or.inr ⟨mem_image_of_mem _ h, mem_image_of_mem _ h'⟩
      · exact Or.inl (hout x hmem)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
      rcases hkeep x hx with h | ⟨-, h⟩
      · rw [h] at hn ⊢; exact ⟨hx, hn⟩
      · exact absurd h hn
    · rintro x ⟨hx, hn⟩
      rcases hkeep x hx with h | ⟨h, -⟩
      · exact ⟨⟨x, hx, h⟩, hn⟩
      · exact absurd h hn

/-- **Passing the centres.**  The systems moved by two good choices are joined. -/
theorem movesJoined {c c' : Fin H.alphaCount × Bool → ℂ} (hc : D.IsGood c) (hc' : D.IsGood c') :
    MovesJoined C (D.pos c) (D.pos c') := by
  classical
  have hone : ∀ {c}, D.IsGood c → ∀ p y, y ∈ ball (0 : ℂ) 1 → (∀ i, D.disc p y ∉ capArc C i) →
      MovesJoined C (D.pos c) (D.pos (update c p y)) := fun {c} hc p y hy hy' => by
    rw [show D.pos c = D.pos (update c p (c p)) by rw [update_eq_self]]
    rcases D.arcs p with hfree | ⟨i, hi, hi'⟩
    · exact D.movesJoined_update (fun q => (hc q).1) p isOpen_ball subset_rfl
        (convex_ball _ _).isPreconnected
        (fun z hz i => disjoint_left.1 (hfree i) (mem_image_of_mem _ hz)) (hc p).1 hy
    have hoff : ∀ z ∈ ball (0 : ℂ) 1, z.im ≠ 0 → ∀ j, D.disc p z ∉ capArc C j := fun z hz h j hj => by
      rcases eq_or_ne j i with rfl | hne
      · obtain ⟨v, ⟨hv, hv0⟩, he⟩ := hi.subset ⟨hj, mem_image_of_mem _ hz⟩
        exact h ((D.isBallChart p).2.1 hv hz he ▸ hv0)
      · exact disjoint_left.1 (hi' j hne) (mem_image_of_mem _ hz) hj
    have hne0 : ∀ z ∈ ball (0 : ℂ) 1, (∀ j, D.disc p z ∉ capArc C j) → z.im ≠ 0 := fun z hz h h0 =>
      h i (hi.superset ⟨z, ⟨hz, h0⟩, rfl⟩).1
    set qUp : ℂ := (40 : ℝ)⁻¹ • (3 * Complex.I)
    set qDn : ℂ := (40 : ℝ)⁻¹ • (-(2 * Complex.I))
    have hqUp : qUp ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.im} :=
      ⟨by simp [qUp]; norm_num, by simp [qUp]⟩
    have hqDn : qDn ∈ ball (0 : ℂ) 1 ∩ {z | z.im < 0} :=
      ⟨by simp [qDn]; norm_num, by simp [qDn]⟩
    have hcp := hne0 _ (hc p).1 (hc p).2
    have hyn := hne0 y hy hy'
    have hup : ∀ {x z : ℂ}, x ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.im} →
        z ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.im} →
        MovesJoined C (D.pos (update c p x)) (D.pos (update c p z)) :=
      D.movesJoined_update (fun q => (hc q).1) p
        (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)) inter_subset_left
        ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
        fun z hz => hoff z hz.1 (ne_of_gt hz.2)
    have hdown : ∀ {x z : ℂ}, x ∈ ball (0 : ℂ) 1 ∩ {z | z.im < 0} →
        z ∈ ball (0 : ℂ) 1 ∩ {z | z.im < 0} →
        MovesJoined C (D.pos (update c p x)) (D.pos (update c p z)) :=
      D.movesJoined_update (fun q => (hc q).1) p
        (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)) inter_subset_left
        ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected
        fun z hz => hoff z hz.1 (ne_of_lt hz.2)
    have hcross := D.movesJoined_crossing hc p hi hi'
    have hPup : IsPosition C (D.pos (update c p qUp)) :=
      D.isPosition (D.isGood_update hc hqUp.1 (hoff _ hqUp.1 (ne_of_gt hqUp.2)))
    have hPdn : IsPosition C (D.pos (update c p qDn)) :=
      D.isPosition (D.isGood_update hc hqDn.1 (hoff _ hqDn.1 (ne_of_lt hqDn.2)))
    rcases lt_or_gt_of_ne hcp with h1 | h1 <;> rcases lt_or_gt_of_ne hyn with h2 | h2
    · exact hdown ⟨(hc p).1, h1⟩ ⟨hy, h2⟩
    · exact ((hdown ⟨(hc p).1, h1⟩ hqDn).trans hPdn hcross.symm).trans hPup (hup hqUp ⟨hy, h2⟩)
    · exact ((hup ⟨(hc p).1, h1⟩ hqUp).trans hPup hcross).trans hPdn (hdown hqDn ⟨hy, h2⟩)
    · exact hup ⟨(hc p).1, h1⟩ ⟨hy, h2⟩
  have hpiece : ∀ S : Finset (Fin H.alphaCount × Bool), D.IsGood (S.piecewise c' c) := fun S q => by
    by_cases h : q ∈ S
    · simpa [Finset.piecewise_eq_of_mem _ _ _ h] using hc' q
    · simpa [Finset.piecewise_eq_of_notMem _ _ _ h] using hc q
  have key : ∀ S : Finset (Fin H.alphaCount × Bool), S.Nonempty →
      MovesJoined C (D.pos c) (D.pos (S.piecewise c' c)) := fun S hS => by
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a =>
      rw [Finset.piecewise_singleton]
      exact hone hc a (c' a) (hc' a).1 (hc' a).2
    | cons a S ha hS ih =>
      rw [Finset.cons_eq_insert, Finset.piecewise_insert]
      exact ih.trans (D.isPosition (hpiece S)) (hone (hpiece S) a (c' a) (hc' a).1 (hc' a).2)
  rcases isEmpty_or_nonempty (Fin H.alphaCount × Bool) with h | h
  · intro A₁ A₂ h₁ h₂
    refine movesJoined_of_family (F := fun _ => D.pos c) ((D.pos c).contMDiff.comp contMDiff_snd)
      D.still_mem (fun _ => D.pos_still c) (a := isEmptyElim) (fun _ => isEmptyElim) A₁ A₂ h₁ ?_
    rwa [Subsingleton.elim c c']
  · have := key Finset.univ Finset.univ_nonempty
    rwa [Finset.piecewise_univ] at this

end DiscPositions

end FloerTheory.BorderedUniqueness

end

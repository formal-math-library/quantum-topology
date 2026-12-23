/-
Numbers with many insertions in the slices of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TwistedDegree
import Canon.Lemmas.FurtherProofs.PropertyP.End.NeckEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.End.Overflow
import Canon.Lemmas.FurtherProofs.PropertyP.End.SliceConditions
import Canon.Lemmas.FurtherProofs.PropertyP.End.StretchedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.End.Weights
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.ProductNeck

/-!
# Numbers which vanish

Let a function of the connections on a closed three-manifold have at most two classes of critical
points, all of them regular.  Then the numbers of the four-manifolds which contain the cylinder over
the three-manifold vanish if there are many insertions in the slices.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.exists_longNeck`: a neck with the frame of a product.
* `FurtherProofs.PropertyP.CountsSolutions.eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FarTopology.InstantonClosed (formVelocity IsSmoothPath)
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily criticalSet)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A twisted space onto which a connected one is mapped is connected. -/
theorem TwistedSpace.IsConnected.of_surjective {X Y : TwistedSpace} (hX : X.IsConnected)
    {f : X.toPiece → Y.toPiece} (hf : Piece.IsPart f) (hs : Function.Surjective f)
    (hc : Y.card = X.card) : Y.IsConnected := by
  refine ⟨hc ▸ hX.1, fun U hU hUG hne => eq_univ_of_forall fun y => ?_⟩
  have h1 := hX.2 (f ⁻¹' U) (hU.preimage hf.contMDiff.continuous)
    (fun g x hx => (congrArg (· ∈ U) (hf.map_smul g x)).mpr (hUG g _ hx)) (hne.preimage hs)
  obtain ⟨x, rfl⟩ := hs y
  exact h1.superset (mem_univ x)

/-- The time of a product part may be taken measurable. -/
theorem IsProductPart.exists_measurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {G : Type*} [Group G] [MulAction G N]
    [MulAction G M] {f : Fin 3 → (y : N) → TangentSpace J y}
    {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ} {τ : M → ℝ}
    {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
    (h : IsProductPart G f e S τ R j) {c : ℝ} (hc : c ∉ S) :
    ∃ σ : M → ℝ, Measurable σ ∧ IsProductPart G f e S σ R j := by
  classical
  have h1 : ∀ x ∈ j.target, j.target.piecewise (fun x => (j.symm x).1) (fun _ => c) x =
      (j.symm x).1 := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have h2 : ∀ x ∉ j.target, j.target.piecewise (fun x => (j.symm x).1) (fun _ => c) x = c :=
    fun x hx => piecewise_eq_of_notMem _ _ _ hx
  refine ⟨j.target.piecewise (fun x => (j.symm x).1) fun _ => c,
    ContinuousOn.measurable_piecewise (continuous_fst.comp_continuousOn j.continuousOn_symm)
      continuousOn_const j.open_target.measurableSet, h.source_eq, ?_, h.contMDiffOn,
    h.contMDiffOn_symm, h.contMDiff_turn, h.turn_mem, h.mfderiv_eq, fun p hp => ?_, h.smul⟩
  · ext x
    by_cases hx : x ∈ j.target
    · have h3 := j.map_target hx
      rw [h.source_eq] at h3
      exact iff_of_true hx (show _ ∈ S from (h1 x hx).symm ▸ h3.1)
    · exact iff_of_false hx fun h3 => hc (h2 x hx ▸ h3)
  · have h3 := h.mem_source hp
    rw [h1 _ (j.map_source h3), j.left_inv h3]

/-- The surface of the image of a place. -/
theorem Place.zeros_map {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}
    (hf : Piece.IsPart f) (p : Place X) : (p.map hf).zeros = f '' p.zeros := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (hf.injective.extend_apply _ _ x).symm.trans hy⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, (hf.injective.extend_apply _ _ x).trans hx.2⟩

/-- **Slices which meet an invariant set.**  Each of them contains an orbit. -/
theorem IsProductPart.card_mul_le_ncard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {G : Type*} [Group G] [Fintype G] [MulAction G N] [MulAction G M]
    {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {O : Set ℝ}
    {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
    (h : IsProductPart G f e O τ R j) (hfree : ∀ (g : G) (y : N), g • y = y → g = 1) {S : Set M}
    (hS : S.Finite) (hSG : ∀ (g : G), ∀ x ∈ S, g • x ∈ S) {F : Finset ℕ} {t : ℕ → ℝ}
    (ht : InjOn t F) (hF : ∀ a ∈ F, t a ∈ O ∧ ∃ y, j (t a, y) ∈ S) :
    F.card * Fintype.card G ≤ S.ncard := by
  have h1 : ∀ a : F, ∃ y, j (t a, y) ∈ S := fun a => (hF a a.2).2
  choose y hy using h1
  have h2 : (F.attach ×ˢ (Finset.univ : Finset G)).card = F.card * Fintype.card G := by
    rw [Finset.card_product, Finset.card_attach, Finset.card_univ]
  rw [← h2, ncard_eq_toFinset_card S hS]
  refine Finset.card_le_card_of_injOn (fun p => j (t p.1, p.2 • y p.1)) (fun p _ => ?_)
    fun p _ p' _ hpp => ?_
  · refine hS.mem_toFinset.2 ?_
    show j (t p.1, p.2 • y p.1) ∈ S
    rw [h.smul _ _ _ (hF p.1 p.1.2).1]
    exact hSG _ _ (hy _)
  · have h5 := Prod.ext_iff.1 (j.injOn (h.mem_source (hF p.1 p.1.2).1)
      (h.mem_source (hF p'.1 p'.1.2).1) hpp)
    have h6 : p.1 = p'.1 := Subtype.ext (ht p.1.2 p'.1.2 h5.1)
    refine Prod.ext h6 (inv_mul_eq_one.1 (hfree _ (y p.1) ?_)).symm
    have h7 : p.2 • y p.1 = p'.2 • y p'.1 := h5.2
    rw [← h6] at h7
    rw [mul_smul, h7, inv_smul_smul]

/-- **A long neck.**  A part of a twisted space which is the product of the line with a closed
three-manifold contains a long neck with the frame of a product, up to a change of the frame which
does not change whether a number is zero. -/
theorem CountsSolutions.exists_longNeck {n : Counting} {c : TwistedSpace → ℝ}
    (hn : CountsSolutions n c) (hi : IsInvariant n) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [Nonempty N]
    [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (ht' : IsTwist f pairTwist)
    {X : TwistedSpace} (hX : X.IsConnected) {Φ : ℝ × N → X}
    (hΦ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Φ)
    (hpos : ∀ p : ℝ × N, 0 < (Matrix.of fun i k => X.isLocalFrameOn.coeff k (Φ p)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ p (cylinderFrame f i p))).det)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (h0 : n X l ≠ 0) (b : ℝ) :
    ∃ (Y : TwistedSpace) (i : X.toPiece → Y.toPiece) (hi : Piece.IsPart i) (τ : Y → ℝ)
      (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) Y), Y.IsConnected ∧
      c Y = c X ∧ Measurable τ ∧ IsProductPart (Fin 2 → ℤˣ) f Y.frame (Ioo (-b) b) τ R j ∧
      (∀ p, j p = i (Φ p)) ∧ IsSeparated (l.map (Place.map hi)) ∧
      n Y (l.map (Place.map hi)) ≠ 0 := by
  obtain ⟨Y, i, hcard, hi1, hi2, ⟨K, hK, hiK⟩, τ₀, R, j, hj₀, hji⟩ :=
    X.exists_isProductPart hΦ hf ht' hpos b
  obtain ⟨τ, hτ, hj⟩ := hj₀.exists_measurable (c := b) fun h => h.2.false
  refine ⟨Y, i, hi1, τ, R, j, hX.of_surjective hi1 hi2 hcard, hn.part hX hi1 hi2 ⟨K, hK, hiK⟩, hτ,
    hj, hji, List.pairwise_map.2 (hl.imp fun {p p'} h => ?_), ?_⟩
  · rw [Place.zeros_map, Place.zeros_map]
    exact (disjoint_image_iff hi1.injective).2 h
  · obtain ⟨ε, hε⟩ := hi.part hX hi1 hi2 ⟨K, hK, fun x hx => ⟨1, one_mem _, fun k => by
      rw [hiK x hx k]
      simp [Matrix.one_apply]⟩⟩
    rw [hε _ _ hl (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ =>
      ⟨rfl, fun x _ => hi1.injective.extend_apply _ _ x⟩))]
    exact mul_ne_zero ε.ne_zero h0

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N}
  {f : OrientedFrame o} {P : PerturbationFamily f} {π : P.Element}
  {T : SliceTerm f.isFrame pairTwist} {κ : Type*} [Fintype κ] {x : κ → Form N} {n : Counting}
  {c : TwistedSpace → ℝ} {L : Set N} {β : ℝ} {X : TwistedSpace} {Ψ : ℝ × N → X}

/-- **Numbers with many insertions in the slices of a neck vanish**, if a function of the
connections on the slices has at most two classes of critical points, which are regular. -/
theorem CountsSolutions.eq_zero (hn : CountsSolutions n c) (hi : IsInvariant n)
    (ht' : IsTwist f.toFun pairTwist) (hfree : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y = y → g = 1)
    (hL : IsClosed L) (hL' : L ≠ univ) (hLG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ L, g • y ∈ L)
    (hT : ∀ (Y : TwistedSpace) (b : ℝ) (τ : Y → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ)
      (j : OpenPartialHomeomorph (ℝ × N) Y) (ρ : ℝ → ℝ),
      IsProductPart (Fin 2 → ℤˣ) f.toFun Y.frame (Ioo (-b) b) τ R j → ContDiff ℝ ∞ ρ →
      HasCompactSupport ρ → tsupport ρ ⊆ Ioo (-b) b →
      ∃ Q : Perturbation (I := 𝓡 4) Y.frame pairTwist, Q.IsSlabTerm T (Ioo (-b) b) τ R j ρ ∧
        Q.support ⊆ j '' (Ioo (-b) b ×ˢ L))
    (hS : ∀ A, IsConnection (𝓡 3) pairTwist A → T.toFun A = P.gradient π A)
    (hβ : ∀ A, IsConnection (𝓡 3) pairTwist A → |T.function A| ≤ β)
    (hQ : IsQuietNear P π pairTwist x) (hx : ∀ k, x k ∈ criticalSet P π)
    (hx' : ∀ k, IsConnection (𝓡 3) pairTwist (x k))
    (hirr : ∀ k, IsIrreducibleOn (𝓡 3) f.toFun pairTwist (x k) univ) (hκ : Fintype.card κ ≤ 2)
    (hX : X.IsConnected) (hΨ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 1) Ψ)
    (hpos : ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → 0 < (Matrix.of fun i k =>
      X.isLocalFrameOn.coeff k (Ψ p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Ψ p (cylinderFrame f.toFun i p))).det)
    {l₀ : List (Place X.toPiece)}
    (hl₀ : ∀ p ∈ l₀, Disjoint p.zeros (Ψ '' (Ioo 0 1 ×ˢ univ))) :
    ∃ m₀ : ℕ, ∀ (l : List (Place X.toPiece)) (u : ℕ → ℝ), m₀ ≤ l.length → IsSeparated (l ++ l₀) →
      (∀ i < l.length, u i ∈ Ioo (0 : ℝ) 1) → (∀ i j, i < j → j < l.length → u i < u j) →
      (∀ i (hi : i < l.length), l[i].zeros ⊆ Ψ '' ({u i} ×ˢ univ)) → n X (l ++ l₀) = 0 := by
  obtain ⟨y₀⟩ : Nonempty N := inferInstance
  obtain ⟨N', γ, w, hw, δ, hδ, hsum⟩ :=
    exists_transportSum_ne_zero f.isFrame ht' (by simp) hx' hirr y₀
  obtain ⟨m₀, hm₀⟩ := hQ.exists_lt_energy hx hκ (fun u hu => by
    obtain ⟨k, hk⟩ := exists_gaugeDegree_eq_card_mul ht' hu
    exact ⟨k, by simpa using hk⟩) hδ (2 * Real.pi ^ 2 * (c X + l₀.length) + 2 * β +
      27 * T.bound ^ 2 * (frameVolume f.toFun univ).toReal)
  refine ⟨m₀, fun l u hlm hl hu hu' hlz => ?_⟩
  by_contra h0
  obtain ⟨D, hD, hE⟩ := hm₀ _ hlm
  obtain ⟨Φ, t, hΦ, hΦpos, hΦΨ, hΦt, htL⟩ := hΨ.exists_stretched isOpen_Ioo X.isLocalFrameOn hpos
    subset_rfl hu hu' D
  -- the neck
  obtain ⟨b, hb, hbt⟩ : ∃ b : ℝ, 0 < b ∧ ∀ i < l.length, |t i| + D ≤ b := by
    refine ⟨∑ i ∈ Finset.range l.length, |t i| + D, by positivity, fun i hi => ?_⟩
    gcongr
    exact Finset.single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hi)
  obtain ⟨Y, i, hi1, τ, R, j, hY, hcY, hτ, hj, hji, hMs, h0'⟩ :=
    hn.exists_longNeck hi f.isFrame ht' hX hΦ hΦpos hl h0 (b + 2)
  set M := (l ++ l₀).map (Place.map hi1) with hM
  have hMl : M.length = l.length + l₀.length := by rw [hM, List.length_map, List.length_append]
  -- the perturbation
  let φ : ContDiffBump (0 : ℝ) := ⟨b, b + 1, hb, by linarith⟩
  have hφ1 : ∀ s ∈ Icc (-b) b, φ s = 1 := fun s hs => φ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact abs_le.2 hs)
  have hφs : tsupport φ = Icc (-b - 1) (b + 1) := by
    rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
    show Icc (0 - (b + 1)) (0 + (b + 1)) = _
    rw [zero_add, zero_sub, neg_add']
  have hφO : tsupport φ ⊂ Ioo (-(b + 2)) (b + 2) := by
    rw [hφs]
    refine ⟨Icc_subset_Ioo (by linarith) (by linarith), fun h => ?_⟩
    have h1 := (h ⟨by linarith, by linarith⟩ : b + 3 / 2 ∈ Icc (-b - 1) (b + 1)).2
    linarith
  obtain ⟨Q, hQs, -⟩ := hT Y (b + 2) τ R j φ hj φ.contDiff φ.hasCompactSupport hφO.1
  -- the solution
  have htb : ∀ a < l.length, t a ∈ Icc (-b) b := fun a ha =>
    abs_le.1 (by linarith [hbt a ha])
  have hbO : Icc (-b) b ⊆ Ioo (-(b + 2)) (b + 2) := Icc_subset_Ioo (by linarith) (by linarith)
  let v : Fin M.length → ℝ := fun a => if (a : ℕ) < l.length then t a else 0
  have hv : ∀ a : Fin M.length, (a : ℕ) < l.length → v a = t a := fun a ha => if_pos ha
  have hget : ∀ a : Fin M.length, (∀ h : (a : ℕ) < l.length, (M.get a).zeros = i '' l[a].zeros) ∧
      (l.length ≤ a → ∃ p ∈ l₀, (M.get a).zeros = i '' p.zeros) := fun a => by
    have ha : (a : ℕ) < (l ++ l₀).length := a.2.trans_eq (List.length_map _)
    have h1 : (M.get a).zeros = i '' ((l ++ l₀)[(a : ℕ)]).zeros := by
      rw [← Place.zeros_map hi1, List.get_eq_getElem]
      exact congrArg Place.zeros (List.getElem_map _)
    refine ⟨fun h => by rw [h1, List.getElem_append_left h]; rfl, fun h => ⟨_, ?_, h1⟩⟩
    rw [List.getElem_append_right h]
    exact List.getElem_mem _
  have hvO : ∀ a, v a ∈ Ioo (-(b + 2)) (b + 2) := fun a => by
    by_cases ha : (a : ℕ) < l.length
    · rw [hv a ha]
      exact hbO (htb a ha)
    · rw [show v a = 0 from if_neg ha]
      exact ⟨by linarith, by linarith⟩
  have hv1 : ∀ a ∈ {a : Fin M.length | (a : ℕ) < l.length},
      (M.get a).zeros ⊆ j '' ({v a} ×ˢ univ) := fun a ha => by
    rw [(hget a).1 ha, hv a ha]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ := hlz a ha hx
    obtain rfl : s = u a := hs
    exact ⟨(t a, y), ⟨rfl, mem_univ y⟩, by rw [hji, hΦt a ha]⟩
  have hv2 : ∀ a ∉ {a : Fin M.length | (a : ℕ) < l.length},
      Disjoint (M.get a).zeros (j '' (tsupport φ ×ˢ univ)) := fun a ha => by
    obtain ⟨p, hp, hpa⟩ := (hget a).2 (not_lt.1 ha)
    rw [hpa]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨r, hr, hrx⟩
    rw [hji] at hrx
    obtain ⟨s, hs, hrs⟩ := hΦΨ r
    exact disjoint_left.1 (hl₀ p hp) hx ⟨(s, r.2), ⟨hs, mem_univ _⟩,
      hrs.symm.trans (hi1.injective hrx)⟩
  have hv3 : InjOn v {a : Fin M.length | (a : ℕ) < l.length} := fun a ha a' ha' haa => by
    rw [hv a ha, hv a' ha'] at haa
    refine Fin.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
    · linarith [htL _ _ h ha]
    · linarith [htL _ _ h ha']
  have hYb : BddAbove (Y.time '' (τ ⁻¹' Ioo (-(b + 2)) (b + 2))) := by
    have h1 : Continuous Φ :=
      continuousOn_univ.1 (hΦ.contMDiffOn.continuousOn.mono fun _ _ => trivial)
    refine ((((isCompact_Icc (a := -(b + 2)) (b := b + 2)).prod (isCompact_univ (X := N))).image
      (hi1.contMDiff.continuous.comp h1)).bddAbove_image
        Y.isEndSystem.contMDiff.continuous.continuousOn).mono (image_mono fun x hx => ?_)
    obtain ⟨y, hy⟩ := hj.exists_eq hx
    exact ⟨(τ x, y), ⟨Ioo_subset_Icc_self hx, mem_univ y⟩, (hji _).symm.trans hy⟩
  obtain ⟨B, S, hB, hSf, hSG, hSc, hBS⟩ := hn.exists_isSolution (T := T) hY hMs h0' hj isOpen_Ioo
    isPreconnected_Ioo hYb hτ ht' hL hL' hLG (fun ρ hρ hρc hρO => hT Y _ τ R j ρ hj hρ hρc hρO)
    hvO hv1 hv2 hv3 hQs φ.contDiff φ.hasCompactSupport hφO hw
  -- its gradient line
  have hbb : -b ≤ b := by linarith
  obtain ⟨g, C, hg, hC, hC', hCg, hflow, hen⟩ := hj.exists_energy_le isOpen_Ioo Y.isTwist ht' hτ hB
    hbb hbO hS (fun s hs k y => by
      have h1 := hQs.toFun_eq k y hB.isConnection (hbO hs)
      rwa [hφ1 s hs, one_smul] at h1) hβ
    (hQs.setIntegral_le f.isFrame hj Y.isLocalFrameOn hτ Y.isTwist ht' hB.isConnection
      (by exact Icc_subset_Ioo (by linarith) (by linarith)) hbb
      (fun s => abs_le.2 ⟨by linarith [φ.nonneg (x := s)], φ.le_one⟩) hφs.subset)
  rw [neg_neg] at hflow hen
  -- the slices which contain none of the points
  classical
  set m := l.length with hm
  let r : ℕ → ℕ := fun a => m - 1 - a
  have hr : ∀ a < m, r a < m := fun a ha => show m - 1 - a < m by omega
  let F : Finset ℕ := (Finset.range m).filter fun a => ∀ y, j (t (r a), y) ∉ S
  let F' : Finset ℕ := (Finset.range m).filter fun a => ¬ ∀ y, j (t (r a), y) ∉ S
  have hFF : F.card + F'.card = m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have ht0 : ∀ a < m, ∀ a' < m, t a = t a' → a = a' := fun a ha a' ha' haa =>
    le_antisymm (not_lt.1 fun h => by linarith [htL _ _ h ha])
      (not_lt.1 fun h => by linarith [htL _ _ h ha'])
  have hF' : F'.card * 4 ≤ S.ncard := by
    have h3 : ∀ a ∈ F', a < m := fun a ha => Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    refine hj.card_mul_le_ncard hfree hSf hSG (F := F') (t := fun a => t (r a))
      (fun a ha a' ha' haa => ?_) fun a ha => ⟨hbO (htb _ (hr _ (h3 _ ha))), ?_⟩
    · have h7 : m - 1 - a = m - 1 - a' := ht0 _ (hr _ (h3 _ ha)) _ (hr _ (h3 _ ha')) haa
      have h8 := h3 _ ha
      have h9 := h3 _ ha'
      omega
    · obtain ⟨y, hy⟩ := not_forall.1 (Finset.mem_filter.1 ha).2
      exact ⟨y, not_not.1 hy⟩
  have hF : ∀ a ∈ F, a < m ∧ ¬ IsNearClass f pairTwist x δ (C (-t (r a))) := fun a ha => by
    obtain ⟨ha, haS⟩ := Finset.mem_filter.1 ha
    have ham := Finset.mem_range.1 ha
    have hra := hr a ham
    refine ⟨ham, fun ⟨k, z, hz, hk⟩ => ?_⟩
    have haM : r a < M.length := hra.trans_le (hMl ▸ Nat.le_add_right _ _)
    obtain ⟨y, hy⟩ := hBS ⟨r a, haM⟩ hra (by rwa [hv _ hra])
    rw [hv _ hra] at hy
    have hc := (hj.isConnectionPath Y.isLocalFrameOn Y.isTwist ht' hB.isConnection
      (φ := fun _ => t (r a)) contDiff_const fun _ => hbO (htb _ hra)).isConnection 0
    refine hsum _ hc (g (t (r a)) * z) (mul_mem (hg _) hz) k (fun e y => ?_) y hy
    rw [gaugeTransform_mul ((hg _).1.mdifferentiable (by simp)) (hz.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup (hg _)), ← hCg _ (htb _ hra)]
    exact hk e y
  have h1 := hE C (-b) b (fun a => -t (r a)) F F'.card hC hC' hflow (fun a ha => by
    have h2 := hbt _ (hr a ha)
    constructor <;> linarith [le_abs_self (t (r a)), neg_abs_le (t (r a))])
    (fun a a' haa ha' => by
      have h2 := htL (r a') (r a) (show m - 1 - a' < m - 1 - a by omega) (hr a (haa.trans ha'))
      linarith) hF hFF.ge
  have h2 : (F'.card : ℝ) * 4 ≤ S.ncard := by exact_mod_cast hF'
  have h3 : (M.length : ℝ) = m + l₀.length := by exact_mod_cast hMl
  have h4 : charge Y.isLocalFrameOn B ≤ m - 4 * F'.card + (c X + l₀.length) := by
    rw [hcY, h3] at hSc
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
  rw [mul_add] at h5
  linarith

end FurtherProofs.PropertyP

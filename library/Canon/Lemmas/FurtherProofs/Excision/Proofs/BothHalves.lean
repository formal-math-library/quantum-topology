/-
The two standard cobordisms of an excision are the halves of joins.
-/
import Canon.Lemmas.FurtherProofs.Excision.MarkedCrossing
import Canon.Lemmas.FurtherProofs.Excision.OtherIsotopy
import Canon.Lemmas.FurtherProofs.Excision.Proofs.CobordismParts
import Canon.Lemmas.FurtherProofs.Excision.Proofs.StandardCollars
import Canon.Lemmas.FurtherProofs.Excision.TorusIsotopy
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.TorusBundle

/-!
# The two standard cobordisms of an excision

The standard cobordism of an excision along tori and the one back are the halves of the joins of the
cylinders over both bifolds, with the bundles of marked connections.

## Main definition

* `FarTopology.Excision.TorusExcision.AreJoined`: the halves of joins.

## Main result

* `FarTopology.Excision.TorusExcision.exists_areJoined`: **the two halves.**
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb Real
open FurtherProofs FurtherProofs.Orbifold FurtherProofs.Orbifold.Join
open FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

attribute [local instance] plainSpace

variable {X X' : TwistedLink}

/-- The isomorphisms of the fibres over the ends of a half of a join matter only off the links. -/
private theorem CobordismData.IsHalf.congr [Nonempty X.Y] [Nonempty X'.Y]
    {φ : AddSubgroup (signClasses X.Y)} {φ' : AddSubgroup (signClasses X'.Y)} {W : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [LindelofSpace W]
    [IsManifold (𝓡 4) ∞ W] {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'}
    {left : ℝ × X.Y → W} {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
    {E : CobordismData a b left right S₄ w₄ φ₄} {α : MarkedConnection a.atlas univ X.curve}
    {β : MarkedConnection b.atlas univ X'.curve} {δ : ℝ}
    {T₂ : InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
    {G : QuaternionBundle (plainFrame T₂)} {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold a.atlas) 3}
    {F : QuaternionBundle T} {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3}
    {F' : QuaternionBundle T'}
    {u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas)}
    {v : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold b.atlas)}
    {Ψ : Bifold a.atlas ≃ Bifold b.atlas} {j : ℝ × Bifold a.atlas → Bifold E.atlas}
    {m n : Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {m' n' : Bifold b.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : E.IsHalf α β δ G F F' u v Ψ j m m') (hm : ∀ y : Bifold a.atlas, (y : X.Y) ∉ X.link →
      n y = m y) (hm' : ∀ y : Bifold b.atlas, (y : X'.Y) ∉ X'.link → n' y = m' y) :
    E.IsHalf α β δ G F F' u v Ψ j n n' where
  exists_early h1 h2 h3 h4 h5 := by
    obtain ⟨e, τ, hτ, he, c, R, hc, hc', hR⟩ := h.exists_early h1 h2 h3 h4 h5
    exact ⟨e, τ, hτ, he, c, R, hc, hc', { hR with
      turn_left q hq hqX := (hR.turn_left q hq hqX).trans (hm _ hqX).symm
      turn_right q hq hqX := (hR.turn_right q hq hqX).trans (hm' _ hqX).symm }⟩
  exists_late h1 h2 h3 h4 h5 := by
    obtain ⟨e, τ, hτ, he, c, R, hc, hc', hR⟩ := h.exists_late h1 h2 h3 h4 h5
    exact ⟨e, τ, hτ, he, c, R, hc, hc', { hR with
      turn_left q hq hqX := (hR.turn_left q hq hqX).trans (hm _ hqX).symm
      turn_right q hq hqX := (hR.turn_right q hq hqX).trans (hm' _ hqX).symm }⟩

namespace TorusExcision

variable [Nonempty X.Y] [Nonempty X'.Y] {D : TorusExcision X X'}
  {S : D.StandardCobordism} {S' : D.symm.StandardCobordism} [LindelofSpace S.W] [LindelofSpace S'.W]
  {φ : AddSubgroup (signClasses X.Y)} {φ' : AddSubgroup (signClasses X'.Y)}
  {φ₄ : AddSubgroup (signClasses S.W)} {φ₄' : AddSubgroup (signClasses S'.W)}
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'}

/-- The orbifolds of the cobordisms `E` and `E'` are the halves of joins.  These are given by the
collars `u` and `v` of the tori and by the crossing `Ψ`, and `F` and `F'` are the bundles of the
marked connections `α` and `β`, by the isomorphisms `m` and `m'` of the fibres.  The crossing is the
identification of the complements of the tori up to the isotopy `h`. -/
structure AreJoined (E : CobordismData a b S.left S.right S.surface S.curve φ₄)
    (E' : CobordismData b a S'.left S'.right S'.surface S'.curve φ₄')
    (α : MarkedConnection a.atlas univ X.curve) (β : MarkedConnection b.atlas univ X'.curve) (δ : ℝ)
    {T₂ : InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
    (G : QuaternionBundle (plainFrame T₂))
    (F : QuaternionBundle (metricFrame a.metric a.bifold.isOriented E.convex_left))
    {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3} (F' : QuaternionBundle T')
    (u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas))
    (v : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold b.atlas))
    (Ψ : Bifold a.atlas ≃ Bifold b.atlas) (m : Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (m' : Bifold b.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y)
    (h' : ℝ → X'.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.Y) (j : ℝ × Bifold a.atlas → Bifold E.atlas)
    (j' : ℝ × Bifold b.atlas → Bifold E'.atlas) : Prop where
  isCrossing : IsCrossing G F F' u v Ψ
  isIdentification : T'.IsIdentification
    (metricFrame b.metric b.bifold.isOriented E.convex_right) (.refl _)
  map_mul (y : Bifold a.atlas) (p q : ℍ[ℝ]) : m y (p * q) = m y p * m y q
  map_mul' (y : Bifold b.atlas) (p q : ℍ[ℝ]) : m' y (p * q) = m' y p * m' y q
  isCovered : (quaternionBundle a.metric a.bifold.isOriented E.convex_left
    α.isConnection).IsCovered F.toMetricBundle (.refl _) m
  isCovered' : (quaternionBundle b.metric b.bifold.isOriented E.convex_right
    β.isConnection).IsCovered F'.toMetricBundle (.refl _) m'
  isHalf : E.IsHalf α β δ G F F' u v Ψ j m m'
  isHalf' : E'.IsHalf β α δ G F' F v u Ψ.symm j' m' m
  isIsotopy : D.IsIsotopy h
  isIsotopy' : D.symm.IsIsotopy h'
  apply_cut (t : ℝ) (y : X.Y) : y ∉ D.tori → h' t (D.cut (h t y)) = D.cut y
  crossing_apply (y : X.Y) : y ∉ D.tori → Ψ (h 1 y) = D.cut y
  isMoved : S.IsMoved (fun t => h t) j
  isMoved' : S'.IsMoved (fun t => h' t) j'

/-- **Both standard cobordisms of an excision** are halves of joins, for all short collars of the
tori. -/
theorem exists_areJoined (E : CobordismData a b S.left S.right S.surface S.curve φ₄)
    (E' : CobordismData b a S'.left S'.right S'.surface S'.curve φ₄')
    (α₀ : MarkedConnection a.atlas univ X.curve) {δ ε : ℝ} (hδ : 3 / 2 ≤ δ) (hε : 0 < ε) :
    ∃ (T₂ : InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2)
      (G : InstantonKnot.QuaternionBundle T₂)
      (F : QuaternionBundle (metricFrame a.metric a.bifold.isOriented E.convex_left))
      (T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3) (F' : QuaternionBundle T')
      (α : MarkedConnection a.atlas univ X.curve) (β : MarkedConnection b.atlas univ X'.curve)
      (κ : ℝ → ℝ) (u v Ψ m m' h h' j j' : _),
      (G.IsOddTorus fun z => (Circle.exp (2 * π * z.1), Circle.exp (2 * π * z.2))) ∧
      G.IsSmooth (fun _ => ⟨0, 1, 0, 0⟩) ∧
      ContDiff ℝ ∞ κ ∧ (∀ x, 0 < deriv κ x) ∧ κ 0 = 0 ∧ (∀ x, |κ x| < ε) ∧
      (∀ o q, u o q = D.collar (if o then 0 else 1) (q.2, κ q.1)) ∧
      (∀ o q, v o q = D.collar' (if o then 0 else 1) (q.2, κ q.1)) ∧
      AreJoined E E' α β δ (plainQuaternions G) F F' u v Ψ m m' h h' j j' := by
  -- the isotopies and the bundle over the torus
  obtain ⟨h, U, hh, hU, hDU, hp, h0, h1, hD⟩ := D.exists_isotopy_isIsoAt (A := a.atlas)
    (A' := b.atlas) (fun _ => E.isConicalAt_left) fun _ => E.isConicalAt_right
  obtain ⟨h', U', hh', hU', hDU', hp', h0', h1', hD', hhh⟩ :=
    D.exists_isotopy_symm hh hU hDU hp h0 h1 hD
  obtain ⟨T₂, G, hT, hG₀, hGi, ho, hGo⟩ := exists_torusBundle D.feet
  have hG (x) (hx : x ∉ D.feet) (q) : (plainQuaternions G).IsSmoothAt (fun _ => q) x :=
    (isPlain_plainBundle G.toMetricBundle).isBelow.isSmoothAt_comp_iff.1 (hG₀ x hx q)
  -- short collars
  obtain ⟨ε₁, hε₁, k₁⟩ := D.exists_isMarkedCrossing a.metric E.convex_left b.metric E.convex_right
    hT hG ho hh hU hDU hp h0 hD α₀
  obtain ⟨ε₂, hε₂, k₂⟩ := E.exists_isCobordism hT hh hU hDU hp h0 h1 hD
  obtain ⟨ε₃, hε₃, k₃⟩ := E'.exists_isCobordism hT hh' hU' hDU' hp' h0' h1' hD'
  obtain ⟨σ, hσ, hσ', hσ₁, hσ₂⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_eq_id
  obtain ⟨d, hd, hd₁, hdε⟩ : ∃ d > 0, d ≤ 1 ∧ ∀ x, |d * σ x| < min (min ε ε₁) (min ε₂ ε₃) := by
    have h2 : 0 < min (min ε ε₁) (min ε₂ ε₃) := lt_min (lt_min hε hε₁) (lt_min hε₂ hε₃)
    refine ⟨min 1 (min (min ε ε₁) (min ε₂ ε₃) / 2), lt_min one_pos (half_pos h2), min_le_left _ _,
      fun x => ?_⟩
    rw [abs_mul, abs_of_pos (lt_min one_pos (half_pos h2))]
    refine (mul_le_mul (min_le_right _ _) (hσ₂ x).le (abs_nonneg _) (half_pos h2).le).trans_lt ?_
    linarith
  simp only [lt_min_iff] at hdε
  have hκ : ContDiff ℝ ∞ fun x => d * σ x := contDiff_const.mul hσ
  have hκ' (x) : 0 < deriv (fun x => d * σ x) x := by
    rw [deriv_const_mul_field]
    exact mul_pos hd (hσ' x)
  have hκ₁ (x) (hx : |x| ≤ 1) : d * σ x = d * x := by rw [hσ₁ x hx]
  have hκ₀ : d * σ 0 = 0 := by rw [hκ₁ 0 (by simp), mul_zero]
  obtain ⟨u, v, Ψ, F, T', F', μ, μ', O, r, O', r', hu, hv, hΨD, -, hT', hΨ, ht, ht', hΨX⟩ :=
    k₁ _ hκ hκ' hκ₀ fun x => (hdε x).1.2
  obtain ⟨j, k, hN, hjT, hkT, hl, hr, hj, hk, hjm⟩ :=
    k₂ d _ hd hd₁ hκ hκ' hκ₁ (fun x => (hdε x).2.1) u hΨ.isPair hu
  obtain ⟨j', k', hN', hjT', hkT', hl', hr', hj', hk', hjm'⟩ :=
    k₃ d _ hd hd₁ hκ hκ' hκ₁ (fun x => (hdε x).2.2) v hΨ.isPair' hv
  -- the crossing seen from the other side
  have hΨX' (y) : (Ψ.symm y ∈ X.link ↔ y ∈ X'.link) ∧ (Ψ.symm y ∈ X.curve ↔ y ∈ X'.curve) := by
    have h2 := hΨX (Ψ.symm y)
    rw [Ψ.apply_symm_apply] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩
  have hΨ' : IsMarkedCrossing (plainQuaternions G) F' F v u Ψ.symm D.feet
      (univ \ (X'.link ∪ X'.curve) : Set X'.Y) (X'.curve \ X'.link : Set X'.Y) O' r' O r := by
    have h2 {V : Set (Bifold a.atlas)} {V' : Set (Bifold b.atlas)}
        (h2 : ∀ y, Ψ.symm y ∈ V ↔ y ∈ V') : Ψ '' V = V' :=
      (Ψ.image_eq_preimage_symm V).trans (Set.ext h2)
    have h3 := hΨ.symm
    rwa [h2 (V := (univ \ (X.link ∪ X.curve) : Set X.Y))
        (V' := (univ \ (X'.link ∪ X'.curve) : Set X'.Y)) fun y =>
        and_congr_right fun _ => not_congr (or_congr (hΨX' y).1 (hΨX' y).2),
      h2 (V := (X.curve \ X.link : Set X.Y)) (V' := (X'.curve \ X'.link : Set X'.Y)) fun y =>
        and_congr (hΨX' y).2 (not_congr (hΨX' y).1)] at h3
  have hΨD' (y) (hy : y ∉ D.symm.tori) : Ψ.symm (h' 1 y) = D.uncut y := by
    obtain ⟨x, hx⟩ := (h 1).toEquiv.surjective (D.uncut y)
    replace hx : h 1 x = D.uncut y := hx
    have hxt : x ∉ D.tori := fun h2 =>
      D.mapsTo_uncut hy (hx ▸ (hp 1 x (.inr (hDU h2))).symm ▸ h2)
    refine Ψ.symm_apply_eq.2 (Eq.trans ?_ (congrArg Ψ hx))
    exact (congrArg (h' 1) ((D.cut_uncut y hy).symm.trans (congrArg D.cut hx.symm))).trans
      ((hhh 1 x hxt).trans (hΨD x hxt).symm)
  -- the marked connections
  obtain ⟨α, A, s, hα, -⟩ := exists_isFramedBy (U := univ) (w := X.curve) (J := ∅)
    (W₀ := fun _ _ => 1) (𝒬 := ∅) (s₀ := fun _ _ => 1) E.convex_left ht hΨ.isUnitLift
    (fun y hy => hΨ.isOddAt y ⟨hy.1.1, hy.2⟩) (fun y hy => X.isCodimTwoAt_curve ⟨hy.1.1, hy.2⟩
      (compl_eq_univ_sdiff X.link ▸ X.isClosed_link.isOpen_compl.mem_nhds hy.2)) (by simp) (by simp)
  obtain ⟨β, A', s', hβ, -⟩ := exists_isFramedBy (U := univ) (w := X'.curve) (J := ∅)
    (W₀ := fun _ _ => 1) (𝒬 := ∅) (s₀ := fun _ _ => 1) E.convex_right ht' hΨ'.isUnitLift
    (fun y hy => hΨ'.isOddAt y ⟨hy.1.1, hy.2⟩) (fun y hy => X'.isCodimTwoAt_curve ⟨hy.1.1, hy.2⟩
      (compl_eq_univ_sdiff X'.link ▸ X'.isClosed_link.isOpen_compl.mem_nhds hy.2)) (by simp)
    (by simp)
  obtain ⟨m, hm, hmF, hmA⟩ := exists_isCovered_of_isChartFrame hα.isChartFrame hα.transition_eq
    a.metric a.bifold.isOriented E.convex_left α.isConnection
  obtain ⟨m', hm', hmF', hmA'⟩ := exists_isCovered_of_isChartFrame hβ.isChartFrame hβ.transition_eq
    b.metric b.bifold.isOriented E.convex_right β.isConnection
  have hE := E.isHalf hΨ hΨX hG ho ht (κ := fun x => d * σ x) hκ₀ hu (h := (h 1).toEquiv)
    (fun y hy => hp 1 y (.inr (hDU hy))) hΨD hN hjT hkT hl hr hj hk hα hβ hδ
  have hE' := E'.isHalf hΨ' hΨX' hG ho ht' (κ := fun x => d * σ x) hκ₀ hv (h := (h' 1).toEquiv)
    (fun y hy => hp' 1 y (.inr (hDU' hy))) hΨD' hN'
    (OpenPartialHomeomorph.refl_trans j' ▸ hT'.isPositive.cylinder_refl.trans hjT') hkT' hl' hr' hj'
    hk' hβ hα hδ
  have h2 (y : Bifold a.atlas) (hy : (y : X.Y) ∉ X.link) : m y = frameTurn A y :=
    hmA y ((lift_mem_regular_iff_notMem y).2 hy)
  have h3 (y : Bifold b.atlas) (hy : (y : X'.Y) ∉ X'.link) : m' y = frameTurn A' y :=
    hmA' y ((lift_mem_regular_iff_notMem y).2 hy)
  exact ⟨T₂, G, F, T', F', α, β, _, u, v, Ψ, m, m', h, h', j, j', hGo D.odd_feet, hGi, hκ, hκ', hκ₀,
    fun x => (hdε x).1.1, hu, hv,
    { isCrossing := hΨ.toIsCrossing
      isIdentification := hT'
      map_mul := hm
      map_mul' := hm'
      isCovered := hmF
      isCovered' := hmF'
      isHalf := hE.congr h2 h3
      isHalf' := hE'.congr h3 h2
      isIsotopy := ⟨hh, ⟨U, hU, hDU, hp⟩, h0, h1⟩
      isIsotopy' := ⟨hh', ⟨U', hU', hDU', hp'⟩, h0', h1'⟩
      apply_cut := hhh
      crossing_apply := hΨD
      isMoved := hjm
      isMoved' := hjm' }⟩

end TorusExcision

end FarTopology.Excision

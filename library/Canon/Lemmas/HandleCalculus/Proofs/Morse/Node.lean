/-
Nodes of Morse functions on four-manifolds and the moves between them.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The handle calculus of Morse functions on a four-manifold

A pseudo-gradient of a Morse function on a four-manifold without orbits from a zero of index at
least two to one of index at most one, and without orbits between two zeros of index two or from
a zero of higher index to one of index two, gives a *node*: a cut with the zeros of index at most
one below it, and in its level a system of tubes about the descending circles of the zeros of
index two, framed by the linear boxes there.  A node is the handlebody of index at most one with
the framed attaching link of the 2-handles; no ordering of critical values and no count of minima
enters.

The moves between nodes are: being carried along by flows, isotopy and reparametrisation of the
tubes in the level, the slide of one tube over another, and the births of pairs of indices one
and two and of indices two and three.

## Main definitions

* `HandleCalculus.Cerf.Node M`, `Node.low`, `Node.level`.
* `HandleCalculus.Cerf.IsFieldNode X φ N`: the node `N` is cut out by the field `X` with flow `φ`.
* `HandleCalculus.Cerf.IsNodeOf f N`: some pseudo-gradient of `f` cuts out `N`.
* `HandleCalculus.Cerf.Node.HasMorseLow N`: the cut separates as one of a Morse function.
* `HandleCalculus.Cerf.Node.IsKeptMove`: one move which keeps the number of tubes.
* `HandleCalculus.Cerf.Node.IsMove`: one move; nodes are compared by
  `Relation.EqvGen Node.IsMove`.
-/

noncomputable section

open Set Filter Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- The open unit disc filled by the plane along rays. -/
def squash (w : ℂ) : ℂ := (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w

/-- The height of the detour of a slide: `-3` for `3 ≤ |x|` and `3` for `|x| ≤ 2`. -/
def slideGraph (x : ℝ) : ℝ := -3 + 6 * Real.smoothTransition ((9 - x ^ 2) / 5)

/-- The region in which a slide takes place, a thickened square less a disc: the hole is where
the component which is slid over lies. -/
def slideDomain : Set (ℂ × ℝ) :=
  {p | 1 / 2 < ‖p.1‖ ∧ |p.1.re| < 8 ∧ |p.1.im| < 8 ∧ |p.2| < 1}

/-- The cylinder in which a split unknot is born. -/
def unknotDomain : Set (ℂ × ℝ) := {p | ‖p.1‖ < 4 ∧ |p.2| < 1}

/-- The point over the unit circle with the normal coordinates `w`, in the framing of the
plane. -/
def planarTube (s : ℝ) (w : ℂ) : ℂ × ℝ :=
  ((((1 + w.re / 8 : ℝ)) : ℂ) * (Circle.exp s : ℂ), w.im / 8)

/-- The function `q₀³/3 + q₀ - q₁² + q₂² + q₃²`, which has no critical point: the function into
which a pair of indices one and two is born. -/
def birthFlat (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  q 0 ^ 3 / 3 + q 0 + (-q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)

/-- The cut-off of a birth: `1` on the ball of radius `32`, `0` off that of radius `46`. -/
def birthCutoff (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.smoothTransition (2 - ‖q‖ ^ 2 / 1024)

/-- The function with a pair of indices one and two: `q₀³/3 - q₀ - q₁² + q₂² + q₃²` on the ball
of radius `32`, and `birthFlat` off that of radius `46`. -/
def birthHeight (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  birthFlat q - 2 * birthCutoff q * q 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- Disjoint tubes about circles in the set `S` of a four-manifold: smooth, of period `2π` in the
first variable, otherwise injective, and immersed. -/
structure IsTubeSystem {m : ℕ} (S : Set M) (T : Fin m → ℝ × ℂ → M) : Prop where
  /-- The tubes are smooth. -/
  contMDiff : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (T i)
  /-- The period is `2π`. -/
  periodic : ∀ i t w, T i (t + 2 * Real.pi, w) = T i (t, w)
  /-- The differentials are injective. -/
  mfderiv_injective : ∀ i p,
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) p)
  /-- Only a period separates points with one image. -/
  injective : ∀ i j s t w w', T i (s, w) = T j (t, w') →
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)
  /-- The tubes lie in the set. -/
  mem : ∀ i p, T i p ∈ S

/-- A cut of a four-manifold with tubes in its level. -/
structure Node (M : Type*) where
  /-- The cut, whose negative side is the part of index at most one. -/
  cut : M → ℝ
  /-- The number of tubes, the 2-handles. -/
  count : ℕ
  /-- The framed attaching tubes. -/
  tube : Fin count → ℝ × ℂ → M

/-- The lower side of a node. -/
def Node.low (N : Node M) : Set M := {x | N.cut x < 0}

/-- The level of a node. -/
def Node.level (N : Node M) : Set M := {x | N.cut x = 0}

/-- The closed tubes of the radius one of a node. -/
def Node.closedTube (N : Node M) (i : Fin N.count) : Set M :=
  N.tube i '' (univ ×ˢ closedBall (0 : ℂ) 1)

/-- A node whose cut is smooth with regular level and whose tubes lie disjointly in the level. -/
structure Node.IsRegular (N : Node M) : Prop where
  /-- The cut is smooth. -/
  contMDiff_cut : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ N.cut
  /-- Zero is a regular value of the cut. -/
  mfderiv_ne_zero : ∀ x, N.cut x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut x ≠ 0
  /-- The tubes are disjoint tubes in the level. -/
  isTubeSystem : IsTubeSystem N.level N.tube

/-- The node `N` is cut out by the field `X` with the flow `φ`: the cut separates the zeros of
index at most one from the others, no orbit joins two zeros of index two or runs from one of
higher index to one of index two, and the tubes are the crossings with the level of the sides of
disjoint linear boxes at the zeros of index two. -/
structure IsFieldNode (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (N : Node M) :
    Prop where
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M)
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ X
  /-- The zeros are linear. -/
  isLinearZero : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i
  /-- The cut is crossed upwards. -/
  isFlowCut : IsFlowCut X N.cut
  /-- Exactly the zeros of index at most one lie below. -/
  neg_iff : ∀ p i, IsLinearZero X p i → (N.cut p < 0 ↔ i ≤ 1)
  /-- No orbit comes from a zero of index at least two and ends at one of index two. -/
  noConnection : ∀ x p q i, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q 2 →
    Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q
  /-- The tubes are disjoint tubes in the level. -/
  isTubeSystem : IsTubeSystem N.level N.tube
  /-- Linear boxes at the zeros of index two whose sides cross the level in the tubes. -/
  exists_boxes : ∃ c : Fin N.count → ℂ × ℂ → M,
    (∀ i, IsFlowBox φ (c i)) ∧
    (Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)) ∧
    (∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p) ∧
    ∀ i s w, ∃ t, φ t (c i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w)

/-- The node `N` belongs to the function `f`: some pseudo-gradient of `f` cuts it out. -/
def IsNodeOf (f : M → ℝ) (N : Node M) : Prop :=
  ∃ X φ, IsPseudoGradient f X ∧ IsFieldNode X φ N

/-- The map is isotopic to the identity: it is the end of the flow of a field depending on
time. -/
abbrev IsFlowMap (ψ : M → M) : Prop :=
  Canon.IsIsotopicToIdIn (𝓡 4) univ ψ

/-- The time-one map of a flow on a compact manifold after a flow map is a flow map. -/
theorem IsFlowMap.step [CompactSpace M] {ψ : M → M} {φ : ℝ → M → M}
    {Y : M → EuclideanSpace ℝ (Fin 4)} (h : IsFlowMap ψ) (hφ : IsFlowOf φ Y) :
    IsFlowMap (φ 1 ∘ ψ) := by
  let Φ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M := fun t =>
    { toFun := φ t
      invFun := φ (-t)
      left_inv := fun x => by rw [← hφ.map_add, neg_add_cancel, hφ.map_zero]
      right_inv := fun x => by rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]
      contMDiff_toFun := hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id) }
  exact Canon.IsIsotopicToIdIn.comp ⟨Φ, hφ.contMDiff,
    hφ.contMDiff.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    hφ.map_zero, rfl, univ, isCompact_univ, Subset.rfl, fun t x hx => absurd (mem_univ x) hx⟩ h

/-- A flow of a field with compact support ends in a flow map. -/
theorem IsFlowMap.of_eq_zero [T2Space M] {Y : M → EuclideanSpace ℝ (Fin 4)}
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    {ψ : ℝ → M → M} (hψ : IsFlowOf ψ Y) {K : Set M} (hK : IsCompact K)
    (hY0 : ∀ x ∉ K, Y x = 0) : IsFlowMap (ψ 1) :=
  let Φ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M := fun t =>
    { toFun := ψ t
      invFun := ψ (-t)
      left_inv := fun x => by rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
      right_inv := fun x => by rw [← hψ.map_add, add_neg_cancel, hψ.map_zero]
      contMDiff_toFun := hψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id) }
  ⟨Φ, hψ.contMDiff,
    hψ.contMDiff.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    hψ.map_zero, rfl, K, hK, subset_univ K,
    fun t x hx => hψ.eq_self_of_field_eq_zero hY (hY0 x hx) t⟩

namespace Node

variable (N N' : Node M)

/-- A composite of flows carries one node to the other, the tubes renumbered. -/
def IsAmbient : Prop :=
  ∃ (ψ : M → M) (e : Fin N.count ≃ Fin N'.count), IsFlowMap ψ ∧ ψ '' N.low = N'.low ∧
    ψ '' N.level = N'.level ∧ ∀ i p, N'.tube (e i) p = ψ (N.tube i p)

/-- The tubes are isotopic as tubes in the one level of the two nodes. -/
def IsTubeIsotopy : Prop :=
  N'.low = N.low ∧ N'.level = N.level ∧
    ∃ (e : Fin N.count ≃ Fin N'.count) (H : ℝ → Fin N.count → ℝ × ℂ → M),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
        fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
      (∀ u, IsTubeSystem N.level (H u)) ∧ H 0 = N.tube ∧ ∀ i, H 1 i = N'.tube (e i)

/-- The tubes differ by rotations and reflections of the circles and by reflections of the
normal coordinate which fix the framing direction. -/
def IsReparam : Prop :=
  N'.low = N.low ∧ N'.level = N.level ∧
    ∃ e : Fin N.count ≃ Fin N'.count, ∀ i, ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧
      (σ = id ∨ σ = starRingEnd ℂ) ∧ ∀ s w, N'.tube (e i) (s, w) = N.tube i (a + ε * s, σ w)

/-- The tube `i` is slid over the tube `j` along `Φ`.  The embedded thickened square less a disc
in the level has the tube `j` about its hole, framed by the plane, and meets the tube `i` in the
part over the straight segment `y = -3`, with `x = 16 s`; in the new node this part runs over the
graph of `slideGraph`, on the other side of the hole, and everything else is kept. -/
def IsSlideAlong (e : Fin N.count ≃ Fin N'.count) (i j : Fin N.count) (Φ : ℂ × ℝ → M) : Prop :=
  i ≠ j ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ slideDomain ∧ InjOn Φ slideDomain ∧
    (∀ p ∈ slideDomain, Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p)) ∧
    MapsTo Φ slideDomain N.level ∧
    (∀ k, k ≠ i → k ≠ j → Disjoint (Φ '' slideDomain) (N.closedTube k)) ∧
    (∀ k, k ≠ i → N'.tube (e k) = N.tube k) ∧
    (∀ s w, ‖w‖ ≤ 1 → N.tube j (s, w) = Φ (planarTube s w)) ∧
    (∀ s w, ‖w‖ ≤ 1 → N.tube i (s, w) ∈ Φ '' slideDomain →
      ∃ (x : ℝ) (k : ℤ), |x| < 8 ∧ s = x / 16 + k * (2 * Real.pi)) ∧
    (∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 →
      N.tube i (x / 16, w) = Φ (⟨x, -3 + w.re / 8⟩, w.im / 8) ∧
      N'.tube (e i) (x / 16, w) = Φ (⟨x, slideGraph x + w.re / 8⟩, w.im / 8)) ∧
    ∀ s w, ‖w‖ ≤ 1 → (∀ k : ℤ, 4 / 16 ≤ |s - k * (2 * Real.pi)|) →
      N'.tube (e i) (s, w) = N.tube i (s, w)

/-- One tube is slid over another. -/
def IsSlide : Prop :=
  N'.low = N.low ∧ N'.level = N.level ∧ ∃ e i j Φ, N.IsSlideAlong N' e i j Φ

/-- A pair of indices two and three is born: a new tube, split from the others in a ball of the
level, is an unknot framed by the plane. -/
def IsBirthTwoThree : Prop :=
  N'.low = N.low ∧ N'.level = N.level ∧
    ∃ (e : Fin N.count ⊕ Unit ≃ Fin N'.count) (Φ : ℂ × ℝ → M),
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain ∧ InjOn Φ unknotDomain ∧
      (∀ p ∈ unknotDomain, Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p)) ∧
      MapsTo Φ unknotDomain N.level ∧
      (∀ k, Disjoint (Φ '' unknotDomain) (N.closedTube k)) ∧
      (∀ k, N'.tube (e (.inl k)) = N.tube k) ∧
      ∀ s w, ‖w‖ ≤ 1 → N'.tube (e (.inr ())) (s, w) = Φ (planarTube s w)

/-- A pair of indices one and two is born: in a chart away from the tubes the cut changes from
`birthFlat` to `birthHeight`, which adds a 1-handle to the lower side, and the new tube is the
one about the oval `q₁² = q₀³/3 - q₀` of the plane `q₂ = q₃ = 0`, framed by that plane. -/
def IsBirthOneTwo : Prop :=
  ∃ (e : Fin N.count ⊕ Unit ≃ Fin N'.count)
    (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (a : ℝ),
    0 < a ∧ ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ closedBall 0 128 ⊆ ψ.target ∧
    (∀ x ∈ ψ.source, N.cut x = a * birthFlat (ψ x) ∧ N'.cut x = a * birthHeight (ψ x)) ∧
    (∀ x ∉ ψ.source, N'.cut x = N.cut x) ∧
    (∀ k, Disjoint ψ.source (N.closedTube k)) ∧
    (∀ k, N'.tube (e (.inl k)) = N.tube k) ∧
    ∀ s w, ‖w‖ ≤ 1 → N'.tube (e (.inr ())) (s, w) ∈ ψ.source ∧
      ‖ψ (N'.tube (e (.inr ())) (s, w))‖ < 4 ∧
      ψ (N'.tube (e (.inr ())) (s, w)) 0 < 1 / 2 ∧
      ψ (N'.tube (e (.inr ())) (s, w)) 2 = w.re / 8 ∧
      ψ (N'.tube (e (.inr ())) (s, w)) 3 = w.im / 8

/-- The lower side and the level are those of a node of a Morse function. -/
def HasMorseLow : Prop :=
  ∃ (f : M → ℝ) (N₀ : Node M), IsMorseFunction (𝓡 4) f ∧ IsNodeOf f N₀ ∧ N₀.low = N.low ∧
    N₀.level = N.level

/-- One move between regular nodes.  Pairs of indices one and two are born only where the node
has the lower side and the level of a node of a Morse function. -/
def IsMove : Prop :=
  N.IsRegular ∧ N'.IsRegular ∧
  (N.IsAmbient N' ∨ N.IsTubeIsotopy N' ∨ N.IsReparam N' ∨ N.IsSlide N' ∨
    (N.HasMorseLow ∧ N.IsBirthOneTwo N') ∨ N.IsBirthTwoThree N')

/-- One move between regular nodes other than a birth. -/
def IsKeptMove : Prop :=
  N.IsRegular ∧ N'.IsRegular ∧
  (N.IsAmbient N' ∨ N.IsTubeIsotopy N' ∨ N.IsReparam N' ∨ N.IsSlide N')

variable {N N'}

/-- A move which is no birth is a move. -/
theorem IsKeptMove.isMove (h : N.IsKeptMove N') : N.IsMove N' :=
  ⟨h.1, h.2.1, h.2.2.imp_right fun h => h.imp_right fun h => h.imp_right Or.inl⟩

/-- Nodes joined by moves which are no births are joined by moves. -/
theorem eqvGen_isMove_of_isKeptMove (h : Relation.EqvGen Node.IsKeptMove N N') :
    Relation.EqvGen Node.IsMove N N' :=
  h.mono fun _ _ => IsKeptMove.isMove

end Node

end HandleCalculus.Cerf

end

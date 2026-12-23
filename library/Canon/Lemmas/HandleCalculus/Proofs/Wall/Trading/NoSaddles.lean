/-
Trading the saddles of index one of simply connected four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.Related
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.RingExchange
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.Undotted
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Small
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseExistence

/-!
# Simply connected manifolds after trading saddles of index one

Each saddle of index one is removed by a surgery on a circle.  As the manifold is simply connected
the surgery is a sum with `S² × S²` or with two projective planes of opposite orientations.  So a
stabilisation is related by planes to a manifold presented by a framed link without dots.

## Main results

* `HandleCalculus.Wall.exists_isHandleOrder_of_morse`: a handle order from a Morse function.
* `HandleCalculus.Wall.IsPlanesRelated.stabilisation`: stabilising related manifolds.
* `HandleCalculus.Wall.exists_presents_of_isHandleOrder`: no saddles of index one, no dots.
* `HandleCalculus.Wall.exists_noSaddles`: trading.
-/

open Set Filter Function
open Canon (IsHandleOrder IsLinearZero IsCriticalPoint IsMorseFunction HasMorseIndex)
open BordismB (IsSphereProductSum IsStabilisation IsInteriorSum)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A Morse function on a connected closed four-manifold gives a handle order each of whose
saddles of index one is a critical point of index one of the function. -/
theorem exists_isHandleOrder_of_morse {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {g : M → ℝ}
    (hg : IsMorseFunction (𝓡 4) g) (hinj : InjOn g {p | IsCriticalPoint (𝓡 4) g p})
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i, HasMorseIndex 4 g p i) :
    ∃ (f : M → ℝ) (X : M → E4) (φ : ℝ → M → M) (a b : ℝ), IsHandleOrder f X φ a b ∧
      ∀ p, IsLinearZero X p 1 → IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p 1 := by
  obtain ⟨g₁, hg₁, hinj₁, hk₁, hmin⟩ := Canon.exists_morse_one_minimum hg hinj hidx
  have hidx₁ : ∀ p, IsCriticalPoint (𝓡 4) g₁ p →
      ∃ i, HasMorseIndex 4 g p i ∧ HasMorseIndex 4 g₁ p i := fun p hp =>
    let ⟨i, hi⟩ := hidx p (hk₁ p hp).1
    ⟨i, hi, (hk₁ p hp).2 i hi⟩
  have hneg : ∀ {u : M → ℝ} {p}, IsCriticalPoint (𝓡 4) (fun z => -u z) p →
      IsCriticalPoint (𝓡 4) u p := fun h => Canon.isCriticalPoint_neg_iff.1 h
  obtain ⟨g₂, hg₂, hinj₂, hk₂, hmax⟩ := Canon.exists_morse_one_minimum hg₁.neg
    (fun u hu v hv e => hinj₁ (hneg hu) (hneg hv) (neg_injective e))
    (fun p hp => let ⟨i, _, hi⟩ := hidx₁ p (hneg hp); ⟨4 - i, hi.neg⟩)
  have hidx₂ : ∀ p, IsCriticalPoint (𝓡 4) g₂ p → ∃ i, HasMorseIndex 4 g p i ∧
      HasMorseIndex 4 g₁ p i ∧ HasMorseIndex 4 (fun z => -g₂ z) p i := fun p hp => by
    obtain ⟨i, hi, hi₁⟩ := hidx₁ p (hneg (hk₂ p hp).1)
    have h₂ := ((hk₂ p hp).2 _ hi₁.neg).neg
    rw [Nat.sub_sub_self hi.1] at h₂
    exact ⟨i, hi, hi₁, h₂⟩
  obtain ⟨f, hf, hinjf, hc, hif, a, b, hab, hord⟩ := Canon.exists_morse_ordered hg₂.neg
    (fun u hu v hv e => hinj₂ (hneg hu) (hneg hv) (neg_injective e))
    (fun p hp => let ⟨i, _, _, hi⟩ := hidx₂ p (hneg hp); ⟨i, hi⟩)
  obtain ⟨X₀, hX₀⟩ := Canon.exists_isGradientLike_of_forall_isMorseChart hf fun p hp =>
    let ⟨i, _, _, hi⟩ := hidx₂ p (hneg ((hc p).1 hp))
    ⟨i, (hif p i ((hc p).1 hp) hi).2⟩
  obtain ⟨X, φ, hX, hφ, -, -, hlow, hhigh⟩ :=
    hX₀.exists_branches_to_ends (n := 3) hf (by norm_num) isClosed_empty fun _ hx => hx.elim
  -- a zero of the field has the indices of the functions
  have hzero : ∀ {p i}, IsLinearZero X p i → IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p i ∧
      IsCriticalPoint (𝓡 4) g₂ p ∧ HasMorseIndex 4 g p i ∧ HasMorseIndex 4 g₁ p i ∧
      HasMorseIndex 4 (fun z => -g₂ z) p i := fun {p i} h => by
    have hp := hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero
    have hp₂ := hneg ((hc p).1 hp)
    obtain ⟨j, h₀, h₁, h₂⟩ := hidx₂ p hp₂
    obtain rfl := ((hX.hasMorseIndex_iff hp).2 h).unique (hif p j ((hc p).1 hp) h₂)
    exact ⟨hp, hif p i ((hc p).1 hp) h₂, hp₂, h₀, h₁, h₂⟩
  refine ⟨f, X, φ, a, b, ⟨hf, hX, hφ, hab, hinjf,
    fun p i h hi => (hord p i (hzero h).1 (hzero h).2.1).1 hi,
    fun p h => (hord p 2 (hzero h).1 (hzero h).2.1).2.1 rfl,
    fun p i h hi => (hord p i (hzero h).1 (hzero h).2.1).2.2 hi, ?_, ?_, hlow, hhigh⟩,
    fun p h => ⟨(hk₁ p (hneg (hk₂ p (hzero h).2.2.1).1)).1, (hzero h).2.2.2.1⟩⟩
  · obtain ⟨x, p, hp, -⟩ := (hX.dense_setOf_tendsto_atBot_zero hf hφ).nonempty
    refine ⟨p, hp, fun p' hp' => hmin ?_ ?_⟩
    exacts [⟨hneg (hk₂ p' (hzero hp').2.2.1).1, (hzero hp').2.2.2.2.1⟩,
      ⟨hneg (hk₂ p (hzero hp).2.2.1).1, (hzero hp).2.2.2.2.1⟩]
  · obtain ⟨x, p, hp, -⟩ := (hX.neg.dense_setOf_tendsto_atBot_zero hf.neg hφ.reverse).nonempty
    have hp4 : IsLinearZero X p 4 := by simpa using hp.neg
    refine ⟨p, hp4, fun p' hp' => hmax ?_ ?_⟩
    exacts [⟨(hzero hp').2.2.1, by simpa using (hzero hp').2.2.2.2.2.neg⟩,
      ⟨(hzero hp4).2.2.1, by simpa using (hzero hp4).2.2.2.2.2.neg⟩]

variable {X Y X' Y' Z : ClosedFour}

/-- A closed manifold with a handle order without saddles of index one is presented by a diagram
without dots. -/
theorem exists_presents_of_isHandleOrder
    {f : Manifold.OverEuclidean 4 Z.carrier → ℝ} {V : Manifold.OverEuclidean 4 Z.carrier → E4}
    {φ : ℝ → Manifold.OverEuclidean 4 Z.carrier → Manifold.OverEuclidean 4 Z.carrier} {a b : ℝ}
    (h : IsHandleOrder f V φ a b) (h1 : ∀ q, ¬ IsLinearZero V q 1) :
    ∃ D : KirbyDiagram, D.dotted = ∅ ∧ D.Presents Z.carrier Z.orientation := by
  obtain ⟨n, L, hL⟩ := exists_isDottedPresentation_empty h h1
    (Manifold.OverEuclidean.orientation 4 Z.orientation)
  refine ⟨KirbyDiagram.ofUndotted L, rfl, presents_of_diffeomorphic
    (KirbyDiagram.presents_of_isDottedPresentation (D := KirbyDiagram.ofUndotted L) hL)
    ⟨(Manifold.OverEuclidean.diffeomorph 4 Z.carrier ∞).symm, ?_⟩⟩
  exact Manifold.ModelChange.preserves_equiv_symm _ _ Z.orientation

/-- Equal stabilisations of manifolds related by planes are related by planes. -/
theorem IsPlanesRelated.stabilisation [ConnectedSpace X.carrier] [ConnectedSpace Y.carrier]
    {n : ℕ} (h : IsPlanesRelated X Y) (hX : IsStabilisation n X X')
    (hY : IsStabilisation n Y Y') : IsPlanesRelated X' Y' := by
  obtain ⟨p, q, p', q', V, hV, hV'⟩ := h
  have := hV.connectedSpace
  obtain ⟨x, hx⟩ := exists_isInteriorPoint V
  obtain ⟨V₁, hV₁, -⟩ := exists_stabilisation hx n
  exact ⟨p, q, p', q', V₁, hV.stabilisation hX hV₁, hV'.stabilisation hY hV₁⟩

/-- **Surgery types**: every circle tube of a simply connected manifold has, thinned, an exchange
with a simply connected stabilisation or with a simply connected sum with two opposite planes. -/
theorem IsCircleTube.exists_exchange_related [SimplyConnectedSpace Z.carrier]
    {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T) :
    ∃ (r : ℝ) (M : ClosedFour) (F : SphereModel → M.carrier) (k : Z.carrier → M.carrier),
      0 < r ∧ SimplyConnectedSpace M.carrier ∧ IsExchange Z M (thinCircle r T) F k ∧
      (IsStabilisation 1 Z M ∨ IsPlanesRelated Z M) := by
  obtain ⟨B, Q, Q₂, hQ, hB⟩ := exists_planesPairModel
  obtain ⟨r, M, F, k, hr, hs, e⟩ := hT.exists_exchange_of_model hQ
  rcases hs with hs | hs
  · have hst : IsStabilisation 1 Z M := ⟨Z, BordismB.Equiv.refl Z, hs⟩
    exact ⟨r, M, F, k, hr, simplyConnectedSpace_stabilisation hst, e, Or.inl hst⟩
  · exact ⟨r, M, F, k, hr, (hB hs).simplyConnectedSpace, e,
      Or.inr ⟨1, 1, 0, 0, M, hB hs, isPlanesSum_zero (BordismB.Equiv.refl M)⟩⟩

/-- **Trading**: some stabilisation of a simply connected four-manifold is related by planes to
a manifold that a framed link without dots presents. -/
theorem exists_noSaddles (X : ClosedFour) [SimplyConnectedSpace X.carrier] :
    ∃ (a : ℕ) (X₁ Z : ClosedFour) (D : KirbyDiagram), IsStabilisation a X X₁ ∧
      IsPlanesRelated X₁ Z ∧ ConnectedSpace Z.carrier ∧ D.dotted = ∅ ∧
      D.Presents Z.carrier Z.orientation := by
  suffices key : ∀ (n : ℕ) (Z : ClosedFour) [SimplyConnectedSpace Z.carrier]
      (g : Manifold.OverEuclidean 4 Z.carrier → ℝ), IsMorseFunction (𝓡 4) g →
      InjOn g {p | IsCriticalPoint (𝓡 4) g p} →
      (∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i, HasMorseIndex 4 g p i) →
      {p | IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p 1}.ncard ≤ n →
      ∃ (a : ℕ) (Z₁ Y : ClosedFour) (D : KirbyDiagram), IsStabilisation a Z Z₁ ∧
        IsPlanesRelated Z₁ Y ∧ ConnectedSpace Y.carrier ∧ D.dotted = ∅ ∧
        D.Presents Y.carrier Y.orientation by
    obtain ⟨g, hg, hinj, hidx⟩ :=
      Canon.exists_morse_injOn_hasMorseIndex (Manifold.OverEuclidean 4 X.carrier)
    exact key _ X g hg hinj hidx le_rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro Z _ g hg hinj hidx hn
  obtain ⟨f, V, φ, a, b, h, hsub⟩ := exists_isHandleOrder_of_morse hg hinj hidx
  by_cases h1 : ∀ q, ¬ IsLinearZero V q 1
  · obtain ⟨D, hd, hD⟩ := exists_presents_of_isHandleOrder h h1
    exact ⟨0, Z, Z, D, BordismB.Equiv.refl Z, .of_equiv (BordismB.Equiv.refl Z), inferInstance,
      hd, hD⟩
  obtain ⟨q, hq⟩ := not_forall_not.1 h1
  obtain ⟨T, hT, hM⟩ := exists_ringExchange h hq
  obtain ⟨r, M, F, k, hr, _, e, htype⟩ := hT.exists_exchange_related
  obtain ⟨g', hg', hinj', hidx', hlt⟩ := hM r hr M F k e
  have hle : {p | IsLinearZero V p 1}.ncard ≤ n :=
    (ncard_le_ncard hsub (hg.finite_setOf_isCriticalPoint.subset fun p hp => hp.1)).trans hn
  obtain ⟨c, M₁, Y, D, hM₁, hY, hYc, hd, hD⟩ :=
    ih _ (hlt.trans_le hle) M g' hg' hinj' hidx' le_rfl
  rcases htype with hst | hpl
  · exact ⟨1 + c, M₁, Y, D, stabilisation_add hst hM₁, hY, hYc, hd, hD⟩
  obtain ⟨x, hx⟩ := exists_isInteriorPoint Z
  obtain ⟨Z₁, hZ₁, -⟩ := exists_stabilisation hx c
  have := simplyConnectedSpace_stabilisation hM₁
  have := simplyConnectedSpace_stabilisation hZ₁
  exact ⟨c, Z₁, Y, D, hZ₁, (hpl.stabilisation hZ₁ hM₁).trans hY inferInstance hYc, hYc, hd, hD⟩

end HandleCalculus.Wall

end

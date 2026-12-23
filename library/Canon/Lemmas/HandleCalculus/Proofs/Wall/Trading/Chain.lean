/-
Chains of surgeries on circles to a simply connected manifold which is not even.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.PresentationGroup
import Canon.Lemmas.HandleCalculus.CircleSurgery
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.NoSaddles
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Surgery

/-!
# Surgeries on circles up to simple connectivity

A handle order without saddles of index one shows that a closed four-manifold is simply
connected, and each surgery along a ring removes such a saddle.  So finitely many surgeries on
circles make every connected closed four-manifold simply connected.  One more surgery on a small
twisted circle adds two projective planes and makes the form odd, and further ones on small
circles add copies of `S² × S²`.

## Main results

* `HandleCalculus.Wall.simplyConnectedSpace_of_isHandleOrder`: no saddles of index one.
* `HandleCalculus.Wall.IsExchange.isCircleSurgery`: an exchange is a surgery on a circle.
* `HandleCalculus.Wall.exists_surgeries_simplyConnectedSpace`: killing the fundamental group.
* `HandleCalculus.Wall.exists_surgeries_simplyConnected`: odd ends of every large length.
-/

open Set Function
open Canon (IsHandleOrder IsLinearZero IsCriticalPoint IsMorseFunction HasMorseIndex)
open BordismB (IsSphereProductSum IsInteriorSum)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {X Z M : ClosedFour}

/-- A connected closed four-manifold with a handle order without saddles of index one is simply
connected. -/
theorem simplyConnectedSpace_of_isHandleOrder [ConnectedSpace Z.carrier]
    {f : Manifold.OverEuclidean 4 Z.carrier → ℝ} {V : Manifold.OverEuclidean 4 Z.carrier → E4}
    {φ : ℝ → Manifold.OverEuclidean 4 Z.carrier → Manifold.OverEuclidean 4 Z.carrier} {a b : ℝ}
    (h : IsHandleOrder f V φ a b) (h1 : ∀ q, ¬ IsLinearZero V q 1) :
    SimplyConnectedSpace Z.carrier := by
  obtain ⟨n, L, hL⟩ := exists_isDottedPresentation_empty h h1
    (Manifold.OverEuclidean.orientation 4 Z.orientation)
  obtain ⟨T, c, ε, hS, -, -, hcount⟩ := hL.exists_natCard_hom
    (ModelWithCorners.Boundaryless.boundary_eq_empty) (finrank_euclideanSpace_fin)
  let S : Set ℂ := c '' (∅ : Set (Fin n))
  have hball : Kirby.hollowBall S ε = Metric.closedBall 0 1 := by
    ext p
    simp [S, Kirby.hollowBall]
  have : ContractibleSpace (Kirby.hollowBall S ε) :=
    hball ▸ (convex_closedBall (0 : E4) 1).contractibleSpace
      (Metric.nonempty_closedBall.2 zero_le_one)
  have := hS.pathConnectedSpace_hollowBall
  obtain ⟨b₀⟩ := PathConnectedSpace.nonempty (X := Kirby.hollowBall S ε)
  let one : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  let γ : Fin n → C(Circle, Kirby.hollowBall S ε) := fun i =>
    ⟨fun a => ⟨Kirby.attachingMap T i (a, one), Kirby.attachingMap_mem_hollowBall T
      (fun j hj => absurd hj (notMem_empty j)) (notMem_empty i) _⟩,
      (continuous_subtype_val.comp ((Kirby.continuous_attachingMap T i).comp
        (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  have hγ : ∀ i ∉ (∅ : Set (Fin n)), ∀ θ : ℝ, (γ i (Circle.exp θ) : E4) = T i (θ, 1) :=
    fun i _ θ => congrArg Subtype.val ((Kirby.attachingMap_exp T i θ one).trans (by simp [one]))
  have key : ∀ (x : Manifold.OverEuclidean 4 Z.carrier)
      (u : FundamentalGroup (Manifold.OverEuclidean 4 Z.carrier) x), u = 1 := fun x u => by
    have hn := hcount γ hγ (FundamentalGroup (Manifold.OverEuclidean 4 Z.carrier) x) b₀ x
    have hs : ∀ v : FundamentalGroup (Kirby.hollowBall S ε) b₀, v = 1 := fun v =>
      Subsingleton.elim v 1
    rw [Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => Subtype.ext (MonoidHom.ext fun v => by
        rw [hs v, map_one, map_one])⟩, ⟨⟨1, fun i _ g _ => rfl⟩⟩⟩] at hn
    exact DFunLike.congr_fun ((Nat.card_eq_one_iff_unique.1 hn).1.elim (MonoidHom.id _) 1) u
  have : ConnectedSpace (Manifold.OverEuclidean 4 Z.carrier) :=
    inferInstanceAs (ConnectedSpace Z.carrier)
  have : LocallyPathConnectedSpace (Manifold.OverEuclidean 4 Z.carrier) :=
    ChartedSpace.locallyPathConnectedSpace E4 _
  have : PathConnectedSpace (Manifold.OverEuclidean 4 Z.carrier) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hM : SimplyConnectedSpace (Manifold.OverEuclidean 4 Z.carrier) :=
    simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x δ =>
      Quotient.exact ((key x ⟦δ⟧).trans (key x ⟦Path.refl x⟧).symm)⟩
  exact hM

/-- An exchange is a surgery on a circle. -/
theorem IsExchange.isCircleSurgery {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
    {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h) :
        BordismB.HandleCalculus.IsCircleSurgery Z M :=
  ⟨T, F, h, ⟨e.circleTube.isLocalDiffeomorph, e.circleTube.injective, e.circleTube.preserves⟩,
    ⟨e.sphereTube.isLocalDiffeomorph, e.sphereTube.injective, e.sphereTube.preserves⟩,
    fun z hz => ⟨e.isLocalDiffeomorphAt z hz, e.preservesAt z hz⟩, e.injOn, e.image_eq,
    e.map_tube, fun x => x.elim, fun x => x.elim⟩

/-- A simply connected manifold has a surgery that keeps it simply connected and makes its form
odd. -/
private theorem exists_oddSurgery [SimplyConnectedSpace X.carrier] :
    ∃ Y : ClosedFour, BordismB.HandleCalculus.IsCircleSurgery X Y ∧ SimplyConnectedSpace Y.carrier ∧
      ¬ HasEvenForm Y := by
  obtain ⟨B, Q, Q₂, hQ, hB⟩ := exists_planesPairModel
  obtain ⟨x, hx⟩ := exists_isInteriorPoint X
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum X hx
  obtain ⟨T, F, h, W', F', h', -, hW', e'⟩ := exists_smallTube hW hQ
  exact ⟨W', e'.isCircleSurgery, (hB hW').simplyConnectedSpace,
    IsPlanesSum.not_hasEvenForm (p := 0) (hB hW')⟩

/-- An odd simply connected manifold has odd simply connected surgeries of every length. -/
private theorem exists_padding :
    ∀ (n : ℕ) {X : ClosedFour} [SimplyConnectedSpace X.carrier], ¬ HasEvenForm X →
      ∃ Y : ClosedFour, BordismB.HandleCalculus.IsSurgeries n X Y ∧ SimplyConnectedSpace Y.carrier ∧
        ¬ HasEvenForm Y
  | 0, X, hc, hodd => ⟨X, BordismB.Equiv.refl X, hc, hodd⟩
  | n + 1, X, _, hodd => by
    obtain ⟨x, hx⟩ := exists_isInteriorPoint X
    obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum X hx
    have := simplyConnectedSpace_sphereProductSum hW
    obtain ⟨T, F, h, e⟩ := exists_exchange_of_sphereProductSum hW
    have hW' : ¬ HasEvenForm W := by
      obtain ⟨S, ψ, -, hs⟩ := hW
      have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
      have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SimplyConnectedSpace.prod
      have : SimplyConnectedSpace S.carrier :=
        ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
      exact not_hasEvenForm_of_sum hs (Or.inl hodd)
    obtain ⟨Y, hY, hYc, hYo⟩ := exists_padding n hW'
    exact ⟨Y, ⟨W, e.isCircleSurgery, hY⟩, hYc, hYo⟩

/-- **Surgeries kill the fundamental group**: some number of surgeries on circles makes a
connected closed four-manifold simply connected. -/
theorem exists_surgeries_simplyConnectedSpace (X : ClosedFour) [ConnectedSpace X.carrier] :
    ∃ (r : ℕ) (Y : ClosedFour), BordismB.HandleCalculus.IsSurgeries r X Y ∧
      SimplyConnectedSpace Y.carrier := by
  suffices key : ∀ (n : ℕ) (Z : ClosedFour) [ConnectedSpace Z.carrier]
      (g : Manifold.OverEuclidean 4 Z.carrier → ℝ), IsMorseFunction (𝓡 4) g →
      InjOn g {p | IsCriticalPoint (𝓡 4) g p} →
      (∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i, HasMorseIndex 4 g p i) →
      {p | IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p 1}.ncard ≤ n →
      ∃ (r : ℕ) (Y : ClosedFour), BordismB.HandleCalculus.IsSurgeries r Z Y ∧
        SimplyConnectedSpace Y.carrier by
    obtain ⟨g, hg, hinj, hidx⟩ :=
      Canon.exists_morse_injOn_hasMorseIndex (Manifold.OverEuclidean 4 X.carrier)
    exact key _ X g hg hinj hidx le_rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro Z _ g hg hinj hidx hn
  obtain ⟨f, V, φ, a, b, h, hsub⟩ := exists_isHandleOrder_of_morse hg hinj hidx
  by_cases h1 : ∀ q, ¬ IsLinearZero V q 1
  · exact ⟨0, Z, BordismB.Equiv.refl Z, simplyConnectedSpace_of_isHandleOrder h h1⟩
  obtain ⟨q, hq⟩ := not_forall_not.1 h1
  obtain ⟨T, hT, hM⟩ := exists_ringExchange h hq
  obtain ⟨M, F, k, e⟩ := (hT.thin one_pos).exists_surgery
  obtain ⟨g', hg', hinj', hidx', hlt⟩ := hM 1 one_pos M F k e
  have hle : {p | IsLinearZero V p 1}.ncard ≤ n :=
    (ncard_le_ncard hsub (hg.finite_setOf_isCriticalPoint.subset fun p hp => hp.1)).trans hn
  have := e.isCircleSurgery.connectedSpace
  obtain ⟨r, Y, hY, hYc⟩ := ih _ (hlt.trans_le hle) M g' hg' hinj' hidx' le_rfl
  exact ⟨r + 1, Y, ⟨M, e.isCircleSurgery, hY⟩, hYc⟩

/-- **Odd simply connected surgeries of every large length.** -/
theorem exists_surgeries_simplyConnected (X : ClosedFour) [ConnectedSpace X.carrier] :
    ∃ r₀, ∀ r, r₀ ≤ r → ∃ Y : ClosedFour, SimplyConnectedSpace Y.carrier ∧
      ¬ HasEvenForm Y ∧ BordismB.HandleCalculus.IsSurgeries r X Y := by
  obtain ⟨n, U, hU, hUc⟩ := exists_surgeries_simplyConnectedSpace X
  obtain ⟨V, hV, hVc, hVo⟩ := exists_oddSurgery (X := U)
  refine ⟨n + 1, fun r hr => ?_⟩
  obtain ⟨Y, hY, hYc, hYo⟩ := exists_padding (r - (n + 1)) hVo
  refine ⟨Y, hYc, hYo, ?_⟩
  have h := (hU.trans hV.isSurgeries).trans hY
  rwa [Nat.add_sub_cancel' hr] at h

end HandleCalculus.Wall

/-
The pairs of handlebodies of a sequence of surgeries.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ExchangeWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LowerSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ModTwoWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.NeckSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ReadHandles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ReadSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.WindingRanks
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.HandleChain

/-!
# The pairs of handlebodies of surgeries

Surgeries on framed zero-spheres of a three-manifold, followed by as many surgeries on framed
knots, are read on one based surface: there is a chain of pairs of handlebodies from the connected
sum with copies of `S¹ × S²` to a pair of the first manifold, in which necks are taken away, and one
to a pair of the last manifold, in which single circles are exchanged.

## Main definitions

* `FurtherProofs.FloerNaturality.BodyPair.IsReadFrom`: the pairs of a diagram.
* `FurtherProofs.FloerNaturality.BodyPair.IsChain`,
  `FurtherProofs.FloerNaturality.BodyPair.IsNeckChain`: chains of surgeries.

## Main results

* `FurtherProofs.FloerNaturality.exists_pairChains`: the two chains.
-/

noncomputable section

open Set Canon Bruschlinsky FloerAnalysis FloerAnalysis.BDC AlgebraicTopology
open FurtherProofs.RibbonDiagrams FurtherProofs.InvolutiveCobordism
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F G : BasedSurface}

namespace BodyPair

/-- The circles of the diagram are complete systems of the two handlebodies, and the Chern class is
torsion. -/
structure IsReadFrom (P : BodyPair F) (D : PointedDiagram) : Prop where
  isTorsion : P.IsTorsion
  k_eq : D.k = 1
  exists_isReadOn : ∃ (m : Fin D.k) (d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), F.IsReadOn (D.w m) d ∧
    P.lower.IsReadBy d D.lower ∧ P.upper.IsReadBy d D.upper

/-- One circle of the second handlebody of `P` is exchanged for the circle `γ`, and no new relations
between the two handlebodies arise. -/
structure IsStep (P Q : BodyPair F) (γ : SimpleClosedCurve (𝓡 2) F) : Prop where
  forth : P.IsUpperSurgery Q
  back : Q.IsUpperSurgery P
  exchange : IsCircleExchange P.upper Q.upper γ
  inf_windings_le : P.lower.windings ⊓ Q.upper.windings ≤ P.upper.windings

/-- Surgeries there and back, `k` of them, lead from one pair to another. -/
inductive IsChain : ℕ → BodyPair F → BodyPair F → Prop
  /-- No surgery. -/
  | refl (P : BodyPair F) : IsChain 0 P P
  /-- One more surgery. -/
  | cons {k : ℕ} {P Q R : BodyPair F} {γ : SimpleClosedCurve (𝓡 2) F} (h : P.IsStep Q γ)
      (h' : IsChain k Q R) : IsChain (k + 1) P R

/-- Necks, `k` of them, are taken away from one pair and leave another one. -/
inductive IsNeckChain : ℕ → BodyPair F → BodyPair F → Prop
  /-- No neck. -/
  | refl (P : BodyPair F) : IsNeckChain 0 P P
  /-- One more neck. -/
  | cons {k : ℕ} {K : Cut F} {e : K.Dual} {P : BodyPair K.base} {R : BodyPair F}
      (h : P.IsTorsion) (h' : IsNeckChain k (P.bend K e) R) : IsNeckChain (k + 1) (P.sum K) R

namespace IsNeckChain

variable {k : ℕ} {Q R : BodyPair F}

/-- One more neck at the end. -/
theorem snoc {K : Cut F} (e : K.Dual) {P : BodyPair K.base} (hP : P.IsTorsion)
    (h : IsNeckChain k Q (P.sum K)) : IsNeckChain (k + 1) Q (P.bend K e) := by
  generalize hR : P.sum K = R at h
  induction h with
  | refl => subst hR; exact cons hP (refl _)
  | cons h' _ ih => exact cons h' (ih hR)

/-- Necks that are taken away under one more neck. -/
theorem sum {K : Cut F} {Q R : BodyPair K.base} (h : IsNeckChain k Q R) :
    IsNeckChain k (Q.sum K) (R.sum K) := by
  induction h with
  | refl => exact refl _
  | @cons k L d P R hP _ ih =>
    obtain ⟨K', e, P', hP', h₁, h₂⟩ := exists_sum_sum (K := K) d P
    rw [h₁]
    exact cons (hP' hP) (h₂ ▸ ih)

/-- Diffeomorphisms carry chains along. -/
theorem move (h : IsNeckChain k Q R) (g : Diffeo F G) : IsNeckChain k (Q.move g) (R.move g) := by
  induction h with
  | refl => exact refl _
  | @cons k K e P R hP _ ih =>
    have hr : (K.curve.mapDiffeomorph g.toDiffeomorph).range = g '' K.curve.range :=
      K.curve.range_mapDiffeomorph _
    let K' : Cut G :=
      { curve := K.curve.mapDiffeomorph g.toDiffeomorph
        notMem := by
          rw [hr]
          rintro ⟨x, hx, h⟩
          exact K.notMem (g.toDiffeomorph.injective (h.trans g.map_point.symm) ▸ hx)
        isConnected := by
          rw [hr]
          exact image_compl_eq (f := g) g.toDiffeomorph.bijective ▸
            K.isConnected.image _ g.toDiffeomorph.continuous.continuousOn
        cap := (SimpleClosedCurve.nonempty_cutAndCap _).some }
    obtain ⟨k, h, hk, -, hK⟩ := Cut.exists_induces (K := K) (K' := K') g hr.symm isOpen_univ
      (subset_univ _)
    obtain ⟨e', he⟩ := hK.exists_dual e
    have hg (P : BodyPair F) : P.move (g.trans k) = P.move g :=
      (bodyPairs.move_trans g k P).trans (bodyPairs.move_of_isTrivial k hk _)
    rw [← hg, ← hg] at *
    rw [show (P.sum K).move (g.trans k) = (P.move h).sum K' from bodyPairs.move_sum hK P]
    refine cons (e := e') (hP.move h) ?_
    rwa [show (P.bend K e).move (g.trans k) = (P.move h).bend K' e' from
      bodyPairs.move_bend hK he P] at ih

end IsNeckChain

/-- The number of independent windings that die on both sides. -/
def rank (P : BodyPair F) : ℕ :=
  Module.finrank ℤ ↥(P.lower.windings ⊓ P.upper.windings)

/-- Diffeomorphisms keep the rank. -/
theorem rank_move (P : BodyPair F) (g : Diffeo F G) : (P.move g).rank = P.rank := by
  let Φ : (H1 F →ₗ[ℤ] ℤ) →ₗ[ℤ] (H1 G →ₗ[ℤ] ℤ) := LinearMap.lcomp ℤ ℤ g.pullback
  have hΦ : Function.Injective Φ := fun L L' h => LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := g.pullback_surjective x
    exact LinearMap.congr_fun h y
  have h : (P.move g).lower.windings ⊓ (P.move g).upper.windings =
      (P.lower.windings ⊓ P.upper.windings).map Φ := by
    rw [Submodule.map_inf Φ hΦ]
    congr 1 <;> exact Submodule.ext fun _ => Body.mem_windings_map
  rw [rank, h]
  exact (Submodule.equivMapOfInjective Φ hΦ _).finrank_eq.symm

namespace IsReadFrom

variable {D D' : PointedDiagram} {P : BodyPair F}

/-- Level diagrams have the same pairs. -/
theorem of_areLevel (h : P.IsReadFrom D) (hD : AreLevel D D') : P.IsReadFrom D' where
  isTorsion := h.isTorsion
  k_eq := hD.k_eq ▸ h.k_eq
  exists_isReadOn := by
    obtain ⟨m, d, hd, hl, hu⟩ := h.exists_isReadOn
    obtain ⟨m', d', hd', hl', hu'⟩ := exists_isReadBy_of_areLevel h.k_eq hD hd
    exact ⟨m', d', hd', hl' hl, hu' hu⟩

variable {K : Cut F} {P : BodyPair G}

/-- The pair of a one-handle next to the basepoint. -/
theorem sum (h : P.IsReadFrom D) (hD : IsNearHandle D D') (e : K.Dual) (β : Diffeo G K.base) :
    ((P.move β).sum K).IsReadFrom D' where
  isTorsion := (h.isTorsion.move β).sum K
  k_eq := hD.k_eq ▸ h.k_eq
  exists_isReadOn := by
    obtain ⟨m, d, hd, hl, hu⟩ := h.exists_isReadOn
    exact exists_isReadBy_of_isNearHandle h.k_eq hD hd hl hu e β

/-- The pair of a stabilisation next to the basepoint. -/
theorem bend (h : P.IsReadFrom D) (hD : IsNearStabilisation D D') (e : K.Dual)
    (β : Diffeo G K.base) : ((P.move β).bend K e).IsReadFrom D' where
  isTorsion := (h.isTorsion.move β).bend K e
  k_eq := hD.k_eq ▸ h.k_eq
  exists_isReadOn := by
    obtain ⟨m, d, hd, hl, hu⟩ := h.exists_isReadOn
    exact exists_isReadBy_of_isNearStabilisation h.k_eq hD hd hl hu e β

end IsReadFrom

/-- **One-handles** next to the basepoint give a chain that takes necks away, which ends at a pair
of the manifold without them. -/
theorem exists_isNeckChain {Y : BordismB.ClosedOrientedManifold 3} {D S E : PointedDiagram}
    {j k : ℕ} (h : IsHandleChain k D E) {Q R : BodyPair G} (hQ : Q.IsReadFrom D)
    (hS : IsBasedDiagramOf Y S) (hR : R.IsReadFrom S) (hQR : IsNeckChain j Q R) (hj : j ≤ Q.rank)
    (hG : ∃ g, 2 ≤ g ∧ Surface.IsOfType G g 0 0) :
    ∃ (F : BasedSurface) (Q' R' : BodyPair F) (S' : PointedDiagram), Q'.IsReadFrom E ∧
      IsBasedDiagramOf Y S' ∧ R'.IsReadFrom S' ∧ IsNeckChain (j + k) Q' R' ∧ j + k ≤ Q'.rank ∧
        ∃ g, 2 ≤ g ∧ Surface.IsOfType F g 0 0 := by
  induction k generalizing G D S j with
  | zero => exact ⟨G, Q, R, S, hQ.of_areLevel h, hS, hR, hQR, hj, hG⟩
  | succ k ih =>
    obtain ⟨D', hD', -, h⟩ := h
    obtain ⟨F, K, ⟨e⟩, ⟨β⟩⟩ := exists_handle_over G
    obtain ⟨S', hS', S₁, hS₁, hl⟩ := exists_isStabilisedLevel_one hS
    have hc := ((hQR.move β).sum (K := K)).snoc e (hR.isTorsion.move β)
    have hr : j + 1 ≤ ((Q.move β).sum K).rank := by
      have := K.finrank_addCut (Q.move β).lower (Q.move β).upper
      have h2 : ((Q.move β).sum K).rank = (Q.move β).rank + 1 := this
      rw [h2, rank_move]
      omega
    obtain ⟨g, hg, hG⟩ := hG
    have hF := K.isOfType_succ (hG.of_homeomorph β.toDiffeomorph.toHomeomorph)
    obtain ⟨F', Q', R', S'', h1, h2, h3, h4, h5, h6⟩ := ih h (hQ.sum hD' e β) hS'
      ((hR.bend hS₁ e β).of_areLevel hl) hc hr ⟨_, by omega, hF⟩
    exact ⟨F', Q', R', S'', h1, h2, h3, by rwa [Nat.add_right_comm] at h4, by omega, h6⟩

/-- The pair of two handlebodies with a torsion class. -/
def torsion (V X : Body F)
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    (hX : ∃ (g : ℕ) (b : Fin g → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem b) :
    BodyPair F :=
  ⟨V, X, chernLabel V X 0, hV, hX, 0, rfl⟩

/-- **Surgeries on framed knots** that kill all windings, as many as there are, are a chain of
surgeries. -/
theorem exists_isChain {E E' : PointedDiagram} {k : ℕ} (h : IsSurgeryChain k E E')
    {Q : BodyPair F} (hQ : Q.IsReadFrom E) : ∃ N : BodyPair F, N.IsReadFrom E' ∧
      Q.rank ≤ N.rank + k ∧ (Q.rank = N.rank + k → IsChain k Q N) := by
  induction k generalizing E Q with
  | zero => exact ⟨Q, hQ.of_areLevel h, le_rfl, fun _ => .refl Q⟩
  | succ k ih =>
    obtain ⟨E₁, hE, -, h⟩ := h
    obtain ⟨m, d, hd, hl, hu⟩ := hQ.exists_isReadOn
    obtain ⟨m', d', X', γ, hd', hl', hu', hγ⟩ :=
      exists_isCircleExchange_of_isSurgeryStep hQ.k_eq hE hd hl hu
    have hX' : ∃ (g : ℕ) (b : Fin g → SimpleClosedCurve (𝓡 2) F), X'.IsCompleteSystem b :=
      let ⟨g, b, b', _, _, h, _⟩ := hγ
      ⟨g, b', h.right⟩
    let Q₁ := torsion Q.lower X' Q.exists_lower hX'
    have hQ₁ : Q₁.IsReadFrom E₁ := by
      refine ⟨?_, ?_, m', d', hd', hl', hu'⟩
      · rintro z ⟨-, hz⟩
        exact hz.symm.trans (map_zero _)
      · exact hE.k_eq ▸ hQ.k_eq
    obtain ⟨N, hN, hr, hc⟩ := ih h hQ₁
    have h1 : Q.rank ≤ Q₁.rank + 1 := hγ.finrank_le
    refine ⟨N, hN, by omega, fun he => .cons (Q := Q₁) (γ := γ) ?_ (hc (by omega))⟩
    have hle : ¬ Q.lower.windings ⊓ Q.upper.windings ≤ X'.windings := fun hle => by
      obtain ⟨g, a, ha⟩ := Q.exists_lower
      have hf : Module.Finite ℤ ↥(Q₁.lower.windings ⊓ Q₁.upper.windings) := by
        have : Module.Finite ℤ ↥Q₁.lower.windings := by
          rw [show Q₁.lower.windings = _ from ha.isOfSystem.windings_eq, windingSpan_range]
          exact Module.Finite.span_of_finite ℤ (finite_range _)
        exact Module.Finite.of_injective (Submodule.inclusion inf_le_left)
          (Submodule.inclusion_injective _)
      have : Q.rank ≤ Q₁.rank := Submodule.finrank_mono (le_inf inf_le_left hle)
      omega
    have hs := hγ.isSurgery hle
    exact ⟨⟨rfl, hQ.isTorsion, hQ₁.isTorsion, hs⟩, ⟨rfl, hQ₁.isTorsion, hQ.isTorsion, hs.symm⟩, hγ,
      hγ.inf_windings_le Q.exists_lower hle⟩

/-- Every diagram with one basepoint is read on a based surface. -/
theorem exists_isReadFrom {D : PointedDiagram} (hk : D.k = 1) :
    ∃ (G : BasedSurface) (P : BodyPair G), P.IsReadFrom D ∧ Surface.IsOfType G D.d 0 0 := by
  have := D.isOfType.compactSpace
  have := D.isOfType.connectedSpace
  let m : Fin D.k := ⟨0, by omega⟩
  have hs : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨G, d, hd⟩ := BasedSurface.exists_isReadOn (D.w m)
  have hG : Surface.IsOfType G D.d 0 0 := by
    have : D.d = D.genus := by have := D.d_add_one; omega
    exact this ▸ D.isOfType.of_homeomorph d.toHomeomorph
  have hw : range D.w = {D.w m} := by
    ext x
    exact ⟨fun ⟨l, hl⟩ => hl ▸ congrArg D.w (hs.elim l m), fun h => ⟨m, h.symm⟩⟩
  have key : ∀ γ : Fin D.d → Circle → D.Surface, MOV.IsSystem {D.w m} γ →
      ∃ V : Body G, V.IsReadBy d γ := fun γ hγ => by
    obtain ⟨a, ha, h1, h2, h3⟩ := exists_curves_of_isSystem hd.map_point hγ
    obtain ⟨V, hV⟩ := Body.exists_isOfSystem h1 h2 h3
    exact ⟨V, a, ⟨D.d_pos, hG, hV⟩, ha⟩
  have hl := MOV.isSystem_lower (z := ∅) hk fun i => disjoint_empty _
  have hu := MOV.isSystem_upper (z := ∅) hk fun i => disjoint_empty _
  rw [union_empty, hw] at hl hu
  obtain ⟨V, hV⟩ := key _ hl
  obtain ⟨X, hX⟩ := key _ hu
  exact ⟨G, torsion V X ⟨_, hV.choose, hV.choose_spec.1⟩ ⟨_, hX.choose, hX.choose_spec.1⟩,
    ⟨fun z hz => hz.2.symm.trans (map_zero _), hk, m, d, hd, hV, hX⟩, hG⟩

end BodyPair

open BodyPair

/-- A stabilisation next to the basepoint has one circle more. -/
theorem d_eq_of_isNearStabilisation {D D' : PointedDiagram} (hk : D.k = 1)
    (h : IsNearStabilisation D D') : D'.d = D.d + 1 := by
  obtain ⟨c, hc, hdis, -, hm⟩ := exists_nearCoordinates D (⟨0, by omega⟩ : Fin D.k)
    isClosed_empty (empty_disjoint _)
  rw [union_empty] at hm
  obtain ⟨hd, -⟩ := h.areLevel_of_same hk (isNearStabilisation_modelDiagram hc hdis hm)
  exact hd

/-- Stabilisations next to the basepoint have more circles. -/
theorem d_eq_of_isStabilisedLevel {D D' : PointedDiagram} {r : ℕ} (hk : D.k = 1)
    (h : IsStabilisedLevel r D D') : D'.d = D.d + r := by
  induction r generalizing D with
  | zero => exact h.1.symm
  | succ r ih =>
    obtain ⟨E, hE, h⟩ := h
    rw [ih (hE.k_eq ▸ hk) h, d_eq_of_isNearStabilisation hk hE, add_assoc, add_comm 1]

/-- **The pairs of a sequence of surgeries.** -/
theorem exists_pairChains {Y Z M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
    (h : IsSurgerySequence IsOneHandleSurgery k Y Z)
    (h' : IsSurgerySequence IsTwoHandleSurgery k Z M)
    (hM : Subsingleton (singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1)) {D : PointedDiagram}
    (hD : IsBasedDiagramOf Y D) :
    ∃ (F : BasedSurface) (Q R N : BodyPair F) (S E : PointedDiagram),
      (∃ g, 2 ≤ g ∧ Surface.IsOfType F g 0 0) ∧ IsNeckChain k Q R ∧ IsChain k Q N ∧
        IsBasedDiagramOf Y S ∧ R.IsReadFrom S ∧ IsBasedDiagramOf M E ∧ N.IsReadFrom E := by
  obtain ⟨D₂, hD₂, hr₂⟩ := exists_isStabilisedLevel_isBasedDiagramOf 2 hD
  obtain ⟨r, D', E, E', hr, hb, hE, hE', hbM⟩ := exists_isHandleChain_isSurgeryChain h h' hD₂
  obtain ⟨G, P, hP, hG⟩ := exists_isReadFrom hb.2.1
  have hd : 2 ≤ D'.d := by
    have h₁ := d_eq_of_isStabilisedLevel hD₂.2.1 hr
    have h₂ := d_eq_of_isStabilisedLevel hD.2.1 hr₂
    omega
  obtain ⟨F, Q, R, S, hQ, hS, hR, hQR, hk, hF⟩ :=
    exists_isNeckChain hE hP hb hP (.refl P) (Nat.zero_le _) ⟨_, hd, hG⟩
  obtain ⟨N, hN, hrank, hc⟩ := exists_isChain hE' hQ
  have hN0 : N.rank = 0 := by
    have := hbM.1
    obtain ⟨m, d, -, hl, hu⟩ := hN.exists_isReadOn
    have := inf_windings_eq_bot N.exists_lower N.exists_upper (exists_add_add_eq hM hbM hl hu)
    rw [rank, this]
    exact finrank_bot ℤ _
  rw [zero_add] at hQR hk
  exact ⟨F, Q, R, N, S, E', hF, hQR, hc (by omega), hS, hR, hbM, hN⟩

end FurtherProofs.FloerNaturality

end

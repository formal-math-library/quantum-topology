/-
Tracks of half turns of links and of drawn links.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.FoamCategories.Lasagna.TurnEvent
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.Lasagna.GlTwo.Ball.HalfTurn
import Canon.Lemmas.Lasagna.GlTwo.Ball.TurnedCobordism

/-!
# Tracks of half turns

A drawn link turned about the axis of projection is drawn by the same diagram.  Two tracks of half
turns between the same links are isotopic, whatever the angles do in between, and the link at
which such a track arrives is the image of the first under the half turn.

* `FurtherProofs.LasagnaAlgebra.turnedDrawn`, `turnIsotopy`: turned drawn links, half turns.
* `FurtherProofs.LasagnaAlgebra.isotopicB_of_isTurnTrack`: half turns are one up to isotopy.
* `FurtherProofs.LasagnaAlgebra.isImage_of_isTurnTrack`: where they arrive.
-/

open Knot FoamCat Set Lasagna.GlTwo
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

variable {n : ℕ}

/-- The turn about the axis of projection is the turn of space. -/
theorem verticalTurn_eq_turn (a : ℝ) (x : R3) : verticalTurn a x = turn a x := by
  rw [verticalTurn_apply]
  ext i
  fin_cases i <;> simp [turn] <;> ring

/-- The turned link, component by component. -/
theorem turnLink_apply_turn (a : ℝ) (L : Link (𝓡 3) R3 n) (i : Fin n) (s : ℝ) :
    turnLink a L i s = turn a (L i s) :=
  verticalTurn_eq_turn a _

/-- The points of a turned link. -/
theorem carrier_turnLink (a : ℝ) (L : Link (𝓡 3) R3 n) :
    (turnLink a L).carrier = turn a '' L.carrier := by
  ext x
  simp only [Link.mem_carrier, Set.mem_image, turnLink_apply_turn]
  exact ⟨fun ⟨i, s, e⟩ => ⟨L i s, ⟨i, s, rfl⟩, e⟩, fun ⟨_, ⟨i, s, e⟩, h⟩ => ⟨i, s, e ▸ h⟩⟩

/-- The turn by the angle zero keeps a link. -/
theorem turnLink_zero (L : Link (𝓡 3) R3 n) : turnLink 0 L = L :=
  Link.ext fun i s => (turnLink_apply_turn 0 L i s).trans (turn_zero_apply _)

/-- A family of turned copies of a link is smooth. -/
theorem contDiff_turnLink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (L : Link (𝓡 3) R3 n) (i : Fin n) :
    ContDiff ℝ ∞ fun p : E × ℝ => turnLink (a p.1) L i p.2 := by
  simp only [turnLink_apply_turn]
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : E × ℝ => L i p.2 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp ((L.contDiff i).comp contDiff_snd)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [turn]
  · exact ((Real.contDiff_cos.comp (ha.comp contDiff_fst)).mul (h 0)).sub
      ((Real.contDiff_sin.comp (ha.comp contDiff_fst)).mul (h 1))
  · exact ((Real.contDiff_sin.comp (ha.comp contDiff_fst)).mul (h 0)).add
      ((Real.contDiff_cos.comp (ha.comp contDiff_fst)).mul (h 1))
  · exact h 2

/-- The half turn of a link, along the angles `π · ramp t`. -/
def turnIsotopy (L : Link (𝓡 3) R3 n) : L.Isotopy (turnLink π L) where
  toFun t := turnLink (π * ramp t) L
  contMDiff' i :=
    Link.contMDiff_prod_iff_contDiff.2 (contDiff_turnLink (contDiff_const.mul contDiff_ramp) L i)
  start' := ⟨1 / 3, by norm_num, fun t ht => by
    simp only [ramp_of_le (show t ≤ 1 / 3 by linarith), mul_zero, turnLink_zero]⟩
  finish' := ⟨1 / 3, by norm_num, fun t ht => by
    simp only [ramp_of_ge (show (2 : ℝ) / 3 ≤ t by linarith), ramp_one]⟩
  isReparametrization' := by
    simp only [ramp_one, mul_one]
    exact Link.IsReparametrization.refl _

/-- A drawn link turned by a half turn, drawn by the same diagram. -/
def turnedDrawn (X : DrawnLink) : DrawnLink where
  diagram := X.diagram
  uncoloured := X.uncoloured
  apart := X.apart
  numComponents := X.numComponents
  link := turnLink π X.link
  chart := X.chart.trans (planeTurn π)
  draws := draws_turn X.draws π

/-- Tracks of the half turn of a link are tracks of a turn. -/
theorem isTurnTrack_of_turnIsotopy {L M : SpaceLink} {S : LinkCobordism L.2 M.2}
    (h : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ ((turnIsotopy L.2).toFun t).carrier) :
    IsTurnTrack π (fun t => π * ramp t) S :=
  ⟨contDiff_const.mul contDiff_ramp, ⟨1 / 3, by norm_num,
    fun t ht => by simp [ramp_of_le (show t ≤ 1 / 3 by linarith)],
    fun t ht => by simp [ramp_of_ge (show (2 : ℝ) / 3 ≤ t by linarith)]⟩,
    fun t x => by rw [h, ← carrier_turnLink]; rfl⟩

variable {L M : SpaceLink}

/-- **Half turns of one link into another are isotopic**, whatever the angles do. -/
theorem isotopicB_of_isTurnTrack {θ θ' : ℝ → ℝ} {S S' : LinkCobordism L.2 M.2}
    (h : IsTurnTrack π θ S) (h' : IsTurnTrack π θ' S') : S.IsotopicB S' := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, hS⟩ := h
  obtain ⟨hθ', ⟨ε', hε', h0', h1'⟩, hS'⟩ := h'
  refine FloerLinks.Ball.isotopicB_of_homotopic_carriers S S'
    (H := fun r t => turnLink ((1 - r) * θ t + r * θ' t) L.2)
    (fun i => contDiff_turnLink (a := fun q : ℝ × ℝ => (1 - q.1) * θ q.2 + q.1 * θ' q.2)
      (((contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)).add
        (contDiff_fst.mul (hθ'.comp contDiff_snd))) L.2 i)
    (lt_min hε hε') ?_ 0 1 (fun t x => ?_) fun t x => ?_
  · rintro r r' t (ht | ht)
    · simp only [h0 t (ht.trans_le (min_le_left _ _)), h0' t (ht.trans_le (min_le_right _ _)),
        mul_zero, add_zero]
    · simp only [h1 t (by linarith [min_le_left ε ε']), h1' t (by linarith [min_le_right ε ε'])]
      congr 1
      ring
  · rw [hS, carrier_turnLink, sub_zero, one_mul, zero_mul, add_zero]
  · rw [hS', carrier_turnLink, sub_self, zero_mul, one_mul, zero_add]

/-- **A half turn arrives at an image of the first link.** -/
theorem isImage_of_isTurnTrack {θ : ℝ → ℝ} {S : LinkCobordism L.2 M.2}
    (h : IsTurnTrack π θ S) : RoundLink.IsImage halfTurnSphere L.round M.round := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, hS⟩ := h
  have h1' : θ 1 = π := h1 1 (by linarith)
  let f : L.2.Isotopy (turnLink π L.2) :=
    { toFun := fun t => turnLink (θ t) L.2
      contMDiff' := fun i => Link.contMDiff_prod_iff_contDiff.2 (contDiff_turnLink hθ L.2 i)
      start' := ⟨ε, hε, fun t ht => by simp only [h0 t ht, turnLink_zero]⟩
      finish' := ⟨ε, hε, fun t ht => by simp only [h1 t ht, h1']⟩
      isReparametrization' := by simp only [h1']; exact Link.IsReparametrization.refl _ }
  have hf : S.IsTrackOf f := ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => by
    rw [hS, ← carrier_turnLink]⟩
  obtain ⟨m, B⟩ := M
  have hr := hf.isReparametrization
  obtain ⟨e, hB⟩ := hr
  change m = L.1 at e
  subst e
  obtain ⟨σ, ψ, hψ⟩ := hB
  refine ⟨σ, ψ, fun i => ⟨(hψ i).1, (hψ i).2.1, (hψ i).2.2.1, fun s => ?_⟩⟩
  rw [round_apply, round_apply, halfTurnSphere_stereoInv, ← turnLink_apply_turn]
  exact congrArg stereoInv (((congrArg (fun a => turnLink a L.2 i s) h1').symm).trans
    ((hψ i).2.2.2 s))

/-- A link turned by a half turn is an image of it. -/
theorem isImage_turnLink (L : Link (𝓡 3) R3 n) :
    RoundLink.IsImage halfTurnSphere (SpaceLink.round ⟨n, L⟩)
      (SpaceLink.round ⟨n, turnLink π L⟩) :=
  isImage_halfTurn_of_forall (X := ⟨n, L⟩) (Y := ⟨n, turnLink π L⟩) (Equiv.refl _) fun i s =>
    turnLink_apply_turn π L i s

/-- Images of two separated links make an image of their union, the order exchanged. -/
theorem isImage_join_swap {g : S3 → S3} {L K L' K' : SpaceLink} (h : IsSeparated L K)
    (h' : IsSeparated K' L') (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) :
    RoundLink.IsImage g (L.join K h).round (K'.join L' h').round := by
  obtain ⟨e, θ, hθ⟩ := hL
  obtain ⟨e', θ', hθ'⟩ := hK
  let E : Fin (L.1 + K.1) ≃ Fin (K'.1 + L'.1) :=
    finSumFinEquiv.symm.trans ((e.sumCongr e').trans ((Equiv.sumComm _ _).trans finSumFinEquiv))
  have hl : ∀ i, E (Fin.castAdd K.1 i) = Fin.natAdd K'.1 (e i) := fun i => by simp [E]
  have hr : ∀ i, E (Fin.natAdd L.1 i) = Fin.castAdd L'.1 (e' i) := fun i => by simp [E]
  have key : ∀ {U V : SpaceLink} {i : Fin U.1} {j : Fin V.1} {s t : ℝ} {x y : R3},
      U.2 i s = x → V.2 j t = y → g (stereoInv x) = stereoInv y →
      g (U.round.2 i s) = V.round.2 j t := by
    intro U V i j s t x y hx hy he
    rw [round_apply, round_apply, hx, hy, he]
  refine ⟨E, Fin.addCases θ θ', fun (i : Fin (L.1 + K.1)) => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.addCases_left]
    refine ⟨(hθ j).1, (hθ j).2.1, (hθ j).2.2.1, fun t => key (U := L.join K h) (V := K'.join L' h')
      (i := Fin.castAdd K.1 j) (j := E (Fin.castAdd K.1 j))
      (Link.append_castAdd L.2 K.2 h.disjoint j t) ?_
      (((congrArg g (round_apply L j t)).symm.trans ((hθ j).2.2.2 t)).trans (round_apply L' _ _))⟩
    exact (congrArg (fun m => (K'.2.append L'.2 h'.disjoint) m (θ j t)) (hl j)).trans
      (Link.append_natAdd K'.2 L'.2 h'.disjoint (e j) (θ j t))
  · simp only [Fin.addCases_right]
    refine ⟨(hθ' j).1, (hθ' j).2.1, (hθ' j).2.2.1, fun t => key (U := L.join K h)
      (V := K'.join L' h') (i := Fin.natAdd L.1 j) (j := E (Fin.natAdd L.1 j))
      (Link.append_natAdd L.2 K.2 h.disjoint j t) ?_
      (((congrArg g (round_apply K j t)).symm.trans ((hθ' j).2.2.2 t)).trans (round_apply K' _ _))⟩
    exact (congrArg (fun m => (K'.2.append L'.2 h'.disjoint) m (θ' j t)) (hr j)).trans
      (Link.append_castAdd K'.2 L'.2 h'.disjoint (e' j) (θ' j t))

end FurtherProofs.LasagnaAlgebra

end

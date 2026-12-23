/-
Reversing components of an annular link keeps the dimensions in every annular degree.
-/
import Canon.Lemmas.Diagram.AnnularRay
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.FloerLinks.GrigsbyNi.Coefficients
import Canon.Lemmas.Knot.AnnularIsotopy

/-!
# Annular diagrams of a link with some components reversed

A code of an annular link gives one of the link with some components reversed: the arcs are met
from the same sides, only the names of the two sides of a reversed loop are exchanged.  The
annular degree of an enhanced state and the differential do not see these names.

## Main results

* `FloerLinks.GrigsbyNi.Seam.exists_isDiagramOf_reorient`: equal dimensions for a diagram of
  the link with some components reversed.
-/

open Knot Diagram Module
open scoped Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam

variable {k : ℕ}

/-- The annular degree only depends on the arcs that the path meets. -/
theorem finrank_skhWeightPiece_eq_of_sideEdge_eq {D : PD} {γ γ' : List D.Side}
    {h : D.IsPuncturePath γ} {h' : D.IsPuncturePath γ'} (hlen : γ'.length = γ.length)
    (hedge : ∀ i, D.sideEdge (γ'.get i) = D.sideEdge (γ.get (Fin.cast hlen i))) (K : Type)
    [Field K] (d : ℤ) :
    finrank K (KhovanovB.skhWeightPiece K ⟨D, γ', h'⟩ d) =
      finrank K (KhovanovB.skhWeightPiece K ⟨D, γ, h⟩ d) := by
  classical
  set A : AnnularPD := ⟨D, γ, h⟩
  set A' : AnnularPD := ⟨D, γ', h'⟩
  have hess : ∀ (s : D.State) (C : D.Circle s), A'.IsEssential s C ↔ A.IsEssential s C := by
    intro s C
    have hmeet : ∀ i, A'.meetingCircle s i = A.meetingCircle s (Fin.cast hlen i) := fun i =>
      congrArg (D.circleOf s) (hedge i)
    have hcard : (Finset.univ.filter fun i => A'.meetingCircle s i = C).card =
        (Finset.univ.filter fun i => A.meetingCircle s i = C).card :=
      Finset.card_equiv (finCongr hlen) fun i => by simp [hmeet]
    unfold AnnularPD.IsEssential
    rw [hcard]
  have hdeg : KhovanovB.kDegree A' = (KhovanovB.kDegree A : KhovanovB.EnhancedState D → ℤ) := by
    funext x
    unfold KhovanovB.kDegree
    simp only [hess]
    rfl
  have key : ∀ f : KhovanovB.EnhancedState D → ℤ, f = KhovanovB.kDegree A →
      Fintype.card {x // f x = d} =
          Fintype.card {x : KhovanovB.EnhancedState D // KhovanovB.kDegree A x = d} ∧
        ((Matrix.of fun (x : {x // f x = d}) y => if f y = f x.1 + 0 then
            KhovanovB.cubeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D x.1 y else 0).map
              fun z => (z : K)).rank = ((annularRows A d).map fun z => (z : K)).rank := by
    rintro f rfl
    exact ⟨rfl, rfl⟩
  obtain ⟨hc, hr⟩ := key _ hdeg
  have e := finrank_skhWeightPiece_add_two_mul_rank A K d
  have e' := finrank_skhWeightPiece_add_two_mul_rank A' K d
  have hr' : ((annularRows A' d).map fun z => (z : K)).rank =
      ((annularRows A d).map fun z => (z : K)).rank := hr
  have hc' : Fintype.card {x : KhovanovB.EnhancedState A'.toPD // KhovanovB.kDegree A' x = d} =
      Fintype.card {x : KhovanovB.EnhancedState A.toPD // KhovanovB.kDegree A x = d} := hc
  omega

/-- The side with the name of a loop side exchanged if its loop is reversed. -/
def flipSide {D : PD} (loop : Fin D.loops → Fin k) (ε : Fin k → Bool) : D.Side → D.Side :=
  Sum.map id fun p => (p.1, p.2 != ε (loop p.1))

/-- A meeting of a diagram is one of the reoriented diagram. -/
theorem isMeeting_reorient {D : PD} {o o' : D.Orientation} {P : PlaneDiagram k}
    {comp : D.Dart → Fin k} {par : D.Dart → ℝ} {loop : Fin D.loops → Fin k}
    {γ γ' : List D.Side} {h : D.IsPuncturePath γ} {h' : D.IsPuncturePath γ'}
    (hm : D.IsMarking o P comp par) (ε : Fin k → Bool)
    (ho : ∀ d, o'.out d = (o.out d != ε (comp d))) {i : Fin k} {t : ℝ} {s : D.Side}
    (hs : AnnularPD.IsMeeting ⟨D, γ, h⟩ o P comp par loop i t s)
    (hdet : planeDet (deriv (P i) t) (P i t) ≠ 0) :
    AnnularPD.IsMeeting ⟨D, γ', h'⟩ o' (P.reorient ε) comp
      (fun d => PlaneDiagram.flipParam (ε (comp d)) (par d)) loop i
      (PlaneDiagram.flipParam (ε i) t) (flipSide loop ε s) := by
  have happ : ∀ (j : Fin k) (u : ℝ),
      P.reorient ε j (PlaneDiagram.flipParam (ε j) u) = P j u := fun j u => by
    rw [PlaneDiagram.reorient_apply, PlaneDiagram.flipParam_flipParam]
  have hdet' : planeDet (deriv (P.reorient ε i) (PlaneDiagram.flipParam (ε i) t))
      (P.reorient ε i (PlaneDiagram.flipParam (ε i) t)) =
        (bif ε i then (-1 : ℝ) else 1) * planeDet (deriv (P i) t) (P i t) := by
    have hd := PlaneDiagram.deriv_comp_flipParam (P i) (ε i) (PlaneDiagram.flipParam (ε i) t)
    rw [PlaneDiagram.flipParam_flipParam] at hd
    rw [happ, show deriv (P.reorient ε i) (PlaneDiagram.flipParam (ε i) t) = _ from hd]
    simp [planeDet]
    ring
  rcases s with d | ⟨l, b⟩
  · simp only [AnnularPD.IsMeeting] at hs
    simp only [flipSide, Sum.map_inl, id, AnnularPD.IsMeeting, hdet']
    set d₁ := if 0 < planeDet (deriv (P i) t) (P i t) then d else D.edge d with hd₁
    obtain ⟨hout, hcomp, θ, hθ, hsame, hfree⟩ := hs
    cases hε : ε i
    · simp only [cond_false, one_mul, ← hd₁]
      refine ⟨by rw [ho, hcomp, hε, hout]; rfl, hcomp, θ, hθ, ?_, fun τ hτ => ?_⟩
      · rw [hcomp, hε]
        simpa [PlaneDiagram.flipParam, hcomp] using hsame
      · rw [hcomp, hε, PlaneDiagram.crossings_reorient, PlaneDiagram.reorient_apply]
        simpa [PlaneDiagram.flipParam, hcomp, hε] using hfree τ hτ
    · have hd' : (if 0 < -1 * planeDet (deriv (P i) t) (P i t) then d else D.edge d) =
          D.edge d₁ := by
        rcases hdet.lt_or_gt with hlt | hgt
        · rw [if_pos (by linarith), hd₁, if_neg (by linarith), D.edge_edge]
        · rw [if_neg (by linarith), hd₁, if_pos hgt]
      simp only [cond_true, hd']
      have hce : comp (D.edge d₁) = i := (hm.comp_edge d₁).trans hcomp
      obtain ⟨δ, hδ, ⟨hc, a, ha⟩, hfree'⟩ := hm.2.2.2.2.2.1 d₁ hout
      have hθδ : θ < δ := by
        by_contra hge
        refine hfree δ ⟨hδ, not_lt.1 hge⟩ ?_
        rw [← P.apply_eq_of_sameParam (i := comp (D.edge d₁)) (s := par (D.edge d₁)) ⟨hc, a, ha⟩]
        exact hm.mem_crossings _
      obtain ⟨-, j, hj⟩ := hsame
      refine ⟨by rw [ho, o.out_edge, hout, hce, hε]; rfl, hce, δ - θ, by linarith,
        ⟨hce.symm, a - j, ?_⟩, fun τ hτ => ?_⟩
      · simp only [hce, hε, PlaneDiagram.flipParam, cond_true]
        push_cast
        linarith
      · simp only [hce, hε, PlaneDiagram.flipParam, cond_true, PlaneDiagram.crossings_reorient,
          PlaneDiagram.reorient_apply]
        rw [← hcomp, P.apply_eq_of_sameParam (j := comp d₁) (t := par d₁ + (δ - τ))
          ⟨rfl, a, by linarith⟩]
        exact hfree' _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  · obtain ⟨hl, hb⟩ := hs
    refine ⟨hl, ?_⟩
    simp only [hdet', hl]
    cases hε : ε i
    · simpa using hb
    · cases b
      · simpa using (hb.1 rfl).le
      · simpa using lt_of_le_of_ne (not_lt.1 fun hgt => Bool.noConfusion (hb.2 hgt)) hdet

/-- Reversing components respects annular isotopy. -/
theorem exists_annularIsotopic_reorient {L K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (h : L.AnnularIsotopic K) (ε : Fin k → Bool) :
    ∃ ε' : Fin k → Bool, (L.reorient ε).AnnularIsotopic (K.reorient ε') := by
  obtain ⟨σ, F, hF, h0, h1, hA⟩ := h
  refine ⟨fun i => ε (σ i), σ, fun u => (F u).reorient fun i => ε (σ i),
    Link.IsSmoothFamily.reorient hF _, ?_, by simp only [h1], fun u i t => ?_⟩
  · simp only [h0]
    ext i t
    simp
  · simp only [Link.reorient_apply]
    exact hA u i _

/-- **A diagram of the link with some components reversed has equal dimensions.** -/
theorem exists_isDiagramOf_reorient {A : AnnularPD} {o : A.toPD.Orientation}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : A.IsDiagramOf o L) (ε : Fin k → Bool) :
    ∃ (A' : AnnularPD) (o' : A'.toPD.Orientation), A'.IsDiagramOf o' (L.reorient ε) ∧
      ∀ (K : Type) [Field K] (d : ℤ), finrank K (KhovanovB.skhWeightPiece K A' d) =
        finrank K (KhovanovB.skhWeightPiece K A d) := by
  obtain ⟨D, γ, hγ⟩ := A
  obtain ⟨M, P, hiso, hproj, hX, comp, par, loop, hmark, ⟨hloop, hfree⟩, α, hitComp, hitPar, hmono,
    hray, hall, htrans, hmeet⟩ := h
  obtain ⟨ε', hiso'⟩ := exists_annularIsotopic_reorient hiso ε
  obtain ⟨o', ho'⟩ := hmark.exists_orientation_reorient ε'
  have happ : ∀ (j : Fin k) (u : ℝ),
      P.reorient ε' j (PlaneDiagram.flipParam (ε' j) u) = P j u := fun j u => by
    rw [PlaneDiagram.reorient_apply, PlaneDiagram.flipParam_flipParam]
  set γ' := γ.map (flipSide loop ε')
  have hlen : γ'.length = γ.length := List.length_map ..
  have hget : ∀ i, γ'.get i = flipSide loop ε' (γ.get (Fin.cast hlen i)) := fun i => by
    simp [γ']
  set hc := fun i => hitComp (Fin.cast hlen i)
  set hp := fun i => PlaneDiagram.flipParam (ε' (hc i)) (hitPar (Fin.cast hlen i))
  have hmono' : StrictMono fun i => ‖P.reorient ε' (hc i) (hp i)‖ := fun a b hab => by
    simpa [hc, hp, happ] using hmono (show Fin.cast hlen a < Fin.cast hlen b from hab)
  have hray' : ∀ i, ∃ r > 0, P.reorient ε' (hc i) (hp i) = AnnularPD.rayPoint α r := fun i => by
    simpa [hc, hp, happ] using hray (Fin.cast hlen i)
  have hfree' : ∀ l t, P.reorient ε' (loop l) t ∉ (P.reorient ε').crossings := fun l t => by
    rw [PlaneDiagram.crossings_reorient, PlaneDiagram.reorient_apply]
    exact hfree l _
  have hall' : ∀ i t, (∃ r > 0, P.reorient ε' i t = AnnularPD.rayPoint α r) →
      ∃ m, SameParam i (hc m) t (hp m) := by
    intro i t hit
    rw [PlaneDiagram.reorient_apply] at hit
    obtain ⟨m, hm⟩ := hall i _ hit
    refine ⟨Fin.cast hlen.symm m, ?_⟩
    rw [← PlaneDiagram.sameParam_flipParam ε']
    simp only [hc, hp, PlaneDiagram.flipParam_flipParam]
    exact hm
  have htrans' : ∀ i, planeDet (deriv (P.reorient ε' (hc i)) (hp i))
      (P.reorient ε' (hc i) (hp i)) ≠ 0 := fun i => by
    have hd := PlaneDiagram.deriv_comp_flipParam (P (hc i)) (ε' (hc i)) (hp i)
    rw [show hp i = _ from rfl, happ, show deriv (P.reorient ε' (hc i))
      (PlaneDiagram.flipParam (ε' (hc i)) (hitPar (Fin.cast hlen i))) = _ from hd,
      show hp i = _ from rfl, PlaneDiagram.flipParam_flipParam]
    intro h0
    refine htrans (Fin.cast hlen i) ?_
    cases he : ε' (hc i) <;> simp [planeDet, he, hc] at h0 ⊢ <;> linarith
  have hmark' := hmark.reorient ε' ho'
  have hγ' : D.IsPuncturePath γ' := hmark'.isPuncturePath hloop hfree' γ' α hc hp hmono' hray'
    hall' htrans' fun i => hget i ▸ isMeeting_reorient hmark ε' ho' (hmeet _) (htrans _)
  refine ⟨⟨D, γ', hγ'⟩, o', ⟨M.reorient ε', P.reorient ε', hiso', hproj.reorient ε',
    fun i t => by rw [PlaneDiagram.reorient_apply]; exact hX i _, comp, _, loop, hmark',
    ⟨hloop, hfree'⟩, α, hc, hp, hmono', hray', hall', htrans',
    fun i => hget i ▸ isMeeting_reorient hmark ε' ho' (hmeet _) (htrans _)⟩, fun K _ d =>
      finrank_skhWeightPiece_eq_of_sideEdge_eq hlen (fun i => ?_) K d⟩
  rw [hget]
  rcases γ.get (Fin.cast hlen i) with e | p <;> rfl

end FloerLinks.GrigsbyNi.Seam

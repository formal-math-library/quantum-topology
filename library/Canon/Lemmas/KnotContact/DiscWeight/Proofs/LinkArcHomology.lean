/-
The boundary arcs of a disc on a link as loops, and their classes in homology.
-/
import Canon.Lemmas.KnotContact.DiscWeight.BoundaryArcs
import Canon.Lemmas.KnotContact.DiscWeight.Proofs.TorusHomology
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Classes
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertFrame

/-!
# The homology classes of the arcs of a disc on a link

A boundary arc of a disc on the link of a conormal torus `Λ_K` and a fibre sphere, if it lies on the
torus, is completed to a loop by the capping paths of its two ends.  The class that
`KnotContact.LinkDisc.HasArcClass` reads from the coordinates is the class of this loop in
`H₁(Λ_K; ℤ)`.

## Main definition

* `KnotContact.ConormalTorus.ray`: the capping path with given coordinates of its end.

## Main results

* `KnotContact.LinkDisc.hasArcClass_iff_cls`
-/

open Set Filter Topology FirstHomology
open scoped unitInterval

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space}

/-- The straight path in coordinates from the base point `(0, 0)`. -/
def ConormalTorus.ray (hN : IsSeifertNormal K N) (a : ℝ × ℝ) :
    Path (point hN 0 0) (point hN a.1 a.2) where
  toFun t := point hN (t * a.1) (t * a.2)
  continuous_toFun := (continuous_point hN).comp
    (f := fun t : I => ((t : ℝ) * a.1, (t : ℝ) * a.2)) (by fun_prop)
  source' := by simp
  target' := by simp

/-- The coordinates change along it by those of its end. -/
theorem ConormalTorus.changesBy_ray (hN : IsSeifertNormal K N) (a : ℝ × ℝ) :
    ChangesBy N (ray hN a) ![a.1, a.2] :=
  ⟨⟨fun t => ![t * a.1, t * a.2], by fun_prop⟩, fun _ => rfl, by simp⟩

open ConormalTorus

namespace LinkDisc

variable {p : Space} {J : Phase → Phase →L[ℝ] Phase} {coord : LinkChord K p → Bool → ℝ × ℝ}

/-- The two ends of an arc. -/
theorem arcBegin_eq_and_arcEnd_eq (D : LinkDisc K p J) (j : Fin (D.arity + 1)) :
    D.arcBegin j = lowerEnd D.puncture j ∧ D.arcEnd j = upperEnd D.puncture j := by
  constructor
  · induction j using Fin.cases <;> simp [arcBegin, lowerEnd]
  · induction j using Fin.lastCases <;> simp [arcEnd, upperEnd]

/-- **The class of an arc is the homology class of a loop.**  Let an arc of a disc on the link lie
on the torus.  It has the class `(a, b)` exactly if the arc, completed to a loop by the capping paths
of its two ends, represents `a λ + b μ` in `H₁(Λ_K; ℤ)`. -/
theorem hasArcClass_iff_cls (hp : ∀ s, K 0 s ≠ p) (D : LinkDisc K p J) (hN : IsSeifertNormal K N)
    (hc : IsEndCoordinates K N p coord) {j : Fin (D.arity + 1)}
    (hj : ∀ s ∈ D.arc j, (D.toFun s).1 ∈ range (K 0)) {a b : ℤ} :
    D.HasArcClass N coord j (.ofAdd (a, b)) ↔
      ∀ δ : Path (point hN (coord (D.arcSource j).1 (D.arcSource j).2).1
          (coord (D.arcSource j).1 (D.arcSource j).2).2)
        (point hN (coord (D.arcTarget j).1 (D.arcTarget j).2).1
          (coord (D.arcTarget j).1 (D.arcTarget j).2).2), RunsAlong D.toFun (D.arc j) δ →
        cls ℤ ((ray hN _).trans (δ.trans (ray hN _).symm)) =
          a • cls ℤ (longitude hN) + b • cls ℤ (meridian hN) := by
  have hF : ∀ U ∈ D.arcBegin j, ∃ s ∈ D.arc j, D.arc j ∩ Iio s ⊆ U := by
    rw [(D.arcBegin_eq_and_arcEnd_eq j).1]
    exact fun U hU => exists_inter_Iio_subset D.puncture_strictMono hU
  have hG : ∀ U ∈ D.arcEnd j, ∃ s ∈ D.arc j, D.arc j ∩ Ioi s ⊆ U := by
    rw [(D.arcBegin_eq_and_arcEnd_eq j).2]
    exact fun U hU => exists_inter_Ioi_subset D.puncture_strictMono hU
  have hS : IsOpen (D.arc j) := isOpen_arcBetween D.puncture j
  set e : ℝ × ℝ → Fin 2 → ℝ := fun v => ![v.1, v.2]
  have he : Continuous e := by fun_prop
  have key {a b : ℤ} (h : D.HasArcClass N coord j (.ofAdd (a, b))) (δ)
      (hδ : RunsAlong D.toFun (D.arc j) δ) :
      cls ℤ ((ray hN (coord (D.arcSource j).1 (D.arcSource j).2)).trans
        (δ.trans (ray hN (coord (D.arcTarget j).1 (D.arcTarget j).2)).symm)) =
          a • cls ℤ (longitude hN) + b • cls ℤ (meridian hN) := by
    obtain ⟨-, -, L, hL, hl, h0, h1⟩ := h
    have h2 := hδ.changesBy hN hS hF hG (L := e ∘ L) (he.comp_continuousOn hL) hl
      ((he.tendsto _).comp h0) ((he.tendsto _).comp h1)
    have h3 := (changesBy_ray hN _).trans hN (h2.trans hN (changesBy_ray hN _).symm)
    refine cls_eq_of_changesBy hN (A := ![a, b]) ?_
    convert h3 using 1
    ext l
    fin_cases l <;> simp [e] <;> ring
  refine ⟨key, fun h => ?_⟩
  -- the arc has some class
  obtain ⟨Q, hQ⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, Q, hQ, hp⟩
  obtain ⟨F, hF'⟩ := S.exists_isChordFraming hc
  obtain ⟨A, hA⟩ := (D.isFramedDisc hF').exists_hasClasses D.puncture_strictMono
  have hB := D.hasArcClass_of_hasClasses hc hF' hA j fun t ht e => by
    obtain ⟨s, hs⟩ := hj t ht
    exact hp s (hs.trans e)
  -- and there is a path along it
  obtain ⟨δ, hδ⟩ : ∃ δ : Path (point hN (coord (D.arcSource j).1 (D.arcSource j).2).1
      (coord (D.arcSource j).1 (D.arcSource j).2).2)
      (point hN (coord (D.arcTarget j).1 (D.arcTarget j).2).1
        (coord (D.arcTarget j).1 (D.arcTarget j).2).2), RunsAlong D.toFun (D.arc j) δ := by
    obtain ⟨-, -, L, hL, hl, h0, h1⟩ := hB
    have hΦ := ConeDisc.isAngleMap_torusPoint hN
    have hf := hΦ.continuous.comp he
    obtain ⟨s, hs, -⟩ := hF univ univ_mem
    refine exists_runsAlong hS (ordConnected_arcBetween D.puncture j) ⟨s, hs⟩ hF hG
      (f := fun s => ((D.toFun s).1, direction (D.toFun s))) (fun _ => rfl)
      ((hf.comp_continuousOn hL).congr fun s hs => (hl s hs).symm)
      (fun s hs => hl s hs ▸ torusPoint_mem hN _ _)
      (((hf.tendsto _).comp h0).congr' (mem_of_superset (D.arc_mem_arcBegin j) hl))
      ((((hf.tendsto _).comp h1).congr' (mem_of_superset (D.arc_mem_arcEnd j) hl)).trans_eq
        (congrArg (fun x : unitConormal K => 𝓝 (x : Phase)) ((point_eq_iff hN).2 ⟨?_, ?_⟩)))
    · exact Circle.exp_eq_exp.2 ⟨A j 0, by simp [e]; ring⟩
    · exact Circle.exp_eq_exp.2 ⟨A j 1, by simp [e]; ring⟩
  have := eq_of_cls_eq hN (A := ![a, b]) (B := ![A j 0, A j 1])
    ((h δ hδ).symm.trans (key hB δ hδ))
  rwa [show a = A j 0 from congrFun this 0, show b = A j 1 from congrFun this 1]

end LinkDisc

end KnotContact

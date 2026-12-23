/-
Weights of discs for a dual field and weights by frames.
-/
import Canon.Lemmas.KnotContact.DualField.Existence
import Canon.Lemmas.KnotContact.DualField.Parts
import Canon.Lemmas.KnotContact.DualField.Weight
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Classes

/-!
# Weights for a dual field

The weight of a disc for a dual field is given by its weight for frames along the chords, if these
frames are adapted to the field: the intersection number is the sum of the exponents for frames.  So
discs of a class have the same weight, and a knot with nondegenerate chords has a dual field that is
transverse to countably many discs.

## Main results

* `KnotContact.IsDualField.exists_framedPaths`: weights for a dual field are weights by frames.
* `KnotContact.exists_isDualField`: existence of dual fields.
-/

open Function Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space} {w : Space → Space}

theorem IsSeifertNormal.exists_linkCoordinates (hN : IsSeifertNormal K N) :
    ∃ (p : Space) (S : LinkCoordinates K p), S.normal = N := by
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 ((K.periodic 0).compact_of_continuous
    Real.two_pi_pos.ne' (K.contDiff 0).continuous).ne_univ
  exact ⟨p, ⟨N, hN, R, hR, fun s h => hp ⟨s, h⟩⟩, rfl⟩

/-- **Weights for a dual field are weights by frames.**  The intersection number with the rays is
the sum of the three exponents for frames. -/
theorem IsDualField.exists_framedPaths (hw : IsDualField K w) (hN : IsSeifertNormal K N)
    (path : ∀ c, CappingCoord K N c) :
    ∃ framed : ∀ c, FramedPath K N c, (∀ c, (framed c).toCappingCoord = path c) ∧
      ∀ {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J) (m : Fin 3 → ℤ),
        Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) D.interior (rays w) →
          (D.HasWeight hN path hw m ↔ D.HasFramedWeight hN framed m) := by
  obtain ⟨p, S, rfl⟩ := hN.exists_linkCoordinates
  obtain ⟨framed, h1, h2⟩ := S.exists_framedPaths hw.contDiff hw.ne_zero hw.2.2.1
    hw.reebFlow_notMem hw.lk_eq (fun c => (path c).torusPoint_start)
    fun c => (path c).torusPoint_finish
  have h3 (c) : (framed c).toCappingCoord = path c := by
    have key (γ γ' : CappingCoord K S.normal c) (h : γ.startCoord = γ'.startCoord)
        (h' : γ.finishCoord = γ'.finishCoord) : γ = γ' := by
      cases γ
      cases γ'
      cases h
      cases h'
      rfl
    exact key _ _ (h1 c).1 (h1 c).2
  refine ⟨framed, h3, fun D m hT => ?_⟩
  obtain ⟨A, hA⟩ := (D.isFramedDisc S framed).exists_hasClasses D.puncture_strictMono
  obtain ⟨h4, h5⟩ := D.hasFramedWeight_of_hasClasses S framed hA
  have h6 : intersectionNumber
      (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (-(lineOrientation.prod lineOrientation)))
      (Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
      (Orientation.ofModel 𝓘(ℝ, Phase) (-(spaceOrientation.prod spaceOrientation)))
      D.interior (rays w) = ∑ j, A j 0 + ∑ j, A j 1 + ∑ j, A j 2 := by
    have h := h2 D hA hT
    simp only [orientation_spaceBasis, Fin.sum_univ_three, Finset.sum_add_distrib] at h
    exact (intersectionNumber_neg_left _ _ _ _ _).trans
      ((congrArg Neg.neg (intersectionNumber_neg_target _ _ _ _ _)).trans ((neg_neg _).trans h))
  rw [funext h3] at h4
  constructor
  · rintro ⟨⟨B, hB, hm⟩, -, hn⟩
    have h7 : m = fun l => ∑ j, A j l := by
      obtain rfl := hasArcClasses_eq D hB h4
      have h8 : m 0 = ∑ j, A j 0 := hm 0
      have h9 : m 1 = ∑ j, A j 1 := hm 1
      have h10 := hn.symm.trans h6
      funext l
      match l with
      | 0 => exact h8
      | 1 => exact h9
      | 2 => linarith
    exact (congrArg (D.HasFramedWeight hN framed) h7).mpr h5
  · intro h
    have h7 : m = fun l => ∑ j, A j l := hasFramedWeight_eq D h h5
    have h8 : m 0 = ∑ j, A j 0 := congrFun h7 0
    have h9 : m 1 = ∑ j, A j 1 := congrFun h7 1
    have h10 : m 2 = ∑ j, A j 2 := congrFun h7 2
    refine ⟨⟨_, h4, fun l => ?_⟩, hT, h6.trans (by linarith)⟩
    match l with
    | 0 => exact h8
    | 1 => exact h9

/-- **Dual fields exist**, with rays transverse to countably many discs. -/
theorem exists_isDualField (hK : HasNondegenerateChords K) {ι : Type*} [Countable ι]
    {J : ι → Phase → Phase →L[ℝ] Phase} (D : ∀ i, ConeDisc K (J i)) :
    ∃ w, IsDualField K w ∧ ∀ i,
      Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (D i).interior (rays w) := by
  obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ :=
    exists_field_transverse hK fun i => (D i).contDiff_interior
  exact ⟨w, ⟨h1, h2, h3, fun c τ _ ⟨b, hb⟩ => h4 c τ b hb.symm, h5⟩, h6⟩

end KnotContact

import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Links2.Proofs.Diagram.Curl
import Canon.Lemmas.Links2.Proofs.Diagram.Removal
import Canon.Lemmas.Links2.Proofs.Diagram.Triangle

/-!
# Single Reidemeister moves of codes

A move of the proofs, `Canon.UnorientedDiagram.PlanarStep R`, relates two codes that are isomorphic
to planar codes related by `R`, in one order or the other. For the relations `R` of the Reidemeister
moves these are the official moves between the labelled codes.

## Main results

* `Published2.Links.Diagram.isOmega1_iff`, `isOmega2_iff`, `isOmega3_iff_planarStep`,
  `isFOmega1_iff`: the moves of the first, second and third kind and the framed first move.
* `Published2.Links.Diagram.isReidemeisterMove_iff`: one move of any kind between planar codes.
* `Published2.Links.Diagram.reidemeisterStep_iff`: one move of any kind between any two codes.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD
open Canon (UnorientedDiagram)
open Canon.UnorientedDiagram (PlanarStep)

section Transport

variable {L L₁ K : UnorientedDiagram}

/-- The code that is left when crossings are erased changes by half turns. -/
private theorem isIso_rotate_half (b : Fin K.numCrossings → Bool) :
    (K.rotate fun c => if b c then 2 else 0).IsIso K :=
  (isIso_rotate_of_even K fun c => by cases b c <;> simp).symm

/-- The edges of an isomorphic code. -/
private theorem edge_of_isIso {σ : Fin L.numCrossings ≃ Fin L₁.numCrossings}
    {ρ : Fin L.numCrossings → Bool}
    (hσ : ∀ x : Fin L.numCrossings × Fin 4,
      (σ (L.edge x).1, (L.edge x).2 + if ρ (L.edge x).1 then 2 else 0) =
        L₁.edge (σ x.1, x.2 + if ρ x.1 then 2 else 0))
    {c d : Fin L.numCrossings} {s t : Fin 4} (h : L.edge (c, s) = (d, t)) :
    L₁.edge (σ c, s + if ρ c then 2 else 0) = (σ d, t + if ρ d then 2 else 0) := by
  have h' := hσ (c, s)
  rw [h] at h'
  exact h'.symm

/-- A kink can be taken out of an isomorphic code. -/
theorem exists_isReidemeisterOne (h : L.IsIso L₁) (hR : L.IsReidemeisterOne K) :
    ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ L₁.IsReidemeisterOne K₁ := by
  obtain ⟨hl, σ, ρ, hσ⟩ := h
  obtain ⟨c, s, e, hk, he⟩ := hR
  have h := isErasure_of_isIso he hl σ ρ hσ
  rw [Finset.map_singleton] at h
  exact ⟨_, isIso_rotate_half _, σ c, s + if ρ c then 2 else 0, _,
    (edge_of_isIso hσ hk).trans (Prod.ext rfl (add_right_comm _ _ _)), h⟩

/-- Two opposite kinks can be taken out of an isomorphic code. -/
theorem exists_isFramedReidemeisterOne (h : L.IsIso L₁) (hR : L.IsFramedReidemeisterOne K) :
    ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ L₁.IsFramedReidemeisterOne K₁ := by
  obtain ⟨hl, σ, ρ, hσ⟩ := h
  obtain ⟨c, d, s, t, e, hne, hk, hk', hcd, ho, he⟩ := hR
  have h := isErasure_of_isIso he hl σ ρ hσ
  rw [Finset.map_insert, Finset.map_singleton] at h
  have hpar : ∀ (s t : Fin 4) (a b : Bool), (s : ℕ) % 2 ≠ (t : ℕ) % 2 →
      ((s + if a then 2 else 0 : Fin 4) : ℕ) % 2 ≠ ((t + if b then 2 else 0 : Fin 4) : ℕ) % 2 := by
    decide
  refine ⟨_, isIso_rotate_half _, σ c, σ d, s + if ρ c then 2 else 0, t + if ρ d then 2 else 0, _,
    σ.injective.ne hne, (edge_of_isIso hσ hk).trans (Prod.ext rfl (add_right_comm _ _ _)),
    (edge_of_isIso hσ hk').trans (Prod.ext rfl (add_right_comm _ _ _)), ?_, hpar _ _ _ _ ho, h⟩
  rw [add_right_comm, edge_of_isIso hσ hcd, add_right_comm]

/-- A removable bigon can be taken out of an isomorphic code. -/
theorem exists_isReidemeisterTwo (h : L.IsIso L₁) (hR : L.IsReidemeisterTwo K) :
    ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ L₁.IsReidemeisterTwo K₁ := by
  obtain ⟨hl, σ, ρ, hσ⟩ := h
  obtain ⟨c, d, s, t, e, ⟨hne, hcd, hdc, ho⟩, he⟩ := hR
  have h := isErasure_of_isIso he hl σ ρ hσ
  rw [Finset.map_insert, Finset.map_singleton] at h
  have hpar : ∀ (s t : Fin 4) (a b : Bool), (s : ℕ) % 2 = (t : ℕ) % 2 →
      ((s + if a then 2 else 0 : Fin 4) : ℕ) % 2 = ((t + if b then 2 else 0 : Fin 4) : ℕ) % 2 := by
    decide
  refine ⟨_, isIso_rotate_half _, σ c, σ d, s + if ρ c then 2 else 0, t + if ρ d then 2 else 0, _,
    ⟨σ.injective.ne hne, edge_of_isIso hσ hcd, ?_, hpar _ _ _ _ ho⟩, h⟩
  rw [add_right_comm, edge_of_isIso hσ hdc, add_right_comm]

/-- A triangle can be slid in an isomorphic planar code. -/
theorem exists_isReidemeisterThree (hL : L.IsPlanar) (hK : K.IsPlanar) (h : L.IsIso L₁)
    (hR : L.IsReidemeisterThree K) :
    ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ L₁.IsReidemeisterThree K₁ := by
  have hL₁ := h.isPlanar_iff.1 hL
  obtain ⟨e, q, he⟩ := (iso_iff _ _).1 (h.iso_ofUnoriented hL hL₁)
  obtain ⟨e', q', he'⟩ := (iso_iff _ _).1 (Iso.refl (ofUnoriented K hK))
  refine (isOmega3_iff_isReidemeisterThree hL₁ hK).1 ?_
  exact ((isOmega3_iff_isReidemeisterThree hL hK).2 ⟨K, UnorientedDiagram.isIso_refl K, hR⟩).imp
    (fun h => FlipsTriangle.comp_isIsoVia h he he') fun h => FlipsTriangle.comp_isIsoVia h he' he

end Transport

/-- If a relation `R` of the proofs is, up to isomorphism of the second code, the official relation
`A` in the other order, then a planar step by `R` is a step by `A` in one of the two orders. -/
theorem planarStep_iff {R : UnorientedDiagram → UnorientedDiagram → Prop} {A : PD → PD → Prop}
    (hA : ∀ {L K : UnorientedDiagram} (hL : L.IsPlanar) (hK : K.IsPlanar),
      A (ofUnoriented K hK) (ofUnoriented L hL) ↔ ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ R L K₁)
    (hR : ∀ {L L₁ K : UnorientedDiagram}, L.IsPlanar → K.IsPlanar → L.IsIso L₁ → R L K →
      ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ R L₁ K₁)
    {D D' : UnorientedDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    A (ofUnoriented D hD) (ofUnoriented D' hD') ∨ A (ofUnoriented D' hD') (ofUnoriented D hD) ↔
      PlanarStep R D D' := by
  constructor
  · rintro (h | h)
    · obtain ⟨K, hK, h⟩ := (hA hD' hD).1 h
      exact ⟨K, D', hK.symm, UnorientedDiagram.isIso_refl D', hK.isPlanar_iff.2 hD, hD', Or.inr h⟩
    · obtain ⟨K, hK, h⟩ := (hA hD hD').1 h
      exact ⟨D, K, UnorientedDiagram.isIso_refl D, hK.symm, hD, hK.isPlanar_iff.2 hD', Or.inl h⟩
  · rintro ⟨D₁, D₂, h₁, h₂, hD₁, hD₂, h | h⟩
    · obtain ⟨K, hK, h⟩ := hR hD₁ hD₂ h₁.symm h
      exact Or.inr ((hA hD hD').2 ⟨K, hK.trans h₂.symm, h⟩)
    · obtain ⟨K, hK, h⟩ := hR hD₂ hD₁ h₂.symm h
      exact Or.inl ((hA hD' hD).2 ⟨K, hK.trans h₁.symm, h⟩)

/-- A planar step by one of two relations is a planar step by the first or one by the second. -/
theorem planarStep_or {R S : UnorientedDiagram → UnorientedDiagram → Prop}
    {D D' : UnorientedDiagram} :
    PlanarStep (fun E E' => R E E' ∨ S E E') D D' ↔ PlanarStep R D D' ∨ PlanarStep S D D' := by
  simp only [PlanarStep, ← exists_or, ← and_or_left, or_or_or_comm]

variable {D D' : UnorientedDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- Two planar codes differ by an official first move exactly when a kink is taken out of one of
them, up to isomorphism, to get the other. -/
theorem isOmega1_iff : (ofUnoriented D hD).IsOmega1 (ofUnoriented D' hD') ↔
    PlanarStep UnorientedDiagram.IsReidemeisterOne D D' :=
  planarStep_iff (A := fun P Q => ∃ positive, AddsCurl positive P Q) exists_addsCurl_iff
    (fun _ _ => exists_isReidemeisterOne) hD hD'

/-- The official framed first move is that of the proofs. -/
theorem isFOmega1_iff : (ofUnoriented D hD).IsFOmega1 (ofUnoriented D' hD') ↔
    PlanarStep UnorientedDiagram.IsFramedReidemeisterOne D D' :=
  planarStep_iff addsTwoCurls_iff (fun _ _ => exists_isFramedReidemeisterOne) hD hD'

/-- The official second move is that of the proofs. -/
theorem isOmega2_iff : (ofUnoriented D hD).IsOmega2 (ofUnoriented D' hD') ↔
    PlanarStep UnorientedDiagram.IsReidemeisterTwo D D' :=
  (and_iff_left (sameGenus _ _)).trans
    (planarStep_iff addsBigon_iff (fun _ _ => exists_isReidemeisterTwo) hD hD')

/-- The official third move is that of the proofs. -/
theorem isOmega3_iff_planarStep : (ofUnoriented D hD).IsOmega3 (ofUnoriented D' hD') ↔
    PlanarStep UnorientedDiagram.IsReidemeisterThree D D' :=
  (or_iff_right_of_imp Or.symm).symm.trans
    (planarStep_iff (A := fun P Q => Q.IsOmega3 P) isOmega3_iff_isReidemeisterThree
      exists_isReidemeisterThree hD hD')

/-- **One Reidemeister move.** Two planar codes differ by one official Reidemeister move exactly
when they differ by one in the sense of the proofs. -/
theorem isReidemeisterMove_iff : (ofUnoriented D hD).IsReidemeisterMove (ofUnoriented D' hD') ↔
    D.ReidemeisterStep D' := by
  rw [IsReidemeisterMove, isOmega1_iff, isOmega2_iff, isOmega3_iff_planarStep, ← planarStep_or,
    ← planarStep_or, UnorientedDiagram.ReidemeisterStep]

/-- For any two codes, planar or not: they differ by one Reidemeister move in the sense of the
proofs exactly when both are planar and the labelled codes differ by one official move. -/
theorem reidemeisterStep_iff (D D' : UnorientedDiagram) : D.ReidemeisterStep D' ↔
    ∃ (hD : D.IsPlanar) (hD' : D'.IsPlanar),
      (ofUnoriented D hD).IsReidemeisterMove (ofUnoriented D' hD') := by
  refine ⟨fun h => ?_, fun ⟨hD, hD', h⟩ => (isReidemeisterMove_iff hD hD').1 h⟩
  obtain ⟨D₁, D₂, h₁, h₂, p₁, p₂, -⟩ := id h
  exact ⟨h₁.isPlanar_iff.2 p₁, h₂.isPlanar_iff.2 p₂, (isReidemeisterMove_iff _ _).2 h⟩

end Published2.Links.Diagram

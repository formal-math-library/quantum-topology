import Canon.Lemmas.Links3.Proofs.ChordDiagram.FourTerm
import Canon.Lemmas.Links3.Proofs.ChordDiagram.LineChords
import Canon.Lemmas.Links3.Proofs.ChordDiagram.WeightSystems

/-!
# Chord diagrams on the circle modulo the four-term relations

Chord diagrams with `n` chords on the circle are spelled in words whose letters are numbered chords,
in Gauss codes, or as linear chord diagrams that are closed up. Corresponding diagrams satisfy the
same four-term relations, so the functions that respect these relations and the spaces of diagrams
modulo the relations agree.

## Main results

* `Published3.Links.FramedFourTerm.framedChordSpace_agreement`: the spaces of chord diagrams.
* `Published3.Links.FramedFourTerm.satisfiesFourTerm_iff`: the functions that satisfy the relations.
* `Published3.Links.FramedFourTerm.map_fourTermSubmodule`: the spans of the relations.
-/

noncomputable section

namespace Published3.Links.FramedFourTerm

open SharedLemmasB.ChordCodes
open Canon.FiniteType (FramedChordSpace Skeleton SatisfiesFourTerm)
open ChordDiagram (OnCircles IsCode otherEquiv)

variable (R : Type*) [CommRing R] (n : ℕ)

/-- **The spaces of chord diagrams on the circle agree**, diagram by diagram. -/
theorem framedChordSpace_agreement :
    ∃ e : FramedChordSpace R (Skeleton.circles 1) n ≃ₗ[R] ChordDiagram.FramedSpace R n,
      ∀ D, e (FramedChordSpace.ofDiagram R D) =
        ChordDiagram.FramedSpace.of R n (otherEquiv 1 n D) :=
  ⟨CircleChords.circleEquiv R n, CircleChords.circleChordSpace_agreement R n⟩

variable {R n}

/-- All the places at which the moving foot may be put in give the same number of chords. -/
theorem order_insertAt {w : Fin 1 → List ℕ} {i b : ℕ} (hi : i ≤ (w 0).length)
    (h : ChordDiagram.IsCode (ChordDiagram.insertAt w 0 i b)) :
    (OnCircles.mk _ h).order = ((w 0).length + 1) / 2 := by
  rw [OnCircles.order_mk, Fin.sum_univ_one, ChordDiagram.insertAt, Function.update_self,
    List.length_insertIdx_of_le_length hi]

/-- The functions that satisfy the official four-term relations are the weight systems. -/
theorem satisfiesFourTermRelations_iff {f : {D : OnCircles 1 // D.order = n} → R} :
    ChordDiagram.SatisfiesFourTermRelations f ↔ f ∈ ChordDiagram.weightSystem R n := by
  have hf (D : {D : OnCircles 1 // D.order = n}) : ChordDiagram.extendByZero R n f D.1 = f D :=
    dif_pos D.2
  refine ⟨fun h x hx => LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hx), ?_⟩
  · rintro _ ⟨w, a, b, c, d, i, j, h₁, h₂, h₃, h₄, hi, hj, hne, rfl⟩
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain rfl : d = 0 := Subsingleton.elim _ _
    have hi' := (List.getElem?_eq_some_iff.1 hi).1
    have hj' := (List.getElem?_eq_some_iff.1 hj).1
    have o₁ := order_insertAt hi'.le h₁
    have o₂ := order_insertAt hi' h₂
    have o₃ := order_insertAt hj'.le h₃
    have o₄ := order_insertAt hj' h₄
    by_cases hn : ((w 0).length + 1) / 2 = n
    · simpa [← hf] using h ⟨_, o₁.trans hn⟩ ⟨_, o₂.trans hn⟩ ⟨_, o₃.trans hn⟩ ⟨_, o₄.trans hn⟩
        ⟨w, a, b, i, j, h₁, h₂, h₃, h₄, hi, hj, by simpa using hne, rfl, rfl, rfl, rfl⟩
    · simp [ChordDiagram.extendByZero, o₁, o₂, o₃, o₄, hn]
  · rintro h D₁ D₂ D₃ D₄ ⟨w, a, b, i, j, h₁, h₂, h₃, h₄, hi, hj, hne, e₁, e₂, e₃, e₄⟩
    have := h _ (Submodule.subset_span
      ⟨w, a, b, 0, 0, i, j, h₁, h₂, h₃, h₄, hi, hj, by simpa using hne, rfl⟩)
    simpa [← hf, e₁, e₂, e₃, e₄] using this

/-- **The four-term relations for functions agree.** A function of the chord diagrams with `n`
chords on the circle satisfies the official relations exactly if the corresponding function of the
diagrams given by words satisfies the relations of the proofs. -/
theorem satisfiesFourTerm_iff {f : {D : OnCircles 1 // D.order = n} → R} :
    SatisfiesFourTerm (f ∘ otherEquiv 1 n) ↔ ChordDiagram.SatisfiesFourTermRelations f := by
  rw [satisfiesFourTermRelations_iff, ← WeightSystem.comp_mem_framedWeightSystems_iff,
    Canon.FiniteType.mem_framedWeightSystems]

variable (R n)

/-- Linear chord diagrams that are cuts of one circle have the same closure. -/
theorem closure_eq_of_isCutShift {D E : LinearChordDiagram} (h : LinearChordDiagram.IsCutShift D E) :
    FourTerm.closure D = FourTerm.closure E := by
  have hD := reads_namedWord D.isNaming_min
  have hE := hD.isCutShift_iff.1 h
  rw [← FourTerm.mk_eq_closure hD hD.isCode, ← FourTerm.mk_eq_closure hE hE.isCode]
  exact (OnCircles.mk_eq_of_isRotated hD.isCode hE.isCode fun c => ⟨1, rfl⟩).symm

/-- The diagram on the circle of a class of linear chord diagrams that close up to it. -/
def closureClass : ChordDiagram → OnCircles 1 :=
  Quot.lift FourTerm.closure fun _ _ => closure_eq_of_isCutShift

/-- The class of linear chord diagrams has as many chords as the diagram on the circle. -/
theorem degree_ofCode (D : OnCircles 1) : (ofCode D).degree = D.order := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  obtain ⟨E, hE⟩ := exists_reads hw
  rw [ofCode_mk hE hw, hE.order_mk hw]
  rfl

/-- Closing up and cutting open are inverse to each other. -/
theorem closureClass_ofCode (D : OnCircles 1) : closureClass (ofCode D) = D := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  obtain ⟨E, hE⟩ := exists_reads hw
  rw [ofCode_mk hE hw, FourTerm.mk_eq_closure hE hw]
  rfl

/-- Cutting open and closing up are inverse to each other. -/
theorem ofCode_closureClass (C : ChordDiagram) : ofCode (closureClass C) = C := by
  induction C using Quot.ind with | _ D =>
  exact ofCode_mk (reads_namedWord D.isNaming_min) (reads_namedWord D.isNaming_min).isCode

/-- The chord diagrams with `n` chords on the circle, given by words and by closed linear diagrams.
-/
def diagramEquiv :
    Canon.FiniteType.ChordDiagram (Skeleton.circles 1) n ≃ {C : ChordDiagram // C.degree = n} :=
  (otherEquiv 1 n).trans
    { toFun D := ⟨ofCode D.1, (degree_ofCode _).trans D.2⟩
      invFun C := ⟨closureClass C.1, by rw [← degree_ofCode, ofCode_closureClass, C.2]⟩
      left_inv D := Subtype.ext (closureClass_ofCode D.1)
      right_inv C := Subtype.ext (ofCode_closureClass C.1) }

/-- The linear combinations of the chord diagrams with `n` chords on the circle, given by words and
by closed linear diagrams. -/
def combinationEquiv : (Canon.FiniteType.ChordDiagram (Skeleton.circles 1) n →₀ R) ≃ₗ[R]
    ({C : ChordDiagram // C.degree = n} →₀ R) :=
  Finsupp.domLCongr (diagramEquiv n)

/-- The isomorphism of the spaces of chord diagrams is that of the bijection of the diagrams. -/
theorem circleEquiv_mk (x : Canon.FiniteType.ChordDiagram (Skeleton.circles 1) n →₀ R) :
    LineChords.circleEquiv n R (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (combinationEquiv R n x) := by
  refine LinearMap.congr_fun (f := (LineChords.circleEquiv n R).toLinearMap ∘ₗ Submodule.mkQ _)
    (g := Submodule.mkQ _ ∘ₗ (combinationEquiv R n).toLinearMap)
    (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_) x
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  obtain ⟨E, hE⟩ := exists_reads (ChordDiagram.isCode_otherWords v)
  have h : (diagramEquiv n (.mk v)).1 = .mk E := ofCode_mk hE (ChordDiagram.isCode_otherWords v)
  have hn : E.degree = n := (congrArg ChordDiagram.degree h).symm.trans (diagramEquiv n (.mk v)).2
  refine (LineChords.circleEquiv_mk n R hE hn).trans (congrArg Submodule.Quotient.mk ?_)
  refine Eq.trans ?_ (Finsupp.domLCongr_single _ _ _).symm
  exact congrArg (Finsupp.single · 1) (Subtype.ext h.symm)

/-- **The spans of the four-term relations agree.** -/
theorem map_fourTermSubmodule :
    (Canon.FiniteType.fourTermSubmodule R (Skeleton.circles 1) n).map
        (combinationEquiv R n).toLinearMap = ChordDiagram.fourTermRelators R n := by
  have key : ∀ x, x ∈ Canon.FiniteType.fourTermSubmodule R (Skeleton.circles 1) n ↔
      combinationEquiv R n x ∈ ChordDiagram.fourTermRelators R n := fun x => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero, ← circleEquiv_mk]
    exact (LineChords.circleEquiv n R).map_eq_zero_iff.symm
  ext y
  obtain ⟨x, rfl⟩ := (combinationEquiv R n).surjective y
  rw [← key]
  exact (combinationEquiv R n).injective.mem_set_image

end Published3.Links.FramedFourTerm

/-
The operator of a chord diagram in a representation of a Lie superalgebra, computed along a word.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.DoubleOccurrence
import Canon.Lemmas.Links2.Proofs.LieSuper.UniversalWeight
import Canon.Published2.LieSuper.ChordOperator

/-!
# The product along a chord word in the two parts of the library

The proofs read a chord diagram on the circle as a word, in which every chord stands at the places
of its two ends, and multiply along the word in a representation of a metrised Lie superalgebra,
with the Casimir tensor at every chord.  The official operator of a chord diagram is the image of
the universal weight system in a representation by matrices.

The chord words are the words of the chord diagrams, the representations by matrices are those on
super vector spaces with a homogeneous basis, and the matrix of the product along a word is the
official operator of its diagram.

## Main definitions and results

* `Published2.Links.SuperLie.ofChordWord`, `Published2.Links.SuperLie.exists_ofChordWord_eq`: the
  chord diagram of a chord word.
* `Published2.Links.SuperLie.isRepresentation_toMatrix`,
  `Published2.Links.SuperLie.exists_representation`: representations and representations by
  matrices.
* `Published2.Links.SuperLie.toMatrix_chordProduct`: the two operators agree.
-/

noncomputable section

namespace Published2.Links.SuperLie

open Module
open Canon.FiniteType (SuperGrading IsChordWord)
open Links.ChordDiagram (isChordWord_iff)

section Word

variable {α : Type*} [DecidableEq α] {m : ℕ} {w : Fin m → α}

/-- The letters of a word, named by their first places. -/
def placeWord (w : Fin m → α) : List ℕ :=
  List.ofFn fun k => (List.ofFn w).idxOf (w k)

theorem idxOf_eq_iff (w : Fin m → α) (j k : Fin m) :
    (List.ofFn w).idxOf (w j) = (List.ofFn w).idxOf (w k) ↔ w j = w k :=
  List.idxOf_inj (List.mem_ofFn.2 ⟨j, rfl⟩)

theorem isDoubleOccurrence_placeWord (hw : IsChordWord w) :
    Published2.ChordDiagram.IsDoubleOccurrence (placeWord w) := by
  refine isChordWord_iff.1 fun k => ?_
  simpa only [idxOf_eq_iff] using hw k

theorem isCode_placeWord (hw : IsChordWord w) :
    ChordDiagram.IsCode fun _ : Fin 1 => placeWord w := fun _ a ha => by
  simpa using isDoubleOccurrence_placeWord hw a ha

/-- The **chord diagram of a chord word**: its chords join the places with equal letters. -/
def ofChordWord (w : Fin m → α) (hw : IsChordWord w) : ChordDiagram.OnCircles 1 :=
  ChordDiagram.OnCircles.mk _ (isCode_placeWord hw)

/-- Every chord diagram on one circle is the diagram of a chord word. -/
theorem exists_ofChordWord_eq (D : ChordDiagram.OnCircles 1) :
    ∃ (m : ℕ) (w : Fin m → ℕ) (hw : IsChordWord w), ofChordWord w hw = D := by
  obtain ⟨_, l, hl, rfl⟩ := D
  have hl' : ∀ a ∈ l 0, (l 0).count a = 2 := fun a ha => by simpa using hl 0 a ha
  refine ⟨(l 0).length, (l 0).get, Canon.FiniteType.isChordWord_get hl', ?_⟩
  refine Eq.trans ?_ (ChordDiagram.OnCircles.mk_map hl (fun a => (l 0).idxOf a) fun a ha b _ h =>
    (List.idxOf_inj (by simpa [ChordDiagram.flat] using ha)).1 h)
  refine Subtype.ext (congrArg ChordDiagram.codes (funext fun c => ?_))
  rw [Subsingleton.elim c 0, placeWord, List.ofFn_get]
  exact (List.map_ofFn (g := fun a => (l 0).idxOf a)).symm.trans (congrArg _ (List.ofFn_get _))

end Word

variable {K L V κ : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  [Fintype κ] [DecidableEq κ] {g : Canon.FiniteType.LieSuperalgebra K L} {G : SuperGrading K V}
  {ε : κ → ZMod 2} {v : Basis κ K V}

/-- The matrices of a representation in a homogeneous basis are an official representation. -/
theorem isRepresentation_toMatrix (hv : ∀ i, v i ∈ G.part (ε i)) (ρ : g.Representation G) :
    (toOfficial g).IsRepresentation ε
      ((LinearMap.toMatrixAlgEquiv v).toLinearMap ∘ₗ ρ.toLinearMap) := by
  refine ⟨fun i x hx a b hab => ?_, fun i j x y hx hy => ?_⟩
  · refine (LinearMap.toMatrixAlgEquiv_apply v _ a b).trans
      (Canon.FiniteType.IsHomogeneousBasis.repr_eq_zero hv (ρ.map_mem x hx _ _ (hv b)) fun h =>
        hab ?_)
    rw [h, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · refine (congrArg (LinearMap.toMatrixAlgEquiv v) (ρ.map_bracket x hx y hy)).trans ?_
    rw [map_sub, map_smul, map_mul, map_mul]
    rfl

/-- Every official representation by matrices consists of the matrices of a representation. -/
theorem exists_representation {ρ : L →ₗ[K] Matrix κ κ K} (h : (toOfficial g).IsRepresentation ε ρ) :
    ∃ (G : SuperGrading K (κ → K)) (r : g.Representation G),
      (∀ i, Pi.basisFun K κ i ∈ G.part (ε i)) ∧
        (LinearMap.toMatrixAlgEquiv (Pi.basisFun K κ)).toLinearMap ∘ₗ r.toLinearMap = ρ := by
  let P : ZMod 2 → Submodule K (κ → K) := fun i =>
    ⨅ a, ⨅ _ : ε a ≠ i, LinearMap.ker (LinearMap.proj a)
  have hP : ∀ i x, x ∈ P i ↔ ∀ a, ε a ≠ i → x a = 0 := fun i x => by simp [P]
  have h0 : ∀ k : ZMod 2, k ≠ 0 ∨ k ≠ 1 := by decide
  have h1 : ∀ k : ZMod 2, k ≠ 1 → k = 0 := by decide
  have h2 : ∀ i j k l : ZMod 2, k + l = i → l = j → k = j + i := by decide
  let e := (LinearMap.toMatrixAlgEquiv (Pi.basisFun K κ)).symm
  have he : ∀ M y a, e M y a = ∑ b, M a b * y b := fun M y a => by
    show Matrix.toLin (Pi.basisFun K κ) (Pi.basisFun K κ) M y a = _
    rw [Matrix.toLin_eq_toLin']
    rfl
  refine ⟨⟨P, Submodule.disjoint_def.2 fun x h3 h4 => funext fun a => ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x => Submodule.mem_sup.2
      ⟨fun a => if ε a = 0 then x a else 0, ?_, fun a => if ε a = 0 then 0 else x a, ?_, ?_⟩)⟩,
    ⟨e.toLinearMap ∘ₗ ρ, fun i x hx j y hy => (hP _ _).2 fun a ha => ?_, fun i j x hx y hy => ?_⟩,
    fun i => (hP _ _).2 fun a ha => ?_, LinearMap.ext fun x => ?_⟩
  · exact (h0 (ε a)).elim ((hP 0 x).1 h3 a) ((hP 1 x).1 h4 a)
  · exact (hP _ _).2 fun a ha => if_neg ha
  · exact (hP _ _).2 fun a ha => if_pos (h1 _ ha)
  · funext a
    by_cases ha : ε a = 0 <;> simp [ha]
  · refine (he _ _ _).trans (Finset.sum_eq_zero fun b _ => ?_)
    by_cases hb : ε b = j
    · rw [h.1 i x hx a b fun h3 => ha (h2 _ _ _ _ h3 hb), zero_mul]
    · rw [(hP j y).1 hy b hb, mul_zero]
  · refine (congrArg e (h.2 i j x y hx hy)).trans ?_
    rw [map_sub, map_smul, map_mul, map_mul]
    rfl
  · rw [Pi.basisFun_apply, Pi.single_eq_of_ne]
    rintro rfl
    exact ha rfl
  · exact (LinearMap.toMatrixAlgEquiv (Pi.basisFun K κ)).apply_symm_apply (ρ x)

variable [FiniteDimensional K L] {B : LinearMap.BilinForm K L} {α : Type*} [DecidableEq α] {m : ℕ}
  {w : Fin m → α}

/-- The product in the enveloping superalgebra sees only which letters of a word are equal. -/
theorem envelopingWordValue_placeWord (w : Fin m → α) :
    g.envelopingWordValue B (placeWord w).get = g.envelopingWordValue B w := by
  rw [placeWord, g.envelopingWordValue_eq rfl]
  have h : Canon.FiniteType.chordEnds (fun k => (List.ofFn w).idxOf (w k)) =
      Canon.FiniteType.chordEnds w := by
    ext q
    simp only [Canon.FiniteType.mem_chordEnds, idxOf_eq_iff]
  simp only [Canon.FiniteType.LieSuperalgebra.envelopingWordValue, Canon.FiniteType.crossingSign,
    Canon.FiniteType.chordCrossings, h]

/-- The product along a word in a representation is the image of that in the enveloping
superalgebra. -/
theorem envelopingMap_envelopingWordValue (hv : ∀ i, v i ∈ G.part (ε i)) (ρ : g.Representation G)
    (w : Fin m → α) :
    (isRepresentation_toMatrix hv ρ).envelopingMap (envelopingEquiv g (g.envelopingWordValue B w)) =
      LinearMap.toMatrixAlgEquiv v (ρ.chordProduct B w) := by
  rw [Canon.FiniteType.LieSuperalgebra.envelopingWordValue,
    Canon.FiniteType.LieSuperalgebra.Representation.chordProduct]
  simp only [map_sum, map_smul, map_list_prod, List.map_ofFn]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (congrArg List.prod (congrArg List.ofFn
    (funext fun k => ?_)))
  rw [Function.comp_apply, Function.comp_apply, envelopingEquiv_toEnvelopingAlgebra]
  exact _root_.LieSuper.UniversalEnveloping.lift_ι _ _ _

variable [CharZero K]

/-- The official universal weight system at the chord diagram of a code. -/
theorem coe_universalWeightSystem_mk {g : LieSuperalgebraB K L} (h : g.IsMetrized B)
    {l : Fin 1 → List ℕ} (hl : ChordDiagram.IsCode l) :
    (_root_.LieSuper.universalWeightSystem g B h (ChordDiagram.OnCircles.mk l hl) :
        _root_.LieSuper.UniversalEnveloping g) =
      _root_.LieSuper.universalWeightSystem.codeWeight g B h.nondegenerate (l 0) := by
  have hspec := Classical.choose_spec (ChordDiagram.OnCircles.mk l hl).2
  have hD : ChordDiagram.OnCircles.mk _ hspec.1 = ChordDiagram.OnCircles.mk _ hl :=
    Subtype.ext hspec.2
  have e := LieSuperalgebraB.closedUniversalWeightSystem_ofChordDiagram_mk h hspec.1
  rw [hD, LieSuperalgebraB.closedUniversalWeightSystem_ofChordDiagram_mk h hl] at e
  exact e.symm

/-- **The operators of a chord diagram agree**: for a metrised Lie superalgebra, a representation on
a super vector space with a homogeneous basis and a word of the ends of chords, the matrix of the
product along the word is the official operator of the chord diagram of the word.  The field has
characteristic zero, as the official notion asks. -/
theorem toMatrix_chordProduct (hv : ∀ i, v i ∈ G.part (ε i)) (hB : g.IsMetric B)
    (ρ : g.Representation G) (hw : IsChordWord w) :
    LinearMap.toMatrixAlgEquiv v (ρ.chordProduct B w) =
      LieSuper.chordOperator (isMetric_iff.1 hB) (isRepresentation_toMatrix hv ρ)
        (ofChordWord w hw) := by
  rw [LieSuper.chordOperator, ofChordWord, coe_universalWeightSystem_mk,
    ← envelopingEquiv_envelopingWordValue g hB _ (isDoubleOccurrence_placeWord hw),
    envelopingWordValue_placeWord, envelopingMap_envelopingWordValue hv]

end Published2.Links.SuperLie

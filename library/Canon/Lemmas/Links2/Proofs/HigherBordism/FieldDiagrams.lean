/-
The diagrams of framed and of coloured bordisms, in the proofs and officially.
-/
import Canon.Bordism.Higher.TangentialType
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Setting
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting
import Canon.Lemmas.Links2.Proofs.HigherBordism.Fields

/-!
# The diagrams of framed bordisms and of bordisms with coloured framings

The proofs about field theories use a diagram of framed bordisms that vary continuously with the
parameters, and diagrams of bordisms with fields.  For a space `X` one kind of fields are the
framings coloured by `X`: a framing together with a map to `X`.  They are the structures given by
the trivial vector bundle over `X`.

## Main results

* `Published2.Links.HigherBordism.continuousBord_agrees`: framed bordisms.
* `Published2.Links.HigherBordism.colouredFrameType_agrees`: curves with coloured framings.
-/

open Set CategoryTheory Opposite Simplicial Bundle Canon.Bordism HigherBord CobordismLow

noncomputable section

namespace Published2.Links.HigherBordism

/-- **The continuous framed bordisms.**  In every dimension `n` the natural map from the official
framed bordisms to the diagram `continuousBord n` of the proofs, which restricts smooth families to
the topological simplices, is at every level a bijection on vertices, which are the bordisms without
parameters, and a weak equivalence. -/
theorem continuousBord_agrees (n : ℕ) :
    ∃ f : PBordFrGamma n n ⟶ continuousBord n, f = framedComparison n ∧ ∀ m K,
      Function.Bijective (((f.app m).app K).app (op ⦋0⦌)) ∧
        HigherCat.IsWeakEquivalence ((f.app m).app K) :=
  ⟨framedComparison n, rfl, framedComparison_agrees n⟩

/-- The one-dimensional bordisms with fields are the case `n = 1` of the bordisms with fields.  For
classes of orthonormal frames of a vector bundle these are the official bordisms structured by the
bundle, by `Published2.Links.HigherBordism.strToFieldBord_agrees`. -/
theorem dimensionOne_fieldBord (D : FieldType 1) :
    DimensionOne.fieldBord D = Opens.fieldBord D :=
  rfl

section Colour

variable (n : ℕ) (X : Type) [TopologicalSpace X]

/-- Framings coloured by a space: a basis of the tangent space and a point of the space. -/
abbrev colouredFrames : FieldType n :=
  Opens.colouredType (frameType n n) (fun (_ : X) _ ↦ True) fun _ _ _ _ ↦ trivial

/-- The classes of orthonormal frames of the trivial bundle over `X` with tuples of vectors. -/
abbrev TrivialClass : Type :=
  Quotient (structureClassSetoid (n := n)
    (OrthonormalFrameB n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n)))))

variable {n X} in
/-- The vectors that correspond to the standard basis when the given vectors correspond to a
frame. -/
def standardVectors (p : OrthonormalFrameB n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) ×
    (Fin n → Canon.Bordism.Ambient n)) : (Fin n → Canon.Bordism.Ambient n) × X :=
  (Canon.frameSMul ((OrthonormalFrameB.trivialHomeomorph X n p.1).2)⁻¹ p.2, p.1.proj)

/-- The vectors at the standard basis and the point of `X` of a class. -/
def colourOfClass : C(TrivialClass n X, (Fin n → Canon.Bordism.Ambient n) × X) where
  toFun := Quotient.lift standardVectors fun x y ⟨g, h₁, h₂⟩ => by
    rw [standardVectors, standardVectors, ← h₁, ← h₂, OrthonormalFrameB.trivialHomeomorph_smul,
      mul_inv_rev, Canon.frameSMul_mul, ← Canon.frameSMul_mul g⁻¹, inv_mul_cancel,
      Canon.frameSMul_one]
    rfl
  continuous_toFun := by
    refine Continuous.quotient_lift (Continuous.prodMk (continuous_pi fun j => ?_)
      (OrthonormalFrameB.continuous_proj.comp continuous_fst)) _
    have h : Continuous fun p : OrthonormalFrameB n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) ×
        (Fin n → Canon.Bordism.Ambient n) =>
        ((((OrthonormalFrameB.trivialHomeomorph X n p.1).2)⁻¹ :
          Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
      continuous_subtype_val.comp (continuous_inv.comp (continuous_snd.comp
        ((OrthonormalFrameB.trivialHomeomorph X n).continuous.comp continuous_fst)))
    exact continuous_finsetSum _ fun i _ => (h.matrix_elem j i).smul
      ((continuous_apply i).comp continuous_snd)

/-- The class of vectors at the standard basis over a point of `X`. -/
def classOfColour : C((Fin n → Canon.Bordism.Ambient n) × X, TrivialClass n X) where
  toFun q := Quotient.mk _ ((OrthonormalFrameB.trivialHomeomorph X n).symm (q.2, 1), q.1)
  continuous_toFun := continuous_quotient_mk'.comp
    (((OrthonormalFrameB.trivialHomeomorph X n).symm.continuous.comp
      (continuous_snd.prodMk continuous_const)).prodMk continuous_fst)

theorem colourOfClass_classOfColour (q : (Fin n → Canon.Bordism.Ambient n) × X) :
    colourOfClass n X (classOfColour n X q) = q := by
  change standardVectors _ = q
  rw [standardVectors, Homeomorph.apply_symm_apply, inv_one, Canon.frameSMul_one]
  rfl

theorem classOfColour_colourOfClass (c : TrivialClass n X) :
    classOfColour n X (colourOfClass n X c) = c := by
  induction c using Quotient.inductionOn with | _ x =>
  refine Quotient.sound ⟨(OrthonormalFrameB.trivialHomeomorph X n x.1).2, ?_, ?_⟩
  · refine (OrthonormalFrameB.trivialHomeomorph X n).injective ?_
    rw [OrthonormalFrameB.trivialHomeomorph_smul, Homeomorph.apply_symm_apply, mul_one]
    rfl
  · change Canon.frameSMul _ (Canon.frameSMul _ x.2) = x.2
    rw [← Canon.frameSMul_mul, mul_inv_cancel, Canon.frameSMul_one]

/-- Bordisms with fields of classes of frames of the trivial bundle over `X` have framings coloured
by `X`. -/
def colouredMap : Opens.fieldBord (structureClassType n
    (OrthonormalFrameB n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))))) ⟶
      Opens.fieldBord (colouredFrames n X) :=
  Opens.fieldBordMap (colourOfClass n X) fun W c hc => by
    obtain ⟨h, hW⟩ := hc _ _ (classOfColour_colourOfClass n X c).symm
    exact ⟨⟨h, fun i => hW ▸ Submodule.subset_span (mem_range_self i)⟩, trivial⟩

/-- A framing coloured by `X` is the same as a class of frames of the trivial bundle over `X`. -/
theorem colouredMap_bijective (d : CobordismLow.Local.Index n) (L : SimplexCategoryᵒᵖ) :
    Function.Bijective (((colouredMap n X).app d).app L) := by
  have hinj : Function.Injective (colourOfClass n X) :=
    Function.LeftInverse.injective (g := classOfColour n X) (classOfColour_colourOfClass n X)
  refine ⟨Opens.fieldBordMap_injective _ _ hinj, fun σ => ?_⟩
  let τ : StructuredFamily (fieldStructure (colouredFrames n X)) d.1 (fun i => (d.2.unop i).len)
    L.unop := σ
  refine ⟨Opens.mapValue (classOfColour n X) τ fun p u v h => ?_, ?_⟩
  · obtain ⟨⟨hw, hW⟩, -⟩ :=
      (τ.str : TangentField (colouredFrames n X) τ.family.total).isAdmissible p
    obtain ⟨g, -, rfl⟩ := Quotient.exact h
    obtain ⟨hrank, hfin⟩ := τ.family.finrank_verticalTangent_total p.2
    have hspan := Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hW))
      ((finrank_span_eq_card hw).trans ((Fintype.card_fin n).trans hrank.symm))
    refine ⟨?_, (span_range_frameSMul _ _).trans hspan⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul,
      ← Set.finrank]
    exact linearIndependent_iff_card_eq_finrank_span.1 hw
  · exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' => colourOfClass_classOfColour n X _

/-- The official type of tangential structure of the framings coloured by `X`: the space `X` with
its trivial bundle. -/
def trivialType : TangentialType n where
  space := X
  bundle := .trivial ℝ X n

/-- The natural map from the official bordisms with a structure in the trivial bundle over `X` to
the bordisms with framings coloured by `X`: the coloured framing at a point is the point of `X` and
the preimage of the standard basis. -/
def colouredComparison : Functor.uncurry.obj
    (PBordStrGamma (EuclideanSpace ℝ (Fin n)) (trivialType n X).bundle.E n n) ⟶
      Opens.fieldBord (colouredFrames n X) :=
  let f := strToFieldBord (n := n) (Bundle.Trivial X (EuclideanSpace ℝ (Fin n)))
  f ≫ colouredMap n X

/-- The natural map to the bordisms with coloured framings is a bijection on vertices and a weak
equivalence at every index. -/
theorem colouredFrames_agrees (d : CobordismLow.Local.Index n) :
    Function.Bijective (((colouredComparison n X).app d).app (op ⦋0⦌)) ∧
      HigherCat.IsWeakEquivalence ((colouredComparison n X).app d) := by
  obtain ⟨h, h'⟩ := strToFieldBord_agrees (ζ := Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) d
  have : ∀ L, IsIso (((colouredMap n X).app d).app L) := fun L =>
    (isIso_iff_bijective _).2 (colouredMap_bijective n X d L)
  have := NatIso.isIso_of_isIso_app ((colouredMap n X).app d)
  exact ⟨(colouredMap_bijective n X d _).comp h,
    h'.comp (HigherCat.isWeakEquivalence_of_isIso ((colouredMap n X).app d))⟩

/-- **Coloured framings of curves.**  The fields of the kind `Slices.colouredFrameType X` of the
proofs are the structures of the official type given by the space `X` and the trivial line bundle
over it: the natural map from the official bordisms with this structure to the bordisms with such
fields is at every index a bijection on vertices, which are the bordisms without parameters, and a
weak equivalence. -/
theorem colouredFrameType_agrees :
    ∃ f : Functor.uncurry.obj
        (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) (trivialType 1 X).bundle.E 1 1) ⟶
          Opens.fieldBord (Slices.colouredFrameType X),
      f = colouredComparison 1 X ∧ ∀ d, Function.Bijective ((f.app d).app (op ⦋0⦌)) ∧
        HigherCat.IsWeakEquivalence (f.app d) :=
  ⟨colouredComparison 1 X, rfl, colouredFrames_agrees 1 X⟩

end Colour

end Published2.Links.HigherBordism

end

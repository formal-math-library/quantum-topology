import Canon.Lemmas.FurtherTheory.DefectTQFT.StateSumBases
import Canon.Lemmas.StateSum.Graded.Glue

/-!
# The colourings of a union

A colouring by all objects of an ordered complex restricts to one of each subcomplex.  If the
complex is the union of two that meet in a third, its colourings are the pairs of colourings of the
two that agree on the third.

* `FurtherTheory.restrictEnd`: the restriction.
* `FurtherTheory.restrictEnd_injective`, `FurtherTheory.exists_restrictEnd_eq`: the colourings of a
  union.
* `FurtherTheory.IsDisjointUnion.bijective_restrictEnd`: those of a disjoint union.
-/

open CategoryTheory DefectTQFT PreAbstractSimplicialComplex
open FurtherTheory.StateSumBases StateSum

universe u v u₁ w

noncomputable section

namespace FurtherTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w} [Fintype J] {S : J → {Y : C // IsSimpleObject k Y}}
  {V V₁ V₂ U : Type} [LinearOrder V] [LinearOrder V₁] [LinearOrder V₂] [LinearOrder U]
  {K : PreAbstractSimplicialComplex V} {K₁ : PreAbstractSimplicialComplex V₁}
  {K₂ : PreAbstractSimplicialComplex V₂} {L : PreAbstractSimplicialComplex U}

section Restriction

variable {ι : U → V}

/-- The restriction of a colouring by all objects to an end. -/
def restrictEnd (h : Lines.IsEnd ι K L) (c : Colouring k S K fun _ => Finset.univ) :
    Colouring k S L fun _ => Finset.univ :=
  restriction h c (fun e => c.1 (endEdge h e)) fun _ => rfl

/-- A colouring restricts to its restriction alone. -/
theorem restricts_iff_restrictEnd_eq (h : Lines.IsEnd ι K L)
    (c : Colouring k S K fun _ => Finset.univ) (d : Colouring k S L fun _ => Finset.univ) :
    Restricts ι c d ↔ restrictEnd h c = d := by
  constructor
  · intro hr
    obtain ⟨hc, hd⟩ := (restricts_iff h c d).1 hr
    rw [← hd]
    obtain ⟨ℓ, s⟩ := d
    obtain rfl : (fun e => c.1 (endEdge h e)) = ℓ := funext fun e => Subtype.ext (hc e)
    rfl
  · rintro rfl
    exact (restricts_iff h c _).2 ⟨fun _ => rfl, rfl⟩

/-- A colouring restricts to an end of a part just if its restriction to the part does. -/
theorem restricts_comp_iff {f : V₁ → V} {j : U → V₁} (hf : Lines.IsEnd f K K₁)
    (hj : Lines.IsEnd j K₁ L) (c : Colouring k S K fun _ => Finset.univ)
    (d : Colouring k S L fun _ => Finset.univ) :
    Restricts (f ∘ j) c d ↔ Restricts j (restrictEnd hf c) d := by
  constructor
  · intro hc
    exact ⟨fun e e' he => hc.1 e (endEdge hf e') (by simp [endEdge, he]),
      fun t t' ht => hc.2 t (hf.triangle t') (by simp [Lines.IsEnd.triangle, ht])⟩
  · intro hc
    refine ⟨fun e e' he => ?_, fun t t' ht => ?_⟩
    · obtain rfl : e' = endEdge hf (endEdge hj e) := Subtype.ext he
      exact hc.1 e (endEdge hj e) rfl
    · obtain rfl : t' = hf.triangle (hj.triangle t) := Subtype.ext ht
      exact hc.2 t (hj.triangle t) rfl

end Restriction

/-- An embedded complex is an end. -/
theorem isEnd_of_isOrdEmbedding {f : V₁ → V} (h : IsOrdEmbedding f K₁ K) : Lines.IsEnd f K K₁ :=
  ⟨h.injective, h.lt, h.mem⟩

variable {i₁ : U → V₁} {i₂ : U → V₂} {f₁ : V₁ → V} {f₂ : V₂ → V}
  (h : IsGluing L K₁ K₂ K i₁ i₂ f₁ f₂)
include h

/-- A colouring of a union is given by its restrictions to the parts. -/
theorem restrictEnd_injective {c c' : Colouring k S K fun _ => Finset.univ}
    (h₁ : restrictEnd (isEnd_of_isOrdEmbedding h.left) c =
      restrictEnd (isEnd_of_isOrdEmbedding h.left) c')
    (h₂ : restrictEnd (isEnd_of_isOrdEmbedding h.right) c =
      restrictEnd (isEnd_of_isOrdEmbedding h.right) c') : c = c' := by
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  obtain rfl : ℓ = ℓ' := funext fun e => by
    rcases (isUnion_edge h).cover e with ⟨r, rfl⟩ | ⟨r, rfl⟩
    exacts [congrFun (congrArg Sigma.fst h₁) r, congrFun (congrArg Sigma.fst h₂) r]
  refine congrArg _ (funext fun t => ?_)
  rcases (isUnion_triangle h).cover t with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact Fin.ext (congrArg Fin.val (congrFun (eq_of_heq (Sigma.ext_iff.1 h₁).2) r))
  · exact Fin.ext (congrArg Fin.val (congrFun (eq_of_heq (Sigma.ext_iff.1 h₂).2) r))

/-- **The colourings of a union** are the pairs of colourings of the parts that agree on the common
part. -/
theorem exists_restrictEnd_eq (a : Colouring k S K₁ fun _ => Finset.univ)
    (b : Colouring k S K₂ fun _ => Finset.univ)
    (hab : restrictEnd (isEnd_of_isOrdEmbedding h.left₀) a =
      restrictEnd (isEnd_of_isOrdEmbedding h.right₀) b) :
    ∃ c : Colouring k S K fun _ => Finset.univ,
      restrictEnd (isEnd_of_isOrdEmbedding h.left) c = a ∧
        restrictEnd (isEnd_of_isOrdEmbedding h.right) c = b := by
  have hE := isUnion_edge h
  have hT := isUnion_triangle h
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  obtain ⟨ℓ, rfl, rfl⟩ := hE.exists_glue a b fun e => congrFun (congrArg Sigma.fst hab) e
  obtain ⟨s, hs₁, hs₂⟩ := hT.exists_glue (fun t => (a' t : ℕ)) (fun t => (b' t : ℕ)) fun t =>
    ((restricts_iff_restrictEnd_eq (isEnd_of_isOrdEmbedding h.left₀) _ _).2 hab).2 t _ rfl
  have hlt : ∀ t : K.OrdTriangle, s t < Module.finrank k ((StateSum.categoryModel k C).H
      (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1)) := fun t => by
    rcases hT.cover t with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact (congrFun hs₁ r).trans_lt (a' r).2
    · exact (congrFun hs₂ r).trans_lt (b' r).2
  exact ⟨⟨ℓ, fun t => ⟨s t, hlt t⟩⟩,
    Sigma.ext rfl (heq_of_eq (funext fun t => Fin.ext (congrFun hs₁ t))),
    Sigma.ext rfl (heq_of_eq (funext fun t => Fin.ext (congrFun hs₂ t)))⟩

omit h

/-- The ordered complex `K` is the disjoint union of `K₁` and `K₂`. -/
abbrev IsDisjointUnion (K₁ : PreAbstractSimplicialComplex V₁) (K₂ : PreAbstractSimplicialComplex V₂)
    (K : PreAbstractSimplicialComplex V) (f₁ : V₁ → V) (f₂ : V₂ → V) : Prop :=
  IsGluing (⊥ : PreAbstractSimplicialComplex (Fin 0)) K₁ K₂ K Fin.elim0 Fin.elim0 f₁ f₂

variable (k S) in
/-- **A colouring of a disjoint union is one of each part.** -/
theorem IsDisjointUnion.bijective_restrictEnd (h : IsDisjointUnion K₁ K₂ K f₁ f₂) :
    Function.Bijective fun c : Colouring k S K fun _ => Finset.univ =>
      (restrictEnd (isEnd_of_isOrdEmbedding h.left) c,
        restrictEnd (isEnd_of_isOrdEmbedding h.right) c) := by
  refine ⟨fun c c' hc => restrictEnd_injective h (congrArg Prod.fst hc) (congrArg Prod.snd hc),
    fun ⟨a, b⟩ => ?_⟩
  obtain ⟨c, hc₁, hc₂⟩ := exists_restrictEnd_eq h a b
    (Sigma.ext (funext fun e => e.1.1.elim0) (Function.hfunext rfl fun t => t.1.1.elim0))
  exact ⟨c, Prod.ext hc₁ hc₂⟩

end FurtherTheory

end

import Canon.Lemmas.FurtherTheory.TuraevViro.GluingSum

/-!
# The relative state sum of a disjoint union

If an ordered complex with its two ends is the disjoint union of two, its relative state sum is the
product of those of the parts at the restrictions of the colourings.

* `FurtherTheory.stateSumIn_eq_mul_of_disjoint`: the state sum of a disjoint union.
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
  {V V₁ V₂ : Type} [LinearOrder V] [LinearOrder V₁] [LinearOrder V₂]
  {K : PreAbstractSimplicialComplex V} {K₁ : PreAbstractSimplicialComplex V₁}
  {K₂ : PreAbstractSimplicialComplex V₂} {f₁ : V₁ → V} {f₂ : V₂ → V}

variable (h : IsDisjointUnion K₁ K₂ K f₁ f₂)

/-- The edges of the two parts of a disjoint union are different. -/
theorem IsDisjointUnion.push_ne (a : K₁.OrdEdge) (b : K₂.OrdEdge) :
    a.push h.left ≠ b.push h.right := fun hab =>
  ((isUnion_edge h).inter a b hab).choose.1.1.elim0

section End

variable {U U₁ U₂ : Type} [LinearOrder U] [LinearOrder U₁] [LinearOrder U₂]
  {L : PreAbstractSimplicialComplex U} {L₁ : PreAbstractSimplicialComplex U₁}
  {L₂ : PreAbstractSimplicialComplex U₂} {g₁ : U₁ → U} {g₂ : U₂ → U}
  (hL : IsDisjointUnion L₁ L₂ L g₁ g₂) {ι : U → V} {ι₁ : U₁ → V₁} {ι₂ : U₂ → V₂}
  (hι : Lines.IsEnd ι K L) (hι₁ : Lines.IsEnd ι₁ K₁ L₁) (hι₂ : Lines.IsEnd ι₂ K₂ L₂)
  (e₁ : ∀ u, ι (g₁ u) = f₁ (ι₁ u)) (e₂ : ∀ u, ι (g₂ u) = f₂ (ι₂ u))

include hι hι₁ hι₂ e₁ e₂ in
/-- A colouring of a disjoint union restricts to one of an end just if its parts restrict to the
parts of this. -/
theorem IsDisjointUnion.restricts_iff (x : Colouring k S K fun _ => Finset.univ)
    (c : Colouring k S L fun _ => Finset.univ) :
    Restricts ι x c ↔
      Restricts ι₁ (restrictEnd (isEnd_of_isOrdEmbedding h.left) x)
          (restrictEnd (isEnd_of_isOrdEmbedding hL.left) c) ∧
        Restricts ι₂ (restrictEnd (isEnd_of_isOrdEmbedding h.right) x)
          (restrictEnd (isEnd_of_isOrdEmbedding hL.right) c) := by
  have key : ∀ {W W' : Type} [LinearOrder W] [LinearOrder W'] {A : PreAbstractSimplicialComplex W}
      {B : PreAbstractSimplicialComplex W'} {f : W → V} {g : W' → U} {i : W' → W}
      (hf : Lines.IsEnd f K A) (hg : Lines.IsEnd g L B), Lines.IsEnd i A B →
      (∀ w, ι (g w) = f (i w)) → (Restricts i (restrictEnd hf x) (restrictEnd hg c) ↔
        restrictEnd hg (restrictEnd hι x) = restrictEnd hg c) := fun hf hg hi e => by
    rw [← restricts_comp_iff hf hi, ← show ι ∘ _ = _ ∘ _ from funext e, restricts_comp_iff hι hg,
      restricts_iff_restrictEnd_eq]
  rw [key _ _ hι₁ e₁, key _ _ hι₂ e₂, restricts_iff_restrictEnd_eq hι]
  exact ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun e => restrictEnd_injective hL e.1 e.2⟩

include hL e₁ e₂ hι₂ in
/-- The edges of an end of a disjoint union in the first part. -/
theorem IsDisjointUnion.exists_edge_left_iff (e : K₁.OrdEdge) :
    (∃ r : L₁.OrdEdge, e.1 = (ι₁ r.1.1, ι₁ r.1.2)) ↔
      ∃ r : L.OrdEdge, (e.push h.left).1 = (ι r.1.1, ι r.1.2) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.push hL.left, ?_⟩
    rw [show (r.push hL.left).1 = (g₁ r.1.1, g₁ r.1.2) from rfl, e₁, e₁]
    exact Prod.ext (congrArg f₁ (congrArg Prod.fst hr)) (congrArg f₁ (congrArg Prod.snd hr))
  · rintro ⟨r, hr⟩
    rcases (isUnion_edge hL).cover r with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [show (s.push hL.left).1 = (g₁ s.1.1, g₁ s.1.2) from rfl, e₁, e₁] at hr
      exact ⟨s, Prod.ext (h.left.injective (congrArg Prod.fst hr))
        (h.left.injective (congrArg Prod.snd hr))⟩
    · rw [show (s.push hL.right).1 = (g₂ s.1.1, g₂ s.1.2) from rfl, e₂, e₂] at hr
      exact (h.push_ne e (endEdge hι₂ s) (Subtype.ext hr)).elim

include hL e₁ e₂ hι₁ in
/-- The edges of an end of a disjoint union in the second part. -/
theorem IsDisjointUnion.exists_edge_right_iff (e : K₂.OrdEdge) :
    (∃ r : L₂.OrdEdge, e.1 = (ι₂ r.1.1, ι₂ r.1.2)) ↔
      ∃ r : L.OrdEdge, (e.push h.right).1 = (ι r.1.1, ι r.1.2) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.push hL.right, ?_⟩
    rw [show (r.push hL.right).1 = (g₂ r.1.1, g₂ r.1.2) from rfl, e₂, e₂]
    exact Prod.ext (congrArg f₂ (congrArg Prod.fst hr)) (congrArg f₂ (congrArg Prod.snd hr))
  · rintro ⟨r, hr⟩
    rcases (isUnion_edge hL).cover r with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [show (s.push hL.left).1 = (g₁ s.1.1, g₁ s.1.2) from rfl, e₁, e₁] at hr
      exact (h.push_ne (endEdge hι₁ s) e (Subtype.ext hr.symm)).elim
    · rw [show (s.push hL.right).1 = (g₂ s.1.1, g₂ s.1.2) from rfl, e₂, e₂] at hr
      exact ⟨s, Prod.ext (h.right.injective (congrArg Prod.fst hr))
        (h.right.injective (congrArg Prod.snd hr))⟩

end End

variable {U U₁ U₂ X X₁ X₂ : Type} [LinearOrder U] [LinearOrder U₁] [LinearOrder U₂]
  [LinearOrder X] [LinearOrder X₁] [LinearOrder X₂]
  {L : PreAbstractSimplicialComplex U} {L₁ : PreAbstractSimplicialComplex U₁}
  {L₂ : PreAbstractSimplicialComplex U₂} {g₁ : U₁ → U} {g₂ : U₂ → U}
  {M : PreAbstractSimplicialComplex X} {M₁ : PreAbstractSimplicialComplex X₁}
  {M₂ : PreAbstractSimplicialComplex X₂} {p₁ : X₁ → X} {p₂ : X₂ → X}
  (hL : IsDisjointUnion L₁ L₂ L g₁ g₂) (hM : IsDisjointUnion M₁ M₂ M p₁ p₂)
  {ι : U → V} {ι₁ : U₁ → V₁} {ι₂ : U₂ → V₂} {κ : X → V} {κ₁ : X₁ → V₁} {κ₂ : X₂ → V₂}

include h in
open Classical in
/-- **The state sum of a disjoint union** of two complexes with ends is the product of those of the
parts. -/
theorem stateSumIn_eq_mul_of_disjoint [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype X]
    [Fintype X₁] [Fintype X₂]
    (hι : Lines.IsEnd ι K L) (hι₁ : Lines.IsEnd ι₁ K₁ L₁) (hι₂ : Lines.IsEnd ι₂ K₂ L₂)
    (hκ : Lines.IsEnd κ K M) (hκ₁ : Lines.IsEnd κ₁ K₁ M₁) (hκ₂ : Lines.IsEnd κ₂ K₂ M₂)
    (e₁ : ∀ u, ι (g₁ u) = f₁ (ι₁ u)) (e₂ : ∀ u, ι (g₂ u) = f₂ (ι₂ u))
    (e₃ : ∀ u, κ (p₁ u) = f₁ (κ₁ u)) (e₄ : ∀ u, κ (p₂ u) = f₂ (κ₂ u))
    (hV : Fintype.card V = Fintype.card V₁ + Fintype.card V₂)
    (hX : Fintype.card X = Fintype.card X₁ + Fintype.card X₂)
    (b : TriangleBases k C) (J₁ : Finset J) {P : Set (Fin 4 → V)} {P₁ : Set (Fin 4 → V₁)}
    {P₂ : Set (Fin 4 → V₂)} (hP₁ : ∀ σ : K₁.OrdTetrahedron, f₁ ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₁)
    (hP₂ : ∀ σ : K₂.OrdTetrahedron, f₂ ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₂)
    (c' : Colouring k S M fun _ => Finset.univ) (c : Colouring k S L fun _ => Finset.univ) :
    stateSumIn S b J₁ K (fun _ => Finset.univ) P L (fun _ => Finset.univ) ι M
        (fun _ => Finset.univ) κ c' c =
      stateSumIn S b J₁ K₁ (fun _ => Finset.univ) P₁ L₁ (fun _ => Finset.univ) ι₁ M₁
          (fun _ => Finset.univ) κ₁ (restrictEnd (isEnd_of_isOrdEmbedding hM.left) c')
          (restrictEnd (isEnd_of_isOrdEmbedding hL.left) c) *
        stateSumIn S b J₁ K₂ (fun _ => Finset.univ) P₂ L₂ (fun _ => Finset.univ) ι₂ M₂
          (fun _ => Finset.univ) κ₂ (restrictEnd (isEnd_of_isOrdEmbedding hM.right) c')
          (restrictEnd (isEnd_of_isOrdEmbedding hL.right) c) := by
  have : Finite K.OrdTetrahedron := Subtype.finite
  have : Finite K.OrdEdge := Subtype.finite
  have hle₁ := Fintype.card_le_of_injective κ₁ hκ₁.1
  have hle₂ := Fintype.card_le_of_injective κ₂ hκ₂.1
  unfold stateSumIn
  rw [mul_mul_mul_comm, ← pow_add,
    show Fintype.card V₁ - Fintype.card X₁ + (Fintype.card V₂ - Fintype.card X₂) =
      Fintype.card V - Fintype.card X by omega, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine congrArg _ (Fintype.sum_bijective _ (h.bijective_restrictEnd k S) _ _ fun x => ?_)
  rw [ite_zero_mul_ite_zero]
  refine if_congr ?_ ?_ rfl
  · rw [h.restricts_iff hL hι hι₁ hι₂ e₁ e₂, h.restricts_iff hM hκ hκ₁ hκ₂ e₃ e₄]
    exact and_and_and_comm
  · rw [mul_mul_mul_comm]
    refine congrArg₂ (· * ·) ((isUnion_tetrahedron h).finprod_eq_mul _ _ _ (fun σ _ => ?_)
      (fun σ _ => ?_) fun σ => σ.1.1.elim0) ((isUnion_edge h).finprod_eq_mul _ _ _ (fun e _ => ?_)
      (fun e _ => ?_) fun e => e.1.1.elim0)
    · exact tetrahedronWeight_push b h.left (hP₁ σ) (fun e => S (x.1 e).1) x.2
    · exact tetrahedronWeight_push b h.right (hP₂ σ) (fun e => S (x.1 e).1) x.2
    · exact if_congr (h.exists_edge_left_iff hM hκ₂ e₃ e₄ e) rfl rfl
    · exact if_congr (h.exists_edge_right_iff hM hκ₁ e₃ e₄ e) rfl rfl

end FurtherTheory

end

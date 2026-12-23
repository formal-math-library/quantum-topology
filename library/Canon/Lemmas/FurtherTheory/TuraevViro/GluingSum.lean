import Canon.Lemmas.FurtherTheory.TuraevViro.UnionColourings

/-!
# The gluing law of the relative state sum

If an ordered complex is the union of two that meet in an end of each, its relative state sum is the
product of the two matrices: the weights of the common end are counted once.

* `FurtherTheory.stateSumIn_eq_mul_of_isGluing`: the gluing law.
-/

open CategoryTheory DefectTQFT PreAbstractSimplicialComplex
open FurtherTheory.StateSumBases StateSum

universe u v u₁ w

noncomputable section

namespace FurtherTheory

section Sums

variable {k α β γ ω : Type*} [CommSemiring k] [Fintype α] [Fintype β] [Fintype γ] [Fintype ω]

open Classical in
/-- The product of two sums over the fibres of two maps, summed over the values, is a sum over the
pairs with one value. -/
theorem sum_mul_fibres (p : α → γ) (q : β → γ) {Φ : ω → α × β} (hΦ : Function.Injective Φ)
    (hr : ∀ x, x ∈ Set.range Φ ↔ p x.1 = q x.2) (A : α → Prop) (B : β → Prop) (D E : k)
    (x : α → k) (y : β → k) :
    ∑ l, (E * ∑ b, if q b = l ∧ B b then y b else 0) *
        (D * ∑ a, if A a ∧ p a = l then x a else 0) =
      E * D * ∑ c, if A (Φ c).1 ∧ B (Φ c).2 then x (Φ c).1 * y (Φ c).2 else 0 := by
  have h : ∀ l, (E * ∑ b, if q b = l ∧ B b then y b else 0) *
      (D * ∑ a, if A a ∧ p a = l then x a else 0) =
      E * D * ∑ z : α × β, if p z.1 = l then if q z.2 = l then
        if A z.1 ∧ B z.2 then x z.1 * y z.2 else 0 else 0 else 0 := fun l => by
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.sum_comm, ← Fintype.sum_prod_type']
    refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    by_cases h₁ : p z.1 = l <;> by_cases h₂ : q z.2 = l <;> by_cases h₃ : A z.1 <;>
      by_cases h₄ : B z.2 <;> simp [h₁, h₂, h₃, h₄, mul_comm]
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Eq.symm ?_)
  refine Fintype.sum_of_injective Φ hΦ _ _ (fun z hz => ?_) fun c => ?_
  · rw [hr] at hz
    exact Finset.sum_eq_zero fun l _ => by grind
  · have := (hr (Φ c)).1 ⟨c, rfl⟩
    simp [this]

end Sums

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w} [Fintype J] {S : J → {Y : C // IsSimpleObject k Y}}
  {V V₁ V₂ U : Type} [LinearOrder V] [LinearOrder V₁] [LinearOrder V₂] [LinearOrder U]
  {K : PreAbstractSimplicialComplex V} {K₁ : PreAbstractSimplicialComplex V₁}
  {K₂ : PreAbstractSimplicialComplex V₂} {L : PreAbstractSimplicialComplex U}
  {i₁ : U → V₁} {i₂ : U → V₂} {f₁ : V₁ → V} {f₂ : V₂ → V}

omit [LinearOrder V₁] [LinearOrder V₂] [LinearOrder U] in
/-- The vertices of a union, those of the common part counted once. -/
theorem card_add_card_of_isUnion [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype U]
    (hV : IsUnion i₁ i₂ f₁ f₂) (hi : Function.Injective i₁) :
    Fintype.card V + Fintype.card U = Fintype.card V₁ + Fintype.card V₂ := by
  classical
  have h₁ : Finset.univ.image f₁ ∪ Finset.univ.image f₂ = (Finset.univ : Finset V) :=
    Finset.eq_univ_of_forall fun v => by simpa using hV.cover v
  have h₂ : Finset.univ.image f₁ ∩ Finset.univ.image f₂ = Finset.univ.image (f₁ ∘ i₁) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨⟨x, rfl⟩, y, hy⟩
      obtain ⟨u, rfl⟩ := hV.inter x y hy.symm
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨_, rfl⟩, _, (hV.comm u).symm⟩
  have := Finset.card_union_add_card_inter (Finset.univ.image f₁) (Finset.univ.image f₂)
  rwa [h₁, h₂, Finset.card_image_of_injective _ hV.injective₁,
    Finset.card_image_of_injective _ hV.injective₂,
    Finset.card_image_of_injective _ (hV.injective₁.comp hi)] at this

/-- The coefficient of a tetrahedron of a part. -/
theorem tetrahedronWeight_push {I : Type*} {M : Model.{u, _, w} k I} (b : Bases M) {f : V₁ → V}
    (hf : IsOrdEmbedding f K₁ K) {P : Set (Fin 4 → V)} {P₁ : Set (Fin 4 → V₁)}
    {σ : K₁.OrdTetrahedron} (hP : f ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₁) (ℓ : K.OrdEdge → I)
    (s : ∀ t : K.OrdTriangle,
      Fin (Module.finrank k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))) :
    M.tetrahedronWeight b P₁ (fun e => ℓ (e.push hf)) (fun t => s (t.push hf)) σ =
      M.tetrahedronWeight b P ℓ s (σ.push hf) := by
  rw [← OrdTetrahedron.toFun_push hf] at hP
  unfold Model.tetrahedronWeight
  by_cases h : σ.toFun ∈ P₁
  · rw [if_pos h, if_pos (hP.2 h)]
    rfl
  · rw [if_neg h, if_neg (mt hP.1 h)]
    rfl

variable (h : IsGluing L K₁ K₂ K i₁ i₂ f₁ f₂) {U₀ U₃ : Type} [LinearOrder U₀] [LinearOrder U₃]
  {K₀ : PreAbstractSimplicialComplex U₀} {K₃ : PreAbstractSimplicialComplex U₃}
  {j₀ : U₀ → V₁} {j₃ : U₃ → V₂}

include h in
open Classical in
/-- **The gluing law.**  The relative state sum of a union is the product of those of its parts. -/
theorem stateSumIn_eq_mul_of_isGluing [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype U]
    [Fintype U₀] [Fintype U₃] (hV : IsUnion i₁ i₂ f₁ f₂)
    (b : TriangleBases k C) (J₁ : Finset J) {P : Set (Fin 4 → V)} {P₁ : Set (Fin 4 → V₁)}
    {P₂ : Set (Fin 4 → V₂)} (hP₁ : ∀ σ : K₁.OrdTetrahedron, f₁ ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₁)
    (hP₂ : ∀ σ : K₂.OrdTetrahedron, f₂ ∘ σ.toFun ∈ P ↔ σ.toFun ∈ P₂)
    (h₀ : Lines.IsEnd j₀ K₁ K₀) (h₃ : Lines.IsEnd j₃ K₂ K₃) :
    stateSumIn S b J₁ K (fun _ => Finset.univ) P K₀ (fun _ => Finset.univ) (f₁ ∘ j₀) K₃
        (fun _ => Finset.univ) (f₂ ∘ j₃) =
      stateSumIn S b J₁ K₂ (fun _ => Finset.univ) P₂ L (fun _ => Finset.univ) i₂ K₃
          (fun _ => Finset.univ) j₃ *
        stateSumIn S b J₁ K₁ (fun _ => Finset.univ) P₁ K₀ (fun _ => Finset.univ) j₀ L
          (fun _ => Finset.univ) i₁ := by
  ext c₃ c₀
  have key := sum_mul_fibres
    (restrictEnd (k := k) (S := S) (isEnd_of_isOrdEmbedding h.left₀))
    (restrictEnd (k := k) (S := S) (isEnd_of_isOrdEmbedding h.right₀))
    (Φ := fun c => (restrictEnd (isEnd_of_isOrdEmbedding h.left) c,
      restrictEnd (isEnd_of_isOrdEmbedding h.right) c))
    (fun c c' e => restrictEnd_injective h (congrArg Prod.fst e) (congrArg Prod.snd e))
    (fun x => ⟨by
      rintro ⟨c, rfl⟩
      rw [← restricts_iff_restrictEnd_eq, ← restricts_comp_iff _ (isEnd_of_isOrdEmbedding h.left₀),
        show f₁ ∘ i₁ = f₂ ∘ i₂ from funext h.comm,
        restricts_comp_iff (isEnd_of_isOrdEmbedding h.right) (isEnd_of_isOrdEmbedding h.right₀),
        restricts_iff_restrictEnd_eq], fun hx => by
      obtain ⟨c, hc₁, hc₂⟩ := exists_restrictEnd_eq h x.1 x.2 hx
      exact ⟨c, Prod.ext hc₁ hc₂⟩⟩) (fun c => Restricts j₀ c c₀) (fun c => Restricts j₃ c c₃)
    ((colourDim k S J₁)⁻¹ ^ (Fintype.card V₁ - Fintype.card U))
    ((colourDim k S J₁)⁻¹ ^ (Fintype.card V₂ - Fintype.card U₃))
    (fun c => (∏ᶠ σ : K₁.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight b P₁
          (fun e => S (c.1 e).1) c.2 σ) *
          ∏ᶠ e : K₁.OrdEdge, if ∃ e₁ : L.OrdEdge, e.1 = (i₁ e₁.1.1, i₁ e₁.1.2) then 1
            else StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _))
    (fun c => (∏ᶠ σ : K₂.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight b P₂
          (fun e => S (c.1 e).1) c.2 σ) *
          ∏ᶠ e : K₂.OrdEdge, if ∃ e₁ : K₃.OrdEdge, e.1 = (j₃ e₁.1.1, j₃ e₁.1.2) then 1
            else StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _))
  rw [Matrix.mul_apply]
  simp only [← restricts_iff_restrictEnd_eq] at key
  refine Eq.trans ?_ key.symm
  have hcard := card_add_card_of_isUnion hV h.left₀.injective
  have hle₁ := Fintype.card_le_of_injective i₁ h.left₀.injective
  have hle₂ := Fintype.card_le_of_injective j₃ h₃.1
  rw [← pow_add, show Fintype.card V₂ - Fintype.card U₃ + (Fintype.card V₁ - Fintype.card U) =
    Fintype.card V - Fintype.card U₃ by omega]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => if_congr (and_congr
    (restricts_comp_iff (isEnd_of_isOrdEmbedding h.left) h₀ c c₀)
    (restricts_comp_iff (isEnd_of_isOrdEmbedding h.right) h₃ c c₃)) ?_ rfl)
  have : Finite K.OrdTetrahedron := Subtype.finite
  have : Finite K.OrdEdge := Subtype.finite
  rw [mul_mul_mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (isUnion_tetrahedron h).finprod_eq_mul _ _ _ (fun σ _ => ?_) (fun σ _ => ?_)
      fun σ => ((isEmpty_ordTetrahedron h).false σ).elim
    · exact tetrahedronWeight_push b h.left (hP₁ σ) (fun e => S (c.1 e).1) c.2
    · exact tetrahedronWeight_push b h.right (hP₂ σ) (fun e => S (c.1 e).1) c.2
  · have hout : ∀ e : K₂.OrdEdge, (∃ e₁ : K₃.OrdEdge, e.1 = (j₃ e₁.1.1, j₃ e₁.1.2)) ↔
        ∃ e₁ : K₃.OrdEdge, (e.push h.right).1 = ((f₂ ∘ j₃) e₁.1.1, (f₂ ∘ j₃) e₁.1.2) := fun e =>
      exists_congr fun e₁ => by simp [OrdEdge.push, Prod.ext_iff, h.right.injective.eq_iff]
    refine (isUnion_edge h).finprod_eq_mul _ _ _ (fun e he => ?_)
      (fun e _ => if_congr (hout e) rfl rfl) fun e => ?_
    · refine (if_neg ?_).trans (if_neg ?_).symm
      · exact fun ⟨e₁, he₁⟩ => he ⟨e₁, Subtype.ext he₁.symm⟩
      · exact fun ⟨e₁, he₁⟩ => he ((isUnion_edge h).inter e (endEdge h₃ e₁) (Subtype.ext he₁))
    · rw [if_pos ⟨e, rfl⟩, one_mul, (isUnion_edge h).comm e]
      exact if_congr (hout _) rfl rfl

end FurtherTheory

end

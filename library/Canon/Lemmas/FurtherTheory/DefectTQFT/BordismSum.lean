import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.StateSumBases
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Sums over the colourings of a triangulated bordism

The sum over the colourings of a triangulated bordism with given restrictions to the ends, with the
dimensions of all edges, is the relative state sum of the complex, which leaves out the weights of
the outgoing end, times the weights of that end.

* `FurtherTheory.BordismStateSum.outEdge`: the edges of the outgoing end.
* `FurtherTheory.BordismStateSum.sum_colouring`
* `FurtherTheory.BordismStateSum.sum_colouring_eq_stateSumIn`: for a fusion category of non-zero
  dimension the weights of the outgoing end can be divided off.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT
  FurtherTheory.StateSumBases

universe u v₁ u₁

noncomputable section

namespace FurtherTheory.BordismStateSum

open Classical in
/-- A finite product splits into the factors in the range of an embedding and the others. -/
theorem finprod_eq_mul_finprod_embedding {M α β : Type*} [CommMonoid M] [Finite α] (f : β ↪ α)
    {p : α → Prop} (hp : ∀ a, p a ↔ a ∈ Set.range f) (F : α → M) :
    ∏ᶠ a, F a = (∏ᶠ a, if p a then 1 else F a) * ∏ᶠ b, F (f b) := by
  rw [← finprod_mem_range f.injective, finprod_mem_def,
    ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finprod_congr fun a => ?_
  by_cases h : a ∈ Set.range f
  · rw [if_pos ((hp a).2 h), Set.mulIndicator_of_mem h, one_mul]
  · rw [if_neg fun h' => h ((hp a).1 h'), Set.mulIndicator_of_notMem h, mul_one]

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

/-- The edges of the outgoing end are edges of the bordism. -/
def outEdge : τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge ↪
    t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge where
  toFun e := ⟨(t.outVertex e.1.1, t.outVertex e.1.2), t.strictMono_outVertex e.2.1, by
    simpa [Finset.image_insert, Finset.image_singleton] using t.outVertex_mem _ e.2.2⟩
  inj' e e' h := Subtype.ext (Prod.ext
    (t.strictMono_outVertex.injective (congrArg (fun e => e.1.1) h))
    (t.strictMono_outVertex.injective (congrArg (fun e => e.1.2) h)))

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}}

open Classical in
/-- **The weights of the outgoing end.**  The sum over the colourings of the bordism with given
restrictions, in terms of the relative state sum of its complex, in any bases. -/
theorem sum_colouring (b : TriangleBases k C) (hd : colourDim k S Finset.univ ≠ 0)
    (P : Set (Fin 4 → Fin t.toTriangulation.numVertices))
    (c₂ : Colouring k S τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ)
    (c₁ : Colouring k S τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ) :
    (∑ c : Colouring k S t.toTriangulation.complex.toPreAbstractSimplicialComplex
        fun _ => Finset.univ, if Restricts t.inVertex c c₁ ∧ Restricts t.outVertex c c₂ then
      (∏ᶠ e, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)) *
        ∏ᶠ σ, (StateSum.categoryModel k C).tetrahedronWeight b P (fun e => S (c.1 e).1) c.2 σ
      else 0) =
    colourDim k S Finset.univ ^ t.toTriangulation.numVertices *
      ((colourDim k S Finset.univ)⁻¹ ^ τ₂.toTriangulation.numVertices *
        ∏ᶠ e, StateSum.sphericalTrace k (S (c₂.1 e).1 : C) (𝟙 _)) *
      stateSumIn S b Finset.univ
        t.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) P
        τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.inVertex
        τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        t.outVertex c₂ c₁ := by
  have : Finite t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have hV : τ₂.toTriangulation.numVertices ≤ t.toTriangulation.numVertices := by
    simpa using Fintype.card_le_of_injective _ t.strictMono_outVertex.injective
  have hn : colourDim k S Finset.univ ^ t.toTriangulation.numVertices *
      ((colourDim k S Finset.univ)⁻¹ ^ τ₂.toTriangulation.numVertices *
        (colourDim k S Finset.univ)⁻¹ ^ (Fintype.card (Fin t.toTriangulation.numVertices) -
          Fintype.card (Fin τ₂.toTriangulation.numVertices))) = 1 := by
    rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' hV, ← mul_pow,
      mul_inv_cancel₀ hd, one_pow]
  have key (p T : k) : p * T = colourDim k S Finset.univ ^ t.toTriangulation.numVertices *
      ((colourDim k S Finset.univ)⁻¹ ^ τ₂.toTriangulation.numVertices * p) *
        ((colourDim k S Finset.univ)⁻¹ ^ (Fintype.card (Fin t.toTriangulation.numVertices) -
          Fintype.card (Fin τ₂.toTriangulation.numVertices)) * T) := by
    linear_combination (-(p * T)) * hn
  refine Eq.trans ?_ (key _ _)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [finprod_eq_mul_finprod_embedding (outEdge t) (p := fun e => ∃ e₁ :
        τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
        e.1 = (t.outVertex e₁.1.1, t.outVertex e₁.1.2)) (fun e =>
        ⟨fun ⟨e₁, he⟩ => ⟨e₁, Subtype.ext he.symm⟩, fun ⟨e₁, he⟩ => ⟨e₁, he ▸ rfl⟩⟩),
      show ∏ᶠ e, StateSum.sphericalTrace k (S (c.1 (outEdge t e)).1 : C) (𝟙 _) =
        ∏ᶠ e, StateSum.sphericalTrace k (S (c₂.1 e).1 : C) (𝟙 _) from
          finprod_congr fun e => by rw [h.2.1 e (outEdge t e) rfl]]
    ring
  · rw [mul_zero]

/-- With one object in each class of simple ones the squared dimensions of the family add up to the
dimension of the category. -/
theorem colourDim_univ_eq_categoryDim
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C))) :
    colourDim k S Finset.univ = IsAdditiveSpherical.categoryDim k C := by
  rw [colourDim_univ]
  exact (IsAdditiveSpherical.categoryDim_eq_of_complete (S := fun i => (S i : C))
    (fun i => (S i).2) (fun i j e => by
      obtain ⟨l, -, hu⟩ := hS _ (S i).2
      exact (hu i ⟨Iso.refl _⟩).trans (hu j e).symm)
    fun X hX => (hS X hX).exists).symm

open Classical in
/-- **The relative state sum as a sum with all weights.**  When the dimension of the category is not
zero, the relative state sum, which leaves the weights of the outgoing end out, is the sum with the
weights of the whole bordism, divided by those of that end.  This is so in any bases. -/
theorem sum_colouring_eq_stateSumIn (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (hD : IsAdditiveSpherical.categoryDim k C ≠ 0) (b : TriangleBases k C)
    (P : Set (Fin 4 → Fin t.toTriangulation.numVertices))
    (c₂ : Colouring k S τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ)
    (c₁ : Colouring k S τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ) :
    IsAdditiveSpherical.categoryDim k C ^ τ₂.toTriangulation.numVertices /
        (∏ᶠ e, StateSum.sphericalTrace k (S (c₂.1 e).1 : C) (𝟙 _)) *
      ((IsAdditiveSpherical.categoryDim k C)⁻¹ ^ t.toTriangulation.numVertices *
        ∑ c : Colouring k S t.toTriangulation.complex.toPreAbstractSimplicialComplex
            fun _ => Finset.univ,
          if Restricts t.inVertex c c₁ ∧ Restricts t.outVertex c c₂ then
            (∏ᶠ e, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)) *
              ∏ᶠ σ, (StateSum.categoryModel k C).tetrahedronWeight b P
                (fun e => S (c.1 e).1) c.2 σ
          else 0) =
      stateSumIn S b Finset.univ
        t.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) P
        τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.inVertex
        τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        t.outVertex c₂ c₁ := by
  have hd : (∏ᶠ e, StateSum.sphericalTrace k (S (c₂.1 e).1 : C) (𝟙 _)) ≠ 0 :=
    finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun e => by
      rw [StateSum.sphericalTrace_id]
      exact StateSum.scalarDim_ne_zero_of_isSimpleObject k hC.1.1.algebraMap_bijective hC.1.2.1
        (S (c₂.1 e).1).2
  rw [sum_colouring t b ((colourDim_univ_eq_categoryDim hS).trans_ne hD),
    colourDim_univ_eq_categoryDim hS, inv_pow, inv_pow]
  field_simp

end FurtherTheory.BordismStateSum

end

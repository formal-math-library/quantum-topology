import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.FurtherTheory.TuraevViro.GluingSum
import Canon.Lemmas.FurtherTheory.TuraevViro.Theory

/-!
# The gluing law of the state sum of a triangulated bordism

The state sum of a triangulated gluing of two bordisms is the product of those of the two.

* `FurtherTheory.isGluing_complex`: the complex of the gluing.
* `FurtherTheory.sign_gluing`: its signs.
* `FurtherTheory.matrix_gluing`, `FurtherTheory.stateSum_gluing`: the gluing law.
-/

open AlgebraicTopology CategoryTheory DefectTQFT PreAbstractSimplicialComplex
open FurtherTheory.StateSumBases StateSum
open scoped Manifold

universe u v u₁ w

noncomputable section

namespace FurtherTheory

variable {X Y Z : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X Y} {W₂ : BordismB Y Z}
  {W : BordismB X Z} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  (hW : BordismB.IsGluing W₁ W₂ W j₁ j₂)
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₃ : OrderedTriangulation Z}
  {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
  {t : BordismTriangulation W τ₁ τ₃}
  {f₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {f₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (h₁ : IsSubtriangulation t₁.toTriangulation t.toTriangulation ⟨j₁, hW.continuous_left⟩ f₁)
  (h₂ : IsSubtriangulation t₂.toTriangulation t.toTriangulation ⟨j₂, hW.continuous_right⟩ f₂)

include h₁ h₂

/-- **The complex of a gluing** is the union of those of the parts, which meet in that of the
surface between them. -/
theorem isGluing_complex : IsGluing τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex
    t₁.toTriangulation.complex.toPreAbstractSimplicialComplex
    t₂.toTriangulation.complex.toPreAbstractSimplicialComplex
    t.toTriangulation.complex.toPreAbstractSimplicialComplex t₁.outVertex t₂.inVertex f₁ f₂ :=
  h₁.isGluing h₂ (isSubtriangulation_out t₁) (isSubtriangulation_in t₂)
    (fun y => DFunLike.congr_fun hW.comp_outEnd_eq_comp_inEnd y)
    (fun z => by simpa using hW.range_union.ge (Set.mem_univ z))
    (fun a b hab => (hW.eq_iff a b).1 hab |>.imp fun _ hy => hy.1.symm) fun s hs => by
      simpa using τ₂.isOfClass.card_le (fun _ => BoundarylessManifold.isInteriorPoint) hs

/-- The tetrahedra of a gluing are those of the two parts. -/
theorem bijective_tetrahedra :
    Function.Bijective (Sum.elim (h₁.simplex (d := 3)) (h₂.simplex (d := 3))) := by
  have key : ∀ a b, h₁.simplex (d := 3) a ≠ h₂.simplex b := fun a b h => by
    obtain ⟨r, hr, he⟩ := (isGluing_complex hW h₁ h₂).inter a.1 a.2.1 b.1 b.2.1
      (congrArg Subtype.val h)
    have := (isGluing_complex hW h₁ h₂).card_le r hr
    rw [← Finset.card_image_of_injective r t₁.strictMono_outVertex.injective, he, a.2.2] at this
    omega
  refine ⟨?_, fun s => ?_⟩
  · rintro (a | a) (b | b) h
    exacts [congrArg _ (h₁.simplex_injective h), (key a b h).elim, (key b a h.symm).elim,
      congrArg _ (h₂.simplex_injective h)]
  · exact (h₁.exists_simplex_union h₂ (fun z => by simpa using hW.range_union.ge (Set.mem_univ z))
      s).elim (fun ⟨r, hr⟩ => ⟨Sum.inl r, hr⟩) fun ⟨r, hr⟩ => ⟨Sum.inr r, hr⟩

/-- **The signs of a gluing** are those of the parts. -/
theorem sign_gluing : (∀ r, t.sign (h₁.simplex r) = t₁.sign r) ∧
    ∀ r, t.sign (h₂.simplex r) = t₂.sign r := by
  let e := Equiv.ofBijective _ (bijective_tetrahedra hW h₁ h₂)
  have hc := (hW.isFundamentalCycle t₁.isFundamentalCycle t₂.isFundamentalCycle
    (singularChainBoundary_signedChain_bordism t₁)
    (singularChainBoundary_signedChain_bordism t₂)).1
  have hε : t.toTriangulation.signedChain (Sum.elim t₁.sign t₂.sign ∘ e.symm) =
      singularChainPush 3 ⟨j₁, hW.continuous_left⟩ (t₁.toTriangulation.signedChain t₁.sign) +
        singularChainPush 3 ⟨j₂, hW.continuous_right⟩
          (t₂.toTriangulation.signedChain t₂.sign) := by
    rw [h₁.singularChainPush_signedChain, h₂.singularChainPush_signedChain,
      TriangulationB.signedChain, ← e.sum_comp, Fintype.sum_sum_type]
    simp only [Function.comp_apply, e.symm_apply_apply]
    rfl
  have h := t.isOfClass.signs_unique (hε ▸ hc) t.isFundamentalCycle
  exact ⟨fun r => (congrFun h _).trans (congrArg (Sum.elim t₁.sign t₂.sign)
      (e.symm_apply_apply (Sum.inl r))),
    fun r => (congrFun h _).trans (congrArg (Sum.elim t₁.sign t₂.sign)
      (e.symm_apply_apply (Sum.inr r)))⟩

/-- The vertices of a gluing are those of the two parts. -/
theorem isUnion_vertex : IsUnion t₁.outVertex t₂.inVertex f₁ f₂ := by
  have h := isGluing_complex hW h₁ h₂
  refine ⟨h₁.strictMono.injective, h₂.strictMono.injective, h.comm, fun v => ?_, fun a b hab => ?_⟩
  · refine (h.exists_mem {v} (t.toTriangulation.complex.singleton_mem v)).imp ?_ ?_ <;>
    · rintro ⟨s, -, hs⟩
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_singleton_self v)
      exact ⟨x, hx⟩
  · obtain ⟨s, -, hs⟩ := h.inter {a} (t₁.toTriangulation.complex.singleton_mem a) {b}
      (t₂.toTriangulation.complex.singleton_mem b) (by simp [hab])
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_singleton_self a)
    exact ⟨x, hx⟩

omit h₂ in
/-- The vertices of the source of a gluing. -/
theorem inVertex_gluing : t.inVertex = f₁ ∘ t₁.inVertex := funext fun v => by
  refine t.toTriangulation.complex.vertex_injective (t.toTriangulation.toHomeomorph.injective ?_)
  rw [(isSubtriangulation_in t).vertex_eq, Function.comp_apply, h₁.vertex_eq,
    (isSubtriangulation_in t₁).vertex_eq, ← hW.comp_inEnd_eq]
  rfl

omit h₁ in
/-- The vertices of the target of a gluing. -/
theorem outVertex_gluing : t.outVertex = f₂ ∘ t₂.outVertex := funext fun v => by
  refine t.toTriangulation.complex.vertex_injective (t.toTriangulation.toHomeomorph.injective ?_)
  rw [(isSubtriangulation_out t).vertex_eq, Function.comp_apply, h₂.vertex_eq,
    (isSubtriangulation_out t₂).vertex_eq, ← hW.comp_outEnd_eq]
  rfl

omit h₁ h₂ in
/-- The tetrahedra of a triangulated subspace with the same signs have the same orderings. -/
theorem comp_toFun_mem_signedOrderings {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
    {T₀ : TriangulationB S} {T : TriangulationB Z} {j : C(S, Z)}
    {ι : Fin T₀.numVertices → Fin T.numVertices} (h : IsSubtriangulation T₀ T j ι)
    {ε₀ : T₀.Simplex 3 → ℤˣ} {ε : T.Simplex 3 → ℤˣ} (hε : ∀ r, ε (h.simplex r) = ε₀ r)
    (σ : T₀.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    ι ∘ σ.toFun ∈ T.signedOrderings (fun s => -ε s) ↔
      σ.toFun ∈ T₀.signedOrderings fun s => -ε₀ s := by
  let hι : IsOrdEmbedding ι T₀.complex.toPreAbstractSimplicialComplex
    T.complex.toPreAbstractSimplicialComplex := ⟨h.isEnd.1, h.isEnd.2.1, h.isEnd.2.2⟩
  have e : T.ordTetrahedronEquiv (σ.push hι) = h.simplex (T₀.ordTetrahedronEquiv σ) :=
    Subtype.ext (by
      change ({ι _, ι _, ι _, ι _} : Finset _) = Finset.image ι {_, _, _, _}
      simp only [Finset.image_insert, Finset.image_singleton])
  rw [← OrdTetrahedron.toFun_push hι, toFun_mem_signedOrderings_neg, toFun_mem_signedOrderings_neg,
    e, hε]

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {n : ℕ} (S : Fin n → {Y : C // IsSimpleObject k Y})

/-- **The gluing law** in given bases of the state spaces of the triangles. -/
theorem matrix_gluing (b : TriangleBases k C) : (basisCoordinates S b).matrix t =
    (basisCoordinates S b).matrix t₂ * (basisCoordinates S b).matrix t₁ := by
  have h := stateSumIn_eq_mul_of_isGluing (S := S) (isGluing_complex hW h₁ h₂)
    (isUnion_vertex hW h₁ h₂) b Finset.univ
    (comp_toFun_mem_signedOrderings h₁ (sign_gluing hW h₁ h₂).1)
    (comp_toFun_mem_signedOrderings h₂ (sign_gluing hW h₁ h₂).2)
    (isSubtriangulation_in t₁).isEnd (isSubtriangulation_out t₂).isEnd
  rw [← inVertex_gluing hW h₁, ← outVertex_gluing hW h₂] at h
  exact h

/-- **The gluing law.**  The state sum of a triangulated gluing of two bordisms is the product of
those of the two. -/
theorem stateSum_gluing (hC : IsFiniteSemisimpleSpherical k C)
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C))) :
    t.stateSum S = t₂.stateSum S * t₁.stateSum S := by
  simp only [stateSum_eq_matrix hC hdim hS]
  exact matrix_gluing hW h₁ h₂ S _

end FurtherTheory

end

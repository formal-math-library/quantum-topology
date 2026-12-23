import Canon.InfinityCat.Simplices
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Maps out of boundaries of simplices and maps into nerves of preorders

## Maps out of boundaries

Tools for building maps `∂Δ[n] ⟶ X` and for deciding whether they extend to `Δ[n]`.

* `SSet.boundary.exists_desc`, `SSet.boundary.exists_desc₁`: a compatible family of faces glues
  to a map out of the boundary.
* `InfinityCat.boundary_ι_comp_eq_iff`: a simplex extends a map out of the boundary exactly
  when its faces are the faces of that map.
* `InfinityCat.boundary_one_extension_iff`, `InfinityCat.boundary_two_extension_iff`: for
  `∂Δ[1]` and `∂Δ[2]` the extension problem is the existence of an edge, respectively of a
  `2`-simplex bounding a triangle of edges.
* `InfinityCat.existsUnique_boundary_extension_of_isCoskeletal`: maps from `∂Δ[m]`, `m ≥ 3`,
  into a `2`-coskeletal simplicial set extend uniquely.
* `InfinityCat.nerve_boundary_extension_of_isInitial` and its two converses: in the nerve of a
  category, the extension property for boundaries at a vertex `X` says that `X` is an initial
  object.

## Maps into the nerve of a preorder

A map from a simplicial set `X` to the nerve of a preorder `P` is the same as a function from
the vertices of `X` to `P` that is monotone along every edge of `X`.

* `InfinityCat.nerveHomMk`: the map `X ⟶ nerve P` given by such a function.
* `InfinityCat.nerve_hom_ext`: two maps `X ⟶ nerve P` that agree on vertices are equal.
* `InfinityCat.nerve_le_of_edge`: a map `X ⟶ nerve P` is monotone along every edge of `X`.
* `InfinityCat.nerve_preorder_boundary_one_extension_iff`,
  `InfinityCat.nerve_preorder_boundary_extension`: a map `∂Δ[1] ⟶ nerve P` extends to `Δ[1]`
  exactly when its two vertices are ordered, and every map `∂Δ[n + 2] ⟶ nerve P` extends.
* `InfinityCat.homotopyEdge`: a map `X ⊗ Δ[1] ⟶ Y` gives an edge of `Y` for every vertex
  of `X`.
* `InfinityCat.nerve_homotopy_le`, `InfinityCat.exists_nerve_homotopy`,
  `InfinityCat.nerve_homotopy_ext`: a map `X ⊗ Δ[1] ⟶ nerve P` restricting to `f₀` and `f₁`
  over the two vertices of `Δ[1]` exists exactly when `f₀ ≤ f₁` on all vertices, and then it
  is unique.

## Horns

* `InfinityCat.horn_one_one_ι`, `InfinityCat.horn_one_one_hom_ext`: the horn `Λ[1, 1]` is the
  vertex `1` of `Δ[1]`.
* `InfinityCat.exists_horn_edge`: the edges of the horn `Λ[n + 2, i]`.
* `InfinityCat.exists_horn_extension_nerve`, `InfinityCat.exists_horn_one_extension_nerve`:
  extending maps from horns into the nerve of a preorder.
* `InfinityCat.exists_simplex_nerve`, `InfinityCat.exists_horn_two_two_nerve`: simplices of
  the nerve of a preorder and maps from the horn `Λ[2, 2]` with given vertices.

## Simplicial sets with one simplex in every dimension, or with none

* `InfinityCat.exists_homotopy_inverse_of_unique`: a map between simplicial sets with exactly
  one simplex in every dimension has an inverse up to simplicial homotopy.
* `InfinityCat.homotopyMk`: a simplicial homotopy from a map `X ⊗ Δ[1] ⟶ Y`.
* `InfinityCat.nonempty_hom_of_isEmpty`: a simplicial set without vertices maps to every
  simplicial set.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet

namespace SSet

namespace boundary

variable {n : ℕ}

/-- The multicoequalizer diagram which expresses `∂Δ[n]` as a gluing of all faces of
codimension `1` of the standard simplex along the faces of codimension `2`. -/
lemma multicoequalizerDiagram (n : ℕ) :
    Subcomplex.MulticoequalizerDiagram (boundary.{u} n)
      (ι := Fin (n + 1)) (fun j ↦ stdSimplex.face {j}ᶜ)
      (fun j k ↦ stdSimplex.face {j, k}ᶜ) where
  iSup_eq := by rw [boundary_eq_iSup]
  eq_inf j k := by
    rw [stdSimplex.face_inter_face]
    congr
    aesop

/-- The boundary is a multicoequalizer of the faces of codimension `1` of the standard
simplex along the faces of codimension `2`. -/
noncomputable def isColimit (n : ℕ) :
    IsColimit ((multicoequalizerDiagram.{u} n).multicofork.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
  (multicoequalizerDiagram n).isColimit'

variable {X : SSet.{u}}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
open stdSimplex in
/-- A family of maps `Δ[n + 1] ⟶ X` indexed by the faces of `Δ[n + 2]`, agreeing on the
faces of codimension `2`, glues to a map `∂Δ[n + 2] ⟶ X`. -/
lemma exists_desc (f : Fin (n + 3) → ((Δ[n + 1] : SSet.{u}) ⟶ X))
    (hf : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k) :
    ∃ φ : (∂Δ[n + 2] : SSet.{u}) ⟶ X, ∀ j, boundary.ι j ≫ φ = f j := by
  let c : Multicofork ((multicoequalizerDiagram.{u} (n + 2)).multispanIndex.toLinearOrder.map
      (Subcomplex.toSSetFunctor)) :=
    Multicofork.ofπ _ X (fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
      rintro ⟨⟨a, b⟩, hab : a < b⟩
      dsimp
      rw [homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ hab,
        homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ hab,
        hf a b hab])
  refine ⟨(isColimit.{u} (n + 2)).desc c, fun j ↦ ?_⟩
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso j).inv]
  simpa using! (isColimit.{u} (n + 2)).fac c (.right j)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Any two vertices of `X` are the two faces of a map `∂Δ[1] ⟶ X`. -/
lemma exists_desc₁ (f : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ X)) :
    ∃ φ : (∂Δ[1] : SSet.{u}) ⟶ X, ∀ j, boundary.ι j ≫ φ = f j := by
  let c : Multicofork ((multicoequalizerDiagram.{u} 1).multispanIndex.toLinearOrder.map
      (Subcomplex.toSSetFunctor)) :=
    Multicofork.ofπ _ X (fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
      rintro ⟨⟨a, b⟩, hab : a < b⟩
      obtain rfl : a = 0 := by
        fin_cases a
        · rfl
        · exact absurd hab (by fin_cases b <;> decide)
      obtain rfl : b = 1 := by
        fin_cases b
        · exact absurd hab (by decide)
        · rfl
      ext m ⟨x, hx⟩
      exfalso
      have h0 := hx (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (m.unop.len + 1))))
      revert h0
      generalize (stdSimplex.objEquiv x).toOrderHom 0 = y
      fin_cases y <;> simp)
  refine ⟨(isColimit.{u} 1).desc c, fun j ↦ ?_⟩
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso j).inv]
  simpa using! (isColimit.{u} 1).fac c (.right j)

end boundary

end SSet

namespace InfinityCat

variable {X : SSet.{u}}

/-- The `i`-th face of the simplex of a map `τ : Δ[n + 1] ⟶ X` is the simplex of the
restriction of `τ` along the `i`-th coface map. -/
lemma yonedaEquiv_δ_comp {n : ℕ} (i : Fin (n + 2)) (τ : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ τ) = X.δ i (SSet.yonedaEquiv τ) :=
  (yonedaEquiv_naturality (SimplexCategory.δ i) τ).symm

/-- A map `τ : Δ[n + 1] ⟶ X` extends `σ : ∂Δ[n + 1] ⟶ X` exactly when every face of the
simplex of `τ` is the corresponding face of `σ`. -/
lemma boundary_ι_comp_eq_iff {n : ℕ} (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (τ : Δ[n + 1] ⟶ X) :
    ∂Δ[n + 1].ι ≫ τ = σ ↔
      ∀ i, X.δ i (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (boundary.ι i ≫ σ) := by
  constructor
  · rintro rfl i
    rw [← yonedaEquiv_δ_comp, boundary.ι_ι_assoc]
  · intro h
    refine boundary.hom_ext fun i ↦ SSet.yonedaEquiv.injective ?_
    rw [boundary.ι_ι_assoc, yonedaEquiv_δ_comp, h]

/-- The `i`-th face inclusion `Δ[n] ⟶ ∂Δ[n + 1]` sends the vertex `j` to the vertex
`i.succAbove j`. -/
lemma boundary_ι_app_vertex (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (boundary.ι.{u} i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      boundaryVertex n (i.succAbove j) := by
  apply Subtype.ext
  change (boundary.ι.{u} i ≫ ∂Δ[n + 1].ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = _
  rw [boundary.ι_ι]
  rfl

/-- The source of the edge of a map `g : Δ[1] ⟶ X` is the image of the vertex `0`. -/
lemma δ_one_yonedaEquiv (g : (Δ[1] : SSet.{u}) ⟶ X) :
    X.δ 1 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← yonedaEquiv_δ_comp, yonedaEquiv_comp]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The target of the edge of a map `g : Δ[1] ⟶ X` is the image of the vertex `1`. -/
lemma δ_zero_yonedaEquiv (g : (Δ[1] : SSet.{u}) ⟶ X) :
    X.δ 0 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  rw [← yonedaEquiv_δ_comp, yonedaEquiv_comp]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The vertex of a map `g : Δ[0] ⟶ X` is the image of the unique vertex of `Δ[0]`. -/
lemma yonedaEquiv_zero (g : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv g = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← Category.id_comp g, yonedaEquiv_comp]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The edge of `X` from the image of the vertex `0` to the image of the vertex `1` under a
map `Δ[1] ⟶ X`. -/
def edgeOfHom (g : (Δ[1] : SSet.{u}) ⟶ X) :
    Edge (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
  Edge.mk (SSet.yonedaEquiv g) (δ_one_yonedaEquiv g) (δ_zero_yonedaEquiv g)

/-! ### The boundary of `Δ[1]` -/

/-- A map `∂Δ[1] ⟶ X` extends to `Δ[1]` exactly when there is an edge from the image of the
vertex `0` to the image of the vertex `1`. -/
lemma boundary_one_extension_iff (σ : (∂Δ[1] : SSet.{u}) ⟶ X) :
    (∃ τ : Δ[1] ⟶ X, ∂Δ[1].ι ≫ τ = σ) ↔
      Nonempty (Edge (σ.app _ (boundaryVertex 0 0)) (σ.app _ (boundaryVertex 0 1))) := by
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨edgeOfHom τ⟩
  · rintro ⟨e⟩
    refine ⟨SSet.yonedaEquiv.symm e.edge, (boundary_ι_comp_eq_iff _ _).2 fun i ↦ ?_⟩
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex]
    fin_cases i
    · exact e.tgt_eq
    · exact e.src_eq

/-- Any two vertices of `X` are the images of the two vertices of `∂Δ[1]` under some map. -/
lemma exists_boundary_one (x y : X _⦋0⦌) :
    ∃ σ : (∂Δ[1] : SSet.{u}) ⟶ X,
      σ.app _ (boundaryVertex 0 0) = x ∧ σ.app _ (boundaryVertex 0 1) = y := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc₁ (X := X)
    ![SSet.yonedaEquiv.symm y, SSet.yonedaEquiv.symm x]
  refine ⟨σ, ?_, ?_⟩
  · have h := congrArg SSet.yonedaEquiv (hσ 1)
    rw [yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex] at h
    exact h.trans (Equiv.apply_symm_apply _ _)
  · have h := congrArg SSet.yonedaEquiv (hσ 0)
    rw [yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex] at h
    exact h.trans (Equiv.apply_symm_apply _ _)

/-! ### The boundary of `Δ[2]` -/

/-- The source of the `i`-th edge of a map `∂Δ[2] ⟶ X`. -/
lemma boundary_two_src (σ : (∂Δ[2] : SSet.{u}) ⟶ X) (i : Fin 3) :
    X.δ 1 (SSet.yonedaEquiv (boundary.ι i ≫ σ)) =
      σ.app _ (boundaryVertex 1 (i.succAbove 0)) := by
  rw [δ_one_yonedaEquiv, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]

/-- The target of the `i`-th edge of a map `∂Δ[2] ⟶ X`. -/
lemma boundary_two_tgt (σ : (∂Δ[2] : SSet.{u}) ⟶ X) (i : Fin 3) :
    X.δ 0 (SSet.yonedaEquiv (boundary.ι i ≫ σ)) =
      σ.app _ (boundaryVertex 1 (i.succAbove 1)) := by
  rw [δ_zero_yonedaEquiv, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]

/-- The edge from the vertex `0` to the vertex `1` in the image of a map `∂Δ[2] ⟶ X`. -/
def boundaryTwoEdge₀₁ (σ : (∂Δ[2] : SSet.{u}) ⟶ X) :
    Edge (σ.app _ (boundaryVertex 1 0)) (σ.app _ (boundaryVertex 1 1)) :=
  Edge.mk (SSet.yonedaEquiv (boundary.ι 2 ≫ σ)) (boundary_two_src σ 2) (boundary_two_tgt σ 2)

/-- The edge from the vertex `1` to the vertex `2` in the image of a map `∂Δ[2] ⟶ X`. -/
def boundaryTwoEdge₁₂ (σ : (∂Δ[2] : SSet.{u}) ⟶ X) :
    Edge (σ.app _ (boundaryVertex 1 1)) (σ.app _ (boundaryVertex 1 2)) :=
  Edge.mk (SSet.yonedaEquiv (boundary.ι 0 ≫ σ)) (boundary_two_src σ 0) (boundary_two_tgt σ 0)

/-- The edge from the vertex `0` to the vertex `2` in the image of a map `∂Δ[2] ⟶ X`. -/
def boundaryTwoEdge₀₂ (σ : (∂Δ[2] : SSet.{u}) ⟶ X) :
    Edge (σ.app _ (boundaryVertex 1 0)) (σ.app _ (boundaryVertex 1 2)) :=
  Edge.mk (SSet.yonedaEquiv (boundary.ι 1 ≫ σ)) (boundary_two_src σ 1) (boundary_two_tgt σ 1)

/-- A map `∂Δ[2] ⟶ X` extends to `Δ[2]` exactly when its three edges bound a `2`-simplex. -/
lemma boundary_two_extension_iff (σ : (∂Δ[2] : SSet.{u}) ⟶ X) :
    (∃ τ : Δ[2] ⟶ X, ∂Δ[2].ι ≫ τ = σ) ↔
      Nonempty (Edge.CompStruct (boundaryTwoEdge₀₁ σ) (boundaryTwoEdge₁₂ σ)
        (boundaryTwoEdge₀₂ σ)) := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h := (boundary_ι_comp_eq_iff σ τ).1 hτ
    exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv τ) (h 2) (h 0) (h 1)⟩
  · rintro ⟨c⟩
    refine ⟨SSet.yonedaEquiv.symm c.simplex, (boundary_ι_comp_eq_iff _ _).2 fun i ↦ ?_⟩
    rw [Equiv.apply_symm_apply]
    fin_cases i
    · exact c.d₀
    · exact c.d₁
    · exact c.d₂

/-- Three edges forming a triangle are the edges of a map `∂Δ[2] ⟶ X`, which extends to
`Δ[2]` exactly when the triangle bounds a `2`-simplex. -/
lemma exists_boundary_two {x₀ x₁ x₂ : X _⦋0⦌} (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂)
    (e₀₂ : Edge x₀ x₂) :
    ∃ σ : (∂Δ[2] : SSet.{u}) ⟶ X, σ.app _ (boundaryVertex 1 0) = x₀ ∧
      ((∃ τ : Δ[2] ⟶ X, ∂Δ[2].ι ≫ τ = σ) ↔ Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂)) := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := X) (n := 0)
    ![SSet.yonedaEquiv.symm e₁₂.edge, SSet.yonedaEquiv.symm e₀₂.edge,
      SSet.yonedaEquiv.symm e₀₁.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | simp)
  have h₀ : SSet.yonedaEquiv (boundary.ι 0 ≫ σ) = e₁₂.edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  have h₁ : SSet.yonedaEquiv (boundary.ι 1 ≫ σ) = e₀₂.edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  have h₂ : SSet.yonedaEquiv (boundary.ι 2 ≫ σ) = e₀₁.edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  refine ⟨σ, ?_, ?_, ?_⟩
  · have h := boundary_two_src σ 2
    rw [h₂, e₀₁.src_eq] at h
    exact h.symm
  · rintro ⟨τ, hτ⟩
    have h := (boundary_ι_comp_eq_iff σ τ).1 hτ
    exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv τ) ((h 2).trans h₂) ((h 0).trans h₀)
      ((h 1).trans h₁)⟩
  · rintro ⟨c⟩
    refine ⟨SSet.yonedaEquiv.symm c.simplex, (boundary_ι_comp_eq_iff _ _).2 fun i ↦ ?_⟩
    rw [Equiv.apply_symm_apply]
    fin_cases i
    · exact c.d₀.trans h₀.symm
    · exact c.d₁.trans h₁.symm
    · exact c.d₂.trans h₂.symm

/-! ### Coskeletal targets -/

/-- A map into a `2`-coskeletal simplicial set extends uniquely along any map that is
bijective on simplices of dimension at most `2`. -/
theorem existsUnique_extension_of_isCoskeletal {A B : SSet.{u}}
    [SimplicialObject.IsCoskeletal X 2] (i : A ⟶ B)
    (hi : ∀ k : ℕ, k ≤ 2 → Function.Bijective (i.app (op ⦋k⦌))) (σ : A ⟶ X) :
    ∃! τ : B ⟶ X, i ≫ τ = σ := by
  let L := (SimplexCategory.Truncated.inclusion 2).op
  let e : ∀ K : SSet.{u}, (K ⟶ X) ≃ (L ⋙ K ⟶ L ⋙ X) := fun K ↦
    Functor.homEquivOfIsRightKanExtension X (𝟙 (L ⋙ X)) K
  have he : ∀ (K : SSet.{u}) (φ : K ⟶ X), e K φ = Functor.whiskerLeft L φ := fun K φ ↦ by
    simp [e, Functor.homEquivOfIsRightKanExtension]
  have : IsIso (Functor.whiskerLeft L i) := by
    have : ∀ d, IsIso ((Functor.whiskerLeft L i).app d) := by
      rintro ⟨⟨d, hd⟩⟩
      induction d using SimplexCategory.rec with | _ k =>
      rw [isIso_iff_bijective]
      exact hi k hd
    exact NatIso.isIso_of_isIso_app _
  refine ⟨(e B).symm (inv (Functor.whiskerLeft L i) ≫ e A σ), ?_, ?_⟩
  · apply (e A).injective
    rw [he, Functor.whiskerLeft_comp, ← he B, Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc]
  · intro τ hτ
    rw [Equiv.eq_symm_apply, ← hτ, he, he, Functor.whiskerLeft_comp, IsIso.inv_hom_id_assoc]

/-- The inclusion of the boundary of `Δ[m]` is bijective on simplices of dimension less than
`m`. -/
lemma boundary_ι_app_bijective {m k : ℕ} (h : k < m) :
    Function.Bijective ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι.app (op ⦋k⦌)) := by
  refine ⟨fun a b hab ↦ Subtype.ext hab, fun y ↦ ⟨⟨y, ?_⟩, rfl⟩⟩
  rw [boundary_obj_eq_univ k m h]
  exact Set.mem_univ y

/-- Every map from a simplex of dimension less than `m` to `Δ[m]` factors through the
boundary. -/
lemma exists_boundary_lift {m k : ℕ} (h : k < m) (τ : (Δ[k] : SSet.{u}) ⟶ Δ[m]) :
    ∃ τ' : Δ[k] ⟶ (∂Δ[m] : SSet.{u}), τ' ≫ ∂Δ[m].ι = τ := by
  have hmem : SSet.yonedaEquiv τ ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj (op ⦋k⦌) := by
    rw [boundary_obj_eq_univ k m h]
    exact Set.mem_univ _
  refine ⟨SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv τ, hmem⟩, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (fun z ↦ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι.app (op ⦋k⦌) z)
    (SSet.yonedaEquiv.apply_symm_apply (⟨SSet.yonedaEquiv τ, hmem⟩ : (∂Δ[m] : SSet.{u}).obj _))

/-- Every map from the boundary of `Δ[m]`, `m ≥ 3`, to a `2`-coskeletal simplicial set
extends uniquely to `Δ[m]`. -/
theorem existsUnique_boundary_extension_of_isCoskeletal [SimplicialObject.IsCoskeletal X 2]
    {m : ℕ} (hm : 3 ≤ m) (σ : (∂Δ[m] : SSet.{u}) ⟶ X) :
    ∃! τ : Δ[m] ⟶ X, ∂Δ[m].ι ≫ τ = σ :=
  existsUnique_extension_of_isCoskeletal _ (fun _ hk ↦ boundary_ι_app_bijective (by omega)) σ

end InfinityCat

/-! ### Boundaries of simplices in the nerve of a category -/

namespace InfinityCat

section Nerve

universe v

variable {C : Type u} [Category.{v} C]

/-- In the nerve of a category, a triangle of edges bounds a `2`-simplex exactly when the
corresponding triangle of morphisms commutes. -/
lemma nerve_nonempty_compStruct_iff {x₀ x₁ x₂ : ComposableArrows C 0}
    (e₀₁ : (nerve C).Edge x₀ x₁) (e₁₂ : (nerve C).Edge x₁ x₂) (e₀₂ : (nerve C).Edge x₀ x₂) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      nerve.homEquiv e₀₁ ≫ nerve.homEquiv e₁₂ = nerve.homEquiv e₀₂ := by
  obtain ⟨x₀, rfl⟩ := nerveEquiv.symm.surjective x₀
  obtain ⟨x₁, rfl⟩ := nerveEquiv.symm.surjective x₁
  obtain ⟨x₂, rfl⟩ := nerveEquiv.symm.surjective x₂
  obtain ⟨f₀₁, rfl⟩ := nerve.edgeMk_surjective e₀₁
  obtain ⟨f₁₂, rfl⟩ := nerve.edgeMk_surjective e₁₂
  obtain ⟨f₀₂, rfl⟩ := nerve.edgeMk_surjective e₀₂
  simp only [nerve.homEquiv_edgeMk]
  exact nerve.nonempty_compStruct_iff _ _ _

/-- In the nerve of a category, every map from a boundary `∂Δ[n + 1]` whose vertex `0` is an
initial object extends to `Δ[n + 1]`. -/
theorem nerve_boundary_extension_of_isInitial {X : C} (hX : IsInitial X) (n : ℕ)
    (σ : (∂Δ[n + 1] : SSet.{max u v}) ⟶ nerve C)
    (hσ : σ.app _ (boundaryVertex n 0) = nerveEquiv.symm X) :
    ∃ τ : Δ[n + 1] ⟶ nerve C, ∂Δ[n + 1].ι ≫ τ = σ := by
  obtain _ | _ | n := n
  · rw [boundary_one_extension_iff, hσ]
    exact ⟨nerve.homEquiv.symm (hX.to _)⟩
  · rw [boundary_two_extension_iff]
    refine (nerve_nonempty_compStruct_iff _ _ _).2 ?_
    have hX' : IsInitial (nerveEquiv (σ.app _ (boundaryVertex 1 0))) := by
      rw [hσ]; exact hX
    exact hX'.hom_ext _ _
  · exact (existsUnique_boundary_extension_of_isCoskeletal (by omega) σ).exists

/-- If every map `∂Δ[1] ⟶ nerve C` with vertex `0` at `X` extends to `Δ[1]`, then `X` has a
morphism to every object. -/
theorem nonempty_hom_of_nerve_boundary_one_extension {X : C}
    (h : ∀ σ : (∂Δ[1] : SSet.{max u v}) ⟶ nerve C,
      σ.app _ (boundaryVertex 0 0) = nerveEquiv.symm X → ∃ τ : Δ[1] ⟶ nerve C, ∂Δ[1].ι ≫ τ = σ)
    (Y : C) : Nonempty (X ⟶ Y) := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (X := nerve C) (nerveEquiv.symm X)
    (nerveEquiv.symm Y)
  obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (h σ h₀)
  rw [h₀, h₁] at e
  exact ⟨nerve.homEquiv e⟩

/-- If every map `∂Δ[2] ⟶ nerve C` with vertex `0` at `X` extends to `Δ[2]`, then any two
morphisms from `X` to the same object are equal. -/
theorem hom_ext_of_nerve_boundary_two_extension {X : C}
    (h : ∀ σ : (∂Δ[2] : SSet.{max u v}) ⟶ nerve C,
      σ.app _ (boundaryVertex 1 0) = nerveEquiv.symm X → ∃ τ : Δ[2] ⟶ nerve C, ∂Δ[2].ι ≫ τ = σ)
    {Y : C} (f g : X ⟶ Y) : f = g := by
  obtain ⟨σ, h₀, hσ⟩ := exists_boundary_two (nerve.edgeMk f) (nerve.edgeMk (𝟙 Y))
    (nerve.edgeMk g)
  have := (nerve.nonempty_compStruct_iff f (𝟙 Y) g).1 (hσ.1 (h σ h₀))
  rw [← this, Category.comp_id]

end Nerve

end InfinityCat

/-! ### Maps into the nerve of a preorder -/

namespace InfinityCat

section Preorder

open MonoidalCategory CartesianMonoidalCategory

variable {P : Type u} [Preorder P] {X Y : SSet.{u}}

/-- In the nerve of a preorder there is an edge from `x` to `y` exactly when `x ≤ y`. -/
theorem nerve_nonempty_edge_iff_le (x y : P) :
    Nonempty ((nerve P).Edge (nerveEquiv.symm x) (nerveEquiv.symm y)) ↔ x ≤ y :=
  ⟨fun ⟨e⟩ ↦ leOfHom (nerve.homEquiv e), fun h ↦ ⟨nerve.homEquiv.symm (homOfLE h)⟩⟩

/-- The vertex `i` of a simplex of a simplicial set. -/
def vertexOf {n : SimplexCategoryᵒᵖ} (x : X.obj n) (i : Fin (n.unop.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x

/-- The vertices of the image of a simplex under a simplicial operator. -/
lemma vertexOf_map {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : X.obj n)
    (i : Fin (m.unop.len + 1)) :
    vertexOf (X.map φ x) i = vertexOf x (φ.unop.toOrderHom i) := by
  unfold vertexOf
  rw [← Functor.map_comp_apply]
  congr 3

/-- A map of simplicial sets commutes with taking the vertices of a simplex. -/
lemma vertexOf_app {Y : SSet.{u}} (φ : X ⟶ Y) {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (i : Fin (n.unop.len + 1)) : vertexOf (φ.app n x) i = φ.app _ (vertexOf x i) :=
  (NatTrans.naturality_apply φ _ x).symm

/-- Two vertices `i ≤ j` of a simplex are joined by an edge. -/
lemma exists_edge_vertexOf {n : SimplexCategoryᵒᵖ} (x : X.obj n) {i j : Fin (n.unop.len + 1)}
    (h : i ≤ j) : ∃ e : X _⦋1⦌, X.δ 1 e = vertexOf x i ∧ X.δ 0 e = vertexOf x j := by
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  refine ⟨X.map (SimplexCategory.mkOfLe i j h).op x, ?_, ?_⟩
  · change X.map (SimplexCategory.δ 1).op _ = _
    unfold vertexOf
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    exact congrArg _ (SimplexCategory.Hom.ext_zero_left _ _)
  · change X.map (SimplexCategory.δ 0).op _ = _
    unfold vertexOf
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    exact congrArg _ (SimplexCategory.Hom.ext_zero_left _ _)

/-- The object at `i` of a simplex of the nerve is its vertex `i`. -/
lemma nerve_obj_eq_vertexOf {C : Type u} [Category.{u} C] {n : SimplexCategoryᵒᵖ}
    (y : (nerve C).obj n) (i : Fin (n.unop.len + 1)) :
    y.obj i = nerveEquiv (vertexOf (X := nerve C) y i) :=
  rfl

/-- The map from a simplicial set to the nerve of a preorder given by a function on vertices
that is monotone along every edge. -/
def nerveHomMk (f : X _⦋0⦌ → P) (hf : ∀ e : X _⦋1⦌, f (X.δ 1 e) ≤ f (X.δ 0 e)) :
    X ⟶ nerve P where
  app n := ↾fun x ↦ Monotone.functor (f := fun i ↦ f (vertexOf x i)) (fun i j hij ↦ by
    obtain ⟨e, h₁, h₀⟩ := exists_edge_vertexOf x hij
    change f (vertexOf x i) ≤ f (vertexOf x j)
    rw [← h₁, ← h₀]
    exact hf e)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine nerve.ext_of_isThin (funext fun i ↦ ?_)
    change f (vertexOf (X.map φ x) i) = f (vertexOf x (φ.unop.toOrderHom i))
    rw [vertexOf_map]

/-- On vertices, `nerveHomMk f hf` is the function `f`. -/
lemma nerveHomMk_app_zero (f : X _⦋0⦌ → P) (hf : ∀ e : X _⦋1⦌, f (X.δ 1 e) ≤ f (X.δ 0 e))
    (x : X _⦋0⦌) : (nerveHomMk f hf).app _ x = nerveEquiv.symm (f x) := by
  apply nerveEquiv.injective
  rw [Equiv.apply_symm_apply]
  change f (vertexOf x 0) = f x
  congr 1
  unfold vertexOf
  rw [SimplexCategory.const_eq_id]
  exact congrFun (congrArg (fun g : X _⦋0⦌ ⟶ X _⦋0⦌ ↦ (g : X _⦋0⦌ → X _⦋0⦌)) (X.map_id _)) x

/-- Two maps from a simplicial set to the nerve of a preorder that agree on vertices are
equal. -/
lemma nerve_hom_ext {φ ψ : X ⟶ nerve P} (h : ∀ x : X _⦋0⦌, φ.app _ x = ψ.app _ x) : φ = ψ := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine nerve.ext_of_isThin (C := P) (funext fun i ↦ ?_)
  rw [nerve_obj_eq_vertexOf, nerve_obj_eq_vertexOf, vertexOf_app, vertexOf_app, h]

/-- Two maps from a simplicial set to a standard simplex that agree on vertices are equal. -/
lemma stdSimplex_hom_ext {m : ℕ} {φ ψ : X ⟶ Δ[m]}
    (h : ∀ x : X _⦋0⦌, φ.app _ x = ψ.app _ x) : φ = ψ := by
  rw [← cancel_mono (stdSimplex.isoNerve.{u} m).hom]
  exact nerve_hom_ext fun x ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app]
    exact congrArg ((stdSimplex.isoNerve.{u} m).hom.app _) (h x)

/-- A map from a simplicial set to the nerve of a preorder is monotone along every edge. -/
lemma nerve_le_of_edge (φ : X ⟶ nerve P) (e : X _⦋1⦌) :
    nerveEquiv (φ.app _ (X.δ 1 e)) ≤ nerveEquiv (φ.app _ (X.δ 0 e)) := by
  have h₁ : φ.app _ (X.δ 1 e) = (nerve P).δ 1 (φ.app _ e) :=
    NatTrans.naturality_apply φ _ e
  have h₀ : φ.app _ (X.δ 0 e) = (nerve P).δ 0 (φ.app _ e) :=
    NatTrans.naturality_apply φ _ e
  rw [h₁, h₀]
  exact leOfHom ((φ.app _ e).map' 0 1)

/-- A map `∂Δ[1] ⟶ nerve P` into the nerve of a preorder extends to `Δ[1]` exactly when its
vertex `0` is at most its vertex `1`. -/
theorem nerve_preorder_boundary_one_extension_iff (σ : (∂Δ[1] : SSet.{u}) ⟶ nerve P) :
    (∃ τ : Δ[1] ⟶ nerve P, ∂Δ[1].ι ≫ τ = σ) ↔
      nerveEquiv (σ.app _ (boundaryVertex 0 0)) ≤ nerveEquiv (σ.app _ (boundaryVertex 0 1)) := by
  rw [boundary_one_extension_iff]
  exact ⟨fun ⟨e⟩ ↦ leOfHom (nerve.homEquiv e), fun h ↦ ⟨nerve.homEquiv.symm (homOfLE h)⟩⟩

/-- Every map `∂Δ[n + 2] ⟶ nerve P` into the nerve of a preorder extends to `Δ[n + 2]`. -/
theorem nerve_preorder_boundary_extension (n : ℕ) (σ : (∂Δ[n + 2] : SSet.{u}) ⟶ nerve P) :
    ∃ τ : Δ[n + 2] ⟶ nerve P, ∂Δ[n + 2].ι ≫ τ = σ := by
  obtain _ | n := n
  · rw [boundary_two_extension_iff]
    exact (nerve_nonempty_compStruct_iff _ _ _).2 (Subsingleton.elim _ _)
  · exact (existsUnique_boundary_extension_of_isCoskeletal (by omega) σ).exists

/-! ### Maps out of `X ⊗ Δ[1]` -/

/-- A constant map sends every vertex to the chosen vertex. -/
lemma const_app_zero (y : Y _⦋0⦌) (x : X _⦋0⦌) : (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id]
  exact congrFun (congrArg (fun g : Y _⦋0⦌ ⟶ Y _⦋0⦌ ↦ (g : Y _⦋0⦌ → Y _⦋0⦌)) (Y.map_id _)) y

/-- A map that is constant at `y` sends every vertex to `y`. -/
lemma app_zero_of_eq_const {f : X ⟶ Y} {y : Y _⦋0⦌} (h : f = const y) (x : X _⦋0⦌) :
    f.app _ x = y := by
  subst h
  exact const_app_zero y x

/-- Two maps out of a simplicial set without vertices are equal. -/
lemma hom_ext_of_isEmpty_vertex [IsEmpty (X _⦋0⦌)] (f g : X ⟶ Y) : f = g := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact isEmptyElim (vertexOf x 0)

/-- The vertex of `X ⊗ Δ[1]` over the vertex `0` of `Δ[1]` is the image under `ι₀`. -/
lemma ι₀_app_zero (x : X _⦋0⦌) :
    (ι₀ : X ⟶ X ⊗ Δ[1]).app _ x = (x, stdSimplex.obj₀Equiv.symm 0) :=
  Prod.ext rfl (const_app_zero (X := X) (Y := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) x)

/-- The vertex of `X ⊗ Δ[1]` over the vertex `1` of `Δ[1]` is the image under `ι₁`. -/
lemma ι₁_app_zero (x : X _⦋0⦌) :
    (ι₁ : X ⟶ X ⊗ Δ[1]).app _ x = (x, stdSimplex.obj₀Equiv.symm 1) :=
  Prod.ext rfl (const_app_zero (X := X) (Y := Δ[1]) (stdSimplex.obj₀Equiv.symm 1) x)

/-- Every vertex of `X ⊗ Δ[1]` lies over the vertex `0` or over the vertex `1` of `Δ[1]`. -/
lemma prod_stdSimplex_one_vertex (w : (X ⊗ Δ[1]) _⦋0⦌) :
    w = (ι₀ : X ⟶ X ⊗ Δ[1]).app _ w.1 ∨ w = (ι₁ : X ⟶ X ⊗ Δ[1]).app _ w.1 := by
  obtain ⟨x, t⟩ := w
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact Or.inl (ι₀_app_zero x).symm
  · exact Or.inr (ι₁_app_zero x).symm

/-- Two maps from `X ⊗ Δ[1]` to the nerve of a preorder that agree over both vertices of
`Δ[1]` are equal. -/
lemma nerve_homotopy_ext {H H' : X ⊗ Δ[1] ⟶ nerve P} (h₀ : ι₀ ≫ H = ι₀ ≫ H')
    (h₁ : ι₁ ≫ H = ι₁ ≫ H') : H = H' := by
  refine nerve_hom_ext fun w ↦ ?_
  obtain hw | hw := prod_stdSimplex_one_vertex w
  · rw [hw]
    exact congrFun (congrArg (fun f : X ⟶ nerve P ↦ (f.app (op ⦋0⦌) : _ → _)) h₀) w.1
  · rw [hw]
    exact congrFun (congrArg (fun f : X ⟶ nerve P ↦ (f.app (op ⦋0⦌) : _ → _)) h₁) w.1

/-- A map `H : X ⊗ Δ[1] ⟶ Y` gives, for every vertex `x` of `X`, an edge of `Y` from the
image of `x` over the vertex `0` of `Δ[1]` to its image over the vertex `1`. -/
noncomputable def homotopyEdge (H : X ⊗ Δ[1] ⟶ Y) (x : X _⦋0⦌) :
    Edge ((ι₀ ≫ H).app _ x) ((ι₁ ≫ H).app _ x) :=
  Edge.mk (H.app _ ((X.σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])) : (X ⊗ Δ[1]) _⦋1⦌))
    (by
      have h₁ : (X ⊗ Δ[1]).δ 1 ((X.σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])) : (X ⊗ Δ[1]) _⦋1⦌) =
          (ι₀ : X ⟶ X ⊗ Δ[1]).app _ x := by
        rw [ι₀_app_zero]
        refine Prod.ext ?_ ?_
        · exact congrFun (congrArg (fun g : X _⦋0⦌ ⟶ X _⦋0⦌ ↦ (g : X _⦋0⦌ → X _⦋0⦌))
            (SimplicialObject.δ_comp_σ_succ X (i := 0))) x
        · exact δ_one_yonedaEquiv (𝟙 Δ[1])
      exact (NatTrans.naturality_apply H _ _).symm.trans (congrArg (H.app _) h₁))
    (by
      have h₀ : (X ⊗ Δ[1]).δ 0 ((X.σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])) : (X ⊗ Δ[1]) _⦋1⦌) =
          (ι₁ : X ⟶ X ⊗ Δ[1]).app _ x := by
        rw [ι₁_app_zero]
        refine Prod.ext ?_ ?_
        · exact congrFun (congrArg (fun g : X _⦋0⦌ ⟶ X _⦋0⦌ ↦ (g : X _⦋0⦌ → X _⦋0⦌))
            (SimplicialObject.δ_comp_σ_self X (i := 0))) x
        · exact δ_zero_yonedaEquiv (𝟙 Δ[1])
      exact (NatTrans.naturality_apply H _ _).symm.trans (congrArg (H.app _) h₀))

/-- A map `H : X ⊗ Δ[1] ⟶ nerve P` into the nerve of a preorder increases from its
restriction over the vertex `0` to its restriction over the vertex `1`. -/
lemma nerve_homotopy_le (H : X ⊗ Δ[1] ⟶ nerve P) (x : X _⦋0⦌) :
    nerveEquiv ((ι₀ ≫ H).app _ x) ≤ nerveEquiv ((ι₁ ≫ H).app _ x) :=
  leOfHom (nerve.homEquiv (homotopyEdge H x))

/-- For two maps `f₀ f₁ : X ⟶ nerve P` into the nerve of a preorder with `f₀ ≤ f₁` on all
vertices there is a map `X ⊗ Δ[1] ⟶ nerve P` restricting to `f₀` and to `f₁` over the two
vertices of `Δ[1]`. -/
lemma exists_nerve_homotopy (f₀ f₁ : X ⟶ nerve P)
    (h : ∀ x : X _⦋0⦌, nerveEquiv (f₀.app _ x) ≤ nerveEquiv (f₁.app _ x)) :
    ∃ H : X ⊗ Δ[1] ⟶ nerve P, ι₀ ≫ H = f₀ ∧ ι₁ ≫ H = f₁ := by
  let g : (X ⊗ Δ[1]) _⦋0⦌ → P := fun w ↦
    if stdSimplex.obj₀Equiv w.2 = 0 then nerveEquiv (f₀.app _ w.1) else nerveEquiv (f₁.app _ w.1)
  have hg : ∀ e : (X ⊗ Δ[1]) _⦋1⦌, g ((X ⊗ Δ[1]).δ 1 e) ≤ g ((X ⊗ Δ[1]).δ 0 e) := by
    rintro ⟨e, t⟩
    have ht : stdSimplex.obj₀Equiv (Δ[1].δ 1 t) ≤ stdSimplex.obj₀Equiv (Δ[1].δ 0 t) :=
      stdSimplex.monotone_apply t (show (0 : Fin 2) ≤ 1 by decide)
    change g (X.δ 1 e, Δ[1].δ 1 t) ≤ g (X.δ 0 e, Δ[1].δ 0 t)
    dsimp only [g]
    split_ifs with h1 h0 h0
    · exact nerve_le_of_edge f₀ e
    · exact (nerve_le_of_edge f₀ e).trans (h _)
    · rw [h0] at ht
      exact absurd (le_antisymm ht (Fin.zero_le _)) h1
    · exact nerve_le_of_edge f₁ e
  refine ⟨nerveHomMk g hg, nerve_hom_ext fun x ↦ ?_, nerve_hom_ext fun x ↦ ?_⟩
  · change (nerveHomMk g hg).app _ ((ι₀ : X ⟶ X ⊗ Δ[1]).app _ x) = _
    rw [ι₀_app_zero]
    refine (nerveHomMk_app_zero g hg (x, _)).trans ?_
    dsimp only [g]
    rw [Equiv.apply_symm_apply, if_pos rfl]
    exact nerveEquiv.symm_apply_apply _
  · change (nerveHomMk g hg).app _ ((ι₁ : X ⟶ X ⊗ Δ[1]).app _ x) = _
    rw [ι₁_app_zero]
    refine (nerveHomMk_app_zero g hg (x, _)).trans ?_
    dsimp only [g]
    rw [Equiv.apply_symm_apply, if_neg (by decide)]
    exact nerveEquiv.symm_apply_apply _

end Preorder

/-! ### Horns -/

section Horn

open MonoidalCategory CartesianMonoidalCategory

variable {P : Type u} [Preorder P] {X Y : SSet.{u}}

/-- The horn `Λ[1, 1]` consists of the vertex `1` of `Δ[1]` and its degeneracies. -/
lemma horn_one_one_ι :
    (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι = const (stdSimplex.obj₀Equiv.symm 1) := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  obtain ⟨x, hx⟩ := x
  refine stdSimplex.ext _ _ fun j ↦ ?_
  change x j = 1
  have h2 : ∀ y : Fin (1 + 1), y = 0 ∨ y = 1 := by decide
  obtain h0 | h1 := h2 (x j)
  · refine absurd ?_ hx
    rw [Set.eq_univ_iff_forall]
    intro k
    obtain rfl | rfl := h2 k
    · exact Or.inl ⟨j, h0⟩
    · exact Or.inr rfl
  · exact h1

/-- The vertex `1` of `Δ[1]`, as a vertex of the horn `Λ[1, 1]`. -/
def hornOneVertex : (Λ[1, 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 1, by
    rw [mem_horn_iff]
    intro h
    have h0 : (0 : Fin 2) ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))) ∪ {1} := h ▸ Set.mem_univ _
    obtain ⟨j, hj⟩ | h0 := h0
    · exact absurd (show (1 : Fin 2) = 0 from hj) (by decide)
    · exact absurd h0 (by decide)⟩

/-- Two maps out of the horn `Λ[1, 1]` that agree on its vertex are equal. -/
lemma horn_one_one_eq {n : SimplexCategoryᵒᵖ} (x : (Λ[1, 1] : SSet.{u}).obj n) :
    x = (Λ[1, 1] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op hornOneVertex := by
  apply Subtype.ext
  exact (congrFun (congrArg (fun f : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1] ↦ (f.app n : _ → _))
    horn_one_one_ι) x)

/-- Two maps out of the horn `Λ[1, 1]` that agree on its vertex are equal. -/
lemma horn_one_one_hom_ext {σ σ' : (Λ[1, 1] : SSet.{u}) ⟶ Y}
    (h : σ.app _ hornOneVertex = σ'.app _ hornOneVertex) : σ = σ' := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [horn_one_one_eq x]
  exact (NatTrans.naturality_apply σ _ _).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply σ' _ _).symm)

/-- The vertex `a` of `Δ[n + 2]`, as a vertex of the horn `Λ[n + 2, i]`. -/
def hornVertex (n : ℕ) (i a : Fin (n + 3)) : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm a, by simp⟩

/-- Every vertex of the horn `Λ[n + 2, i]` is one of the vertices of `Δ[n + 2]`. -/
lemma eq_hornVertex (n : ℕ) (i : Fin (n + 3)) (x : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌) :
    x = hornVertex n i (stdSimplex.obj₀Equiv x.1) :=
  Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply x.1).symm

/-- Two vertices `a ≤ b` of a horn `Λ[n + 2, i]` are joined by an edge of the horn as soon as
`{i, a, b}` is not the set of all vertices. -/
lemma exists_horn_edge (n : ℕ) (i a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n + 2) :
    ∃ e : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌,
      (Λ[n + 2, i] : SSet.{u}).δ 1 e = hornVertex n i a ∧
        (Λ[n + 2, i] : SSet.{u}).δ 0 e = hornVertex n i b := by
  refine ⟨horn.edge (n + 2) i a b hab H, Subtype.ext ?_, Subtype.ext ?_⟩
  · refine stdSimplex.ext _ _ fun j ↦ ?_
    fin_cases j
    rfl
  · refine stdSimplex.ext _ _ fun j ↦ ?_
    fin_cases j
    rfl

/-- A map from the horn `Λ[n + 2, i]` to the nerve of a preorder whose values on the vertices
increase with the vertex extends to `Δ[n + 2]`. -/
lemma exists_horn_extension_nerve (n : ℕ) (i : Fin (n + 3))
    (σ₀ : (Λ[n + 2, i] : SSet.{u}) ⟶ nerve P)
    (h : ∀ a b : Fin (n + 3), a ≤ b →
      nerveEquiv (σ₀.app _ (hornVertex n i a)) ≤ nerveEquiv (σ₀.app _ (hornVertex n i b))) :
    ∃ σ : Δ[n + 2] ⟶ nerve P, Λ[n + 2, i].ι ≫ σ = σ₀ := by
  let f : (Δ[n + 2] : SSet.{u}) _⦋0⦌ → P := fun v ↦
    nerveEquiv (σ₀.app _ (hornVertex n i (stdSimplex.obj₀Equiv v)))
  have hf : ∀ e : (Δ[n + 2] : SSet.{u}) _⦋1⦌, f (Δ[n + 2].δ 1 e) ≤ f (Δ[n + 2].δ 0 e) :=
    fun e ↦ h _ _ (stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide))
  refine ⟨nerveHomMk f hf, nerve_hom_ext fun x ↦ ?_⟩
  refine (nerveHomMk_app_zero f hf _).trans ?_
  exact (nerveEquiv.symm_apply_apply _).trans (congrArg _ (eq_hornVertex n i x).symm)

/-- A map from the horn `Λ[1, 1]` to the nerve of a preorder extends to an edge starting at any
given element below the image of the vertex. -/
lemma exists_horn_one_extension_nerve (σ₀ : (Λ[1, 1] : SSet.{u}) ⟶ nerve P) (a : P)
    (h : a ≤ nerveEquiv (σ₀.app _ hornOneVertex)) :
    ∃ σ : Δ[1] ⟶ nerve P, Λ[1, 1].ι ≫ σ = σ₀ ∧
      σ.app _ (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm a := by
  let f : (Δ[1] : SSet.{u}) _⦋0⦌ → P := fun v ↦
    if stdSimplex.obj₀Equiv v = 0 then a else nerveEquiv (σ₀.app _ hornOneVertex)
  have hf : ∀ e : (Δ[1] : SSet.{u}) _⦋1⦌, f (Δ[1].δ 1 e) ≤ f (Δ[1].δ 0 e) := by
    intro e
    have ht : stdSimplex.obj₀Equiv (Δ[1].δ 1 e) ≤ stdSimplex.obj₀Equiv (Δ[1].δ 0 e) :=
      stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
    dsimp only [f]
    split_ifs with h1 h0 h0
    · exact le_refl a
    · exact h
    · rw [h0] at ht
      exact absurd (le_antisymm ht (Fin.zero_le _)) h1
    · exact le_refl _
  refine ⟨nerveHomMk f hf, horn_one_one_hom_ext ?_, ?_⟩
  · refine (nerveHomMk_app_zero f hf _).trans ?_
    dsimp only [f]
    rw [if_neg]
    · exact nerveEquiv.symm_apply_apply _
    · change ¬ stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = 0
      rw [Equiv.apply_symm_apply]
      decide
  · refine (nerveHomMk_app_zero f hf _).trans ?_
    dsimp only [f]
    rw [Equiv.apply_symm_apply, if_pos rfl]

/-- A map from a standard simplex to the nerve of a preorder increases along the vertices. -/
lemma nerve_le_of_vertex_le {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ nerve P) {a b : Fin (n + 1)}
    (hab : a ≤ b) :
    nerveEquiv (σ.app _ (stdSimplex.obj₀Equiv.symm a)) ≤
      nerveEquiv (σ.app _ (stdSimplex.obj₀Equiv.symm b)) := by
  have h₁ : (Δ[n] : SSet.{u}).δ 1 (stdSimplex.edge n a b hab) = stdSimplex.obj₀Equiv.symm a := by
    refine stdSimplex.ext _ _ fun j ↦ ?_
    fin_cases j
    rfl
  have h₀ : (Δ[n] : SSet.{u}).δ 0 (stdSimplex.edge n a b hab) = stdSimplex.obj₀Equiv.symm b := by
    refine stdSimplex.ext _ _ fun j ↦ ?_
    fin_cases j
    rfl
  rw [← h₁, ← h₀]
  exact nerve_le_of_edge σ _

/-- A monotone sequence in a preorder is the sequence of vertices of a simplex of the nerve. -/
lemma exists_simplex_nerve {n : ℕ} (g : Fin (n + 1) → P) (hg : Monotone g) :
    ∃ τ : (Δ[n] : SSet.{u}) ⟶ nerve P,
      ∀ k, τ.app _ (stdSimplex.obj₀Equiv.symm k) = nerveEquiv.symm (g k) := by
  let f : (Δ[n] : SSet.{u}) _⦋0⦌ → P := fun v ↦ g (stdSimplex.obj₀Equiv v)
  have hf : ∀ e : (Δ[n] : SSet.{u}) _⦋1⦌, f (Δ[n].δ 1 e) ≤ f (Δ[n].δ 0 e) :=
    fun e ↦ hg (stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide))
  refine ⟨nerveHomMk f hf, fun k ↦ (nerveHomMk_app_zero f hf _).trans ?_⟩
  dsimp only [f]
  rw [Equiv.apply_symm_apply]

/-- Two elements `a` and `b` of a preorder below a third one `c` are the vertices `0`, `1` and
`2` of a map from the horn `Λ[2, 2]` to the nerve. -/
lemma exists_horn_two_two_nerve (a b c : P) (hac : a ≤ c) (hbc : b ≤ c) :
    ∃ σ₀ : (Λ[2, 2] : SSet.{u}) ⟶ nerve P,
      ∀ k : Fin 3, σ₀.app _ (hornVertex 0 2 k) = nerveEquiv.symm (![a, b, c] k) := by
  let f : (Λ[2, 2] : SSet.{u}) _⦋0⦌ → P := fun v ↦ ![a, b, c] (stdSimplex.obj₀Equiv v.1)
  have cases : ∀ x y : Fin 3, x ≤ y →
      x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 1) := by decide
  have hf : ∀ e : (Λ[2, 2] : SSet.{u}) _⦋1⦌,
      f ((Λ[2, 2] : SSet.{u}).δ 1 e) ≤ f ((Λ[2, 2] : SSet.{u}).δ 0 e) := by
    intro e
    change ![a, b, c] (e.1 0) ≤ ![a, b, c] (e.1 1)
    obtain h | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ :=
      cases (e.1 0) (e.1 1) (stdSimplex.monotone_apply e.1 (show (0 : Fin 2) ≤ 1 by decide))
    · rw [h]
    · rw [h0, h1]
      exact hac
    · rw [h0, h1]
      exact hbc
    · refine absurd ?_ ((mem_horn_iff _ _).1 e.2)
      rw [Set.eq_univ_iff_forall]
      have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      intro k
      obtain rfl | rfl | rfl := h3 k
      · exact Or.inl ⟨0, h0⟩
      · exact Or.inl ⟨1, h1⟩
      · exact Or.inr rfl
  refine ⟨nerveHomMk f hf, fun k ↦ (nerveHomMk_app_zero f hf _).trans ?_⟩
  dsimp only [f, hornVertex]
  rw [Equiv.apply_symm_apply]

end Horn

/-! ### Simplicial sets with exactly one simplex in every dimension -/

section Unique

open MonoidalCategory CartesianMonoidalCategory

variable {A B X Y : SSet.{u}}

/-- A map between simplicial sets that have exactly one simplex in every dimension has an
inverse up to simplicial homotopy. -/
lemma exists_homotopy_inverse_of_unique (hA : ∀ n, Nonempty (Unique (A.obj n)))
    (hB : ∀ n, Nonempty (Unique (B.obj n))) (f : A ⟶ B) :
    ∃ g : B ⟶ A, Nonempty (Homotopy (f ≫ g) (𝟙 A)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 B)) := by
  have extA : ∀ {Z : SSet.{u}} (φ ψ : Z ⟶ A), φ = ψ := fun φ ψ ↦ by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨u⟩ := hA n
    exact (u.uniq _).trans (u.uniq _).symm
  have extB : ∀ {Z : SSet.{u}} (φ ψ : Z ⟶ B), φ = ψ := fun φ ψ ↦ by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨u⟩ := hB n
    exact (u.uniq _).trans (u.uniq _).symm
  let g : B ⟶ A :=
    { app := fun n ↦ ↾fun _ ↦ (hA n).some.default
      naturality := fun n m φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        obtain ⟨u⟩ := hA m
        exact (u.uniq _).trans (u.uniq _).symm }
  exact ⟨g, ⟨⟨fst _ _, extA _ _, extA _ _, extA _ _⟩⟩, ⟨⟨fst _ _, extB _ _, extB _ _, extB _ _⟩⟩⟩

/-- A simplicial homotopy from `f` to `g`, given by a map `h : X ⊗ Δ[1] ⟶ Y` restricting to `f`
and `g` over the two vertices of `Δ[1]`. -/
def homotopyMk {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (Set.notMem_empty _ x.1.2).elim

/-- A simplicial set without vertices has no simplices. -/
lemma isEmpty_obj_of_isEmpty [IsEmpty (X _⦋0⦌)] (n : SimplexCategoryᵒᵖ) : IsEmpty (X.obj n) :=
  ⟨fun x ↦ isEmptyElim (vertexOf x 0)⟩

/-- A simplicial set without vertices has a map to every simplicial set. -/
lemma nonempty_hom_of_isEmpty (Y : SSet.{u}) [IsEmpty (X _⦋0⦌)] : Nonempty (X ⟶ Y) :=
  ⟨{ app := fun n ↦ ↾fun x ↦ ((isEmpty_obj_of_isEmpty n).false x).elim
     naturality := fun n m φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact ((isEmpty_obj_of_isEmpty n).false x).elim }⟩

/-- The map of standard simplices classified by a simplex of a constant map is constant. -/
lemma map_objEquiv_const_app {B : SSet.{u}} {k : ℕ} (v : (Δ[k] : SSet.{u}) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (x : B.obj n) :
    stdSimplex.map (stdSimplex.objEquiv ((const v : B ⟶ Δ[k]).app n x)) = const v := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  apply stdSimplex.objEquiv.injective
  ext j
  rfl

/-- Whiskering with the constant map at the vertex `0` of `Δ[1]` is the first projection
followed by `ι₀`. -/
lemma whiskerLeft_const_zero (S A : SSet.{u}) :
    S ◁ (const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]) = fst S A ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, ι₀_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₀_snd]
    rfl

/-- Whiskering with the constant map at the vertex `1` of `Δ[1]` is the first projection
followed by `ι₁`. -/
lemma whiskerLeft_const_one (S A : SSet.{u}) :
    S ◁ (const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]) = fst S A ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₁_snd]
    rfl

end Unique

end InfinityCat

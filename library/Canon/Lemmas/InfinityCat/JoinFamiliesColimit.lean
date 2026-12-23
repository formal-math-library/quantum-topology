import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Cocones in the underlying ∞-category of finite families in a join-semilattice

The underlying ∞-category of `JoinFam.proj L`, the fibre over `⟨1⟩`, is the nerve of the
category of one-member families of elements of `L`: its vertices carry elements of `L`,
increasing along edges, and every assignment of elements of `L` to the vertices of a simplicial
set that increases along edges comes from a map to it.  The vertex of a cocone carries an upper
bound of the elements carried by the diagram; so when `L` has no greatest element the
underlying ∞-category does not have the colimits of the shape of the nerve of `L`.

## Main definitions and results

* `InfinityCat.JoinFam.val`: the element of `L` carried by a vertex of the underlying
  ∞-category; `InfinityCat.JoinFam.val_mono`: it increases along edges.
* `InfinityCat.JoinFam.lift`: the map to the underlying ∞-category given by an assignment of
  elements of `L` to vertices that increases along edges.
* `InfinityCat.JoinFam.exists_forall_le_of_hasColimitsOfShape`: if the underlying
  ∞-category has colimits of shape `K`, every such assignment on `K` is bounded above.
* `InfinityCat.JoinFam.not_hasColimitsOfShape_nerve`: if `L` has no greatest element, the
  underlying ∞-category has no colimits of the shape of the nerve of `L`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace JoinFam

variable {L : Type w} [Preorder L]

/-- The element of `L` carried by a vertex of the underlying ∞-category of the finite families
of elements of `L`: the one member of the family. -/
noncomputable def val (c : (underlying (proj L) : SSet.{w}) _⦋0⦌) : L :=
  (nerveEquiv ((fibreIso 1).inv.app _ c)).mem 0

/-- The element carried by the source of an edge of the underlying ∞-category is at most the
element carried by its target. -/
theorem val_mono (e : (underlying (proj L) : SSet.{w}) _⦋1⦌) :
    val ((underlying (proj L) : SSet.{w}).δ 1 e) ≤
      val ((underlying (proj L) : SSet.{w}).δ 0 e) := by
  unfold val
  rw [δ_naturality_apply, δ_naturality_apply]
  exact (((fibreIso (L := L) 1).inv.app _ e).map (homOfLE (Fin.zero_le 1))).down 0

section Lift

variable {X : SSet.{w}} (φ : X _⦋0⦌ → L) (hφ : ∀ e : X _⦋1⦌, φ (X.δ 1 e) ≤ φ (X.δ 0 e))

include hφ in
/-- An assignment of elements of `L` to the vertices that increases along edges increases
along the vertices of every simplex. -/
theorem vertex_mono {n : SimplexCategory} (x : X.obj (op n)) {i j : Fin (n.len + 1)}
    (hij : i ≤ j) : φ (X.map (SimplexCategory.const ⦋0⦌ n i).op x) ≤
      φ (X.map (SimplexCategory.const ⦋0⦌ n j).op x) := by
  induction n using SimplexCategory.rec with | _ m => ?_
  have h := hφ (X.map (SimplexCategory.mkOfLe i j hij).op x)
  have h1 : X.δ 1 (X.map (SimplexCategory.mkOfLe i j hij).op x) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x := by
    change X.map (SimplexCategory.δ 1).op (X.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.eq_const_of_zero (SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe i j hij)]
    rfl
  have h0 : X.δ 0 (X.map (SimplexCategory.mkOfLe i j hij).op x) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x := by
    change X.map (SimplexCategory.δ 0).op (X.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.eq_const_of_zero (SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe i j hij)]
    rfl
  rwa [h1, h0] at h

/-- The chain of one-member families given by the values of the vertices of a simplex. -/
def liftApp {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    ComposableArrows (Fibre L 1) n.unop.len where
  obj i := ⟨fun _ => φ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)⟩
  map f := ⟨fun _ => vertex_mono φ hφ x (leOfHom f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map to the nerve of the category of one-member families given by an assignment of
elements of `L` to the vertices that increases along edges. -/
def liftNerve : X ⟶ nerve (Fibre L 1) where
  app n := ↾fun x => liftApp φ hφ x
  naturality n n' θ := by
    ext x i a
    change φ (X.map (SimplexCategory.const ⦋0⦌ n'.unop i).op (X.map θ x)) =
      φ (X.map (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom i)).op x)
    rw [← Functor.map_comp_apply]
    rfl

/-- The map to the underlying ∞-category of the finite families of elements of `L` given by an
assignment of elements of `L` to the vertices that increases along edges. -/
noncomputable def lift : X ⟶ (underlying (proj L) : SSet.{w}) :=
  liftNerve φ hφ ≫ (fibreIso 1).hom

/-- The map given by an assignment of elements of `L` to the vertices sends a vertex to a
vertex carrying the element assigned to it. -/
theorem val_lift_app (v : X _⦋0⦌) : val ((lift φ hφ).app _ v) = φ v := by
  have h1 : (fibreIso (L := L) 1).inv.app _ ((lift φ hφ).app _ v) =
      (liftNerve φ hφ).app _ v :=
    congrArg (fun F : X ⟶ nerve (Fibre L 1) => F.app _ v)
      ((Category.assoc _ _ _).trans
        ((congrArg (fun G => liftNerve φ hφ ≫ G) (fibreIso (L := L) 1).hom_inv_id).trans
          (Category.comp_id _)))
  unfold val
  rw [h1]
  change φ (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = φ v
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

end Lift

/-- The vertex of a cocone in the underlying ∞-category of the finite families of elements of
`L` carries an upper bound of the elements carried by the vertices of its diagram. -/
theorem val_le_of_cocone {K : SSet.{w}} (h : K ⊗ Δ[1] ⟶ (underlying (proj L) : SSet.{w}))
    (x : (underlying (proj L) : SSet.{w}) _⦋0⦌) (hx : ι₁ ≫ h = const x) (k : K _⦋0⦌) :
    val ((ι₀ ≫ h).app _ k) ≤ val x := by
  have hmono := val_mono (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ h))
  rw [δ_one_component h k, δ_zero_component h k, hx, const_app_vertex] at hmono
  exact hmono

/-- If the underlying ∞-category of the finite families of elements of `L` has colimits of
shape `K`, every assignment of elements of `L` to the vertices of `K` that increases along
edges is bounded above. -/
theorem exists_forall_le_of_hasColimitsOfShape {K : SSet.{w}}
    (hK : HasColimitsOfShape K (underlying (proj L) : SSet.{w})) (φ : K _⦋0⦌ → L)
    (hφ : ∀ e : K _⦋1⦌, φ (K.δ 1 e) ≤ φ (K.δ 0 e)) : ∃ y : L, ∀ k, φ k ≤ y := by
  obtain ⟨h, x, h₀, hx, -⟩ := hK (lift φ hφ)
  refine ⟨val x, fun k => ?_⟩
  have := val_le_of_cocone h x hx k
  rwa [h₀, val_lift_app] at this

/-- If `L` has no greatest element, the underlying ∞-category of the finite families of
elements of `L` does not have the colimits of the shape of the nerve of `L`: the diagram
sending each element to itself has no cocone. -/
theorem not_hasColimitsOfShape_nerve (hL : ∀ y : L, ∃ z : L, ¬ z ≤ y) :
    ¬ HasColimitsOfShape (nerve L) (underlying (proj L) : SSet.{w}) := by
  intro hK
  obtain ⟨y, hy⟩ := exists_forall_le_of_hasColimitsOfShape hK nerveEquiv
    (fun e => leOfHom (e.map (homOfLE (Fin.zero_le 1))))
  obtain ⟨z, hz⟩ := hL y
  exact hz (hy (nerveEquiv.symm z))

end JoinFam

end InfinityCat

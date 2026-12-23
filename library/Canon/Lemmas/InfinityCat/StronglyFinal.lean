import Canon.InfinityCat.Simplices
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Strongly final vertices and vertices that are final over a map

A vertex `x` of a simplicial set is strongly final when every boundary of a simplex whose last
vertex is `x` has a filler (Lurie, *Higher topos theory*, Definition 1.2.12.3), and final over a
map when such boundaries have fillers over every given filler of their image.

## Main definitions and results

* `InfinityCat.IsStronglyFinal`, `InfinityCat.IsFinalOver`: the two conditions.
* `InfinityCat.IsFinalOver.exists_extension`: maps extend over simplices whose last vertices go
  to vertices that are final over the base.
* `InfinityCat.IsFinalOver.exists_extension_vertices`: the same for values given at the vertices.
* `InfinityCat.IsStronglyFinal.nonempty_edge`: every vertex has an edge to a strongly final one.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X Z S : SSet.{u}}

/-- A vertex `x` is *strongly final* if every map `∂Δ[n] ⟶ X`, `n ≥ 1`, that sends the last
vertex to `x` extends over `Δ[n]`. -/
def IsStronglyFinal (x : X _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X),
    σ.app _ (boundaryVertex n (Fin.last (n + 1))) = x → ∃ τ : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ τ = σ

/-- A vertex `z` is *final over* `π : Z ⟶ S` if every map `∂Δ[n] ⟶ Z`, `n ≥ 1`, that sends the
last vertex to `z` extends over `Δ[n]`, lifting any given extension of its image in `S`. -/
def IsFinalOver (π : Z ⟶ S) (z : Z _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (τ : Δ[n + 1] ⟶ S),
    σ ≫ π = ∂Δ[n + 1].ι ≫ τ → σ.app _ (boundaryVertex n (Fin.last (n + 1))) = z →
      ∃ l : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ l = σ ∧ l ≫ π = τ

/-- A map given on a simplicial subset with all the vertices extends over a given map to the
base, when the last vertex of every nondegenerate simplex outside the subset goes to a vertex
that is final over the base. -/
theorem IsFinalOver.exists_extension {π : Z ⟶ S} {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (f : (A : SSet.{u}) ⟶ Z) (v : B ⟶ S)
    (hfv : f ≫ π = A.ι ≫ v)
    (hf : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      IsFinalOver π
        (f.app _ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩)) :
    ∃ F : B ⟶ Z, A.ι ≫ F = f ∧ F ≫ π = v :=
  SSet.EdgeExtension.exists_lift_of_boundaries π hA f v hfv fun n b hb hbA a ha hvert =>
    hf n b hb hbA n a _ ha (hvert _)

/-- Values at the vertices extend over a given map to the base, when the last vertex of every
nondegenerate simplex of positive dimension goes to a vertex that is final over the base. -/
theorem IsFinalOver.exists_extension_vertices {π : Z ⟶ S} {B : SSet.{u}}
    (m : B _⦋0⦌ → Z _⦋0⦌) (v : B ⟶ S) (hm : ∀ b, π.app _ (m b) = v.app _ b)
    (hfin : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      IsFinalOver π (m (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b))) :
    ∃ F : B ⟶ Z, (∀ b, F.app _ b = m b) ∧ F ≫ π = v := by
  let A : B.Subcomplex :=
    { obj := fun k => {x | ∃ b : B _⦋0⦌, x = B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op b}
      map := by
        rintro k l φ _ ⟨b, rfl⟩
        exact ⟨b, (Functor.map_comp_apply B _ φ b).symm⟩ }
  have hid : ∀ {W : SSet.{u}} (w : W _⦋0⦌),
      W.map (SimplexCategory.const (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop ⦋0⦌ 0).op w = w := fun w => by
    rw [Subsingleton.elim (SimplexCategory.const _ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => ⟨b, (hid b).symm⟩
  have hvert : ∀ (k : SimplexCategoryᵒᵖ) (b : B _⦋0⦌) (i : Fin (k.unop.len + 1)),
      B.map (SimplexCategory.const ⦋0⦌ k.unop i).op
        (B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op b) = b := fun k b i => by
    rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
      Functor.map_id_apply]
  let f : (A : SSet.{u}) ⟶ Z :=
    { app := fun k => ↾fun x => Z.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
        (m (B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op x.1))
      naturality := fun k l φ => ConcreteCategory.hom_ext _ _ fun ⟨_, b, hb⟩ => by
        subst hb
        change Z.map _ (m (B.map _ (B.map φ _))) = Z.map φ (Z.map _ (m (B.map _ _)))
        rw [← Functor.map_comp_apply B _ φ, ← Functor.map_comp_apply Z _ φ, hvert]
        exact congrArg₂ (fun a c => Z.map a (m c))
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) (hvert l b 0) }
  have hf : ∀ b : B _⦋0⦌, f.app _ ⟨b, hA b⟩ = m b := fun b =>
    (hid _).trans (congrArg m (by
      rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id, Functor.map_id_apply]))
  obtain ⟨F, hF, hFπ⟩ := IsFinalOver.exists_extension A hA f v (by
      ext k ⟨_, b, rfl⟩
      change π.app k (Z.map _ (m (B.map _ _))) = v.app k (B.map _ b)
      rw [NatTrans.naturality_apply, hvert, hm, NatTrans.naturality_apply])
    fun n b hb _ => by rw [hf]; exact hfin n b hb
  exact ⟨F, fun b => (congrArg (fun φ => φ.app _ ⟨b, hA b⟩) hF).trans (hf b), hFπ⟩

/-- Every vertex has an edge to a strongly final vertex. -/
theorem IsStronglyFinal.nonempty_edge {x : X _⦋0⦌} (hx : IsStronglyFinal x) (y : X _⦋0⦌) :
    Nonempty (Edge y x) := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (X := X) y x
  exact (boundary_one_extension_iff σ).1 (hx 0 σ h₁) |>.map fun E =>
    Edge.mk E.edge (E.src_eq.trans h₀) (E.tgt_eq.trans h₁)

end InfinityCat

import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Evaluation on homotopy categories

A homotopy gives a natural transformation of the functors on homotopy categories.  In particular
evaluation of diagrams at a vertex of the shape gives a functor of homotopy categories and an
edge of the shape a natural transformation between two of these.

## Main definitions and results

* `InfinityCat.hoNatTrans`: the natural transformation of a homotopy.
* `InfinityCat.evalHomotopy`: the homotopy of evaluations along an edge of the shape.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {X Y K C : SSet.{u}}

/-- The natural transformation of functors of homotopy categories given by a homotopy. -/
def hoNatTrans [Quasicategory Y] {F G : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = F)
    (h₁ : ι₁ ≫ h = G) : (hoFunctor.map F).toFunctor ⟶ (hoFunctor.map G).toFunctor :=
  HomotopyCategory.mkNatTrans
    (fun x => HomotopyCategory.homMk (MapEdge.component h h₀ h₁ x).toTruncated)
    fun _ _ e => (homMk_component_square h h₀ h₁ (SSet.Edge.ofTruncated e)).symm

/-- Edges with the same simplex have the same class, along the equalities of their ends. -/
theorem homMk_eq_conj_of_edge_eq {x y x' y' : X _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (h : e.edge = e'.edge) (hx : x = x') (hy : y = y') :
    HomotopyCategory.homMk e.toTruncated =
      eqToHom (congrArg hoObj hx) ≫ HomotopyCategory.homMk e'.toTruncated ≫
        eqToHom (congrArg hoObj hy).symm := by
  subst hx hy
  obtain rfl : e = e' := Edge.ext h
  simp only [eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm

/-- The homotopy of evaluations along an edge of the shape. -/
def evalHomotopy (C : SSet.{u}) (e : Δ[1] ⟶ K) : (ihom K).obj C ⊗ Δ[1] ⟶ C :=
  lift (snd _ _ ≫ e) (fst _ _) ≫ (ihom.ev K).app C

/-- The homotopy starts at the source. -/
theorem ι₀_evalHomotopy (e : Δ[1] ⟶ K) :
    ι₀ ≫ evalHomotopy C e = SSet.evalAt C (e.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [evalHomotopy, comp_lift_assoc, ← Category.assoc ι₀, ι₀_snd, ι₀_fst, const_comp]
  rfl

/-- The homotopy ends at the target. -/
theorem ι₁_evalHomotopy (e : Δ[1] ⟶ K) :
    ι₁ ≫ evalHomotopy C e = SSet.evalAt C (e.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [evalHomotopy, comp_lift_assoc, ← Category.assoc ι₁, ι₁_snd, ι₁_fst, const_comp]
  rfl

/-- The homotopy of evaluations is compatible with restriction of diagrams. -/
theorem pre_whiskerRight_evalHomotopy {L : SSet.{u}} (φ : L ⟶ K) (e : Δ[1] ⟶ L) :
    (MonoidalClosed.pre φ).app C ▷ Δ[1] ≫ evalHomotopy C e = evalHomotopy C (e ≫ φ) := by
  rw [evalHomotopy, evalHomotopy, comp_lift_assoc, ← Category.assoc (_ ▷ _), whiskerRight_snd,
    whiskerRight_fst, ← lift_whiskerLeft_assoc, MonoidalClosed.id_tensor_pre_app_comp_ev,
    lift_whiskerRight_assoc, Category.assoc]

end InfinityCat

import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdge
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransportNerve

/-!
# Arrows between colimit cones of one family

Let `F` be a map on the nerve of a category `L` to the source of a coCartesian fibration `p` over
the nerve of a category, and let a transformation of cones in `L` go from one cone that `F` sends
to a colimit cone over `p` to another, such that `F` sends its components on the index category to
coCartesian edges.  Then `F` sends its component at the apex to a coCartesian edge: the composed
cone is a colimit cone, being the start of a coCartesian homotopy to the second one (Lurie,
*Higher topos theory*, Proposition 4.3.1.9).

## Main results

* `InfinityCat.NerveCone.isCoCartesianEdge_app_apex`
-/

universe v u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K L D : Type u} [Category.{v} K] [Category.{v} L] [Category.{v} D]

variable {A B : Join K (Fin 1) ⥤ L} (τ : A ⟶ B)

/-- The cone of a transformation: the first cone, followed by the component at the apex. -/
def apexCone : Join K (Fin 2) ⥤ L :=
  Join.mkFunctor (Join.inclLeft K (Fin 1) ⋙ A) (ComposableArrows.mk₁ (τ.app (.right 0)))
    { app := fun x ↦ A.map (Join.edge x.1 0) ≫
        (ComposableArrows.mk₁ (τ.app (.right 0))).map (homOfLE (Fin.zero_le x.2))
      naturality := fun x y g ↦ by
        change A.map ((Join.inclLeft K (Fin 1)).map g.1) ≫ A.map (Join.edge y.1 0) ≫ _ =
          (A.map (Join.edge x.1 0) ≫ _) ≫ (ComposableArrows.mk₁ (τ.app (.right 0))).map g.2
        refine (A.map_comp_assoc _ _ _).symm.trans (Eq.trans ?_ ((congrArg
          (A.map (Join.edge x.1 0) ≫ ·)
            ((ComposableArrows.mk₁ (τ.app (.right 0))).map_comp (homOfLE (Fin.zero_le x.2))
              g.2)).trans (Category.assoc _ _ _).symm))
        rfl }

/-- At the first vertex it is the first cone. -/
theorem inclZero_comp_apexCone : inclZero K 1 ⋙ apexCone τ = A := by
  refine CategoryTheory.Functor.hext (fun a ↦ ?_) fun a b f ↦ ?_
  · rcases a with a | a
    · rfl
    · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · cases f with
    | left a b g => rfl
    | right a b g =>
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 0 := Subsingleton.elim _ _
      exact heq_of_eq (A.map_id _).symm
    | edge c d =>
      obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq ((congrArg (A.map (Join.edge c 0) ≫ ·)
        ((ComposableArrows.mk₁ (τ.app (.right 0))).map_id 0)).trans (Category.comp_id _))

/-- At the second vertex it is the first index diagram with the second apex. -/
abbrev composedCone : Join K (Fin 1) ⥤ L :=
  mapVertices K (succVertices 0) ⋙ apexCone τ

/-- The composed cone maps to the second cone, identically at the apex. -/
def composedConeHom : composedCone τ ⟶ B where
  app
    | .left k => τ.app (.left k)
    | .right j => eqToHom (by
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl)
  naturality a b f := by
    cases f with
    | left a b g => exact τ.naturality ((Join.inclLeft K (Fin 1)).map g)
    | right a b g =>
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 0 := Subsingleton.elim _ _
      change (composedCone τ).map (𝟙 _) ≫ _ = _ ≫ B.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | edge c d =>
      obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
      change (A.map (Join.edge c 0) ≫ τ.app (.right 0)) ≫ 𝟙 _ =
        τ.app (.left c) ≫ B.map (Join.edge c 0)
      rw [Category.comp_id]
      exact τ.naturality _

variable {X : SSet.{max u v}} {p : X ⟶ nerve D}

/-- **Transformations of colimit cones are coCartesian at the apex.** -/
theorem isCoCartesianEdge_app_apex (hp : IsCoCartesianFibration p) (F : nerve L ⟶ X)
    (hA : IsColimitOver p (nerveMap A ≫ F)) (hB : IsColimitOver p (nerveMap B ≫ F))
    (hτ : ∀ k : K, IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ (τ.app (.left k))))) :
    IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ (τ.app (.right 0)))) := by
  have := hp.1
  let H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X := leftHomotopy (composedConeHom τ) ≫ F
  have hcomp : ∀ j, component H (nerveEquiv.symm j) =
      F.app (op ⦋1⦌) (ComposableArrows.mk₁ ((composedConeHom τ).app j)) := fun j ↦ by
    rw [← component_leftHomotopy (composedConeHom τ) j]
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ F).symm).trans (SSet.yonedaEquiv_comp _ F)
  let w : (nerve L) _⦋0⦌ := nerveEquiv.symm (B.obj (.right 0))
  have hapex : component H (rightVertex K 0 0) = F.app _ ((nerve L).σ 0 w) :=
    (hcomp (.right 0)).trans (congrArg (F.app _) (nerve.σ₀_mk₀_eq (B.obj (.right 0))).symm)
  have hHB : IsColimitOver p (atEnd 1 H) := by
    rw [show atEnd 1 H = nerveMap B ≫ F from (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F) (atEnd_one_leftHomotopy _))]
    exact hB
  have hH : ∀ v, IsCoCartesianEdge p (component H v) := fun v ↦ by
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
    rcases j with k | j
    · rw [hcomp]
      exact hτ k
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Eq.mpr (congrArg (IsCoCartesianEdge p) (hapex.trans (σ_naturality_apply F 0 _))) ?_
      exact isCoCartesianEdge_of_invStruct p
        ⟨(Edge.InvStruct.invStructId (F.app _ w)).ofEq rfl⟩
  have hiso : IsIso (ComposableArrows.hom
      (p.app _ (component H (rightVertex K 0 0)) : ComposableArrows D 1)) := by
    rw [hapex, show p.app _ (F.app _ ((nerve L).σ 0 w)) = (nerve D).σ 0 (p.app _ (F.app _ w)) from
      (congrArg (p.app _) (σ_naturality_apply F 0 w)).trans (σ_naturality_apply p 0 _)]
    obtain ⟨d, hd⟩ := nerveEquiv.symm.surjective (p.app _ (F.app _ w))
    rw [← hd, show (nerve D).σ 0 (nerveEquiv.symm d) = ComposableArrows.mk₁ (𝟙 d) from
      nerve.σ₀_mk₀_eq d]
    exact inferInstanceAs (IsIso (𝟙 d))
  have h₁ := IsColimitOver.atEnd_zero_of_nerve hp hHB hH hiso
  rw [show atEnd 0 H = nerveMap (mapVertices K (succVertices 0)) ≫ nerveMap (apexCone τ) ≫ F from
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (atEnd_zero_leftHomotopy _))] at h₁
  have h₀ : IsColimitOver p (nerveMap (inclZero K 1) ≫ nerveMap (apexCone τ) ≫ F) := by
    rw [show nerveMap (inclZero K 1) ≫ nerveMap (apexCone τ) ≫ F = nerveMap A ≫ F from
      congrArg (fun G ↦ nerveMap G ≫ F) (inclZero_comp_apexCone τ)]
    exact hA
  have h := IsColimitOver.isCoCartesianEdge _ h₀ h₁
  rwa [← Category.assoc, SSet.yonedaEquiv_comp, show SSet.yonedaEquiv
    (rightSimplex K 1 ≫ nerveMap (apexCone τ)) = ComposableArrows.mk₁ (τ.app (.right 0)) from
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((nerveMap (apexCone τ)).app _)
        (Equiv.apply_symm_apply _ _))).trans
          (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)] at h

end InfinityCat.NerveCone

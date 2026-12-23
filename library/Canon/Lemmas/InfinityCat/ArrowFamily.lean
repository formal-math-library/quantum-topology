import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveLift
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Cylinders to a nerve as families of arrows

A cylinder `G : Z ⊗ Δ[1] ⟶ nerve D` is the same as a map from `Z` to the nerve of the category
of arrows of `D`.  Applying this twice, two cylinders with one start and a natural family of
morphisms between their ends that carries the one to the other give a square of maps to the
nerve.

## Main definitions and results

* `InfinityCat.arrowFamily`, with `InfinityCat.arrowFamily_homotopy`: the family of a cylinder.
* `InfinityCat.exists_arrowFamilySquare`: the square of two cylinders.
-/

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D : Type (max v w)} [Category.{v} D] {Z : SSet.{max v w}}

/-- The cylinder of a family of arrows. -/
noncomputable abbrev nerveArrowCylinder (M : Z ⟶ nerve (Arrow D)) : Z ⊗ Δ[1] ⟶ nerve D :=
  (M ▷ Δ[1]) ≫ nerveHomotopy Arrow.leftToRight

theorem ι₀_nerveArrowCylinder (M : Z ⟶ nerve (Arrow D)) :
    ι₀ ≫ nerveArrowCylinder M = M ≫ nerveMap Arrow.leftFunc := by
  rw [ι₀_comp_assoc, ι₀_nerveHomotopy]

theorem ι₁_nerveArrowCylinder (M : Z ⟶ nerve (Arrow D)) :
    ι₁ ≫ nerveArrowCylinder M = M ≫ nerveMap Arrow.rightFunc := by
  rw [ι₁_comp_assoc, ι₁_nerveHomotopy]

/-- The components of the cylinder of a family of arrows are its arrows. -/
theorem arrowCylinder_component (M : Z ⟶ nerve (Arrow D)) (z : Z _⦋0⦌) :
    (nerveArrowCylinder M).app _ (Z.σ 0 z, yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w}))) =
      ComposableArrows.mk₁ (nerveEquiv (M.app _ z)).hom := by
  show (nerveHomotopy Arrow.leftToRight).app _ (M.app _ (Z.σ 0 z), _) = _
  rw [σ_naturality_apply]
  refine (component_eq_app_σ _ _).symm.trans ?_
  conv_lhs => rw [← nerveEquiv.symm_apply_apply (M.app _ z)]
  exact component_nerveHomotopy Arrow.leftToRight (nerveEquiv (M.app _ z))

/-- The family of arrows of a cylinder. -/
noncomputable def arrowFamily (G : Z ⊗ Δ[1] ⟶ nerve D) : Z ⟶ nerve (Arrow D) :=
  nerveLift (E := Arrow D) (fun z => Arrow.mk (nerve.homEquiv (homotopyEdge G z)))
    (fun {_ _} e => Arrow.homMk (nerve.homEquiv (e.map (ι₀ ≫ G))) (nerve.homEquiv (e.map (ι₁ ≫ G)))
      (homEquiv_map_comp_homotopyEdge G e))
    (fun x => Arrow.hom_ext _ _
      ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _))
      ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _)))
    fun h => Arrow.hom_ext _ _ (nerve.homEquiv_comp (h.map _)) (nerve.homEquiv_comp (h.map _))

/-- An edge of a nerve is the edge of its morphism. -/
private theorem mk₁_homEquiv {x y : (nerve D : SSet.{max v w}) _⦋0⦌} (e : Edge x y) :
    ComposableArrows.mk₁ (nerve.homEquiv e) = e.edge :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

theorem arrowFamily_app_zero (G : Z ⊗ Δ[1] ⟶ nerve D) (z : Z _⦋0⦌) :
    nerveEquiv ((arrowFamily G).app _ z) = Arrow.mk (nerve.homEquiv (homotopyEdge G z)) := by
  unfold arrowFamily
  rw [nerveLift_app_zero, Equiv.apply_symm_apply]
  exact fun h => Arrow.hom_ext _ _ (nerve.homEquiv_comp (h.map _)) (nerve.homEquiv_comp (h.map _))

theorem arrowFamily_app_one (G : Z ⊗ Δ[1] ⟶ nerve D) {x y : Z _⦋0⦌} (e : Edge x y) :
    (arrowFamily G).app _ e.edge = ComposableArrows.mk₁
      (Arrow.homMk (u := nerve.homEquiv (e.map (ι₀ ≫ G)))
        (v := nerve.homEquiv (e.map (ι₁ ≫ G))) (homEquiv_map_comp_homotopyEdge G e) :
        Arrow.mk (nerve.homEquiv (homotopyEdge G x)) ⟶
          Arrow.mk (nerve.homEquiv (homotopyEdge G y))) := by
  unfold arrowFamily
  rw [nerveLift_app_edge]
  exact fun h => Arrow.hom_ext _ _ (nerve.homEquiv_comp (h.map _)) (nerve.homEquiv_comp (h.map _))

theorem arrowFamily_leftFunc (G : Z ⊗ Δ[1] ⟶ nerve D) :
    arrowFamily G ≫ nerveMap Arrow.leftFunc = ι₀ ≫ G := by
  refine hom_ext_of_app_one fun z => ?_
  refine Eq.trans ?_ (mk₁_homEquiv.{w, v} (D := D)
    ((Edge.mk z rfl rfl : Edge (Z.δ 1 z) (Z.δ 0 z)).map (ι₀ ≫ G)))
  refine (congrArg ((nerveMap _).app _) (arrowFamily_app_one G (Edge.mk z rfl rfl))).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem arrowFamily_rightFunc (G : Z ⊗ Δ[1] ⟶ nerve D) :
    arrowFamily G ≫ nerveMap Arrow.rightFunc = ι₁ ≫ G := by
  refine hom_ext_of_app_one fun z => ?_
  refine Eq.trans ?_ (mk₁_homEquiv.{w, v} (D := D)
    ((Edge.mk z rfl rfl : Edge (Z.δ 1 z) (Z.δ 0 z)).map (ι₁ ≫ G)))
  refine (congrArg ((nerveMap _).app _) (arrowFamily_app_one G (Edge.mk z rfl rfl))).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A cylinder is that of its family of arrows. -/
theorem arrowFamily_homotopy (G : Z ⊗ Δ[1] ⟶ nerve D) : nerveArrowCylinder (arrowFamily G) = G := by
  refine cylinder_hom_ext (by rw [ι₀_nerveArrowCylinder, arrowFamily_leftFunc])
    (by rw [ι₁_nerveArrowCylinder, arrowFamily_rightFunc]) fun z => ?_
  rw [arrowCylinder_component, arrowFamily_app_zero]
  exact mk₁_homEquiv (homotopyEdge G z)

private theorem mk₁_eq_σ {a b : D} (f : a ⟶ b) (x : (nerve D : SSet.{max v w}) _⦋0⦌)
    (ha : a = nerveEquiv x) (hb : b = nerveEquiv x) (hf : f ≍ 𝟙 (nerveEquiv x)) :
    ComposableArrows.mk₁ f = (nerve D : SSet.{max v w}).σ 0 x := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  refine ComposableArrows.ext₁ rfl rfl ?_
  show _ = 𝟙 _ ≫ x.map _ ≫ 𝟙 _
  erw [x.map_id, Category.comp_id, Category.comp_id]
  rfl

/-- Two cylinders with one start and a natural family between their ends that carries the one to
the other bound a square; over a part where they agree and the family is trivial it is constant. -/
theorem exists_arrowFamilySquare (G G' : Z ⊗ Δ[1] ⟶ nerve D) (h : ι₀ ≫ G' = ι₀ ≫ G)
    (ψ : ∀ z, nerveEquiv ((ι₁ ≫ G).app _ z) ⟶ nerveEquiv ((ι₁ ≫ G').app _ z))
    (hψ : ∀ {z z' : Z _⦋0⦌} (e : Edge z z'),
      nerve.homEquiv (e.map (ι₁ ≫ G)) ≫ ψ z' = ψ z ≫ nerve.homEquiv (e.map (ι₁ ≫ G')))
    (hG : ∀ z, nerve.homEquiv (homotopyEdge G z) ≫ ψ z =
      eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ z)) h.symm) ≫
        nerve.homEquiv (homotopyEdge G' z)) :
    ∃ v : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D,
      ι₀ ≫ v = fst Z Δ[1] ≫ ι₀ ≫ G ∧ (ι₀ ▷ Δ[1]) ≫ v = G ∧ (ι₁ ▷ Δ[1]) ≫ v = G' ∧
      ∀ {Z' : SSet.{max v w}} (j : Z' ⟶ Z), (j ▷ Δ[1]) ≫ G' = (j ▷ Δ[1]) ≫ G →
        (∀ z, ψ (j.app _ z) ≍ 𝟙 (nerveEquiv ((ι₁ ≫ G).app _ (j.app _ z)))) →
        ((j ▷ Δ[1]) ▷ Δ[1]) ≫ v = (fst Z' Δ[1] ▷ Δ[1]) ≫ (j ▷ Δ[1]) ≫ G := by
  have hmap : ∀ {x y : Z _⦋0⦌} (e : Edge x y),
      nerve.homEquiv (e.map (ι₀ ≫ G)) ≫
          eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ y)) h.symm) =
        eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ x)) h.symm) ≫
          nerve.homEquiv (e.map (ι₀ ≫ G')) := by
    intro x y e
    have : ∀ (φ φ' : Z ⟶ nerve D) (h : φ' = φ), nerve.homEquiv (e.map φ) ≫
        eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ y)) h.symm) =
          eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ x)) h.symm) ≫
            nerve.homEquiv (e.map φ') := by
      rintro φ _ rfl
      simp
    exact this _ _ h
  let L : Z ⟶ nerve (Arrow (Arrow D)) := nerveLift (E := Arrow (Arrow D))
    (fun z => Arrow.mk (Arrow.homMk (f := Arrow.mk (nerve.homEquiv (homotopyEdge G z)))
      (g := Arrow.mk (nerve.homEquiv (homotopyEdge G' z)))
      (eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ z)) h.symm)) (ψ z)
      (hG z).symm))
    (fun {x y} e => Arrow.homMk
      (Arrow.homMk (nerve.homEquiv (e.map (ι₀ ≫ G))) (nerve.homEquiv (e.map (ι₁ ≫ G)))
        (homEquiv_map_comp_homotopyEdge G e))
      (Arrow.homMk (nerve.homEquiv (e.map (ι₀ ≫ G'))) (nerve.homEquiv (e.map (ι₁ ≫ G')))
        (homEquiv_map_comp_homotopyEdge G' e))
      (Arrow.hom_ext _ _ (hmap e) (hψ e)))
    (fun x => Arrow.hom_ext _ _
      (Arrow.hom_ext _ _ ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _))
        ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _)))
      (Arrow.hom_ext _ _ ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _))
        ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _))))
    fun t => Arrow.hom_ext _ _
      (Arrow.hom_ext _ _ (nerve.homEquiv_comp (t.map _)) (nerve.homEquiv_comp (t.map _)))
      (Arrow.hom_ext _ _ (nerve.homEquiv_comp (t.map _)) (nerve.homEquiv_comp (t.map _)))
  have hL : L ≫ nerveMap Arrow.leftFunc = arrowFamily G ∧
      L ≫ nerveMap Arrow.rightFunc = arrowFamily G' := by
    constructor <;>
    · refine hom_ext_of_app_one fun z => ?_
      let e : Edge (Z.δ 1 z) (Z.δ 0 z) := Edge.mk z rfl rfl
      show (nerveMap _).app _ (L.app _ e.edge) = (nerveLift _ _ _ _).app _ e.edge
      refine Eq.trans ?_ (arrowFamily_app_one _ e).symm
      show (nerveMap _).app _ (L.app _ e.edge) = _
      simp only [L, nerveLift_app_edge]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let M : Z ⊗ Δ[1] ⟶ nerve (Arrow D) := nerveArrowCylinder L
  have hG₀ : (ι₀ ▷ Δ[1]) ≫ nerveArrowCylinder M = G := by
    rw [← comp_whiskerRight_assoc, ι₀_nerveArrowCylinder, hL.1]
    exact arrowFamily_homotopy G
  have hG₁ : (ι₁ ▷ Δ[1]) ≫ nerveArrowCylinder M = G' := by
    rw [← comp_whiskerRight_assoc, ι₁_nerveArrowCylinder, hL.2]
    exact arrowFamily_homotopy G'
  have hz : ∀ z : Z _⦋0⦌, nerveEquiv (L.app _ z) = Arrow.mk (Arrow.homMk
      (f := Arrow.mk (nerve.homEquiv (homotopyEdge G z)))
      (g := Arrow.mk (nerve.homEquiv (homotopyEdge G' z)))
      (eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ z)) h.symm)) (ψ z)
      (hG z).symm) := fun z => by
    simp only [L, nerveLift_app_zero, Equiv.apply_symm_apply]
  have hj₁ : ∀ {Z' : SSet.{max v w}} (j : Z' ⟶ Z), (j ▷ Δ[1]) ≫ G' = (j ▷ Δ[1]) ≫ G →
      j ≫ ι₁ ≫ G' = j ≫ ι₁ ≫ G := fun j hj => by
    rw [← ι₁_comp_assoc, hj, ι₁_comp_assoc]
  have hM₀ : ι₀ ≫ nerveArrowCylinder M = fst Z Δ[1] ≫ ι₀ ≫ G := by
    rw [ι₀_nerveArrowCylinder]
    refine cylinder_hom_ext ?_ ?_ fun z => ?_
    · rw [← Category.assoc, ι₀_nerveArrowCylinder, hL.1, arrowFamily_leftFunc, ι₀_fst_assoc]
    · rw [← Category.assoc, ι₁_nerveArrowCylinder, hL.2, arrowFamily_leftFunc, ι₁_fst_assoc, h]
    · show (nerveMap _).app _ (M.app _ _) = (ι₀ ≫ G).app _ (Z.σ 0 z)
      rw [show M.app _ _ = _ from arrowCylinder_component L z, σ_naturality_apply, hz]
      erw [nerveMap_app_mk₁]
      exact mk₁_eq_σ _ _ rfl
        (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ z)) h)
        (eqToHom_heq_id_dom _ _ (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ z)) h.symm))
  refine ⟨nerveArrowCylinder M, hM₀, hG₀, hG₁, fun {Z'} j hj hψj => ?_⟩
  have h₁ : j ▷ Δ[1] ≫ ι₁ ≫ nerveArrowCylinder M = fst Z' Δ[1] ≫ j ≫ ι₁ ≫ G := by
    rw [ι₁_nerveArrowCylinder]
    refine cylinder_hom_ext ?_ ?_ fun z => ?_
    · rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_nerveArrowCylinder, hL.1, arrowFamily_rightFunc,
        ι₀_fst_assoc]
    · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_nerveArrowCylinder, hL.2, arrowFamily_rightFunc,
        ι₁_fst_assoc, hj₁ j hj]
    · show (nerveMap _).app _ (M.app _ (j.app _ (Z'.σ 0 z), yonedaEquiv (𝟙 Δ[1]))) =
        (j ≫ ι₁ ≫ G).app _ (Z'.σ 0 z)
      rw [σ_naturality_apply, σ_naturality_apply,
        show M.app _ _ = _ from arrowCylinder_component L (j.app _ z), hz]
      erw [nerveMap_app_mk₁]
      exact mk₁_eq_σ _ _ rfl
        (congrArg (fun φ : Z' ⟶ nerve D => nerveEquiv (φ.app _ z)) (hj₁ j hj)) (hψj z)
  have hr : ∀ (r : Z ⟶ Z ⊗ Δ[1]) (r' : Z' ⟶ Z' ⊗ Δ[1]), r' ≫ j ▷ Δ[1] = j ≫ r →
      r' ≫ fst Z' Δ[1] = 𝟙 Z' → j ▷ Δ[1] ≫ (r ▷ Δ[1] ≫ nerveArrowCylinder M) = j ▷ Δ[1] ≫ G →
      r' ▷ Δ[1] ≫ (j ▷ Δ[1]) ▷ Δ[1] ≫ nerveArrowCylinder M =
        r' ▷ Δ[1] ≫ fst Z' Δ[1] ▷ Δ[1] ≫ j ▷ Δ[1] ≫ G := by
    intro r r' hrj hrf hrG
    rw [← comp_whiskerRight_assoc, hrj, comp_whiskerRight_assoc, hrG,
      ← comp_whiskerRight_assoc r' (fst Z' Δ[1]), hrf, id_whiskerRight, Category.id_comp]
  refine cylinder_hom_ext ?_ ?_ fun w => ?_
  · rw [ι₀_comp_assoc, hM₀, whiskerRight_fst_assoc, ι₀_comp_assoc, ι₀_comp_assoc]
  · rw [ι₁_comp_assoc, h₁, ι₁_comp_assoc, ι₁_comp_assoc]
  obtain ⟨z, rfl | rfl⟩ : ∃ z, w = ι₀.app _ z ∨ w = ι₁.app _ z := by
    obtain ⟨z, t⟩ := w
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    refine ⟨z, ?_⟩
    fin_cases i
    exacts [Or.inl (Prod.ext rfl (const_app_vertex _ _).symm),
      Or.inr (Prod.ext rfl (const_app_vertex _ _).symm)]
  · have e := congrArg (fun φ : Z' ⊗ Δ[1] ⟶ nerve D =>
      φ.app _ (Z'.σ 0 z, yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w}))))
      (hr ι₀ ι₀ (ι₀_comp j) (ι₀_fst _) (by rw [hG₀]))
    rw [← σ_naturality_apply]
    exact e
  · have e := congrArg (fun φ : Z' ⊗ Δ[1] ⟶ nerve D =>
      φ.app _ (Z'.σ 0 z, yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w}))))
      (hr ι₁ ι₁ (ι₁_comp j) (ι₁_fst _) (by rw [hG₁, hj]))
    rw [← σ_naturality_apply]
    exact e

end InfinityCat

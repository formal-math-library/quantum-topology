import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction

/-!
# Invertible edges of sections over a map

An edge of coCartesian sections over a map is invertible as soon as its values at all vertices are
coCartesian, and then its value on every edge of the source is coCartesian.

## Main results

* `InfinityCat.MarkedPair.isInvertibleEdge_sectionsOver_of_forall`.
* `InfinityCat.MarkedPair.isCoCartesianEdge_sectionFamily_of_isInvertibleEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S K : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} [Quasicategory S]

/-- The family of sections over a map. -/
abbrev familyOver (q : X ⟶ S) (v : K ⟶ S) : K ⊗ (sectionsOver q v : SSet.{u}) ⟶ X :=
  sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)

/-- An edge of sections over a map with coCartesian values is invertible. -/
theorem isInvertibleEdge_sectionsOver_of_forall (hq : InnerFibration q)
    (a : (sectionsOver q v : SSet.{u}) _⦋1⦌)
    (h : ∀ x : K _⦋0⦌, IsCoCartesianEdge q ((familyOver q v).app _ (K.σ 0 x, a))) :
    (sectionsOver q v : SSet.{u}).IsInvertibleEdge a := by
  have := hq
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  let g := fst K (Δ[0] : SSet.{u}) ≫ v
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let Γ : SSet.{u} := coCartesianSections q g
  have hpt : ∀ {d : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{u}).obj d), x = y := fun x y =>
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hinv : Γ.IsInvertibleEdge a.1 := by
    refine isInvertibleEdge_coCartesianFamilies_of_forall (g := g) (Edge.mk' a.1) (z := z)
      (hpt _ _) fun x => ?_
    have hval : (lift (SSet.const x) (𝟙 _) ≫ MonoidalClosed.uncurry
        ((coCartesianSections q g).ι ≫ fst _ _)).app _ a.1 =
        (familyOver q v).app _ (K.σ 0 x, a) := by
      have e : familyOver q v = K ◁ (sectionsAt q g z).ι ≫
          MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) := by
        rw [← MonoidalClosed.uncurry_natural_left]
      rw [e]
      exact congrArg ((MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _)
        (Prod.ext (const_app_one x a.1) rfl)
    refine hval ▸ (h x).invStruct_of_degenerate (s := v.app _ x) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionFamily_comp (q := q) (g := g) (t := z)) (op ⦋1⦌))
      ((K.σ 0 x, a) : (K ⊗ (sectionsOver q v : SSet.{u}) : SSet.{u}) _⦋1⦌)).trans ?_
    exact (congrArg (fun w : K ⟶ S => w.app _ (K.σ 0 x)) (baseAt_fst v)).trans
      (σ_naturality_apply v 0 x)
  have hι : IsIso (sectionsAt q g z).ι := by
    have : ∀ d, IsIso ((sectionsAt q g z).ι.app d) := fun d => (isIso_iff_bijective _).2
      ⟨fun _ _ e => Subtype.ext e, fun y => ⟨⟨y, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const d.unop ⦋0⦌ 0, hpt _ _⟩⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  obtain ⟨I⟩ := hinv
  refine ⟨(I.map (inv (sectionsAt q g z).ι)).ofEq ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (sectionsAt q g z).ι)
    (op ⦋1⦌)) a

/-- The values on edges of an invertible edge of sections are coCartesian. -/
theorem isCoCartesianEdge_sectionFamily_of_isInvertibleEdge (hq : InnerFibration q)
    (w : K _⦋1⦌) (a : (sectionsOver q v : SSet.{u}) _⦋1⦌)
    (ha : (sectionsOver q v : SSet.{u}).IsInvertibleEdge a) :
    IsCoCartesianEdge q ((familyOver q v).app _ (w, a)) := by
  let u := familyOver q v
  let Γ : SSet.{u} := (sectionsOver q v : SSet.{u})
  let t : X _⦋2⦌ := u.app _ (K.σ 0 w, Γ.σ 1 a)
  have hδ : ∀ j : Fin 3, X.δ j t = u.app _ (K.δ j (K.σ 0 w), Γ.δ j (Γ.σ 1 a)) := fun j =>
    (δ_naturality_apply u j ((K.σ 0 w, Γ.σ 1 a) : (K ⊗ Γ : SSet.{u}) _⦋2⦌)).symm
  have h₂ : IsCoCartesianEdge q (X.δ 2 t) := by
    have e : X.δ 2 t = (lift (SSet.const (K.δ 1 w)) (𝟙 Γ) ≫ u).app _ a := by
      rw [hδ]
      refine congrArg (u.app _) (Prod.ext ?_ ?_)
      · exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) w).trans
          (const_app_one (K.δ 1 w) a).symm
      · exact δ_comp_σ_succ_apply (1 : Fin 2) a
    obtain ⟨I⟩ := ha
    rw [e]
    exact isCoCartesianEdge_of_isInvertibleEdge hq
      ((Edge.mk' a).map (lift (SSet.const (K.δ 1 w)) (𝟙 Γ) ≫ u))
      ⟨(I.map (lift (SSet.const (K.δ 1 w)) (𝟙 Γ) ≫ u)).ofEq rfl⟩
  have h₀ : IsCoCartesianEdge q (X.δ 0 t) := by
    have e : X.δ 0 t = u.app _ (w, Γ.σ 0 (Γ.δ 0 a)) := by
      rw [hδ]
      refine congrArg (u.app _) (Prod.ext ?_ ?_)
      · exact δ_comp_σ_self_apply (0 : Fin 2) w
      · exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_of_le Γ (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) a
    rw [e]
    exact isCoCartesianEdge_sectionFamily w _
  have h₁ := IsCoCartesianEdge.long_of_triangle hq t h₂ h₀
  have e : X.δ 1 t = u.app _ (w, a) := by
    rw [hδ]
    exact congrArg (u.app _) (Prod.ext (δ_comp_σ_succ_apply (0 : Fin 2) w)
      (δ_comp_σ_self_apply (1 : Fin 2) a))
  exact e ▸ h₁

end InfinityCat.MarkedPair

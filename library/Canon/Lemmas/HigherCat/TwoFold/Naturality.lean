import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.TwoFold.Values

/-!
# The classes of the values of a symmetric monoidal functor

The value of a symmetric monoidal functor at the vertices of a level extends to a map of spaces,
so that vertices in one path component have values in one path component, and up to paths it
commutes with the maps between the levels and with the maps of pointed sets.

## Main definitions

* `HigherCat.TwoFold.Cell.cls`: the path component of a cell.
* `HigherCat.TwoFold.valueClass C Z p`: the path component of the value at a cell of any
  `A⟨m⟩`.

## Main results

* `HigherCat.TwoFold.valueClass_congr`: cells in one path component have values in one.
* `HigherCat.TwoFold.π₀_mk_evalAt_map`, `HigherCat.TwoFold.valueClass_reindex`,
  `HigherCat.TwoFold.valueClass_push`: naturality.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace HigherCat

/-- Evaluation along a map, at one transformation, as a map out of the source of that map. -/
theorem coherentNat.lift_const_evalAlong_app {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}
    (d : D) {L : SSet.{u}} (a : L ⟶ F.obj d) (φ : coherentNat F G _⦋0⦌) (v : L _⦋0⦌) :
    (lift (SSet.const φ) (𝟙 L) ≫ coherentNat.evalAlong d a).app (op ⦋0⦌) v =
      (coherentNat.evalAt (G := G) d (a.app _ v)).app (op ⦋0⦌) φ := by
  have h : (SSet.const v : Δ[0] ⟶ L) ≫ lift (SSet.const φ) (𝟙 L) ≫ coherentNat.evalAlong d a =
      (SSet.const φ : Δ[0] ⟶ _) ≫ lift (𝟙 _) (SSet.const v) ≫ coherentNat.evalAlong d a := by
    simp only [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  rw [coherentNat.lift_const_evalAlong, SSet.const_comp, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

namespace TwoFold

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}

/-- The path component of a cell. -/
abbrev Cell.cls {m a b : ℕ} (p : Cell A m a b) :
    SSet.π₀ ((A.obj (m : ℕ)).obj (op (index a b))) :=
  SSet.π₀.mk p

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)) (Z : (symmMonoidalFun A C).Obj)

/-- The value of `Z` at a vertex of a level of `A⟨m⟩`. -/
noncomputable abbrev valueAt {m a b : ℕ} (p : Cell A m a b) : Cell C m a b :=
  (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ)
    (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C)
    (((m : ℕ), op (index a b)) : SegalGamma × _) p).app (op ⦋0⦌) Z

/-- The values of `Z` at the vertices of a level of `A⟨m⟩`, as a map of spaces. -/
noncomputable def valueMap (m a b : ℕ) :
    (A.obj (m : ℕ)).obj (op (index a b)) ⟶ (C.obj (m : ℕ)).obj (op (index a b)) :=
  lift (SSet.const Z) (𝟙 _) ≫
    coherentNat.evalAlong
      (F := Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} (1 + 1)).obj (zeroIndex (1 + 1))))
      (G := Functor.uncurry.obj C) (((m : ℕ), op (index a b)) : SegalGamma × _)
      (lift (𝟙 _) (SSet.const (ULift.up (Quot.mk _ (toZero (index a b))))))

/-- The map of values sends a vertex to the value at it. -/
theorem valueMap_app {m a b : ℕ} (p : Cell A m a b) :
    (valueMap C Z m a b).app (op ⦋0⦌) p = valueAt C Z p :=
  coherentNat.lift_const_evalAlong_app
    (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} (1 + 1)).obj (zeroIndex (1 + 1))))
    (G := Functor.uncurry.obj C) (((m : ℕ), op (index a b)) : SegalGamma × _)
    (lift (𝟙 _) (SSet.const (ULift.up (Quot.mk _ (toZero (index a b)))))) Z p

/-- The path component of the value of `Z` at a vertex of a level of `A⟨m⟩`. -/
noncomputable def valueClass {m a b : ℕ} (p : Cell A m a b) :
    SSet.π₀ ((C.obj (m : ℕ)).obj (op (index a b))) :=
  (valueAt C Z p).cls

/-- Cells in one path component have values in one path component. -/
theorem valueClass_congr {m a b : ℕ} {p q : Cell A m a b} (h : p.cls = q.cls) :
    valueClass C Z p = valueClass C Z q := by
  have h' := congrArg (SSet.mapπ₀ (valueMap C Z m a b)) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, valueMap_app, valueMap_app] at h'

/-- The value commutes, up to paths, with the maps of `Γ × Δᵒᵖ × Δᵒᵖ`. -/
theorem π₀_mk_evalAt_map {d d' : SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    {φ : (Functor.uncurry.obj A).obj d ⟶ (Functor.uncurry.obj A).obj d'}
    {ψ : (Functor.uncurry.obj C).obj d ⟶ (Functor.uncurry.obj C).obj d'}
    (hφ : (Functor.uncurry.obj A).map g = φ) (hψ : (Functor.uncurry.obj C).map g = ψ)
    (p : ((Functor.uncurry.obj A).obj d) _⦋0⦌) :
    SSet.π₀.mk ((coherentHom.evalAt
        (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C) d'
        (φ.app (op ⦋0⦌) p)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (ψ.app (op ⦋0⦌) ((coherentHom.evalAt
        (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C) d p).app (op ⦋0⦌) Z)) := by
  subst hφ hψ
  let F := Functor.uncurry.obj A ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} (1 + 1)).obj (zeroIndex (1 + 1)))
  let z : (F.obj d) _⦋0⦌ := ⟨p, ULift.up (Quot.mk _ (toZero d.2.unop))⟩
  let e := coherentNat.edge (F := F) Z g z
  have hz : (F.map g).app (op ⦋0⦌) z =
      ⟨((Functor.uncurry.obj A).map g).app (op ⦋0⦌) p,
        ULift.up (Quot.mk _ (toZero d'.2.unop))⟩ :=
    Prod.ext rfl (congrArg (fun f => ULift.up (Quot.mk _ f))
      (funext fun _ => Subsingleton.elim _ _))
  have h₀ : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      ((Functor.uncurry.obj C).map g).app (op ⦋0⦌) ((coherentHom.evalAt
        (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C) d p).app (op ⦋0⦌) Z) := by
    have h := congrArg SSet.yonedaEquiv (coherentNat.const_zero_comp_edge Z g z)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h
    exact h
  have h₁ : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C) d'
        (((Functor.uncurry.obj A).map g).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z := by
    have h := congrArg SSet.yonedaEquiv (coherentNat.const_one_comp_edge Z g z)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hz] at h
    exact h
  rw [← h₁, ← h₀]
  refine (SSet.mapπ₀_mk e _).symm.trans (Eq.trans ?_ (SSet.mapπ₀_mk e _))
  have hv : ∀ i : Fin 2, SSet.π₀.mk (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.π₀.mk (X := (Δ[1] : SSet.{u}))
        (vertex (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) i) := fun i => rfl
  exact congrArg (SSet.mapπ₀ e) ((hv 1).trans ((π₀_mk_vertex_eq _ 1 0).trans (hv 0).symm))

/-- The value commutes, up to paths, with the maps between the levels. -/
theorem valueClass_reindex {m a a' b b' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) (p : Cell A m a b) :
    valueClass C Z (p.reindex f g) = ((valueAt C Z p).reindex f g).cls := by
  let h := (Prod.sectR (C := SegalGamma) (m : ℕ) (Fin (1 + 1) → SimplexCategory)ᵒᵖ).map
    ((cellIndexFunctor 1 (1 + 1)).map ((f, g) :
      ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))).op
  have key : ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1),
      (Functor.uncurry.obj B).map h = (B.obj (m : ℕ)).map ((cellIndexFunctor 1 (1 + 1)).map
        ((f, g) : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))).op := by
    intro B
    show (B.map (@CategoryStruct.id SegalGamma _ (m : ℕ))).app _ ≫ _ = _
    rw [B.map_id]
    exact Category.id_comp _
  exact π₀_mk_evalAt_map C Z h (key A) (key C) p

/-- The value commutes, up to paths, with the maps of pointed sets. -/
theorem valueClass_push {m m' a b : ℕ} (f : @Quiver.Hom SegalGamma _ m m') (p : Cell A m a b) :
    valueClass C Z (p.push f) = ((valueAt C Z p).push f).cls := by
  let h := (Prod.sectL SegalGamma (op (index a b))).map f
  have key : ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1),
      (Functor.uncurry.obj B).map h = (B.map f).app (op (index a b)) := by
    intro B
    show (B.map f).app _ ≫ (B.obj (m' : ℕ)).map (𝟙 _) = _
    rw [(B.obj (m' : ℕ)).map_id]
    exact Category.comp_id _
  exact π₀_mk_evalAt_map C Z h (key A) (key C) p

end TwoFold

end HigherCat

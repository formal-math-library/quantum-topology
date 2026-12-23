/-
The arrows between the top morphisms of a target, in the proofs and in the library.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Canon.Published2.NUple.TopArrows

/-!
# Arrows between top morphisms

The proofs form the target of arrows between the top morphisms of a symmetric monoidal higher
category `C` by fixing the last index at `⦋1⦌`, and compare it with the truncation of `C` by the
source, the target and the identities.  The same levels and maps are officially the morphisms of the
highest dimension of an (n+1)-uple simplicial space, and the equalities hold at every value of `C`.

## Main statements

* `Published2.Links.NUple.arrows_eq`: the target of arrows.
* `Published2.Links.NUple.arrowSource_eq`, `Published2.Links.NUple.arrowTarget_eq`,
  `Published2.Links.NUple.identityArrow_eq`: the source, the target and the identities.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.Links.NUple

open FusionFieldTheory

variable {n : ℕ}

/-- The functor with which the proofs put a simplex behind a multi-index is the official one. -/
theorem appendIndex_eq (q : SimplexCategory) : appendIndex q = (NUple.snoc n).obj q := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  change appendEntry q j = Prod.sectR q _ ⋙ Fin.lastCases _ _ j
  induction j using Fin.lastCases with
  | last =>
    rw [appendEntry_last, Fin.lastCases_last]
    rfl
  | cast j =>
    rw [appendEntry_castSucc, Fin.lastCases_castSucc]
    rfl

/-- Equalities of the ends of a morphism can be used in steps. -/
private theorem eqToHom_conj {a a' b b' c c' : SimplexCategory} (φ : a ⟶ b) (h : c = a) (h' : b = c')
    (e : c = a') (e' : a' = a) (f : b = b') (f' : b' = c') :
    eqToHom h ≫ φ ≫ eqToHom h' = eqToHom e ≫ (eqToHom e' ≫ φ ≫ eqToHom f) ≫ eqToHom f' := by
  subst h h' e f
  simp

/-- The two functors that put a simplex behind a multi-index change in the same way with this
simplex. -/
theorem appendIndexMap_eq {q q' : SimplexCategory} (φ : q ⟶ q') :
    appendIndexMap (n := n) φ =
      eqToHom (appendIndex_eq q) ≫ (NUple.snoc n).map φ ≫ eqToHom (appendIndex_eq q').symm := by
  refine NatTrans.ext (funext fun k ↦ funext fun j ↦ ?_)
  let f : ((q, k) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (q', k) := (φ, 𝟙 k)
  rw [NatTrans.comp_app, NatTrans.comp_app, Pi.comp_apply, Pi.comp_apply, eqToHom_app, eqToHom_app,
    Functor.eqToHom_proj, Functor.eqToHom_proj]
  induction j using Fin.lastCases with
  | last =>
    have h := Functor.congr_hom (Fin.lastCases_last : Fin.lastCases (motive := fun _ : Fin (n + 1) ↦
      SimplexCategory × (Fin n → SimplexCategory) ⥤ SimplexCategory) (CategoryTheory.Prod.fst _ _)
        (fun j ↦ CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j) (Fin.last n) = _) f
    refine Eq.trans ?_ (congrArg (eqToHom _ ≫ · ≫ eqToHom _) h).symm
    simp only [appendIndexMap, NatTrans.pi', Fin.lastCases_last, NatTrans.comp_app,
      Functor.const_map_app, eqToHom_app]
    exact eqToHom_conj φ _ _ _ _ _ _
  | cast j =>
    have h := Functor.congr_hom (Fin.lastCases_castSucc j : Fin.lastCases (motive :=
      fun _ : Fin (n + 1) ↦ SimplexCategory × (Fin n → SimplexCategory) ⥤ SimplexCategory)
        (CategoryTheory.Prod.fst _ _) (fun j ↦ CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j)
          j.castSucc = _) f
    refine Eq.trans ?_ (congrArg (eqToHom _ ≫ · ≫ eqToHom _) h).symm
    simp only [appendIndexMap, NatTrans.pi', Fin.lastCases_castSucc, eqToHom_app]
    have h₁ : (appendEntry q j.castSucc).obj k = k j :=
      Functor.congr_obj (appendEntry_castSucc q j) k
    have h₂ : k j = (appendEntry q' j.castSucc).obj k :=
      (Functor.congr_obj (appendEntry_castSucc q' j) k).symm
    exact ((congrArg (eqToHom h₁ ≫ ·) (Category.id_comp (eqToHom h₂))).trans
      (eqToHom_trans h₁ h₂)).symm.trans (eqToHom_conj (𝟙 (k j)) h₁ h₂ _ _ _ _)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))

/-- The target of arrows of the proofs consists of the morphisms of the highest dimension. -/
theorem arrows_eq : arrows C = C ⋙ NUple.topArrows n :=
  congrArg (fun A ↦ C ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj (Functor.op A)) (appendIndex_eq ⦋1⦌)

/-- The restrictions of `C` along natural transformations that differ by equalities of functors
differ by the same equalities. -/
private theorem restrict_conj {A A' A'' B B' B'' : (Fin n → SimplexCategory) ⥤
    (Fin (n + 1) → SimplexCategory)} (β : A ⟶ B) (hA : A' = A) (hB : B = B') (hA' : A'' = A)
    (hB' : B = B'') :
    Functor.whiskerLeft C ((Functor.whiskeringLeft _ _ SSet.{u}).map
        (NatTrans.op (eqToHom hA ≫ β ≫ eqToHom hB))) =
      eqToHom (by rw [← hB, hB']) ≫ Functor.whiskerLeft C ((Functor.whiskeringLeft _ _ SSet.{u}).map
        (NatTrans.op (eqToHom hA' ≫ β ≫ eqToHom hB'))) ≫ eqToHom (by rw [hA, hA']) := by
  subst hA hB hA' hB'
  simp

/-- The maps from the target of arrows to the truncation for the two ends of an edge. -/
private theorem fixLastMap_eq (φ : ⦋0⦌ ⟶ ⦋1⦌) :
    (fixLastMap φ).app C ≫ eqToHom (fixLast_zero C) =
      eqToHom (arrows_eq C) ≫ Functor.whiskerLeft C ((Functor.whiskeringLeft _ _ _).map
        (NatTrans.op (eqToHom (NUple.snoc_zero n).symm ≫ (NUple.snoc n).map φ))) := by
  have h := restrict_conj C ((NUple.snoc n).map φ)
    (appendIndex_eq ⦋0⦌) (appendIndex_eq ⦋1⦌).symm (NUple.snoc_zero n).symm rfl
  rw [← appendIndexMap_eq, eqToHom_refl, Category.comp_id] at h
  refine (congrArg (· ≫ eqToHom (fixLast_zero C)) h).trans ?_
  rw [Category.assoc, Category.assoc, eqToHom_trans]
  rfl

/-- The source of the arrows of the proofs is the source of the morphisms of the highest
dimension. -/
theorem arrowSource_eq :
    arrowSource C = eqToHom (arrows_eq C) ≫ Functor.whiskerLeft C (NUple.source n) :=
  fixLastMap_eq C (SimplexCategory.δ (1 : Fin 2))

/-- The target of the arrows of the proofs is the target of the morphisms of the highest
dimension. -/
theorem arrowTarget_eq :
    arrowTarget C = eqToHom (arrows_eq C) ≫ Functor.whiskerLeft C (NUple.target n) :=
  fixLastMap_eq C (SimplexCategory.δ (0 : Fin 2))

/-- The identity arrows of the proofs are the identities among the morphisms of the highest
dimension. -/
theorem identityArrow_eq :
    identityArrow C = Functor.whiskerLeft C (NUple.identity n) ≫ eqToHom (arrows_eq C).symm := by
  have h := restrict_conj C ((NUple.snoc n).map (SimplexCategory.σ (0 : Fin 1)))
    (appendIndex_eq ⦋1⦌) (appendIndex_eq ⦋0⦌).symm rfl (NUple.snoc_zero n)
  rw [← appendIndexMap_eq, eqToHom_refl, Category.id_comp] at h
  refine (congrArg (eqToHom (fixLast_zero C).symm ≫ ·) h).trans ?_
  rw [eqToHom_trans_assoc]
  rfl

end Published2.Links.NUple

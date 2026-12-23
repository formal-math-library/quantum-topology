import Canon.Lemmas.HigherCat.DeltaPowerElements
import Canon.Lemmas.HigherCat.GammaSmashSegal

/-!
# The left unit of the smash product on Segal's category `Γ`

The smash product `⟨1⟩ ∧ ⟨m⟩` is `⟨m⟩`, naturally in `⟨m⟩`: the pair `(1, y)` corresponds to `y`.
This is the left-hand companion of `HigherCat.SegalGamma.smashRightOneIso`, which identifies
`⟨j⟩ ∧ ⟨1⟩` with `⟨j⟩`. For a functor `A` out of `Γ` it identifies the first level
`A(⟨1⟩ ∧ ⟨m⟩)` of the bar construction of `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)` with `A(⟨m⟩)`, naturally in `⟨m⟩`.

## Main definitions and results

* `HigherCat.SegalGamma.oneSmashRightIso`: the natural isomorphism from `⟨m⟩ ↦ ⟨1⟩ ∧ ⟨m⟩` to the
  identity functor of `Γ`.
* `HigherCat.SegalGamma.oneSmashRightIso_hom_app_hom_toFun_val`: its components are the identity
  on elements.
* `HigherCat.SegalGamma.smashRight_flip_obj_one`: the functor `⟨m⟩ ↦ ⟨1⟩ ∧ ⟨m⟩` is the identity
  functor of `Γ`.
-/

open CategoryTheory

namespace HigherCat

namespace SegalGamma

open InfinityCat

/-- Smashing `⟨1⟩` with a variable object `⟨m⟩` on the right is isomorphic to the identity
functor of Segal's category `Γ`: the pair `(1, y)` corresponds to `y`. -/
def oneSmashRightIso : smashRight.flip.obj (1 : ℕ) ≅ 𝟭 SegalGamma :=
  (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
    smashRight.flip.obj (1 : ℕ) ≅
      FinPtd.ofGamma.{0} ⋙ (Functor.curry.obj FinPtd.smash.{0}).obj (FinPtd.of 1) ⋙
        FinPtd.toGamma.{0}) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight FinPtd.oneSmashIso.{0} _) ≪≫
    eqToIso FinPtd.ofGamma_comp_toGamma

/-- The isomorphism from `⟨1⟩ ∧ ⟨m⟩` to `⟨m⟩` is the identity on elements. -/
theorem oneSmashRightIso_hom_app_hom_toFun_val (m : ℕ) (x : Fin (1 * m + 1)) :
    ((oneSmashRightIso.hom.app (m : ℕ)).hom.toFun x).val = x.val := by
  have h : oneSmashRightIso.hom.app (m : ℕ) =
      FinPtd.gammaHom (fun i : Fin (1 * m) => some (finProdFinEquiv.symm i).2) ≫
        eqToHom (Functor.congr_obj FinPtd.ofGamma_comp_toGamma.{0} (m : ℕ)) := by
    simp only [oneSmashRightIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      eqToIso.hom, eqToHom_app]
    rfl
  rw [h]
  refine (eqToHom_hom_toFun_val (a := m) (b := m)
    (Functor.congr_obj FinPtd.ofGamma_comp_toGamma.{0} (m : ℕ))
    ((FinPtd.gammaHom fun i : Fin (1 * m) => some (finProdFinEquiv.symm i).2).hom.toFun x)).trans ?_
  refine Fin.cases rfl (fun i => ?_) x
  rw [FinPtd.gammaHom_succ]
  change (finProdFinEquiv.symm i).2.val + 1 = i.val + 1
  have hi : i.val < m := lt_of_lt_of_eq i.isLt (Nat.one_mul m)
  simp [Nat.mod_eq_of_lt hi]

/-- The functor `⟨m⟩ ↦ ⟨1⟩ ∧ ⟨m⟩` is the identity functor of Segal's category `Γ`. -/
theorem smashRight_flip_obj_one : smashRight.flip.obj (1 : ℕ) = 𝟭 SegalGamma := by
  refine CategoryTheory.Functor.ext_of_iso oneSmashRightIso (fun m => Nat.one_mul m) fun m => ?_
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  refine Fin.ext ?_
  exact (oneSmashRightIso_hom_app_hom_toFun_val m x).trans
    (eqToHom_hom_toFun_val (Nat.one_mul m) x).symm

/-- The isomorphism from `⟨1⟩ ∧ ⟨m⟩` to `⟨m⟩` is natural in `⟨m⟩`: it carries the map `⟨1⟩ ∧ g`
to `g`. -/
theorem smashRight_map_app_one_comp_oneSmashRightIso_hom_app {m k : SegalGamma} (g : m ⟶ k) :
    (smashRight.map g).app (1 : ℕ) ≫ oneSmashRightIso.hom.app k =
      oneSmashRightIso.hom.app m ≫ g :=
  oneSmashRightIso.hom.naturality g

end SegalGamma

end HigherCat

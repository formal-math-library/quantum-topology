import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.LanglandsSatake.InverseImage.OpenRestrictionPullback
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveLocalization

/-!
# Maps of modules that localise on the members of an affine cover

A map of D-modules which localise on the members of an affine cover is invertible once it is
bijective on the sections over the members. The extension from an open `D` localises on `Q` where
the module does on `D ⊓ Q`.

## Main results

* `LanglandsSatake.isIso_of_isLocalizingOn`
* `LanglandsSatake.isLocalizingOn_extendFromOpen`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.SheafRightQuotient

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A map bijective on the sections over an open on which both modules localise is bijective on
those over its basic opens. -/
theorem bijective_app_basicOpen (φ : M ⟶ N) {Q : X.left.Opens}
    (hM : ((forgetAction X).obj M).IsLocalizingOn Q)
    (hN : ((forgetAction X).obj N).IsLocalizingOn Q)
    (hφ : Function.Bijective (φ.val.app (op Q))) (g : Γ(X.left, Q)) :
    Function.Bijective (φ.val.app (op (X.left.basicOpen g))) := by
  let G := X.left.basicOpen g
  let cQ : (differentialOperatorSheaf X).obj.obj (op Q) := mulOn X Q g
  let cG : (differentialOperatorSheaf X).obj.obj (op G) :=
    mulOn X G (restrictSections X (X.left.basicOpen_le g) g)
  have hres : resRing (differentialOperatorSheaf X) (X.left.basicOpen_le g) cQ = cG :=
    resRing_mulOn _ g
  have hu : ∀ n : ℕ, IsUnit (cG ^ n) := fun n =>
    ((RingedSpace.isUnit_res_basicOpen X.left.toRingedSpace g).map (mulOn X G)).pow n
  have hsm : ∀ (n : ℕ) (m : M.val.obj (op Q)), resHom M (X.left.basicOpen_le g) (cQ ^ n • m) =
      cG ^ n • resHom M (X.left.basicOpen_le g) m := fun n m =>
    (resHom_smul M _ _ m).trans (congrArg (· • _) ((map_pow
      (resRing (differentialOperatorSheaf X) (X.left.basicOpen_le g)) cQ n).trans
        (congrArg (· ^ n) hres)))
  have nat : ∀ m : M.val.obj (op Q), φ.val.app (op G) (resHom M (X.left.basicOpen_le g) m) =
      resHom N (X.left.basicOpen_le g) (φ.val.app (op Q) m) := fun m =>
    PresheafOfModules.naturality_apply φ.val (homOfLE (X.left.basicOpen_le g)).op m
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun t => ?_⟩
  · obtain ⟨n, m, hm⟩ := exists_lift_mulOn hM g s
    obtain ⟨p, hp⟩ := exists_torsion_mulOn hN g (φ.val.app (op Q) m) (by
      refine (nat m).symm.trans ((congrArg _ hm).trans ?_)
      exact ((φ.val.app (op G)).hom.map_smul _ s).trans ((congrArg _ hs).trans (smul_zero _)))
    have hm0 : cQ ^ p • m = 0 :=
      hφ.1 (((φ.val.app (op Q)).hom.map_smul _ m).trans (hp.trans (map_zero _).symm))
    refine ((hu p).mul (hu n)).smul_left_cancel.1 ?_
    rw [smul_zero, mul_smul, ← hm, ← hsm, hm0, map_zero]
  · obtain ⟨n, y, hy⟩ := exists_lift_mulOn hN g t
    obtain ⟨m, rfl⟩ := hφ.2 y
    obtain ⟨u, hu⟩ := hu n
    refine ⟨(↑u⁻¹ : (differentialOperatorSheaf X).obj.obj (op G)) •
      resHom M (X.left.basicOpen_le g) m, ?_⟩
    refine ((φ.val.app (op G)).hom.map_smul _ _).trans ?_
    exact (congrArg _ ((nat m).trans (hy.trans (congrArg (· • t) hu.symm)))).trans
      (inv_smul_smul u t)

/-- **The criterion.** A map of modules localising on the members of an affine cover is invertible
if it is bijective on the sections over them. -/
theorem isIso_of_isLocalizingOn (φ : M ⟶ N)
    (h : ∀ x : X.left, ∃ Q : X.left.Opens, IsAffineOpen Q ∧ x ∈ Q ∧
      ((forgetAction X).obj M).IsLocalizingOn Q ∧ ((forgetAction X).obj N).IsLocalizingOn Q ∧
      Function.Bijective (φ.val.app (op Q))) : IsIso φ := by
  let P : X.left.Opens → Prop := fun U => ∃ (Q : X.left.Opens) (g : Γ(X.left, Q)),
    U = X.left.basicOpen g ∧ ((forgetAction X).obj M).IsLocalizingOn Q ∧
      ((forgetAction X).obj N).IsLocalizingOn Q ∧ Function.Bijective (φ.val.app (op Q))
  have hP : ∀ (W : X.left.Opens), ∀ x ∈ W, ∃ U, P U ∧ x ∈ U ∧ U ≤ W := fun W x hx => by
    obtain ⟨Q, hQ, hxQ, h₁, h₂, h₃⟩ := h x
    obtain ⟨g, hgW, hxg⟩ := hQ.exists_basicOpen_le ⟨x, hx⟩ hxQ
    exact ⟨_, ⟨Q, g, rfl, h₁, h₂, h₃⟩, hxg, hgW⟩
  have hφ : ∀ W : X.left.Opens, Function.Bijective (φ.val.app (op W)) := fun W =>
    bijective_app_of_basis φ P hP (V := W) (fun U ⟨_, g, hU, h₁, h₂, h₃⟩ _ =>
      hU ▸ bijective_app_basicOpen φ h₁ h₂ h₃ g) le_rfl
  have : IsIso ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map φ) := by
    have : ∀ W, IsIso (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map φ).app W) :=
      fun W => (ConcreteCategory.isIso_iff_bijective _).2 (hφ W.unop)
    exact NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso φ (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _)

/-- The extension from an open localises where the module does on the trace of the open. -/
theorem isLocalizingOn_extendFromOpen {D Q : X.left.Opens}
    (hM : ((forgetAction X).obj M).IsLocalizingOn (D ⊓ Q)) :
    ((forgetAction X).obj ((extendFromOpen D (differentialOperatorSheaf X)).obj M)).IsLocalizingOn
      Q := by
  have hle : ∀ g : Γ(X.left, Q),
      X.left.basicOpen (restrictSections X (inf_le_right : D ⊓ Q ≤ Q) g) =
        D ⊓ X.left.basicOpen g := fun g =>
    (X.left.basicOpen_res g (homOfLE inf_le_right).op).trans (le_antisymm
      (inf_le_inf_right _ inf_le_left)
      (le_inf (inf_le_inf_left _ (X.left.basicOpen_le g)) inf_le_right))
  refine ⟨fun g s => ?_, fun g t ht => ?_⟩
  · let γ := restrictSections X (inf_le_right : D ⊓ Q ≤ Q) g
    let σ : M.val.obj (op (X.left.basicOpen γ)) := resHom M (hle g).le s
    obtain ⟨n, t, ht⟩ := exists_lift_mulOn hM γ σ
    refine ⟨n, t, ?_⟩
    have h₁ : Function.Injective (resHom M (hle g).le) := fun x y hxy => by
      have := congrArg (resHom M (hle g).ge) hxy
      rwa [resHom_resHom, resHom_resHom, resHom_self, resHom_self] at this
    let G := X.left.basicOpen g
    let s' : M.val.obj (op (D ⊓ G)) := s
    let e := restrictSections X (X.left.basicOpen_le g) g
    let b : (differentialOperatorSheaf X).obj.obj (op (D ⊓ G)) :=
      mulOn X (D ⊓ G) (restrictSections X inf_le_right (e ^ n))
    have hb : resRing (differentialOperatorSheaf X) (inf_le_right : D ⊓ G ≤ G)
        (mulOn X G (e ^ n)) = b :=
      resRing_mulOn _ _
    have key : resHom M (hle g).le (b • s') =
        (show (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen γ)) from
          mulOn X _ (restrictSections X (X.left.basicOpen_le γ) γ)) ^ n • σ := by
      refine (resHom_smul M (hle g).le b s').trans ?_
      refine congrArg (· • σ) ((resRing_mulOn (hle g).le _).trans ?_)
      refine Eq.trans (congrArg (mulOn X _) ?_) (map_pow (mulOn X (X.left.basicOpen γ)) _ n)
      simp only [e, γ, map_pow, restrictSections_restrictSections]
    have hr : resHom M (hle g).le (resHom M (inf_le_inf_left D (X.left.basicOpen_le g)) t) =
        resHom M (hle g).le (b • s') :=
      (resHom_resHom M (hle g).le (inf_le_inf_left D (X.left.basicOpen_le g)) t).trans
        (ht.trans key.symm)
    refine h₁ (Eq.trans hr ?_)
    refine congrArg (resHom M (hle g).le) ((congrArg (· • s') hb).symm.trans ?_)
    let E := (extendFromOpen D (differentialOperatorSheaf X)).obj M
    change (show (differentialOperatorSheaf X).obj.obj (op G) from mulOn X G (e ^ n)) •
      (show E.val.obj (op G) from s) = _
    rfl
  · let γ := restrictSections X (inf_le_right : D ⊓ Q ≤ Q) g
    let t' : M.val.obj (op (D ⊓ Q)) := t
    obtain ⟨n, hn⟩ := exists_torsion_mulOn hM γ t' (by
      refine (resHom_resHom M (hle g).le
        (inf_le_inf_left D (X.left.basicOpen_le g)) t').symm.trans ?_
      exact (congrArg _ ht).trans (map_zero _))
    refine ⟨n, Eq.trans ?_ hn⟩
    refine congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op (D ⊓ Q)) => r • t') ?_
    refine (resRing_mulOn (inf_le_right : D ⊓ Q ≤ Q) _).trans ?_
    exact (congrArg (mulOn X _) (map_pow _ g n)).trans (map_pow (mulOn X (D ⊓ Q)) γ n)

end LanglandsSatake

end

import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.TorsorCoordinates
import Canon.Lemmas.ClassicalLanglands.Connection.OpenCoverFunctions
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationCoordinates
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.PolynomialDescent
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Functions on a torsor under tuples of functions

Let `T` be quasi-compact and separated with only constant functions and `V` represent a presheaf
on schemes over `T` on which tuples of functions act simply transitively, with sections over an
affine cover. If no non-zero combination with constant coefficients of the differences of these
sections is a coboundary, the functions on `V` are constants.

## Main results

* `LanglandsSpectral.RankOne.exists_eq_appTop_of_torsor`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace MvPolynomial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral.RankOne

/-- An affine space over an affine scheme has the polynomials in its coordinates as functions. -/
theorem bijective_eval₂Hom_appTop {S P : Scheme.{u}} [IsAffine S] {q : P ⟶ S} {g : ℕ}
    (δ : ULift.{u} (Fin g) → Γ(P, ⊤)) [IsIso (AffineSpace.homOfVector q δ)] :
    Function.Bijective (eval₂Hom q.appTop.hom δ) := by
  have hc := @Scheme.Modules.isCoordinates_of_isIso_homOfVector _ _ q _ (fun i => δ ⟨i⟩)
    (show IsIso (AffineSpace.homOfVector q δ) from inferInstance)
  have h := (hc ⊤ (isAffineOpen_top S)).comp (renameEquiv Γ(S, ⊤) Equiv.ulift).bijective
  have e : eval₂Hom q.appTop.hom δ = (eval₂Hom (q.app ⊤).hom fun i =>
      (P.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ ⊤ ≤ ⊤)).op).hom (δ ⟨i⟩)).comp
        (renameEquiv Γ(S, ⊤) Equiv.ulift).toRingEquiv.toRingHom :=
    ringHom_ext (fun a => by simp) fun i => by simp
  rw [e]
  exact h

variable {T : Scheme.{u}} {g : ℕ} {F : (Over T)ᵒᵖ ⥤ Type u} {V : Over T}

/-- The open `U` as a scheme over `T`. -/
abbrev openOver (U : T.Opens) : Over T :=
  Over.mk U.ι

/-- A smaller open as a scheme over `T` in the larger. -/
abbrev openOverHom {U U' : T.Opens} (h : U' ≤ U) : openOver U' ⟶ openOver U :=
  Over.homMk (T.homOfLE h) (T.homOfLE_ι h)

/-- The part of `V` over an open of `T`. -/
abbrev partOver (V : Over T) (U : T.Opens) : Over T :=
  Over.mk ((V.hom ∣_ U) ≫ U.ι)

/-- The projection of that part to the open. -/
abbrev partOverProj (V : Over T) (U : T.Opens) : partOver V U ⟶ openOver U :=
  Over.homMk (V.hom ∣_ U) rfl

/-- The inclusion of that part. -/
abbrev partOverIncl (V : Over T) (U : T.Opens) : partOver V U ⟶ V :=
  Over.homMk (V.hom ⁻¹ᵁ U).ι (morphismRestrict_ι V.hom U).symm

/-- The inclusion between two parts. -/
abbrev partOverHom (V : Over T) {U U' : T.Opens} (h : U' ≤ U) : partOver V U' ⟶ partOver V U :=
  Over.homMk (V.left.homOfLE (show V.hom ⁻¹ᵁ U' ≤ V.hom ⁻¹ᵁ U from fun _ hx => h hx))
    (by simp [partOver, morphismRestrict_ι])

/-- Restriction of parts commutes with their inclusions. -/
theorem partOverHom_comp_incl {U U' : T.Opens} (h : U' ≤ U) :
    partOverHom V h ≫ partOverIncl V U = partOverIncl V U' :=
  Over.OverMorphism.ext (V.left.homOfLE_ι
    (show V.hom ⁻¹ᵁ U' ≤ V.hom ⁻¹ᵁ U from fun _ hx => h hx))

/-- Restriction of parts commutes with their projections. -/
theorem partOverHom_comp_proj {U U' : T.Opens} (h : U' ≤ U) :
    partOverHom V h ≫ partOverProj V U = partOverProj V U' ≫ openOverHom h :=
  Over.OverMorphism.ext ((cancel_mono U.ι).1 (by simp [morphismRestrict_ι]))

variable (e : F.RepresentableBy V)
  (act : ∀ Y : Over T, (ULift.{u} (Fin g) → Γ(Y.left, ⊤)) → F.obj (op Y) → F.obj (op Y))
  (hnat : ∀ {Y Z : Over T} (f : Y ⟶ Z) (v : ULift.{u} (Fin g) → Γ(Z.left, ⊤))
    (s : F.obj (op Z)),
    F.map f.op (act Z v s) = act Y (fun i => f.left.appTop (v i)) (F.map f.op s))
  (hbij : ∀ (Y : Over T) (s : F.obj (op Y)), Function.Bijective fun v => act Y v s)

include hnat hbij in
/-- A section over an affine open gives coordinates on the part of `V` over it. -/
theorem exists_coordinates_partOver {U : T.Opens} (hU : IsAffineOpen U)
    (s : F.obj (op (openOver U))) :
    ∃ δ : ULift.{u} (Fin g) → Γ((partOver V U).left, ⊤),
      act _ δ (F.map (partOverProj V U).op s) = e.homEquiv (partOverIncl V U) ∧
      Function.Bijective (eval₂Hom (partOverProj V U).left.appTop.hom δ) := by
  obtain ⟨δ, hδ, hiso⟩ := RepresentableLocal.exists_coordinates_of_section (ULift.{u} (Fin g)) e
    act hnat hbij (openOver U) s (isPullback_morphismRestrict V.hom U).flip
  have : IsAffine U.toScheme := hU
  exact ⟨δ, hδ, @bijective_eval₂Hom_appTop _ _ this (V.hom ∣_ U) _ δ hiso⟩

variable {k : Type u} [Field k] [CharZero k] (φ : k →+* Γ(T, ⊤))

include e hnat hbij in
/-- **The functions on a torsor without combinations that are coboundaries are constant.** -/
theorem exists_eq_appTop_of_torsor (hadd : ∀ (Y : Over T) (v w : ULift.{u} (Fin g) → Γ(Y.left, ⊤))
      (s : F.obj (op Y)), act Y v (act Y w s) = act Y (v + w) s)
    (hφ : Function.Surjective φ) [T.IsSeparated] {ι : Type u} [Finite ι] (U : ι → T.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤) (s : ∀ i, F.obj (op (openOver (U i))))
    (hlin : ∀ (t : ULift.{u} (Fin g) → k) (x : ∀ i, Γ((U i).toScheme, ⊤)),
      (∀ (i j : ι) (c : ULift.{u} (Fin g) → Γ((U i ⊓ U j).toScheme, ⊤)),
        act (openOver (U i ⊓ U j)) c (F.map (openOverHom inf_le_left).op (s i)) =
            F.map (openOverHom inf_le_right).op (s j) →
          (T.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).appTop (x j) =
            (T.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).appTop (x i) +
              ∑ l, (U i ⊓ U j).ι.appTop (φ (t l)) * c l) → t = 0)
    (f : Γ(V.left, ⊤)) : ∃ a : k, f = V.hom.appTop (φ a) := by
  have hW : ∀ i j, IsAffineOpen (U i ⊓ U j) := fun i j => (hU i).inf (hU j)
  choose δ hδ hev using fun i => exists_coordinates_partOver e act hnat hbij (hU i) (s i)
  -- coordinates on the parts over the overlaps: restricting gives coordinates again
  have hres : ∀ (l : ι) (W : T.Opens) (h : W ≤ U l), IsAffineOpen W →
      act _ (fun m => (partOverHom V h).left.appTop (δ l m))
          (F.map (partOverProj V W).op (F.map (openOverHom h).op (s l))) =
        e.homEquiv (partOverIncl V W) ∧
      Function.Bijective (eval₂Hom (partOverProj V W).left.appTop.hom
        fun m => (partOverHom V h).left.appTop (δ l m)) := fun l W h hWa => by
    have he : act _ (fun m => (partOverHom V h).left.appTop (δ l m))
        (F.map (partOverProj V W).op (F.map (openOverHom h).op (s l))) =
          e.homEquiv (partOverIncl V W) := by
      rw [← Functor.map_comp_apply, ← op_comp, ← partOverHom_comp_proj h, op_comp,
        Functor.map_comp_apply, ← hnat, hδ, ← e.homEquiv_comp, partOverHom_comp_incl]
    obtain ⟨δ', hδ', hb⟩ := exists_coordinates_partOver e act hnat hbij hWa
      (F.map (openOverHom h).op (s l))
    obtain rfl := (hbij _ _).1 (hδ'.trans he.symm)
    exact ⟨he, hb⟩
  choose c hc using fun i j => (hbij (openOver (U i ⊓ U j))
    (F.map (openOverHom (inf_le_left : U i ⊓ U j ≤ U i)).op (s i))).2
    (F.map (openOverHom (inf_le_right : U i ⊓ U j ≤ U j)).op (s j))
  have hδc : ∀ i j m, (partOverHom V (inf_le_left : U i ⊓ U j ≤ U i)).left.appTop (δ i m) =
      (partOverHom V (inf_le_right : U i ⊓ U j ≤ U j)).left.appTop (δ j m) +
        (partOverProj V (U i ⊓ U j)).left.appTop (c i j m) := fun i j => by
    refine congrFun ((hbij _ _).1 ((hres i _ inf_le_left (hW i j)).1.trans ?_))
    rw [← (hres j _ inf_le_right (hW i j)).1, ← hc i j, hnat, hadd]
    rfl
  choose P hP using fun i => (hev i).2 ((partOverIncl V (U i)).left.appTop f)
  -- the base rings as algebras over the constants
  let _ : ∀ i, Algebra k Γ((U i).toScheme, ⊤) := fun i =>
    ((U i).ι.appTop.hom.comp φ).toAlgebra
  let _ : ∀ i j, Algebra k Γ((U i ⊓ U j).toScheme, ⊤) := fun i j =>
    ((U i ⊓ U j).ι.appTop.hom.comp φ).toAlgebra
  have hι : ∀ {W W' : T.Opens} (h : W' ≤ W) (a : k),
      (T.homOfLE h).appTop (W.ι.appTop (φ a)) = W'.ι.appTop (φ a) := fun h a => by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, T.homOfLE_ι]
  let lo : ∀ i j, Γ((U i).toScheme, ⊤) →ₐ[k] Γ((U i ⊓ U j).toScheme, ⊤) := fun i j =>
    { (T.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).appTop.hom with
      commutes' := fun a => hι inf_le_left a }
  let ro : ∀ i j, Γ((U j).toScheme, ⊤) →ₐ[k] Γ((U i ⊓ U j).toScheme, ⊤) := fun i j =>
    { (T.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).appTop.hom with
      commutes' := fun a => hι inf_le_right a }
  have heval : ∀ (l : ι) (W : T.Opens) (h : W ≤ U l),
      eval₂Hom (partOverProj V W).left.appTop.hom (fun m => (partOverHom V h).left.appTop (δ l m))
        (MvPolynomial.map (T.homOfLE h).appTop.hom (P l)) =
          (partOverIncl V W).left.appTop f := fun l W h => by
    have hf : (partOverIncl V W).left.appTop f =
        (partOverHom V h).left.appTop ((partOverIncl V (U l)).left.appTop f) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left,
        partOverHom_comp_incl]
    rw [hf, ← hP l]
    refine (eval₂Hom_map_hom _ _ _ _).trans ((RingHom.congr_fun
      (congrArg (eval₂Hom · _) ?_) (P l)).trans (map_eval₂Hom _ _ _ _).symm)
    exact congrArg CommRingCat.Hom.hom ((Scheme.Hom.comp_appTop _ _).symm.trans
      ((congrArg (fun p : partOver V W ⟶ openOver (U l) => p.left.appTop)
        (partOverHom_comp_proj h)).symm.trans (Scheme.Hom.comp_appTop _ _)))
  obtain ⟨a, ha⟩ := exists_eq_C_algebraMap_of_translated lo ro c
    (fun x hx => by
      obtain ⟨y, hy⟩ := Scheme.exists_appLE_eq_of_iSup_opensRange (fun i => (U i).ι)
        (W := ⊤) (by simpa using hcov) (O := fun i => ⊤) (fun i => rfl) x fun i j =>
          ⟨(U i ⊓ U j).toScheme, T.homOfLE inf_le_left, T.homOfLE inf_le_right, inferInstance,
            by simp, by simp, fun hb => by
              refine (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE _).symm _).trans
                ((hx i j).symm.trans (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE _) _))⟩
      obtain ⟨a, rfl⟩ := hφ y
      exact ⟨a, fun i => (hy i).symm.trans
        (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE _).symm _)⟩)
    (fun t x hx => hlin t x fun i j c' hc' => by
      obtain rfl := (hbij _ _).1 (hc'.trans (hc i j).symm)
      exact hx i j)
    P fun i j => by
      refine (hres j _ inf_le_right (hW i j)).2.1 ((heval j _ inf_le_right).trans ?_)
      refine ((heval i _ inf_le_left).symm.trans ?_).trans (eval₂Hom_bind₁ _ _ _ _).symm
      refine RingHom.congr_fun (congrArg (eval₂Hom _) (funext fun m => (hδc i j m).trans ?_)) _
      refine Eq.symm ?_
      rw [map_add]
      exact congrArg₂ _ (eval₂Hom_X' _ _ m) (eval₂Hom_C _ _ (c i j m))
  refine ⟨a, Scheme.eq_of_app_eq_of_iSup_opensRange (fun i => (V.hom ⁻¹ᵁ U i).ι) ?_ fun i => ?_⟩
  · simp only [Scheme.Opens.opensRange_ι]
    rw [← Scheme.Hom.preimage_iSup, hcov]
    rfl
  · refine (hP i).symm.trans ?_
    rw [ha i]
    refine (eval₂Hom_C _ _ _).trans ?_
    change ((V.hom ∣_ U i).appTop) ((U i).ι.appTop (φ a)) = (V.hom ⁻¹ᵁ U i).ι.appTop _
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι]
    rfl

end LanglandsSpectral.RankOne

end

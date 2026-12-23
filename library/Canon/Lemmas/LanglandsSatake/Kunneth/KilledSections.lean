import Canon.Lemmas.ClassicalLanglands.DerivedTensor.OverInverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamHom

/-!
# Homomorphisms out of a presented bimodule into an extension from an open

Let a bimodule `T` along `f : X ⟶ Y` be presented on an open `U`, over the inverse image of the
ring, by a section `e` and commuting sections `a`, and let `V` be such that `D ⊓ f⁻¹V ≤ U` for an
open `D`. The homomorphisms over `V` from `T` into the extension from `D` of a module `N` are the
sections of `N` over `D ⊓ f⁻¹V` killed by the `a`, through their value at `e`.

## Main results

* `LanglandsSatake.evalExtended`, `LanglandsSatake.exists_evalExtended_eq`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands
  ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.SheafRightQuotient

namespace LanglandsSatake

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)
  {U D : Opens X} (e : T.carrier.obj (op U)) (N : SheafOfModules.{u} S) {V : Opens Y}
  (hV : D ⊓ (Opens.map f).obj V ≤ U)

/-- The value at `e` of a homomorphism into an extension from `D`. -/
def evalExtended :
    T.homSections ((extendFromOpen D S).obj N).val V →+
      N.val.obj (op (D ⊓ (Opens.map f).obj V)) :=
  AddMonoidHom.mk'
    (fun φ => resHom N (le_inf inf_le_left le_rfl : D ⊓ (Opens.map f).obj V ≤ D ⊓ (D ⊓ _))
      (φ.1 ⟨D ⊓ (Opens.map f).obj V, inf_le_right⟩
        (T.res (homOfLE hV) e)))
    fun _ _ => map_add _ _ _

/-- The value at `e` is natural in the module. -/
theorem evalExtended_map {N' : SheafOfModules.{u} S} (g : N ⟶ N')
    (φ : T.homSections ((extendFromOpen D S).obj N).val V) :
    evalExtended T e N' hV
        (((T.sheafHom.map ((extendFromOpen D S).map g)).val.app (op V)).hom φ) =
      (g.val.app (op (D ⊓ (Opens.map f).obj V))).hom (evalExtended T e N hV φ) :=
  (PresheafOfModules.naturality_apply g.val (homOfLE
    (le_inf inf_le_left le_rfl : D ⊓ (Opens.map f).obj V ≤ D ⊓ (D ⊓ _))).op
    (show N.val.obj (op (D ⊓ (D ⊓ (Opens.map f).obj V))) from
      φ.1 ⟨D ⊓ (Opens.map f).obj V, inf_le_right⟩
        (T.res (homOfLE hV) e))).symm

variable (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)

/-- The homomorphism restricted to the part of `f⁻¹V` in `D`. -/
def restrictExtended (φ : T.homSections ((extendFromOpen D S).obj N).val V) :
    (T.overInverseImage hT).homSections N.val (D ⊓ (Opens.map f).obj V) :=
  ⟨fun W =>
    { toFun := fun t => resHom N (le_inf (W.2.trans inf_le_left) le_rfl : W.1 ≤ D ⊓ W.1)
        (φ.1 ⟨W.1, W.2.trans inf_le_right⟩ t)
      map_add' := fun s t =>
        (congrArg _ ((φ.1 ⟨W.1, W.2.trans inf_le_right⟩).map_add s t)).trans (map_add _ _ _)
      map_smul' := fun c t => by
        refine (congrArg _ ((φ.1 ⟨W.1, W.2.trans inf_le_right⟩).map_smul c t)).trans ?_
        refine (resHom_smul N _ (resRing S (inf_le_right : D ⊓ W.1 ≤ W.1) c) _).trans ?_
        refine congrArg (· • _) ?_
        refine (resRing_resRing S _ _ c).trans ?_
        exact ConcreteCategory.congr_hom (S.obj.map_id (op W.1)) c },
    fun W W' i t => by
      refine Eq.trans (congrArg
        (resHom N (le_inf (W'.2.trans inf_le_left) le_rfl : W'.1 ≤ D ⊓ W'.1))
        (φ.2 ⟨W.1, W.2.trans inf_le_right⟩ ⟨W'.1, W'.2.trans inf_le_right⟩ i t)) ?_
      refine Eq.trans (resHom_resHom N _ (inf_le_inf_left D i.le)
        (show N.val.obj (op (D ⊓ W.1)) from φ.1 ⟨W.1, W.2.trans inf_le_right⟩ t)) ?_
      exact (resHom_resHom N i.le _ _).symm⟩

theorem homEval_restrictExtended
    (φ : T.homSections ((extendFromOpen D S).obj N).val V) :
    homEval (T.overInverseImage hT) e N hV (restrictExtended T N hT φ) =
      evalExtended T e N hV φ :=
  rfl

variable {e}
variable {d : ℕ} {a : Fin d → S.obj.obj (op U)}
  (hP : IsPresentedBy (T.overInverseImage hT) e a)

include hP

/-- The value at `e` is killed by the sections. -/
theorem evalExtended_mem (φ : T.homSections ((extendFromOpen D S).obj N).val V) :
    evalExtended T e N hV φ ∈ killedSections N a hV := by
  rw [← homEval_restrictExtended T e N hV hT φ]
  exact hP.homEval_mem N _ _

/-- A homomorphism into the extension is determined by its value at `e`. -/
theorem injective_evalExtended : Function.Injective (evalExtended T e N hV) := by
  intro φ ψ h
  have h' := hP.injective_homEval N hV
    (a₁ := restrictExtended T N hT φ) (a₂ := restrictExtended T N hT ψ) h
  refine T.homSections_ext fun W t => ?_
  have key : ∀ χ : T.homSections ((extendFromOpen D S).obj N).val V,
      (show N.val.obj (op (D ⊓ W.1)) from χ.1 W t) =
        (restrictExtended T N hT χ).1 ⟨D ⊓ W.1, inf_le_inf_left D W.2⟩
          (T.res (homOfLE inf_le_right) t) := fun χ => by
    refine Eq.symm ((congrArg (resHom N _) (χ.2 W ⟨D ⊓ W.1, _⟩ (homOfLE inf_le_right) t)).trans ?_)
    refine (resHom_resHom N _ (inf_le_inf_left D (inf_le_right : D ⊓ W.1 ≤ W.1))
      (show N.val.obj (op (D ⊓ W.1)) from χ.1 W t)).trans ?_
    exact ConcreteCategory.congr_hom (N.val.presheaf.map_id (op (D ⊓ W.1))) _
  exact (key φ).trans ((congrArg (fun χ => χ.1 ⟨D ⊓ W.1, inf_le_inf_left D W.2⟩
    (T.res (homOfLE inf_le_right) t)) h').trans (key ψ).symm)

/-- Every killed section is the value at `e` of a homomorphism. -/
theorem exists_evalExtended_eq {s : N.val.obj (op (D ⊓ (Opens.map f).obj V))}
    (hs : s ∈ killedSections N a hV) : ∃ φ, evalExtended T e N hV φ = s := by
  obtain ⟨ψ, rfl⟩ := hP.exists_homEval_eq N hV hs
  let χ : T.HomFamily ((extendFromOpen D S).obj N).val V := fun W =>
    { toFun := fun t => (show N.val.obj (op (D ⊓ W.1)) from
        ψ.1 ⟨D ⊓ W.1, inf_le_inf_left D W.2⟩ (T.res (homOfLE inf_le_right) t))
      map_add' := fun s t => by
        rw [map_add]
        exact map_add _ _ _
      map_smul' := fun c t => by
        refine (congrArg (ψ.1 ⟨D ⊓ W.1, inf_le_inf_left D W.2⟩)
          (T.res_smul (homOfLE inf_le_right) c t)).trans ?_
        exact (ψ.1 ⟨D ⊓ W.1, inf_le_inf_left D W.2⟩).map_smul _ _ }
  refine ⟨⟨χ, fun W W' i t => ?_⟩, ?_⟩
  · refine (congrArg (ψ.1 ⟨D ⊓ W'.1, inf_le_inf_left D W'.2⟩) ?_).trans
      (ψ.2 ⟨D ⊓ W.1, inf_le_inf_left D W.2⟩ ⟨D ⊓ W'.1, inf_le_inf_left D W'.2⟩
        (homOfLE (inf_le_inf_left D i.le)) (T.res (homOfLE inf_le_right) t))
    exact (T.res_comp i (homOfLE inf_le_right) t).symm.trans
      (T.res_comp (homOfLE inf_le_right) (homOfLE (inf_le_inf_left D i.le)) t)
  · let W₀ : Opens X := D ⊓ (Opens.map f).obj V
    have hW : D ⊓ W₀ ≤ W₀ := inf_le_right
    have hW' : W₀ ≤ D ⊓ W₀ := le_inf inf_le_left le_rfl
    refine (ψ.2 ⟨D ⊓ W₀, hW⟩ ⟨W₀, le_rfl⟩ (homOfLE hW') _).symm.trans ?_
    refine congrArg (ψ.1 ⟨W₀, le_rfl⟩) ?_
    exact ((T.res_comp (homOfLE hW) (homOfLE hW') _).symm.trans
      (T.res_comp (homOfLE (hV : W₀ ≤ U)) (homOfLE hW' ≫ homOfLE hW) e).symm).trans
        (congrArg (fun i => T.res i e) (Subsingleton.elim _ _))

end LanglandsSatake

import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourMorphisms

/-!
# Compatible objects glue when chains and roots do

Over a square of operations, compatible chains with roots over the parts glue as soon as their
chains do and roots on the parts give roots on a glued chain.

## Main results

* `LanglandsTheory.exists_obj_of_chain_of_roots`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ρ ρU ρY ρV : FactorisationOperation.{u + 1}} {ou : ρ ⟶ ρU} {ov : ρ ⟶ ρY} {opu : ρU ⟶ ρV}
  {opy : ρY ⟶ ρV}

/-- **Compatible chains with roots over the parts glue**, given that chains over the parts glue
and that roots on the parts give roots on a glued chain. -/
theorem exists_obj_of_chain_of_roots
    (hchain : ∀ {U Y V : ChainPoint.{u, u + 1} X (hopfGroup k H)} (pu : U ⟶ V) (py : Y ⟶ V)
      (eU : U.operation = ρU) (eY : Y.operation = ρY) (eV : V.operation = ρV),
      ChainPoint.Hom.operation pu = eqToHom eU ≫ opu ≫ eqToHom eV.symm →
      ChainPoint.Hom.operation py = eqToHom eY ≫ opy ≫ eqToHom eV.symm →
      IsIso (ChainPoint.Hom.map pu) → IsIso (ChainPoint.Hom.map py) →
      ∃ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (eP : P.operation = ρ) (cu : P ⟶ U)
        (cv : P ⟶ Y), ChainPoint.Hom.operation cu = eqToHom eP ≫ ou ≫ eqToHom eU.symm ∧
          ChainPoint.Hom.operation cv = eqToHom eP ≫ ov ≫ eqToHom eY.symm ∧
          (∃ e : P.algebra = Y.algebra, ChainPoint.Hom.map cv = eqToHom e) ∧ cu ≫ pu = cv ≫ py)
    (hroots : ∀ {U Y V : RootedChainPoint.{u, u + 1} k H X} (ψu : U ⟶ V) (ψy : Y ⟶ V)
      (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (cu : ChainPoint.Hom P U.chain)
      (cv : ChainPoint.Hom P Y.chain) (eP : P.operation = ρ) (eU : U.chain.operation = ρU)
      (eY : Y.chain.operation = ρY) (eV : V.chain.operation = ρV),
      (RootedChainPoint.Hom.chain ψu).operation = eqToHom eU ≫ opu ≫ eqToHom eV.symm →
      (RootedChainPoint.Hom.chain ψy).operation = eqToHom eY ≫ opy ≫ eqToHom eV.symm →
      cu.operation = eqToHom eP ≫ ou ≫ eqToHom eU.symm →
      cv.operation = eqToHom eP ≫ ov ≫ eqToHom eY.symm →
      IsIso cu.map → IsIso cv.map → IsIso (RootedChainPoint.Hom.chain ψu).map →
      IsIso (RootedChainPoint.Hom.chain ψy).map →
      ChainPoint.Hom.comp cu (RootedChainPoint.Hom.chain ψu) =
        ChainPoint.Hom.comp cv (RootedChainPoint.Hom.chain ψy) →
      ∃ (W : RootedChainPoint.{u, u + 1} k H X) (i : ChainPoint.Hom W.chain P) (φu : W ⟶ U)
        (φy : W ⟶ Y), (∃ e : W.chain.operation = P.operation, i.operation = eqToHom e) ∧
          (∃ e : W.chain.algebra = P.algebra, i.map = eqToHom e) ∧
          RootedChainPoint.Hom.chain φu = ChainPoint.Hom.comp i cu ∧
          RootedChainPoint.Hom.chain φy = ChainPoint.Hom.comp i cv ∧ φu ≫ ψu = φy ≫ ψy)
    {R : CommAlgCat.{u} k} {U Y V : RootedChainPoint.{u, u + 1} k H X} (ψu : U ⟶ V) (ψy : Y ⟶ V)
    (hu : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom opu (𝟙 R)) ψu)
    (hy : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom opy (𝟙 R)) ψy) :
    ∃ (W : RootedChainPoint.{u, u + 1} k H X) (φu : W ⟶ U) (φy : W ⟶ Y),
      (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom ou (𝟙 R)) φu ∧
      (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom ov (𝟙 R)) φy ∧ φu ≫ ψu = φy ≫ ψy := by
  obtain ⟨eU, eV, aU, aV, opu₀, mpu₀⟩ := exists_eq_of_isHomLift hu
  obtain ⟨eY, _, aY, _, opy₀, mpy₀⟩ := exists_eq_of_isHomLift hy
  have : IsIso (RootedChainPoint.Hom.chain ψu).map := by rw [mpu₀]; infer_instance
  have : IsIso (RootedChainPoint.Hom.chain ψy).map := by rw [mpy₀]; infer_instance
  obtain ⟨P, eP, cu, cv, hcu, hcv, ⟨aP, hcv'⟩, hsq⟩ :=
    hchain (RootedChainPoint.Hom.chain ψu) (RootedChainPoint.Hom.chain ψy) eU eY eV opu₀ opy₀
      inferInstance inferInstance
  have hcu' : ChainPoint.Hom.map cu = eqToHom ((aP.trans aY).trans aU.symm) := by
    refine (cancel_mono (RootedChainPoint.Hom.chain ψu).map).1 ?_
    have e : ChainPoint.Hom.map cu ≫ (RootedChainPoint.Hom.chain ψu).map =
        ChainPoint.Hom.map cv ≫ (RootedChainPoint.Hom.chain ψy).map :=
      congrArg (fun m => ChainPoint.Hom.map m) hsq
    rw [e, hcv', mpu₀, mpy₀, eqToHom_trans, eqToHom_trans]
  obtain ⟨W, i, φu, φy, ⟨eW, hiW⟩, ⟨aW, hiA⟩, hφu, hφy, h⟩ :=
    hroots ψu ψy P cu cv eP eU eY eV opu₀ opy₀ hcu hcv
      (by simp only [hcu']; infer_instance)
      (by simp only [hcv']; infer_instance) inferInstance inferInstance hsq
  refine ⟨W, φu, φy, isHomLift_of_eq (eW.trans eP) eU (aW.trans (aP.trans aY)) aU ?_ ?_,
    isHomLift_of_eq (eW.trans eP) eY (aW.trans (aP.trans aY)) aY ?_ ?_, h⟩
  · rw [hφu]
    show i.operation ≫ ChainPoint.Hom.operation cu = _
    rw [hiW, hcu, eqToHom_trans_assoc]
  · rw [hφu]
    show i.map ≫ ChainPoint.Hom.map cu = _
    rw [hiA, hcu', eqToHom_trans]
  · rw [hφy]
    show i.operation ≫ ChainPoint.Hom.operation cv = _
    rw [hiW, hcv, eqToHom_trans_assoc]
  · rw [hφy]
    show i.map ≫ ChainPoint.Hom.map cv = _
    rw [hiA, hcv', eqToHom_trans]

end LanglandsTheory

end

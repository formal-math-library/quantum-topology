/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Assembly.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.TwistGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.SquareDet

/-!
# Frames of determinant bundles from resolutions

A resolution of the direct image of a bundle gives a generator of its determinant of cohomology.
The pull-backs of two such generators differ by the unit by which the determinants of the
differentials of the resolutions differ.

## Main results

* `AlgebraicGeometry.DetCohomology.exists_app_lineGen_eq_smul`: the pull-backs of two generators;
* `ClassicalLanglands.Bun.exists_frames_detCohomologyModule`: frames of the determinant bundle on
  the stack of bundles.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] {S S₁ S₂ : Over (Spec (.of k))} {E₁ : (Total f S₁).Modules}
  {E₂ : (Total f S₂).Modules} {E : (Total f S).Modules} {φ : S ⟶ S₁} {ψ : S ⟶ S₂}
  {u : (Scheme.Modules.pullback (totalMap f φ)).obj E₁ ⟶ E}
  {v : (Scheme.Modules.pullback (totalMap f ψ)).obj E₂ ⟶ E}
  {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S₁ E₁) ⟶ detCohomology f S E}
  {γ : (Scheme.Modules.pullback ψ.left).obj (detCohomology f S₂ E₂) ⟶ detCohomology f S E}

omit [IsAlgClosed k] in
/-- Over an affine open the image of the generator at a resolution is the generator at the pulled
back resolution. -/
theorem exists_res_app_lineGen (hE₁ : E₁.IsVectorBundle) (hβ : IsDetBaseChangeTo φ E₁ u β)
    {h₁ : IsAffineOpen (⊤ : S₁.left.Opens)} (a : Resolution E₁ ⟨⊤, h₁⟩)
    (W : S.left.affineOpens) : ∃ b : Resolution E W,
      (detCohomology f S E).res (le_top : W.1 ≤ ⊤)
        (β.app ⊤ (Scheme.Modules.pullbackSec φ.left _ ⊤ (lineGen a))) = lineGen b ∧
      b.res.1.cx.squareDet = resFun (le_top : W.1 ≤ ⊤) (φ.left.appTop a.res.1.cx.squareDet) := by
  obtain ⟨v, β₀, hv, -, -⟩ := id hβ
  have hW : W.1 ≤ φ.left ⁻¹ᵁ ⊤ := le_top
  let b := (a.pullback φ (isQuasiIso_pullback_curve hE₁ φ _ a) W hW).map v
  refine ⟨b, ?_, ?_⟩
  · rw [← app_lineGen_of_isDetBaseChangeTo hβ hW (a := a) (b := b) (by rw [← hv]; rfl)]
    exact Scheme.Modules.res_app β le_top _
  · exact TwoTerm.squareDet_map a.res.1.cx (φ.left.appLE ⊤ W.1 hW).hom

/-- The image of the generator at a resolution is a generator. -/
theorem isGenerator_app_lineGen (hE₁ : E₁.IsVectorBundle) (hβ : IsDetBaseChangeTo φ E₁ u β)
    {h₁ : IsAffineOpen (⊤ : S₁.left.Opens)} (a : Resolution E₁ ⟨⊤, h₁⟩) :
    Scheme.Modules.IsGenerator (detCohomology f S E)
      (β.app ⊤ (Scheme.Modules.pullbackSec φ.left _ ⊤ (lineGen a))) :=
  Scheme.Modules.isGenerator_of_locally fun x => by
    obtain ⟨W, hW, hxW, -⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
      (Opens.mem_top x)
    obtain ⟨b, hb, -⟩ := exists_res_app_lineGen hE₁ hβ a ⟨W, hW⟩
    exact ⟨W, hxW, hb ▸ isGenerator_lineGen b⟩

/-- **The images of the generators at two resolutions** differ by a unit by which the determinants
of the differentials differ. -/
theorem exists_app_lineGen_eq_smul (hE₁ : E₁.IsVectorBundle) (hE₂ : E₂.IsVectorBundle)
    (hβ : IsDetBaseChangeTo φ E₁ u β) (hγ : IsDetBaseChangeTo ψ E₂ v γ)
    {h₁ : IsAffineOpen (⊤ : S₁.left.Opens)} (a : Resolution E₁ ⟨⊤, h₁⟩)
    {h₂ : IsAffineOpen (⊤ : S₂.left.Opens)} (b : Resolution E₂ ⟨⊤, h₂⟩) :
    ∃ t : Γ(S.left, ⊤)ˣ, β.app ⊤ (Scheme.Modules.pullbackSec φ.left _ ⊤ (lineGen a)) =
        (t : Γ(S.left, ⊤)) • γ.app ⊤ (Scheme.Modules.pullbackSec ψ.left _ ⊤ (lineGen b)) ∧
      φ.left.appTop a.res.1.cx.squareDet = t * ψ.left.appTop b.res.1.cx.squareDet := by
  obtain ⟨t, ⟨t, rfl⟩, ht'⟩ := (isGenerator_app_lineGen hE₂ hγ b).exists_isUnit_smul
    (isGenerator_app_lineGen hE₁ hβ a)
  refine ⟨t, ht'.symm, S.left.sheaf.eq_of_locally_eq' (fun W : S.left.affineOpens => W.1) ⊤
    (fun _ => homOfLE le_top) (fun x _ => ?_) _ _ fun W => ?_⟩
  · obtain ⟨W, hW, hxW, -⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
      (Opens.mem_top x)
    exact Opens.mem_iSup.2 ⟨⟨W, hW⟩, hxW⟩
  · obtain ⟨a', ha, hda⟩ := exists_res_app_lineGen hE₁ hβ a W
    obtain ⟨b', hb, hdb⟩ := exists_res_app_lineGen hE₂ hγ b W
    have h3 := congrArg ((detCohomology f S E).res (le_top : W.1 ≤ ⊤)) ht'
    rw [Scheme.Modules.res_smul, hb, ha, lineGen_eq_smul a' b'] at h3
    have h4 : resFun (le_top : W.1 ≤ ⊤) (t : Γ(S.left, ⊤)) = transition a'.res b'.res := by
      refine (isGenerator_lineGen b' W.1 le_rfl).1 ?_
      simpa only [Scheme.Modules.res_self] using h3
    refine hda.symm.trans ((squareDet_eq_transition_mul a'.res b'.res).trans ?_)
    rw [hdb, ← h4]
    exact (map_mul (resFun (le_top : W.1 ≤ ⊤)) _ _).symm

end AlgebraicGeometry.DetCohomology

namespace ClassicalLanglands.Bun

open AlgebraicGeometry AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]

/-- The comparison maps of the determinant bundle are the base change maps of determinants of
cohomology. -/
theorem isDetBaseChangeTo_detModule_map (V : FDComod.{u, u} k H) {L : C.left.Modules}
    (hL : L.IsVectorBundle)
    {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) :
    IsDetBaseChangeTo φ.base (twistedBundle V L b) (twistedBundleComparison V L φ)
      (((repFamily V hL).detModule (detBaseChangeData C.hom)).map φ) :=
  ⟨asIso (twistedBundleComparison V L φ), _, rfl, isDetBaseChange_detBaseChange
    (isBundleFamily_curve (isVectorBundle_twistedBundle b V hL)), rfl⟩

/-- **Frames of the determinant bundle from resolutions**: they change as the determinants. -/
theorem exists_frames_detCohomologyModule (V : FDComod.{u, u} k H) {L : C.left.Modules}
    (hL : L.IsVectorBundle) {ι : Type*}
    (a : ι → Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (ha : ∀ i, IsAffineOpen (⊤ : (a i).base.left.Opens))
    (ρ : ∀ i, Resolution (twistedBundle V L (a i)) ⟨⊤, ha i⟩) :
    ∃ e : ∀ i, Γ((detCohomologyModule V L).obj (a i), ⊤),
      (∀ i, Scheme.Modules.IsGenerator _ (e i)) ∧
      ∀ i j z (f : z ⟶ a i) (g : z ⟶ a j), ∃ t : Γ((toBase.obj z).left, ⊤)ˣ,
        ((detCohomologyModule V L).map f).app ⊤
            (Scheme.Modules.pullbackSec (toBase.map f).left _ ⊤ (e i)) =
          (t : Γ((toBase.obj z).left, ⊤)) • ((detCohomologyModule V L).map g).app ⊤
            (Scheme.Modules.pullbackSec (toBase.map g).left _ ⊤ (e j)) ∧
        (toBase.map f).left.appTop (ρ i).res.1.cx.squareDet =
          t * (toBase.map g).left.appTop (ρ j).res.1.cx.squareDet := by
  rw [detCohomologyModule_eq V hL]
  exact ⟨fun i => lineGen (ρ i), fun i => isGenerator_lineGen (ρ i), fun i j _ f g =>
    exists_app_lineGen_eq_smul (isVectorBundle_twistedBundle (a i) V hL)
      (isVectorBundle_twistedBundle (a j) V hL) (isDetBaseChangeTo_detModule_map V hL f)
      (isDetBaseChangeTo_detModule_map V hL g) (ρ i) (ρ j)⟩

end ClassicalLanglands.Bun

import Canon.Lemmas.ClassicalLanglands.Connection.TranslationDerivative
import Canon.Lemmas.ClassicalLanglands.Connection.FrameDerivative
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.FrameBundle

/-!
# Points of a torsor moved infinitesimally by derivatives of its line

Let `E` be a torsor of the multiplicative group on `A × V` with commuting derivatives of its line
along an invariant frame of `A`.  A point `g` of `E` and a function `τ` with values in the dual
numbers give one point over the translate of the first coordinate by the tangent vector scaled by
`τ`, with the values `g^* s + τ g^* (∇ s)` on the sections `s` of the line.

## Main definitions

* `LanglandsSpectral.movedValue`: the values.
* `LanglandsSpectral.IsMovedPoint`: the moved points.

## Main results

* `LanglandsSpectral.existsUnique_movedPoint`: existence and uniqueness.
* `LanglandsSpectral.IsMovedPoint.comp`, `IsMovedPoint.act`: naturality, equivariance.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open DerivedGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber

namespace LanglandsSpectral

open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open Scheme.Modules (IsGenerator)

variable {k : Type u} [Field k] {A V Y Y' : Over (Spec (CommRingCat.of k))} [GrpObj A]

omit [GrpObj A] in
/-- The pullback of `ε` is natural. -/
theorem appLE_epsOn (w : Y' ⟶ Y) (τ : Y ⟶ dualSpec k) {W : Y.left.Opens} {W' : Y'.left.Opens}
    (h : W' ≤ w.left ⁻¹ᵁ W) : w.left.appLE W W' h (epsOn τ W) = epsOn (w ≫ τ) W' := by
  refine (ConcreteCategory.congr_hom (w.left.map_appLE h (homOfLE (le_top : W ≤ ⊤)).op)
    (epsSection τ)).trans ?_
  rw [epsSection, epsOn, epsSection, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply
    ((w ≫ τ).left.appTop), Over.comp_left, Scheme.Hom.comp_appTop, Category.assoc,
    Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE w.left, Scheme.Hom.appLE_map]

variable (F : InvariantFrame A) {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)}
  (a : FrameDerivative F E.characterLine) (i : Fin F.rank)

/-- Pullback of a function by the translate along a field of the frame, on a smaller open. -/
theorem appLE_translate_lift (τ : Y ⟶ dualSpec k) (g : Y ⟶ A ⊗ V) {U : (A ⊗ V).left.Opens}
    {W : Y.left.Opens} (h : W ≤ g.left ⁻¹ᵁ U)
    (h' : W ≤ (tangentTranslate τ (F.tangent i) g).left ⁻¹ᵁ U) (r : Γ((A ⊗ V).left, U)) :
    (tangentTranslate τ (F.tangent i) g).left.appLE U W h' r =
      g.left.appLE U W h r +
        epsOn τ W * g.left.appLE U W h (globalDerivation (F.lift V i) U r) := by
  have e := congrArg (Y.left.presheaf.map (homOfLE h).op)
    (appLE_tangentTranslate τ (F.tangent i) g (F.field_apply i) (F.isLiftedField_lift V i) U r)
  rw [map_add, map_mul, map_epsOn] at e
  simp only [Scheme.Hom.app_eq_appLE] at e
  refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ (homOfLE h).op) r).symm.trans
    (e.trans ?_)
  congr 1
  · exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ le_rfl (homOfLE h).op) r
  · exact congrArg (_ * ·)
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ le_rfl (homOfLE h).op) _)

/-- **The values of a moved point.** -/
def movedValue (τ : Y ⟶ dualSpec k) (g : Y ⟶ E.tot) {U : (A ⊗ V).left.Opens} {W : Y.left.Opens}
    (h : W ≤ (g ≫ E.proj).left ⁻¹ᵁ U) : Γ(E.characterLine, U) →+ Γ(Y.left, W) :=
  lineValue g h + (AddMonoidHom.mulLeft (epsOn τ W)).comp ((lineValue g h).comp (a.op i U))

variable {F a i} {τ : Y ⟶ dualSpec k} {g : Y ⟶ E.tot} {U : (A ⊗ V).left.Opens} {W : Y.left.Opens}

/-- The formula of the values. -/
theorem movedValue_apply (h : W ≤ (g ≫ E.proj).left ⁻¹ᵁ U) (s : Γ(E.characterLine, U)) :
    movedValue F a i τ g h s = lineValue g h s + epsOn τ W * lineValue g h (a.op i U s) :=
  rfl

/-- They restrict. -/
theorem map_movedValue {W' : Y.left.Opens} (h : W ≤ (g ≫ E.proj).left ⁻¹ᵁ U) (l : W' ≤ W)
    (s : Γ(E.characterLine, U)) :
    Y.left.presheaf.map (homOfLE l).op (movedValue F a i τ g h s) =
      movedValue F a i τ g (l.trans h) s := by
  rw [movedValue_apply, movedValue_apply, map_add, map_mul, map_epsOn, map_lineValue,
    map_lineValue]

/-- They are those of restricted sections. -/
theorem movedValue_map {U' : (A ⊗ V).left.Opens} (h : W ≤ (g ≫ E.proj).left ⁻¹ᵁ U') (l : U' ≤ U)
    (s : Γ(E.characterLine, U)) :
    movedValue F a i τ g h (E.characterLine.res l s) =
      movedValue F a i τ g (fun _ hx => l (h hx)) s := by
  rw [movedValue_apply, movedValue_apply, ← (a.isDerivativeAlong i).res]
  simp only [Scheme.Modules.res, lineValue_map]

/-- **They are semilinear along the translate.** -/
theorem movedValue_smul (h : W ≤ (g ≫ E.proj).left ⁻¹ᵁ U)
    (h' : W ≤ (tangentTranslate τ (F.tangent i) (g ≫ E.proj)).left ⁻¹ᵁ U)
    (r : Γ((A ⊗ V).left, U)) (s : Γ(E.characterLine, U)) :
    movedValue F a i τ g h (r • s) =
      (tangentTranslate τ (F.tangent i) (g ≫ E.proj)).left.appLE U W h' r *
        movedValue F a i τ g h s := by
  rw [appLE_translate_lift F i τ (g ≫ E.proj) h h' r, movedValue_apply, movedValue_apply,
    (a.isDerivativeAlong i).smul, map_add, lineValue_smul, lineValue_smul, lineValue_smul]
  linear_combination (-((g ≫ E.proj).left.appLE U W h (globalDerivation (F.lift V i) U r) *
    lineValue g h (a.op i U s))) * epsOn_mul_self τ W

/-- They are invertible on generators. -/
theorem isUnit_movedValue (h : W ≤ (g ≫ E.proj).left ⁻¹ᵁ U) {s : Γ(E.characterLine, U)}
    (hs : IsGenerator E.characterLine s) : IsUnit (movedValue F a i τ g h s) := by
  rw [movedValue_apply]
  exact IsNilpotent.isUnit_add_left_of_commute
    ⟨2, by rw [pow_two, mul_mul_mul_comm, epsOn_mul_self, zero_mul]⟩
    (isUnit_lineValue E hs g h) (Commute.all _ _)

/-- They are natural. -/
theorem appLE_movedValue (w : Y' ⟶ Y) {W' : Y'.left.Opens}
    (h : W ≤ (g ≫ E.proj).left ⁻¹ᵁ U) (hw : W' ≤ w.left ⁻¹ᵁ W)
    (s : Γ(E.characterLine, U)) :
    w.left.appLE W W' hw (movedValue F a i τ g h s) =
      movedValue F a i (w ≫ τ) (w ≫ g)
        (show W' ≤ ((w ≫ g) ≫ E.proj).left ⁻¹ᵁ U from fun _ hx => h (hw hx)) s := by
  rw [movedValue_apply, movedValue_apply, map_add, map_mul, appLE_epsOn, lineValue_comp w g h hw,
    lineValue_comp w g h hw]

variable (F a i)

/-- A **moved point**: over the translate, with the moved values. -/
structure IsMovedPoint (τ : Y ⟶ dualSpec k) (g p : Y ⟶ E.tot) : Prop where
  /-- It lies over the translate. -/
  proj : p ≫ E.proj = tangentTranslate τ (F.tangent i) (g ≫ E.proj)
  /-- Its values. -/
  value : ∀ {U : (A ⊗ V).left.Opens} {W : Y.left.Opens} (h : W ≤ (g ≫ E.proj).left ⁻¹ᵁ U) (h')
    (s : Γ(E.characterLine, U)), lineValue p h' s = movedValue F a i τ g h s

/-- **Moved points exist and are unique.** -/
theorem existsUnique_movedPoint (τ : Y ⟶ dualSpec k) (g : Y ⟶ E.tot) :
    ∃! p : Y ⟶ E.tot, IsMovedPoint F a i τ g p := by
  obtain ⟨U, s, hU, -, hs⟩ := E.exists_generators
  let b := tangentTranslate τ (F.tangent i) (g ≫ E.proj)
  have hb : ∀ O, b.left ⁻¹ᵁ O ≤ (g ≫ E.proj).left ⁻¹ᵁ O := fun O =>
    (preimage_tangentTranslate τ (F.tangent i) (g ≫ E.proj) O).le
  obtain ⟨p, ⟨hp, hv⟩, huniq⟩ := existsUnique_point hU hs b
    (fun y => movedValue F a i τ g (hb (U y)) (s y))
    (fun y => isUnit_movedValue _ (hs y)) fun y z O hy hz r hr => by
      have e := congrArg (movedValue F a i τ g (hb O)) hr
      rw [movedValue_smul (hb O) le_rfl, movedValue_map, movedValue_map] at e
      rw [map_movedValue, map_movedValue]
      exact e
  refine ⟨p, ⟨hp, fun {O W} h h' t => ?_⟩, fun q hq =>
    huniq q ⟨hq.proj, fun y hy => hq.value _ hy _⟩⟩
  refine TopCat.Sheaf.eq_of_locally_eq' Y.left.sheaf (fun y => W ⊓ b.left ⁻¹ᵁ U y) W
    (fun y => homOfLE inf_le_left) (fun x hx => ?_) _ _ fun y => ?_
  · obtain ⟨y, hy⟩ := hU.exists_mem (b.left x)
    exact Opens.mem_iSup.2 ⟨y, hx, hy⟩
  let W' := W ⊓ b.left ⁻¹ᵁ U y
  have hWb : W' ≤ b.left ⁻¹ᵁ (O ⊓ U y) := fun x hx =>
    ⟨(hp ▸ h') hx.1, hx.2⟩
  have hWg : W' ≤ (g ≫ E.proj).left ⁻¹ᵁ (O ⊓ U y) := hWb.trans (hb _)
  have hWp : W' ≤ (p ≫ E.proj).left ⁻¹ᵁ (O ⊓ U y) := hp ▸ hWb
  obtain ⟨r, hr⟩ := ((hs y) (O ⊓ U y) inf_le_right).2 (E.characterLine.res inf_le_left t)
  change Y.left.presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op (lineValue p h' t) =
    Y.left.presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op (movedValue F a i τ g h t)
  rw [map_lineValue, map_movedValue]
  refine (lineValue_map p hWp inf_le_left t).symm.trans
    (Eq.trans ?_ (movedValue_map hWg inf_le_left t))
  change lineValue p hWp (E.characterLine.res inf_le_left t) = _
  rw [← hr, lineValue_smul, movedValue_smul hWg hWb, movedValue_map hWg inf_le_right,
    Scheme.Modules.res, lineValue_map p hWp inf_le_right]
  simp only [hp]
  refine congrArg (_ * ·) ?_
  have hy' : b.left ⁻¹ᵁ U y ≤ (p ≫ E.proj).left ⁻¹ᵁ U y := by rw [hp]
  rw [← map_lineValue p hy' (inf_le_right : W' ≤ b.left ⁻¹ᵁ U y), hv, map_movedValue]

variable {F a i} {p : Y ⟶ E.tot}

/-- Moved points are unique. -/
theorem IsMovedPoint.unique {p' : Y ⟶ E.tot} (hp : IsMovedPoint F a i τ g p)
    (hp' : IsMovedPoint F a i τ g p') : p = p' :=
  (existsUnique_movedPoint F a i τ g).unique hp hp'

/-- **They are natural.** -/
theorem IsMovedPoint.comp (hp : IsMovedPoint F a i τ g p) (w : Y' ⟶ Y) :
    IsMovedPoint F a i (w ≫ τ) (w ≫ g) (w ≫ p) := by
  have hproj : (w ≫ p) ≫ E.proj = tangentTranslate (w ≫ τ) (F.tangent i) ((w ≫ g) ≫ E.proj) := by
    rw [Category.assoc, hp.proj, comp_tangentTranslate, Category.assoc]
  refine ⟨hproj, fun {O W} h h' s => ?_⟩
  have hb : (g ≫ E.proj).left ⁻¹ᵁ O ≤ (p ≫ E.proj).left ⁻¹ᵁ O := by
    rw [hp.proj, preimage_tangentTranslate]
  have hq : W ≤ w.left ⁻¹ᵁ ((g ≫ E.proj).left ⁻¹ᵁ O) := h
  rw [lineValue_comp w p hb hq, hp.value le_rfl, appLE_movedValue w le_rfl hq]

/-- **They are equivariant.** -/
theorem IsMovedPoint.act (hp : IsMovedPoint F a i τ g p) (c : Y ⟶ multiplicativeGroup k) :
    IsMovedPoint F a i τ (lift g c ≫ E.act) (lift p c ≫ E.act) := by
  have e : ∀ q : Y ⟶ E.tot, (lift q c ≫ E.act) ≫ E.proj = q ≫ E.proj := fun q => by
    rw [Category.assoc, E.act_proj, lift_fst_assoc]
  refine ⟨by rw [e, e, hp.proj], fun {O W} h h' s => ?_⟩
  have hg : W ≤ (g ≫ E.proj).left ⁻¹ᵁ O := by rwa [e] at h
  have hp' : W ≤ (p ≫ E.proj).left ⁻¹ᵁ O := by rwa [e] at h'
  refine ((MultiplicativePoint.isUnit_coordinate c).map
    (Y.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom).mul_right_cancel ?_
  rw [movedValue_apply, add_mul, mul_assoc, lineValue_act g c hg h, lineValue_act g c hg h,
    lineValue_act p c hp' h', hp.value hg hp', movedValue_apply]

end LanglandsSpectral

end

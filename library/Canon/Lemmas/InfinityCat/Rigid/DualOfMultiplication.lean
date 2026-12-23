import Canon.InfinityCat.ProjectionMap
import Canon.Lemmas.CategoryTheory.Monoidal.LinearExtensionTranslation
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.EvaluationIdentifications
import Canon.Lemmas.InfinityCat.Rigid.ExtendedEvaluation

/-!
# A dual from the right adjoint of the multiplication

In the setting of `InfinityCat.Operators.exists_linear_lifts_exterior` suppose that `m` has a
right adjoint `R` whose projection map at a unit object and at `a ⊠ 1` is an equivalence.
Evaluating the extended functor at `R 1` gives a dual of `a' = m (a ⊠ 1)`, once idempotents
split: the transport from `1 ⊠ a'` to `(a ⊠ 1) ⊗ R 1` is the adjunct of the identification of
`m (1 ⊠ a')` with `a'`.

See more: Gaitsgory–Rozenblyum, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.Operators.exists_exactPairing_of_evaluation`: the dual.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal

variable {A B : SymmetricMonoidalInfinityCategory.{u}}

/-- The value of a postcomposed constant. -/
theorem evalFunctor_post_const {f : B.total ⟶ A.total} (hf : IsSymmetricMonoidalFunctor B A f)
    {K : SSet.{u}} (y : (underlying B.proj : SSet.{u}) _⦋0⦌) (z : K _⦋0⦌) :
    (evalFunctor A z).obj ((postFunctor hf K).obj (diagramColour (SSet.const y))) =
      colourAt A ((underlyingFunctor hf).hom.app _ y) :=
  (congrArg (evalFunctor A z).obj (postFunctor_obj_of_eq hf (SSet.const_comp y _))).trans
    (evalFunctor_obj_of_eq z (const_app_vertex _ z))

/-- A unit object, evaluated in a composite equivalent to the identity, is the unit. -/
theorem nonempty_unit_iso_eval {i₀ : A.total ⟶ B.total} (hi₀ : IsSymmetricMonoidalFunctor A B i₀)
    {m : B.total ⟶ A.total} (hm : IsSymmetricMonoidalFunctor B A m)
    (e₀ : AreNaturallyEquivalent ((underlyingFunctor hi₀).hom ≫ (underlyingFunctor hm).hom)
      (𝟙 _))
    {uA : (underlying A.proj : SSet.{u}) _⦋0⦌} (hu : A.IsUnitObject uA) {L : SSet.{u}}
    (r : L ⟶ underlyingSSet A) (z : L _⦋0⦌) (hz : r.app _ z = uA) :
    Nonempty (𝟙_ (Colours (isOperatorCategory_homotopyIndex A)) ≅ (evalFunctor A z).obj
      ((postFunctor hm L).obj (diagramColour (r ≫ (underlyingFunctor hi₀).hom)))) := by
  obtain ⟨ju⟩ := nonempty_objColour_iso_unit hu
  obtain ⟨eN⟩ := nonempty_diagramColour_iso_iff.2 (e₀.comp_left r)
  exact ⟨(eqToIso (congrArg (evalFunctor A z).obj
      (postFunctor_obj_of_eq hm (Category.assoc _ _ _))) ≪≫
    (evalFunctor A z).mapIso eN ≪≫ eqToIso (evalFunctor_obj_of_eq z
      ((congrArg (fun φ : L ⟶ underlyingSSet A => φ.app _ z) (Category.comp_id r)).trans hz)) ≪≫
    ju).symm⟩

/-- The coevaluation of an extended evaluation at a unit object and the object itself, with the
value of the extended identity there. -/
theorem exists_eval_coevaluation {i₀ : A.total ⟶ B.total}
    (hi₀ : IsSymmetricMonoidalFunctor A B i₀) {F₁ : underlyingSSet A ⟶ underlyingSSet B}
    {m : B.total ⟶ A.total} (hm : IsSymmetricMonoidalFunctor B A m)
    (e₀ : AreNaturallyEquivalent ((underlyingFunctor hi₀).hom ≫ (underlyingFunctor hm).hom)
      (𝟙 _))
    {uA : (underlying A.proj : SSet.{u}) _⦋0⦌} (hu : A.IsUnitObject uA)
    (P : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet B)
    (x₀ : (underlying B.proj : SSet.{u}) _⦋0⦌) {G : underlyingSSet A ⟶ underlyingSSet A}
    (v : diagramColour (SSet.const ((underlyingFunctor hm).hom.app _ x₀)) ⊗ diagramColour G ⟶
      diagramColour (𝟙 _))
    (e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex A)) ⟶
      (evalFunctor A ((underlyingFunctor hm).hom.app _ x₀)).obj (diagramColour G))
    (he : let z := (underlyingFunctor hm).hom.app _ x₀
      IsIso ((evalFunctor A z).obj (diagramColour (SSet.const z)) ◁ e ≫
        μ (evalFunctor A z) _ _ ≫ (evalFunctor A z).map v)) :
    let U := underlyingSSet A
    let a' := (underlyingFunctor hm).hom.app _ x₀
    let z : (U ⊗ U : SSet.{u}) _⦋0⦌ := (uA, a')
    let Pre := preFunctor (C := A) (K := underlyingSSet B) (L := U ⊗ U) P
    let aW := (postFunctor hm (underlyingSSet B)).obj (diagramColour (SSet.const x₀))
    let M := (postFunctor hm (underlyingSSet B)).obj (diagramColour (𝟙 (underlyingSSet B)))
    let ak := (postFunctor hm (U ⊗ U)).obj (diagramColour (SSet.const x₀))
    let N := (postFunctor hm (U ⊗ U)).obj (diagramColour (fst U U ≫ (underlyingFunctor hi₀).hom))
    let M₁ := (postFunctor hm (U ⊗ U)).obj (diagramColour (snd U U ≫ F₁))
    let Gk := (preFunctor (C := A) (snd U U)).obj (diagramColour G)
    ∀ {H : DiagramColours A (underlyingSSet B)} (c : Pre.obj aW ≅ ak)
      (φH : Pre.obj H ≅ N ⊗ Gk) (φM : Pre.obj M ≅ N ⊗ M₁) (ev : ak ⊗ Gk ⟶ M₁)
      (L : aW ⊗ H ⟶ M), (∃ e, c.hom = eqToHom e) →
      (∃ (qx : ak ≅ (preFunctor (C := A) (snd U U)).obj (diagramColour (SSet.const a')))
        (η : diagramColour (𝟙 U) ≅ diagramColour (F₁ ≫ (underlyingFunctor hm).hom))
        (qz : (preFunctor (C := A) (snd U U)).obj
          (diagramColour (F₁ ≫ (underlyingFunctor hm).hom)) ≅ M₁),
        ev = (qx.hom ⊗ₘ 𝟙 Gk) ≫ μ (preFunctor (snd U U)) _ _ ≫
          (preFunctor (snd U U)).map (v ≫ η.hom) ≫ qz.hom) →
      μ Pre aW H ≫ Pre.map L ≫ φM.hom = (c.hom ⊗ₘ φH.hom) ≫ (α_ ak N Gk).inv ≫
          (β_ ak N).hom ▷ Gk ≫ (α_ N ak Gk).hom ≫ N ◁ ev →
      ∀ (κp : (evalFunctor A (P.app _ z)).obj aW ≅ colourAt A a'),
        (∃ e, κp.hom = eqToHom e) →
        (∃ e' : 𝟙_ (Colours (isOperatorCategory_homotopyIndex A)) ⟶ (evalFunctor A (P.app _ z)).obj H,
          IsIso (colourAt A a' ◁ e' ≫
          κp.inv ▷ (evalFunctor A (P.app _ z)).obj H ≫ μ (evalFunctor A (P.app _ z)) aW H ≫
            (evalFunctor A (P.app _ z)).map L)) ∧
        Nonempty ((evalFunctor A (P.app _ z)).obj M ≅
          colourAt A a' ⊗ 𝟙_ (Colours (isOperatorCategory_homotopyIndex A))) := by
  intro U a' z Pre aW M ak N M₁ Gk H c φH φM ev L hc hq hL κp hκp
  obtain ⟨qx, η, qz, hev⟩ := hq
  let Ez := evalFunctor A (K := U ⊗ U) z
  obtain ⟨iN⟩ := nonempty_unit_iso_eval hi₀ hm e₀ hu (fst U U) z rfl
  have hκz := evalFunctor_post_const (K := U ⊗ U) hm x₀ z
  let η₁ := preEvalIso (C := A) (K := underlyingSSet B) (L := U ⊗ U) P z
  let η₂ : preFunctor (C := A) (K := U) (L := U ⊗ U) (snd U U) ⋙ Ez ≅ evalFunctor A (K := U) a' :=
    preEvalIso (C := A) (K := U) (L := U ⊗ U) (snd U U) z
  have : NatTrans.IsMonoidal η₂.hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (preEvalIso (C := A) (K := U) (L := U ⊗ U) (snd U U) z).hom)
  refine ⟨exists_isIso_eval_of_pullback Pre Ez (evalFunctor A (P.app _ z)) η₁
    (preFunctor (C := A) (K := U) (L := U ⊗ U) (snd U U)) (evalFunctor A (K := U) a') η₂ v
    c φH φM ev qx η qz hev L hL (eqToIso hκz) κp (eq_of_exists_eqToHom
      (exists_eqToHom_comp (f := η₁.hom.app aW) (g := κp.hom) (triangleIso_app _ aW) hκp)
      (exists_eqToHom_comp (f := Ez.map c.hom) (g := (eqToIso hκz).hom) (exists_eqToHom_map Ez hc)
        ⟨hκz, rfl⟩)) iN e he, ?_⟩
  exact ⟨(η₁.app _).symm ≪≫ Ez.mapIso φM ≪≫ (Functor.Monoidal.μIso Ez _ _).symm ≪≫
      (iN.symm ⊗ᵢ (Ez.mapIso qz.symm ≪≫ η₂.app _ ≪≫
        (evalFunctor A (K := U) a').mapIso η.symm ≪≫
          eqToIso (evalFunctor_obj_of_eq a' rfl))) ≪≫ λ_ _ ≪≫ (ρ_ _).symm⟩

/-- Evaluations are transported along morphisms of objects. -/
theorem exists_transport {m : B.total ⟶ A.total} (hm : IsSymmetricMonoidalFunctor B A m)
    {t : underlyingSSet B ⟶ underlyingSSet B} {p D : (underlyingSSet B) _⦋0⦌}
    (x₀ : (underlying B.proj : SSet.{u}) _⦋0⦌) (zf : colourAt B p ⟶ colourAt B (t.app _ D)) :
    ∃ θ : evalFunctor A (K := underlyingSSet B) p ⟶
        preFunctor (C := A) (K := underlyingSSet B) (L := underlyingSSet B) t ⋙
          evalFunctor A (K := underlyingSSet B) D,
      NatTrans.IsMonoidal θ ∧
      (∃ e, θ.app ((postFunctor hm (underlyingSSet B)).obj (diagramColour (SSet.const x₀))) =
        eqToHom e) ∧
      ∃ e e', θ.app ((postFunctor hm (underlyingSSet B)).obj (diagramColour (𝟙 _))) =
        eqToHom e ≫ (colourFunctor (isOperatorCategory_homotopyIndex B)
          (isOperatorCategory_homotopyIndex A) (ofSymMon hm)).map zf ≫ eqToHom e' := by
  let V := underlyingSSet B
  obtain ⟨f, rfl⟩ := exists_edge_colourAt zf
  let θ₀ := preEvalIso (C := A) (K := V) (L := V) t D
  have hθ₀ : ∀ x, ∃ e, θ₀.inv.app x = eqToHom e := fun x =>
    exists_eqToHom_inv (i := θ₀.app x) (triangleIso_app _ x)
  refine ⟨evalTransport A (K := V) f ≫ θ₀.inv, inferInstance,
    exists_eqToHom_comp_app _ _ _ (evalTransport_app_const f _
      (postFunctor_obj_of_eq hm (SSet.const_comp x₀ _))) (hθ₀ _),
    eqToHom_conj_trans_app _ _ _ (evalTransport_app_of_eq f (underlyingFunctor hm).hom
      (postFunctor_obj_of_eq hm (Category.id_comp _))) (colourFunctor_map_homMk hm f) (hθ₀ _)⟩

/-- **A dual from an evaluation and an invertible projection.** -/
theorem exists_exactPairing_of_evaluation (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    [IsIdempotentComplete (Colours (isOperatorCategory_homotopyIndex A))]
    {TA : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet A} (hTA : A.IsTensorProduct TA)
    {TB : underlyingSSet B ⊗ underlyingSSet B ⟶ underlyingSSet B} (hTB : B.IsTensorProduct TB)
    (hTBc : PreservesColimitsInEachVariable.{w} TB)
    {i₀ : A.total ⟶ B.total} (hi₀ : IsSymmetricMonoidalFunctor A B i₀)
    (F₁ : underlyingSSet A ⟶ underlyingSSet B) {m : B.total ⟶ A.total}
    (hm : IsSymmetricMonoidalFunctor B A m)
    (hmc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hm).hom)
    (e₀ : AreNaturallyEquivalent ((underlyingFunctor hi₀).hom ≫ (underlyingFunctor hm).hom)
      (𝟙 _))
    (e₁ : AreNaturallyEquivalent (F₁ ≫ (underlyingFunctor hm).hom) (𝟙 _))
    (hP : IsStableTensorProduct.{w} (((underlyingFunctor hi₀).hom ⊗ₘ F₁) ≫ TB))
    {R : underlyingQCat A ⟶ underlyingQCat B} (adj : Adjunction (underlyingFunctor hm) R)
    {uA : (underlying A.proj : SSet.{u}) _⦋0⦌} (hu : A.IsUnitObject uA)
    (a : (underlying A.proj : SSet.{u}) _⦋0⦌)
    (hproj : ∃ (P : (underlyingQCat B).obj _⦋0⦌) (Q : (underlyingQCat A).obj _⦋0⦌)
      (d : Edge P (R.hom.app _ Q)),
      IsProjectionMap hm adj uA ((underlyingFunctor hi₀).hom.app _ a) d ∧ IsInvertibleEdge d)
    (G : underlyingSSet A ⟶ underlyingSSet A) (hG : SSet.PreservesSmallColimits.{w} G)
    (v : diagramColour (SSet.const ((underlyingFunctor hm).hom.app _
        ((underlyingFunctor hi₀).hom.app _ a))) ⊗ diagramColour G ⟶ diagramColour (𝟙 _))
    (e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex A)) ⟶
      (evalFunctor A ((underlyingFunctor hm).hom.app _
        ((underlyingFunctor hi₀).hom.app _ a))).obj (diagramColour G))
    (he : let z := (underlyingFunctor hm).hom.app _ ((underlyingFunctor hi₀).hom.app _ a)
      IsIso ((evalFunctor A z).obj (diagramColour (SSet.const z)) ◁ e ≫
        μ (evalFunctor A z) _ _ ≫ (evalFunctor A z).map v)) :
    ∃ b, Nonempty (ExactPairing (colourAt A ((underlyingFunctor hm).hom.app _
      ((underlyingFunctor hi₀).hom.app _ a))) b) := by
  let U := underlyingSSet A
  let V := underlyingSSet B
  let P := ((underlyingFunctor hi₀).hom ⊗ₘ F₁) ≫ TB
  let x₀ := (underlyingFunctor hi₀).hom.app _ a
  let t := lift (SSet.const x₀) (𝟙 V) ≫ TB
  let a' := (underlyingFunctor hm).hom.app _ x₀
  let D : V _⦋0⦌ := R.hom.app _ uA
  let z : (U ⊗ U : SSet.{u}) _⦋0⦌ := (uA, a')
  let p : V _⦋0⦌ := P.app _ z
  obtain ⟨H, ψ₀, ct, τ, c, φH, φM, ev, L, l, hct, hτ, hc, hev, hL, hl⟩ :=
    exists_linear_lifts_exterior hA hTA hTB hTBc hi₀ F₁ hm hmc e₀ e₁ hP a G hG v
  have hκE := evalFunctor_post_const (K := V) hm x₀ D
  have hκp := evalFunctor_post_const (K := V) hm x₀ p
  obtain ⟨⟨e', h₁⟩, hj⟩ := exists_eval_coevaluation hi₀ hm e₀ hu P x₀ v e he c φH φM ev L hc hev
    hL (eqToIso hκp) ⟨hκp, rfl⟩
  obtain ⟨ju⟩ := nonempty_objColour_iso_unit hu
  obtain ⟨j⟩ := hj
  obtain ⟨Pv, Qv, d, hd, hdi⟩ := hproj
  obtain ⟨xp, c', hc', hx, hiff⟩ := exists_projection_of_isProjectionMap hm adj hd
  let xi := @asIso _ _ _ _ xp (hiff.2 hdi)
  have hMp : (colourFunctor (isOperatorCategory_homotopyIndex B)
        (isOperatorCategory_homotopyIndex A) (ofSymMon hm)).obj (colourAt B p) =
      (evalFunctor A p).obj ((postFunctor hm V).obj (diagramColour (𝟙 V))) :=
    (evalFunctor_obj_of_eq p rfl).symm.trans (congrArg (evalFunctor A p).obj
      (postFunctor_obj_of_eq hm (Category.id_comp _)).symm)
  exact exists_exactPairing_of_translation (postFunctor hm V)
    (preFunctor (C := A) (K := V) (L := V) t) (evalFunctor A (K := V) D)
    (evalFunctor A (K := V) p) (evalFunctor B (K := V) D)
    (colourFunctor (isOperatorCategory_homotopyIndex B) (isOperatorCategory_homotopyIndex A)
      (ofSymMon hm))
    (evalPostIso hm V D) (evalPostIso_app hm V D) ψ₀ τ hτ
    (eqToIso (evalFunctor_obj_of_eq D (p := t) rfl))
    ⟨evalFunctor_obj_of_eq D (p := t) rfl, rfl⟩
    (eqToIso (evalFunctor_obj_of_eq D (const_app_vertex x₀ D)))
    (eqToIso (evalFunctor_obj_of_eq D (p := 𝟙 V) rfl))
    (colourCounit hm adj uA) c' hc' (Iso.refl _) xi
    (by rw [Iso.refl_hom, Category.comp_id]; exact hx) ju (eqToIso hκE) ⟨hκE, rfl⟩ (eqToIso hκp)
    ⟨hκp, rfl⟩ (eqToIso hMp ≪≫ j) (exists_transport hm x₀) ct hct L l hl e' h₁

end Operators

end InfinityCat

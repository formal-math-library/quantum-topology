/-
The class of a change of frame on an affine open inside both charts.
-/
import Canon.Lemmas.ClassicalLanglands.ChernClass.CoverConnecting
import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartExt
import Canon.Lemmas.LanglandsSatake.Pinning.ChartExtension
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.SatakeCategory.UnitExtension

/-!
# The class of a change of frame on an affine open

Let `e`, `e' = g e` be frames of a line bundle on an affine open `W` of a smooth scheme and let `A`
be a quasi-coherent D-module whose extensions by `O` on `W` vanish below degree `q`.  If every
extension `E` of `O(W)` by itself through `P ↦ P (log g)` has at most a line of extensions by
`A(W)` in degree `q`, then the class of `dlog g` times a class of degree `q` that is non-zero on
`W` is non-zero on `W`.

## Main results

* `LanglandsSatake.exists_transitionExtension`: the extension on the sections over `W`.
* `LanglandsSatake.frameClass_comp_ne_zero`: the criterion.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Limits Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement SheafOfModules

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing sectionOperatorsRing SheafOfModules.hasExt
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- If the classes of the middle term of a short exact sequence are at most a line and a class of
the quotient stays non-zero there, a class of the subobject killed by the connecting class is
zero. -/
theorem eq_zero_of_extClass_comp_eq_zero {R : Type*} [CommRing R] {C : Type*} [Category* C]
    [Abelian C] [Linear R C] [HasExt C] {S : ShortComplex C} (hS : S.ShortExact) {A : C} {q : ℕ}
    (hline : ∀ z z' : Ext S.X₂ A q, z ≠ 0 → ∃ a : R, z' = a • z) {x : Ext S.X₁ A q}
    {y : Ext S.X₃ A q} (hy : (Ext.mk₀ S.g).comp y (zero_add q) ≠ 0)
    (h : hS.extClass.comp x (rfl : 1 + q = 1 + q) = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₁ hS A x rfl h
  obtain ⟨a, rfl⟩ := hline _ z hy
  rw [Ext.comp_smul, Ext.mk₀_comp_mk₀_assoc, S.zero, Ext.mk₀_zero, Ext.zero_comp, smul_zero]

/-- Precomposition with the epimorphism of a short exact sequence is injective in degree `q` if
the subobject has no classes in degree `q - 1`. -/
theorem comp_eq_zero_of_subsingleton {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {S : ShortComplex C} (hS : S.ShortExact) {A : C} : ∀ {q : ℕ},
    (∀ p, p + 1 = q → Subsingleton (Ext S.X₁ A p)) → ∀ y : Ext S.X₃ A q,
    (Ext.mk₀ S.g).comp y (zero_add q) = 0 → y = 0
  | 0, _, y, hy => by
    have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi A S.g
      (hy.trans (Ext.comp_zero (Ext.mk₀ S.g) A 0 0 (zero_add 0)).symm)
  | q + 1, h, y, hy => by
    obtain ⟨y', rfl⟩ := Ext.contravariant_sequence_exact₃ hS A y hy (add_comm 1 q)
    have := h q rfl
    rw [Subsingleton.elim y' 0, Ext.comp_zero]

/-- An extension of `O(W)` by itself in which the operators killing `1` act on a lift of `1`
through `P ↦ P (log g)`. -/
def IsTransitionExtension (W : X.left.affineOpens) (g : Γ(X.left, W.1)ˣ)
    (E : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W.1)))
    (f : (sectionsAt W.1).obj (structureModule X) ⟶ E)
    (r : E ⟶ (sectionsAt W.1).obj (structureModule X)) (e₂ : E) : Prop :=
  Function.Injective f.hom ∧ Function.Exact f.hom r.hom ∧
    r.hom e₂ = (show Γ(X.left, W.1) from 1) ∧
    ∀ P : differentialOperatorsOn X W.1, P ∈ augmentationSections X W.1 →
      (show (differentialOperatorSheaf X).obj.obj (op W.1) from P) • e₂ =
        f.hom (show Γ(X.left, W.1) from logDerivative g (operatorAt P W le_rfl))

/-- The pushout of the augmentation along the transition of two frames gives such an extension on
every affine open inside both charts; the class of the change of frame is its class. -/
theorem exists_transitionExtension {L : X.left.Modules} (hL : HasFrames L) {U V : X.left.Opens}
    {e : Γ(L, U)} {e' : Γ(L, V)} (he : IsFrame L e) (he' : IsFrame L e') :
    ∃ (P : SheafOfModules.{u} (differentialOperatorSheaf X)) (i : structureModule X ⟶ P)
      (q : P ⟶ sectionsSupportedIn (structureModule X) (U ⊓ V)) (w : i ≫ q = 0)
      (hS : (ShortComplex.mk i q w).ShortExact),
      hS.extClass = frameClass hL he he' ∧
        ∀ (W : X.left.affineOpens) (hW : W.1 ≤ U ⊓ V) (g : Γ(X.left, W.1)ˣ),
          L.presheaf.map (homOfLE (hW.trans inf_le_right)).op e' =
              (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e →
            Function.Surjective (sectionsMapLinear q W.1) ∧
            ∃ e₂, IsTransitionExtension W g ((sectionsAt W.1).obj P) ((sectionsAt W.1).map i)
              ((sectionsAt W.1).map (q ≫ sectionsSupportedInι _ _)) e₂ := by
  have hA := augmentationSequence_shortExact X
  have hT := hA.map_of_exact (sectionsSupportedInFunctor (U ⊓ V))
  obtain ⟨P, i, q, w, a, hS, ha, hq⟩ :=
    SatakeCategory.exists_shortExact_pushout hT (frameTransition he hL he')
  refine ⟨P, i, q, w, hS, ?_, fun W hW g hg => ?_⟩
  · exact ((Ext.mk₀_id_comp _).symm.trans (hT.extClass_naturality hS
      (ShortComplex.homMk (frameTransition he hL he') a (𝟙 _) ha.symm
        (hq.trans (Category.comp_id _).symm))).symm)
  · let supp : differentialOperatorsOn X W.1 →
        sectionsModule X (sectionsSupportedIn (SheafOfModules.unit (differentialOperatorSheaf X))
          (U ⊓ V)) W.1 := fun P => ⟨P, fun _ hx hxU => absurd (hW hx) hxU⟩
    let e₂ : sectionsModule X P W.1 := sectionsMapLinear a W.1 (supp 1)
    have hr : ∀ s, sectionsMapLinear (sectionsSupportedInι (structureModule X) (U ⊓ V)) W.1
        (sectionsMapLinear q W.1 (sectionsMapLinear a W.1 s)) =
          sectionsMapLinear (evaluationAtOne X) W.1 s.1 := fun s =>
      congrArg (fun φ : _ ⟶ sectionsSupportedIn (structureModule X) (U ⊓ V) =>
        sectionsMapLinear (sectionsSupportedInι _ _) W.1 (sectionsMapLinear φ W.1 s)) hq
    have hι := bijective_app_sectionsSupportedInι (X := X) (U := U ⊓ V) hW (structureModule X)
    refine ⟨fun t => ?_, e₂, ?_, ?_, ?_, fun D hD => ?_⟩
    · refine ⟨sectionsMapLinear a W.1 (supp (mulOn X W.1 t.1)), hι.1 ((hr _).trans ?_)⟩
      change restrictSections X le_rfl t.1 * 1 = t.1
      rw [mul_one]
      exact restrictSections_self X _ _
    · exact injective_sectionsMapLinear_of_shortExact hS W.1
    · intro s
      refine ⟨fun hs => exists_sectionsMapLinear_eq_of_shortExact hS W.1 s
        (hι.1 (hs.trans (map_zero _).symm)), ?_⟩
      rintro ⟨s', rfl⟩
      exact (congrArg (sectionsMapLinear (sectionsSupportedInι (structureModule X) (U ⊓ V)) W.1)
        (sectionsMapLinear_shortComplex_zero (S := ShortComplex.mk i q w) W.1 s')).trans
          (map_zero (sectionsMapLinear (sectionsSupportedInι (structureModule X) (U ⊓ V)) W.1))
    · exact (hr _).trans (by rfl)
    · have h₁ : (show (differentialOperatorSheaf X).obj.obj (op W.1) from D) • e₂ =
          sectionsMapLinear a W.1 (supp D) :=
        (sectionsMapLinear_smul a W.1 _ _).symm.trans
          (congrArg _ (Subtype.ext (mul_one D)))
      let s₀ : sectionsModule X (sectionsSupportedIn (augmentationIdeal X) (U ⊓ V)) W.1 :=
        ⟨⟨D, hD⟩, fun _ hx hxU => absurd (hW hx) hxU⟩
      have h₂ : sectionsMapLinear a W.1 (supp D) =
          sectionsMapLinear i W.1 ((frameTransition he hL he').val.app (op W.1) s₀) :=
        congrArg (fun φ : _ ⟶ P => sectionsMapLinear φ W.1 s₀) ha
      exact (h₁.trans h₂).trans (congrArg _ (frameTransition_app he hL he' W hW g hg s₀))

variable [Smooth X.hom]

/-- **The criterion.** A class of degree `q` that is non-zero on an affine open `W` inside both
charts stays non-zero there after the class of `dlog g`. -/
theorem frameClass_comp_ne_zero {L : X.left.Modules} (hL : HasFrames L) {U V : X.left.Opens}
    {e : Γ(L, U)} {e' : Γ(L, V)} (he : IsFrame L e) (he' : IsFrame L e')
    (W : X.left.affineOpens) (hW : W.1 ≤ U ⊓ V) (g : Γ(X.left, W.1)ˣ)
    (hg : L.presheaf.map (homOfLE (hW.trans inf_le_right)).op e' =
      (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e)
    [IsNoetherianRing (differentialOperatorsOn X W.1)]
    [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W.1)))]
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : isQuasicoherentDModule X A)
    {q : ℕ} (hlow : ∀ i < q, Subsingleton
      (Ext.{u} ((sectionsAt W.1).obj (structureModule X)) ((sectionsAt W.1).obj A) i))
    (hline : ∀ E f r e₂, IsTransitionExtension W g E f r e₂ →
      ∀ z z' : Ext.{u} E ((sectionsAt W.1).obj A) q, z ≠ 0 → ∃ a : k, z' = a • z)
    (x : Ext.{u} (structureModule X) A q)
    (hx : (Ext.mk₀ (sectionsSupportedInι (structureModule X) W.1)).comp x (zero_add q) ≠ 0) :
    (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X) hW)).comp
      ((frameClass hL he he').comp x rfl) (zero_add (1 + q)) ≠ 0 := by
  obtain ⟨P, i, p, w, hS, hfc, hP⟩ := exists_transitionExtension hL he he'
  obtain ⟨hsurj, e₂, hE⟩ := hP W hW g hg
  let F := sectionsSupportedInFunctor (R := differentialOperatorSheaf X) W.1
  let O := structureModule X
  let j : F.obj (sectionsSupportedIn O (U ⊓ V)) ⟶ sectionsSupportedIn O W.1 :=
    sectionsSupportedInMap (sectionsSupportedInι O (U ⊓ V)) W.1
  have hjι : j ≫ sectionsSupportedInOfLE O hW = sectionsSupportedInι _ W.1 :=
    (cancel_mono (sectionsSupportedInι O (U ⊓ V))).1 (by
      rw [Category.assoc, sectionsSupportedInOfLE_ι]
      exact sectionsSupportedInMap_ι _ _)
  have : IsIso j := isIso_sectionsSupportedInMap W.1 _
    fun T hT => bijective_app_sectionsSupportedInι (hT.trans hW) O
  have hS' := hS.map_of_exact F
  let x' := (Ext.mk₀ (sectionsSupportedInι O W.1)).comp x (zero_add q)
  intro h0
  -- the class is the obstruction to extending `x'` over the middle term
  have hnat := hS'.extClass_naturality hS
    (ShortComplex.homMk (sectionsSupportedInι _ W.1) (sectionsSupportedInι _ W.1)
      (sectionsSupportedInι _ W.1) (sectionsSupportedInMap_ι i W.1).symm
      (sectionsSupportedInMap_ι p W.1).symm)
  have hobs : hS'.extClass.comp x' (rfl : 1 + q = 1 + q) = 0 := by
    have h := congrArg (fun y => (Ext.mk₀ j).comp y (zero_add (1 + q))) h0
    rw [Ext.comp_zero, Ext.mk₀_comp_mk₀_assoc, hjι, ← hfc] at h
    refine Eq.trans ?_ h
    exact (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add q) (by omega)).symm.trans
      ((congrArg (fun y => Ext.comp y x rfl) hnat).trans
        (Ext.comp_assoc _ _ _ (zero_add 1) rfl (by omega)))
  -- there is no room for the class of the quotient next to an extension of `x'`
  have hO : IsChartModule W.1 O := Semipurity.isChartModule_structureModule W.2
  have hPW : IsChartModule W.1 P := isChartModule_middle hS hsurj hO
    (isChartModule_of_bijective (sectionsSupportedInι O (U ⊓ V))
      (fun T hT => bijective_app_sectionsSupportedInι (hT.trans hW) O) hO)
  obtain ⟨ε⟩ := nonempty_linearEquiv_ext_supported W.2 hA hPW q
  refine hx (eq_zero_of_extClass_comp_eq_zero (R := k) hS' (fun z z' hz => ?_)
    (y := (Ext.mk₀ j).comp x' (zero_add q)) (fun h => hx ?_) hobs)
  · obtain ⟨a, ha⟩ := hline _ _ _ e₂ hE (ε z) (ε z') (ε.map_ne_zero_iff.2 hz)
    exact ⟨a, ε.injective (ha.trans (map_smul ε a z).symm)⟩
  · have hlow' : ∀ p', p' + 1 = q → Subsingleton (Ext.{u} (F.obj O) A p') := fun p' hp' => by
      obtain ⟨ε'⟩ := nonempty_linearEquiv_ext_supported W.2 hA hO p'
      have := hlow p' (by omega)
      exact ε'.toEquiv.subsingleton
    have h' := comp_eq_zero_of_subsingleton hS' hlow' _ h
    refine (Ext.mk₀_id_comp x').symm.trans ?_
    rw [← IsIso.inv_hom_id j, ← Ext.mk₀_comp_mk₀_assoc]
    exact (congrArg (fun y => (Ext.mk₀ (inv j)).comp y _) h').trans (Ext.comp_zero _ _ _ _ _)

end LanglandsSatake

end

import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.CommutativeModules.AdmissibleExistence
import Canon.Lemmas.InfinityCat.CommutativeModules.CompositionCones
import Canon.Lemmas.InfinityCat.CommutativeModules.CompositionPush
import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianProj
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.Decompose
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.LiftTransport
import Canon.Lemmas.InfinityCat.KanExtension.BelowMap
import Canon.Lemmas.InfinityCat.KanExtension.ColimitRetract

/-!
# Transports of modules compose

Let `F` be an admissible map over a chain of two steps whose restrictions to the two steps have
colimit cones at the objects outside the initial parts.  Then so has the restriction to the
composite.  Over an object at the position `2` the maps at the position `1` are reflective among
those at the positions `0` and `1`, so these form a colimit cone.  The cone at a map at the
position `1` decomposes into its middle points, a cone of the first step, and its late points, a
constant cone, so it is a colimit cone.  So those at the position `0` form one, and there the
maps without the label `1` are reflective (compare Lurie, *Higher algebra*, proof of
Theorem 3.4.4.3).

## Main results

* `InfinityCat.LabelledSemiInert.isColimitOver_cone_comp`
* `InfinityCat.LabelledSemiInert.isTransport_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.KanExtension InfinityCat.JoinChains

namespace InfinityCat

/-- A cofinal map stays cofinal along an isomorphism of categories. -/
theorem isCofinal_comp_nerveMap_of_bijective {S : SSet.{u}} {K K' : Type u} [Category.{0} K]
    [Category.{0} K'] (e : K' ⥤ K) [e.Full] [e.Faithful] (he : Function.Bijective e.obj)
    {φ : S ⟶ nerve K'} (hφ : IsCofinal φ) : IsCofinal (φ ≫ nerveMap e) := by
  obtain ⟨e', he'⟩ := Reflective.exists_comp_eq e (𝟭 K) fun c ↦ he.2 c
  have he'' : e ⋙ e' = 𝟭 K' := comp_cancel (Φ := e) he.1 (by
    rw [Functor.assoc, he', Functor.comp_id, Functor.id_comp])
  let i : nerve K' ≅ nerve K :=
    { hom := nerveMap e
      inv := nerveMap e'
      hom_inv_id := congrArg nerveMap he''
      inv_hom_id := congrArg nerveMap he' }
  exact hφ.comp_iso i

namespace LabelledSemiInert

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [hsm : IsSymmetricMonoidal q]
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
  {σ : ComposableArrows FinPtd.{u} 2}

omit hsm in
/-- The target of an admissible map is a map of categories. -/
theorem IsAdmissible.comp_eq {n : ℕ} {τ : ComposableArrows FinPtd.{u} n}
    {F : nerve (LabelledSemiInert τ) ⟶ C} (hF : IsAdmissible q F) :
    F ≫ q = nerveMap (forget τ ⋙ ObjectProperty.ι _ ⋙ Comma.snd τ (𝟭 FinPtd.{u})) :=
  hF.1

include hq

/-- A cone whose shape has a terminal object is a colimit cone if the edge from it to the apex
is coCartesian over an identity. -/
theorem isColimitOver_cone_isStart_of_isNull {F : nerve (LabelledSemiInert σ) ⟶ C}
    (hF : IsAdmissible q F) (w : LabelledSemiInert σ)
    (hn : SemiInertOver.IsNull w.base) :
    NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone (IsStart σ) (ComposableArrows.mk₀ w)) ≫ F) := by
  let p : C ⟶ nerve FinPtd.{u} := q
  have hp : IsCoCartesianFibration p := hsm.isCoCartesianFibration
  have := hp.1
  let t₀ : LabelledSemiInert σ :=
    { base := ⟨{ left := 0, right := w.base.obj.right, hom := fun _ ↦ none },
        FinPtd.IsNull.isSemiInert fun _ ↦ rfl⟩
      label := w.label
      lev_le_label := fun _ ↦ Fin.zero_le _
      label_eq_of_mem_image := fun _ _ h ↦ absurd h.symm (Option.some_ne_none _) }
  have hnull : ∀ {X : FinPtd.{u}} (r : X ⟶ σ.obj (SemiInertOver.lev w.base)),
      r ≫ w.base.obj.hom = fun _ ↦ none := fun r ↦ funext fun i ↦ by
    change (r i).bind w.base.obj.hom = none
    cases r i with
    | none => rfl
    | some y => exact hn y
  let g₀ : t₀ ⟶ w := ⟨ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _)
      right := 𝟙 _
      w := (hnull _).trans (funext fun _ ↦ rfl) },
    fun z z' h ↦ by obtain rfl : z = z' := Option.some.inj h; exact le_rfl⟩
  let t : Below (IsStart σ) w := CostructuredArrow.mk (S := ObjectProperty.ι (IsStart σ))
    (Y := (⟨t₀, rfl⟩ : ObjectProperty.FullSubcategory (IsStart σ))) g₀
  have hto : ∀ a : Below (IsStart σ) w, Nonempty (a ⟶ t) := fun a ↦ by
    have e := (hnull (σ.map a.hom.toHom.hom.left)).symm.trans a.hom.toHom.hom.w
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk ⟨ObjectProperty.homMk
      { left := homOfLE a.left.property.le
        right := a.hom.toHom.hom.right
        w := Eq.trans ?_ e }, a.hom.label_le⟩)
      (hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
        (Category.comp_id a.hom.toHom.hom.right))))⟩
    funext i
    change (σ.map _ i).bind (fun _ ↦ none) = none
    cases σ.map _ i <;> rfl
  have hsub : ∀ (a : Below (IsStart σ) w) (f g : a ⟶ t), f = g := fun a f g ↦ by
    refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
      (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) ?_))))
    have e : (f.left.hom ≫ g₀).toHom.hom.right = (g.left.hom ≫ g₀).toHom.hom.right :=
      congrArg (fun φ ↦ φ.toHom.hom.right)
        ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm)
    exact (Category.comp_id _).symm.trans (e.trans (Category.comp_id _))
  let P : ObjectProperty (Below (IsStart σ) w) := fun a ↦ a = t
  have hP : Reflective.HasReflections P := fun a _ ↦
    ⟨t, (hto a).some, rfl, fun {z} hz g ↦ by
      obtain rfl : z = t := hz
      exact ⟨𝟙 _, hsub _ _ _, fun k _ ↦ hsub _ _ _⟩⟩
  refine Reflective.isColimitOver_of_restrict hP ?_
  let Φ : Join P.FullSubcategory (Fin 1) ⥤ LabelledSemiInert σ :=
    Reflective.inclFull P 0 ⋙ KanExtension.cone (IsStart σ) (ComposableArrows.mk₀ w)
  let τ : Φ ⟶ (Functor.const _).obj w :=
    { app := fun z ↦ Φ.map (toApexHom z)
      naturality := fun z z' φ ↦ ((Φ.map_comp φ (toApexHom z')).symm.trans (congrArg Φ.map
        (Subsingleton.elim (h := NerveCone.hom_right_subsingleton z 0) _ _))).trans
          (Category.comp_id _).symm }
  have hinert : ∀ z, IsInertHom (τ.app z) := by
    have hid : ∀ (b : LabelledSemiInert σ), IsInertHom (𝟙 b) := fun b ↦
      ⟨fun z ↦ ⟨z, rfl, fun y hy ↦ Option.some.inj hy⟩,
        fun z z' h ↦ congrArg b.label (Option.some.inj h), Or.inl rfl⟩
    rintro (⟨a, ha⟩ | j)
    · obtain rfl : a = t := ha
      change IsInertHom (g₀ ≫ 𝟙 w)
      rw [Category.comp_id]
      exact ⟨fun z ↦ ⟨z, rfl, fun y hy ↦ Option.some.inj hy⟩,
        fun z z' h ↦ congrArg w.label (Option.some.inj h), Or.inr hn⟩
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      have e : τ.app (.right 0) = 𝟙 w := (congrArg Φ.map (Subsingleton.elim
        (h := NerveCone.hom_right_subsingleton _ 0) (toApexHom (Join.right 0))
        (𝟙 (Join.right (0 : Fin 1))))).trans (Φ.map_id _)
      rw [e]
      exact hid w
  let H : Δ[1] ⊗ nerve (Join P.FullSubcategory (Fin 1)) ⟶ C := leftHomotopy τ ≫ F
  have hcomp : ∀ z, component H (nerveEquiv.symm z) =
      F.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app z)) := fun z ↦
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      ((SSet.yonedaEquiv_comp _ F).trans (congrArg (F.app (op ⦋1⦌)) (component_leftHomotopy τ z)))
  have h₀ : atEnd 0 H = nerveMap Φ ≫ F :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (atEnd_zero_leftHomotopy τ))
  have hconst : NerveCone.IsColimitOver p (atEnd 1 H) := by
    let x₀ : P.FullSubcategory := ⟨t, rfl⟩
    have huniq : ∀ x : P.FullSubcategory, x = x₀ := fun x ↦
      ObjectProperty.FullSubcategory.ext x.property
    let d : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ ↦ ⦋0⦌)
    refine NerveCone.IsColimitOver.of_section ((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj x₀)
      ((Functor.const P.FullSubcategory).obj d) (CategoryTheory.Functor.ext
        (fun x ↦ (huniq x).symm) fun x y f ↦ by
          obtain rfl := huniq x
          obtain rfl := huniq y
          exact ObjectProperty.hom_ext _ (hsub _ _ _)) ?_
    have e₁ : atEnd 1 H = SSet.const (F.app _ (nerveEquiv.symm w)) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) ((atEnd_one_leftHomotopy τ).trans
        (nerveMap_const _)))).trans (SSet.const_comp _ F)
    rw [e₁, comp_const]
    exact NerveCone.isColimitOver_const_of_isCompatible hq _
  refine (congrArg (NerveCone.IsColimitOver p) h₀).mp
    (NerveCone.IsColimitOver.atEnd_zero_of_nerve hp hconst (fun v ↦ ?_) ?_)
  · obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective v
    exact Eq.mpr (congrArg (IsCoCartesianEdge p) (hcomp z))
      (show IsCoCartesianEdge p (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app z))) from
        hF.2 _ _ _ (hinert z))
  · have e : p.app (op ⦋1⦌) (component H (NerveCone.rightVertex P.FullSubcategory 0 0)) =
        ComposableArrows.mk₁
          ((forget σ ⋙ ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u})).map
            (τ.app (.right 0))) := by
      refine ((congrArg (p.app _) (hcomp (.right 0))).trans
        (congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app (.right 0))))
          hF.comp_eq)).trans ?_
      exact nerveMap_app_mk₁ _ _
    rw [e]
    have e' : τ.app (.right 0) = 𝟙 _ := (congrArg Φ.map (Subsingleton.elim
      (h := NerveCone.hom_right_subsingleton _ 0) (toApexHom (Join.right 0))
      (𝟙 (Join.right (0 : Fin 1))))).trans (Φ.map_id _)
    change IsIso ((forget σ ⋙ ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u})).map
      (τ.app (.right 0)))
    rw [e']
    exact CategoryTheory.Functor.map_isIso
      (forget σ ⋙ ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u})) (𝟙 w)

/-- **The cone at a map at the position `1`** over the maps at the position `0` is a colimit cone,
if those of the first step are. -/
theorem isColimitOver_cone_isStart {F : nerve (LabelledSemiInert σ) ⟶ C} (hF : IsAdmissible q F)
    (h₀₁ : ∀ b, ¬ IsInitialPart b → NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b)) ≫
        nerveMap (reindex σ (SimplexCategory.δ 2).toOrderHom) ≫ F))
    (w : LabelledSemiInert σ) (hw : SemiInertOver.lev w.base = 1) :
    NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone (IsStart σ) (ComposableArrows.mk₀ w)) ≫ F) := by
  by_cases hn : SemiInertOver.IsNull w.base
  · exact isColimitOver_cone_isStart_of_isNull hq hF w hn
  let τ := (SimplexCategory.δ (2 : Fin 3)).toOrderHom
  have hinj : Function.Injective τ := Fin.succAbove_right_injective
  obtain ⟨v, hv⟩ := exists_reindex_obj_eq σ (τ := τ) hinj (keepLabelled w (middle w))
    ⟨1, hw.symm⟩ fun z ↦ ⟨1, ((FinPtd.keepEquiv (middle w)).symm z).2.symm⟩
  have hvinit : ¬ IsInitialPart v := by
    rintro (h | h)
    · have e : (τ 0 : Fin 3) = 1 := ((congrArg τ h).symm.trans
        (congrArg (fun a ↦ SemiInertOver.lev a.base) hv)).trans hw
      exact absurd e (by decide)
    · refine not_isNull_keepLabelled w (middle w) hn
        (fun i z hz ↦ (w.label_eq_of_mem_image i z hz).trans hw) ?_
      rw [← hv]
      exact h
  have key : ∀ a, τ.monotone.functor.obj 0 = 0 ∧ τ a ≠ 2 := by decide
  obtain ⟨h₁, φ, hφ⟩ : NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone IsEarly (ComposableArrows.mk₀ (keepLabelled w (middle w)))) ≫
        F) ∧
      ∃ φ : NDelta.{u} 1 ⟶ nerve (Below IsEarly (keepLabelled w (middle w))), IsCofinal φ := by
    rw [← hv]
    have := full_reindex σ (τ := τ) hinj
    have hR : ∀ a, IsInitialPart a → (a ⟶ v) → IsEarly ((reindex σ τ).obj a) := fun a ha g ↦
      ⟨(congrArg τ (lev_eq_zero_of_hom ha hvinit g)).trans (key 0).1,
        fun z ↦ (key (a.label z)).2⟩
    have he : Function.Bijective (belowMap (reindex σ τ) v hR).obj := by
      refine ⟨belowMap_obj_injective _ _ _ (reindex_obj_injective σ hinj), fun a ↦
        exists_belowMap_obj_eq _ _ _ a ?_⟩
      have h0 : (a.left.obj.base.obj.left : Fin 3) = 0 := a.left.property.1
      obtain ⟨a', ha'⟩ := exists_reindex_obj_eq σ (τ := τ) hinj a.left.obj ⟨0, h0.symm⟩
        fun z ↦ by
          have h2 := a.left.property.2 z
          revert h2
          generalize a.left.obj.label z = x
          revert x
          decide
      refine ⟨a', Or.inl (hinj ?_), ha'⟩
      exact (congrArg (fun c ↦ SemiInertOver.lev c.base) ha').trans h0
    exact ⟨(NerveCone.isColimitOver_comp_iff.{0, u} _ he).1
      ((congrArg (NerveCone.IsColimitOver q) (nerveMap_belowMap_comp_cone _ _ hR F)).mpr
        (h₀₁ v hvinit)), _, isCofinal_comp_nerveMap_of_bijective _ he
          (isCofinal_nerveMap_starBar (lev_eq_one hvinit) fun h ↦ hvinit (Or.inr h))⟩
  have := full_addLast hw
  refine Reflective.isColimitOver_of_comp_embedding (addLast_obj_injective hw)
    (hasReflections_inImage_addLast hw) ?_
  have hend : ∀ i : Fin 2, NerveCone.IsColimitOver q (nerveMap (![KanExtension.cone IsEarly
      (ComposableArrows.mk₀ (keepLabelled w (middle w))),
        (Functor.const _).obj (keepLabelled w (late w))] i) ≫ F) := by
    refine Fin.forall_fin_two.2 ⟨h₁, ?_⟩
    refine (congrArg (fun ψ ↦ NerveCone.IsColimitOver q (ψ ≫ F)) (nerveMap_const _)).mpr ?_
    exact (congrArg (NerveCone.IsColimitOver q) (SSet.const_comp _ F)).mpr
      (NerveCone.isColimitOver_const_of_isCofinal hq hφ _)
  let Φ' :
      Fin 2 → Join (Below IsEarly (keepLabelled w (middle w))) (Fin 1) ⥤ LabelledSemiInert σ :=
    ![KanExtension.cone IsEarly (ComposableArrows.mk₀ (keepLabelled w (middle w))),
      (Functor.const _).obj (keepLabelled w (late w))]
  let θ : ∀ i, splitCone w hw ⟶ Φ' i :=
    Fin.cons (toMiddleCone w hw) (Fin.cons (toLateCone w hw) finZeroElim)
  refine NerveCone.isColimitOver_nerveMap_comp_of_partition (q := q) hF.comp_eq
    (Φ := splitCone w hw)
    Φ' θ (Fin.forall_fin_two.2 ⟨fun z ↦ hF.2 _ _ _ (isInertHom_toMiddleCone w hw z),
      fun z ↦ hF.2 _ _ _ (isInertHom_toLateCone w hw z)⟩) hend (fun z ↦ ?_)
    fun F₁ hF₁ ↦ NerveCone.isColimitOver_of_isColimitOver_fibre_of_isCompatible hφ hq hF₁
  have hrho : ∀ (S : Fin w.base.obj.right.card → Prop) (h : S z),
      FinPtd.toKeep S ≫ FinPtd.rho (FinPtd.keepObj S).card (FinPtd.keepEquiv S ⟨z, h⟩) =
        FinPtd.rho.{u} w.base.obj.right.card z := by
    intro S h
    funext y
    change (FinPtd.toKeep S y).bind _ = _
    by_cases hy : S y
    · rw [FinPtd.toKeep_of_mem S hy]
      by_cases e : y = z
      · subst e
        simp [FinPtd.rho]
      · have e' : FinPtd.keepEquiv S ⟨y, hy⟩ ≠ FinPtd.keepEquiv S ⟨z, h⟩ := fun h' ↦
          e (congrArg Subtype.val ((FinPtd.keepEquiv S).injective h'))
        simp [FinPtd.rho, e, e']
    · rw [FinPtd.toKeep_of_not S hy]
      have e : y ≠ z := fun e ↦ hy (e ▸ h)
      simp [FinPtd.rho, e]
  rcases middle_or_late hw z with h | h
  · exact ⟨0, FinPtd.keepEquiv _ ⟨z, h⟩, hrho (middle w) h⟩
  · refine ⟨1, FinPtd.keepEquiv _ ⟨z, h⟩, ?_⟩
    have e : (toLateCone w hw).app (.right 0) = toKeepLabelled w (late w) := by
      have e₁ : (splitCone w hw).map (toApexHom (.right 0)) = 𝟙 _ :=
        (congrArg (splitCone w hw).map (Subsingleton.elim
          (h := NerveCone.hom_right_subsingleton _ 0) _ (𝟙 _))).trans ((splitCone w hw).map_id _)
      change (splitCone w hw).map (toApexHom (.right 0)) ≫ toKeepLabelled w (late w) = _
      rw [e₁]
      exact Category.id_comp _
    exact Eq.trans (congrArg (fun f ↦ (forget σ ⋙ ObjectProperty.ι _ ⋙
      Comma.snd σ (𝟭 FinPtd.{u})).map f ≫ _) e) (hrho (late w) h)

/-- **Composites of transports have colimit cones**, for an admissible map over both steps. -/
theorem isColimitOver_cone_comp {F : nerve (LabelledSemiInert σ) ⟶ C} (hF : IsAdmissible q F)
    (h₀₁ : ∀ b, ¬ IsInitialPart b → NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b)) ≫
        nerveMap (reindex σ (SimplexCategory.δ 2).toOrderHom) ≫ F))
    (h₁₂ : ∀ b, ¬ IsInitialPart b → NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b)) ≫
        nerveMap (reindex σ (SimplexCategory.δ 0).toOrderHom) ≫ F))
    (c : LabelledSemiInert ((SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor ⋙ σ))
    (hc : ¬ IsInitialPart c) :
    NerveCone.IsColimitOver q (nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ c)) ≫
      nerveMap (reindex σ (SimplexCategory.δ 1).toOrderHom) ≫ F) := by
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let τ₁ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom
  let τ₀ := (SimplexCategory.δ (0 : Fin 3)).toOrderHom
  have hinj₁ : Function.Injective τ₁ := Fin.succAbove_right_injective
  have hinj₀ : Function.Injective τ₀ := fun i j h ↦
    Fin.succAbove_right_injective (p := (0 : Fin 3)) h
  have k₁ : τ₁ 0 = 0 ∧ τ₁ 1 = 2 ∧ ∀ i, τ₁ i ≠ 1 := by decide
  have k₀ : τ₀ 0 = 1 ∧ τ₀ 1 = 2 ∧ ∀ x : Fin 3, x ≠ 0 → ∃ i, τ₀ i = x := by decide
  let b := (reindex σ τ₁).obj c
  have hblev : SemiInertOver.lev b.base = 2 := (congrArg τ₁ (lev_eq_one hc)).trans k₁.2.1
  have hblabel : ∀ z, b.label z = 2 := fun z ↦ by
    refine (congrArg τ₁ (le_antisymm (Fin.le_last _) ?_)).trans k₁.2.1
    exact (lev_eq_one hc).ge.trans (c.lev_le_label z)
  obtain ⟨c', hc'⟩ := exists_reindex_obj_eq σ (τ := τ₀) hinj₀ b ⟨1, k₀.2.1.trans hblev.symm⟩
    fun z ↦ ⟨1, k₀.2.1.trans (hblabel z).symm⟩
  have hc'init : ¬ IsInitialPart c' := by
    rintro (h | h)
    · have e : (1 : Fin 3) = 2 := k₀.1.symm.trans ((congrArg τ₀ h).symm.trans
        ((congrArg (fun a ↦ SemiInertOver.lev a.base) hc').trans hblev))
      exact absurd e (by decide)
    · refine hc (Or.inr ?_)
      have h' : SemiInertOver.IsNull b.base := hc' ▸ h
      exact h'
  let NotLast : LabelledSemiInert σ → Prop := fun a ↦ SemiInertOver.lev a.base ≠ 2
  -- the maps at the position `1` are reflective among those at `0` and `1`
  have hA : NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone NotLast (ComposableArrows.mk₀ b)) ≫ F) := by
    rw [← hc']
    have := full_reindex σ (τ := τ₀) hinj₀
    have hR : ∀ a, IsInitialPart a → (a ⟶ c') → NotLast ((reindex σ τ₀).obj a) := fun a ha g h ↦ by
      have e : (1 : Fin 3) = 2 :=
        k₀.1.symm.trans ((congrArg τ₀ (lev_eq_zero_of_hom ha hc'init g)).symm.trans h)
      exact absurd e (by decide)
    refine Reflective.isColimitOver_of_comp_embedding
      (S := belowMap (reindex σ τ₀) c' hR)
      (belowMap_obj_injective _ _ _ (reindex_obj_injective σ hinj₀))
      (hasReflections_inImage_belowMap _ _ _ fun a ha ↦ ?_)
      ((congrArg (NerveCone.IsColimitOver q) (nerveMap_belowMap_comp_cone _ _ hR F)).mpr
        (h₁₂ c' hc'init))
    have h0 : SemiInertOver.lev a.left.obj.base = 0 := by
      by_contra h
      have h1 : SemiInertOver.lev a.left.obj.base = 1 := by
        have h2 : SemiInertOver.lev a.left.obj.base ≠ 2 := a.left.property
        revert h h2
        generalize SemiInertOver.lev a.left.obj.base = x
        revert x
        decide
      obtain ⟨a', ha'⟩ := exists_reindex_obj_eq σ (τ := τ₀) hinj₀ a.left.obj
        ⟨0, k₀.1.trans h1.symm⟩ fun z ↦ k₀.2.2 _ fun hz ↦ by
          have e : (1 : Fin 3) ≤ 0 := (h1.ge.trans (a.left.obj.lev_le_label z)).trans_eq hz
          exact absurd e (by decide)
      exact ha ⟨a', Or.inl (hinj₀ (((congrArg (fun x ↦ SemiInertOver.lev x.base) ha').trans
        h1).trans k₀.1.symm)), ha'⟩
    obtain ⟨z, hz⟩ := exists_reindex_obj_eq σ (τ := τ₀) hinj₀ (pushLabelled a.left.obj h0)
      ⟨0, k₀.1⟩ fun p ↦ k₀.2.2 _ fun hp ↦ by
        have e : (1 : Fin 3) ≤ 0 := ((pushLabelled a.left.obj h0).lev_le_label p).trans_eq hp
        exact absurd e (by decide)
    have hz0 : IsInitialPart z :=
      Or.inl (hinj₀ ((congrArg (fun x ↦ SemiInertOver.lev x.base) hz).trans k₀.1.symm))
    refine ⟨z, hz0, ?_⟩
    rw [hz]
    refine ⟨toPushLabelled a.left.obj h0, fun x g ↦
      existsUnique_pushLabelled a.left.obj h0 ?_ g⟩
    change (1 : Fin 3) ≤ τ₀ (SemiInertOver.lev x.base)
    generalize SemiInertOver.lev x.base = i
    revert i
    decide
  -- hence the maps at the position `0` form a colimit cone
  let Z : Below NotLast b → Prop := fun a ↦ IsStart σ a.left.obj
  have hB : NerveCone.IsColimitOver q
      (nerveMap (part 0 Z) ≫
        nerveMap (KanExtension.cone NotLast (ComposableArrows.mk₀ b)) ≫ F) := by
    refine isColimitOver_restriction _ (fun w hw ↦ ?_) hA
    have hw1 : SemiInertOver.lev w.left.obj.base = 1 := by
      have h0 : SemiInertOver.lev w.left.obj.base ≠ 0 := hw
      have h2 : SemiInertOver.lev w.left.obj.base ≠ 2 := w.left.property
      revert h0 h2
      generalize SemiInertOver.lev w.left.obj.base = x
      revert x
      decide
    have he := belowOverBelow_bijective (IsStart σ) w fun a (ha : IsStart σ a) h ↦ by
      have e : (0 : Fin 3) = 2 := ha.symm.trans h
      exact absurd e (by decide)
    have e : Join.mapPair (belowOverBelow (IsStart σ) w) (𝟭 (Fin 1)) ⋙
        KanExtension.cone (IsStart σ) (ComposableArrows.mk₀ w.left.obj) =
      KanExtension.cone Z (ComposableArrows.mk₀ w) ⋙ Join.inclLeft _ (Fin 1) ⋙
        KanExtension.cone NotLast (ComposableArrows.mk₀ b) :=
      (mapPair_belowOverBelow_comp_cone (IsStart σ) w).trans
        (congrArg (KanExtension.cone Z (ComposableArrows.mk₀ w) ⋙ ·)
          (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))
    exact (congrArg (fun Φ ↦ NerveCone.IsColimitOver q (nerveMap Φ ≫ F)) e).mp
      ((NerveCone.isColimitOver_comp_iff.{0, u} _ he).2
        (isColimitOver_cone_isStart hq hF h₀₁ w.left.obj hw1))
  have hC : NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone (IsStart σ) (ComposableArrows.mk₀ b)) ≫ F) := by
    have hI : ∀ a, IsStart σ a → (a ⟶ b) → NotLast a := fun a ha _ h ↦ by
      have e : (0 : Fin 3) = 2 := ha.symm.trans h
      exact absurd e (by decide)
    let i : Below (IsStart σ) b ⥤ Below NotLast b :=
      belowMap (P := NotLast) (P' := IsStart σ) (𝟭 (LabelledSemiInert σ)) b hI
    have : i.Full :=
      show (belowMap (P := NotLast) (P' := IsStart σ) (𝟭 (LabelledSemiInert σ)) b hI).Full from
        inferInstance
    have : i.Faithful :=
      show (belowMap (P := NotLast) (P' := IsStart σ) (𝟭 (LabelledSemiInert σ)) b hI).Faithful from
        inferInstance
    let e₃ : Below (IsStart σ) b ⥤ ObjectProperty.FullSubcategory Z :=
      ObjectProperty.lift Z i fun a ↦ a.left.property
    have : e₃.Full :=
      ⟨fun f ↦ ⟨i.preimage f.hom, ObjectProperty.hom_ext _ (i.map_preimage f.hom)⟩⟩
    have : e₃.Faithful := ⟨fun h ↦ i.map_injective (congrArg (fun f ↦ f.hom) h)⟩
    have he₃ : Function.Bijective e₃.obj := by
      refine ⟨fun x y h ↦ belowMap_obj_injective (P := NotLast) (𝟭 (LabelledSemiInert σ)) b hI
        Function.injective_id (congrArg ObjectProperty.FullSubcategory.obj h), fun a ↦ ?_⟩
      obtain ⟨x, hx⟩ := exists_belowMap_obj_eq (P := NotLast) (P' := IsStart σ)
        (𝟭 (LabelledSemiInert σ)) b hI a.obj ⟨_, a.property, rfl⟩
      exact ⟨x, ObjectProperty.FullSubcategory.ext hx⟩
    have e : Join.mapPair e₃ (𝟭 (Fin 1)) ⋙ part 0 Z ⋙
        KanExtension.cone NotLast (ComposableArrows.mk₀ b) =
          KanExtension.cone (IsStart σ) (ComposableArrows.mk₀ b) := by
      refine Eq.trans ?_ ((mapPair_belowMap_comp_cone (P := NotLast) (P' := IsStart σ)
        (𝟭 (LabelledSemiInert σ)) b hI).trans (Functor.comp_id _))
      refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' φ ↦ ?_
      · cases z <;> rfl
      · cases φ <;> rfl
    exact (congrArg (fun Φ ↦ NerveCone.IsColimitOver q (nerveMap Φ ≫ F)) e).mp
      ((NerveCone.isColimitOver_comp_iff.{0, u} e₃ he₃).2 hB)
  -- the maps without the label `1` are reflective among them
  have := full_reindex σ (τ := τ₁) hinj₁
  have hR : ∀ a, IsInitialPart a → (a ⟶ c) → IsStart σ ((reindex σ τ₁).obj a) := fun a ha g ↦
    (congrArg τ₁ (lev_eq_zero_of_hom ha hc g)).trans k₁.1
  refine (congrArg (NerveCone.IsColimitOver q) (nerveMap_belowMap_comp_cone _ _ hR F)).mp ?_
  refine Reflective.isColimitOver_comp_embedding
    (belowMap_obj_injective _ _ _ (reindex_obj_injective σ hinj₁))
    (hasReflections_inImage_belowMap _ _ _ fun a ha ↦ ?_) hC
  have h0 : SemiInertOver.lev a.left.obj.base = 0 := a.left.property
  have hmem : ∀ x : Fin 3, x ≠ 1 → ∃ i, τ₁ i = x := by decide
  obtain ⟨z, hz⟩ := exists_reindex_obj_eq σ (τ := τ₁) hinj₁ (raiseLabel a.left.obj h0)
    ⟨0, k₁.1.trans h0.symm⟩ fun p ↦ hmem _ (by
      change (if _ = (1 : Fin 3) then 2 else _) ≠ 1
      split_ifs with hp
      · decide
      · exact hp)
  have hz0 : IsInitialPart z :=
    Or.inl (hinj₁ ((congrArg (fun x ↦ SemiInertOver.lev x.base) hz).trans (h0.trans k₁.1.symm)))
  refine ⟨z, hz0, ?_⟩
  rw [hz]
  exact ⟨toRaiseLabel a.left.obj h0, fun x g ↦
    existsUnique_raiseLabel a.left.obj h0 (fun p ↦ k₁.2.2 (x.label p)) g⟩

/-- **Transports compose.** -/
theorem isTransport_comp {G : nerve (SemiInertOver σ) ⟶ C}
    (hG : SemiInertOver.IsInertPreserving σ q G)
    (h₂ : IsTransport q (SemiInertOver.faceFamily σ 2 G))
    (h₀ : IsTransport q (SemiInertOver.faceFamily σ 0 G)) :
    IsTransport q (SemiInertOver.faceFamily σ 1 G) := by
  obtain ⟨F, hF, rfl⟩ := exists_isAdmissible hG
  have hpure : ∀ i, nerveMap (ofSemiInert _) ≫
      nerveMap (reindex σ (SimplexCategory.δ i).toOrderHom) ≫ F =
        SemiInertOver.faceFamily σ i (nerveMap (ofSemiInert σ) ≫ F) := fun i ↦
    congrArg (fun Φ ↦ nerveMap Φ ≫ F)
      (ofSemiInert_comp_reindex σ (SimplexCategory.δ i).toOrderHom)
  intro F' hF' hF'G b hb
  have := hsm.isCoCartesianFibration.1
  have hf := hF.reindex (SimplexCategory.δ (1 : Fin 3)).toOrderHom
  obtain ⟨H, hH₀, hH₁, hH⟩ :=
    exists_homotopy_of_isAdmissible hf hF' ((hpure 1).trans hF'G.symm)
  have hcol := isColimitOver_cone_comp hq hF
    (fun x hx ↦ h₂ _ (hF.reindex _) (hpure 2) x hx)
    (fun x hx ↦ h₀ _ (hF.reindex _) (hpure 0) x hx) b hb
  let κ := nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b))
  have : InnerFibration (show C ⟶ nerve FinPtd.{u} from q) := hsm.isCoCartesianFibration.1
  have h := NerveCone.IsColimitOver.atEnd_one_of_nerve (D := FinPtd.{u}) (p := q)
    (H := Δ[1] ◁ κ ≫ H) (by rw [atEnd_whiskerLeft, hH₀]; exact hcol)
    (fun v ↦ by rw [NerveCone.component_comp]; exact hH _)
  rw [atEnd_whiskerLeft, hH₁] at h
  exact h

end LabelledSemiInert

end InfinityCat

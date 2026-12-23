import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign

/-!
# Involutive transformations that are minus one on a diagram

Let a map of quasicategories `T : C → M` have a transformation to itself whose square is the
identity, where `M` is stable with colimits and twice an identity is invertible.  If it is minus
one on the values of a diagram of `C`, then it is minus one on the value of each cocone that `T`
carries to a colimit cocone.

## Main result

* `InfinityCat.component_eq_neg_of_isColimitCocone`
-/

universe w u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SSet InfinityFoundations

noncomputable section

namespace InfinityCat

open MapEdge (cls mapVertex component)

variable {K C M : SSet.{u}} [Quasicategory M]

/-- Evaluation of diagrams in a stable quasicategory with colimits is additive on homotopy
categories. -/
theorem additive_hoFunctor_map_evalAt [UnivLE.{w, u}] [Preadditive (hoFunctor.obj M)]
    [Preadditive (hoFunctor.obj ((ihom K).obj M))] (hM : IsStableCategory M)
    (hMc : SSet.IsCocomplete.{w} M) (k : K _⦋0⦌) :
    (hoFunctor.map (SSet.evalAt M k)).toFunctor.Additive := by
  have hF := isStableCategory_ihom K hM
  have hFc : SSet.IsCocomplete.{w} ((ihom K).obj M) := fun L hL p => by
    obtain ⟨h, x, hp, hh, -⟩ := exists_isColimitCocone_evalAt p fun k =>
      hasColimitsOfShape_of_isCocomplete hMc hL (p ≫ SSet.evalAt M k)
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x hp hh.1
    rw [← hc, ← ha] at hh
    exact ⟨c, hh.sset⟩
  have := hasBinaryBiproducts_hoFunctor hF
  have := hasZeroObject_hoFunctor hF.exists_zero
  have := hasZeroObject_hoFunctor hM.exists_zero
  have (J : Type w) : Limits.PreservesColimitsOfShape (Discrete J)
      (hoFunctor.map (SSet.evalAt M k)).toFunctor :=
    DiscreteDiagram.preservesCoproducts _ hFc (fun S hS _ _ hh => hh.evalAt
      (fun _ => hasColimitsOfShape_of_isCocomplete hMc (fun _ => hS) _) k) J
  have : Limits.PreservesColimitsOfShape (Discrete WalkingPair)
      (hoFunctor.map (SSet.evalAt M k)).toFunctor :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence
      (Equiv.ulift.{w} : ULift.{w} WalkingPair ≃ WalkingPair)) _
  have : Limits.PreservesColimitsOfShape (Discrete.{0} PEmpty)
      (hoFunctor.map (SSet.evalAt M k)).toFunctor :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence
      (Equiv.ulift.{w} : ULift.{w} PEmpty.{1} ≃ PEmpty.{1})) _
  have : (hoFunctor.map (SSet.evalAt M k)).toFunctor.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_initial_object
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (hoFunctor.map (SSet.evalAt M k)).toFunctor
  exact Functor.additive_of_preservesBinaryBiproducts _

omit [Quasicategory M] in
/-- An edge whose image has an isomorphism as class does too, read between equal objects. -/
private theorem isIso_homMk_of_map {X : SSet.{u}} (F : X ⟶ M) {a b : X _⦋0⦌} (k : Edge a b)
    {x y : M _⦋0⦌} (e : Edge x y) (h : F.app _ k.edge = e.edge)
    (hi : IsIso ((hoFunctor.map F).toFunctor.map (edgeHoClass k))) : IsIso (edgeHoClass e) := by
  obtain rfl : x = F.app _ a :=
    e.src_eq.symm.trans ((congrArg (M.δ 1) h.symm).trans (k.map F).src_eq)
  obtain rfl : y = F.app _ b :=
    e.tgt_eq.symm.trans ((congrArg (M.δ 0) h.symm).trans (k.map F).tgt_eq)
  obtain rfl : e = k.map F := Edge.ext h.symm
  exact hi

/-- An involution of a diagram that is minus one at each vertex is minus one. -/
theorem eq_neg_id_of_forall_evalAt [UnivLE.{w, u}] [Preadditive (hoFunctor.obj M)]
    [Preadditive (hoFunctor.obj ((ihom K).obj M))] (hM : IsStableCategory M)
    (hMc : SSet.IsCocomplete.{w} M) (h2 : ∀ X : hoFunctor.obj M, IsIso (𝟙 X + 𝟙 X)) {f : K ⟶ M}
    (t : (SSet.hoObj (mapVertex f) : hoFunctor.obj ((ihom K).obj M)) ⟶ SSet.hoObj (mapVertex f))
    (ht : t ≫ t = 𝟙 _) (hev : ∀ k, (hoFunctor.map (SSet.evalAt M k)).toFunctor.map t = -𝟙 _) :
    t = -𝟙 _ := by
  have hdet : ∀ a : (SSet.hoObj (mapVertex f) : hoFunctor.obj ((ihom K).obj M)) ⟶
      SSet.hoObj (mapVertex f),
      (∀ k, IsIso ((hoFunctor.map (SSet.evalAt M k)).toFunctor.map a)) → IsIso a := fun a ha => by
    obtain ⟨H, H₀, H₁, rfl⟩ := MapEdge.exists_cls_eq a
    exact MapEdge.isIso_cls H H₀ H₁ ((MapEdge.isInvertibleTransformation_iff H H₀ H₁).2 fun k =>
      isIso_homMk_of_map (SSet.evalAt M k) (MapEdge.mapEdge H H₀ H₁) (component H H₀ H₁ k)
        (evalAt_app_mapEdge H H₀ H₁ k) (ha k))
  have : IsIso (𝟙 _ - t) := hdet _ fun k => by
    have := additive_hoFunctor_map_evalAt.{w} (K := K) hM hMc k
    rw [Functor.map_sub, CategoryTheory.Functor.map_id, hev k, sub_neg_eq_add]
    exact h2 _
  have h : (𝟙 _ + t) ≫ (𝟙 _ - t) = 0 ≫ (𝟙 _ - t) := by
    rw [Preadditive.add_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, ht, zero_comp]
    abel
  exact eq_neg_of_add_eq_zero_right ((cancel_mono _).1 h)

/-- **A transformation whose square is the identity and which is minus one on a diagram is minus
one on its colimit.** -/
theorem component_eq_neg_of_isColimitCocone [UnivLE.{w, u}] [Preadditive (hoFunctor.obj M)]
    (hM : IsStableCategory M) (hMc : SSet.IsCocomplete.{w} M)
    (h2 : ∀ X : hoFunctor.obj M, IsIso (𝟙 X + 𝟙 X)) {T : C ⟶ M} {H : C ⊗ Δ[1] ⟶ M}
    (h₀ : ι₀ ≫ H = T) (h₁ : ι₁ ≫ H = T) (hH : cls H h₀ h₁ ≫ cls H h₀ h₁ = 𝟙 _)
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hh : InfinityCat.IsColimitCocone (h ≫ T) (T.app _ x))
    (hk : ∀ k, edgeHoClass (component H h₀ h₁ ((ι₀ ≫ h).app _ k)) = -𝟙 _) :
    edgeHoClass (component H h₀ h₁ x) = -𝟙 _ := by
  have hF := isStableCategory_ihom K hM
  let _ : Preadditive (hoFunctor.obj ((ihom K).obj M)) := hoPreadditive hF
  let obj (f : K ⟶ M) : hoFunctor.obj ((ihom K).obj M) := SSet.hoObj (mapVertex f)
  let p : K ⟶ C := ι₀ ≫ h
  have hP₀ : ι₀ ≫ (p ▷ Δ[1]) ≫ H = p ≫ T := by rw [ι₀_comp_assoc, h₀]
  have hP₁ : ι₁ ≫ (p ▷ Δ[1]) ≫ H = p ≫ T := by rw [ι₁_comp_assoc, h₁]
  let t : obj (p ≫ T) ⟶ obj (p ≫ T) := cls ((p ▷ Δ[1]) ≫ H) hP₀ hP₁
  have ht : t = -𝟙 _ := by
    refine eq_neg_id_of_forall_evalAt.{w} hM hMc h2 _ ?_ fun k => ?_
    · refine (MapEdge.cls_comp_precomp p (hH.trans (MapEdge.cls_fst T (ι₀_fst_assoc _ _)
        (ι₁_fst_assoc _ _)).symm)).trans (Eq.trans ?_ (MapEdge.cls_fst (p ≫ T)
          (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)))
      congr 1
    · have e : (SSet.evalAt M k).app _ (MapEdge.mapEdge _ hP₀ hP₁).edge =
          (component H h₀ h₁ (p.app _ k)).edge := by
        refine (evalAt_app_mapEdge _ _ _ k).trans (congrArg SSet.yonedaEquiv ?_)
        rw [lift_whiskerRight_assoc, SSet.const_comp]
      refine (hoFunctor_map_edgeHoClass (SSet.evalAt M k) (MapEdge.mapEdge _ hP₀ hP₁)
        (component H h₀ h₁ (p.app _ k)) e).trans ?_
      rw [hk k, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, eqToHom_trans]
      rfl
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq (x := T.app _ x) (y := T.app _ x)
    (-𝟙 (SSet.hoObj (T.app _ x) : hoFunctor.obj M))
  let c : obj (SSet.const (T.app _ x)) ⟶ obj (SSet.const (T.app _ x)) := constCls K v
  have hc : c = -𝟙 _ := by
    refine eq_neg_id_of_forall_evalAt.{w} hM hMc h2 _ ?_ fun k => ?_
    · obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff v v (Edge.id _)).2 (by
        refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _).symm
        rw [hv]
        change (-𝟙 (SSet.hoObj (T.app _ x) : hoFunctor.obj M)) ≫
          (-𝟙 (SSet.hoObj (T.app _ x) : hoFunctor.obj M)) =
            𝟙 (SSet.hoObj (T.app _ x) : hoFunctor.obj M)
        rw [Preadditive.neg_comp_neg, Category.id_comp])
      exact (constCls_comp s).trans (constCls_id K _)
    · have e : (SSet.evalAt M k).app _
          (MapEdge.mapEdge _ (ι₀_constEdge v) (ι₁_constEdge (K := K) v)).edge = v.edge :=
        (evalAt_app_mapEdge _ _ _ k).trans (SSet.yonedaEquiv.apply_symm_apply v.edge)
      refine (hoFunctor_map_edgeHoClass (SSet.evalAt M k) (MapEdge.mapEdge _ (ι₀_constEdge v)
        (ι₁_constEdge v)) v e).trans ?_
      rw [show edgeHoClass v = -𝟙 (SSet.hoObj (T.app _ x) : hoFunctor.obj M) from hv,
        Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, eqToHom_trans]
      rfl
  have hT₀ : ι₀ ≫ h ≫ T = p ≫ T := (Category.assoc _ _ _).symm
  let η : obj (p ≫ T) ⟶ obj (SSet.const (T.app _ x)) := cls (h ≫ T) hT₀ hh.1
  have hnat : η ≫ constCls K (component H h₀ h₁ x) = t ≫ η := by
    refine MapEdge.cls_square ((h ▷ Δ[1]) ≫ H) _ _ _ _ hT₀ hh.1 _ _ hP₀ hP₁ hT₀ hh.1 ?_ ?_ ?_ ?_
    · rw [ι₀_comp_assoc, h₀]
    · rw [← comp_whiskerRight_assoc, hx]
      refine Eq.trans ?_ (congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply
        (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))).symm
      rw [← Category.assoc]
      refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
      · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
    · rw [← comp_whiskerRight_assoc]
    · rw [ι₁_comp_assoc, h₁]
  refine (hh.homMk_eq_of_cls_comp_eq hT₀ hh.1 _ v ?_).trans hv
  change η ≫ constCls K (component H h₀ h₁ x) = η ≫ c
  rw [hnat, hc, ht, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, Category.comp_id]

end InfinityCat

end

import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.LanglandsTheory.Tori.RestrictPair
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepIsofibration

/-!
# Restriction to two disjoint sets of kept colours is fibred in isofibrations

A family on correspondences restricts along two sets of kept colours at once.  When no position
is kept by both and the maps of points are injective, the joint restriction, over the operators,
is an inner fibration and is fibred in isofibrations: sections on the two kept parts and on the
parts over a horn glue, and invertible edges extend by transport.

See more: Lurie, *Higher Topos Theory*, 2.4.6.5; Gaitsgory–Raskin, *Proof of the geometric
Langlands conjecture I*, 1.4.

## Main definitions and results

* `LanglandsTheory.keepPair`: the joint restriction over the operators.
* `LanglandsTheory.innerFibration_keepPair`, `LanglandsTheory.isIsofibration_fibreMap_keepPair`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory HomotopyCategory.homMk)

noncomputable section

namespace LanglandsTheory

section PairsOverBase

variable {A A₁ A₂ S S₁ S₂ : SSet.{w}}

/-- Classes of edges with renamed ends. -/
theorem homMk_eq_of_ofEq {X : SSet.{w}} {a b a' b' : X _⦋0⦌} (e f : Edge a b) (ha : a = a')
    (hb : b = b') (e' f' : Edge a' b') (he : e.edge = e'.edge) (hf : f.edge = f'.edge)
    (h : HomotopyCategory.homMk e'.toTruncated = HomotopyCategory.homMk f'.toTruncated) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk f.toTruncated := by
  subst ha hb
  obtain rfl : e = e' := Edge.ext he
  obtain rfl : f = f' := Edge.ext hf
  exact h

/-- A map into a fibre of a composite with an inner fibration is an inner fibration. -/
theorem innerFibration_fibreMap_of_comp {Z : SSet.{w}} {q : A ⟶ S} {ρ : Z ⟶ S} (F : A ⟶ Z)
    [InnerFibration F] (h : F ≫ ρ = q) (s : S _⦋0⦌) : InnerFibration (fibreMap F h s) := by
  subst h
  exact innerFibration_fibreMap _ F s

variable (q₁ : A₁ ⟶ S₁) (q₂ : A₂ ⟶ S₂) (g₁ : S ⟶ S₁) (g₂ : S ⟶ S₂) (s : S _⦋0⦌)

/-- Pairs over a point of the base project to the fibre of the first family. -/
theorem range_pairsFirst_le :
    Subcomplex.range ((fibre (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂)
        s).ι ≫ pullback.snd _ _) ≤ fibre q₁ (g₁.app _ s) :=
  range_le_fibre _ _ _ (by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc (pullback.fst _ _),
      ← Category.assoc, fibre_ι_comp, const_comp])

/-- Pairs over a point of the base project to the fibre of the second family. -/
theorem range_pairsSecond_le :
    Subcomplex.range ((fibre (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂)
        s).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≤ fibre q₂ (g₂.app _ s) :=
  range_le_fibre _ _ _ (by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (pullback.fst _ _),
      ← Category.assoc, fibre_ι_comp, const_comp])

/-- The first component of pairs over a point. -/
abbrev pairsFirst :
    (fibre (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂) s : SSet.{w}) ⟶
      fibre q₁ (g₁.app _ s) :=
  Subcomplex.lift _ (range_pairsFirst_le q₁ q₂ g₁ g₂ s)

/-- The second component of pairs over a point. -/
abbrev pairsSecond :
    (fibre (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂) s : SSet.{w}) ⟶
      fibre q₂ (g₂.app _ s) :=
  Subcomplex.lift _ (range_pairsSecond_le q₁ q₂ g₁ g₂ s)

/-- A pair over a point is given by its components. -/
theorem fibrePairs_ext {d : SimplexCategoryᵒᵖ}
    {z z' : (fibre (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂) s :
      SSet.{w}).obj d}
    (h₁ : (pairsFirst q₁ q₂ g₁ g₂ s).app d z = (pairsFirst q₁ q₂ g₁ g₂ s).app d z')
    (h₂ : (pairsSecond q₁ q₂ g₁ g₂ s).app d z = (pairsSecond q₁ q₂ g₁ g₂ s).app d z') : z = z' := by
  have key := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp
    (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂) s) d) y
  exact Subtype.ext (app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    (app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (congrArg Subtype.val h₂)
      ((key z).trans (key z').symm)) (congrArg Subtype.val h₁))

/-- Components over a point come from a pair over it. -/
theorem exists_fibre_pair {n : ℕ} (z₁ : (fibre q₁ (g₁.app _ s) : SSet.{w}) _⦋n⦌)
    (z₂ : (fibre q₂ (g₂.app _ s) : SSet.{w}) _⦋n⦌) :
    ∃ z : (fibre (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂) s :
        SSet.{w}) _⦋n⦌,
      (pairsFirst q₁ q₂ g₁ g₂ s).app _ z = z₁ ∧ (pairsSecond q₁ q₂ g₁ g₂ s).app _ z = z₂ := by
  let k : Δ[n] ⟶ pullback q₂ g₂ :=
    pullback.lift (SSet.yonedaEquiv.symm z₂ ≫ (fibre q₂ (g₂.app _ s)).ι) (SSet.const s)
      (by rw [Category.assoc, fibre_ι_comp, comp_const, const_comp])
  let t : Δ[n] ⟶ pullback (pullback.snd q₂ g₂ ≫ g₁) q₁ :=
    pullback.lift k (SSet.yonedaEquiv.symm z₁ ≫ (fibre q₁ (g₁.app _ s)).ι)
      (by rw [pullback.lift_snd_assoc, Category.assoc, fibre_ι_comp, comp_const, const_comp])
  have ht : t ≫ pullback.fst _ _ ≫ pullback.snd _ _ = SSet.const s := by
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  refine ⟨SSet.yonedaEquiv (Subcomplex.lift t (range_le_fibre _ _ _ ht)), ?_, ?_⟩
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg _ ?_).trans
      (Equiv.apply_symm_apply _ z₁))
    rw [← cancel_mono (fibre _ _).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      pullback.lift_snd]
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg _ ?_).trans
      (Equiv.apply_symm_apply _ z₂))
    rw [← cancel_mono (fibre _ _).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      pullback.lift_fst_assoc, pullback.lift_fst]

/-- Edges of pairs over a point have the same class when their components do. -/
theorem homMk_eq_of_pairs
    [Quasicategory (fibre (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂) s :
      SSet.{w})]
    [InnerFibration q₁] [InnerFibration q₂]
    {a b : (fibre (pullback.fst (pullback.snd q₂ g₂ ≫ g₁) q₁ ≫ pullback.snd q₂ g₂) s :
      SSet.{w}) _⦋0⦌} (g f : Edge a b)
    (h₁ : HomotopyCategory.homMk (g.map (pairsFirst q₁ q₂ g₁ g₂ s)).toTruncated =
      HomotopyCategory.homMk (f.map (pairsFirst q₁ q₂ g₁ g₂ s)).toTruncated)
    (h₂ : HomotopyCategory.homMk (g.map (pairsSecond q₁ q₂ g₁ g₂ s)).toTruncated =
      HomotopyCategory.homMk (f.map (pairsSecond q₁ q₂ g₁ g₂ s)).toTruncated) :
    HomotopyCategory.homMk g.toTruncated = HomotopyCategory.homMk f.toTruncated := by
  have := quasicategory_fibre q₁ (g₁.app _ s)
  have := quasicategory_fibre q₂ (g₂.app _ s)
  obtain ⟨τ₁⟩ := (TwoCells.nonempty_compStruct_iff (g.map _) (Edge.id _) (f.map _)).2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h₁))
  obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff (g.map _) (Edge.id _) (f.map _)).2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h₂))
  obtain ⟨z, hz₁, hz₂⟩ := exists_fibre_pair q₁ q₂ g₁ g₂ s τ₁.simplex τ₂.simplex
  refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
    (HomotopyCategory.homMk_id _)).symm.trans
      ((TwoCells.nonempty_compStruct_iff g (Edge.id b) f).1 ⟨Edge.CompStruct.mk z ?_ ?_ ?_⟩))
  · exact fibrePairs_ext q₁ q₂ g₁ g₂ s
      ((δ_naturality_apply _ 2 z).trans ((congrArg _ hz₁).trans τ₁.d₂))
      ((δ_naturality_apply _ 2 z).trans ((congrArg _ hz₂).trans τ₂.d₂))
  · exact fibrePairs_ext q₁ q₂ g₁ g₂ s
      ((δ_naturality_apply _ 0 z).trans ((congrArg _ hz₁).trans
        (τ₁.d₀.trans (σ_naturality_apply (pairsFirst q₁ q₂ g₁ g₂ s) 0 b).symm)))
      ((δ_naturality_apply _ 0 z).trans ((congrArg _ hz₂).trans
        (τ₂.d₀.trans (σ_naturality_apply (pairsSecond q₁ q₂ g₁ g₂ s) 0 b).symm)))
  · exact fibrePairs_ext q₁ q₂ g₁ g₂ s
      ((δ_naturality_apply _ 1 z).trans ((congrArg _ hz₁).trans τ₁.d₁))
      ((δ_naturality_apply _ 1 z).trans ((congrArg _ hz₂).trans τ₂.d₁))

variable {q₁ q₂ g₁ g₂} {qA : A ⟶ S} (F : A ⟶ pullback (pullback.snd q₂ g₂ ≫ g₁) q₁)
  (hF : F ≫ pullback.fst _ _ ≫ pullback.snd _ _ = qA) {V : SSet.{w}}

/-- The first component of a map into pairs on a fibre. -/
theorem pairsFirst_fibreMap {G : A ⟶ A₁} (hG : F ≫ pullback.snd _ _ = G)
    (s : S _⦋0⦌) {toA : V ⟶ fibre qA s} {R : V ⟶ fibre q₁ (g₁.app _ s)}
    (h : ∀ {d : SimplexCategoryᵒᵖ} (v : V.obj d), G.app d (toA.app d v).1 = (R.app d v).1)
    {d : SimplexCategoryᵒᵖ} (v : V.obj d) :
    (pairsFirst q₁ q₂ g₁ g₂ s).app d ((fibreMap F hF s).app d (toA.app d v)) = R.app d v := by
  subst hG
  exact Subtype.ext (h v)

/-- The second component of a map into pairs on a fibre. -/
theorem pairsSecond_fibreMap {G : A ⟶ A₂} (hG : F ≫ pullback.fst _ _ ≫ pullback.fst _ _ = G)
    (s : S _⦋0⦌) {toA : V ⟶ fibre qA s} {R : V ⟶ fibre q₂ (g₂.app _ s)}
    (h : ∀ {d : SimplexCategoryᵒᵖ} (v : V.obj d), G.app d (toA.app d v).1 = (R.app d v).1)
    {d : SimplexCategoryᵒᵖ} (v : V.obj d) :
    (pairsSecond q₁ q₂ g₁ g₂ s).app d ((fibreMap F hF s).app d (toA.app d v)) = R.app d v := by
  subst hG
  exact Subtype.ext (h v)

end PairsOverBase

variable {O O₁ O₂ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂]
  {π : O ⥤ FinPtd.{w}} {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}} {Φ₁ : O ⥤ O₁}
  {Φ₂ : O ⥤ O₂} (ι₁ : PositionEmbedding Φ₁ π π₁) (ι₂ : PositionEmbedding Φ₂ π π₂)
  {B E W W₁ W₂ : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)}
  {β₂ : W₂ ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  (α₁ : pullback (nerveMap (KeptOperation.toKept ι₁)) ω₁ ⟶ W)
  (hω₁ : α₁ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₁))
  (hβ₁ : α₁ ≫ β = pullback.snd _ _ ≫ β₁)
  (α₂ : pullback (nerveMap (KeptOperation.toKept ι₂)) ω₂ ⟶ W)
  (hω₂ : α₂ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₂))
  (hβ₂ : α₂ ≫ β = pullback.snd _ _ ≫ β₂)

/-- The pairs of a family of the second kept colours over the operators and one of the first. -/
abbrev keptPairs (Φ₁ : O ⥤ O₁) (Φ₂ : O ⥤ O₂)
    (ω₁ : W₁ ⟶ nerve (Operation π₁)) (β₁ : W₁ ⟶ B) (ω₂ : W₂ ⟶ nerve (Operation π₂))
    (β₂ : W₂ ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) : SSet.{w} :=
  pullback (pullback.snd (correspondenceFamily.proj ω₂ β₂ p) (nerveMap Φ₂) ≫ nerveMap Φ₁)
    (correspondenceFamily.proj ω₁ β₁ p)

/-- The pairs lie over the operators. -/
abbrev keptPairs.proj :
    keptPairs Φ₁ Φ₂ ω₁ β₁ ω₂ β₂ p ⟶ nerve O :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- **The restriction to both kept sets of colours**, over the operators. -/
abbrev keepPair : correspondenceFamily ω β p ⟶ keptPairs Φ₁ Φ₂ ω₁ β₁ ω₂ β₂ p :=
  pullback.lift
    (pullback.lift (correspondenceFamily.keep ι₂ p α₂ hω₂ hβ₂) (correspondenceFamily.proj ω β p)
      (correspondenceFamily.keep_proj ι₂ p α₂ hω₂ hβ₂))
    (correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁)
    (by rw [pullback.lift_snd_assoc, correspondenceFamily.keep_proj])

/-- It lies over the operators. -/
theorem keepPair_proj :
    keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂ ≫ keptPairs.proj (Φ₁ := Φ₁) (Φ₂ := Φ₂) p =
      correspondenceFamily.proj ω β p := by
  rw [pullback.lift_fst_assoc, pullback.lift_snd]

variable (hdisj : ∀ X a b, ι₁.toFun X a ≠ ι₂.toFun X b)

include hdisj in
/-- No part is kept by both. -/
theorem subOperation_keep_ne {n : ℕ} (σ : ComposableArrows O n) (x : SubOperation π₁ (σ ⋙ Φ₁))
    (y : SubOperation π₂ (σ ⋙ Φ₂)) :
    (SubOperation.keep ι₁ σ).obj x ≠ (SubOperation.keep ι₂ σ).obj y := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  obtain ⟨f', l', la', h₁', h₂', r'⟩ := y
  intro h
  obtain rfl : f = f' := congrArg SubOperation.first h
  obtain rfl : l = l' := congrArg SubOperation.level h
  obtain rfl : la = la' := congrArg SubOperation.last h
  exact hdisj _ r r' (eq_of_heq (congr_arg_heq SubOperation.root h))

include hdisj in
/-- No point is kept by both. -/
theorem keep_app_ne {n : ℕ} (σ : ComposableArrows O n) (d : SimplexCategoryᵒᵖ)
    (a : (partPoints ω₁ (σ ⋙ Φ₁)).obj d) (b : (partPoints ω₂ (σ ⋙ Φ₂)).obj d) :
    (partPoints.keep ι₁ α₁ hω₁ σ).app d a ≠ (partPoints.keep ι₂ α₂ hω₂ σ).app d b := fun h =>
  subOperation_keep_ne ι₁ ι₂ hdisj σ (partAt ω₁ (σ ⋙ Φ₁) a 0) (partAt ω₂ (σ ⋙ Φ₂) b 0)
    ((partAt_keep ι₁ α₁ hω₁ σ a 0).symm.trans
      ((congrArg (partAt ω σ · 0) h).trans (partAt_keep ι₂ α₂ hω₂ σ b 0)))

variable [Quasicategory (B ⊗ NFin.{w})] [Mono α₁] [Mono α₂]

include hβ₁ hβ₂ hdisj in
/-- **Sections extend from the parts over `A` and both kept parts.** -/
theorem extendsFixing_keepPair {n : ℕ} (σ : ComposableArrows O n) (hp : IsCoCartesianFibration p)
    {A : (Δ[n] : SSet.{w}).Subcomplex} (h : ExtendsFromParts ω β p σ A)
    (h₁ : ExtendsFromParts ω₁ β₁ p (σ ⋙ Φ₁) A) (h₂ : ExtendsFromParts ω₂ β₂ p (σ ⋙ Φ₂) A) :
    ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ)
      (SSet.Subcomplex.isInitialBot.to E)
      ((partsOver ω σ A ⊔ Subcomplex.range (partPoints.keep ι₁ α₁ hω₁ σ)) ⊔
        Subcomplex.range (partPoints.keep ι₂ α₂ hω₂ σ)) ⊤ := by
  refine ExtendsFixing.cancel hp (ExtendsFixing.trans
    (Q := partsOver ω σ A ⊔ Subcomplex.range (partPoints.keep ι₁ α₁ hω₁ σ)) ?_ ?_) h le_top
  · refine ExtendsFixing.image (partPoints.keep ι₁ α₁ hω₁ σ) (P' := partsOver ω₁ (σ ⋙ Φ₁) A)
      (Q' := ⊤) (by rw [Subcomplex.image_top]) ?_ ?_ ?_ bot_le
      (d' := SSet.Subcomplex.isInitialBot.to E)
      (fun d x hx => hx.elim) (fun e => (keep_mem_levelEdges_iff ι₁ α₁ hω₁ σ e).symm) ?_
    · exact fun d x hx => (keep_mem_partsOver_iff ι₁ α₁ hω₁ σ A x).1 hx.2
    · exact fun d x hx => (keep_mem_partsOver_iff ι₁ α₁ hω₁ σ A x).2 hx
    · exact fun d x y _ _ e _ => keep_app_injective ι₁ α₁ hω₁ σ d e
    · rw [partPoints.keep_base ι₁ α₁ hω₁ hβ₁]
      exact h₁
  · refine ExtendsFixing.image (partPoints.keep ι₂ α₂ hω₂ σ) (P' := partsOver ω₂ (σ ⋙ Φ₂) A)
      (Q' := ⊤) (by rw [Subcomplex.image_top]) ?_ ?_ ?_ bot_le
      (d' := SSet.Subcomplex.isInitialBot.to E)
      (fun d x hx => hx.elim) (fun e => (keep_mem_levelEdges_iff ι₂ α₂ hω₂ σ e).symm) ?_
    · exact fun d x hx => hx.2.elim (keep_mem_partsOver_iff ι₂ α₂ hω₂ σ A x).1 fun ⟨a, ha⟩ =>
        (keep_app_ne ι₁ ι₂ α₁ hω₁ α₂ hω₂ hdisj σ d a x ha).elim
    · exact fun d x hx => Or.inl ((keep_mem_partsOver_iff ι₂ α₂ hω₂ σ A x).2 hx)
    · exact fun d x y _ _ e _ => keep_app_injective ι₂ α₂ hω₂ σ d e
    · rw [partPoints.keep_base ι₂ α₂ hω₂ hβ₂]
      exact h₂

omit [Quasicategory (B ⊗ NFin.{w})] in
/-- A section on the parts over the horn and one on the kept parts agree where both are defined. -/
theorem section_eq_on_keep {O' : Type w} [Category.{0} O'] {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'}
    (ι : PositionEmbedding Φ π π') {W' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π')}
    {β' : W' ⟶ B} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hβ : α ≫ β = pullback.snd _ _ ≫ β') {n : ℕ} {σ : ComposableArrows O n}
    {A : (Δ[n] : SSet.{w}).Subcomplex} {f : (A : SSet.{w}) ⟶ correspondenceFamily ω β p}
    (hf : f ≫ correspondenceFamily.proj ω β p = A.ι ≫ SSet.yonedaEquiv.symm σ)
    {k : (partsOver ω σ A : SSet.{w}) ⟶ E}
    (hk : ∀ (m : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (_ : Function.Injective θ)
      (hθA : simplexOf θ ∈ A.obj (op ⦋m⦌))
      (s : { s : partPoints ω (σ.whiskerLeft θ.monotone.functor) ⟶ E //
        IsCorrespondenceSection ω β p (σ.whiskerLeft θ.monotone.functor) s })
      (_ : f.app (op ⦋m⦌) ⟨simplexOf θ, hθA⟩ = ⟨σ.whiskerLeft θ.monotone.functor, s⟩)
      (d : SimplexCategoryᵒᵖ) (c : (partPoints ω (σ.whiskerLeft θ.monotone.functor)).obj d),
      k.app d ⟨(partPoints.restrict ω σ θ).app d c,
          restrict_mem_partsOver ω σ hθA c⟩ = s.1.app d c)
    (t : { t : partPoints ω' (σ ⋙ Φ) ⟶ E // IsCorrespondenceSection ω' β' p (σ ⋙ Φ) t })
    (hfK : f ≫ correspondenceFamily.keep ι p α hω hβ =
      A.ι ≫ SSet.yonedaEquiv.symm (⟨σ ⋙ Φ, t⟩ : (correspondenceFamily ω' β' p).obj (op ⦋n⦌)))
    (d : SimplexCategoryᵒᵖ) (b : (partPoints ω' (σ ⋙ Φ)).obj d)
    (hz : (partPoints.keep ι α hω σ).app d b ∈ (partsOver ω σ A).obj d) :
    k.app d ⟨_, hz⟩ = t.1.app d b := by
  obtain ⟨j, ψ, c, hψ, hψA, hr, hc⟩ := exists_restrict_levels ω σ hz
  obtain ⟨b', rfl⟩ := exists_restrict_eq ω' (σ ⋙ Φ) hψ (z := b) (by rw [hr, levelsOf_keep])
  have hc' : c = (partPoints.keep ι α hω (σ.whiskerLeft ψ.monotone.functor)).app d b' := by
    refine restrict_app_injective ω σ hψ d (hc.trans ?_)
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPoints.restrict_keep ι α hω σ ψ) d) b').symm
  obtain ⟨s, hs⟩ := exists_value ω β p σ hf ψ hψA
  refine (congrArg (fun y => k.app d y) (Subtype.ext hc.symm)).trans
    ((hk _ ψ hψ hψA s hs d c).trans ?_)
  have e := (ConcreteCategory.congr_hom (NatTrans.congr_app hfK (op ⦋j⦌))
    ⟨simplexOf ψ, hψA⟩).symm.trans
      (congrArg ((correspondenceFamily.keep ι p α hω hβ).app _) hs)
  have e' : partPoints.restrict ω' (σ ⋙ Φ) ψ ≫ t.1 = partPoints.keep ι α hω _ ≫ s.1 :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  rw [hc']
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e' d) b').symm

omit [Quasicategory (B ⊗ NFin.{w})] [Mono α₁] [Mono α₂] in
/-- A simplex of a family over the value of a chain is a section over that value. -/
theorem exists_section_of_proj_eq {O' : Type w} [Category.{0} O'] {π' : O' ⥤ FinPtd.{w}}
    {W' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} {n : ℕ}
    {τ : Δ[n] ⟶ correspondenceFamily ω' β' p} {σ' : ComposableArrows O' n}
    (h : τ ≫ correspondenceFamily.proj ω' β' p = SSet.yonedaEquiv.symm σ') :
    ∃ t : { t : partPoints ω' σ' ⟶ E // IsCorrespondenceSection ω' β' p σ' t },
      τ = SSet.yonedaEquiv.symm (⟨σ', t⟩ : (correspondenceFamily ω' β' p).obj (op ⦋n⦌)) := by
  obtain ⟨⟨σ'', t⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  obtain rfl : σ'' = σ' := by
    exact ((congrArg _ (Equiv.apply_symm_apply _ _)).symm.trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv h))).trans
        (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve O') (n := ⦋n⦌)) σ')
  exact ⟨t, rfl⟩

include hdisj in
/-- **The joint restriction is an inner fibration** when sections extend from the parts over inner
horns, for the chains and for both values. -/
theorem innerFibration_keepPair (hp : IsCoCartesianFibration p)
    (h : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      ∀ σ : ComposableArrows O (n + 2), ExtendsFromParts ω β p σ Λ[n + 2, i])
    (h₁ : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      ∀ σ : ComposableArrows O₁ (n + 2), ExtendsFromParts ω₁ β₁ p σ Λ[n + 2, i])
    (h₂ : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      ∀ σ : ComposableArrows O₂ (n + 2), ExtendsFromParts ω₂ β₂ p σ Λ[n + 2, i]) :
    InnerFibration (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂) := by
  refine ⟨fun _ _ _ hι => ?_⟩
  obtain @⟨m, i, h0, hn⟩ := hι
  refine ⟨fun {f τ} sq => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ComposableArrows O (m + 2),
      τ ≫ pullback.fst _ _ ≫ pullback.snd _ _ = SSet.yonedaEquiv.symm σ :=
    ⟨_, (SSet.yonedaEquiv.symm_apply_apply _).symm⟩
  obtain ⟨t₁, ht₁⟩ := exists_section_of_proj_eq (σ' := σ ⋙ Φ₁) p
    (τ := τ ≫ pullback.snd _ _) (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc (pullback.fst _ _),
        ← Category.assoc, hσ]
      exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg _ (Equiv.apply_symm_apply _ σ)).trans (Equiv.apply_symm_apply _ _).symm)))
  obtain ⟨t₂, ht₂⟩ := exists_section_of_proj_eq (σ' := σ ⋙ Φ₂) p
    (τ := τ ≫ pullback.fst _ _ ≫ pullback.fst _ _) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (pullback.fst _ _),
        ← Category.assoc, hσ]
      exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg _ (Equiv.apply_symm_apply _ σ)).trans (Equiv.apply_symm_apply _ _).symm)))
  have hf₁ : f ≫ correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁ =
      Λ[m + 2, i].ι ≫ SSet.yonedaEquiv.symm
        (⟨σ ⋙ Φ₁, t₁⟩ : (correspondenceFamily ω₁ β₁ p).obj (op ⦋m + 2⦌)) := by
    rw [← ht₁]
    simpa only [keepPair, Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd _ _) sq.w
  have hf₂ : f ≫ correspondenceFamily.keep ι₂ p α₂ hω₂ hβ₂ =
      Λ[m + 2, i].ι ≫ SSet.yonedaEquiv.symm
        (⟨σ ⋙ Φ₂, t₂⟩ : (correspondenceFamily ω₂ β₂ p).obj (op ⦋m + 2⦌)) := by
    rw [← ht₂]
    simpa only [keepPair, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst _ _ ≫ pullback.fst _ _) sq.w
  have hf : f ≫ correspondenceFamily.proj ω β p = Λ[m + 2, i].ι ≫ SSet.yonedaEquiv.symm σ := by
    rw [← hσ]
    simpa only [keepPair, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.fst _ _ ≫ pullback.snd _ _) sq.w
  obtain ⟨k, hkp, hkM, hk⟩ := exists_section_partsOver ω β p σ hf
  let φ₁ := partPoints.keep ι₁ α₁ hω₁ σ
  let φ₂ := partPoints.keep ι₂ α₂ hω₂ σ
  obtain ⟨G₀, hG₀, hG₀'⟩ := exists_desc_sup_range (partsOver ω σ Λ[m + 2, i]) φ₁ k t₁.1
    (fun d b hb => section_eq_on_keep p ι₁ α₁ hω₁ hβ₁ hf hk t₁ hf₁ d b hb)
    fun d a a' e _ => keep_app_injective ι₁ α₁ hω₁ σ d e
  obtain ⟨G, hG, hG'⟩ := exists_desc_sup_range
    (partsOver ω σ Λ[m + 2, i] ⊔ Subcomplex.range φ₁) φ₂ G₀ t₂.1
    (fun d b hb => by
      obtain hb | ⟨a, ha⟩ := hb
      · exact (hG₀ d _ hb).trans (section_eq_on_keep p ι₂ α₂ hω₂ hβ₂ hf hk t₂ hf₂ d b hb)
      · exact (keep_app_ne ι₁ ι₂ α₁ hω₁ α₂ hω₂ hdisj σ d a b ha).elim)
    fun d a a' e _ => keep_app_injective ι₂ α₂ hω₂ σ d e
  obtain ⟨F, hF, hFp, hFM⟩ := (extendsFixing_keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂ hdisj σ hp
    (h m i h0 hn σ) (h₁ m i h0 hn (σ ⋙ Φ₁)) (h₂ m i h0 hn (σ ⋙ Φ₂))).exists_extension G
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
      rcases hz with (hz | hz) | hz
      · exact (congrArg (p.app d) ((hG d z (Or.inl hz)).trans (hG₀ d z hz))).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hkp d) ⟨z, hz⟩)
      · obtain ⟨b, rfl⟩ := hz
        refine (congrArg (p.app d) ((hG d _ (Or.inr ⟨b, rfl⟩)).trans (hG₀' d b))).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app t₁.2.1 d) b).trans ?_
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (partPoints.keep_base ι₁ α₁ hω₁ hβ₁ σ) d) b).symm
      · obtain ⟨b, rfl⟩ := hz
        refine (congrArg (p.app d) (hG' d b)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app t₂.2.1 d) b).trans ?_
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (partPoints.keep_base ι₂ α₂ hω₂ hβ₂ σ) d) b).symm)
    (by
      rintro ⟨z, (hz | hz) | hz⟩ he
      · exact (congrArg (IsCoCartesianEdge p) ((hG _ z (Or.inl hz)).trans (hG₀ _ z hz))).mpr
          (hkM ⟨z, hz⟩ he)
      · obtain ⟨b, rfl⟩ := hz
        exact (congrArg (IsCoCartesianEdge p) ((hG _ _ (Or.inr ⟨b, rfl⟩)).trans
          (hG₀' _ b))).mpr (t₁.2.2 b ((keep_mem_levelEdges_iff ι₁ α₁ hω₁ σ b).1 he))
      · obtain ⟨b, rfl⟩ := hz
        exact (congrArg (IsCoCartesianEdge p) (hG' _ b)).mpr
          (t₂.2.2 b ((keep_mem_levelEdges_iff ι₂ α₂ hω₂ σ b).1 he)))
  have hFG := fun d z => ConcreteCategory.congr_hom (NatTrans.congr_app hF d) z
  have hFk : (partsOver ω σ Λ[m + 2, i]).ι ≫ F = k := by
    ext d z
    exact (hFG d ⟨z.1, Or.inl (Or.inl z.2)⟩).trans
      ((hG d z.1 (Or.inl z.2)).trans (hG₀ d z.1 z.2))
  let x : (correspondenceFamily ω β p).obj (op ⦋m + 2⦌) := ⟨σ, F, hFp, hFM⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm x,
    horn_ι_comp_eq ω β p hf hk ⟨F, hFp, hFM⟩ hFk, ?_⟩⟩⟩
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [keepPair, Category.assoc, pullback.lift_fst]
    rw [ht₂]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply x)).trans
      (Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm)
    refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    ext d b
    exact (hFG d ⟨φ₂.app d b, Or.inr ⟨b, rfl⟩⟩).trans (hG' d b)
  · simp only [keepPair, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
    rw [hσ]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply x)).trans ?_
    exact (Equiv.apply_symm_apply
      (SSet.yonedaEquiv (X := nerve O) (n := ⦋m + 2⦌)) σ).symm
  · simp only [keepPair, Category.assoc, pullback.lift_snd]
    rw [ht₁]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply x)).trans
      (Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm)
    refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    ext d b
    exact (hFG d ⟨φ₁.app d b, Or.inl (Or.inr ⟨b, rfl⟩)⟩).trans
      ((hG d _ (Or.inr ⟨b, rfl⟩)).trans (hG₀' d b))

omit [Quasicategory (B ⊗ NFin.{w})] [Mono α₁] [Mono α₂] in
/-- Restriction of sections to the kept parts is the joint restriction followed by a component. -/
theorem pairs_toFibre_eq {O' : Type w} [Category.{0} O'] {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'}
    (ι : PositionEmbedding Φ π π') {W' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π')}
    {β' : W' ⟶ B} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ₀ : ComposableArrows O 0) {d : SimplexCategoryᵒᵖ}
    (v : (vertexSections ω β p σ₀).obj d) :
    (correspondenceFamily.keep ι p α hω hβ).app d ((toFibre ω β p σ₀).app d v).1 =
      ((toFibre ω' β' p (σ₀ ⋙ Φ)).app d ((keepSections ι p α hω hβ σ₀).app d v)).1 :=
  by
  have h : keepFibre ι p α hω hβ σ₀ ≫
      (fibre (correspondenceFamily.proj ω' β' p) ((σ₀ ⋙ Φ : ComposableArrows O' 0))).ι =
        (fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌)).ι ≫
          correspondenceFamily.keep ι p α hω hβ := Subcomplex.lift_ι _ _
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (· ≫ (fibre (correspondenceFamily.proj ω' β' p)
      ((σ₀ ⋙ Φ : ComposableArrows O' 0))).ι) (toFibre_keepFibre ι p α hω hβ σ₀)) d) v
  exact ((ConcreteCategory.congr_hom (NatTrans.congr_app h d)
    ((toFibre ω β p σ₀).app d v)).symm.trans e)

include hdisj in
/-- **The joint restriction is fibred in isofibrations.** -/
theorem isIsofibration_fibreMap_keepPair (hp : IsCoCartesianFibration p)
    [InnerFibration (correspondenceFamily.proj ω β p)]
    [InnerFibration (correspondenceFamily.proj ω₁ β₁ p)]
    [InnerFibration (correspondenceFamily.proj ω₂ β₂ p)]
    [InnerFibration (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)] (s : (nerve O) _⦋0⦌) :
    InfinityCat.IsIsofibration (fibreMap (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
      (keepPair_proj ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂) s) := by
  have hK : InnerFibration (keptPairs.proj (Φ₁ := Φ₁) (Φ₂ := Φ₂) (ω₁ := ω₁) (β₁ := β₁)
      (ω₂ := ω₂) (β₂ := β₂) p) :=
    ⟨innerFibrations.comp_mem _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip InnerFibration.mem)
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem)⟩
  have hM : InnerFibration (fibreMap (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
      (keepPair_proj ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂) s) :=
    innerFibration_fibreMap_of_comp _ _ s
  have := hp.1
  have : Quasicategory (tupleFibre ω β p s) :=
    quasicategory_fibre (correspondenceFamily.proj ω β p) _
  have : Quasicategory (fibre (keptPairs.proj (Φ₁ := Φ₁) (Φ₂ := Φ₂) (ω₁ := ω₁) (β₁ := β₁)
      (ω₂ := ω₂) (β₂ := β₂) p) s : SSet.{w}) := quasicategory_fibre _ _
  refine ⟨inferInstance, inferInstance, hM, fun x y f hf => ?_⟩
  let P₁ := pairsFirst (correspondenceFamily.proj ω₁ β₁ p) (correspondenceFamily.proj ω₂ β₂ p)
    (nerveMap Φ₁) (nerveMap Φ₂) s
  let P₂ := pairsSecond (correspondenceFamily.proj ω₁ β₁ p) (correspondenceFamily.proj ω₂ β₂ p)
    (nerveMap Φ₁) (nerveMap Φ₂) s
  obtain ⟨v, rfl⟩ := exists_toFibre_eq x
  obtain ⟨u₁, hu₁⟩ := exists_toFibre_eq (σ₀ := (s ⋙ Φ₁ : ComposableArrows O₁ 0)) (P₁.app _ y)
  obtain ⟨u₂, hu₂⟩ := exists_toFibre_eq (σ₀ := (s ⋙ Φ₂ : ComposableArrows O₂ 0)) (P₂.app _ y)
  have hn₁ : ∀ {d} (v : (vertexSections ω β p s).obj d), P₁.app d
      ((fibreMap (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
        (keepPair_proj ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂) s).app d ((toFibre ω β p s).app d v)) =
      (toFibre ω₁ β₁ p (s ⋙ Φ₁)).app d
        ((keepSections ι₁ p α₁ hω₁ hβ₁ s).app d v) := fun {d} v => pairsFirst_fibreMap
    (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
    (keepPair_proj ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂) (pullback.lift_snd _ _ _) s
    (toA := toFibre ω β p s)
    (R := keepSections ι₁ p α₁ hω₁ hβ₁ s ≫ toFibre ω₁ β₁ p (s ⋙ Φ₁))
    (fun {_} v => pairs_toFibre_eq p ι₁ α₁ hω₁ hβ₁ s v) v
  have hn₂ : ∀ {d} (v : (vertexSections ω β p s).obj d), P₂.app d
      ((fibreMap (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
        (keepPair_proj ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂) s).app d ((toFibre ω β p s).app d v)) =
      (toFibre ω₂ β₂ p (s ⋙ Φ₂)).app d
        ((keepSections ι₂ p α₂ hω₂ hβ₂ s).app d v) := fun {d} v => pairsSecond_fibreMap
    (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
    (keepPair_proj ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
    ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)) s
    (toA := toFibre ω β p s)
    (R := keepSections ι₂ p α₂ hω₂ hβ₂ s ≫ toFibre ω₂ β₂ p (s ⋙ Φ₂))
    (fun {_} v => pairs_toFibre_eq p ι₂ α₂ hω₂ hβ₂ s v) v
  obtain ⟨γ₁, hγ₁, hγf₁⟩ := exists_toFibre_homMk_eq ((f.map P₁).ofEq (hn₁ v) hu₁.symm)
    ⟨(hf.some.map P₁).ofEq rfl⟩
  obtain ⟨γ₂, hγ₂, hγf₂⟩ := exists_toFibre_homMk_eq ((f.map P₂).ofEq (hn₂ v) hu₂.symm)
    ⟨(hf.some.map P₂).ofEq rfl⟩
  have : Mono (partPoints.keep ι₁ α₁ hω₁ (constantChain s 0)) := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 (keep_app_injective ι₁ α₁ hω₁ _ d)
  have : Mono (partPoints.keep ι₂ α₂ hω₂ (constantChain s 0)) := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 (keep_app_injective ι₂ α₂ hω₂ _ d)
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w} 0
  obtain ⟨v', δ, hδ, hδ₁, hδ₂⟩ := exists_lift_invertible_pair hp
    (fun d a b => keep_app_ne ι₁ ι₂ α₁ hω₁ α₂ hω₂ hdisj _ d a b)
    (show keepPoints ι₁ α₁ hω₁ s 0 ▷ _ ≫ _ = _ by
      rw [whiskerRight_fst_assoc]
      exact congrArg (fst _ _ ≫ ·) (keepPoints_base ι₁ α₁ hω₁ hβ₁ s 0))
    (whiskerLeft_keepSections ι₁ p α₁ hω₁ hβ₁ s)
    (show keepPoints ι₂ α₂ hω₂ s 0 ▷ _ ≫ _ = _ by
      rw [whiskerRight_fst_assoc]
      exact congrArg (fst _ _ ≫ ·) (keepPoints_base ι₂ α₂ hω₂ hβ₂ s 0))
    (whiskerLeft_keepSections ι₂ p α₂ hω₂ hβ₂ s) v γ₁ hγ₁ γ₂ hγ₂
  have hv₁ : (keepSections ι₁ p α₁ hω₁ hβ₁ s).app _ v' = u₁ := (congrArg _ δ.tgt_eq.symm).trans
    ((δ_naturality_apply _ 0 δ.edge).trans ((congrArg _ hδ₁).trans γ₁.tgt_eq))
  have hv₂ : (keepSections ι₂ p α₂ hω₂ hβ₂ s).app _ v' = u₂ := (congrArg _ δ.tgt_eq.symm).trans
    ((δ_naturality_apply _ 0 δ.edge).trans ((congrArg _ hδ₂).trans γ₂.tgt_eq))
  have hc : (fibreMap (keepPair ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
      (keepPair_proj ι₁ ι₂ p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂) s).app _
        ((toFibre ω β p s).app _ v') = y :=
    fibrePairs_ext _ _ _ _ s ((hn₁ v').trans ((congrArg _ hv₁).trans hu₁))
      ((hn₂ v').trans ((congrArg _ hv₂).trans hu₂))
  obtain ⟨e, he, hef⟩ := exists_invertible_over _ (δ.map (toFibre ω β p s)) ⟨hδ.some.map _⟩
    rfl hc (((δ.map (toFibre ω β p s)).map _).ofEq rfl hc) f rfl
    (homMk_eq_of_pairs _ _ _ _ s _ f
      (homMk_eq_of_ofEq _ _ (hn₁ v) hu₁.symm (γ₁.map (toFibre ω₁ β₁ p (s ⋙ Φ₁))) _
        ((hn₁ δ.edge).trans (congrArg _ hδ₁)) rfl hγf₁)
      (homMk_eq_of_ofEq _ _ (hn₂ v) hu₂.symm (γ₂.map (toFibre ω₂ β₂ p (s ⋙ Φ₂))) _
        ((hn₂ δ.edge).trans (congrArg _ hδ₂)) rfl hγf₂))
  exact ⟨_, e, he, hef⟩

end LanglandsTheory

end

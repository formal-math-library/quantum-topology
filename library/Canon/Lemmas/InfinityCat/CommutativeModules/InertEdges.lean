import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.CommutativeModules.PieceCones
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalDetection

/-!
# Inert arrows of labelled maps go to coCartesian edges

Over a symmetric monoidal infinity-category, a map on a class of labelled semi-inert maps over
the targets carries every inert arrow that keeps the labels to a coCartesian edge as soon as it
does so for the inert arrows of pure maps at one position and for the basic pieces: at each point
of the target the arrow is a basic piece followed by an arrow of pure maps (compare Lurie,
*Higher algebra*, proof of Lemma 3.4.3.3).

## Main results

* `InfinityCat.LabelledSemiInert.isCoCartesianEdge_of_isInertHom`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} {I : LabelledSemiInert σ → Prop}
  {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- An identity of the chain fixes every point. -/
theorem map_apply_self {i : Fin (n + 1)} (h : i ⟶ i) (x : Fin (σ.obj i).card) :
    σ.map h x = some x := by
  rw [Subsingleton.elim h (𝟙 i), σ.map_id]
  rfl

/-- A basic piece with a chosen point, followed by the map to that point. -/
theorem exists_point
    (hlev : ∀ {p y : LabelledSemiInert σ}, SemiInertOver.lev p.base = SemiInertOver.lev y.base →
      (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) → I y → I p)
    (hnull : ∀ p : LabelledSemiInert σ, SemiInertOver.IsNull p.base → I p)
    (b : ObjectProperty.FullSubcategory I) (i : Fin b.obj.base.obj.right.card) :
    ∃ (P : ObjectProperty.FullSubcategory I) (h : b ⟶ P), IsPure P.obj ∧ IsInertHom h.hom ∧
      P.obj.base.obj.right = FinPtd.of 1 ∧
      ComposableArrows.mk₁ h.hom.toHom.hom.right =
        (NFin.rho.{u} b.obj.base.obj.right.card i).edge := by
  obtain ⟨c, hc, -⟩ := existsUnique_kept (a := b.obj) i
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hc
  let Q : LabelledSemiInert σ := basicObj c
  let r : Q.base.obj.right ⟶ FinPtd.of.{u} 1 := FinPtd.rho.{u} Q.base.obj.right.card j
  have hr : ∀ x z, r x = some z → x = j := fun x z h ↦ by
    by_contra hne
    exact absurd (h.symm.trans (if_neg hne)) (by simp)
  have hrj : r j = some (0 : Fin 1) := if_pos rfl
  let P : LabelledSemiInert σ := (ofSemiInert σ).obj
    (⟨{ left := Q.base.obj.left, right := FinPtd.of.{u} 1, hom := Q.base.obj.hom ≫ r },
      fun x y hxy hne ↦ by
        obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨x', hx, hx'⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨y', hy, hy'⟩ := Option.bind_eq_some_iff.1 (hxy.symm.trans hz)
        refine Q.base.property x y ?_ (by rw [hx]; simp)
        rw [hx, hy, hr _ _ hx', hr _ _ hy']⟩ : SemiInertOver σ)
  have hP : I P := hlev (y := Q) rfl (fun hn x ↦ by
    change (Q.base.obj.hom x).bind r = none
    rw [hn x]
    rfl) (mem_basicObj hlev hnull b.property c)
  let t : Q ⟶ P := (ofSemiInert σ).map (ObjectProperty.homMk
    { left := 𝟙 _
      right := r
      w := (congrArg (· ≫ _) (σ.map_id _)).trans (Category.id_comp _) })
  have ht : IsInertHom t := ⟨fun z ↦ ⟨j, hrj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)),
    fun x hx ↦ hr x z hx⟩, fun _ _ _ ↦ rfl, Or.inl rfl⟩
  refine ⟨⟨P, hP⟩, ObjectProperty.homMk (basicArrow c ≫ t), fun _ ↦ rfl,
    (isInertHom_basicArrow c).comp ht, rfl, ?_⟩
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine funext fun (x : Fin b.obj.base.obj.right.card) ↦ ?_
  change ((basicArrow c).toHom.hom.right x).bind r =
    if x = i then some (0 : Fin 1) else none
  by_cases hx : x = i
  · subst hx
    rw [hj, if_pos rfl]
    exact hrj
  · rw [if_neg hx]
    refine Option.bind_eq_none_iff.2 fun x' hx' ↦ ?_
    refine if_neg fun e ↦ hx ?_
    exact ((isInertHom_basicArrow c).isInert j).unique (hx'.trans (congrArg some e)) hj

/-- **Inert arrows that keep the labels go to coCartesian edges.** -/
theorem isCoCartesianEdge_of_isInertHom [IsSymmetricMonoidal q]
    (hlev : ∀ {p y : LabelledSemiInert σ}, SemiInertOver.lev p.base = SemiInertOver.lev y.base →
      (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) → I y → I p)
    (hnull : ∀ p : LabelledSemiInert σ, SemiInertOver.IsNull p.base → I p)
    {F : nerve (ObjectProperty.FullSubcategory I) ⟶ C}
    (hFq : F ≫ q = nerveMap (ObjectProperty.ι I) ≫ target σ)
    (hpure : ∀ (a b : ObjectProperty.FullSubcategory I) (g : a ⟶ b), IsPure a.obj → IsPure b.obj →
      SemiInertOver.lev a.obj.base = SemiInertOver.lev b.obj.base →
        FinPtd.IsInert g.hom.toHom.hom.right →
          IsCoCartesianEdge q (F.app _ (nerve.edgeMk g).edge))
    (hbasic : ∀ (a : ObjectProperty.FullSubcategory I) (c : BasicIndex a.obj), ¬ IsPure a.obj →
      c.IsKept → IsCoCartesianEdge q (F.app _ (nerve.edgeMk (ObjectProperty.homMk (basicArrow c) :
        a ⟶ ⟨basicObj c, mem_basicObj hlev hnull a.property c⟩)).edge))
    {a b : ObjectProperty.FullSubcategory I} (g : a ⟶ b) (hg : IsInertHom g.hom) :
    IsCoCartesianEdge q (F.app _ (nerve.edgeMk g).edge) := by
  have hinner : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have key : ∀ {x P : ObjectProperty.FullSubcategory I} (k : x ⟶ P), IsPure P.obj →
      P.obj.base.obj.right = FinPtd.of 1 → IsInertHom k.hom →
        IsCoCartesianEdge q (F.app _ (nerve.edgeMk k).edge) := by
    intro x P k hP h₁ hk
    have hsub : ∀ s s' : Fin P.obj.base.obj.right.card, s = s' := by
      rw [h₁]
      exact fun s s' ↦ Subsingleton.elim (α := Fin 1) s s'
    obtain ⟨z₀⟩ : Nonempty (Fin P.obj.base.obj.right.card) := by
      rw [h₁]
      exact ⟨(0 : Fin 1)⟩
    obtain ⟨w, hw, hw'⟩ := hk.isInert z₀
    by_cases hx : IsPure x.obj
    · exact hpure x P k hx hP
        ((hx w).symm.trans ((hk.label_eq w z₀ hw).trans (hP z₀))) hk.isInert
    obtain ⟨c, hc, -⟩ := existsUnique_kept (a := x.obj) w
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hc
    have hcb := isInertHom_basicArrow c
    have hl : SemiInertOver.lev (basicObj c).base = SemiInertOver.lev P.obj.base :=
      ((hcb.label_eq w j hj).symm.trans (hk.label_eq w z₀ hw)).trans (hP z₀)
    obtain ⟨t, ht⟩ := (isPiece_basicArrow c).exists_fac k.hom hP hl.le (fun z hz hn ↦ by
      by_contra hne
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hne
      rw [hw' z (hs.trans (congrArg some (hsub s z₀))), hj] at hn
      exact absurd hn (by simp)) (fun i hi ↦ by
      rcases hv : σ.map (homOfLE hl.le) i with _ | i'
      · rfl
      change P.obj.base.obj.hom i' = none
      rcases hk.lev_eq_or_isNull with e | hN
      · by_contra hne
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, σ.map k.hom.toHom.hom.left i₀ = some i' := by
          have key : ∀ {l l' : Fin (n + 1)} (φ : l ⟶ l'), l = l' → ∀ y : Fin (σ.obj l').card,
              ∃ z, σ.map φ z = some y := by
            rintro l _ φ rfl y
            exact ⟨y, map_apply_self φ y⟩
          exact key _ e i'
        have hb := bind_hom k.hom i₀
        rw [hi₀] at hb
        obtain ⟨v, hv₁, hv₂⟩ := Option.bind_eq_some_iff.1
          (hb.symm.trans (hs.trans (congrArg some (hsub s z₀))))
        obtain rfl := hw' v hv₂
        have hne' : (basicArrow c).toHom.hom.right v ≠ none := hc
        obtain rfl := eq_image_of_ne_none hv₁ hne'
        have himg : x.obj.base.obj.hom i = none :=
          (basicObj_hom_eq_none_iff (BasicIndex.image
            fun hN : SemiInertOver.IsNull x.obj.base ↦
              Option.some_ne_none v (hv₁.symm.trans (hN i₀))) i).1 hi
        have h₂ : σ.map k.hom.toHom.hom.left i = some i' :=
          (congrArg (fun φ ↦ σ.map φ i) (Subsingleton.elim k.hom.toHom.hom.left
            (homOfLE hl.le))).trans hv
        obtain rfl : i₀ = i := by
          have inj : ∀ {l l' : Fin (n + 1)} (φ : l ⟶ l'), l = l' →
              ∀ y y' z, σ.map φ y = some z → σ.map φ y' = some z → y = y' := by
            rintro l _ φ rfl y y' z hy hy'
            exact Option.some.inj ((map_apply_self φ y).symm.trans
              ((hy.trans hy'.symm).trans (map_apply_self φ y')))
          exact inj _ e _ _ _ hi₀ h₂
        exact absurd (hv₁.symm.trans himg) (by simp)
      · exact hN i')
    have htw : t.toHom.hom.right j = some z₀ := by
      have e := congrArg (fun φ : x.obj ⟶ P.obj ↦ φ.toHom.hom.right w) ht
      change ((basicArrow c).toHom.hom.right w).bind t.toHom.hom.right = _ at e
      rw [hj] at e
      exact e.trans hw
    have htin : FinPtd.IsInert t.toHom.hom.right := fun s ↦ by
      obtain rfl := hsub z₀ s
      refine ⟨j, htw, fun q' hq' ↦ ?_⟩
      obtain ⟨w', hw₁, -⟩ := hcb.isInert q'
      have e := congrArg (fun φ : x.obj ⟶ P.obj ↦ φ.toHom.hom.right w') ht
      change ((basicArrow c).toHom.hom.right w').bind t.toHom.hom.right = _ at e
      rw [hw₁, Option.bind_some, hq'] at e
      obtain rfl := hw' w' e.symm
      exact Option.some.inj (hw₁.symm.trans hj)
    let Q : ObjectProperty.FullSubcategory I := ⟨basicObj c, mem_basicObj hlev hnull x.property c⟩
    let e₁ : x ⟶ Q := ObjectProperty.homMk (basicArrow c)
    let e₂ : Q ⟶ P := ObjectProperty.homMk t
    have hT := (Classical.choice ((nerve.nonempty_compStruct_iff e₁ e₂ k).2
      (ObjectProperty.hom_ext _ ht))).map F
    have h := IsCoCartesianEdge.comp_triangle hinner hT.simplex
      (hT.d₂.symm ▸ hbasic x c hx (isKept_iff.2 ⟨w, hc⟩))
      (hT.d₀.symm ▸ hpure Q P e₂ (fun _ ↦ rfl) hP hl htin)
    exact Eq.mp (congrArg (IsCoCartesianEdge q) hT.d₁) h
  refine IsSymmetricMonoidal.isCoCartesianEdge_of_points (q := q) (n := b.obj.base.obj.right.card)
    ((nerve.edgeMk g).map F) ((congrArg (fun φ ↦ φ.app (op ⦋0⦌) (nerveEquiv.symm b)) hFq).trans
      (ComposableArrows.ext₀ rfl)) fun i ↦ ?_
  obtain ⟨P, h, hP, hh, h₁, hr⟩ := exists_point hlev hnull b i
  refine ⟨_, (nerve.edgeMk h).map F, (nerve.edgeMk (g ≫ h)).map F, key h hP h₁ hh,
    key (g ≫ h) hP h₁ (hg.comp hh), ?_,
    ⟨(Classical.choice ((nerve.nonempty_compStruct_iff g h (g ≫ h)).2 rfl)).map F⟩⟩
  refine (congrArg (fun φ ↦ φ.app (op ⦋1⦌) (nerve.edgeMk h).edge) hFq).trans (Eq.trans ?_ hr)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat.LabelledSemiInert

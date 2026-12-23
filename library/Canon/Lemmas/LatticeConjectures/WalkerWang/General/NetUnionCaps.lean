import Canon.Lemmas.LatticeConjectures.Modular.HexagonStack
import Canon.Lemmas.LatticeConjectures.Modular.ShuffleCaps
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# The caps of an interleaved word

The caps on the corners and on the root side of an interleaved word are those of its two parts,
once the partners of the points are interleaved too; interleavings are unitary.

## Main results

* `LatticeConjectures.Modular.exists_shuffle_rimCap`,
  `LatticeConjectures.Modular.exists_shuffle_bundleCap`.
* `LatticeConjectures.Modular.IsShuffle.unitary`.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ : α → α}

/-- Interleavings are unitary when the braiding is. -/
theorem IsShuffle.unitary [BraidedCategory T.Obj]
    (hβ : ∀ X Y : T.Obj, adjointHom (β_ X Y).hom = (β_ X Y).inv) {obj : α → T.Obj}
    {l r w : List α} {h : wordObj obj l ⊗ wordObj obj r ⟶ wordObj obj w}
    (s : IsShuffle obj l r w h) : h ≫ adjointHom h = 𝟙 _ ∧ adjointHom h ≫ h = 𝟙 _ := by
  induction s with
  | nil =>
    exact ⟨(congrArg (_ ≫ ·) (adjointHom_leftUnitor _)).trans (λ_ (𝟙_ T.Obj)).hom_inv_id,
      (congrArg (· ≫ _) (adjointHom_leftUnitor _)).trans (λ_ (𝟙_ T.Obj)).inv_hom_id⟩
  | left x _ ih =>
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_associator_hom, Category.assoc,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, ih.1,
      ih.2, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
    exact ⟨trivial, rfl⟩
  | @right x l r w h _ ih =>
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight, hβ,
      adjointHom_associator_hom, adjointHom_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, ih.1, ih.2,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
    exact ⟨trivial, rfl⟩

variable (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The nested caps of an interleaved word against the interleaved partners in front of two
interleaved words. -/
theorem exists_shuffle_nestedCap_aux [BraidedCategory T.Obj] {l r w : List α}
    {h : pointsObj T pt l ⊗ pointsObj T pt r ⟶ pointsObj T pt w}
    (s : IsShuffle (fun a => pointObj T (pt a)) l r w h) :
    ∀ {la ra acc : List α} {ha : pointsObj T pt la ⊗ pointsObj T pt ra ⟶ pointsObj T pt acc},
      IsShuffle (fun a => pointObj T (pt a)) la ra acc ha →
      ∃ H : pointsObj T pt ((l.map σ).reverseAux la) ⊗ pointsObj T pt ((r.map σ).reverseAux ra) ⟶
          pointsObj T pt ((w.map σ).reverseAux acc),
        IsShuffle (fun a => pointObj T (pt a)) _ _ _ H ∧
        (h ⊗ₘ H) ≫ nestedCap hσ w acc =
          ((α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫
              (β_ (pointsObj T pt ((l.map σ).reverseAux la)) (pointsObj T pt r)).inv ▷ _ ≫
                (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
            (nestedCap hσ l la ⊗ₘ nestedCap hσ r ra) ≫ ha := by
  induction s with
  | nil =>
    intro la ra acc ha hs
    refine ⟨ha, hs, ?_⟩
    change ((λ_ (𝟙_ T.Obj)).hom ⊗ₘ ha) ≫ (λ_ (pointsObj T pt acc)).hom =
      ((α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (β_ (pointsObj T pt la) (𝟙_ T.Obj)).inv ▷ _ ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
          ((λ_ (pointsObj T pt la)).hom ⊗ₘ (λ_ (pointsObj T pt ra)).hom) ≫ ha
    simp only [braiding_inv_tensorUnit_right, tensorHom_def]
    monoidal
  | @left x l r w h s ih =>
    intro la ra acc ha hs
    obtain ⟨H, hH, e⟩ := ih (hs.left (σ x))
    refine ⟨H, hH, ?_⟩
    refine Eq.trans ?_ (nested_left_step (capAt hσ x) (nestedCap hσ l (σ x :: la))
      (nestedCap hσ r ra) ha)
    refine Eq.trans ?_ (congrArg (fun k => (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      pointObj T (pt x) ◁ k ≫ (α_ _ _ _).inv ≫ capAt hσ x ▷ _ ≫ (λ_ _).hom) e)
    change (((α_ _ _ _).hom ≫ pointObj T (pt x) ◁ h) ⊗ₘ H) ≫ (α_ _ _ _).hom ≫
      pointObj T (pt x) ◁ nestedCap hσ w (σ x :: acc) ≫ (α_ _ _ _).inv ≫ capAt hσ x ▷ _ ≫
        (λ_ _).hom = _
    simp only [tensorHom_def]
    monoidal
  | @right x l r w h s ih =>
    intro la ra acc ha hs
    obtain ⟨H, hH, e⟩ := ih (hs.right (σ x))
    refine ⟨H, hH, ?_⟩
    refine Eq.trans ?_ (nested_right_step (capAt hσ x) (nestedCap hσ l la)
      (nestedCap hσ r (σ x :: ra)) ha)
    refine Eq.trans ?_ (congrArg (fun k => ((α_ (pointsObj T pt l) (pointObj T (pt x))
        (pointsObj T pt r)).inv ≫ (β_ (pointsObj T pt l) (pointObj T (pt x))).hom ▷ _ ≫
          (α_ _ _ _).hom) ▷ _ ≫ (α_ _ _ _).hom ≫
      pointObj T (pt x) ◁ k ≫ (α_ _ _ _).inv ≫ capAt hσ x ▷ _ ≫ (λ_ _).hom) e)
    change (((α_ _ _ _).inv ≫ (β_ (pointsObj T pt l) (pointObj T (pt x))).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ pointObj T (pt x) ◁ h) ⊗ₘ H) ≫ (α_ _ _ _).hom ≫
      pointObj T (pt x) ◁ nestedCap hσ w (σ x :: acc) ≫ (α_ _ _ _).inv ≫ capAt hσ x ▷ _ ≫
        (λ_ _).hom = _
    simp only [tensorHom_def]
    monoidal

/-- **The nested caps of an interleaved word** are those of the two parts, nested. -/
theorem exists_shuffle_nestedCap [BraidedCategory T.Obj] {l r w : List α}
    {h : pointsObj T pt l ⊗ pointsObj T pt r ⟶ pointsObj T pt w}
    (s : IsShuffle (fun a => pointObj T (pt a)) l r w h) :
    ∃ H : pointsObj T pt (l.map σ).reverse ⊗ pointsObj T pt (r.map σ).reverse ⟶
        pointsObj T pt (w.map σ).reverse,
      IsShuffle (fun a => pointObj T (pt a)) _ _ _ H ∧
      ((h ⊗ₘ ((β_ _ _).inv ≫ H)) ≫ nestedCap hσ w [] : _ ⟶ 𝟙_ T.Obj) =
        (α_ _ _ (pointsObj T pt (r.map σ).reverse ⊗ pointsObj T pt (l.map σ).reverse)).hom ≫
          pointsObj T pt l ◁ ((α_ _ _ _).inv ≫ nestedCap hσ r [] ▷ _ ≫ (λ_ _).hom) ≫
            nestedCap hσ l [] := by
  obtain ⟨H, hH, e⟩ := exists_shuffle_nestedCap_aux hσ s (IsShuffle.nil)
  refine ⟨H, hH, ?_⟩
  refine Eq.trans ?_ (nested_swap (nestedCap hσ l []) (nestedCap hσ r []))
  refine Eq.trans ?_ (congrArg (fun k => (pointsObj T pt l ⊗ pointsObj T pt r) ◁
    (β_ (pointsObj T pt (l.map σ).reverse) (pointsObj T pt (r.map σ).reverse)).inv ≫ k) e)
  exact (whiskerLeft_comp_tensorHom_assoc _ _ _ _).symm

/-- **The caps on a corner of an interleaved word** are paired, the bottom sheet braided by the
reversed braiding. -/
theorem exists_shuffle_rimCap (B : T.Braiding) {l r w : List α}
    {h : pointsObj T pt l ⊗ pointsObj T pt r ⟶ pointsObj T pt w}
    (s : letI := B.braidedCategory
      @IsShuffle _ _ _ _ (reverseBraiding T.Obj) (fun a => pointObj T (pt a)) l r w h) :
    letI := B.braidedCategory
    ∃ H : pointsObj T pt (l.map σ) ⊗ pointsObj T pt (r.map σ) ⟶ pointsObj T pt (w.map σ),
      IsShuffle (fun a => pointObj T (pt a)) _ _ _ H ∧
      (tensor T.Obj).map (X := (pointsObj T pt l, pointsObj T pt (l.map σ)) ⊗
          (pointsObj T pt r, pointsObj T pt (r.map σ)))
          (Y := (pointsObj T pt w, pointsObj T pt (w.map σ))) (h, H) ≫ rimCap hσ B w =
        pairCap (rimCap hσ B l) (rimCap hσ B r) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  induction s with
  | nil =>
    refine ⟨(λ_ (𝟙_ T.Obj)).hom, .nil, ?_⟩
    change (tensor T.Obj).map (λ_ (𝟙_ (T.Obj × T.Obj))).hom ≫ η (tensor T.Obj) =
      pairCap (η (tensor T.Obj)) (η (tensor T.Obj))
    rw [pairCap, tensorHom_def, Category.assoc, leftUnitor_naturality, ← cancel_epi
      ((tensor T.Obj).map (λ_ (𝟙_ (T.Obj × T.Obj))).inv), ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp,
      ← reassoc_of% Functor.OplaxMonoidal.left_unitality (F := tensor T.Obj)]
    simp
  | @left x l r w h s ih =>
    obtain ⟨H, hH, e⟩ := ih
    refine ⟨_, hH.left (σ x), ?_⟩
    let k : T.Obj × T.Obj := (pointObj T (pt x), pointObj T (pt (σ x)))
    change (tensor T.Obj).map ((α_ k (pointsObj T pt l, pointsObj T pt (l.map σ))
        (pointsObj T pt r, pointsObj T pt (r.map σ))).hom ≫
      k ◁ ((h, H) : (pointsObj T pt l, pointsObj T pt (l.map σ)) ⊗
        (pointsObj T pt r, pointsObj T pt (r.map σ)) ⟶
          (pointsObj T pt w, pointsObj T pt (w.map σ)))) ≫
      pairCap (k' := k) (foldCap hσ B x) (rimCap hσ B w) =
        pairCap (pairCap (k' := k) (foldCap hσ B x) (rimCap hσ B l)) (rimCap hσ B r)
    rw [Functor.map_comp, Category.assoc, map_whiskerLeft_pairCap, e, pairCap_assoc]
  | @right x l r w h s ih =>
    obtain ⟨H, hH, e⟩ := ih
    refine ⟨_, hH.right (σ x), ?_⟩
    let k : T.Obj × T.Obj := (pointObj T (pt x), pointObj T (pt (σ x)))
    refine Eq.trans ?_ (map_shift_pairCap (p := (pointsObj T pt l, pointsObj T pt (l.map σ)))
      (q := k) (r := (pointsObj T pt r, pointsObj T pt (r.map σ))) (rimCap hσ B l) (foldCap hσ B x)
      (rimCap hσ B r))
    rw [← e, ← map_whiskerLeft_pairCap, ← Functor.map_comp_assoc]
    refine congrArg (fun f => (tensor T.Obj).map f ≫ _) (Prod.ext ?_ ?_)
    · simp [shift, crossing, k]
      rfl
    · simp [shift, crossing, k]

/-- **The caps on the root side of an interleaved word** are those of the two parts, nested. -/
theorem exists_shuffle_bundleCap (B : T.Braiding) {l r w : Bool → List α}
    {hb : pointsObj T pt (l false) ⊗ pointsObj T pt (r false) ⟶ pointsObj T pt (w false)}
    {ht : pointsObj T pt (l true) ⊗ pointsObj T pt (r true) ⟶ pointsObj T pt (w true)}
    (sb : letI := B.braidedCategory
      @IsShuffle _ _ _ _ (reverseBraiding T.Obj) (fun a => pointObj T (pt a)) (l false) (r false)
        (w false) hb)
    (st : letI := B.braidedCategory
      IsShuffle (fun a => pointObj T (pt a)) (l true) (r true) (w true) ht) :
    letI := B.braidedCategory
    ∃ Hb : pointsObj T pt ((l false).map σ).reverse ⊗ pointsObj T pt ((r false).map σ).reverse ⟶
        pointsObj T pt ((w false).map σ).reverse,
    ∃ Ht : pointsObj T pt ((l true).map σ).reverse ⊗ pointsObj T pt ((r true).map σ).reverse ⟶
        pointsObj T pt ((w true).map σ).reverse,
      @IsShuffle _ _ _ _ (reverseBraiding T.Obj) (fun a => pointObj T (pt a)) _ _ _ Hb ∧
      IsShuffle (fun a => pointObj T (pt a)) _ _ _ Ht ∧
      ((μ (tensor T.Obj) _ _ ≫ (tensor T.Obj).map
          (X := (pointsObj T pt (l false), pointsObj T pt (l true)) ⊗
            (pointsObj T pt (r false), pointsObj T pt (r true)))
          (Y := (pointsObj T pt (w false), pointsObj T pt (w true))) (hb, ht)) ⊗ₘ
        (tensor T.Obj).map
          (X := (pointsObj T pt ((r false).map σ).reverse,
              pointsObj T pt ((r true).map σ).reverse) ⊗
            (pointsObj T pt ((l false).map σ).reverse, pointsObj T pt ((l true).map σ).reverse))
          (Y := (pointsObj T pt ((w false).map σ).reverse,
            pointsObj T pt ((w true).map σ).reverse))
          ((@BraidedCategory.braiding _ _ _ (reverseBraiding T.Obj) _ _).inv ≫ Hb,
            (β_ _ _).inv ≫ Ht)) ≫ bundleCap hσ B w =
        ((tensor T.Obj).obj (pointsObj T pt (l false), pointsObj T pt (l true)) ⊗
            (tensor T.Obj).obj (pointsObj T pt (r false), pointsObj T pt (r true))) ◁
            δ (tensor T.Obj) _ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ ((α_ _ _ _).inv ≫ bundleCap hσ B r ▷ _ ≫ (λ_ _).hom) ≫ bundleCap hσ B l := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨Hb, hHb, eb⟩ :=
    @exists_shuffle_nestedCap _ _ _ T α pt σ hσ (reverseBraiding T.Obj) _ _ _ _ sb
  obtain ⟨Ht, hHt, et⟩ := exists_shuffle_nestedCap hσ st
  refine ⟨Hb, Ht, hHb, hHt, ?_⟩
  have key := nested_tensor_caps
    (g := ((hb, ht) : (pointsObj T pt (l false), pointsObj T pt (l true)) ⊗
            (pointsObj T pt (r false), pointsObj T pt (r true)) ⟶
          (pointsObj T pt (w false), pointsObj T pt (w true))))
    (g' := (((@BraidedCategory.braiding _ _ _ (reverseBraiding T.Obj) _ _).inv ≫ Hb,
            (β_ _ _).inv ≫ Ht) :
        (pointsObj T pt ((r false).map σ).reverse, pointsObj T pt ((r true).map σ).reverse) ⊗
            (pointsObj T pt ((l false).map σ).reverse, pointsObj T pt ((l true).map σ).reverse) ⟶
          (pointsObj T pt ((w false).map σ).reverse, pointsObj T pt ((w true).map σ).reverse)))
    (W := (pointsObj T pt (r false), pointsObj T pt (r true)))
    (W' := (pointsObj T pt (l false), pointsObj T pt (l true)))
    (R := (pointsObj T pt ((r false).map σ).reverse, pointsObj T pt ((r true).map σ).reverse))
    (R' := (pointsObj T pt ((l false).map σ).reverse, pointsObj T pt ((l true).map σ).reverse))
    (c'' := ((nestedCap hσ (w false) [], nestedCap hσ (w true) []) :
      (pointsObj T pt (w false), pointsObj T pt (w true)) ⊗
        (pointsObj T pt ((w false).map σ).reverse, pointsObj T pt ((w true).map σ).reverse) ⟶
          𝟙_ (T.Obj × T.Obj)))
    ((nestedCap hσ (r false) [], nestedCap hσ (r true) []) : _ ⟶ 𝟙_ (T.Obj × T.Obj))
    ((nestedCap hσ (l false) [], nestedCap hσ (l true) []) : _ ⟶ 𝟙_ (T.Obj × T.Obj))
    (Prod.ext (by dsimp; simp only [Iso.prod_hom, Iso.prod_inv]; exact eb)
      (by dsimp; simp only [Iso.prod_hom, Iso.prod_inv]; exact et))
  unfold bundleCap
  with_reducible exact key

end LatticeConjectures.Modular

import Canon.Lemmas.LatticeConjectures.Modular.WordProduct
import Canon.Lemmas.LatticeConjectures.Modular.HexagonStack
import Canon.Lemmas.LatticeConjectures.Modular.ShuffleCaps
import Canon.Lemmas.LatticeConjectures.Modular.VisitKink
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# Two layers folded over a rim

Two layers of labels `s` and `t` folded over a corner are the sum over the channels of the points
of the folded channel.

## Main results

* `LatticeConjectures.Modular.pairCap_interchange`: caps of two layers are the layers of caps.
* `LatticeConjectures.Modular.pairCap_foldCap_eq_sum`: the two layers of one point.
* `LatticeConjectures.Modular.pairCap_rimCap_eq_sum`: the two layers of a word.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace LatticeConjectures.Modular

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q r s p' q' : C × C}

/-- Two caps after a change of the words are the caps of the changed words. -/
theorem pairCap_map (f : p ⟶ p') (g : q ⟶ q') (κ' : (tensor C).obj p' ⟶ 𝟙_ C)
    (κ : (tensor C).obj q' ⟶ 𝟙_ C) :
    (tensor C).map (f ⊗ₘ g) ≫ pairCap κ' κ =
      pairCap ((tensor C).map f ≫ κ') ((tensor C).map g ≫ κ) := by
  rw [pairCap, pairCap, ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc]

/-- Caps of two layers are the layers of caps. -/
theorem pairCap_interchange (κp : (tensor C).obj p ⟶ 𝟙_ C) (κq : (tensor C).obj q ⟶ 𝟙_ C)
    (κr : (tensor C).obj r ⟶ 𝟙_ C) (κs : (tensor C).obj s ⟶ 𝟙_ C) :
    (tensor C).map (interchange p q r s) ≫ pairCap (pairCap κp κr) (pairCap κq κs) =
      pairCap (pairCap κp κq) (pairCap κr κs) := by
  have h1 : (tensor C).map (α_ p r (q ⊗ s)).inv ≫ pairCap (pairCap κp κr) (pairCap κq κs) =
      pairCap κp (pairCap κr (pairCap κq κs)) := by
    rw [← pairCap_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have h2 := map_shift_pairCap κq κr κs
  simp only [interchange, Functor.map_comp, Category.assoc, h1]
  rw [← id_tensorHom, pairCap_map, CategoryTheory.Functor.map_id, Category.id_comp, h2,
    pairCap_assoc]

/-- Two folds whose sheets change places, the top one over, are the nested folds. -/
theorem cross_nested_cap {A A' B B' : C} (e : A' ⊗ A ⟶ 𝟙_ C) (e' : B' ⊗ B ⟶ 𝟙_ C) :
    (β_ B A).inv ▷ (A' ⊗ B') ≫ (β_ (A' ⊗ B') (B ⊗ A)).inv ≫ (α_ A' B' _).hom ≫
        A' ◁ ((α_ B' B A).inv ≫ e' ▷ A ≫ (λ_ A).hom) ≫ e =
      tensorδ A A' B B' ≫ (((β_ A' A).inv ≫ e) ⊗ₘ ((β_ B' B).inv ≫ e')) ≫
        (λ_ (𝟙_ C)).hom := by
  have hk : B ◁ (β_ B' A).inv ⊗≫ ((β_ B' B).inv ≫ e') ▷ A ⊗≫ 𝟙 A =
      𝟙 _ ⊗≫ (β_ B A).hom ▷ B' ⊗≫ A ◁ ((β_ B' B).inv ≫ e') ⊗≫ 𝟙 A := by
    have hn := BraidedCategory.braiding_naturality_left ((β_ B' B).inv ≫ e') A
    rw [braiding_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom] at hn
    calc
      _ = B ◁ (β_ B' A).inv ⊗≫
          (((β_ B' B).inv ≫ e') ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv) ⊗≫ 𝟙 A := by monoidal
      _ = 𝟙 _ ⊗≫ B ◁ ((β_ B' A).inv ≫ (β_ B' A).hom) ⊗≫ (β_ B A).hom ▷ B' ⊗≫
          A ◁ ((β_ B' B).inv ≫ e') ⊗≫ 𝟙 A := by rw [hn]; monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  rw [BraidedCategory.braiding_tensor_left_inv]
  simp only [tensorδ, tensorHom_def, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (β_ B A).inv ▷ (A' ⊗ B') ⊗≫ (β_ A' (B ⊗ A)).inv ▷ B' ⊗≫
        A' ◁ (B ◁ (β_ B' A).inv ⊗≫ ((β_ B' B).inv ≫ e') ▷ A ⊗≫ 𝟙 A) ⊗≫ e := by
      rw [BraidedCategory.braiding_tensor_right_inv B' B A]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ B A).inv ▷ (A' ⊗ B') ⊗≫
        ((β_ A' (B ⊗ A)).inv ≫ A' ◁ (β_ B A).hom) ▷ B' ⊗≫
        A' ◁ A ◁ ((β_ B' B).inv ≫ e') ⊗≫ e := by rw [hk]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ B A).inv ≫ (β_ B A).hom) ▷ (A' ⊗ B') ⊗≫
        (β_ A' (A ⊗ B)).inv ▷ B' ⊗≫
        A' ◁ A ◁ ((β_ B' B).inv ≫ e') ⊗≫ e := by
      rw [← BraidedCategory.braiding_inv_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ A' B).inv ▷ B' ⊗≫ ((β_ A' A).inv ▷ (B ⊗ B') ≫
        (A' ⊗ A) ◁ ((β_ B' B).inv ≫ e')) ⊗≫ e := by
      rw [Iso.inv_hom_id, BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ A' B).inv ▷ B' ⊗≫
        ((A ⊗ A') ◁ ((β_ B' B).inv ≫ e') ≫ ((β_ A' A).inv ≫ e) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Generic

section Layers

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The twist of a fold. -/
theorem smul_adjointHom_cup_exit (x : M) :
    letI := B.braidedCategory
    T.topologicalSpin B x • adjointHom (cup (T := T) (x, true)) =
      (β_ (simpleObj T (T.dual x)) (simpleObj T x)).inv ≫ labelEvaluation x :=
  (braiding_inv_comp_labelEvaluation B x).symm

/-- **Two layers folded at one point** are the sum over the channels of the folded channel. -/
theorem pairCap_foldCap_eq_sum (s t : M) (e : Bool) :
    letI := B.braidedCategory
    pairCap (k' := (pointObj T (s, e), pointObj T (s, !e)))
        (k := (pointObj T (t, e), pointObj T (t, !e)))
        ((bif e then T.topologicalSpin B s else 1) • adjointHom (cup (s, e)))
        ((bif e then T.topologicalSpin B t else 1) • adjointHom (cup (t, e))) =
      ∑ k : Σ u, T.V t s u, (tensor T.Obj).map
          ((@pointChannel M _ _ T (reverseBraiding T.Obj) _ _ k e, pointChannel k !e) :
            ((pointObj T (s, e), pointObj T (s, !e)) : T.Obj × T.Obj) ⊗
                ((pointObj T (t, e), pointObj T (t, !e)) : T.Obj × T.Obj) ⟶
              ((pointObj T (k.1, e), pointObj T (k.1, !e)) : T.Obj × T.Obj)) ≫
        ((bif e then T.topologicalSpin B k.1 else 1) • adjointHom (cup (k.1, e))) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hsum : ∑ k : Σ u, T.V t s u, (adjointHom (pointFuse k.2 false) ⊗ₘ
      adjointHom (pointFuse k.2 true)) ≫ adjointHom (cup (k.1, false)) =
      adjointHom (nestedCup (T := T) (s, false) (t, false)) := by
    rw [nestedCup_eq_sum_entry t s, Fintype.sum_sigma]
    simp only [adjointHom_sum, adjointHom_comp, adjointHom_tensorHom]
  cases e
  · simp only [cond_false, one_smul]
    refine Eq.trans ?_ (Eq.trans (congrArg (fun x => ((pointObj T (s, false) ⊗
        pointObj T (t, false)) ◁ (β_ (pointObj T (s, true)) (pointObj T (t, true))).hom) ≫ x)
      hsum.symm) ?_)
    · have h' : adjointHom (nestedCup (T := T) (s, false) (t, false)) =
          (pointObj T (s, false) ⊗ pointObj T (t, false)) ◁
            (β_ (pointObj T (s, true)) (pointObj T (t, true))).inv ≫
          tensorδ (pointObj T (s, false)) (pointObj T (s, true)) (pointObj T (t, false))
              (pointObj T (t, true)) ≫
            (adjointHom (cup (s, false)) ⊗ₘ adjointHom (cup (t, false))) ≫ (λ_ (𝟙_ T.Obj)).hom := by
        have h := congrArg adjointHom
          (cup_tensor_cross_right (cup (T := T) (s, false)) (cup (T := T) (t, false))).symm
        have hn : nestedCup (T := T) (s, false) (t, false) =
            cup (s, false) ≫ pointObj T (s, false) ◁ ((λ_ (pointObj T (s, true))).inv ≫
              cup (t, false) ▷ pointObj T (s, true) ≫
                (α_ (pointObj T (t, false)) (pointObj T (t, true)) (pointObj T (s, true))).hom) ≫
              (α_ _ _ _).inv := rfl
        rw [hn]
        refine h.trans ?_
        rw [adjointHom_comp, adjointHom_comp, adjointHom_comp, adjointHom_whiskerLeft,
          adjointHom_tensorHom, adjointHom_tensorμ B, adjointHom_braiding_hom B,
          adjointHom_leftUnitor_inv]
        simp only [Category.assoc]
        rfl
      rw [h', ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
      rfl
    · rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Category.assoc]
      refine congrArg (· ≫ _) ?_
      change _ = adjointHom (pointFuse k.2 false) ⊗ₘ
          ((β_ _ _).hom ≫ adjointHom (pointFuse k.2 true))
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      rfl
  · simp only [cond_true, smul_adjointHom_cup_exit B]
    have hk : ∀ k : Σ u, T.V t s u,
        (((β_ (pointObj T (t, true)) (pointObj T (s, true))).inv ≫
            adjointHom (pointFuse k.2 true)) ⊗ₘ adjointHom (pointFuse k.2 false)) ≫
            (β_ (simpleObj T (T.dual k.1)) (simpleObj T k.1)).inv ≫ labelEvaluation k.1 =
          (β_ (pointObj T (t, true)) (pointObj T (s, true))).inv ▷ _ ≫
            (β_ (pointObj T (s, false) ⊗ pointObj T (t, false))
              (pointObj T (t, true) ⊗ pointObj T (s, true))).inv ≫
            ((adjointHom (pointFuse k.2 false) ⊗ₘ adjointHom (pointFuse k.2 true)) ≫
              adjointHom (cup (k.1, false))) := by
      intro k
      rw [tensorHom_def ((β_ _ _).inv ≫ _), comp_whiskerRight, Category.assoc (_ ▷ _),
        ← tensorHom_def, Category.assoc (_ ▷ _)]
      refine congrArg (_ ≫ ·) ?_
      rw [show adjointHom (cup (T := T) (k.1, false)) = labelEvaluation k.1 from
        adjointHom_adjointHom _, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (BraidedCategory.braiding_naturality _ _).symm
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => (hk k).symm)
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, hsum]
    refine Eq.trans ?_ (congrArg (fun x => (β_ (pointObj T (t, true))
        (pointObj T (s, true))).inv ▷ _ ≫ (β_ _ _).inv ≫ x)
      ((congrArg adjointHom (nestedCup_entry t s)).trans (adjointHom_adjointHom _)).symm)
    exact (cross_nested_cap (labelEvaluation s) (labelEvaluation t)).symm

/-- The fold of a channel pulled back to two layers of a point. -/
noncomputable def foldTerm {s t : M} (e e' : Bool) (h : e' = !e) (k k' : Σ u, T.V t s u)
    (hk : k' = k) :
    letI := B.braidedCategory
    (tensor T.Obj).obj
        ((((pointObj T (s, e), pointObj T (s, e')) : T.Obj × T.Obj)) ⊗
          ((pointObj T (t, e), pointObj T (t, e')) : T.Obj × T.Obj)) ⟶ 𝟙_ T.Obj :=
  letI := B.braidedCategory
  (tensor T.Obj).map ((@pointChannel M _ _ T (reverseBraiding T.Obj) _ _ k e, pointChannel k' e') :
      ((pointObj T (s, e), pointObj T (s, e')) : T.Obj × T.Obj) ⊗
          ((pointObj T (t, e), pointObj T (t, e')) : T.Obj × T.Obj) ⟶
        ((pointObj T (k.1, e), pointObj T (k'.1, e')) : T.Obj × T.Obj)) ≫
    ((bif e then T.topologicalSpin B k.1 else 1) • adjointHom (cup (k.1, e) ≫
      _ ◁ eqToHom (congrArg (pointObj T) (by rw [hk, h] : opposite (k.1, e) = (k'.1, e')))))

/-- The pulled back fold depends on the channel alone. -/
theorem foldTerm_congr {s t : M} {e e' : Bool} {h : e' = !e} {k k' l l' : Σ u, T.V t s u}
    {hk : k' = k} {hl : l' = l} (hkl : k = l) :
    foldTerm B e e' h k k' hk = foldTerm B e e' h l l' hl := by
  subst hkl hk hl
  rfl

/-- Two layers folded at one point, with the direction across the rim named. -/
theorem pairCap_foldCap_eq_sum_foldTerm (s t : M) {e e' : Bool} (h : e' = !e)
    (hs : opposite (s, e) = (s, e')) (ht : opposite (t, e) = (t, e')) :
    letI := B.braidedCategory
    pairCap (k' := (pointObj T (s, e), pointObj T (s, e')))
        (k := (pointObj T (t, e), pointObj T (t, e')))
        ((bif e then T.topologicalSpin B s else 1) •
          adjointHom (cup (s, e) ≫ _ ◁ eqToHom (congrArg (pointObj T) hs)))
        ((bif e then T.topologicalSpin B t else 1) •
          adjointHom (cup (t, e) ≫ _ ◁ eqToHom (congrArg (pointObj T) ht))) =
      ∑ k : Σ u, T.V t s u, foldTerm B e e' h k k rfl := by
  subst h
  simp only [foldTerm, eqToHom_refl, whiskerLeft_id, Category.comp_id]
  exact pairCap_foldCap_eq_sum B s t e

variable {α : Type w} {σ : α → α} {dir : α → Bool} (hdir : ∀ a, dir (σ a) = !dir a) {s t : M}

/-- The folded channels of a word pulled back to two layers. -/
noncomputable def rimTerm (ch : α → Σ u, T.V t s u) (hch : ∀ a, ch (σ a) = ch a) (w : List α) :
    letI := B.braidedCategory
    (tensor T.Obj).obj
        (((pointsObj T (fun a => (s, dir a)) w, pointsObj T (fun a => (s, dir a)) (w.map σ)) :
            T.Obj × T.Obj) ⊗
          ((pointsObj T (fun a => (t, dir a)) w, pointsObj T (fun a => (t, dir a)) (w.map σ)) :
            T.Obj × T.Obj)) ⟶ 𝟙_ T.Obj :=
  letI := B.braidedCategory
  (tensor T.Obj).map ((@wordChannel M _ _ T (reverseBraiding T.Obj) _ _ _ ch dir w,
      wordChannel ch dir (w.map σ)) :
      ((pointsObj T (fun a => (s, dir a)) w, pointsObj T (fun a => (s, dir a)) (w.map σ)) :
            T.Obj × T.Obj) ⊗
          ((pointsObj T (fun a => (t, dir a)) w, pointsObj T (fun a => (t, dir a)) (w.map σ)) :
            T.Obj × T.Obj) ⟶
        ((pointsObj T (fun a => ((ch a).1, dir a)) w,
          pointsObj T (fun a => ((ch a).1, dir a)) (w.map σ)) : T.Obj × T.Obj)) ≫
    rimCap (pt := fun a => ((ch a).1, dir a)) (fun a => by simp [hch a, hdir a, opposite]) B w

/-- The pulled back channels of a word, point by point. -/
theorem rimTerm_cons (ch : α → Σ u, T.V t s u) (hch : ∀ a, ch (σ a) = ch a) (a : α) (w : List α) :
    letI := B.braidedCategory
    rimTerm B hdir ch hch (a :: w) =
      (tensor T.Obj).map (interchange
          ((pointObj T (s, dir a), pointObj T (s, dir (σ a))) : T.Obj × T.Obj)
          ((pointsObj T (fun a => (s, dir a)) w,
            pointsObj T (fun a => (s, dir a)) (w.map σ)) : T.Obj × T.Obj)
          ((pointObj T (t, dir a), pointObj T (t, dir (σ a))) : T.Obj × T.Obj)
          ((pointsObj T (fun a => (t, dir a)) w,
            pointsObj T (fun a => (t, dir a)) (w.map σ)) : T.Obj × T.Obj)) ≫
        pairCap (foldTerm B (dir a) (dir (σ a)) (hdir a) (ch a) (ch (σ a)) (hch a))
          (rimTerm B hdir ch hch w) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [rimTerm, foldTerm]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (pairCap_map _ _ _ _))
  rw [← Category.assoc, ← Functor.map_comp]
  refine congrArg₂ (fun f g => (tensor T.Obj).map f ≫ g) (Prod.ext ?_ ?_) rfl
  · rw [prod_comp_fst, interchange_fst]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_comp_tensorHom _ _ _))
  · rw [prod_comp_snd, interchange_snd]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_comp_tensorHom _ _ _))

/-- The pulled back channels depend on the values at the word alone. -/
theorem rimTerm_congr {ch ch' : α → Σ u, T.V t s u} (hch : ∀ a, ch (σ a) = ch a)
    (hch' : ∀ a, ch' (σ a) = ch' a) :
    ∀ {w : List α}, (∀ a ∈ w, ch a = ch' a) →
      rimTerm B hdir ch hch w = rimTerm B hdir ch' hch' w
  | [], _ => rfl
  | a :: w, h => by
    rw [rimTerm_cons, rimTerm_cons, foldTerm_congr B (h a List.mem_cons_self),
      rimTerm_congr hch hch' fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- A function on the points of a word, continued across the rim. -/
def rimExtend {K : Type*} [DecidableEq α] (σ : α → α) (w : List α) (c ch : α → K) (x : α) : K :=
  if x ∈ w then c x else if σ x ∈ w then c (σ x) else ch x

omit [Fintype M] [DecidableEq M] in
/-- The continuation is constant across the rim. -/
theorem rimExtend_rim [DecidableEq α] {K : Type*} (hσ : Function.Involutive σ) {w : List α}
    (hw : ∀ x ∈ w, σ x ∉ w) {ch : α → K} (hch : ∀ a, ch (σ a) = ch a) (c : α → K) (x : α) :
    rimExtend σ w c ch (σ x) = rimExtend σ w c ch x := by
  by_cases hx : x ∈ w
  · simp [rimExtend, hx, hw x hx, hσ x]
  · by_cases hx' : σ x ∈ w
    · simp [rimExtend, hx, hx']
    · simp [rimExtend, hx, hx', hσ x, hch x]

/-- **Two layers folded over a rim** are the sum over the channels of the points of the pulled
back folds. -/
theorem pairCap_rimCap_eq_sum [Fintype α] [DecidableEq α] (hσ : Function.Involutive σ)
    (ch : α → Σ u, T.V t s u) (hch : ∀ a, ch (σ a) = ch a) :
    ∀ {w : List α}, w.Nodup → ∀ hw : ∀ x ∈ w, σ x ∉ w,
    letI := B.braidedCategory
    pairCap (rimCap (pt := fun a => (s, dir a)) (fun a => by simp [hdir a, opposite]) B w)
        (rimCap (pt := fun a => (t, dir a)) (fun a => by simp [hdir a, opposite]) B w) =
      ∑ c ∈ Fintype.piFinset (fun a => if a ∈ w then Finset.univ else {ch a}),
        rimTerm B hdir (rimExtend σ w c ch) (rimExtend_rim hσ hw hch c) w
  | [], _, _ => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    simp only [List.not_mem_nil, if_false, Fintype.piFinset_singleton, Finset.sum_singleton]
    change δ (tensor T.Obj) (𝟙_ (T.Obj × T.Obj)) (𝟙_ (T.Obj × T.Obj)) ≫
        ((λ_ (𝟙_ T.Obj)).hom ⊗ₘ (λ_ (𝟙_ T.Obj)).hom) ≫ (λ_ (𝟙_ T.Obj)).hom =
      (((λ_ (𝟙_ T.Obj)).hom ≫ 𝟙 _) ⊗ₘ ((λ_ (𝟙_ T.Obj)).hom ≫ 𝟙 _)) ≫ (λ_ (𝟙_ T.Obj)).hom
    simp only [tensor_δ, tensorδ, prodMonoidal_tensorUnit, braiding_inv_tensorUnit_left]
    monoidal
  | a :: w, hl, hw => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have hw' : ∀ x ∈ w, σ x ∉ w := fun x hx h =>
      hw x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a h)
    have hsa : σ a ∉ w := fun h => hw a List.mem_cons_self (List.mem_cons_of_mem a h)
    have ih := pairCap_rimCap_eq_sum hσ ch hch hl hw'
    have lin : ∀ {p q : T.Obj × T.Obj} {ι : Type u} {κ : Type (max w u)} (S : Finset ι)
        (R : Finset κ) (f : ι → ((tensor T.Obj).obj p ⟶ 𝟙_ T.Obj))
        (g : κ → ((tensor T.Obj).obj q ⟶ 𝟙_ T.Obj)),
        pairCap (∑ i ∈ S, f i) (∑ j ∈ R, g j) = ∑ x ∈ S ×ˢ R, pairCap (f x.1) (g x.2) := by
      intro p q ι κ S R f g
      rw [Finset.sum_product]
      simp only [pairCap, sum_tensor, tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_comm
    refine Eq.trans (pairCap_interchange _ _ _ _).symm ?_
    refine Eq.trans (congrArg (_ ≫ ·) ((congrArg₂ pairCap
      (pairCap_foldCap_eq_sum_foldTerm B s t (hdir a) (by simp [opposite, hdir a])
        (by simp [opposite, hdir a])) ih).trans (lin _ _ _ _))) ?_
    rw [Preadditive.comp_sum]
    refine Finset.sum_nbij' (fun x => Function.update x.2 a x.1)
      (fun c => (c a, Function.update c a (ch a))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, true_and] at hx
      refine Fintype.mem_piFinset.2 fun b => ?_
      rcases eq_or_ne b a with rfl | hb
      · simp
      · simpa [List.mem_cons, hb] using hx b
    · intro c hc
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, true_and]
      intro b
      rcases eq_or_ne b a with rfl | hb
      · simp [ha]
      · simpa [List.mem_cons, hb] using Fintype.mem_piFinset.1 hc b
    · intro x hx
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, true_and] at hx
      have hxa : x.2 a = ch a := by simpa [ha] using hx a
      simp [← hxa]
    · intro c _
      simp
    · intro x _
      rw [rimTerm_cons]
      refine congrArg (_ ≫ ·) (congrArg₂ pairCap ?_ ?_)
      · exact foldTerm_congr B (by simp [rimExtend])
      · refine rimTerm_congr B hdir _ _ fun b hb => ?_
        simp [rimExtend, hb, Function.update_of_ne (fun h : b = a => ha (h ▸ hb))]

end Layers

end LatticeConjectures.Modular

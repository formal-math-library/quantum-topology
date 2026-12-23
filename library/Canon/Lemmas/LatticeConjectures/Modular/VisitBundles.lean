/-
One point and no point as bundles.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitState
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitEnds

/-!
# One point and no point as bundles

A word of one point put in its sheet is that point as a bundle, the empty word is the empty
bundle, and interleaving the empty bundle changes nothing.

## Main results

* `LatticeConjectures.Modular.sheetIso_of_singleton`, `LatticeConjectures.Modular.sheetIso_of_nil`.
* `LatticeConjectures.Modular.emptyBundle_comp_bundleShuffle`.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool}

/-- The string of one point in its sheet. -/
theorem sheetIso_of_singleton {over : α → Bool} {w : List α} {a : α} (hw : w = [a])
    (h : w.length ≤ 1) :
    ∃ e : sheetsOf over w = singleWords (over a) a,
      (ρ_ (pointObj T (pt a))).inv ≫
          eqToHom (congrArg (pointsObj T pt) hw.symm) ≫ (sheetIso T pt over h).hom ≫
            eqToHom (congrArg (wordBundle T pt) e) =
        (singleBundle T pt a (over a)).hom := by
  subst hw
  have e : sheetsOf over [a] = singleWords (over a) a := by
    funext t
    cases hb : over a <;> cases t <;> simp [sheetsOf, singleWords, hb]
  refine ⟨e, ?_⟩
  have key : ∀ (t : Bool) (w : Bool → List α) (h₂ : w false ++ w true = [a])
      (e : w = singleWords t a),
      eqToHom (congrArg (pointsObj T pt) h₂.symm) ≫
          (appendIso (fun b => pointObj T (pt b)) (w false) (w true)).hom ≫
            eqToHom (congrArg (wordBundle T pt) e) =
        (ρ_ (pointObj T (pt a))).hom ≫ (singleBundle T pt a t).hom := by
    intro t w h₂ e
    subst e
    cases t
    · refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
      change (pointObj T (pt a) ◁ (λ_ (𝟙_ T.Obj)).inv ≫
          (α_ (pointObj T (pt a)) (𝟙_ T.Obj) (𝟙_ T.Obj)).inv : _) =
        (ρ_ (pointObj T (pt a))).hom ≫ (ρ_ _).inv ≫ (ρ_ _).inv
      monoidal
    · refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
      change ((λ_ (pointObj T (pt a) ⊗ 𝟙_ T.Obj)).inv : _) =
        (ρ_ (pointObj T (pt a))).hom ≫ (ρ_ _).inv ≫ (λ_ _).inv
      monoidal
  refine (congrArg (_ ≫ ·) ?_).trans (Iso.inv_hom_id_assoc _ _)
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.id_comp _)).trans
    (key (over a) _ (sheetsOf_append over h) e)

/-- No string in no sheet. -/
theorem sheetIso_of_nil {over : α → Bool} {w : List α} (hw : w = []) (h : w.length ≤ 1) :
    ∃ e : sheetsOf over w = fun _ => [],
      eqToHom (congrArg (pointsObj T pt) hw.symm) ≫ (sheetIso T pt over h).hom ≫
          eqToHom (congrArg (wordBundle T pt) e) =
        emptyBundle pt rfl := by
  subst hw
  refine ⟨rfl, ?_⟩
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  change 𝟙 (𝟙_ T.Obj) ≫ (λ_ (𝟙_ T.Obj)).inv = (λ_ (𝟙_ T.Obj)).inv ≫ 𝟙 (𝟙_ T.Obj ⊗ 𝟙_ T.Obj)
  simp

/-- Nothing interleaved with a bundle is the bundle. -/
theorem emptyBundle_comp_bundleShuffle (B : T.Braiding) {w : Bool → List α}
    (hw : ∀ t, (w t).Nodup) :
    emptyBundle (T := T) pt (w := fun _ => []) rfl ▷ wordBundle T pt w ≫
        bundleShuffle B pt (fun _ => []) w w = (λ_ (wordBundle T pt w)).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have eb : @wordShuffle _ _ _ T _ (reverseBraiding T.Obj) pt [] (w false) (w false) =
      (λ_ (pointsObj T pt (w false))).hom :=
    letI := reverseBraiding T.Obj
    ((isShuffle_nil (w false)).unique (hw false)
      (isShuffle_wordShuffle (T := T) (pt := pt) ⟨_, isShuffle_nil (w false)⟩))
  have et : wordShuffle pt [] (w true) (w true) = (λ_ (pointsObj T pt (w true))).hom :=
    (isShuffle_nil (w true)).unique (hw true)
      (isShuffle_wordShuffle (T := T) (pt := pt) ⟨_, isShuffle_nil (w true)⟩)
  have h := Functor.LaxMonoidal.left_unitality (tensor T.Obj) (pointsPair T pt w)
  refine Eq.trans ?_ h.symm
  simp only [bundleShuffle, emptyBundle]
  rw [eb, et]
  refine congrArg (fun f => f ▷ _ ≫ _) ?_
  exact (Category.comp_id _)

end LatticeConjectures.Modular

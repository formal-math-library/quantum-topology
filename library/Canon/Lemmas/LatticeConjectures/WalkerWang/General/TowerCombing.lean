import Canon.Lemmas.LatticeConjectures.Modular.SheetCombing
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TimeWord
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.WordFamily

/-!
# The interleaving of layers is a combing

Layers of bundles that are interleaved one after another, the later ones over in the top sheet and
under in the bottom one, comb the points of all layers into the bundle.

## Main definitions

* `LatticeConjectures.towerMap`: morphisms of layers as one of towers.

## Main results

* `LatticeConjectures.Modular.exists_isCombing_towerShuffle`.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}

/-- Morphisms of finitely many layers as one of towers. -/
noncomputable def towerMap : ∀ {m : ℕ} {Z Z' : Fin m → T.Obj},
    (∀ i, Z i ⟶ Z' i) → (towerObj Z ⟶ towerObj Z')
  | 0, _, _, _ => 𝟙 _
  | m + 1, _, _, f => f (Fin.last m) ⊗ₘ towerMap fun i => f i.castSucc

namespace Modular

/-- The combing of no points into empty words. -/
theorem exists_isCombing_emptyBundle [BraidedCategory T.Obj] {pt : α → M × Bool}
    (over : α → Bool) {w : Bool → List α} (h : w = fun _ => []) :
    ∃ G : pointsObj T pt [] ⟶ pointsObj T pt (w false ++ w true),
      IsCombing (fun a => pointObj T (pt a)) over [] (w false ++ w true) G ∧
        emptyBundle pt h = G ≫ (appendIso (fun a => pointObj T (pt a)) (w false) (w true)).hom := by
  subst h
  refine ⟨𝟙 _, .nil, ?_⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- One layer more, rewritten along what is known of those below. -/
theorem layer_step {C : Type*} [Category C] [MonoidalCategory C]
    {N X Y W Z Z' R R' R'' Q Q' N' : C} (P : N ⟶ W ⊗ R) (a : W ≅ X ⊗ Y) {K : C} (g : W ⟶ K)
    (c : K ⟶ Z)
    {s : R ⟶ R'} (t : R' ⟶ R'') (ts : R'' ⟶ Z') (Gd : R ⟶ Z') (e : s ≫ t ≫ ts = Gd)
    (m : Z ⊗ Z' ⟶ Q) (h : Q ⟶ Q') (q : N' ≅ Q') :
    (P ≫ (a.hom ⊗ₘ s)) ≫ ((a.inv ≫ g ≫ c) ⊗ₘ t) ≫ Z ◁ ts ≫ m ≫ h =
      (P ≫ ((g ≫ c) ⊗ₘ Gd) ≫ m ≫ h ≫ q.inv) ≫ q.hom := by
  rw [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, ← e]
  simp

/-- **Interleaved layers are combed.** If the points `v j ++ u j` are combed into the layer `j` of
a bundle, the tower of these combings followed by the interleaving is a combing of all of them,
the later layers first. -/
theorem exists_isCombing_towerShuffle (B : T.Braiding) (pt : α → M × Bool) (w : Bool → List α)
    (i : α → ℕ) (over : α → Bool) (hover : ∀ top, ∀ x ∈ w top, over x = top)
    (v u : ℕ → List α)
    (g : ∀ j, pointsObj T pt (v j ++ u j) ⟶
      pointsObj T pt (layerWords w i j false ++ layerWords w i j true)) :
    letI := B.braidedCategory
    ∀ k, (∀ j < k, IsCombing (fun a => pointObj T (pt a)) over (v j ++ u j) _ (g j)) →
      ∃ G : pointsObj T pt (stackWord fun j : Fin k => v j ++ u j) ⟶
          pointsObj T pt (belowWords w i k false ++ belowWords w i k true),
        IsCombing (fun a => pointObj T (pt a)) over _ _ G ∧
          (stackIso (fun a => pointObj T (pt a)) (fun j : Fin k => v j) fun j => u j).inv ≫
            towerMap (fun j : Fin k => (appendIso _ (v j) (u j)).inv ≫ g j ≫
              (appendIso _ (layerWords w i j false) (layerWords w i j true)).hom) ≫
            towerShuffle B pt w i k =
          G ≫ (appendIso _ (belowWords w i k false) (belowWords w i k true)).hom
  | 0, _ => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    obtain ⟨G, hG, e⟩ := exists_isCombing_emptyBundle (T := T) (pt := pt) over
      (belowWords_zero w i)
    exact ⟨G, hG, (Category.id_comp _).trans ((Category.id_comp _).trans e)⟩
  | k + 1, hg => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    obtain ⟨G, hG, e⟩ := exists_isCombing_towerShuffle B pt w i over hover v u g k
      fun j hj => hg j (hj.trans (Nat.lt_succ_self k))
    have sb := @Splits.isShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _
      (splits_succ (w false) i k)
    have st := (splits_succ (w true) i k).isShuffle (T := T) (pt := pt)
    have hmem : ∀ top, ∀ x ∈ layerWords w i k top, over x = top := fun top x hx =>
      hover top x (List.mem_filter.1 hx).1
    have hm := (hg k (Nat.lt_succ_self k)).merge hG rfl (hmem false) (hmem true) sb st
    rw [eqToHom_refl, Category.comp_id] at hm
    refine ⟨_, hm, ?_⟩
    exact layer_step (appendIso _ (v k ++ u k) _).hom (appendIso _ (v k) (u k)) (g k)
      (appendIso _ (layerWords w i k false) (layerWords w i k true)).hom _ _ _ e
      (tensorμ (pointsObj T pt (layerWords w i k false)) (pointsObj T pt (layerWords w i k true))
        (pointsObj T pt (belowWords w i k false)) (pointsObj T pt (belowWords w i k true)))
      (@wordShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _ ⊗ₘ wordShuffle pt _ _ _)
      (appendIso _ (belowWords w i (k + 1) false) (belowWords w i (k + 1) true))

end Modular

end LatticeConjectures

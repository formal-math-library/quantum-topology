import Canon.Lemmas.LatticeConjectures.Skein.Loop.WordWindow
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.EdgeFusion
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.PointPairs
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.NetColumn

/-!
# The caps of an edge resolved

The lanes of an edge at its tail are the strings of the bottom sheet, those of the top sheet and
the old label; the caps join them to their partners at the head, which stand in the opposite
order. Their nested caps are those of the two sheets around the cap of the label, so they are the
sum over the junctions of the edge of the cap of the new label after the two end maps.

## Main definitions

* `LatticeConjectures.Skein.tailWindow`, `LatticeConjectures.Skein.headWindow`: the lanes at the
  two ends of an edge, read as the two sheets beside the label.

## Main results

* `LatticeConjectures.Skein.nestedEval_eq_bandCaps`: nested caps of two words and a point.
* `LatticeConjectures.Skein.nestedEval_wordWindow`: nested caps of words that show the same points.
* `LatticeConjectures.Skein.nestedEval_eq_sum_ends`,
  `LatticeConjectures.Skein.nestedEval_eq_sum_edgeChoice`: the caps of an edge resolved.
-/

universe w v u t

open CategoryTheory MonoidalCategory CombinatorialMapB Limits

noncomputable section

namespace LatticeConjectures.Skein

open LatticeConjectures.Modular

section Nested

variable {M : Type w} {α : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X : M × Bool → C} (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ C) {pt : α → M × Bool} {σ : α → α}
  (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- Two words beside a point. -/
def labelSplit (obj : α → C) (wb wt : List α) (a : α) :
    wordObj obj (wb ++ (wt ++ [a])) ≅ (wordObj obj wb ⊗ wordObj obj wt) ⊗ obj a :=
  appendIso obj wb _ ≪≫ whiskerLeftIso _ (appendIso obj wt [a] ≪≫ whiskerLeftIso _ (ρ_ _)) ≪≫
    (α_ _ _ _).symm

/-- The partner of a point beside those of two words, in the opposite order. -/
def partnerSplit (obj : α → C) (σ : α → α) (wb wt : List α) (a : α) :
    wordObj obj ((wb ++ (wt ++ [a])).map σ).reverse ≅
      obj (σ a) ⊗ (wordObj obj (wt.map σ).reverse ⊗ wordObj obj (wb.map σ).reverse) :=
  eqToIso (congrArg (wordObj obj)
      (show ((wb ++ (wt ++ [a])).map σ).reverse =
          σ a :: ((wt.map σ).reverse ++ (wb.map σ).reverse) by simp)) ≪≫
    whiskerLeftIso _ (appendIso obj _ _)

/-- **The nested caps of two words and a point** are the nested caps of the words around the cap
of the point. -/
theorem nestedEval_eq_bandCaps (wb wt : List α) (a : α) :
    nestedEval ev hσ (wb ++ (wt ++ [a])) [] =
      ((labelSplit _ wb wt a).hom ⊗ₘ (partnerSplit (fun a => X (pt a)) σ wb wt a).hom) ≫
        bandCaps (nestedEval ev hσ wb []) (nestedEval ev hσ wt []) (capEval ev hσ a) := by
  let Z := wordObj fun x => X (pt x)
  have he : ((mirrorAppend (fun x => X (pt x)) σ wb (wt ++ [a])).hom ≫
        (mirrorAppend (fun x => X (pt x)) σ wt [a]).hom ▷ Z ((wb.map σ).reverseAux []) ≫
          ((ρ_ (X (pt (σ a)))).hom ▷ Z ((wt.map σ).reverseAux [])) ▷ _ ≫ (α_ _ _ _).hom) =
      (partnerSplit (fun x => X (pt x)) σ wb wt a).hom := by
    have hone : ∀ m : List α, (appendIso (fun x => X (pt x)) [σ a] m).hom ≫
        (ρ_ (X (pt (σ a)))).hom ▷ Z m = 𝟙 _ := fun m => by
      change (X (pt (σ a)) ◁ (λ_ (Z m)).inv ≫ (α_ _ _ _).inv) ≫
        (ρ_ (X (pt (σ a)))).hom ▷ Z m = 𝟙 (X (pt (σ a)) ⊗ Z m)
      monoidal
    have h := appendIso_assoc_of_eq (fun x => X (pt x))
      (L := ((wb ++ (wt ++ [a])).map σ).reverseAux []) (L₁₂ := ((wt ++ [a]).map σ).reverseAux [])
      (l₁ := [σ a]) (l₂ := (wt.map σ).reverseAux []) (l₃ := (wb.map σ).reverseAux [])
      (by simp [List.reverseAux_eq]) (by simp [List.reverseAux_eq]) (by simp [List.reverseAux_eq])
    have key : ∀ {R R₀ R₁ P c Qt Qb O B : C} {f₀ : R ⟶ R₀} {f : R₀ ⟶ R₁ ⊗ Qb} {g : R₁ ⟶ P ⊗ Qt}
      {r : P ⟶ c}
        {e : R ⟶ B} {p : B ⟶ P ⊗ O} {q : O ⟶ Qt ⊗ Qb} {u : B ⟶ c ⊗ O},
        f₀ ≫ f ≫ g ▷ Qb ≫ (α_ P Qt Qb).hom = e ≫ p ≫ P ◁ q → p ≫ r ▷ O = u →
        f₀ ≫ f ≫ g ▷ Qb ≫ (r ▷ Qt) ▷ Qb ≫ (α_ c Qt Qb).hom = e ≫ u ≫ c ◁ q := by
      intros R R₀ R₁ P c Qt Qb O B f₀ f g r e p q u h hu
      rw [associator_naturality_left, reassoc_of% h, whisker_exchange, ← hu, Category.assoc]
    simp only [mirrorAppend, Iso.trans_hom, eqToIso.hom, Category.assoc]
    refine (key h (hone _)).trans ?_
    simp [partnerSplit]
    rfl
  have hn : ∀ {P P' Q Q' Y Y' : C} (f : P ⟶ P') (g : Q ⟶ Q') (e : P' ⊗ Q' ⟶ 𝟙_ C)
      (eY : Y' ⊗ Y ⟶ 𝟙_ C), nestEval (X := Q) (X' := P) ((f ⊗ₘ g) ≫ e) eY =
        ((Y' ◁ f) ⊗ₘ (g ▷ Y)) ≫ nestEval e eY := fun f g e eY => by
    simp only [nestEval, MonoidalCategory.tensorHom_def]
    monoidal
  have key : ∀ {Pb Pt c c' Qb Qt : C} (nb : Pb ⊗ Qb ⟶ 𝟙_ C) (nt : Pt ⊗ Qt ⟶ 𝟙_ C)
      (k : c ⊗ c' ⟶ 𝟙_ C),
      nestEval (X := (c' ⊗ 𝟙_ C) ⊗ Qt) (X' := Pt ⊗ (c ⊗ 𝟙_ C))
          (nestEval ((α_ c (𝟙_ C) _).hom ≫ c ◁ (λ_ (c' ⊗ 𝟙_ C)).hom ≫ (α_ _ _ _).inv ≫
            k ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) nt) nb =
        ((Pb ◁ (Pt ◁ (ρ_ c).hom) ≫ (α_ _ _ _).inv) ⊗ₘ
          (((ρ_ c').hom ▷ Qt) ▷ Qb ≫ (α_ _ _ _).hom)) ≫ bandCaps nb nt k := fun nb nt k => by
    simp only [nestEval, bandCaps, MonoidalCategory.tensorHom_def]
    monoidal
  rw [nestEval_nestedEval ev hσ wb (wt ++ [a]), nestEval_nestedEval ev hσ wt [a], hn]
  refine (congrArg (fun x => _ ≫ _ ≫ x) (key _ _ _)).trans ?_
  rw [← he]
  have comp : ∀ {A A₁ A₂ A₃ B B₁ B₂ B₃ Y : C} (a₁ : A ⟶ A₁) (a₂ : A₁ ⟶ A₂) (a₃ : A₂ ⟶ A₃)
      (b₁ : B ⟶ B₁) (b₂ : B₁ ⟶ B₂) (b₃ : B₂ ⟶ B₃) (h : A₃ ⊗ B₃ ⟶ Y),
      (a₁ ⊗ₘ b₁) ≫ (a₂ ⊗ₘ b₂) ≫ (a₃ ⊗ₘ b₃) ≫ h =
        ((a₁ ≫ a₂ ≫ a₃) ⊗ₘ (b₁ ≫ b₂ ≫ b₃)) ≫ h := by
    intros
    simp
  refine (comp _ _ _ _ _ _ _).trans (congrArg (fun x => (x ⊗ₘ _) ≫ _) ?_)
  simp [labelSplit]

omit [Category.{v} C] [MonoidalCategory C] in
include hσ in
/-- Words that show the same points have partners that show the same points. -/
theorem map_partner_eq {β : Type*} {pt' : β → M × Bool} {σ' : β → β}
    (hσ' : ∀ a, pt' (σ' a) = opposite (pt' a)) {w : List α} {w' : List β}
    (h : w.map pt = w'.map pt') : (w.map σ).map pt = (w'.map σ').map pt' := by
  have e : ∀ l : List α, (l.map σ).map pt = (l.map pt).map opposite := fun l => by
    simp [List.map_map, Function.comp_def, hσ]
  rw [e w, h]
  simp [List.map_map, Function.comp_def, hσ']

end Nested

section Windows

variable {M : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (S : M → C) {α γ : Type t} {pt : α → M × Bool} {τ : α → α} {pt' : γ → M × Bool} {σ' : γ → γ}
  (hτ : ∀ x, pt (τ x) = opposite (pt x)) (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x))
  {w : Bool → List α} {lb lt : List γ} {g : γ} {a : M}

/-- **Nested caps commute with windows.** -/
theorem nestedEval_wordWindow [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {l : List γ} {l' : List α} (h : l.map pt' = l'.map pt)
    (h' : (l.map σ').reverse.map pt' = (l'.map τ).reverse.map pt) :
    ((wordWindow S h).hom ⊗ₘ (wordWindow S h').hom) ≫ nestedEval (pointCap θ S) hτ l' [] =
      nestedEval (pointCap θ S) hσ' l [] := by
  have key : ∀ {A A' B B' Z : C} (hA : A = A') (hB : B = B') {f : A ⊗ B ⟶ Z} {f' : A' ⊗ B' ⟶ Z},
      HEq f f' → (eqToHom hA ⊗ₘ eqToHom hB) ≫ f' = f := by
    rintro A A' B B' Z rfl rfl f f' hf
    obtain rfl := eq_of_heq hf
    simp
  exact key (wordObj_eq_of_map_eq S h) (wordObj_eq_of_map_eq S h')
    (nestedEval_heq_signed hσ' hτ l l' [] [] (by
      simpa [List.map_map, Function.comp_def] using
        congrArg (List.map fun q : M × Bool => (S q.1, q.2)) h) rfl)

/-- The lanes at the tail of an edge read as the two sheets beside the label. -/
def tailWindow (hb : lb.map pt' = (w false).map pt) (ht : lt.map pt' = (w true).map pt)
    (hg : pt' g = (a, true)) :
    wordObj (fun x => pointColour S (pt' x)) (lb ++ (lt ++ [g])) ≅
      (tensor C).obj (wordPair (fun x => pointColour S (pt x)) w) ⊗ S a :=
  labelSplit _ lb lt g ≪≫
    ((wordWindow S hb ⊗ᵢ wordWindow S ht) ⊗ᵢ eqToIso (congrArg (pointColour S) hg))

/-- The lanes at the head of an edge read as the dual label beside the two sheets. -/
def headWindow (hb : lb.map pt' = (w false).map pt) (ht : lt.map pt' = (w true).map pt)
    (hg : pt' g = (a, true)) :
    wordObj (fun x => pointColour S (pt' x)) ((lb ++ (lt ++ [g])).map σ').reverse ≅
      (S a)ᘁ ⊗ (wordObj (fun x => pointColour S (pt x)) ((w true).map τ).reverse ⊗
        wordObj (fun x => pointColour S (pt x)) ((w false).map τ).reverse) :=
  partnerSplit (fun x => pointColour S (pt' x)) σ' lb lt g ≪≫
    (eqToIso (congrArg (pointColour S) (show pt' (σ' g) = (a, false) by simp [hσ', hg, opposite]))
      ⊗ᵢ (wordWindow S (l := (lt.map σ').reverse) (l' := ((w true).map τ).reverse)
          (by rw [List.map_reverse, map_partner_eq hσ' hτ ht, ← List.map_reverse]) ⊗ᵢ
        wordWindow S (l := (lb.map σ').reverse) (l' := ((w false).map τ).reverse)
          (by rw [List.map_reverse, map_partner_eq hσ' hτ hb, ← List.map_reverse])))

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- **The caps of the lanes of an edge** are the nested caps of its two sheets around the cap of
its label. -/
theorem nestedEval_eq_bandCaps_windows (hb : lb.map pt' = (w false).map pt)
    (ht : lt.map pt' = (w true).map pt) (hg : pt' g = (a, true)) :
    nestedEval (pointCap θ S) hσ' (lb ++ (lt ++ [g])) [] =
      ((tailWindow S hb ht hg).hom ⊗ₘ (headWindow S hτ hσ' hb ht hg).hom) ≫
        bandCaps (nestedEval (pointCap θ S) hτ (w false) [])
          (nestedEval (pointCap θ S) hτ (w true) []) (ModifiedTrace.twistedEvaluation θ (S a)) := by
  have hcap : ∀ (p q : M × Bool) (e : q = opposite p) (h : p = (a, true)) (h' : q = (a, false)),
      (eqToHom (congrArg (pointColour S) h) ⊗ₘ eqToHom (congrArg (pointColour S) h')) ≫
          ModifiedTrace.twistedEvaluation θ (S a) =
        pointColour S p ◁ eqToHom (congrArg (pointColour S) e) ≫ pointCap θ S p := by
    rintro p q rfl rfl h'
    exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
      ((Category.id_comp _).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _).symm)))
  have hn : ∀ {Pb Pt c Qb Qt c' Pb' Pt' c₁ Qb' Qt' c₁' : C} (fb : Pb ⟶ Pb') (ft : Pt ⟶ Pt')
      (fc : c ⟶ c₁) (gc : c' ⟶ c₁') (gt : Qt ⟶ Qt') (gb : Qb ⟶ Qb') (nb : Pb' ⊗ Qb' ⟶ 𝟙_ C)
      (nt : Pt' ⊗ Qt' ⟶ 𝟙_ C) (k : c₁ ⊗ c₁' ⟶ 𝟙_ C),
      (((fb ⊗ₘ ft) ⊗ₘ fc) ⊗ₘ (gc ⊗ₘ (gt ⊗ₘ gb))) ≫ bandCaps nb nt k =
        bandCaps ((fb ⊗ₘ gb) ≫ nb) ((ft ⊗ₘ gt) ≫ nt) ((fc ⊗ₘ gc) ≫ k) := by
    intros Pb Pt c Qb Qt c' Pb' Pt' c₁ Qb' Qt' c₁' fb ft fc gc gt gb nb nt k
    have h1 : ∀ {A A' B B' R R' : C} (f : A ⟶ A') (g : B ⟶ B') (h : R ⟶ R')
        (e : A' ⊗ B' ⟶ 𝟙_ C),
        (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ A' B' R').inv ≫ e ▷ R' ≫ (λ_ R').hom =
          (α_ A B R).inv ≫ ((f ⊗ₘ g) ≫ e) ▷ R ≫ (λ_ R).hom ≫ h := fun f g h e => by
      rw [← leftUnitor_naturality, ← MonoidalCategory.tensorHom_def_assoc,
        ← MonoidalCategory.tensorHom_id, associator_inv_naturality_assoc]
      rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
    simp only [bandCaps]
    rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, h1]
    simp only [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
    rw [show ((fb ⊗ₘ ft) ⊗ₘ ((α_ c c' (Qt ⊗ Qb)).inv ≫
        (((fc ⊗ₘ gc) ≫ k) ⊗ₘ 𝟙 (Qt ⊗ Qb)) ≫ (λ_ (Qt ⊗ Qb)).hom ≫ (gt ⊗ₘ gb))) =
      (𝟙 (Pb ⊗ Pt) ⊗ₘ ((α_ c c' (Qt ⊗ Qb)).inv ≫
        (((fc ⊗ₘ gc) ≫ k) ⊗ₘ 𝟙 (Qt ⊗ Qb)) ≫ (λ_ (Qt ⊗ Qb)).hom)) ≫
          ((fb ⊗ₘ ft) ⊗ₘ (gt ⊗ₘ gb)) by
        rw [tensorHom_comp_tensorHom, Category.id_comp]; simp only [Category.assoc]]
    simp only [Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
    refine congrArg (fun x => _ ≫ _ ≫ _ ≫ x) ?_
    have h2 : (ft ⊗ₘ (gt ⊗ₘ gb)) ≫ (α_ Pt' Qt' Qb').inv ≫ (nt ⊗ₘ 𝟙 Qb') ≫ (λ_ Qb').hom =
        (α_ Pt Qt Qb).inv ≫ (((ft ⊗ₘ gt) ≫ nt) ⊗ₘ 𝟙 Qb) ≫ (λ_ Qb).hom ≫ gb := by
      simpa only [MonoidalCategory.tensorHom_id] using h1 ft gt gb nt
    rw [h2, Category.id_comp]
  simp only [tailWindow, headWindow, Iso.trans_hom, tensorIso_hom]
  rw [← tensorHom_comp_tensorHom_assoc]
  refine (nestedEval_eq_bandCaps _ hσ' lb lt g).trans (congrArg (_ ≫ ·) ?_)
  refine Eq.trans ?_ (hn _ _ _ _ _ _ _ _ _).symm
  have congr3 : ∀ {Pb Pt c Qb Qt c' : C} {n n' : Pb ⊗ Qb ⟶ 𝟙_ C} {m m' : Pt ⊗ Qt ⟶ 𝟙_ C}
      {k k' : c ⊗ c' ⟶ 𝟙_ C}, n = n' → m = m' → k = k' → bandCaps n m k = bandCaps n' m' k' := by
    rintro _ _ _ _ _ _ n _ m _ k _ rfl rfl rfl
    rfl
  exact congr3 (nestedEval_wordWindow S hτ hσ' θ hb _).symm
    (nestedEval_wordWindow S hτ hσ' θ ht _).symm (hcap _ _ (hσ' g) hg (by simp
      [hσ', hg, opposite])).symm

end Windows

section Resolved

open FusionTheory

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C] [HasFiniteBiproducts C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S} (ν : σ.Vacuum)
  (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)

/-- **The caps of an edge resolved.** The nested caps of lanes that show the two sheets and the
label of an edge are the sum over the junctions beside the label of the cap of the new label
after the two end maps. -/
theorem nestedEval_eq_sum_ends (hθ : TensorCat.IsTwist θ) {α γ : Type t} {pt : α → M × Bool}
    {τ : α → α} (hτ : ∀ x, pt (τ x) = opposite (pt x)) {pt' : γ → M × Bool} {σ' : γ → γ}
    (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x)) {w : Bool → List α} {lb lt : List γ} {g : γ} {a : M}
    (hb : lb.map pt' = (w false).map pt) (ht : lt.map pt' = (w true).map pt)
    (hg : pt' g = (a, true)) :
    nestedEval (pointCap θ S) hσ' (lb ++ (lt ++ [g])) [] =
      ∑ k : Σ a', ((MonoidalCategory.tensor T.Obj).obj
          (wordPair (fun x => pointObj T (pt x)) w) ⊗ simpleObj T a).carrier a',
        (((tailWindow S hb ht hg).hom ≫ ν.legEnd e w k.2) ⊗ₘ
          ((headWindow S hτ hσ' hb ht hg).hom ≫ ν.rootEnd e hτ w k.2)) ≫
            ModifiedTrace.twistedEvaluation θ (S k.1) := by
  refine (nestedEval_eq_bandCaps_windows S hτ hσ' θ hb ht hg).trans
    ((congrArg (_ ≫ ·) (bandCaps_eq_sum_ends hτ ν e hθ w a)).trans
      ((Preadditive.comp_sum ..).trans ?_))
  exact Finset.sum_congr rfl fun k _ => tensorHom_comp_tensorHom_assoc _ _ _ _ _

variable {D : Type w} [Fintype D] [DecidableEq D] {V E F P : Type*}
  {Γ : CombinatorialMapB D V E F} (L : PlaquetteCurves Γ P)
  (act : P → Bool) (dir : E → D) (lab : P → M) (b : {dir : E → D // Γ.IsBranching dir})
  (c : (x : E ⊕ V) → T.SiteBasis Γ x)

/-- **The caps of an edge with selected curves**, resolved into the choices on the edge. -/
theorem nestedEval_eq_sum_edgeChoice (hθ : TensorCat.IsTwist θ) (d : E) {γ : Type w}
    {pt' : γ → M × Bool} {σ' : γ → γ} (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x))
    {lb lt : List γ} {g : γ}
    (hb : lb.map pt' = (bundleWord L act dir d false).map (pointLabel L lab))
    (ht : lt.map pt' = (bundleWord L act dir d true).map (pointLabel L lab))
    (hg : pt' g = (T.dartLabel Γ c (b.1 d), true)) :
    nestedEval (pointCap θ S) hσ' (lb ++ (lt ++ [g])) [] =
      ∑ k : EdgeChoice b (netBundle L act dir T lab) c d,
        (((tailWindow S hb ht hg).hom ≫ ν.legEnd e (bundleWord L act dir d) k.2) ⊗ₘ
          ((headWindow S (pointLabel_joinPoint (L := L) lab) hσ' hb ht hg).hom ≫
            ν.rootEnd e (pointLabel_joinPoint (L := L) lab) (bundleWord L act dir d) k.2)) ≫
              ModifiedTrace.twistedEvaluation θ (S k.1) :=
  nestedEval_eq_sum_ends ν e hθ _ hσ' hb ht hg

end Resolved

end LatticeConjectures.Skein

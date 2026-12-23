/-
The content of a stack box at a splitting vertex, read in junctions.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.VertexContent
import Canon.Lemmas.LatticeConjectures.Skein.Loop.WordWindow
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.NetVertexKernel
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.TurnedRows

/-!
# The content of a splitting vertex read in junctions

Let labels of the points at a vertex show the words of the selected curves at its root. Then the
old coupon with the created cups, the lanes with the root last and the rest of the vertex on the
rows of these labels, read through windows and the three end maps in junctions, is the
combination of the new coupons by the entries of the kernel of the net.

## Main results

* `LatticeConjectures.Skein.flatten_comp_wordWindow`,
  `LatticeConjectures.Skein.IsCups.comp_flatten_window`: windows of bracketed rows and of their
  cups.
* `LatticeConjectures.Skein.vertexRow_eq_sum_rootFactor`: the content as coupons.
-/

open CategoryTheory MonoidalCategory Limits CombinatorialMapB FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

universe u v w t

open LatticeConjectures.Modular LabelledLanes ThickGraph Splittings
open scoped CategoryTheory.Prod

section Flatten

variable {M : Type u} {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (S : M → C) {α γ : Type t} {pt : α → M × Bool} {pt' : γ → M × Bool}

/-- The window of the row of a word, flattened. -/
theorem rowWindow_eq_flatten {l : List α} {l' : List γ} (h : l.map pt = l'.map pt') :
    (rowWindow S h).hom = (flatten (fun a => (S (pt a).1, (pt a).2)) (listTree l)).hom ≫
      (wordWindow S (l := LabelledLanes.labels (listTree l)) (by rw [labels_listTree, h])).hom := by
  have key : ∀ {U A A' W : C} (a : U ⟶ A) (x : A = A') (z : A' = W) (b : U ⟶ A') (w : A = W),
      a ≫ eqToHom x = b → b ≫ eqToHom z = a ≫ eqToHom w := by
    rintro U A A' W a rfl rfl b w rfl
    simp
  exact key _ _ (wordObj_eq_of_map_eq S h) _
    (wordObj_eq_of_map_eq S (l := LabelledLanes.labels (listTree l)) (by rw [labels_listTree, h]))
    (flatten_listTree (fun a => (S (pt a).1, (pt a).2)) l)

/-- The window of the row of a word, flattened, before an identity. -/
theorem rowWindow_eq_flatten_id {l : List α} {l' : List γ} (h : l.map pt = l'.map pt') :
    (rowWindow S h).hom = (flatten (fun a => (S (pt a).1, (pt a).2)) (listTree l)).hom ≫
      (wordWindow S (l := LabelledLanes.labels (listTree l)) (by rw [labels_listTree, h])).hom ≫
        𝟙 _ :=
  (rowWindow_eq_flatten S h).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

omit [RightRigidCategory C] in
/-- A stack followed by windows and maps at three legs, the last two windows taken together. -/
theorem stack_comp_windows {X N L₁ Z A A' B B' Q Q' U U' W : C} (x : 𝟙_ C ⟶ X) (n : X ⟶ N)
    (l : N ⟶ L₁) (z : L₁ ⟶ Z) (w : Z ⟶ A ⊗ (B ⊗ Q)) (gA : A ⟶ A') (gB : B ⟶ B') (gQ : Q ⟶ Q')
    (p : A' ⟶ U) (q : B' ⊗ Q' ⟶ U') (r : U ⊗ U' ⟶ W) :
    (x ≫ n ≫ (l ≫ z) ≫ w) ≫ ((gA ≫ p) ⊗ₘ ((gB ⊗ₘ gQ) ≫ q)) ≫ r =
      ((x ≫ n ≫ l ≫ z ≫ w) ≫ (gA ⊗ₘ (gB ⊗ₘ gQ))) ≫ (p ⊗ₘ q) ≫ r := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- **Windows of two rows side by side**, each followed by a morphism. -/
theorem flatten_comp_wordWindow {X Y : FreeMonoidalCategory α} {lX lY : List γ} {P Q : C}
    (hX : (labels X).map pt = lX.map pt') (hY : (labels Y).map pt = lY.map pt')
    {uX : LabelledLanes.labelObj (fun a => (S (pt a).1, (pt a).2)) X ⟶ P}
    {uY : LabelledLanes.labelObj (fun a => (S (pt a).1, (pt a).2)) Y ⟶ Q}
    {pX : wordObj (fun x => pointColour S (pt' x)) lX ⟶ P}
    {pY : wordObj (fun x => pointColour S (pt' x)) lY ⟶ Q}
    (hu : uX = (flatten _ X).hom ≫ (wordWindow S hX).hom ≫ pX)
    (hv : uY = (flatten _ Y).hom ≫ (wordWindow S hY).hom ≫ pY) :
    (uX ⊗ₘ uY) = (flatten (fun a => (S (pt a).1, (pt a).2)) (X.tensor Y)).hom ≫
      (wordWindow S (l := labels (X.tensor Y)) (l' := lX ++ lY)
        (by simp only [labels, List.map_append, hX, hY] at *)).hom ≫
        (appendIso _ lX lY).hom ≫ (pX ⊗ₘ pY) := by
  have key : ∀ {U V A B A' B' W W' : C} (a : U ⟶ A) (b : V ⟶ B) (wA : A ⟶ A') (wB : B ⟶ B')
      (p : A' ⟶ P) (q : B' ⟶ Q) (ap : W ≅ A ⊗ B) (w : W ⟶ W') (ap' : W' ⟶ A' ⊗ B'),
      ap.hom ≫ (wA ⊗ₘ wB) = w ≫ ap' →
      ((a ≫ wA ≫ p) ⊗ₘ (b ≫ wB ≫ q)) = ((a ⊗ₘ b) ≫ ap.inv) ≫ w ≫ ap' ≫ (p ⊗ₘ q) :=
    fun a b wA wB p q ap w ap' h => by
      simp only [Category.assoc, ← reassoc_of% h, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom]
  rw [hu, hv]
  exact key _ _ _ _ pX pY (appendIso _ (labels X) (labels Y)) _ _
    (appendIso_comp_wordWindow S hX hY)

/-- **Windows of five rows side by side.** -/
theorem rowWindow_five {K₀ A₀ K₁ B₀ K₂ : List α} {K₀' A₀' K₁' B₀' K₂' : List γ}
    (e₀ : K₀.map pt = K₀'.map pt') (eA : A₀.map pt = A₀'.map pt') (e₁ : K₁.map pt = K₁'.map pt')
    (eB : B₀.map pt = B₀'.map pt') (e₂ : K₂.map pt = K₂'.map pt') :
    let obj := fun x => pointColour S (pt' x)
    ((rowWindow S e₀).hom ⊗ₘ ((rowWindow S eA).hom ⊗ₘ ((rowWindow S e₁).hom ⊗ₘ
        ((rowWindow S eB).hom ⊗ₘ (rowWindow S e₂).hom)))) =
      (flatten (fun a => (S (pt a).1, (pt a).2)) ((listTree K₀).tensor ((listTree A₀).tensor
          ((listTree K₁).tensor ((listTree B₀).tensor (listTree K₂)))))).hom ≫
        (wordWindow S (l' := K₀' ++ (A₀' ++ (K₁' ++ (B₀' ++ K₂'))))
          (by simp [LabelledLanes.labels, labels_listTree, e₀, eA, e₁, eB, e₂])).hom ≫
        ((appendIso obj K₀' _).hom ≫ _ ◁ ((appendIso obj A₀' _).hom ≫
          _ ◁ ((appendIso obj K₁' _).hom ≫ _ ◁ (appendIso obj B₀' K₂').hom))) := by
  intro obj
  have hl : ∀ {w : List α} {w' : List γ}, w.map pt = w'.map pt' →
      (labels (listTree w)).map pt = w'.map pt' := fun {w w'} h => by rw [labels_listTree, h]
  have hsnoc : ∀ {X Y : FreeMonoidalCategory α} {lX lY : List γ},
      (labels X).map pt = lX.map pt' → (labels Y).map pt = lY.map pt' →
      (labels (X.tensor Y)).map pt = (lX ++ lY).map pt' :=
    fun hX hY => by simp only [LabelledLanes.labels, List.map_append, hX, hY]
  have h4 := flatten_comp_wordWindow S (hl eB) (hl e₂) (rowWindow_eq_flatten_id S eB)
    (rowWindow_eq_flatten_id S e₂)
  rw [id_tensorHom_id, Category.comp_id] at h4
  have h3 := flatten_comp_wordWindow S (hl e₁) (hsnoc (hl eB) (hl e₂))
    (rowWindow_eq_flatten_id S e₁) h4
  rw [id_tensorHom] at h3
  have h2 := flatten_comp_wordWindow S (hl eA) (hsnoc (hl e₁) (hsnoc (hl eB) (hl e₂)))
    (rowWindow_eq_flatten_id S eA) h3
  rw [id_tensorHom] at h2
  have h1 := flatten_comp_wordWindow S (hl e₀)
    (hsnoc (hl eA) (hsnoc (hl e₁) (hsnoc (hl eB) (hl e₂)))) (rowWindow_eq_flatten_id S e₀) h2
  rw [id_tensorHom] at h1
  exact h1

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The fold of a corner is the fold of the points it shows, read through windows. -/
theorem cornerFold_eq_window (ev : ∀ p, pointColour S p ⊗ pointColour S (opposite p) ⟶ 𝟙_ C)
    {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a)) {σ' : γ → γ}
    (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x)) {w : List α} {w' : List γ}
    (h : w.map pt = w'.map pt') (h' : (w.map σ).map pt = (w'.map σ').map pt') :
    cornerFold S ev hσ w = ((rowWindow S h).hom ⊗ₘ (rowWindow S h').hom) ≫ rimEval ev hσ' w' := by
  rw [cornerFold, ← rimEval_wordWindow S ev hσ hσ' h h']
  exact tensorHom_comp_tensorHom_assoc _ _ _ _ _

/-- **Cups of two rows side by side, read through windows.** -/
theorem IsCups.comp_flatten_window {β : Type t} {τ : β → β} {σ : α → α} {σ' : γ → γ}
    (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x)) {i : β → α} {f : β → γ}
    (hi : Function.Injective i) (hf : Function.Injective f) (hp : ∀ y, pt (i y) = pt' (f y))
    (hci : ∀ y, σ (i y) = i (τ y)) (hcf : ∀ y, σ' (f y) = f (τ y))
    {cup : ∀ a, 𝟙_ C ⟶ pointColour S (pt a) ⊗ pointColour S (pt (σ a))}
    (hcup : ∀ y (e : pt (σ (i y)) = opposite (pt (i y))), cup (i y) = pointCup θ S (pt (i y)) ≫
      pointColour S (pt (i y)) ◁ eqToHom (congrArg (pointColour S) e).symm)
    {X Y : FreeMonoidalCategory α} {lX lY : List γ} {P Q : C}
    (hX : (labels X).map pt = lX.map pt') (hY : (labels Y).map pt = lY.map pt')
    {m : List β} (hmi : (m.map i).map pt = (labels (X.tensor Y)).map pt)
    (hmf : m.map f = lX ++ lY) (hm : m.Nodup)
    {g : 𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) (m.map i)}
    (hg : IsCups σ cup (m.map i) g)
    {g' : 𝟙_ C ⟶ wordObj (fun x => pointColour S (pt' x)) (lX ++ lY)}
    (hg' : IsCups σ' (fun x => pointCup θ S (pt' x) ≫
      pointColour S (pt' x) ◁ eqToHom (congrArg (pointColour S) (hσ' x)).symm) (lX ++ lY) g')
    {uX : LabelledLanes.labelObj (fun a => (S (pt a).1, (pt a).2)) X ⟶ P}
    {uY : LabelledLanes.labelObj (fun a => (S (pt a).1, (pt a).2)) Y ⟶ Q}
    {pX : wordObj (fun x => pointColour S (pt' x)) lX ⟶ P}
    {pY : wordObj (fun x => pointColour S (pt' x)) lY ⟶ Q}
    (hu : uX = (flatten _ X).hom ≫ (wordWindow S hX).hom ≫ pX)
    (hv : uY = (flatten _ Y).hom ≫ (wordWindow S hY).hom ≫ pY) :
    (g ≫ (wordWindow S hmi).hom ≫
        (flatten (fun a => (S (pt a).1, (pt a).2)) (X.tensor Y)).inv) ≫ (uX ⊗ₘ uY) =
      g' ≫ (appendIso _ lX lY).hom ≫ (pX ⊗ₘ pY) := by
  refine (congrArg (_ ≫ ·) (flatten_comp_wordWindow S hX hY hu hv)).trans ?_
  have key : ∀ {U A B W W' : C} (x : 𝟙_ C ⟶ U) (y : U ⟶ A) (F : B ≅ A) (z : A ⟶ W)
      (r : W ⟶ W') (g : 𝟙_ C ⟶ W), (x ≫ y ≫ z) = g →
      (x ≫ y ≫ F.inv) ≫ F.hom ≫ z ≫ r = g ≫ r := fun x y F z r g h => by
    simp [← h]
  refine key g _ _ _ _ g' ?_
  have hgen : ∀ (l : List γ) (_ : m.map f = l)
      (g' : 𝟙_ C ⟶ wordObj (fun x => pointColour S (pt' x)) l)
      (_ : IsCups σ' (fun x => pointCup θ S (pt' x) ≫
        pointColour S (pt' x) ◁ eqToHom (congrArg (pointColour S) (hσ' x)).symm) l g')
      (h : (m.map i).map pt = l.map pt'), g ≫ (wordWindow S h).hom = g' := by
    rintro _ rfl g' hg' h
    exact IsCups.comp_wordWindow S hσ' hi hf hp hci hcf hm hcup hg hg' h
  have hXY : (labels (X.tensor Y)).map pt = (lX ++ lY).map pt' := by
    simp only [LabelledLanes.labels, List.map_append, hX, hY]
  exact (congrArg (g ≫ ·) (eqToHom_trans (wordObj_eq_of_map_eq S hmi)
    (wordObj_eq_of_map_eq S hXY))).trans (hgen _ hmf g' hg' (hmi.trans hXY))

end Flatten

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*}
  [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ) (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)
  (L : PlaquetteCurves Γ P) (act : P → Bool) (lab : P → M)
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {b : {dir : E → D // Γ.IsBranching dir}} (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent)
  (c : (x : E ⊕ V) → T.SiteBasis Γ x) (k : ∀ e, EdgeChoice b (netBundle L act b.1 T lab) c e)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **The content of a splitting vertex.** On rows of labels that show the words at the root, the
coupon with the created cups, the lanes with the root last and the rest of the vertex, followed
by windows and end maps in junctions, is the combination of the new coupons. -/
theorem vertexRow_eq_sum_rootFactor (hθ : TensorCat.IsRibbon θ)
    (hcup : letI := ν.realMonoidal
      ∀ p, Functor.LaxMonoidal.ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup p) ≫
          Functor.OplaxMonoidal.δ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
            ((e p).hom ⊗ₘ (e (opposite p)).hom) = pointCup θ S p)
    (hev : letI := ν.realMonoidal
      ∀ p, Functor.LaxMonoidal.μ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
          (realFunctor T S).map (adjointHom (Modular.cup p)) ≫
            Functor.OplaxMonoidal.η (realFunctor T S) =
        ((e p).hom ⊗ₘ (e (opposite p)).hom) ≫ pointCap θ S p)
    (v : V) {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) ≠ rootDart b.2 hΓ v)
    (row : S (k (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))).1 ⊗
        (S (k (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))).1 ⊗
          (S (k (Γ.edge (rootDart b.2 hΓ v))).1)ᘁ) ⟶
      G.coupColour (G.alongBranching b.1) (fun e => S (choiceLabel c k e)) v)
    (hrow : ∀ i, G.vertexBasis b.2 hΓ σ (choiceLabel c k) v i = σ.splitCoupon _ _ _ i ≫ row)
    {α β : Type u} {pt : α → M × Bool} {rim : α → α} (hrim : ∀ a, pt (rim a) = opposite (pt a))
    {τ : β → β} {i : β → α} {f : β → Γ.SidePoint L.mid L.corner} (hi : Function.Injective i)
    (hf : Function.Injective f) (hp : ∀ y, pt (i y) = Modular.pointLabel L lab (f y))
    {chord : α → α} (hci : ∀ y, chord (i y) = i (τ y))
    (hcf : ∀ y, vertexChord L false (f y) = f (τ y))
    {cup : ∀ a, 𝟙_ C ⟶ pointColour S (pt a) ⊗ pointColour S (pt (chord a))}
    (hcupα : ∀ y (e : pt (chord (i y)) = opposite (pt (i y))),
      cup (i y) = pointCup θ S (pt (i y)) ≫
        pointColour S (pt (i y)) ◁ eqToHom (congrArg (pointColour S) e).symm)
    {wA wB wR : Bool → List α} {w₀ w₁ w₂ : List α} {la lb lc : α}
    (h₀ : w₀.map pt =
      (cornerWord L act (rootDart b.2 hΓ v) false 0).map (Modular.pointLabel L lab))
    (h₁ : w₁.map pt =
      (cornerWord L act (rootDart b.2 hΓ v) false 1).map (Modular.pointLabel L lab))
    (h₂ : w₂.map pt =
      (cornerWord L act (rootDart b.2 hΓ v) false 2).map (Modular.pointLabel L lab))
    (hA : ∀ top, (wA top).map pt =
      (bundleWord L act b.1 (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))) top).map
        (Modular.pointLabel L lab))
    (hB : ∀ top, (wB top).map pt =
      (bundleWord L act b.1 (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v))) top).map
        (Modular.pointLabel L lab))
    (hR : ∀ top, (wR top).map pt =
      ((bundleWord L act b.1 (Γ.edge (rootDart b.2 hΓ v)) top).map joinPoint).reverse.map
        (Modular.pointLabel L lab))
    {m : Bool → List β} (hm : ∀ top, (m top).Nodup)
    (hmi : ∀ top, (m top).map i =
      ((bif top then w₀.map rim else w₀) ++ (wA top ++ ((bif top then w₁.map rim else w₁) ++
        (wB top ++ bif top then w₂.map rim else w₂)))) ++ wR top)
    (hmf : ∀ top, (m top).map f =
      (cornerSheet L act (rootDart b.2 hΓ v) false 0 top ++
        (bundleWord L act b.1 (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))) top ++
          (cornerSheet L act (rootDart b.2 hΓ v) false 1 top ++
            (bundleWord L act b.1 (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v))) top ++
              cornerSheet L act (rootDart b.2 hΓ v) false 2 top)))) ++
        ((bundleWord L act b.1 (Γ.edge (rootDart b.2 hΓ v)) top).map joinPoint).reverse)
    {gB : 𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) ((m false).map i)}
    {gT : 𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) ((m true).map i)}
    (hgB : IsCups chord cup _ gB) (hgT : IsCups chord cup _ gT)
    {φ : 𝟙_ C ⟶ labelObj (pointLabel S pt) (((FreeMonoidalCategory.of la).tensor
      (.of lb)).tensor (.of lc))}
    {ea : labelObj (pointLabel S pt) (.of la) ⟶
      S (configLabel b.1 c (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))))}
    {eb : labelObj (pointLabel S pt) (.of lb) ⟶
      S (configLabel b.1 c (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v))))}
    {ec : labelObj (pointLabel S pt) (.of lc) ⟶
      (S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v))))ᘁ}
    (hφ : φ ≫ ((ea ⊗ₘ eb) ⊗ₘ ec) =
      η_ (S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v))))
          (S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v))))ᘁ ≫ σ.split _ _ _ x₀ ▷ _) :
    let tA := (listTree (wA false), listTree (wA true))
    let tB := (listTree (wB false), listTree (wB true))
    let tR := (listTree (wR false), listTree (wR true))
    let Q := restPair rim tA tB w₀ w₁ w₂
    let nB : 𝟙_ C ⟶ labelObj (pointLabel S pt) (Q.1.tensor tR.1) :=
      gB ≫ (wordWindow S (pt' := pt) (l' := LabelledLanes.labels (Q.1.tensor tR.1))
        (by simp [Q, tR, tA, tB, hmi, labels_listTree, LabelledLanes.labels])).hom ≫
        (flatten (pointLabel S pt) (Q.1.tensor tR.1)).inv
    let nT : 𝟙_ C ⟶ labelObj (pointLabel S pt) (Q.2.tensor tR.2) :=
      gT ≫ (wordWindow S (pt' := pt) (l' := LabelledLanes.labels (Q.2.tensor tR.2))
        (by simp [Q, tR, tA, tB, hmi, labels_listTree, LabelledLanes.labels])).hom ≫
        (flatten (pointLabel S pt) (Q.2.tensor tR.2)).inv
    (φ ≫ create (q := sheetObj (pointLabel S pt) (sheetTensor Q tR)) (nB ×ₘ nT) _ ≫
        rootValue S (pointCap θ S) hrim tR tA tB (.of la) (.of lb) (.of lc) w₀ w₁ w₂ ≫
          (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ≫
      (((((rowWindow S (hA false)).hom ⊗ₘ (rowWindow S (hA true)).hom) ⊗ₘ ea) ≫
          ν.legEnd e (bundleWord L act b.1 _) (k _).2) ⊗ₘ
        (((((rowWindow S (hB false)).hom ⊗ₘ (rowWindow S (hB true)).hom) ⊗ₘ eb) ≫
            ν.legEnd e (bundleWord L act b.1 _) (k _).2) ⊗ₘ
          ((ec ⊗ₘ ((rowWindow S (hR true)).hom ⊗ₘ (rowWindow S (hR false)).hom)) ≫
            ν.rootEnd e (pointLabel_joinPoint lab) (bundleWord L act b.1 _) (k _).2))) ≫ row =
      ∑ l, (rootFactor Γ b v (netKernels L act lab B b) l (localConfig Γ b.1 c v)
          (fun d => (k (Γ.edge d)).junction) * weightRatio b c v l) •
        G.vertexCoupon b.2 hΓ σ (choiceLabel c k) v l := by
  intro tA tB tR Q nB nT
  obtain ⟨hrv, hr⟩ := rootDart_spec b.2 hΓ v
  have hout : b.1 (Γ.edge (rootDart b.2 hΓ v)) = rootDart b.2 hΓ v ↔ false = true :=
    iff_of_false ho Bool.false_ne_true
  obtain ⟨g, hg, hn⟩ := exists_isCups_rootRotate_netRowWord ν e L act lab hθ hcup b.2 hr hout
  -- the corners of the top sheet
  have hj : ∀ {w : List α} {w' : List (Γ.SidePoint L.mid L.corner)},
      w.map pt = w'.map (Modular.pointLabel L lab) →
      (w.map rim).map pt = (w'.map joinPoint).map (Modular.pointLabel L lab) := fun {w w'} h => by
    have h' := congrArg (List.map opposite) h
    simpa [List.map_map, Function.comp_def, hrim, pointLabel_joinPoint] using h'
  rw [← turnedVertex_eq_sum_rootFactor ν e L act lab G hΓ c k hθ hev v hx ho row hrow]
  refine Eq.trans ?_ (congrArg (· ≫ _) (create_rootLanes_eq_turnedVertex (θ := θ)
      (R' := sheetObj (pointLabel S pt) tR)
      (K₀' := sheetObj (pointLabel S pt) (cornerPair rim w₀))
      (A' := sheetObj (pointLabel S pt) tA) (K₁' := sheetObj (pointLabel S pt) (cornerPair rim w₁))
      (B' := sheetObj (pointLabel S pt) tB) (K₂' := sheetObj (pointLabel S pt) (cornerPair rim w₂))
      (g₀ := ((rowWindow S h₀).hom, (rowWindow S (hj h₀)).hom))
      (gA := ((rowWindow S (hA false)).hom, (rowWindow S (hA true)).hom))
      (g₁ := ((rowWindow S h₁).hom, (rowWindow S (hj h₁)).hom))
      (gB := ((rowWindow S (hB false)).hom, (rowWindow S (hB true)).hom))
      (g₂ := ((rowWindow S h₂).hom, (rowWindow S (hj h₂)).hom))
      (gR := ((rowWindow S (hR false)).hom, (rowWindow S (hR true)).hom))
      (n' := (nB ×ₘ nT)) ?_ (cornerFold_eq_window S _ hrim (pointLabel_joinPoint lab) h₀ (hj h₀))
      (cornerFold_eq_window S _ hrim (pointLabel_joinPoint lab) h₁ (hj h₁))
      (cornerFold_eq_window S _ hrim (pointLabel_joinPoint lab) h₂ (hj h₂)) hφ))
  · exact (congrArg (fun z => _ ≫ z ≫ row) (congrArg (_ ⊗ₘ ·)
      (tensorHom_comp_tensorHom _ _ _ _).symm)).trans
        (stack_comp_windows φ _ _ _ _ _ _ _ _ _ row)
  · rw [hn]
    refine Prod.ext ?_ ?_
    · exact IsCups.comp_flatten_window S (pointLabel_vertexChord lab false) hi hf hp hci hcf hcupα
        _ _ _ (hmf false) (hm false) hgB (hg false)
        (rowWindow_five S h₀ (hA false) h₁ (hB false) h₂)
        (rowWindow_eq_flatten_id S (hR false)) |>.trans
          (congrArg (fun z => g false ≫ _ ≫ z) (tensorHom_id _ _))
    · exact IsCups.comp_flatten_window S (pointLabel_vertexChord lab false) hi hf hp hci hcf hcupα
        _ _ _ (hmf true) (hm true) hgT (hg true)
        (rowWindow_five S (hj h₀) (hA true) (hj h₁) (hB true) (hj h₂))
        (rowWindow_eq_flatten_id S (hR true)) |>.trans
          (congrArg (fun z => g true ≫ _ ≫ z) (tensorHom_id _ _))

end LatticeConjectures.Skein

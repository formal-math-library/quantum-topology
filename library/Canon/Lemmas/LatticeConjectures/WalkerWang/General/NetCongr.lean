import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# The nets of selected curves see the labels of those curves alone

The bundles on the edges and the families at the vertices are made from the points of the
selected curves, so labellings of the plaquettes that agree on the selection give one operator.
Since the objects of the two bundles are equal only by a proof, the parts are compared by
heterogeneous equality.

## Main results

* `LatticeConjectures.Modular.wordCups_heq`: cups see the labels of their word alone.
* `LatticeConjectures.Modular.netOperator_congr`: the operator sees the labels of the selection
  alone.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

section Cups

variable {α : Type*} {C : Type*} [Category C] [MonoidalCategory C] {obj obj' : α → C}

/-- The object of a word depends on the objects of its points alone. -/
theorem wordObj_congr : ∀ {l : List α}, (∀ a ∈ l, obj a = obj' a) →
    wordObj obj l = wordObj obj' l
  | [], _ => rfl
  | a :: l, h => by
    simp only [wordObj]
    rw [h a List.mem_cons_self, wordObj_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Splitting a word depends on the objects of its points alone. -/
theorem appendIso_heq : ∀ {l₁ l₂ : List α}, (∀ a ∈ l₁ ++ l₂, obj a = obj' a) →
    appendIso obj l₁ l₂ ≍ appendIso obj' l₁ l₂
  | [], l₂, h => by
    have key : ∀ w w' : C, w = w' → (λ_ w).symm ≍ (λ_ w').symm := by
      rintro _ _ rfl
      rfl
    exact key _ _ (wordObj_congr (l := l₂) h)
  | a :: l₁, l₂, h => by
    have h' : ∀ x ∈ l₁ ++ l₂, obj x = obj' x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have key : ∀ {w w' u u' v v' x x' : C} (i : w ≅ u ⊗ v) (i' : w' ≅ u' ⊗ v'), w = w' → u = u' →
        v = v' → x = x' → i ≍ i' →
          whiskerLeftIso x i ≪≫ (α_ x u v).symm ≍ whiskerLeftIso x' i' ≪≫ (α_ x' u' v').symm := by
      rintro _ _ _ _ _ _ _ _ i i' rfl rfl rfl rfl hi
      cases hi
      rfl
    exact key _ _ (wordObj_congr h') (wordObj_congr fun x hx => h' x (List.mem_append_left _ hx))
      (wordObj_congr fun x hx => h' x (List.mem_append_right _ hx)) (h a List.mem_cons_self)
      (appendIso_heq h')

/-- An arch over equal morphisms. -/
theorem archHom_heq {σ : α → α} {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)}
    {cup' : ∀ a, 𝟙_ C ⟶ obj' a ⊗ obj' (σ a)} {a : α} {l₁ l₂ : List α}
    (h : ∀ x ∈ a :: (l₁ ++ σ a :: l₂), obj x = obj' x) (hc : cup a ≍ cup' a)
    {f : 𝟙_ C ⟶ wordObj obj l₁} {g : 𝟙_ C ⟶ wordObj obj l₂} {f' : 𝟙_ C ⟶ wordObj obj' l₁}
    {g' : 𝟙_ C ⟶ wordObj obj' l₂} (hf : f ≍ f') (hg : g ≍ g') :
    archHom σ cup a f g ≍ archHom σ cup' a f' g' := by
  have h' : ∀ x ∈ l₁ ++ σ a :: l₂, obj x = obj' x := fun x hx => h x (List.mem_cons_of_mem _ hx)
  have key : ∀ {w w' u u' v v' x x' y y' : C} (c : 𝟙_ C ⟶ x ⊗ y) (c' : 𝟙_ C ⟶ x' ⊗ y')
      (i : w ≅ u ⊗ (y ⊗ v)) (i' : w' ≅ u' ⊗ (y' ⊗ v')) (p : 𝟙_ C ⟶ u) (p' : 𝟙_ C ⟶ u')
      (q : 𝟙_ C ⟶ v) (q' : 𝟙_ C ⟶ v'), w = w' → u = u' → v = v' → x = x' → y = y' →
      c ≍ c' → i ≍ i' → p ≍ p' → q ≍ q' →
        c ≫ x ◁ ((ρ_ y).inv ≫ y ◁ q ≫ (λ_ _).inv ≫ p ▷ _ ≫ i.inv) ≍
          c' ≫ x' ◁ ((ρ_ y').inv ≫ y' ◁ q' ≫ (λ_ _).inv ≫ p' ▷ _ ≫ i'.inv) := by
    rintro _ _ _ _ _ _ _ _ _ _ c c' i i' p p' q q' rfl rfl rfl rfl rfl hc hi hp hq
    cases hc; cases hi; cases hp; cases hq
    rfl
  exact key _ _ _ _ f f' g g' (wordObj_congr h')
    (wordObj_congr fun x hx => h' x (List.mem_append_left _ hx))
    (wordObj_congr fun x hx => h' x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
    (h a List.mem_cons_self) (h' (σ a) (List.mem_append_right _ List.mem_cons_self)) hc
    (appendIso_heq h') hf hg

/-- Cups are carried to a matching of equal objects. -/
theorem IsCups.exists_heq {σ : α → α} {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)}
    {cup' : ∀ a, 𝟙_ C ⟶ obj' a ⊗ obj' (σ a)} {l : List α} {f : 𝟙_ C ⟶ wordObj obj l}
    (hf : IsCups σ cup l f) : (∀ a ∈ l, obj a = obj' a) → (∀ a ∈ l, cup a ≍ cup' a) →
      ∃ f', IsCups σ cup' l f' ∧ f ≍ f' := by
  induction hf with
  | nil => exact fun _ _ => ⟨_, .nil, HEq.rfl⟩
  | @arch a l₁ l₂ f g _ _ ihf ihg =>
    intro ho hc
    obtain ⟨f', hf', ef⟩ := ihf (fun x hx => ho x (by simp [hx])) fun x hx => hc x (by simp [hx])
    obtain ⟨g', hg', eg⟩ := ihg (fun x hx => ho x (by simp [hx])) fun x hx => hc x (by simp [hx])
    exact ⟨_, .arch a hf' hg', archHom_heq ho (hc a List.mem_cons_self) ef eg⟩

universe w in
/-- Choices from equal predicates on equal types agree. -/
theorem choose_heq {β β' : Type w} {p : β → Prop} {q : β' → Prop} (e : β = β')
    (h : ∀ x y, x ≍ y → (p x ↔ q y)) (hp : ∃ x, p x) (hq : ∃ y, q y) :
    hp.choose ≍ hq.choose := by
  subst e
  obtain rfl : p = q := funext fun x => propext (h x x HEq.rfl)
  rfl

end Cups

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

section Caps

variable {α : Type*} {pt pt' : α → M × Bool} {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))
  (hσ' : ∀ a, pt' (σ a) = opposite (pt' a))

include hσ hσ' in
omit [Fintype M] [DecidableEq M] in
/-- Equal points have equal partners. -/
theorem partner_congr {a : α} (h : pt a = pt' a) : pt (σ a) = pt' (σ a) := by rw [hσ, hσ', h]

/-- The cup at a point sees that point alone. -/
theorem cupAt_heq {a : α} (h : pt a = pt' a) :
    cupAt (T := T) hσ a ≍ cupAt (T := T) hσ' a := by
  have key : ∀ {p p' q q' : M × Bool} (k : q = opposite p) (k' : q' = opposite p'), p = p' →
      (cup (T := T) p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) k.symm)) ≍
        (cup (T := T) p' ≫ pointObj T p' ◁ eqToHom (congrArg (pointObj T) k'.symm)) := by
    rintro p _ _ _ rfl rfl rfl
    rfl
  exact key (hσ a) (hσ' a) h

/-- The cap at a point sees that point alone. -/
theorem capAt_heq {a : α} (h : pt a = pt' a) :
    capAt (T := T) hσ a ≍ capAt (T := T) hσ' a := by
  have key : ∀ {x x' y y' : T.Obj} (c : 𝟙_ T.Obj ⟶ x ⊗ y) (c' : 𝟙_ T.Obj ⟶ x' ⊗ y'),
      x = x' → y = y' → c ≍ c' → adjointHom c ≍ adjointHom c' := by
    rintro _ _ _ _ c c' rfl rfl hc
    cases hc
    rfl
  exact key _ _ (congrArg (pointObj T) h) (congrArg (pointObj T) (partner_congr hσ hσ' h))
    (cupAt_heq hσ hσ' h)

/-- The fold at a point sees that point alone. -/
theorem foldCap_heq (B : T.Braiding) {a : α} (h : pt a = pt' a) :
    foldCap (T := T) hσ B a ≍ foldCap (T := T) hσ' B a := by
  have key : ∀ {x x' y y' : T.Obj} (z : ℂ) (c : x ⊗ y ⟶ 𝟙_ T.Obj) (c' : x' ⊗ y' ⟶ 𝟙_ T.Obj),
      x = x' → y = y' → c ≍ c' → z • c ≍ z • c' := by
    rintro _ _ _ _ z c c' rfl rfl hc
    cases hc
    rfl
  simp only [foldCap, h]
  exact key _ _ _ (congrArg (pointObj T) h) (congrArg (pointObj T) (partner_congr hσ hσ' h))
    (capAt_heq hσ hσ' h)

/-- The object of a word sees the points of the word alone. -/
theorem pointsObj_congr {l : List α} (h : ∀ a ∈ l, pt a = pt' a) :
    pointsObj T pt l = pointsObj T pt' l :=
  wordObj_congr fun a ha => by rw [h a ha]

include hσ hσ' in
/-- The object of the partners of a word sees the word alone. -/
theorem pointsObj_map_congr {w acc : List α} (hw : ∀ a ∈ w, pt a = pt' a)
    (h : ∀ a ∈ acc, pt a = pt' a) :
    pointsObj T pt ((w.map σ).reverseAux acc) = pointsObj T pt' ((w.map σ).reverseAux acc) :=
  pointsObj_congr fun x hx => by
    rw [List.reverseAux_eq, List.mem_append, List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact partner_congr hσ hσ' (hw y hy)
    · exact h x hx

/-- Nested caps see their words alone. -/
theorem nestedCap_heq : ∀ {w acc : List α}, (∀ a ∈ w, pt a = pt' a) →
    (∀ a ∈ acc, pt a = pt' a) → nestedCap (T := T) hσ w acc ≍ nestedCap (T := T) hσ' w acc
  | [], acc, _, h => by
    have key : ∀ v v' : T.Obj, v = v' → (λ_ v).hom ≍ (λ_ v').hom := by
      rintro _ _ rfl
      rfl
    exact key _ _ (pointsObj_congr h)
  | a :: w, acc, hw, h => by
    have ha := hw a List.mem_cons_self
    have hw' : ∀ x ∈ w, pt x = pt' x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have h' : ∀ x ∈ σ a :: acc, pt x = pt' x :=
      List.forall_mem_cons.2 ⟨partner_congr hσ hσ' ha, h⟩
    have key : ∀ {x x' y y' u u' v v' t t' : T.Obj} (c : x ⊗ y ⟶ 𝟙_ T.Obj)
        (c' : x' ⊗ y' ⟶ 𝟙_ T.Obj) (f : u ⊗ t ⟶ y ⊗ v) (f' : u' ⊗ t' ⟶ y' ⊗ v'),
        x = x' → y = y' → u = u' → v = v' → t = t' → c ≍ c' → f ≍ f' →
          (α_ x u t).hom ≫ x ◁ f ≫ (α_ x y v).inv ≫ c ▷ v ≫ (λ_ v).hom ≍
            (α_ x' u' t').hom ≫ x' ◁ f' ≫ (α_ x' y' v').inv ≫ c' ▷ v' ≫ (λ_ v').hom := by
      rintro _ _ _ _ _ _ _ _ _ _ c c' f f' rfl rfl rfl rfl rfl hc hf
      cases hc; cases hf
      rfl
    exact key _ _ _ _ (congrArg (pointObj T) ha)
      (congrArg (pointObj T) (partner_congr hσ hσ' ha)) (pointsObj_congr hw')
      (pointsObj_congr h) (pointsObj_map_congr hσ hσ' (w := w) (acc := σ a :: acc) hw' h')
      (capAt_heq hσ hσ' ha)
      (nestedCap_heq hw' h')

/-- Caps across the sheets see their word alone. -/
theorem rimCap_heq (B : T.Braiding) : ∀ {w : List α}, (∀ a ∈ w, pt a = pt' a) →
    rimCap (T := T) hσ B w ≍ rimCap (T := T) hσ' B w
  | [], _ => HEq.rfl
  | a :: w, hw => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    have ha := hw a List.mem_cons_self
    have hw' : ∀ x ∈ w, pt x = pt' x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have key : ∀ {x x' y y' u u' v v' : T.Obj} (c : x ⊗ y ⟶ 𝟙_ T.Obj) (c' : x' ⊗ y' ⟶ 𝟙_ T.Obj)
        (f : (tensor T.Obj).obj (u, v) ⟶ 𝟙_ T.Obj) (f' : (tensor T.Obj).obj (u', v') ⟶ 𝟙_ T.Obj),
        x = x' → y = y' → u = u' → v = v' → c ≍ c' → f ≍ f' →
          pairCap (k' := (x, y)) (k := (u, v)) c f ≍
            pairCap (k' := (x', y')) (k := (u', v')) c' f' := by
      rintro _ _ _ _ _ _ _ _ c c' f f' rfl rfl rfl rfl hc hf
      cases hc; cases hf
      rfl
    exact key _ _ _ _ (congrArg (pointObj T) ha)
      (congrArg (pointObj T) (partner_congr hσ hσ' ha)) (pointsObj_congr hw')
      (pointsObj_congr fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact partner_congr hσ hσ' (hw' y hy))
      (foldCap_heq hσ hσ' B ha) (rimCap_heq B hw')

/-- The caps of a bundle see its words alone. -/
theorem bundleCap_heq (B : T.Braiding) {w : Bool → List α}
    (hw : ∀ i, ∀ a ∈ w i, pt a = pt' a) :
    bundleCap (T := T) hσ B w ≍ bundleCap (T := T) hσ' B w := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ {x x' y y' u u' v v' : T.Obj} (f : x ⊗ u ⟶ 𝟙_ T.Obj) (f' : x' ⊗ u' ⟶ 𝟙_ T.Obj)
      (g : y ⊗ v ⟶ 𝟙_ T.Obj) (g' : y' ⊗ v' ⟶ 𝟙_ T.Obj),
      x = x' → y = y' → u = u' → v = v' → f ≍ f' → g ≍ g' →
        μ (tensor T.Obj) (x, y) (u, v) ≫
            (tensor T.Obj).map (X := ((x, y) : T.Obj × T.Obj) ⊗ (u, v))
              (Y := 𝟙_ (T.Obj × T.Obj)) (f, g) ≫ η (tensor T.Obj) ≍
          μ (tensor T.Obj) (x', y') (u', v') ≫
            (tensor T.Obj).map (X := ((x', y') : T.Obj × T.Obj) ⊗ (u', v'))
              (Y := 𝟙_ (T.Obj × T.Obj)) (f', g') ≫ η (tensor T.Obj) := by
    rintro _ _ _ _ _ _ _ _ f f' g g' rfl rfl rfl rfl hf hg
    cases hf; cases hg
    rfl
  exact key _ _ _ _ (pointsObj_congr (hw false)) (pointsObj_congr (hw true))
    (pointsObj_map_congr hσ hσ' (hw false) (by simp))
    (pointsObj_map_congr hσ hσ' (hw true) (by simp))
    (nestedCap_heq hσ hσ' (hw false) (by simp)) (nestedCap_heq hσ hσ' (hw true) (by simp))

/-- **The cups of a word see the labels of its points alone.** -/
theorem wordCups_heq {l : List α} (hl : ∀ a ∈ l, pt a = pt' a) :
    wordCups (T := T) hσ l ≍ wordCups (T := T) hσ' l := by
  classical
  have ho : ∀ a ∈ l, pointObj T (pt a) = pointObj T (pt' a) := fun a ha => by rw [hl a ha]
  have e : (𝟙_ T.Obj ⟶ pointsObj T pt l) = (𝟙_ T.Obj ⟶ pointsObj T pt' l) := by
    rw [pointsObj_congr hl]
  have key : ∀ f f', f ≍ f' →
      (IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) l f ↔
        IsCups (obj := fun a => pointObj T (pt' a)) σ (cupAt hσ') l f') := by
    intro f f' hff
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨g, hg, hfg⟩ := h.exists_heq ho fun a ha => cupAt_heq hσ hσ' (hl a ha)
      exact eq_of_heq (hff.symm.trans hfg) ▸ hg
    · obtain ⟨g, hg, hfg⟩ := h.exists_heq (fun a ha => (ho a ha).symm)
        fun a ha => cupAt_heq hσ' hσ (hl a ha).symm
      exact eq_of_heq (hff.trans hfg) ▸ hg
  unfold wordCups
  by_cases h : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) l f
  · obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg, hfg⟩ := hf.exists_heq ho fun a ha => cupAt_heq hσ hσ' (hl a ha)
    rw [dif_pos ⟨f, hf⟩, dif_pos ⟨g, hg⟩]
    exact choose_heq e key _ _
  · have h' : ¬ ∃ f, IsCups (obj := fun a => pointObj T (pt' a)) σ (cupAt hσ') l f := by
      rintro ⟨f, hf⟩
      obtain ⟨g, hg, -⟩ := hf.exists_heq (fun a ha => (ho a ha).symm)
        fun a ha => cupAt_heq hσ' hσ (hl a ha).symm
      exact h ⟨g, hg⟩
    rw [dif_neg h, dif_neg h', pointsObj_congr (T := T) hl]

end Caps

section Nets

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) {act : P → Bool}
  {dir : E → D} {lab lab' : P → M} (h : ∀ p, act p = true → lab p = lab' p)

omit [Fintype M] [DecidableEq M] in
include h in
/-- Selected points see the labels of the selection alone. -/
theorem pointLabel_congr_of_mem {l : List (Γ.SidePoint L.mid L.corner)} :
    ∀ x ∈ selectPoints L act l, pointLabel L lab x = pointLabel L lab' x := fun x hx => by
  rw [selectPoints, List.mem_filter] at hx
  exact Prod.ext (h _ hx.2) rfl

omit [Fintype M] [DecidableEq M] in
include h in
/-- The same from across the sides. -/
theorem pointLabel_congr_of_mem_map {l : List (Γ.SidePoint L.mid L.corner)} :
    ∀ x ∈ (selectPoints L act l).map joinPoint, pointLabel L lab x = pointLabel L lab' x :=
  fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [selectPoints, List.mem_filter] at hy
    exact Prod.ext (h _ (by rw [pointCurve_joinPoint]; exact hy.2)) rfl

omit [Fintype M] [DecidableEq M] in
include h in
/-- The points on a corner in either sheet. -/
theorem pointLabel_congr_cornerSheet (r : D) (out : Bool) (i : Fin 3) (top : Bool) :
    ∀ x ∈ cornerSheet L act r out i top, pointLabel L lab x = pointLabel L lab' x := by
  cases top
  · exact pointLabel_congr_of_mem L h
  · exact pointLabel_congr_of_mem_map L h

omit [Fintype M] [DecidableEq M] in
include h in
/-- The points of the word of a vertex. -/
theorem pointLabel_congr_vertexWord (r : D) (out top : Bool) :
    ∀ x ∈ vertexWord L act dir r out top, pointLabel L lab x = pointLabel L lab' x := fun x hx => by
  simp only [vertexWord, List.mem_append, List.mem_reverse] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · exact pointLabel_congr_of_mem_map L h x hx
  · exact pointLabel_congr_cornerSheet L h r out 0 top x hx
  · exact pointLabel_congr_of_mem L h x hx
  · exact pointLabel_congr_cornerSheet L h r out 1 top x hx
  · exact pointLabel_congr_of_mem L h x hx
  · exact pointLabel_congr_cornerSheet L h r out 2 top x hx

include h in
/-- The bundle on an edge sees the labels of the selection alone. -/
theorem netBundle_congr (e : E) :
    netBundle L act dir T lab e = netBundle L act dir T lab' e := by
  simp only [netBundle, sheetPair, bundleWord]
  rw [pointsObj_congr (T := T) (pointLabel_congr_of_mem L h),
    pointsObj_congr (T := T) (pointLabel_congr_of_mem L h)]

/-- Splitting a word into six sees the objects of its points alone. -/
theorem sixSplit_heq {α C : Type*} [Category C] [MonoidalCategory C] {obj obj' : α → C}
    {l₁ l₂ l₃ l₄ l₅ l₆ : List α}
    (ho : ∀ a ∈ l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆)))), obj a = obj' a) :
    sixSplit obj l₁ l₂ l₃ l₄ l₅ l₆ ≍ sixSplit obj' l₁ l₂ l₃ l₄ l₅ l₆ := by
  have h₂ := fun a ha => ho a (List.mem_append_right _ ha)
  have h₃ := fun a ha => h₂ a (List.mem_append_right _ ha)
  have h₄ := fun a ha => h₃ a (List.mem_append_right _ ha)
  have h₅ := fun a ha => h₄ a (List.mem_append_right _ ha)
  have key : ∀ {u v w u' v' w' : C} (i : w ≅ u ⊗ v) (i' : w' ≅ u' ⊗ v') {x x' : C} (f : v ⟶ x)
      (f' : v' ⟶ x'), w = w' → u = u' → v = v' → x = x' → i ≍ i' → f ≍ f' →
        i.hom ≫ u ◁ f ≍ i'.hom ≫ u' ◁ f' := by
    rintro _ _ _ _ _ _ i i' _ _ f f' rfl rfl rfl rfl hi hf
    cases hi; cases hf
    rfl
  have last : ∀ {u v w u' v' w' : C} (i : w ≅ u ⊗ v) (i' : w' ≅ u' ⊗ v'),
      w = w' → u = u' → v = v' → i ≍ i' → i.hom ≍ i'.hom := by
    rintro _ _ _ _ _ _ i i' rfl rfl rfl hi
    cases hi
    rfl
  have e₁ := wordObj_congr fun a ha => ho a (List.mem_append_left _ ha)
  have e₂ := wordObj_congr fun a ha => h₂ a (List.mem_append_left _ ha)
  have e₃ := wordObj_congr fun a ha => h₃ a (List.mem_append_left _ ha)
  have e₄ := wordObj_congr fun a ha => h₄ a (List.mem_append_left _ ha)
  have e₅ := wordObj_congr fun a ha => h₅ a (List.mem_append_left _ ha)
  have e₆ := wordObj_congr fun a ha => h₅ a (List.mem_append_right _ ha)
  refine key _ _ _ _ (wordObj_congr ho) e₁ (wordObj_congr h₂) (by rw [e₂, e₃, e₄, e₅, e₆])
    (appendIso_heq ho) (key _ _ _ _ (wordObj_congr h₂) e₂ (wordObj_congr h₃)
      (by rw [e₃, e₄, e₅, e₆]) (appendIso_heq h₂) (key _ _ _ _ (wordObj_congr h₃) e₃
        (wordObj_congr h₄) (by rw [e₄, e₅, e₆]) (appendIso_heq h₃) (key _ _ _ _
          (wordObj_congr h₄) e₄ (wordObj_congr h₅) (by rw [e₅, e₆]) (appendIso_heq h₄)
          (last _ _ (wordObj_congr h₅) e₅ e₆ (appendIso_heq h₅)))))

variable (B : T.Braiding)

include h in
/-- The family of a root sees the labels of the selection alone. -/
theorem netFamily_heq (r : D) (out : Bool) :
    netFamily (T := T) L act dir lab B r out ≍ netFamily (T := T) L act dir lab' B r out := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hv := fun top => pointLabel_congr_vertexWord L (dir := dir) h r out top
  have ho := fun top a ha => congrArg (pointObj T) (hv top a ha)
  have hw := fun e top => pointsObj_congr (T := T)
    (pointLabel_congr_of_mem L h (l := edgeWord L dir e top))
  have hR := fun e top => pointsObj_congr (T := T) (pt := pointLabel L lab)
    (pt' := pointLabel L lab')
    fun x (hx : x ∈ ((bundleWord L act dir e top).map joinPoint).reverse) =>
      pointLabel_congr_of_mem_map L h x (List.mem_reverse.1 hx)
  have hK := fun i top => pointsObj_congr (T := T) (pointLabel_congr_cornerSheet L h r out i top)
  have hn : ∀ top, wordCups (T := T) (pointLabel_vertexChord (L := L) lab out)
        (vertexWord L act dir r out top) ≫ sixSplit _ _ _ _ _ _ _ ≍
      wordCups (T := T) (pointLabel_vertexChord (L := L) lab' out)
        (vertexWord L act dir r out top) ≫ sixSplit _ _ _ _ _ _ _ := fun top => by
    have key : ∀ {X X' Y Y' : T.Obj} (f : 𝟙_ T.Obj ⟶ X) (f' : 𝟙_ T.Obj ⟶ X') (g : X ⟶ Y)
        (g' : X' ⟶ Y'), X = X' → Y = Y' → f ≍ f' → g ≍ g' → f ≫ g ≍ f' ≫ g' := by
      rintro _ _ _ _ f f' g g' rfl rfl hf hg
      cases hf; cases hg
      rfl
    refine key _ _ _ _ (pointsObj_congr (hv top)) ?_ (wordCups_heq _ _ (hv top))
      (sixSplit_heq (ho top))
    exact congrArg₂ _ (hR _ top) (congrArg₂ _ (hK 0 top) (congrArg₂ _ (hw _ top)
      (congrArg₂ _ (hK 1 top) (congrArg₂ _ (hw _ top) (hK 2 top)))))
  have key : ∀ {Z Z' : T.Obj} {R R' K₀ K₀' A A' K₁ K₁' B₂ B₂' K₂ K₂' : T.Obj × T.Obj}
      (e : Z ⊗ (tensor T.Obj).obj R ⟶ 𝟙_ T.Obj) (e' : Z' ⊗ (tensor T.Obj).obj R' ⟶ 𝟙_ T.Obj)
      (n₁ : 𝟙_ T.Obj ⟶ (R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B₂ ⊗ K₂))))).1)
      (n₂ : 𝟙_ T.Obj ⟶ (R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B₂ ⊗ K₂))))).2)
      (n₁' : 𝟙_ T.Obj ⟶ (R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B₂' ⊗ K₂'))))).1)
      (n₂' : 𝟙_ T.Obj ⟶ (R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B₂' ⊗ K₂'))))).2)
      (a : (tensor T.Obj).obj K₀ ⟶ 𝟙_ T.Obj) (a' : (tensor T.Obj).obj K₀' ⟶ 𝟙_ T.Obj)
      (c : (tensor T.Obj).obj K₁ ⟶ 𝟙_ T.Obj) (c' : (tensor T.Obj).obj K₁' ⟶ 𝟙_ T.Obj)
      (d : (tensor T.Obj).obj K₂ ⟶ 𝟙_ T.Obj) (d' : (tensor T.Obj).obj K₂' ⟶ 𝟙_ T.Obj),
      Z = Z' → R = R' → K₀ = K₀' → A = A' → K₁ = K₁' → B₂ = B₂' → K₂ = K₂' →
      e ≍ e' → n₁ ≍ n₁' → n₂ ≍ n₂' → a ≍ a' → c ≍ c' → d ≍ d' →
        openFamily B Z e (n₁, n₂) a c d ≍ openFamily B Z' e' (n₁', n₂') a' c' d' := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ e e' n₁ n₂ n₁' n₂' a a' c c' d d' rfl rfl rfl rfl rfl rfl rfl
      he h₁ h₂ ha hc hd
    cases he; cases h₁; cases h₂; cases ha; cases hc; cases hd
    rfl
  refine key _ _ _ _ _ _ _ _ _ _ _ _ (netBundle_congr L h _) (Prod.ext (hR _ false) (hR _ true))
    (Prod.ext (hK 0 false) (hK 0 true)) (Prod.ext (hw _ false) (hw _ true))
    (Prod.ext (hK 1 false) (hK 1 true)) (Prod.ext (hw _ false) (hw _ true))
    (Prod.ext (hK 2 false) (hK 2 true)) (bundleCap_heq _ _ B fun top => pointLabel_congr_of_mem L h)
    (hn false) (hn true) ?_ ?_ ?_
  all_goals exact rimCap_heq _ _ B (pointLabel_congr_of_mem L h)

variable [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  (b : {dir : E → D // Γ.IsBranching dir})

include h in
/-- **The operator of selected curves sees the labels of the selection alone.** -/
theorem netOperator_congr :
    netOperator (T := T) L act lab B b = netOperator (T := T) L act lab' B b := by
  have key : ∀ {X X' : E → T.Obj} (K : BundleKernels Γ b X) (K' : BundleKernels Γ b X'),
      X = X' → (∀ r, K r ≍ K' r) → networkOperator Γ b X K = networkOperator Γ b X' K' := by
    rintro X _ K K' rfl hK
    rw [funext fun r => eq_of_heq (hK r)]
  have split : ∀ {x x₁ x₂ y y₁ y₂ : T.Obj} (ν : SplitFamily x x₁ x₂) (ν' : SplitFamily y y₁ y₂),
      x = y → x₁ = y₁ → x₂ = y₂ → ν ≍ ν' →
        ν.kernel ≍ ν'.kernel ∧ ν.mirror.kernel ≍ ν'.mirror.kernel := by
    rintro _ _ _ _ _ _ ν ν' rfl rfl rfl hν
    cases hν
    exact ⟨HEq.rfl, HEq.rfl⟩
  refine key _ _ (funext (netBundle_congr L h)) fun r => ?_
  simp only [netKernels]
  split_ifs
  · exact (split _ _ (netBundle_congr L h _) (netBundle_congr L h _) (netBundle_congr L h _)
      (netFamily_heq L h B r true)).2
  · exact (split _ _ (netBundle_congr L h _) (netBundle_congr L h _) (netBundle_congr L h _)
      (netFamily_heq L h B r false)).1

end Nets

end LatticeConjectures.Modular

/-
Every coloured ribbon tangle is drawn by a diagram.
-/
import Canon.Lemmas.FoamCategories.Webster.TangleSlices

/-!
# Diagrams draw every tangle

A composite of graphs of one slice beside parallel strands is drawn by the diagram of these
slices, when every object is the object of exactly one colour. As every ribbon tangle is such a
composite, every tangle is drawn by a diagram.

## Main results

* `FoamCat.Webster.Diagram.exists_draws`: for bijective colours every tangle is drawn.
-/

universe v u w

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace FoamCat.Webster

variable {V : Type u} {P : Type w} {obj : P → V}

/-- A row is determined by its list of ends when different colours have different objects. -/
theorem eq_of_rowList_eq (hobj : Function.Injective obj) {n : ℕ} {r r' : Fin n → P × Bool}
    (h : rowList obj r = rowList obj r') : r = r' := by
  funext a
  have := congrFun (List.ofFn_injective h) a.rev
  simp only [Fin.rev_rev, Prod.mk.injEq] at this
  exact Prod.ext (hobj this.1) this.2

/-- Every list of ends is the list of a row when every object is the object of a colour. -/
theorem exists_rowList_eq (hobj : Function.Surjective obj) (L : List (V × Bool)) :
    ∃ r : Fin L.length → P × Bool, rowList obj r = L := by
  choose g hg using hobj
  refine ⟨fun a => (g L[a.rev].1, L[a.rev].2), ?_⟩
  simp [rowList, signed, hg]

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Slices of equal graphs in equal places are equal. -/
theorem slice_congr {K K' L R L₁ R₁ M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M')
    (hL : L = L₁) (hR : R = R₁) (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R))
    (hK₁ : K = L₁ ++ (M ++ R₁)) (hK₁' : K' = L₁ ++ (M' ++ R₁)) :
    slice f hK hK' = slice f hK₁ hK₁' := by
  subst hL hR
  rfl

/-- A row of ribbon graphs as a bracketed row. -/
abbrev asWord (X : GraphCat V) : FreeMonoidalCategory (V × Bool) := X

/-- A rebracketing as a morphism between rows of ribbon graphs. -/
def structHom {X Y : GraphCat V} (t : asWord X ⟶ asWord Y) : X ⟶ Y :=
  GraphCat.rebracket t

/-- The trivial rebracketing is the identity. -/
theorem structHom_id (X : GraphCat V) : structHom (𝟙 (asWord X)) = 𝟙 X :=
  GraphCat.rebracket_id _

/-- Rebracketings compose. -/
theorem structHom_comp {X Y Z : GraphCat V} (t : asWord X ⟶ asWord Y)
    (t' : asWord Y ⟶ asWord Z) : structHom (t ≫ t') = structHom t ≫ structHom t' :=
  GraphCat.rebracket_comp t t'

/-- Rebracketings side by side. -/
theorem structHom_tensor {X Y X' Y' : GraphCat V} (t : asWord X ⟶ asWord Y)
    (t' : asWord X' ⟶ asWord Y') :
    structHom (X := X ⊗ X') (Y := Y ⊗ Y') (t ⊗ₘ t') = structHom t ⊗ₘ structHom t' :=
  GraphCat.rebracket_tensorHom t t'

/-- A rebracketing from a row to itself is the identity. -/
theorem structHom_loop_eq {X : GraphCat V} (t : asWord X ⟶ asWord X) : structHom t = 𝟙 X := by
  rw [Subsingleton.elim t (𝟙 _), structHom_id]

/-- A rebracketing followed by one back is the identity. -/
theorem structHom_loop {X Y : GraphCat V} (t : asWord X ⟶ asWord Y)
    (t' : asWord Y ⟶ asWord X) : structHom t ≫ structHom t' = 𝟙 X := by
  rw [← structHom_comp, structHom_loop_eq]

/-- A rebracketing between equal rows is their identification. -/
theorem structHom_eq_eqToHom {X Y : GraphCat V} (t : asWord X ⟶ asWord Y) (h : X = Y) :
    structHom t = eqToHom h := by
  subst h
  exact structHom_loop_eq t

/-- Placing a graph is whiskering between rebracketings. -/
theorem place_eq_structHom (L R : List (V × Bool)) {M M' : List (V × Bool)}
    (f : graphRow M ⟶ graphRow M') :
    place L R f = structHom (X := graphRow (L ++ (M ++ R))) (Y := graphRow L ⊗ graphRow (M ++ R))
        (splitRow L (M ++ R)) ≫
      graphRow L ◁ (structHom (X := graphRow (M ++ R)) (Y := graphRow M ⊗ graphRow R)
          (splitRow M R) ≫ f ▷ graphRow R ≫
        structHom (X := graphRow M' ⊗ graphRow R) (Y := graphRow (M' ++ R)) (joinRow M' R)) ≫
      structHom (X := graphRow L ⊗ graphRow (M' ++ R)) (Y := graphRow (L ++ (M' ++ R)))
        (joinRow L (M' ++ R)) :=
  rfl

namespace Diagram

/-- The class of stacked diagrams is the composite. -/
theorem tangleClass_append (obj : P → V) {n m q : ℕ} {r : Fin n → P × Bool}
    {s : Fin m → P × Bool} {t : Fin q → P × Bool} (T : Diagram r s) (T' : Diagram s t) :
    (T.append T').tangleClass obj = T.tangleClass obj ≫ T'.tangleClass obj := by
  induction T with
  | nil r => exact (Category.id_comp _).symm
  | positive r i T ih => exact (congrArg _ (ih T')).trans (Category.assoc _ _ _).symm
  | negative r i T ih => exact (congrArg _ (ih T')).trans (Category.assoc _ _ _).symm
  | cup r j h T ih => exact (congrArg _ (ih T')).trans (Category.assoc _ _ _).symm
  | cap r j h T ih => exact (congrArg _ (ih T')).trans (Category.assoc _ _ _).symm

/-- A graph of one slice in any place is drawn by a diagram of one slice. -/
theorem exists_tangleClass_eq_slice (hobj : Function.Injective obj)
    {M M' : List (V × Bool)} {f : graphRow M ⟶ graphRow M'} (hf : IsSliceGraph f)
    (L R : List (V × Bool)) {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (hr : rowList obj r = L ++ (M ++ R)) (hs : rowList obj s = L ++ (M' ++ R)) :
    ∃ T : Diagram r s, T.tangleClass obj = slice f hr hs := by
  have hn : n = L.length + (M.length + R.length) := by
    simpa [rowList] using congrArg List.length hr
  have hm : m = L.length + (M'.length + R.length) := by
    simpa [rowList] using congrArg List.length hs
  cases hf with
  | crossing a b =>
    simp only [List.length_cons, List.length_nil] at hn hm
    obtain rfl : m = n := by omega
    let i : Fin (m - 1) := ⟨R.length, by omega⟩
    have hp : m - 2 - (i : ℕ) = L.length := by simp only [i]; omega
    have h := hr.symm.trans (rowList_eq_append obj r (m - 2 - i) (KLRAlgebra.hi i)
      (KLRAlgebra.lo i) (by show R.length + 1 + _ + 1 = m; omega)
      (by show R.length + _ + 2 = m; omega))
    have hR : (L ++ ([a, b] ++ R)).drop (L.length + 2) = R := by simp
    rw [hr, hp, List.take_left, hR] at h
    simp only [List.cons_append, List.nil_append, List.append_cancel_left_eq,
      List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl : s = r ∘ ⇑(crossingPerm i)⁻¹ := eq_of_rowList_eq hobj (by
      rw [hs, rowList_crossingPerm, hr, hp, hR, List.take_left])
    exact ⟨Diagram.positive r i (Diagram.nil _), (Category.comp_id _).trans
      (slice_congr _ (by rw [hr, hp, List.take_left]) (by rw [hr, hp, hR]) _ _ _ _)⟩
  | crossingInv a b =>
    simp only [List.length_cons, List.length_nil] at hn hm
    obtain rfl : n = m := by omega
    let i : Fin (n - 1) := ⟨R.length, by omega⟩
    have hp : n - 2 - (i : ℕ) = L.length := by simp only [i]; omega
    have h := hs.symm.trans (rowList_eq_append obj s (n - 2 - i) (KLRAlgebra.hi i)
      (KLRAlgebra.lo i) (by show R.length + 1 + _ + 1 = n; omega)
      (by show R.length + _ + 2 = n; omega))
    have hR : (L ++ ([a, b] ++ R)).drop (L.length + 2) = R := by simp
    rw [hs, hp, List.take_left, hR] at h
    simp only [List.cons_append, List.nil_append, List.append_cancel_left_eq,
      List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl : r = s ∘ ⇑(crossingPerm i)⁻¹ := eq_of_rowList_eq hobj (by
      rw [hr, rowList_crossingPerm, hs, hp, hR, List.take_left])
    exact ⟨Diagram.negative s i (Diagram.nil _), (Category.comp_id _).trans
      (slice_congr _ (by rw [hs, hp, List.take_left]) (by rw [hs, hp, hR]) _ _ _ _)⟩
  | cup c b =>
    simp only [List.length_cons, List.length_nil] at hn hm
    obtain rfl : m = n + 2 := by omega
    let j : Fin (n + 1) := ⟨R.length, by omega⟩
    have hp : n - (j : ℕ) = L.length := by simp only [j]; omega
    have h := hs.symm.trans (rowList_eq_append obj s (n - j) j.succ j.castSucc
      (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_castSucc]; omega))
    have hR : (L ++ ([(c, !b), (c, b)] ++ R)).drop (L.length + 2) = R := by simp
    rw [hs, hp, List.take_left, hR] at h
    simp only [List.cons_append, List.nil_append, List.append_cancel_left_eq,
      List.cons.injEq, and_true, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, rfl, rfl⟩ := h
    have hj : s j.succ = ((s j.castSucc).1, !(s j.castSucc).2) :=
      Prod.ext (hobj h₁.symm) h₂.symm
    obtain rfl : r = s ∘ gapSkip j := eq_of_rowList_eq hobj (by
      rw [hr, rowList_gapSkip, hs, hp, hR, List.take_left, List.nil_append])
    exact ⟨Diagram.cup s j hj (Diagram.nil _), (Category.comp_id _).trans
      (slice_congr _ (by rw [hs, hp, List.take_left]) (by rw [hs, hp, hR]) _ _ _ _)⟩
  | cap c b =>
    simp only [List.length_cons, List.length_nil] at hn hm
    obtain rfl : n = m + 2 := by omega
    let j : Fin (m + 1) := ⟨R.length, by omega⟩
    have hp : m - (j : ℕ) = L.length := by simp only [j]; omega
    have h := hr.symm.trans (rowList_eq_append obj r (m - j) j.succ j.castSucc
      (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_castSucc]; omega))
    have hR : (L ++ ([(c, !b), (c, b)] ++ R)).drop (L.length + 2) = R := by simp
    rw [hr, hp, List.take_left, hR] at h
    simp only [List.cons_append, List.nil_append, List.append_cancel_left_eq,
      List.cons.injEq, and_true, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, rfl, rfl⟩ := h
    have hj : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2) :=
      Prod.ext (hobj h₁.symm) h₂.symm
    obtain rfl : s = r ∘ gapSkip j := eq_of_rowList_eq hobj (by
      rw [hs, rowList_gapSkip, hr, hp, hR, List.take_left, List.nil_append])
    exact ⟨Diagram.cap r j hj (Diagram.nil _), (Category.comp_id _).trans
      (slice_congr _ (by rw [hr, hp, List.take_left]) (by rw [hr, hp, hR]) _ _ _ _)⟩

/-- A graph beside bracketed rows is its slice between the rows in list form. -/
theorem exists_whisker_eq_place (A B : GraphCat V) {M M' : List (V × Bool)}
    (f : graphRow M ⟶ graphRow M') :
    ∃ (L R : List (V × Bool))
      (u : asWord (A ⊗ (graphRow M ⊗ B)) ⟶ asWord (graphRow (L ++ (M ++ R))))
      (v : asWord (graphRow (L ++ (M' ++ R))) ⟶ asWord (A ⊗ (graphRow M' ⊗ B))),
      A ◁ f ▷ B = structHom u ≫ place L R f ≫ structHom v := by
  obtain ⟨a, -⟩ := exists_rowMap_eq_rowIso (C := V) (asWord A)
  obtain ⟨b, -⟩ := exists_rowMap_eq_rowIso (C := V) (asWord B)
  let a₁ : asWord (graphRow (ends (asWord A))) ⟶ asWord A := a
  let b₁ : asWord (graphRow (ends (asWord B))) ⟶ asWord B := b
  let ia := inv a
  let ib := inv b
  let u₁ : asWord (A ⊗ (graphRow M ⊗ B)) ⟶
      asWord (graphRow (ends (asWord A)) ⊗ (graphRow M ⊗ graphRow (ends (asWord B)))) :=
    ia ⊗ₘ (𝟙 (listRow M) ⊗ₘ ib)
  let v₁ : asWord (graphRow (ends (asWord A)) ⊗ (graphRow M' ⊗ graphRow (ends (asWord B)))) ⟶
      asWord (A ⊗ (graphRow M' ⊗ B)) :=
    a ⊗ₘ (𝟙 (listRow M') ⊗ₘ b)
  let u₂ : asWord (graphRow (ends (asWord A)) ⊗ (graphRow M ⊗ graphRow (ends (asWord B)))) ⟶
      asWord (graphRow (ends (asWord A) ++ (M ++ ends (asWord B)))) :=
    listRow (ends (asWord A)) ◁ joinRow M (ends (asWord B)) ≫
      joinRow (ends (asWord A)) (M ++ ends (asWord B))
  let v₂ : asWord (graphRow (ends (asWord A) ++ (M' ++ ends (asWord B)))) ⟶
      asWord (graphRow (ends (asWord A)) ⊗ (graphRow M' ⊗ graphRow (ends (asWord B)))) :=
    splitRow (ends (asWord A)) (M' ++ ends (asWord B)) ≫
      listRow (ends (asWord A)) ◁ splitRow M' (ends (asWord B))
  refine ⟨ends (asWord A), ends (asWord B), u₁ ≫ u₂, v₂ ≫ v₁, ?_⟩
  rw [structHom_comp, structHom_comp]
  have hu : structHom u₁ = structHom (inv a₁) ⊗ₘ (𝟙 (graphRow M) ⊗ₘ structHom (inv b₁)) := by
    rw [← structHom_id, ← structHom_tensor, ← structHom_tensor]
  have hv : structHom v₁ = structHom a₁ ⊗ₘ (𝟙 (graphRow M') ⊗ₘ structHom b₁) := by
    rw [← structHom_id, ← structHom_tensor, ← structHom_tensor]
  have move : A ◁ f ▷ B = structHom u₁ ≫
      graphRow (ends (asWord A)) ◁ f ▷ graphRow (ends (asWord B)) ≫ structHom v₁ := by
    rw [hu, hv]
    simp only [← id_tensorHom, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, structHom_loop]
  have middle : structHom u₂ ≫ place (ends (asWord A)) (ends (asWord B)) f ≫ structHom v₂ =
      graphRow (ends (asWord A)) ◁ f ▷ graphRow (ends (asWord B)) := by
    have hw : ∀ {X Y : GraphCat V} (Z : GraphCat V) (t : asWord X ⟶ asWord Y),
        Z ◁ structHom t = structHom (X := Z ⊗ X) (Y := Z ⊗ Y) (asWord Z ◁ t) :=
      fun Z t => (GraphCat.rebracket_whiskerLeft _ t).symm
    rw [place_eq_structHom]
    simp only [MonoidalCategory.whiskerLeft_comp, hw, Category.assoc]
    rw [← Category.assoc (structHom u₂), ← Category.assoc (structHom u₂ ≫ structHom _),
      ← structHom_comp, ← structHom_comp, structHom_loop_eq, Category.id_comp]
    simp only [← structHom_comp, structHom_loop_eq, Category.comp_id]
  rw [move, ← middle]
  simp only [Category.assoc]

/-- **A tangle is drawn by a diagram** when every object is the object of exactly one colour. -/
theorem exists_draws (hobj : Function.Bijective obj) {n m : ℕ} {r : Fin n → P × Bool}
    {s : Fin m → P × Bool} (f : Tangle obj r s) : ∃ T : Diagram r s, T.Draws obj f := by
  suffices key : ∀ {X Y : GraphCat V} {g : X ⟶ Y}, IsSliced g → ∀ {n m : ℕ}
      {r : Fin n → P × Bool} {s : Fin m → P × Bool} (hX : asWord (rowObj obj r) ⟶ asWord X)
      (hY : asWord Y ⟶ asWord (rowObj obj s)),
      ∃ T : Diagram r s, T.tangleClass obj = structHom hX ≫ g ≫ structHom hY by
    obtain ⟨T, hT⟩ := key (IsSliced.of_tangles f.2) (r := r) (s := s) (𝟙 _) (𝟙 _)
    refine ⟨T, hT.trans ?_⟩
    rw [structHom_id, structHom_id, Category.id_comp, Category.comp_id]
  intro X Y g hg
  induction hg with
  | @rebracket X Y t =>
    intro n m r s hX hY
    have h : rowList obj r = rowList obj s := by
      simpa [asWord, rowObj, ends_listRow] using ends_eq_of_hom (hX ≫ t ≫ hY)
    obtain rfl : n = m := by simpa [rowList] using congrArg List.length h
    obtain rfl := eq_of_rowList_eq hobj.injective h
    refine ⟨Diagram.nil r, ?_⟩
    change 𝟙 (rowObj obj r) = structHom hX ≫ structHom (X := X) (Y := Y) t ≫ structHom hY
    exact (structHom_loop_eq _).symm.trans ((structHom_comp (Y := X) hX (t ≫ hY)).trans
      (congrArg _ (structHom_comp (X := X) (Y := Y) t hY)))
  | @comp X Y Z g g' _ _ ih ih' =>
    intro n m r s hX hY
    obtain ⟨a, -⟩ := exists_rowMap_eq_rowIso (C := V) (asWord Y)
    obtain ⟨t, ht⟩ := exists_rowList_eq hobj.surjective (ends (asWord Y))
    let a' : asWord (rowObj obj t) ⟶ asWord Y := eqToHom (congrArg listRow ht) ≫ a
    obtain ⟨T, hT⟩ := ih (s := t) hX (inv a')
    obtain ⟨T', hT'⟩ := ih' (r := t) a' hY
    refine ⟨T.append T', (tangleClass_append obj T T').trans ?_⟩
    rw [hT, hT']
    simp only [Category.assoc]
    rw [← Category.assoc (structHom (inv a')), structHom_loop, Category.id_comp]
  | @step A B M M' f hf =>
    intro n m r s hX hY
    obtain ⟨L, R, u, v, huv⟩ := exists_whisker_eq_place A B f
    have hr : rowList obj r = L ++ (M ++ R) := by
      simpa [asWord, rowObj, ends_listRow] using ends_eq_of_hom (hX ≫ u)
    have hs : rowList obj s = L ++ (M' ++ R) := by
      simpa [asWord, rowObj, ends_listRow] using (ends_eq_of_hom (v ≫ hY)).symm
    obtain ⟨T, hT⟩ := exists_tangleClass_eq_slice hobj.injective hf L R hr hs
    refine ⟨T, hT.trans ?_⟩
    rw [huv]
    simp only [Category.assoc]
    rw [← structHom_comp, ← Category.assoc (structHom hX), ← structHom_comp]
    exact (congrArg₂ (fun x y => x ≫ place L R f ≫ y)
      (structHom_eq_eqToHom _ (congrArg graphRow hr))
      (structHom_eq_eqToHom _ (congrArg graphRow hs.symm))).symm

end Diagram

end FoamCat.Webster

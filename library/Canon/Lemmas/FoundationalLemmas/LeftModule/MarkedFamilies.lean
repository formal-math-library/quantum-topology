import Canon.InfinityCat.LeftModuleObject
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.TypeFamiliesDelta

/-!
# Sections with a marked member from subsets

Given a functor `E` on the simplex category, conditions `P` on its elements and `Q` on cells,
the cell `i` of `[n]`, the marked one being `n`, gets the type of the subsets of the elements of
`E [n]` allowed at `i`, if `Q` holds there, and a morphism takes preimages.  This gives sections of
the types with the disjoint union and of their infinity-category of the action, the marked member
being arbitrary.

## Main definitions and results

* `FoundationalLemmas.LeftModuleFamilies.markedSection`: the section of `LC^⊗`.
* `FoundationalLemmas.LeftModuleFamilies.plainSection`: the section of `C^⊗` below it.
* `FoundationalLemmas.LeftModuleFamilies.isCoCartesianEdge_of_bijective`: edges with bijective
  members are coCartesian.
* `FoundationalLemmas.LeftModuleFamilies.eq_of_isCoCartesianEdge`: coCartesian edges have
  injective members.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FoundationalLemmas.LeftModuleFamilies

/-! ### Morphisms of families of types -/

section Families

variable {X Y Z : TypeFam}

/-- A morphism of families with a given map of indices and given maps of the members. -/
def famHom (φ : Fin X.card → Option (Fin Y.card))
    (r : ∀ i j, φ i = some j → X.mem i → Y.mem j) : X ⟶ Y :=
  ⟨(φ, fun z => match h : φ z.1 with
      | none => none
      | some j => some ⟨j, r z.1 j h z.2⟩),
    fun z => by
      change Option.map Sigma.fst (match h : φ z.1 with
        | none => none
        | some j => some (⟨j, r z.1 j h z.2⟩ : Y.total)) = φ z.1
      split <;> simp_all⟩

/-- The value of the morphism on a member that is kept. -/
theorem famHom_eq_some (φ : Fin X.card → Option (Fin Y.card))
    (r : ∀ i j, φ i = some j → X.mem i → Y.mem j) {i : Fin X.card} {j : Fin Y.card}
    (h : φ i = some j) (a : X.mem i) :
    (famHom φ r).1.2 ⟨i, a⟩ = some ⟨j, r i j h a⟩ := by
  change (match h : φ i with
    | none => none
    | some j => some (⟨j, r i j h a⟩ : Y.total)) = _
  split
  · next h' => simp [h] at h'
  · next j' h' =>
    obtain rfl : j' = j := Option.some.inj (h'.symm.trans h)
    rfl

/-- A morphism is the one of its map of indices and of its values on the members. -/
theorem eq_famHom (f : X ⟶ Y) {φ : Fin X.card → Option (Fin Y.card)}
    {r : ∀ i j, φ i = some j → X.mem i → Y.mem j} (h₁ : f.1.1 = φ)
    (h₂ : ∀ i j (h : φ i = some j) a, f.1.2 ⟨i, a⟩ = some ⟨j, r i j h a⟩) : f = famHom φ r := by
  refine TypeFam.hom_ext h₁ (funext fun z => ?_)
  obtain ⟨i, a⟩ := z
  cases h : φ i with
  | none =>
    have e₁ := f.2 ⟨i, a⟩
    have e₂ := (famHom φ r).2 ⟨i, a⟩
    rw [h₁] at e₁
    change _ = φ i at e₂
    rw [h, Option.map_eq_none_iff] at e₁ e₂
    rw [e₁, e₂]
  | some j => rw [h₂ i j h a, famHom_eq_some φ r h a]

/-- The partial map is a bijection onto the target if every index of the target has one
preimage and the maps of the members are bijective. -/
theorem existsUnique_famHom {φ : Fin X.card → Option (Fin Y.card)}
    {r : ∀ i j, φ i = some j → X.mem i → Y.mem j} (hφ : ∀ j, ∃! i, φ i = some j)
    (hr : ∀ i j h, Function.Bijective (r i j h)) (y : Y.total) :
    ∃! x, (famHom φ r).1.2 x = some y := by
  obtain ⟨j, b⟩ := y
  obtain ⟨i, hi, huniq⟩ := hφ j
  obtain ⟨a, rfl⟩ := (hr i j hi).2 b
  refine ⟨⟨i, a⟩, famHom_eq_some φ r hi a, ?_⟩
  rintro ⟨i', a'⟩ h
  have hij : φ i' = some j := by
    have e := (famHom φ r).2 ⟨i', a'⟩
    rw [h] at e
    exact e.symm
  obtain rfl : i' = i := huniq i' hij
  rw [famHom_eq_some φ r hij] at h
  rw [(hr i' j hij).1 (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2)]

/-- A morphism that factors the morphism to the pushforward has an injective partial map. -/
theorem eq_of_comp_eq_toPush (f : X ⟶ Y) (g : Y ⟶ TypeFam.push f.1.1 X.mem)
    (h : f ≫ g = TypeFam.toPush f.1.1 X.mem) {x x' : X.total} {y : Y.total}
    (hx : f.1.2 x = some y) (hx' : f.1.2 x' = some y) : x = x' := by
  have e : ∀ z, f.1.2 z = some y → TypeFam.toPushFun f.1.1 X.mem z = g.1.2 y := fun z hz => by
    have e' := congrFun (congrArg (fun k : X ⟶ _ => k.1.2) h) z
    change (f.1.2 z).bind g.1.2 = TypeFam.toPushFun f.1.1 X.mem z at e'
    rw [hz] at e'
    exact e'.symm
  have hs : (TypeFam.toPushFun f.1.1 X.mem x).map Sigma.fst = some y.1 := by
    rw [TypeFam.toPushFun_map_fst, ← f.2 x, hx]
    rfl
  obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 hs
  have hw' : TypeFam.toPushFun f.1.1 X.mem x' = some w := by rw [e x' hx', ← e x hx, hw]
  exact (TypeFam.eq_of_toPushFun_eq_some _ _ hw).trans
    (TypeFam.eq_of_toPushFun_eq_some _ _ hw').symm

end Families

/-- A coCartesian edge of the types with the disjoint union has an injective partial map. -/
theorem eq_of_isCoCartesianEdge_deltaProj
    {a : (pullback TypeFam.proj (NDelta.cut.{1} 1)) _⦋1⦌}
    (ha : IsCoCartesianEdge (TypeFam.deltaProj 1) a) {X Y : TypeFam} (f : X ⟶ Y)
    (hf : (TypeFam.deltaFst 1).app _ a = ComposableArrows.mk₁ f) {x x' : X.total} {y : Y.total}
    (hx : f.1.2 x = some y) (hx' : f.1.2 x' = some y) : x = x' := by
  have sq := TypeFam.isPullback_deltaProj 1
  let t : (nerve TypeFam) _⦋1⦌ := ComposableArrows.mk₁ (TypeFam.toPush f.1.1 X.mem)
  have ht : TypeFam.proj.app _ t =
      (NDelta.cut.{1} 1).app _ ((TypeFam.deltaProj 1).app _ a) := by
    refine Eq.trans ?_ (congrArg (fun φ => φ.app _ a) sq.w)
    change TypeFam.proj.app _ t = TypeFam.proj.app _ ((TypeFam.deltaFst 1).app _ a)
    rw [hf]
    exact (nerveMap_app_mk₁ TypeFam.index _).trans (nerveMap_app_mk₁ TypeFam.index f).symm
  obtain ⟨b, hb₁, hb₂⟩ := exists_app_of_isPullback sq t ((TypeFam.deltaProj 1).app _ a) ht
  have hstart : (pullback TypeFam.proj (NDelta.cut.{1} 1)).δ 1 b =
      (pullback TypeFam.proj (NDelta.cut.{1} 1)).δ 1 a := by
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hb₁, hf]
      exact ComposableArrows.ext₀ rfl
    · rw [δ_naturality_apply, δ_naturality_apply, hb₂]
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := ha.exists_two_simplex b hstart
    ((NDelta.{1} 1).σ 1 ((TypeFam.deltaProj 1).app _ a))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hb₂.symm)
  let s : ComposableArrows TypeFam 2 := (TypeFam.deltaFst 1).app _ σ
  have e₁ : ComposableArrows.mk₁ (s.map' 0 1) = ComposableArrows.mk₁ f := by
    refine Eq.trans ?_ (((δ_naturality_apply (TypeFam.deltaFst 1) 2 σ).symm.trans
      (congrArg ((TypeFam.deltaFst 1).app _) hσ₂)).trans hf)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have e₂ : ComposableArrows.mk₁ (s.map' 0 2) = t := by
    refine Eq.trans ?_ (((δ_naturality_apply (TypeFam.deltaFst 1) 1 σ).symm.trans
      (congrArg ((TypeFam.deltaFst 1).app _) hσ₁)).trans hb₁)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have e₃ : s.map' 0 2 = s.map' 0 1 ≫ s.map' 1 2 := s.map'_comp 0 1 2
  have main : ∀ (A B C : TypeFam) (u : A ⟶ B) (v : B ⟶ C),
      (ComposableArrows.mk₁ u : ComposableArrows TypeFam 1) = ComposableArrows.mk₁ f →
        (ComposableArrows.mk₁ (u ≫ v) : ComposableArrows TypeFam 1) = t → x = x' := by
    intro A B C u v hu hv
    obtain rfl : A = X := congrArg (fun s : ComposableArrows TypeFam 1 => s.obj 0) hu
    obtain rfl : B = Y := congrArg (fun s : ComposableArrows TypeFam 1 => s.obj 1) hu
    obtain rfl : u = f :=
      eq_of_heq (congr_arg_heq (fun s : ComposableArrows TypeFam 1 => s.hom) hu)
    obtain rfl : C = TypeFam.push u.1.1 A.mem :=
      congrArg (fun s : ComposableArrows TypeFam 1 => s.obj 1) hv
    exact eq_of_comp_eq_toPush u v
      (eq_of_heq (congr_arg_heq (fun s : ComposableArrows TypeFam 1 => s.hom) hv)) hx hx'
  exact main _ _ _ (s.map' 0 1) (s.map' 1 2) e₁ (by rw [← e₃]; exact e₂)

/-! ### Cells and vertices -/

section Cells

/-- The interval of the value of an object of the opposite of `Δ¹`. -/
abbrev shape (x : (DeltaN.{1} 1)ᵒᵖ) : SimplexCategory :=
  x.unop.shape 0

/-- The cells with the marked cell added. -/
abbrev markedCut : (DeltaN.{1} 1)ᵒᵖ ⥤ FinPtd.{1} :=
  DeltaN.addMarked.op ⋙ DeltaN.cut 1

/-- The cell `i` of the target goes to the cell `j` of the source of a map of intervals: the
vertices up to `j` go to vertices up to `i`, and the later ones to later ones. -/
def Goes {a b : SimplexCategory} (α : a ⟶ b) (i j : ℕ) : Prop :=
  ∀ v : Fin (a.len + 1), ((v : ℕ) ≤ j → (α.toOrderHom v : ℕ) ≤ i) ∧
    (j < v → i < (α.toOrderHom v : ℕ))

variable {x y : (DeltaN.{1} 1)ᵒᵖ}

/-- A cell has a number smaller than the length. -/
theorem cell_lt (i : Fin ((DeltaN.cut.{1} 1).obj x).card) : (i : ℕ) < (shape x).len :=
  i.2.trans_eq (Fin.prod_univ_one fun k => (x.unop.shape k).len)

/-- A cell with the marked cell added has a number at most the length. -/
theorem markedCell_le (i : Fin (markedCut.obj x).card) : (i : ℕ) ≤ (shape x).len :=
  Nat.le_of_lt_succ (i.2.trans_eq
    (Fin.prod_univ_one fun k => ((DeltaN.addMarked.{1}.obj x.unop).shape k).len))

/-- A cell goes to a cell exactly when it lies between the images of its two vertices. -/
theorem between_of_cut_map (f : x ⟶ y) {i : Fin ((DeltaN.cut.{1} 1).obj x).card}
    {j : Fin ((DeltaN.cut.{1} 1).obj y).card} (h : (DeltaN.cut.{1} 1).map f i = some j) :
    ∀ v : Fin ((shape y).len + 1), ((v : ℕ) ≤ j → ((f.unop 0).toOrderHom v : ℕ) ≤ i) ∧
      ((j : ℕ) < v → (i : ℕ) < ((f.unop 0).toOrderHom v : ℕ)) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv y.unop.shape).surjective j
  obtain ⟨h₁, h₂⟩ := (DeltaN.cut_map_eq_some_iff f.unop c d).1 h 0
  rw [DeltaN.cellEquiv_one, DeltaN.cellEquiv_one]
  rw [Fin.le_def, Fin.val_castSucc] at h₁
  rw [Fin.le_def, Fin.val_succ] at h₂
  intro v
  refine ⟨fun hv => le_trans ?_ h₁, fun hv => lt_of_lt_of_le (Nat.lt_of_succ_le h₂) ?_⟩
  · exact Fin.le_def.1 ((f.unop 0).toOrderHom.monotone (Fin.le_def.2 (by simpa using hv)))
  · exact Fin.le_def.1 ((f.unop 0).toOrderHom.monotone
      (Fin.le_def.2 (by rw [Fin.val_succ]; omega)))

/-- A cell that is kept goes as its number says. -/
theorem goes_of_cut_map (f : x ⟶ y) {i : Fin ((DeltaN.cut.{1} 1).obj x).card}
    {j : Fin ((DeltaN.cut.{1} 1).obj y).card} (h : (DeltaN.cut.{1} 1).map f i = some j) :
    Goes (f.unop 0) i j :=
  between_of_cut_map f h

/-- With the marked cell added a cell that is kept goes as its number says. -/
theorem goes_of_markedCut_map (f : x ⟶ y) {i : Fin (markedCut.obj x).card}
    {j : Fin (markedCut.obj y).card} (h : markedCut.map f i = some j) :
    Goes (f.unop 0) i j := fun v => by
  have e : ((SimplexCategory.addTop.map (f.unop 0)).toOrderHom v.castSucc : ℕ) =
      ((f.unop 0).toOrderHom v : ℕ) :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f.unop 0) v)
  rw [← e]
  exact between_of_cut_map (DeltaN.addMarked.op.map f) h v.castSucc

/-- The edge that forgets the marked cell keeps the numbers of the cells. -/
theorem val_eq_of_skip {i : Fin (markedCut.obj x).card} {j : Fin ((DeltaN.cut.{1} 1).obj x).card}
    (h : (DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
      DeltaN.addMarked.op ⟶ 𝟭 _).app x) i = some j) : (j : ℕ) = i := by
  have hj := cell_lt j
  have hb := between_of_cut_map _ h
  have h₁ : ((Fin.last ((shape x).len + 1)).succAbove ⟨j, Nat.lt_succ_of_lt hj⟩ : ℕ) ≤ i :=
    (hb ⟨j, Nat.lt_succ_of_lt hj⟩).1 le_rfl
  have h₂ : (i : ℕ) < ((Fin.last ((shape x).len + 1)).succAbove ⟨j + 1, Nat.succ_lt_succ hj⟩ : ℕ) :=
    (hb ⟨j + 1, Nat.succ_lt_succ hj⟩).2 (Nat.lt_succ_self _)
  rw [Fin.succAbove_last_apply, Fin.val_castSucc] at h₁ h₂
  simp only at h₁ h₂
  omega

end Cells

/-! ### The two sections -/

variable (E : SimplexCategory ⥤ Type) (P : ∀ a : SimplexCategory, ℕ → E.obj a → Prop)
  (Q : ℕ → ℕ → Prop)

/-- The member at the cell `i`: the subsets of the allowed elements, if the cell is occupied. -/
def Member (a : SimplexCategory) (i : ℕ) : Type :=
  {g : Set (E.obj a) // Q a.len i ∧ ∀ e ∈ g, P a i e}

/-- Preimages respect the conditions along the cells. -/
def IsCellwise : Prop :=
  ∀ ⦃a b : SimplexCategory⦄ (α : a ⟶ b) (i j : ℕ), i ≤ b.len → j ≤ a.len → Goes α i j →
    (Q b.len i → Q a.len j) ∧ ∀ e, P b i (E.map α e) → P a j e

variable {E P Q}

/-- The preimage of an allowed subset. -/
def pull (hc : IsCellwise E P Q) {a b : SimplexCategory} (α : a ⟶ b) {i j : ℕ} (hi : i ≤ b.len)
    (hj : j ≤ a.len) (h : Goes α i j) (g : Member E P Q b i) : Member E P Q a j :=
  ⟨E.map α ⁻¹' g.1, (hc α i j hi hj h).1 g.2.1, fun e he => (hc α i j hi hj h).2 e (g.2.2 _ he)⟩

variable (hc : IsCellwise E P Q)

variable (E P Q) in
/-- The family at an object, the marked member last. -/
abbrev markedObj (x : (DeltaN.{1} 1)ᵒᵖ) : TypeFam :=
  ⟨(markedCut.obj x).card, fun i => Member E P Q (shape x) i⟩

variable (E P Q) in
/-- The family at an object without the marked member. -/
abbrev plainObj (x : (DeltaN.{1} 1)ᵒᵖ) : TypeFam :=
  ⟨((DeltaN.cut.{1} 1).obj x).card, fun i => Member E P Q (shape x) i⟩

/-- The value of a morphism on the families with the marked member last. -/
def markedMap {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) : markedObj E P Q x ⟶ markedObj E P Q y :=
  famHom (markedCut.map f : Fin (markedCut.obj x).card → Option (Fin (markedCut.obj y).card))
    fun i j h => pull hc (f.unop 0) (markedCell_le i) (markedCell_le j)
      (goes_of_markedCut_map f h)

/-- The value on a member that is kept is its preimage. -/
theorem markedMap_eq_some {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    {i : Fin (markedCut.obj x).card} {j : Fin (markedCut.obj y).card}
    (h : markedCut.map f i = some j) (g : Member E P Q (shape x) i) :
    (markedMap hc f).1.2 ⟨i, g⟩ = some ⟨j, pull hc (f.unop 0) (markedCell_le i) (markedCell_le j)
      (goes_of_markedCut_map f h) g⟩ :=
  famHom_eq_some (X := markedObj E P Q x) (Y := markedObj E P Q y) _ _ h g

/-- The value of a morphism on the families without the marked member. -/
def plainMap {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) : plainObj E P Q x ⟶ plainObj E P Q y :=
  famHom ((DeltaN.cut 1).map f :
      Fin ((DeltaN.cut.{1} 1).obj x).card → Option (Fin ((DeltaN.cut.{1} 1).obj y).card))
    fun i j h => pull hc (f.unop 0) (cell_lt i).le (cell_lt j).le (goes_of_cut_map f h)

/-- The value on a member that is kept is its preimage. -/
theorem plainMap_eq_some {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    {i : Fin ((DeltaN.cut.{1} 1).obj x).card} {j : Fin ((DeltaN.cut.{1} 1).obj y).card}
    (h : (DeltaN.cut 1).map f i = some j) (g : Member E P Q (shape x) i) :
    (plainMap hc f).1.2 ⟨i, g⟩ = some ⟨j, pull hc (f.unop 0) (cell_lt i).le (cell_lt j).le
      (goes_of_cut_map f h) g⟩ :=
  famHom_eq_some (X := plainObj E P Q x) (Y := plainObj E P Q y) _ _ h g

variable (E P Q) in
/-- The morphism that leaves out the marked member. -/
def skipHom (x : (DeltaN.{1} 1)ᵒᵖ) : markedObj E P Q x ⟶ plainObj E P Q x :=
  famHom ((DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
      DeltaN.addMarked.op ⟶ 𝟭 _).app x) :
      Fin (markedCut.obj x).card → Option (Fin ((DeltaN.cut.{1} 1).obj x).card))
    fun _ _ h g => ⟨g.1, by rw [val_eq_of_skip h]; exact g.2⟩

/-- Leaving out the marked member keeps the others. -/
theorem skipHom_eq_some (x : (DeltaN.{1} 1)ᵒᵖ)
    {i : Fin (markedCut.obj x).card} {j : Fin ((DeltaN.cut.{1} 1).obj x).card}
    (h : (DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
      DeltaN.addMarked.op ⟶ 𝟭 _).app x) i = some j) (g : Member E P Q (shape x) i) :
    (skipHom E P Q x).1.2 ⟨i, g⟩ =
      some ⟨j, ⟨g.1, by rw [val_eq_of_skip h]; exact g.2⟩⟩ :=
  famHom_eq_some (X := markedObj E P Q x) (Y := plainObj E P Q x) _ _ h g

/-- The families with the marked member last. -/
def markedFam : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeFam where
  obj x := markedObj E P Q x
  map f := markedMap hc f
  map_id x := (eq_famHom (X := markedObj E P Q x) (Y := markedObj E P Q x) (𝟙 _)
    (markedCut.map_id x).symm fun i j h g => by
    obtain rfl : i = j := Option.some.inj ((congrFun (markedCut.map_id x) i).symm.trans h)
    refine congrArg some (congrArg (Sigma.mk i) (Subtype.ext ?_))
    change g.1 = E.map (𝟙 _) ⁻¹' g.1
    rw [E.map_id]
    rfl).symm
  map_comp {x y z} f f' := (eq_famHom (X := markedObj E P Q x) (Y := markedObj E P Q z)
    (markedMap hc f ≫ markedMap hc f') (markedCut.map_comp f f').symm fun i k h g => by
    have h' : (markedCut.map f i).bind (markedCut.map f') = some k :=
      (congrFun (markedCut.map_comp f f') i).symm.trans h
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 h'
    rw [TypeFam.comp_snd, markedMap_eq_some hc f hj, Option.bind_some,
      markedMap_eq_some hc f' hk]
    refine congrArg some (congrArg (Sigma.mk k) (Subtype.ext ?_))
    change E.map _ ⁻¹' (E.map _ ⁻¹' g.1) = E.map _ ⁻¹' g.1
    rw [show (f ≫ f').unop 0 = f'.unop 0 ≫ f.unop 0 from rfl, E.map_comp]
    rfl).symm

/-- The families without the marked member. -/
def plainFam : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeFam where
  obj x := plainObj E P Q x
  map f := plainMap hc f
  map_id x := (eq_famHom (X := plainObj E P Q x) (Y := plainObj E P Q x) (𝟙 _)
    ((DeltaN.cut 1).map_id x).symm fun i j h g => by
    obtain rfl : i = j := Option.some.inj ((congrFun ((DeltaN.cut 1).map_id x) i).symm.trans h)
    refine congrArg some (congrArg (Sigma.mk i) (Subtype.ext ?_))
    change g.1 = E.map (𝟙 _) ⁻¹' g.1
    rw [E.map_id]
    rfl).symm
  map_comp {x y z} f f' := (eq_famHom (X := plainObj E P Q x) (Y := plainObj E P Q z)
    (plainMap hc f ≫ plainMap hc f') ((DeltaN.cut 1).map_comp f f').symm fun i k h g => by
    have h' : ((DeltaN.cut 1).map f i).bind ((DeltaN.cut 1).map f') = some k :=
      (congrFun ((DeltaN.cut 1).map_comp f f') i).symm.trans h
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 h'
    rw [TypeFam.comp_snd, plainMap_eq_some hc f hj, Option.bind_some, plainMap_eq_some hc f' hk]
    refine congrArg some (congrArg (Sigma.mk k) (Subtype.ext ?_))
    change E.map _ ⁻¹' (E.map _ ⁻¹' g.1) = E.map _ ⁻¹' g.1
    rw [show (f ≫ f').unop 0 = f'.unop 0 ≫ f.unop 0 from rfl, E.map_comp]
    rfl).symm

/-- The forgetting of the marked member. -/
def forgetMarked : markedFam hc ⟶ plainFam hc where
  app x := skipHom E P Q x
  naturality x y f := by
    have hnat := ((DeltaN.cut 1).map_comp _ _).symm.trans
      ((congrArg (DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
        DeltaN.addMarked.op ⟶ 𝟭 _).naturality f)).trans ((DeltaN.cut 1).map_comp _ _))
    refine TypeFam.hom_ext hnat (funext fun ⟨i, g⟩ => ?_)
    have e₁ := (markedMap hc f ≫ skipHom E P Q y).2 ⟨i, g⟩
    have e₂ := (skipHom E P Q x ≫ plainMap hc f).2 ⟨i, g⟩
    have hn : (markedMap hc f ≫ skipHom E P Q y).1.1 i =
        (skipHom E P Q x ≫ plainMap hc f).1.1 i := congrFun hnat i
    change (markedMap hc f ≫ skipHom E P Q y).1.2 ⟨i, g⟩ =
      (skipHom E P Q x ≫ plainMap hc f).1.2 ⟨i, g⟩
    cases hk : (markedMap hc f ≫ skipHom E P Q y).1.1 i with
    | none =>
      rw [hk, Option.map_eq_none_iff] at e₁
      rw [hn.symm.trans hk, Option.map_eq_none_iff] at e₂
      exact e₁.trans e₂.symm
    | some k =>
      obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 hk
      obtain ⟨l, hl, hlk⟩ := Option.bind_eq_some_iff.1 (hn.symm.trans hk)
      refine ((congrArg (fun o => o.bind (skipHom E P Q y).1.2)
          (markedMap_eq_some hc f hj g)).trans (skipHom_eq_some y hjk _)).trans
        (Eq.trans ?_ ((congrArg (fun o => o.bind (plainMap hc f).1.2)
          (skipHom_eq_some x hl g)).trans (plainMap_eq_some hc f hlk _)).symm)
      exact congrArg some (congrArg (Sigma.mk k) (Subtype.ext rfl))

/-- The plain section. -/
noncomputable def plainSection : NDelta.{1} 1 ⟶ pullback TypeFam.proj (NDelta.cut.{1} 1) :=
  (TypeFam.isPullback_deltaProj 1).lift (nerveMap (plainFam hc)) (𝟙 _) rfl

/-- The plain section over the families. -/
theorem plainSection_fst : plainSection hc ≫ TypeFam.deltaFst 1 = nerveMap (plainFam hc) :=
  (TypeFam.isPullback_deltaProj 1).lift_fst _ _ _

/-- The plain section is a section. -/
theorem plainSection_snd : plainSection hc ≫ TypeFam.deltaProj 1 = 𝟙 _ :=
  (TypeFam.isPullback_deltaProj 1).lift_snd _ _ _

/-- There is a section of `LC^⊗` over the plain section with the marked families as sources. -/
theorem exists_markedSection :
    ∃ M : NDelta.{1} 1 ⟶ (selfTensored (TypeFam.deltaProj 1) : SSet.{1}),
      M ≫ selfTensored.toOperad _ = plainSection hc ∧
        M ≫ selfTensored.source _ ≫ TypeFam.deltaFst 1 = nerveMap (markedFam hc) := by
  have sq := TypeFam.isPullback_deltaProj 1
  let h : nerve (DeltaN.{1} 1)ᵒᵖ ⊗ Δ[1] ⟶ pullback TypeFam.proj (NDelta.cut.{1} 1) :=
    sq.lift (nerveHomotopy (forgetMarked hc))
      (nerveHomotopy (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _))
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight (forgetMarked hc) TypeFam.index).trans
        (Eq.trans rfl (nerveHomotopy_comp_nerveMap_eq_whiskerRight
          (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _) (DeltaN.cut 1)).symm))
  have hfst : h ≫ TypeFam.deltaFst 1 = nerveHomotopy (forgetMarked hc) := sq.lift_fst _ _ _
  have hsnd : h ≫ TypeFam.deltaProj 1 =
      nerveHomotopy (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _) :=
    sq.lift_snd _ _ _
  let k : NDelta.{1} 1 ⟶ (ihom (Δ[1] : SSet.{1})).obj _ :=
    MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ h)
  have hkp : k ≫ (ihom (Δ[1] : SSet.{1})).map (TypeFam.deltaProj 1) = NDelta.markedArrow := by
    rw [← MonoidalClosed.curry_natural_right, NDelta.markedArrow]
    refine congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) hsnd
  have h₁ : k ≫ arrowEnd _ 1 = plainSection hc := by
    rw [curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    change ι₁ ≫ h = _
    apply sq.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hfst).trans
        ((ι₁_nerveHomotopy _).trans (plainSection_fst hc).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hsnd).trans
        ((ι₁_nerveHomotopy _).trans (plainSection_snd hc).symm))
  have h₀ : k ≫ arrowEnd _ 0 = ι₀ ≫ h := by
    rw [curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    rfl
  have hle : Subcomplex.range k ≤ selfTensored (TypeFam.deltaProj 1) := by
    refine selfTensored.range_le k ?_ fun v => ?_
    · rw [hkp, ← Category.assoc, h₁]
      exact ((congrArg (· ≫ NDelta.markedArrow) (plainSection_snd hc)).trans
        (Category.id_comp _)).symm
    · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective v
      have e : ihomEdge (k.app _ (ComposableArrows.mk₀ x)) = SSet.yonedaEquiv
          (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ h) := by
        refine (ihomEdge_app k _).trans ?_
        rw [MonoidalClosed.uncurry_curry]
        refine congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)
        rw [comp_lift, lift_snd, lift_fst]
        rfl
      rw [e]
      refine IsCoCartesianEdge.of_isPullback sq ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hfst, component_nerveHomotopy]
      refine TypeFam.isCoCartesianEdge_of_bijective _ fun z => existsUnique_famHom
        (fun j => DeltaN.existsUnique_cut_map_eq_some_of_isInert
          (f := DeltaN.skipMarked.{1}.app x.unop) (fun k i => ?_) j)
        (fun i j hij => ⟨fun g g' hg => ?_, fun g => ?_⟩) z
      · change ((Fin.last _).succAbove i : ℕ) = ((Fin.last _).succAbove 0 : ℕ) + i
        rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply, Fin.val_castSucc,
          Fin.val_castSucc, Fin.val_zero, zero_add]
      · exact Subtype.ext (Subtype.mk.inj hg)
      · exact ⟨⟨g.1, by rw [← val_eq_of_skip hij]; exact g.2⟩, Subtype.ext rfl⟩
  refine ⟨Subcomplex.lift k hle, ?_, ?_⟩
  · rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, h₁]
  · rw [selfTensored.source, Category.assoc, Subcomplex.lift_ι_assoc, ← Category.assoc, h₀]
    exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hfst).trans (ι₀_nerveHomotopy _))

/-- A chosen section of `LC^⊗` with the marked families as sources. -/
noncomputable def markedSection :
    NDelta.{1} 1 ⟶ (selfTensored (TypeFam.deltaProj 1) : SSet.{1}) :=
  (exists_markedSection hc).choose

/-- The marked section lies over the plain one. -/
theorem markedSection_toOperad :
    markedSection hc ≫ selfTensored.toOperad _ = plainSection hc :=
  (exists_markedSection hc).choose_spec.1

/-- The marked section lies over the base. -/
theorem markedSection_toBase : markedSection hc ≫ selfTensored.toBase _ = 𝟙 _ := by
  rw [selfTensored.toBase, ← Category.assoc, markedSection_toOperad, plainSection_snd]

/-- The source of the marked section at the edge of a morphism. -/
theorem markedSection_source_app {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) :
    (TypeFam.deltaFst 1).app (op ⦋1⦌) ((selfTensored.source (TypeFam.deltaProj 1)).app (op ⦋1⦌)
      ((markedSection hc).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) =
      ComposableArrows.mk₁ ((markedFam hc).map f) :=
  (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (exists_markedSection hc).choose_spec.2).trans (nerveMap_app_mk₁ _ f)

/-! ### CoCartesian edges -/

/-- Preimage is bijective on the allowed subsets if the map of elements is injective and, where
the cell is occupied, hits all allowed elements and keeps them allowed. -/
theorem bijective_pull {a b : SimplexCategory} (α : a ⟶ b) {i j : ℕ} (hi : i ≤ b.len)
    (hj : j ≤ a.len) (h : Goes α i j) (hinj : Function.Injective (E.map α))
    (hb : Q a.len j → Q b.len i ∧ (∀ e, P b i e → e ∈ Set.range (E.map α)) ∧
      ∀ e, P a j e → P b i (E.map α e)) :
    Function.Bijective (pull hc α hi hj h) := by
  refine ⟨fun g g' hg => Subtype.ext (Set.ext fun e => ?_), fun g => ?_⟩
  · have hq := hb ((hc α i j hi hj h).1 g.2.1)
    have hg' : E.map α ⁻¹' g.1 = E.map α ⁻¹' g'.1 := congrArg Subtype.val hg
    constructor <;> intro he
    · obtain ⟨e', rfl⟩ := hq.2.1 e (g.2.2 e he)
      exact (Set.ext_iff.1 hg' e').1 he
    · obtain ⟨e', rfl⟩ := hq.2.1 e (g'.2.2 e he)
      exact (Set.ext_iff.1 hg' e').2 he
  · obtain ⟨hQ, -, hfwd⟩ := hb g.2.1
    refine ⟨⟨E.map α '' g.1, hQ, ?_⟩, Subtype.ext (hinj.preimage_image g.1)⟩
    rintro _ ⟨e, he, rfl⟩
    exact hfwd e (g.2.2 e he)

/-- An inert map keeping the last vertex stays inert with the marked vertex added. -/
theorem isInert_addMarked {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) (hf : IsInertMap (f.unop 0))
    (hl : (f.unop 0).toOrderHom (Fin.last _) = Fin.last _) :
    DeltaN.IsInert (DeltaN.addMarked.map f.unop) := fun k => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  change IsInertMap (SimplexCategory.addTop.map (f.unop 0))
  have hz : ((SimplexCategory.addTop.map (f.unop 0)).toOrderHom 0 : ℕ) =
      ((f.unop 0).toOrderHom 0 : ℕ) :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f.unop 0) 0)
  have hl' := hf (Fin.last _)
  rw [hl] at hl'
  have hlen : (shape x).len = ((f.unop 0).toOrderHom 0 : ℕ) + (shape y).len := hl'
  intro (i : Fin ((shape y).len + 2))
  induction i using Fin.lastCases with
  | last =>
    refine (congrArg Fin.val (SimplexCategory.addTop_map_apply_last (f.unop 0))).trans ?_
    rw [hz]
    change (shape x).len + 1 = _ + ((shape y).len + 1)
    omega
  | cast j =>
    refine (congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f.unop 0) j)).trans ?_
    rw [hz]
    exact hf j

/-- The marked section sends a last vertex inclusion to a coCartesian edge if preimage is
bijective on the members. -/
theorem isCoCartesianEdge_of_bijective {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (hf : NDelta.IsLastVertexEdge (ComposableArrows.mk₁ f : (NDelta.{1} 1) _⦋1⦌))
    (hbij : ∀ (i j : ℕ) (hi : i ≤ (shape x).len) (hj : j ≤ (shape y).len)
      (h : Goes (f.unop 0) i j), Function.Bijective (pull hc (f.unop 0) hi hj h)) :
    IsCoCartesianEdge (selfTensored.toBase (TypeFam.deltaProj 1))
      ((markedSection hc).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  refine selfTensored.isCoCartesianEdge_toBase
    (TypeFam.isDeltaMonoidal_deltaProj 1).isCoCartesianFibration
    (IsCoCartesianEdge.of_isPullback (TypeFam.isPullback_deltaProj 1) ?_)
  rw [markedSection_source_app]
  refine TypeFam.isCoCartesianEdge_of_bijective _ fun z => existsUnique_famHom
    (fun j => DeltaN.existsUnique_cut_map_eq_some_of_isInert
      (isInert_addMarked f (hf.1 0) hf.2) j) (fun i j h => hbij _ _ _ _ _) z

/-- The plain section is an algebra if preimage is bijective on the members along the inert
maps. -/
theorem isDeltaAlg_plainSection
    (hbij : ∀ {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y), IsInertMap (f.unop 0) →
      ∀ (i j : ℕ) (hi : i < (shape x).len) (hj : j < (shape y).len) (h : Goes (f.unop 0) i j),
        Function.Bijective (pull hc (f.unop 0) hi.le hj.le h)) :
    IsDeltaAlg (𝟙 (NDelta.{1} 1)) (TypeFam.deltaProj 1) (plainSection hc) := by
  refine ⟨plainSection_snd hc, fun e _ he => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine IsCoCartesianEdge.of_isPullback (TypeFam.isPullback_deltaProj 1) ?_
  rw [show (TypeFam.deltaFst 1).app (op ⦋1⦌)
      ((plainSection hc).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = _ from
    (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (plainSection_fst hc)).trans
      (nerveMap_app_mk₁ _ f)]
  exact TypeFam.isCoCartesianEdge_of_bijective _ fun z => existsUnique_famHom
    (fun j => DeltaN.existsUnique_cut_map_eq_some_of_isInert he j)
    (fun i j h => hbij f (he 0) _ _ (cell_lt i) (cell_lt j) _) z

/-- If the edge of the plain section at a morphism is coCartesian, preimage is injective on the
members. -/
theorem eq_of_isCoCartesianEdge_plain {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (hf : IsCoCartesianEdge (TypeFam.deltaProj 1)
      ((plainSection hc).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    {i : Fin ((DeltaN.cut 1).obj x).card} {j : Fin ((DeltaN.cut 1).obj y).card}
    (h : (DeltaN.cut 1).map f i = some j) {g g' : Member E P Q (shape x) i}
    (hg : E.map (f.unop 0) ⁻¹' g.1 = E.map (f.unop 0) ⁻¹' g'.1) : g = g' := by
  have e : (plainMap hc f).1.2 ⟨i, g'⟩ = (plainMap hc f).1.2 ⟨i, g⟩ := by
    rw [plainMap_eq_some hc f h, plainMap_eq_some hc f h]
    exact congrArg some (congrArg (Sigma.mk j) (Subtype.ext hg.symm))
  have e' := plainMap_eq_some hc f h g
  exact eq_of_heq (Sigma.mk.inj (eq_of_isCoCartesianEdge_deltaProj hf _
    ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (plainSection_fst hc)).trans
      (nerveMap_app_mk₁ _ f)) e' (e.trans e'))).2

/-- If the edge of the marked section at a morphism is coCartesian over the base, preimage is
injective on the members. -/
theorem eq_of_isCoCartesianEdge {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (hf : IsCoCartesianEdge (selfTensored.toBase (TypeFam.deltaProj 1))
      ((markedSection hc).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    {i : Fin (markedCut.obj x).card} {j : Fin (markedCut.obj y).card}
    (h : markedCut.map f i = some j) {g g' : Member E P Q (shape x) i}
    (hg : E.map (f.unop 0) ⁻¹' g.1 = E.map (f.unop 0) ⁻¹' g'.1) : g = g' := by
  have e : (markedMap hc f).1.2 ⟨i, g'⟩ = (markedMap hc f).1.2 ⟨i, g⟩ := by
    rw [markedMap_eq_some hc f h, markedMap_eq_some hc f h]
    exact congrArg some (congrArg (Sigma.mk j) (Subtype.ext hg.symm))
  have e' := markedMap_eq_some hc f h g
  exact eq_of_heq (Sigma.mk.inj (eq_of_isCoCartesianEdge_deltaProj
    (selfTensored.isCoCartesianEdge_source
      (TypeFam.isDeltaMonoidal_deltaProj 1).isCoCartesianFibration hf) _
    (markedSection_source_app hc f) e' (e.trans e'))).2

end FoundationalLemmas.LeftModuleFamilies

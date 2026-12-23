/-
Changes of the number of strands of the ribbons at the feet of 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.PassedFeet

/-!
# Changes of the number of strands at the feet of a 1-handle

A foot of a 1-handle is coloured by the plug of its handle, whatever the numbers of strands of the
ribbons that end there. If some of these ribbons change their number of strands in front of the
foot, then the coupon of the foot becomes `footHom`: the plug with a morphism at each leg.

The strands that enter a 1-handle at one foot leave it at the other one. So a change in front of one
foot may be moved through the handle: `footHom_tensorHom` does it for any morphisms between bundles
of strands, and `arrow_mk_footHom_mul` for the changes by one morphism `c : strands p ⟶ strands q`
of the legs that belong to a given curve (`change`).
-/

open CategoryTheory MonoidalCategory Kirby FurtherNotions.KirbyPlug

noncomputable section

namespace FurtherNotions.KirbyRoute

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

variable {M : ℕ}

section Rows

variable {ι : Type*} {m n s : ι → ℕ}

/-- The tensor product of morphisms between bundles of strands, in the order of a list. -/
def rowHom (f : ∀ i, (strands (m i) : KirbyFeet M) ⟶ strands (n i)) :
    ∀ L : List ι, (strands (L.map m).sum : KirbyFeet M) ⟶ strands (L.map n).sum
  | [] => 𝟙 _
  | i :: L => f i ⊗ₘ rowHom f L

variable (f : ∀ i, (strands (m i) : KirbyFeet M) ⟶ strands (n i))

/-- As an arrow, the tensor product of morphisms between bundles of strands is the product of the
arrows of its factors. -/
theorem arrow_mk_rowHom (L : List ι) :
    Arrow.mk (rowHom f L) = (L.map fun i => Arrow.mk (f i)).prod := by
  induction L with
  | nil => rfl
  | cons i L ih => exact congrArg (Arrow.mk (f i) * ·) ih

/-- The tensor product of identities of bundles of strands is an identity. -/
theorem rowHom_id (x : ι → ℕ) (L : List ι) :
    rowHom (fun i => 𝟙 (strands (x i) : KirbyFeet M)) L = 𝟙 _ := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change 𝟙 _ ⊗ₘ rowHom _ L = _
    rw [ih]
    exact id_tensorHom_id _ _

/-- Tensor products of morphisms between bundles of strands are composed factor by factor. -/
theorem rowHom_comp (g : ∀ i, (strands (n i) : KirbyFeet M) ⟶ strands (s i)) (L : List ι) :
    rowHom f L ≫ rowHom g L = rowHom (fun i => f i ≫ g i) L := by
  induction L with
  | nil => exact Category.id_comp _
  | cons i L ih =>
    refine (tensorHom_comp_tensorHom (f i) (rowHom f L) (g i) (rowHom g L)).trans ?_
    rw [ih]
    rfl

/-- A row of morphisms turned upside down: each of them is turned, in the other order. -/
theorem arrow_mk_turned_rowHom (L : List ι) :
    Arrow.mk (turned (rowHom f L)) = Arrow.mk (rowHom (fun i => turned (f i)) L.reverse) := by
  induction L with
  | nil => exact congrArg Arrow.mk (turned_id 0)
  | cons i L ih =>
    refine (arrow_mk_rightAdjointMate_tensorHom (f i) (rowHom f L)).trans ?_
    rw [arrow_mk_rowHom, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← arrow_mk_rowHom, ← ih]
    rfl

/-- Turning a morphism between bundles of strands upside down reverses composition. -/
theorem turned_comp {m n k : ℕ} (f : (strands m : KirbyFeet M) ⟶ strands n)
    (g : (strands n : KirbyFeet M) ⟶ strands k) : turned (f ≫ g) = turned g ≫ turned f :=
  comp_rightAdjointMate

/-- A row of morphisms, followed by a row that was turned upside down as a whole, is the row of the
composites, each factor being turned by itself. -/
theorem comp_turned_rowHom (F : ∀ i, (strands (s i) : KirbyFeet M) ⟶ strands (n i))
    (E : ∀ i, (strands (m i) : KirbyFeet M) ⟶ strands (n i)) (L : List ι) (h h') :
    rowHom F L.reverse ≫ eqToHom h ≫ turned (rowHom E L) =
      rowHom (fun i => F i ≫ turned (E i)) L.reverse ≫ eqToHom h' := by
  obtain ⟨h₁, h₂, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_mk_turned_rowHom E L)
  rw [e, ← rowHom_comp]
  simp

/-- A row of turned morphisms that is turned as a whole, followed by a row of turned morphisms, is
the row of the turned composites. -/
theorem turned_rowHom_comp (F : ∀ i, (strands (s i) : KirbyFeet M) ⟶ strands (n i))
    (E : ∀ i, (strands (m i) : KirbyFeet M) ⟶ strands (n i)) (L : List ι) (h h') :
    turned (rowHom (fun i => turned (E i)) L) ≫ eqToHom h ≫
        rowHom (fun i => turned (F i)) L.reverse =
      eqToHom h' ≫ rowHom (fun i => turned (F i ≫ turned (E i))) L.reverse := by
  obtain ⟨h₁, h₂, e⟩ := (Arrow.mk_eq_mk_iff _ _).1
    (arrow_mk_turned_rowHom (fun i => turned (E i)) L)
  have e' : (fun i => turned (F i ≫ turned (E i))) =
      fun i => turned (turned (E i)) ≫ turned (F i) := funext fun i => turned_comp _ _
  rw [e, e', ← rowHom_comp]
  simp

end Rows

section Feet

variable (j : Fin M) {ι : Type*} {x y l : ι → ℕ}

/-- The coupon of a foot, with a morphism at each leg. -/
def footHom (e : Bool) (E : ∀ i, (strands (x i) : KirbyFeet M) ⟶ strands (l i)) (L₀ L₁ : List ι) :
    (strands (L₀.map x).sum : KirbyFeet M) ⟶ strands (L₁.map x).sum :=
  rowHom E L₀ ≫ plug j e _ _ ≫ rowHom (fun i => turned (E i)) L₁

/-- The coupon of a foot with the identity at each leg is the plug of its 1-handle. -/
theorem footHom_id (e : Bool) (x : ι → ℕ) (L₀ L₁ : List ι) :
    footHom j e (fun i => 𝟙 (strands (x i))) L₀ L₁ = plug j e (L₀.map x).sum (L₁.map x).sum := by
  simp only [footHom, turned_id, rowHom_id]
  simp

/-- Plugs whose numbers of strands are equal agree up to the identifications of their ends. -/
theorem plug_congr (e : Bool) {m n m' n' : ℕ} (hm : m = m') (hn : n = n') :
    plug j e m n = eqToHom (congrArg strands hm) ≫ plug j e m' n' ≫
      eqToHom (congrArg strands hn.symm) := by
  subst hm hn
  simp

/-- In a monoidal category, a composite in the second factor of a tensor product of morphisms may be
moved in front of it and behind it. -/
theorem tensorHom_comp_comp {C : Type*} [Category C] [MonoidalCategory C] {X Y A A' B' B : C}
    (f : X ⟶ Y) (P : A ⟶ A') (t : A' ⟶ B') (Q : B' ⟶ B) :
    f ⊗ₘ (P ≫ t ≫ Q) = X ◁ P ≫ (f ⊗ₘ t) ≫ Y ◁ Q := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- **Morphisms may be moved through a 1-handle**: those at the legs of the first foot become
morphisms at the legs of the second one, turned upside down. -/
theorem footHom_tensorHom (E : ∀ i, (strands (x i) : KirbyFeet M) ⟶ strands (l i))
    (F : ∀ i, (strands (y i) : KirbyFeet M) ⟶ strands (l i)) (L₀ L₁ : List ι) :
    footHom j false E L₀ L₁ ⊗ₘ footHom j true F L₀.reverse L₁.reverse =
      plug j false (L₀.map x).sum (L₁.map x).sum ⊗ₘ
        footHom j true (fun i => F i ≫ turned (E i)) L₀.reverse L₁.reverse := by
  have h : ∀ (s : ι → ℕ) (L : List ι), (L.reverse.map s).sum = (L.map s).sum := fun s L => by
    rw [List.map_reverse, List.sum_reverse]
  have key := turned_comp_plug_tensorHom j (turned (rowHom E L₀))
    (rowHom (fun i => turned (E i)) L₁)
  rw [turned_turned] at key
  unfold footHom
  rw [plug_congr j true (h l L₀) (h l L₁), plug_congr j true (h x L₀) (h x L₁)]
  have e₁ : rowHom F L₀.reverse ≫ (eqToHom (congrArg strands (h l L₀)) ≫
      plug j true (L₀.map l).sum (L₁.map l).sum ≫ eqToHom (congrArg strands (h l L₁).symm)) ≫
        rowHom (fun i => turned (F i)) L₁.reverse =
      (rowHom F L₀.reverse ≫ eqToHom (congrArg strands (h l L₀))) ≫
        plug j true (L₀.map l).sum (L₁.map l).sum ≫
          (eqToHom (congrArg strands (h l L₁).symm) ≫
            rowHom (fun i => turned (F i)) L₁.reverse) := by
    simp only [Category.assoc]
  rw [e₁, tensorHom_comp_comp, key, ← tensorHom_comp_comp]
  congr 1
  simp only [Category.assoc]
  rw [turned_rowHom_comp F E L₁ _ (congrArg strands (h x L₁).symm), reassoc_of%
    comp_turned_rowHom F E L₀ (congrArg strands (h l L₀)) (congrArg strands (h x L₀))]

end Feet

section Congr

variable {ι κ : Type*} {m n : ι → ℕ} {m' n' : κ → ℕ}
  {f : ∀ i, (strands (m i) : KirbyFeet M) ⟶ strands (n i)}
  {f' : ∀ i, (strands (m' i) : KirbyFeet M) ⟶ strands (n' i)}

/-- The coupon of a foot depends on the morphisms at its legs alone. -/
theorem arrow_mk_footHom_congr (j : Fin M) (e : Bool) {L₀ L₁ : List ι} {L₀' L₁' : List κ}
    (h₀ : L₀.map (fun i => Arrow.mk (f i)) = L₀'.map fun i => Arrow.mk (f' i))
    (h₁ : L₁.map (fun i => Arrow.mk (f i)) = L₁'.map fun i => Arrow.mk (f' i)) :
    Arrow.mk (footHom j e f L₀ L₁) = Arrow.mk (footHom j e f' L₀' L₁') := by
  have hs : ∀ {L : List ι} {L' : List κ},
      L.map (fun i => Arrow.mk (f i)) = L'.map (fun i => Arrow.mk (f' i)) →
        (L.map n).sum = (L'.map n').sum := fun {L L'} h => by
    have := congrArg (fun K => (K.map fun a : Arrow (KirbyFeet M) => a.right.base.ends).sum) h
    rw [List.map_map, List.map_map] at this
    exact this
  refine arrow_mk_comp_congr ?_ (arrow_mk_comp_congr ?_ ?_)
  · rw [arrow_mk_rowHom, arrow_mk_rowHom, h₀]
  · rw [hs h₀, hs h₁]
  · rw [arrow_mk_rowHom, arrow_mk_rowHom]
    have := congrArg (List.map fun a : Arrow (KirbyFeet M) => Arrow.mk (rightAdjointMate a.hom)) h₁
    rw [List.map_map, List.map_map] at this
    exact congrArg List.prod this

end Congr

section Change

variable {p q : ℕ}

/-- The number of strands of a ribbon: one for a ribbon that does not belong to the curve, `p` for a
ribbon of the curve before the change and `q` after it. -/
def width (p q : ℕ) : Option Bool → ℕ
  | none => 1
  | some false => p
  | some true => q

variable (c : (strands p : KirbyFeet M) ⟶ strands q)

/-- The change of the number of strands of a ribbon by `c`, and by `c` turned upside down in the
other direction. A ribbon of the curve stays on the curve: the other cases are zero. -/
def change : ∀ s t : Option Bool, (strands (width p q s) : KirbyFeet M) ⟶ strands (width p q t)
  | some false, some true => c
  | some true, some false => turned c
  | none, none => 𝟙 _
  | some false, some false => 𝟙 _
  | some true, some true => 𝟙 _
  | none, some _ => 0
  | some _, none => 0

/-- The change from a number of strands to itself is the identity. -/
theorem change_self : ∀ s : Option Bool, change c s s = 𝟙 _
  | none => rfl
  | some false => rfl
  | some true => rfl

/-- The right mate of the zero morphism is zero. -/
theorem rightAdjointMate_zero {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {X Y : C} [HasRightDual X] [HasRightDual Y] :
    rightAdjointMate (0 : X ⟶ Y) = 0 := by
  simp [rightAdjointMate]

/-- The zero morphism turned upside down is zero. -/
theorem turned_zero {m n : ℕ} : turned (0 : (strands m : KirbyFeet M) ⟶ strands n) = 0 :=
  rightAdjointMate_zero

/-- The change turned upside down is the change in the other direction. -/
theorem turned_change : ∀ s t : Option Bool, turned (change c s t) = change c t s
  | some false, some true => rfl
  | some true, some false => turned_turned c
  | none, none => turned_id _
  | some false, some false => turned_id _
  | some true, some true => turned_id _
  | none, some false => turned_zero
  | none, some true => turned_zero
  | some false, none => turned_zero
  | some true, none => turned_zero

/-- Two changes in a row are one change, if the number of strands in the middle is the one at the
start or the one at the end. -/
theorem change_comp {s t u : Option Bool} (h : t = s ∨ t = u) :
    change c s t ≫ change c t u = change c s u := by
  obtain rfl | rfl := h
  · rw [change_self, Category.id_comp]
  · rw [change_self, Category.comp_id]

/-- **Changes of the number of strands may be moved through a 1-handle**: the two feet with changes
at their legs, from the numbers `x` of the ribbons to the numbers `l` at the legs, are worth the
first foot without changes and the second one with the changes from one side of the handle to the
other one. Here `m` carries a leg of the first foot to the leg of the second one behind it. -/
theorem arrow_mk_footHom_mul (j : Fin M) {ι : Type*} {x l : ι → Option Bool} {m : ι → ι}
    {L₀ L₁ : List ι} (h : ∀ b ∈ L₀ ++ L₁, l (m b) = l b ∧ (l b = x b ∨ l b = x (m b))) :
    Arrow.mk (footHom j false (fun b => change c (x b) (l b)) L₀ L₁) *
        Arrow.mk (footHom j true (fun b => change c (x b) (l b)) (L₀.map m).reverse
          (L₁.map m).reverse) =
      Arrow.mk (plug j false (L₀.map fun b => width p q (x b)).sum
          (L₁.map fun b => width p q (x b)).sum) *
        Arrow.mk (footHom j true (fun b => change c (x (m b)) (x b)) L₀.reverse L₁.reverse) := by
  have e₁ : ∀ L : List ι, (∀ b ∈ L, b ∈ L₀ ++ L₁) →
      (L.map m).reverse.map (fun b => Arrow.mk (change c (x b) (l b))) =
        L.reverse.map fun b => Arrow.mk (change c (x (m b)) (l b)) := fun L hL => by
    rw [← List.map_reverse, List.map_map]
    refine List.map_congr_left fun b hb => ?_
    change Arrow.mk (change c (x (m b)) (l (m b))) = _
    rw [(h b (hL b (List.mem_reverse.1 hb))).1]
  have e₂ : ∀ L : List ι, (∀ b ∈ L, b ∈ L₀ ++ L₁) →
      L.reverse.map (fun b =>
          Arrow.mk (change c (x (m b)) (l b) ≫ turned (change c (x b) (l b)))) =
        L.reverse.map fun b => Arrow.mk (change c (x (m b)) (x b)) := fun L hL => by
    refine List.map_congr_left fun b hb => ?_
    rw [turned_change, change_comp c (h b (hL b (List.mem_reverse.1 hb))).2.symm]
  have h₀ : ∀ b ∈ L₀, b ∈ L₀ ++ L₁ := fun b => List.mem_append_left _
  have h₁ : ∀ b ∈ L₁, b ∈ L₀ ++ L₁ := fun b => List.mem_append_right _
  rw [arrow_mk_footHom_congr j true (e₁ L₀ h₀) (e₁ L₁ h₁)]
  refine (congrArg Arrow.mk (footHom_tensorHom j (fun b => change c (x b) (l b))
    (fun b => change c (x (m b)) (l b)) L₀ L₁)).trans ?_
  exact congrArg (Arrow.mk _ * ·) (arrow_mk_footHom_congr j true (e₂ L₀ h₀) (e₂ L₁ h₁))

end Change

end FurtherNotions.KirbyRoute

/-
The value of a closed word with bigger colours.
-/
import Canon.Bridge.Proofs.CGP.State.Recolour.Evaluation
import Canon.DGGPR.StateSpace.Proofs.GraphValue.Summand

/-!
# The value of a closed word with bigger colours

Every label of a word has a whole colour, which is the sum of two parts.  When the choices of a part
carried along from one label are constant, and a coupon at this label has its value between the
first parts, the whole colour of the label may be replaced by its first part.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.SumColours`: colours that are sums of two parts.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.SumColours.value_none_eq`: a closed word has one value with the
  whole colours and with the first parts.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.ColourSplit

noncomputable section

universe v u w w'

namespace FurtherTheorems.GeneralisedOrbifolds

/-- Every label has a colour that is the sum of two parts. -/
structure SumColours (κ : Type w) (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- The sums. -/
  whole : κ → C
  /-- The parts. -/
  part : Bool → κ → C
  /-- The inclusions. -/
  incl : ∀ b c, part b c ⟶ whole c
  /-- The projections. -/
  proj : ∀ b c, whole c ⟶ part b c
  incl_proj : ∀ b c, incl b c ≫ proj b c = 𝟙 _
  incl_proj_not : ∀ b c, incl b c ≫ proj (!b) c = 0
  total : ∀ c, proj true c ≫ incl true c + proj false c ≫ incl false c = 𝟙 _

namespace SumColours

variable {κ : Type w} {C : Type u} [Category.{v} C] [Preadditive C] (P : SumColours κ C)

/-- The whole colour or a part of it. -/
def obj (c : κ) : Option Bool → C
  | none => P.whole c
  | some b => P.part b c

/-- The inclusion into the whole colour. -/
def into (c : κ) : ∀ x, P.obj c x ⟶ P.whole c
  | none => 𝟙 _
  | some b => P.incl b c

/-- The projection of the whole colour. -/
def onto (c : κ) : ∀ x, P.whole c ⟶ P.obj c x
  | none => 𝟙 _
  | some b => P.proj b c

theorem into_onto (c : κ) : ∀ x, P.into c x ≫ P.onto c x = 𝟙 _
  | none => Category.id_comp _
  | some b => P.incl_proj b c

/-- From one part through the whole colour to another part. -/
def via (c : κ) (x y : Option Bool) : P.obj c x ⟶ P.obj c y :=
  P.into c x ≫ P.onto c y

theorem via_self (c : κ) (x : Option Bool) : P.via c x x = 𝟙 _ :=
  P.into_onto c x

theorem via_comp {c : κ} {x y z : Option Bool} (hy : y = none ∨ y = x ∨ y = z) :
    P.via c x y ≫ P.via c y z = P.via c x z := by
  rcases hy with rfl | rfl | rfl
  · refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.id_comp _).trans (Category.id_comp _)
  · rw [via_self, Category.id_comp]
  · rw [via_self, Category.comp_id]

theorem via_eq_zero {c : κ} {x y : Option Bool} {b : Bool} (hx : x = some b)
    (hy : y = some !b) : P.via c x y = 0 := by
  subst hx hy
  exact P.incl_proj_not b c

theorem via_add {c : κ} {x y y' : Option Bool} (hx : x = none) (hy : y = some true)
    (hy' : y' = some false) : P.via c x y ≫ P.via c y x + P.via c x y' ≫ P.via c y' x = 𝟙 _ := by
  subst hx hy hy'
  have h : ∀ b, P.via c none (some b) ≫ P.via c (some b) none = P.proj b c ≫ P.incl b c := fun b =>
    congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.comp_id _)
  rw [h, h]
  exact P.total c

open scoped Classical in
/-- A whole colour at one label is split, when the other colours are kept. -/
def split (f : κ → Option Bool) {δ : κ} (hδ : f δ = none) :
    ColourSplit δ (fun c => P.obj c (f c))
      (fun b c => P.obj c (Function.update f δ (some b) c)) where
  incl b c := P.via c _ _
  proj b c := P.via c _ _
  incl_proj b c := by
    refine (P.via_comp ?_).trans (P.via_self c _)
    by_cases hc : c = δ
    · exact .inl (hc ▸ hδ)
    · exact .inr (.inl (Function.update_of_ne hc _ _).symm)
  incl_proj_ne := ⟨(P.via_comp (.inl hδ)).trans (P.via_eq_zero (b := true)
      (Function.update_self ..) (Function.update_self ..)), (P.via_comp (.inl hδ)).trans
      (P.via_eq_zero (b := false) (Function.update_self ..) (Function.update_self ..))⟩
  total := P.via_add hδ (Function.update_self ..) (Function.update_self ..)
  proj_incl_away b c hc :=
    (P.via_comp (.inr (.inl (Function.update_of_ne hc _ _)))).trans (P.via_self c _)

section Words

variable [MonoidalCategory C] [RightRigidCategory C]

/-- From one choice of parts on a line to another. -/
def line (f g : κ → Option Bool) (s : List (TangleEnd κ)) :
    endsObject (fun c => P.obj c (f c)) s ⟶ endsObject (fun c => P.obj c (g c)) s :=
  endsHom (endHom (fun c => P.via c (f c) (g c)) fun c => P.via c (g c) (f c)) s

theorem line_comp_of_via {f g h : κ → Option Bool}
    (h₁ : ∀ c, P.via c (f c) (g c) ≫ P.via c (g c) (h c) = P.via c (f c) (h c))
    (h₂ : ∀ c, P.via c (h c) (g c) ≫ P.via c (g c) (f c) = P.via c (h c) (f c)) :
    ∀ s : List (TangleEnd κ), P.line f g s ≫ P.line g h s = P.line f h s
  | [] => Category.comp_id _
  | (c, true) :: s => (tensorHom_comp_tensorHom ..).trans
      (congrArg₂ (· ⊗ₘ ·) (h₁ c) (line_comp_of_via h₁ h₂ s))
  | (c, false) :: s => (tensorHom_comp_tensorHom ..).trans
      (congrArg₂ (· ⊗ₘ ·) ((comp_rightAdjointMate ..).symm.trans (congrArg rightAdjointMate (h₂ c)))
        (line_comp_of_via h₁ h₂ s))

theorem line_comp {f g h : κ → Option Bool} (hg : ∀ c, g c = none ∨ g c = f c ∨ g c = h c)
    (s : List (TangleEnd κ)) : P.line f g s ≫ P.line g h s = P.line f h s :=
  P.line_comp_of_via (fun c => P.via_comp (hg c))
    (fun c => P.via_comp ((hg c).imp_right Or.symm)) s

theorem line_self (f : κ → Option Bool) : ∀ s : List (TangleEnd κ), P.line f f s = 𝟙 _
  | [] => rfl
  | (c, true) :: s => (congrArg₂ (· ⊗ₘ ·) (P.via_self c _) (line_self f s)).trans
      (id_tensorHom_id _ _)
  | (c, false) :: s => (congrArg₂ (· ⊗ₘ ·) ((congrArg rightAdjointMate (P.via_self c _)).trans
      rightAdjointMate_id) (line_self f s)).trans (id_tensorHom_id _ _)

variable [MonoidalPreadditive C]

omit [RightRigidCategory C] in
/-- A line with a zero at one end is zero. -/
theorem endsHom_eq_zero [RightRigidCategory C] {F F' : κ → C}
    {φ : ∀ a, endObject F a ⟶ endObject F' a} :
    ∀ {s : List (TangleEnd κ)} {a : TangleEnd κ}, a ∈ s → φ a = 0 → endsHom φ s = 0
  | b :: s, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [endsHom, h]
      exact MonoidalPreadditive.zero_tensor _
    · rw [endsHom, endsHom_eq_zero ha h]
      exact MonoidalPreadditive.tensor_zero _

/-- A line that leaves a part at one end is zero. -/
theorem line_eq_zero {f g : κ → Option Bool} {s : List (TangleEnd κ)} {a : TangleEnd κ}
    (ha : a ∈ s) {b : Bool} (hf : f a.1 = some b) (hg : g a.1 = some !b) : P.line f g s = 0 := by
  refine endsHom_eq_zero ha ?_
  obtain ⟨c, _ | _⟩ := a
  · show (P.via c (g c) (f c))ᘁ = 0
    rw [P.via_eq_zero hg (by rw [Bool.not_not]; exact hf)]
    simp [rightAdjointMate]
  · exact P.via_eq_zero hf hg

variable [BraidedCategory C] [Canon.RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t →
    (endsObject (fun c => P.obj c none) s ⟶ endsObject (fun c => P.obj c none) t))

/-- The coupons between chosen parts. -/
def coupon (f : κ → Option Bool) ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t) :
    endsObject (fun c => P.obj c (f c)) s ⟶ endsObject (fun c => P.obj c (f c)) t :=
  P.line f (fun _ => none) s ≫ G box ≫ P.line (fun _ => none) f t

omit [MonoidalPreadditive C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The coupons between other parts of the chosen ones. -/
theorem line_coupon_line {f g : κ → Option Bool} (hf : ∀ c, f c = none ∨ f c = g c)
    ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t) :
    P.line g f s ≫ P.coupon G f box ≫ P.line f g t = P.coupon G g box := by
  simp only [coupon, Category.assoc]
  rw [P.line_comp fun c => (hf c).imp_right .inr, ← Category.assoc,
    P.line_comp fun c => (hf c).imp_right .inl]

omit [MonoidalPreadditive C] in
/-- A word with a zero coupon is zero. -/
theorem evalPath_eq_zero [MonoidalPreadditive C] {F : κ → C}
    {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}
    {s' t' : List (TangleEnd κ)} {box : Coupon s' t'} (h0 : G box = 0) :
    ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon)) (h : IsPath s w t),
      (∃ x ∈ w, x.gen = .coupon box) → evalPath F G w h = 0
  | _, _, x :: w, ⟨h, h'⟩, ⟨y, hy, hyb⟩ => by
    subst h
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨l, g, r⟩ := y
      obtain rfl : g = _ := hyb
      simp only [evalPath]
      have : (⟨l, .coupon box, r⟩ : Slice κ Coupon).eval F G = 0 := by
        show padEnds F l r (G box) = 0
        rw [h0]
        simp [padEnds]
      rw [this]
      simp
    · simp only [evalPath]
      rw [evalPath_eq_zero h0 w h' ⟨y, hy, hyb⟩]
      simp

omit [MonoidalPreadditive C] [Preadditive C] in
/-- Isomorphic colours give a closed word one value. -/
theorem evalPath_eq_of_iso {F F' : κ → C} (e : ∀ c, F c ≅ F' c)
    {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}
    {G' : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F' s ⟶ endsObject F' t)}
    (hG : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
      G box ≫ endsHom (endHom (fun c => (e c).hom) fun c => (e c).inv) t =
        endsHom (endHom (fun c => (e c).hom) fun c => (e c).inv) s ≫ G' box)
    {w : List (Slice κ Coupon)} (h : IsPath [] w []) :
    evalPath F G w h = evalPath F' G' w h := by
  let T := endsTransportIso (f := _root_.id) fun c => Iso.refl (F' c)
  have hT : ∀ s, (endsTransportIso (f := _root_.id) (F' := F') e s).hom =
      endsHom (endHom (fun c => (e c).hom) fun c => (e c).inv) s ≫ (T s).hom := by
    intro s
    induction s with
    | nil => exact (Category.comp_id _).symm
    | cons a s ih =>
      refine (congrArg (_ ⊗ₘ ·) ih).trans (Eq.trans ?_ (tensorHom_comp_tensorHom ..).symm)
      refine congrArg (· ⊗ₘ _) ?_
      obtain ⟨c, _ | _⟩ := a
      · exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) rightAdjointMate_id.symm)
      · exact (Category.comp_id _).symm
  have key := fun {F₁ : κ → C} (e₁ : ∀ c, F₁ c ≅ F' c) G₁ hG₁ =>
    eval_mapColours (f := _root_.id) (F' := F') e₁ (G := G₁)
      (Coupon' := fun s t => endsObject F' s ⟶ endsObject F' t) (G' := fun _ _ m => m)
      (g := fun {s t} (box : Coupon s t) => (T s).inv ≫ G' box ≫ (T t).hom) hG₁ ⟨w, h⟩
  exact (Category.comp_id _).symm.trans ((key e G fun s t box => by simp [hT, reassoc_of% hG]).trans
    ((key (fun c => Iso.refl _) G' fun s t box => by simp [T]).symm.trans (Category.comp_id _)))

open scoped Classical in
/-- **The whole colour of one label may be replaced by its first part**, if the choices carried
along from it are constant and a coupon at it comes from the first parts. -/
theorem evalPath_update {f : κ → Option Bool} {δ : κ} (hδ : f δ = none) {w : List (Slice κ Coupon)}
    (h : IsPath [] w [])
    (hconst : ∀ Us ∈ chains δ w, IsChain [] w Us → ∃ b, Us = constChain δ b w)
    {s t : List (TangleEnd κ)} {box : Coupon s t} (hw : ∃ x ∈ w, x.gen = .coupon box)
    (hend : ∃ a ∈ s ++ t, a.1 = δ)
    (hbox : ∃ g, G box = P.line (fun _ => none) (fun _ => some true) s ≫ g ≫
      P.line (fun _ => some true) (fun _ => none) t) :
    evalPath (fun c => P.obj c (f c)) (P.coupon G f) w h =
      evalPath (fun c => P.obj c (Function.update f δ (some true) c))
        (P.coupon G (Function.update f δ (some true))) w h := by
  let D := P.split f hδ
  have hG : ∀ b ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
      D.lineIncl b s ≫ P.coupon G f box ≫ D.lineProj b t =
        P.coupon G (Function.update f δ (some b)) box := fun b s t box =>
    P.line_coupon_line G (fun c => by
      by_cases hc : c = δ
      · exact .inl (hc ▸ hδ)
      · exact .inr (Function.update_of_ne hc _ _).symm) box
  have h0 : P.coupon G (Function.update f δ (some false)) box = 0 := by
    obtain ⟨g, hg⟩ := hbox
    obtain ⟨a, ha, rfl⟩ := hend
    have hu : Function.update f a.1 (some false) a.1 = some false := Function.update_self ..
    rw [coupon, hg, Category.assoc, Category.assoc, P.line_comp (fun _ => .inl rfl),
      ← Category.assoc, P.line_comp (fun _ => .inl rfl)]
    rcases List.mem_append.1 ha with ha | ha
    · rw [P.line_eq_zero ha hu rfl, Limits.zero_comp]
    · rw [P.line_eq_zero ha (b := true) rfl hu, Limits.comp_zero, Limits.comp_zero]
  exact DGGPR.evalPath_eq_summand D (P.coupon G f) hG h hconst (evalPath_eq_zero h0 w h hw)

/-- What lets the whole colour of the label `δ` of the word be replaced by its first part. -/
def IsAnchored (w : List (Slice κ Coupon)) (δ : κ) : Prop :=
  (∀ Us ∈ chains δ w, IsChain [] w Us → ∃ b, Us = constChain δ b w) ∧
    ∃ (s t : List (TangleEnd κ)) (box : Coupon s t), (∃ x ∈ w, x.gen = .coupon box) ∧
      (∃ a ∈ s ++ t, a.1 = δ) ∧
      ∃ g, G box = P.line (fun _ => none) (fun _ => some true) s ≫ g ≫
        P.line (fun _ => some true) (fun _ => none) t

/-- The value of a closed word with chosen parts. -/
def value (f : κ → Option Bool) {w : List (Slice κ Coupon)} (h : IsPath [] w []) : 𝟙_ C ⟶ 𝟙_ C :=
  evalPath (fun c => P.obj c (f c)) (P.coupon G f) w h

open scoped Classical in
/-- The first parts at finitely many labels. -/
theorem value_finset {w : List (Slice κ Coupon)} (h : IsPath [] w []) (N : Finset κ)
    (hN : ∀ δ ∈ N, P.IsAnchored G w δ) :
    P.value G (fun _ => none) h = P.value G (fun c => if c ∈ N then some true else none) h := by
  induction N using Finset.induction_on with
  | empty => rfl
  | insert δ N hδ ih =>
    obtain ⟨h₁, s, t, box, h₂, h₃, h₄⟩ := hN δ (Finset.mem_insert_self ..)
    refine (ih fun δ hδ => hN δ (Finset.mem_insert_of_mem hδ)).trans
      ((P.evalPath_update G (if_neg hδ) h h₁ h₂ h₃ h₄).trans (congrArg (P.value G · h) ?_))
    funext c
    by_cases hc : c = δ
    · subst hc
      simp
    · simp [hc]

/-- **A closed word has one value with the whole colours and with the first parts**, when every
label at which they differ is anchored. -/
theorem value_none_eq [Finite κ] {w : List (Slice κ Coupon)} (h : IsPath [] w [])
    (hw : ∀ δ, P.IsAnchored G w δ ∨ P.proj true δ ≫ P.incl true δ = 𝟙 _) :
    P.value G (fun _ => none) h = P.value G (fun _ => some true) h := by
  classical
  have := Fintype.ofFinite κ
  let N : Finset κ := {δ | P.IsAnchored G w δ}
  let f : κ → Option Bool := fun c => if c ∈ N then some true else none
  have hf : ∀ c, f c = some true ∨ f c = none ∧ P.proj true c ≫ P.incl true c = 𝟙 _ := fun c => by
    by_cases hc : c ∈ N
    · exact .inl (if_pos hc)
    · exact .inr ⟨if_neg hc, (hw c).resolve_left fun h => hc (by simpa [N] using h)⟩
  let e : ∀ c, P.obj c (f c) ≅ P.obj c (some true) := fun c =>
    { hom := P.via c _ _
      inv := P.via c _ _
      hom_inv_id := by
        rcases hf c with h | ⟨h, h'⟩
        · exact (P.via_comp (.inr (.inl h.symm))).trans (P.via_self c _)
        · rw [h]
          exact (congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.comp_id _)).trans h'
      inv_hom_id := by
        refine (P.via_comp ?_).trans (P.via_self c _)
        exact (hf c).elim (fun h => .inr (.inl h)) fun h => .inl h.1 }
  have hfc : ∀ c, f c = none ∨ f c = some true := fun c => (hf c).elim .inr fun h => .inl h.1
  refine (P.value_finset G h N fun δ hδ => by simpa [N] using hδ).trans ?_
  refine evalPath_eq_of_iso e (fun s t box => ?_) h
  show _ ≫ P.line f (fun _ => some true) t = P.line f (fun _ => some true) s ≫ _
  have he : ∀ c, P.via c (f c) (some true) ≫ P.via c (some true) (f c) = P.via c (f c) (f c) :=
    fun c => (e c).hom_inv_id.trans (P.via_self c _).symm
  rw [← P.line_coupon_line G hfc box, ← Category.assoc (P.line f _ s), P.line_comp_of_via he he,
    line_self, Category.id_comp]

end Words

end SumColours

end FurtherTheorems.GeneralisedOrbifolds

end

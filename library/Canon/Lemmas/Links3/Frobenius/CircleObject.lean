import Canon.Lemmas.BarNatan.CapComp
import Canon.Lemmas.BarNatan.Fork
import Canon.Lemmas.BarNatan.IntervalGeneration
import Canon.Published3.Frobenius.CobordismState
import Canon.Published3.Frobenius.TwoCob
import Canon.Published.TensorCategory.FrobeniusDuality

/-!
# The circle as a Frobenius object

The circle is a Frobenius object of the category of two-dimensional cobordisms, and the recursion
that gives the value of a surface for a commutative Frobenius object rebuilds a surface from the
structure maps of the circle.

## Main results

* `Published3.Frobenius.TwoCob.circleFrobenius`: the circle is a Frobenius object.
* `Published3.Frobenius.TwoCob.eq_comp_forkHom`: the first boundary circle of a surface, if another
  one lies on its component.
* `Published3.Frobenius.TwoCob.eq_genusState_tensorHom`: the first boundary circle of a surface, if
  it is alone on its component.
* `Published3.Frobenius.TwoCob.eq_closed`: a component without boundary.
* `Published3.Frobenius.TwoCob.homMk_eq_pairing`: the first ingoing circle of a surface.
-/

open CategoryTheory MonoidalCategory BarNatan

open BarNatan.Smoothing (circles)

namespace Published3.Frobenius

/-! ### The boundary circles of a disjoint union -/

section Side

variable {a b a' b' : ℕ}

/-- The circle of a disjoint union as a circle of one of its parts. -/
def side : Port (circles (a' + a)) (circles (b' + b)) →
    Port (circles a) (circles b) ⊕ Port (circles a') (circles b')
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl i) => Sum.map ingoingCircle ingoingCircle ((blocks a a').symm i)
  | Sum.inr (Sum.inr i) => Sum.map circle circle ((blocks b b').symm i)

/-- The numbering of the circles of a disjoint union forgets the part of no circle. -/
theorem unionSide_portEquiv_symm (x : Port (circles (a' + a)) (circles (b' + b))) :
    unionSide (circles a) (circles b) (circles a') (circles b')
      ((portEquiv (numberUnion a a') (numberUnion b b')).symm x) = side x := by
  have h1 : ∀ z : Fin a ⊕ Fin a', unionSide (circles a) (circles b) (circles a') (circles b')
      (Sum.inr (Sum.inl z)) = Sum.map ingoingCircle ingoingCircle z := by
    rintro (z | z) <;> rfl
  have h2 : ∀ z : Fin b ⊕ Fin b', unionSide (circles a) (circles b) (circles a') (circles b')
      (Sum.inr (Sum.inr z)) = Sum.map circle circle z := by
    rintro (z | z) <;> rfl
  rcases x with i | i | i
  · exact i.elim0
  · exact h1 _
  · exact h2 _

variable (S : Cobordism (circles a) (circles b)) (T : Cobordism (circles a') (circles b'))

/-- The components of a disjoint union. -/
theorem sideBySide_rel (x y : Port (circles (a' + a)) (circles (b' + b))) :
    (sideBySide S T).rel.r x y ↔ (sumSetoid S.rel T.rel).r (side x) (side y) := by
  rw [← unionSide_portEquiv_symm, ← unionSide_portEquiv_symm]
  rfl

/-- The genera of the components of a disjoint union. -/
theorem sideBySide_genus (x : Port (circles (a' + a)) (circles (b' + b))) :
    (sideBySide S T).genus x = Sum.elim S.genus T.genus (side x) := by
  rw [← unionSide_portEquiv_symm]
  rfl

/-- The number of a thing after `a` others. -/
theorem blocks_symm_natAdd (a b : ℕ) (i : Fin b) {j : Fin (b + a)} (h : (j : ℕ) = a + i) :
    (blocks a b).symm j = Sum.inr i :=
  (Equiv.symm_apply_eq _).2 (Fin.ext h)

end Side

/-! ### Forks -/

section Fork

variable {a b a' b' c : ℕ}

/-- The surfaces of genus `0` on `a` ingoing circles: the outgoing circle `j` lies on the surface of
the ingoing circle `f j`. -/
abbrev forkCircles (f : Fin b → Fin a) : Cobordism (circles a) (circles b) :=
  Cobordism.fork f

/-- Forks compose as the maps of circles do. -/
theorem forkCircles_comp (f : Fin b → Fin a) {g : Fin c → Fin b} (hg : Function.Surjective g) :
    (forkCircles f).comp (forkCircles g) = forkCircles (f ∘ g) := by
  refine (Cobordism.comp_fork _ _ hg).trans (Cobordism.ext' (fun x y => ?_) (fun _ => rfl) rfl)
  have h : ∀ x : Port (circles a) (circles c),
      Cobordism.forkLabel (P := circles a) (Q := circles b) f (Sum.map id (Sum.map id g) x) =
        Cobordism.forkLabel (P := circles a) (Q := circles c) (f ∘ g) x := by
    rintro (i | i | i)
    · exact i.elim0
    · rfl
    · rfl
  exact iff_of_eq (congrArg₂ Eq (h x) (h y))

/-- The cylinders of a permutation are a fork. -/
theorem ofIso_renumber (e : Fin a ≃ Fin b) :
    Cobordism.ofIso (renumber e) = forkCircles e.symm := by
  have h : Cobordism.ofIso (renumber e) = (Cobordism.id (circles a)).pullTop e.symm := by
    refine Cobordism.ext' (fun x y => ?_) (fun _ => rfl) rfl
    rcases x with i | i | i
    · exact i.elim0
    all_goals
      rcases y with j | j | j
      · exact j.elim0
      all_goals exact Iff.rfl
  exact h.trans ((Cobordism.comp_fork _ _ e.symm.surjective).symm.trans (Cobordism.id_comp _))

/-- The disjoint union of two forks is a fork. -/
theorem sideBySide_fork (f : Fin b → Fin a) (g : Fin b' → Fin a') :
    sideBySide (forkCircles f) (forkCircles g) =
      forkCircles (blocks a a' ∘ Sum.map f g ∘ (blocks b b').symm) := by
  have h : ∀ x : Port (circles (a' + a)) (circles (b' + b)),
      Cobordism.forkLabel (P := circles (a' + a)) (Q := circles (b' + b))
        (blocks a a' ∘ Sum.map f g ∘ (blocks b b').symm) x =
      blocks a a' (Sum.map (Cobordism.forkLabel (P := circles a) (Q := circles b) f)
        (Cobordism.forkLabel (P := circles a') (Q := circles b') g) (side x)) := by
    rintro (i | i | i)
    · exact i.elim0
    · obtain ⟨z, rfl⟩ := (blocks a a').surjective i
      change blocks a a' z =
        blocks a a' (Sum.map _ _ (Sum.map _ _ ((blocks a a').symm (blocks a a' z))))
      rw [Equiv.symm_apply_apply]
      rcases z with z | z <;> rfl
    · change blocks a a' (Sum.map f g ((blocks b b').symm i)) =
        blocks a a' (Sum.map _ _ (Sum.map _ _ ((blocks b b').symm i)))
      generalize (blocks b b').symm i = z
      rcases z with z | z <;> rfl
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [sideBySide_rel]
    refine Iff.trans ?_ ((iff_of_eq (congrArg₂ Eq (h x) (h y))).trans
      (blocks a a').injective.eq_iff).symm
    generalize side x = u
    generalize side y = v
    rcases u with u | u <;> rcases v with v | v
    · exact Sum.inl_injective.eq_iff.symm
    · exact iff_of_false id Sum.inl_ne_inr
    · exact iff_of_false id Sum.inr_ne_inl
    · exact Sum.inr_injective.eq_iff.symm
  · rw [sideBySide_genus]
    generalize side x = u
    rcases u with u | u <;> rfl

end Fork

namespace TwoCob

open MonObj ComonObj BraidRep

/-- Morphisms with the same cobordism are equal. -/
theorem hom_ext {l m : TwoCob} {S T : l ⟶ m} (h : cob S = cob T) : S = T :=
  congrArg homMk h

/-- The circle is a Frobenius object: its structure maps are the disc and the pair of pants, each in
both directions. -/
instance circleFrobenius : FrobeniusObj (of 1) where
  one := homMk (Cobordism.elementary 1 0)
  mul := homMk (Cobordism.elementary 1 2)
  counit := homMk (Cobordism.elementary 0 1)
  comul := homMk (Cobordism.elementary 2 1)
  one_mul := hom_ext (by decide +kernel)
  mul_one := hom_ext (by decide +kernel)
  mul_assoc := hom_ext (by decide +kernel)
  counit_comul := hom_ext (by decide +kernel)
  comul_counit := hom_ext (by decide +kernel)
  comul_assoc := hom_ext (by decide +kernel)
  mul_comul := hom_ext (by decide +kernel)
  mul_comul' := hom_ext (by decide +kernel)

/-- The surfaces with one ingoing circle as morphisms. -/
def forkHom {a b : ℕ} (f : Fin b → Fin a) : of a ⟶ of b :=
  homMk (forkCircles f)

/-- The pair of pants with two outgoing circles is a fork. -/
theorem elementary_two_one :
    Cobordism.elementary 2 1 = forkCircles (fun _ => 0 : Fin 2 → Fin 1) :=
  Cobordism.ext' (fun _ _ => iff_of_true trivial (Subsingleton.elim (α := Fin 1) _ _))
    (fun _ => rfl) rfl

/-- Cylinders are a fork. -/
theorem id_circles (a : ℕ) : Cobordism.id (circles a) = forkCircles id :=
  (ofIso_renumber_refl a).symm.trans (ofIso_renumber _)

/-- A fork beside a first cylinder. -/
theorem whiskerLeft_forkHom {a b : ℕ} (f : Fin b → Fin a) :
    (of 1 ◁ forkHom f : of (a + 1) ⟶ of (b + 1)) =
      forkHom (Fin.cases 0 fun i => (f i).succ) := by
  refine hom_ext ((congrArg (fun U => sideBySide U (forkCircles f)) (id_circles 1)).trans
    ((sideBySide_fork id f).trans (congrArg forkCircles (funext fun i => ?_))))
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    change blocks 1 a (Sum.map id f ((blocks 1 b).symm i.succ)) = (f i).succ
    rw [blocks_symm_natAdd 1 b i (Nat.add_comm _ _)]
    exact Fin.ext (Nat.add_comm _ _)

/-- Splitting the first circle is a fork. -/
theorem split_zero (m : ℕ) :
    (Δ[of 1] ▷ of m ≫ (α_ (of 1) (of 1) (of m)).hom : of (m + 1) ⟶ of (m + 2)) =
      forkHom (Fin.cases 0 id : Fin (m + 2) → Fin (m + 1)) := by
  have h : (sideBySide (Cobordism.elementary 2 1) (Cobordism.id (circles m))).comp
      (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc m 1 1).symm))) =
        forkCircles (Fin.cases 0 id : Fin (m + 2) → Fin (m + 1)) := by
    rw [elementary_two_one, id_circles, sideBySide_fork, ofIso_renumber]
    refine (forkCircles_comp _ (Equiv.surjective _)).trans
      (congrArg forkCircles (funext fun i => ?_))
    change blocks 1 m (Sum.map (fun _ => 0) id ((blocks 2 m).symm i)) = Fin.cases 0 id i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [blocks_symm_natAdd 2 m i (Nat.add_comm _ 2)]
        exact Fin.ext (Nat.add_comm _ _)
  exact hom_ext h

/-- The exchange of the first two circles is a fork. -/
theorem braidFirst_eq (m : ℕ) : ((braidFirst (of 1) (of m)).hom : of (m + 2) ⟶ of (m + 2)) =
    forkHom (Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ)) := by
  have h : (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc m 1 1)))).comp
      ((sideBySide (Cobordism.ofIso (renumber (swapBlocks 1 1))) (Cobordism.id (circles m))).comp
        (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc m 1 1).symm)))) =
        forkCircles
          (Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ) : Fin (m + 2) → Fin (m + 2)) := by
    rw [id_circles, ofIso_renumber, ofIso_renumber, sideBySide_fork]
    refine (congrArg _ (forkCircles_comp _ (Equiv.surjective _))).trans
      ((forkCircles_comp _ ?_).trans (congrArg forkCircles (funext fun i => ?_)))
    · exact (blocks 2 m).surjective.comp ((Sum.map_surjective.2
        ⟨(swapBlocks 1 1).symm.surjective, Function.surjective_id⟩).comp
          ((blocks 2 m).symm.surjective.comp Function.surjective_id))
    change blocks 2 m (Sum.map (swapBlocks 1 1).symm id ((blocks 2 m).symm i)) = _
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [blocks_symm_natAdd 2 m i (Nat.add_comm _ 2)]
        exact Fin.ext (Nat.add_comm _ _)
  exact hom_ext h

/-- Forks compose as the maps of circles do. -/
theorem forkHom_comp {a b c : ℕ} (f : Fin b → Fin a) {g : Fin c → Fin b}
    (hg : Function.Surjective g) : forkHom f ≫ forkHom g = forkHom (f ∘ g) :=
  hom_ext (forkCircles_comp f hg)

/-- Splitting a later circle behind the first one, with the new circle brought to the front. -/
theorem split_succ {m : ℕ} (i : Fin m) :
    (of 1 ◁ forkHom (Fin.cases i id : Fin (m + 1) → Fin m) ≫ (braidFirst (of 1) (of m)).hom :
      of (m + 1) ⟶ of (m + 2)) = forkHom (Fin.cases i.succ id : Fin (m + 2) → Fin (m + 1)) := by
  refine (congrArg₂ (CategoryStruct.comp (X := of (m + 1)) (Y := of (m + 2)) (Z := of (m + 2)))
    (whiskerLeft_forkHom _) (braidFirst_eq m)).trans ((forkHom_comp _ ?_).trans
      (congrArg forkHom (funext fun k => ?_)))
  · refine fun k => ?_
    induction k using Fin.cases with
    | zero => exact ⟨1, rfl⟩
    | succ k =>
      induction k using Fin.cases with
      | zero => exact ⟨0, rfl⟩
      | succ k => exact ⟨k.succ.succ, rfl⟩
  · induction k using Fin.cases with
    | zero => rfl
    | succ k =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k => rfl

/-- A surface whose first boundary circle lies on the component of another one comes from the
surface without this circle by splitting the other one. -/
theorem eq_comp_forkHom {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1))) {j : Fin m}
    (hj : S.rel.r (circle 0) (circle j.succ)) :
    homMk (l := of 0) (m := of (m + 1)) S =
      homMk (l := of 0) (m := of m) (dropFirst S) ≫
        forkHom (Fin.cases j id : Fin (m + 1) → Fin m) := by
  have h : ∀ x : Port (circles 0) (circles (m + 1)), S.rel.r x
      (Sum.map id (Sum.map id Fin.succ) (Sum.map id (Sum.map id (Fin.cases j id)) x)) := by
    rintro (i | i | i)
    · exact i.elim0
    · exact Fin.elim0 i
    · induction i using Fin.cases with
      | zero => exact hj
      | succ i => exact S.rel.refl _
  refine hom_ext (Eq.trans ?_ (Cobordism.comp_fork _ _ fun i => ⟨Fin.succ i, rfl⟩).symm)
  refine Cobordism.ext' (fun x y => ?_) (fun x => S.genus_congr _ _ (h x)) rfl
  exact ⟨fun e => S.rel.trans (S.rel.symm (h x)) (S.rel.trans e (h y)),
    fun e => S.rel.trans (h x) (S.rel.trans e (S.rel.symm (h y)))⟩

/-- Two connected surfaces glued along at least one circle. -/
theorem connected_comp_connected (l m n g h : ℕ) (x : Port (circles l) (circles n)) :
    (Cobordism.connected (circles l) (circles (m + 1)) g).comp
        (Cobordism.connected (circles (m + 1)) (circles n) h) =
      Cobordism.connected (circles l) (circles n) (g + h + m) := by
  have hw : (Cobordism.connected (circles l) (circles (m + 1)) g).totalWeight +
      (Cobordism.connected (circles (m + 1)) (circles n) h).totalWeight =
        partWeight (circles l) (circles n) (g + h + m) Finset.univ := by
    rw [Khovanov.weight_connected_circles g (circle 0),
      Khovanov.weight_connected_circles h (ingoingCircle 0), partWeight_univ_circles,
      Khovanov.card_circles, Khovanov.card_circles, Khovanov.card_circles]
    push_cast
    ring
  exact Cobordism.comp_eq_connected _ _ (Cobordism.glue_connected_right _ h fun _ =>
    ⟨Sum.inr (0 : Fin (m + 1)), trivial⟩) rfl rfl x (g + h + m) hw

/-- The state of genus `g` of the circle is the surface of genus `g` with one boundary circle. -/
theorem genusState_eq : ∀ g : ℕ,
    genusState (of 1) g = homMk (Cobordism.connected (circles 0) (circles 1) g)
  | 0 => hom_ext (Khovanov.elementary_eq_connected (i := 1) (j := 0) (Nat.succ_ne_zero _))
  | g + 1 => by
    have h : Cobordism.comp (Cobordism.elementary 2 1) (Cobordism.elementary 1 2) =
        Cobordism.connected (circles 1) (circles 1) 1 := by
      rw [Khovanov.elementary_eq_connected (Nat.succ_ne_zero _),
        Khovanov.elementary_eq_connected (Nat.succ_ne_zero _)]
      exact connected_comp_connected 1 1 1 0 0 (circle 0)
    rw [genusState, genusState_eq g]
    refine hom_ext ((congrArg (Cobordism.comp _) h).trans ?_)
    exact connected_comp_connected 0 0 1 g 1 (circle 0)

/-- A surface whose first boundary circle is alone on its component is the disjoint union of this
component and the surface without the circle. -/
theorem eq_sideBySide_dropFirst {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1)))
    (h : ∀ j : Fin m, ¬S.rel.r (circle 0) (circle j.succ)) :
    S = sideBySide (Cobordism.connected (circles 0) (circles 1) (S.genus (circle 0)))
      (dropFirst S) := by
  have hs : ∀ i : Fin m, side (a := 0) (b := 1) (a' := 0) (circle i.succ) = Sum.inr (circle i) :=
    fun i => congrArg (Sum.map circle circle) (blocks_symm_natAdd 1 m i (Nat.add_comm _ _))
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) (zero_add _).symm
  · refine Iff.trans ?_ (sideBySide_rel (Cobordism.connected (circles 0) (circles 1) _)
      (dropFirst S) x y).symm
    rcases x with i | i | i
    · exact i.elim0
    · exact Fin.elim0 i
    rcases y with j | j | j
    · exact j.elim0
    · exact Fin.elim0 j
    change S.rel.r (circle i) (circle j) ↔ (sumSetoid _ _).r (side (circle i)) (side (circle j))
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact iff_of_true (S.rel.refl _) trivial
      | succ j =>
        rw [hs]
        exact iff_of_false (h j) id
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [hs]
        exact iff_of_false (fun e => h i (S.rel.symm e)) id
      | succ j =>
        rw [hs, hs]
        exact Iff.rfl
  · refine Eq.trans ?_ (sideBySide_genus (Cobordism.connected (circles 0) (circles 1) _)
      (dropFirst S) x).symm
    rcases x with i | i | i
    · exact i.elim0
    · exact Fin.elim0 i
    change S.genus (circle i) = Sum.elim _ _ (side (circle i))
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [hs]
      rfl

/-- A surface whose first boundary circle is alone on its component is a state of the circle beside
the surface without this circle. -/
theorem eq_genusState_tensorHom {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1)))
    (h : ∀ j : Fin m, ¬S.rel.r (circle 0) (circle j.succ)) :
    homMk (l := 𝟙_ TwoCob) (m := of 1 ⊗ of m) S = (λ_ (𝟙_ TwoCob)).inv ≫
      (genusState (of 1) (S.genus (circle 0)) ⊗ₘ
        homMk (l := 𝟙_ TwoCob) (m := of m) (dropFirst S)) := by
  rw [genusState_eq]
  refine hom_ext ((eq_sideBySide_dropFirst S h).trans ((Cobordism.id_comp _).symm.trans ?_))
  exact congrArg (fun U : Cobordism (circles 0) (circles 0) =>
    U.comp (sideBySide (Cobordism.connected (circles 0) (circles 1) _) (dropFirst S)))
      (ofIso_renumber_refl 0).symm

/-- A component without boundary is a state of the circle that is closed by a disc. -/
theorem eq_closed (S T : Cobordism (circles 0) (circles 0)) (h : ℕ)
    (e : T.closed = h ::ₘ S.closed) :
    homMk (l := 𝟙_ TwoCob) (m := 𝟙_ TwoCob) T =
      (genusState (of 1) h ≫ ε[of 1]) ≫ homMk (l := 𝟙_ TwoCob) (m := 𝟙_ TwoCob) S := by
  have no : ∀ {P : Prop}, Port (circles 0) (circles 0) → P := fun x =>
    x.elim (fun i => i.elim0) fun i => i.elim Fin.elim0 Fin.elim0
  have h0 : (Cobordism.connected (circles 0) (circles 1) h).comp (Cobordism.elementary 0 1) =
      Khovanov.closedSurface h := by
    rw [Khovanov.elementary_eq_connected (Nat.succ_ne_zero _)]
    exact Khovanov.connected_comp_disc h
  have h1 : T = (Khovanov.closedSurface h).comp S := by
    refine Cobordism.ext' (fun x => no x) (fun x => no x) ?_
    have : IsEmpty (Cobordism.Mid (circles 0) (circles 0) (circles 0)) :=
      ⟨fun x => x.elim (fun i => i.elim0) fun i => i.elim Fin.elim0 fun i =>
        i.elim Fin.elim0 Fin.elim0⟩
    change T.closed = {h} + S.closed + _
    rw [Finset.univ_eq_empty, Finset.image_empty, Finset.filter_empty, e, Finset.empty_val,
      Multiset.map_zero, add_zero, Multiset.singleton_add]
  rw [genusState_eq]
  exact hom_ext (h1.trans (congrArg (Cobordism.comp · S) h0.symm))

/-- The circles of `l` numbered circles and two new ones: the new circles come first. -/
def newFirst (l : ℕ) : ((circles l).addLoops 2).Iso (circles (l + 2)) :=
  ⟨fun i => i.elim0, (Equiv.sumComm (Fin l) (Fin 2)).trans (blocks 2 l)⟩

/-- The sphere with two boundary circles beside cylinders. -/
theorem neckOn_transport (l : ℕ) :
    (Cobordism.neckOn (circles l)).transport (.refl _) (newFirst l) =
      sideBySide (Cobordism.connected (circles 0) (circles 2) 0) (Cobordism.id (circles l)) := by
  rw [id_circles]
  let κ : Port (circles 0) (circles 2) ⊕ Port (circles l) (circles l) → Fin 0 ⊕ Fin l ⊕ Fin 2 :=
    Sum.elim (fun _ => Sum.inr (Sum.inr 0)) fun p =>
      Sum.inr (Sum.inl (Cobordism.forkLabel (P := circles l) (Q := circles l) id p))
  have h : ∀ x : Port (circles l) (circles (l + 2)),
      Cobordism.capLabel (circles l) (fun _ => 0)
        ((portEquiv (Smoothing.Iso.refl _) (newFirst l)).symm x) =
      κ (side (a := 0) (b := 2) (a' := l) (b' := l) x) := by
    rintro (i | i | i)
    · exact i.elim0
    · have e : side (a := 0) (b := 2) (a' := l) (b' := l) (ingoingCircle i) =
          Sum.inr (ingoingCircle i) :=
        congrArg (Sum.map ingoingCircle ingoingCircle)
          (blocks_symm_natAdd 0 l i (Nat.zero_add _).symm)
      exact (congrArg κ e).symm
    · have e : ∀ z : Fin 2 ⊕ Fin l, Cobordism.capLabel (circles l) (fun _ => 0)
          (Sum.inr (Sum.inr z.swap)) = κ (Sum.map circle circle z) := by
        rintro (z | z) <;> rfl
      exact e ((blocks 2 l).symm i)
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · refine Iff.trans ?_ (sideBySide_rel (Cobordism.connected (circles 0) (circles 2) 0) _ x y).symm
    refine (iff_of_eq (congrArg₂ Eq (h x) (h y))).trans ?_
    generalize side (a := 0) (b := 2) (a' := l) (b' := l) x = u
    generalize side (a := 0) (b := 2) (a' := l) (b' := l) y = v
    rcases u with u | u <;> rcases v with v | v
    · exact iff_of_true rfl trivial
    · exact iff_of_false (fun e => Sum.inr_ne_inl (Sum.inr_injective e)) id
    · exact iff_of_false (fun e => Sum.inl_ne_inr (Sum.inr_injective e)) id
    · exact (Sum.inr_injective.comp Sum.inl_injective).eq_iff
  · refine Eq.trans ?_ (sideBySide_genus (Cobordism.connected (circles 0) (circles 2) 0) _ x).symm
    have h1 : ∀ u : Port (circles 0) (circles 2) ⊕ Port (circles l) (circles l),
        Sum.elim (Cobordism.connected (circles 0) (circles 2) 0).genus
          (forkCircles id).genus u = 0 := by
      rintro (u | u) <;> rfl
    refine Eq.trans ?_ (h1 _).symm
    rcases x with i | i | i
    · exact i.elim0
    · rfl
    · have e : ∀ z : Fin 2 ⊕ Fin l, (Cobordism.neckOn (circles l)).genus
          (Sum.inr (Sum.inr z.swap)) = 0 := by
        rintro (z | z) <;> rfl
      exact e ((blocks 2 l).symm i)

/-- Joining the first ingoing circle of a surface to a further cylinder turns the circle around. -/
theorem neckOff_transport {l m : ℕ} (S : Cobordism (circles (l + 1)) (circles m)) :
    ((sideBySide (Cobordism.id (circles 1)) S).transport (newFirst l).symm (.refl _)).neckOff =
      turnFirst S := by
  set D := (sideBySide (Cobordism.id (circles 1)) S).transport (newFirst l).symm (.refl _)
  let G : Port ((circles l).addLoops 2) (circles (m + 1)) →
      Port (circles 1) (circles 1) ⊕ Port (circles (l + 1)) (circles m) := fun p =>
    side ((portEquiv (newFirst l).symm (.refl _)).symm p)
  let t : Port (circles 1) (circles 1) ⊕ Port (circles (l + 1)) (circles m) →
      Port (circles (l + 1)) (circles m) := Sum.elim (fun _ => ingoingCircle 0) id
  have h0 : G (Cobordism.newPort (circles l) (circles (m + 1)) 0) = Sum.inl (ingoingCircle 0) := rfl
  have h1 : G (Cobordism.newPort (circles l) (circles (m + 1)) 1) = Sum.inr (ingoingCircle 0) := rfl
  have h2 : ∀ x, t (G (Cobordism.oldPort 2 x)) = turnedPort x := by
    rintro (i | i | i)
    · exact i.elim0
    · have e : (blocks 1 (l + 1)).symm (blocks 2 l (Sum.inr i)) = Sum.inr (Fin.succ i) :=
        blocks_symm_natAdd 1 (l + 1) (Fin.succ i) (Nat.add_right_comm 1 1 _)
      exact congrArg (fun z => t (Sum.map ingoingCircle ingoingCircle z)) e
    · induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        exact congrArg (fun z => t (Sum.map circle circle z))
          (blocks_symm_natAdd 1 m i (Nat.add_comm _ _))
  have hid : ∀ p q, (Cobordism.id (circles 1)).rel.r p q := by decide
  let s := sumSetoid (Cobordism.id (circles 1)).rel S.rel
  have h3 : ∀ p q, D.rel.r p q ↔ s.r (G p) (G q) := fun p q => sideBySide_rel _ _ _ _
  have h4 : ∀ u, s.r (Sum.inl (ingoingCircle 0)) u ∨ s.r (Sum.inr (ingoingCircle 0)) u ↔
      S.rel.r (ingoingCircle 0) (t u) := by
    rintro (u | u)
    · exact iff_of_true (.inl (hid _ _)) (S.rel.refl _)
    · exact iff_of_eq (false_or _)
  have h5 : ∀ u v, s.r u v ∨ (S.rel.r (ingoingCircle 0) (t u) ∧ S.rel.r (ingoingCircle 0) (t v)) ↔
      S.rel.r (t u) (t v) := by
    refine fun u v => ⟨?_, fun h => ?_⟩
    · rintro (h | h)
      · rcases u with u | u <;> rcases v with v | v
        exacts [S.rel.refl _, h.elim, h.elim, h]
      · exact S.rel.trans (S.rel.symm h.1) h.2
    · rcases u with u | u <;> rcases v with v | v
      exacts [.inl (hid _ _), .inr ⟨S.rel.refl _, h⟩, .inr ⟨S.rel.symm h, S.rel.refl _⟩, .inl h]
  have h6 : ∀ p, D.OnNeck p ↔ S.rel.r (ingoingCircle 0) (t (G p)) := fun p =>
    (or_congr (h3 _ _) (h3 _ _)).trans (h4 _)
  have h7 : ∀ p, D.genus p = Sum.elim (Cobordism.id (circles 1)).genus S.genus (G p) :=
    fun p => sideBySide_genus _ _ _
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_
  · refine (or_congr (h3 _ _) (and_congr (h6 _) (h6 _))).trans ((h5 _ _).trans ?_)
    rw [h2, h2]
    rfl
  · have hg : D.neckGenus = S.genus (ingoingCircle 0) := by
      have e : ¬D.rel.r (Cobordism.newPort (circles l) (circles (m + 1)) 0)
        (Cobordism.newPort (circles l) (circles (m + 1)) 1) := fun e => (h3 _ _).1 e
      rw [Cobordism.neckGenus, if_neg e, h7, h7, h0, h1]
      exact zero_add _
    change (if D.OnNeck (Cobordism.oldPort 2 x) then D.neckGenus
      else D.genus (Cobordism.oldPort 2 x)) = S.genus (turnedPort x)
    rw [← h2, hg]
    split_ifs with h
    · exact S.genus_congr _ _ ((h6 _).1 h)
    · rw [h6] at h
      rw [h7]
      generalize G (Cobordism.oldPort 2 x) = u at h ⊢
      rcases u with u | u
      · exact absurd (S.rel.refl _) h
      · rfl
  · have h : D.OnNeck (Cobordism.oldPort 2 (circle 0)) := (h6 _).2 (S.rel.refl _)
    change 0 + S.closed + _ = S.closed
    rw [if_neg fun e => e _ h, zero_add, add_zero]

/-- The surface with its first ingoing circle turned around, as a composite. -/
theorem turnFirst_eq {l m : ℕ} (S : Cobordism (circles (l + 1)) (circles m)) :
    turnFirst S =
      (sideBySide (Cobordism.connected (circles 0) (circles 2) 0) (Cobordism.id (circles l))).comp
        (sideBySide (a := 1) (a' := l + 1) (Cobordism.id (circles 1)) S) := by
  rw [← neckOn_transport, ← neckOff_transport, ← Cobordism.neckOn_comp]
  have h := Cobordism.transport_comp (.refl _) (newFirst l) (.refl _) (Cobordism.neckOn (circles l))
    ((sideBySide (Cobordism.id (circles 1)) S).transport (newFirst l).symm (.refl _))
  rw [Cobordism.transport_refl, Cobordism.transport_transport, Smoothing.Iso.symm_trans,
    Smoothing.Iso.trans_refl, Cobordism.transport_refl] at h
  exact h

/-- The surface with its first ingoing circle turned around, in terms of the structure maps of the
circle. -/
theorem homMk_turnFirst {l m : ℕ} (S : Cobordism (circles (l + 1)) (circles m)) :
    homMk (l := of l) (m := of 1 ⊗ of m) (turnFirst S) =
      (λ_ (of l)).inv ≫ (η[of 1] ≫ Δ[of 1]) ▷ of l ≫ (α_ (of 1) (of 1) (of l)).hom ≫
        of 1 ◁ homMk (l := of 1 ⊗ of l) (m := of m) S := by
  have e1 : (Cobordism.elementary 1 0).comp (Cobordism.elementary 2 1) =
      Cobordism.connected (circles 0) (circles 2) 0 := by
    rw [Khovanov.elementary_eq_connected (Nat.succ_ne_zero _),
      Khovanov.elementary_eq_connected (Nat.succ_ne_zero _)]
    exact connected_comp_connected 0 0 2 0 0 (circle 0)
  have e2 : Cobordism.ofIso (renumber (Equiv.refl (Fin l)).symm) = Cobordism.id (circles l) :=
    ofIso_renumber_refl l
  have e3 : Cobordism.ofIso (renumber (finCongr (Nat.add_assoc l 1 1).symm)) =
      Cobordism.id (circles (l + 2)) :=
    IsProduct.eq ⟨_, rfl⟩ (isProduct_id (l + 2))
  have h : turnFirst S = (Cobordism.ofIso (renumber (Equiv.refl (Fin l)).symm)).comp
      ((sideBySide ((Cobordism.elementary 1 0).comp (Cobordism.elementary 2 1))
        (Cobordism.id (circles l))).comp
          ((Cobordism.ofIso (renumber (finCongr (Nat.add_assoc l 1 1).symm))).comp
            (sideBySide (Cobordism.id (circles 1)) S))) := by
    rw [e1, e2]
    refine (turnFirst_eq S).trans ((Cobordism.id_comp _).symm.trans ?_)
    exact congrArg (Cobordism.comp _) (congrArg (Cobordism.comp _)
      ((Cobordism.id_comp _).symm.trans (congrArg (Cobordism.comp · _) e3.symm)))
  exact hom_ext h

/-- A surface pairs its first ingoing circle with the outgoing circle that turning around gives. -/
theorem homMk_eq_pairing {l m : ℕ} (S : Cobordism (circles (l + 1)) (circles m)) :
    homMk (l := of 1 ⊗ of l) (m := of m) S =
      of 1 ◁ homMk (l := of l) (m := of 1 ⊗ of m) (turnFirst S) ≫
        (α_ (of 1) (of 1) (of m)).inv ≫ (μ[of 1] ≫ ε[of 1]) ▷ of m ≫ (λ_ (of m)).hom := by
  let := Published.TensorCategory.frobeniusExactPairing (of 1)
  rw [homMk_turnFirst]
  exact ((tensorLeftHomEquiv (of l) (of 1) (of 1) (of m)).symm_apply_apply _).symm

end TwoCob

end Published3.Frobenius

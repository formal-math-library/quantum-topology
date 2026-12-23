/-
Homotopy equivalences of complexes of tangles that keep crossings and points.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotShift
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.WordSpots

/-!
# Equivalences that keep spots

Two complexes with a family of spots each are equivalent if chain maps in both directions, inverse
to each other up to homotopy, keep these spots.  Equivalent complexes may be shifted and stacked,
and points of the boundary are always kept.

## Main definitions

* `FoamCat.SpotEquiv`: such equivalences, up to homotopy or strict.

## Main results

* `FoamCat.SpotEquiv.symm`, `FoamCat.SpotEquiv.trans`, `FoamCat.SpotEquiv.shift`,
  `FoamCat.SpotEquiv.stack`, `FoamCat.SpotEquiv.extend`.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b b' b'' c : ℕ}

/-- Chain maps with one class, and equal ones in the strict case. -/
def SameClass (strict : Prop) {K L : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ} (f g : K ⟶ L) :
    Prop :=
  toHtpy.map f = toHtpy.map g ∧ (strict → f = g)

namespace SameClass

variable {strict : Prop} {K L M : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ} {f g h : K ⟶ L}

theorem of_eq (h : f = g) : SameClass strict f g := ⟨h ▸ rfl, fun _ => h⟩

theorem trans (hf : SameClass strict f g) (hg : SameClass strict g h) : SameClass strict f h :=
  ⟨hf.1.trans hg.1, fun s => (hf.2 s).trans (hg.2 s)⟩

theorem comp {f' g' : L ⟶ M} (h : SameClass strict f g) (h' : SameClass strict f' g') :
    SameClass strict (f ≫ f') (g ≫ g') :=
  ⟨by rw [Functor.map_comp, Functor.map_comp, h.1, h'.1], fun s => by rw [h.2 s, h'.2 s]⟩

theorem stack {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)} {f g : X.1 ⟶ X'.1}
    {f' g' : Y.1 ⟶ Y'.1} (h : SameClass strict f g) (h' : SameClass strict f' g') :
    SameClass strict (stackHom f f') (stackHom g g') :=
  ⟨map_stackHom_congr h.1 h'.1, fun s => by rw [h.2 s, h'.2 s]⟩

theorem shift {X Y : TangleKom k n} {f g : X.1 ⟶ Y.1} (h : SameClass strict f g) (r q : ℤ) :
    SameClass strict (shiftHom f r q) (shiftHom g r q) :=
  ⟨map_shiftHom_congr (HomotopyCategory.homotopyOfEq _ _ h.1) r q, fun s => by rw [h.2 s]⟩

end SameClass

/-- The chain maps `f` and `g` are inverse to each other, up to homotopy or in the strict case, and
keep two families of spots. -/
structure AreKeptInverses (strict : Prop) {ι : Type} {X Y : TangleKom k n} (f : X.1 ⟶ Y.1)
    (g : Y.1 ⟶ X.1) (S : ι → Spot X) (S' : ι → Spot Y) : Prop where
  hom_inv : SameClass strict (f ≫ g) (𝟙 _)
  inv_hom : SameClass strict (g ≫ f) (𝟙 _)
  keeps : ∀ i, Keeps f (S i) (S' i)
  keeps_inv : ∀ i, Keeps g (S' i) (S i)

namespace AreKeptInverses

variable {strict : Prop} {ι : Type} {X Y Z : TangleKom k n} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ X.1}
  {f' : Y.1 ⟶ Z.1} {g' : Z.1 ⟶ Y.1} {S : ι → Spot X} {S' : ι → Spot Y} {S'' : ι → Spot Z}

theorem of_iso (e : X.1 ≅ Y.1) (h : ∀ i, Keeps e.hom (S i) (S' i)) :
    AreKeptInverses strict e.hom e.inv S S' :=
  ⟨.of_eq e.hom_inv_id, .of_eq e.inv_hom_id, h, fun i => (h i).inv⟩

theorem symm (h : AreKeptInverses strict f g S S') : AreKeptInverses strict g f S' S :=
  ⟨h.inv_hom, h.hom_inv, h.keeps_inv, h.keeps⟩

theorem cancel (h : SameClass strict (f ≫ g) (𝟙 _)) (h' : SameClass strict (f' ≫ g') (𝟙 _)) :
    SameClass strict ((f ≫ f') ≫ g' ≫ g) (𝟙 _) := by
  have e := (SameClass.of_eq (strict := strict) (Eq.refl f)).comp
    (h'.comp (SameClass.of_eq (Eq.refl g)))
  rw [Category.id_comp, Category.assoc, ← Category.assoc] at e
  exact e.trans h

theorem trans (h : AreKeptInverses strict f g S S') (h' : AreKeptInverses strict f' g' S' S'') :
    AreKeptInverses strict (f ≫ f') (g' ≫ g) S S'' :=
  ⟨cancel h.hom_inv h'.hom_inv, cancel h'.inv_hom h.inv_hom,
    fun i => (h.keeps i).comp (h'.keeps i), fun i => (h'.keeps_inv i).comp (h.keeps_inv i)⟩

end AreKeptInverses

/-- **Equivalences that keep spots**: two complexes with equally many points on top are homotopy
equivalent, in the strict case isomorphic, and the maps in both directions keep two families of
spots. -/
def SpotEquiv (strict : Prop) {ι : Type} {X : TangleKom k (n + b)} {X' : TangleKom k (n + b')}
    (S : ι → Spot X) (S' : ι → Spot X') : Prop :=
  ∃ (h : b' = b) (f : X.1 ⟶ (castTop h X').1) (g : (castTop h X').1 ⟶ X.1),
    AreKeptInverses strict f g S fun i => (S' i).castTop h

namespace SpotEquiv

variable {strict : Prop} {ι κ : Type} {X : TangleKom k (n + b)} {X' : TangleKom k (n + b')}
  {X'' : TangleKom k (n + b'')} {S : ι → Spot X} {S' : ι → Spot X'} {S'' : ι → Spot X''}

theorem iff {X X' : TangleKom k (n + b)} {S : ι → Spot X} {S' : ι → Spot X'} :
    SpotEquiv strict S S' ↔
      ∃ (f : X.1 ⟶ X'.1) (g : X'.1 ⟶ X.1), AreKeptInverses strict f g S S' := by
  have e : (fun i => (S' i).castTop rfl) = S' := funext fun i => Spot.castTop_rfl _
  constructor
  · rintro ⟨_, f, g, h⟩
    exact ⟨f, g, e ▸ h⟩
  · rintro ⟨f, g, h⟩
    exact ⟨rfl, f, g, e.symm ▸ h⟩

theorem of_iso {X X' : TangleKom k (n + b)} {S : ι → Spot X} {S' : ι → Spot X'} (e : X.1 ≅ X'.1)
    (h : ∀ i, Keeps e.hom (S i) (S' i)) : SpotEquiv strict S S' :=
  iff.2 ⟨_, _, .of_iso e h⟩

theorem refl (S : ι → Spot X) : SpotEquiv strict S S := of_iso (Iso.refl _) fun _ => Keeps.id _

theorem symm (h : SpotEquiv strict S S') : SpotEquiv strict S' S := by
  obtain rfl := h.choose
  obtain ⟨f, g, h⟩ := iff.1 h
  exact iff.2 ⟨g, f, h.symm⟩

theorem trans (h : SpotEquiv strict S S') (h' : SpotEquiv strict S' S'') :
    SpotEquiv strict S S'' := by
  obtain rfl := h.choose
  obtain rfl := h'.choose
  obtain ⟨f, g, h⟩ := iff.1 h
  obtain ⟨f', g', h'⟩ := iff.1 h'
  exact iff.2 ⟨_, _, h.trans h'⟩

/-- Shifted complexes. -/
theorem shift (h : SpotEquiv strict S S') (r q : ℤ) :
    SpotEquiv strict (fun i => (S i).shift r q) fun i => (S' i).shift r q := by
  obtain rfl := h.choose
  obtain ⟨f, g, h⟩ := iff.1 h
  refine iff.2 ⟨shiftHom f r q, shiftHom g r q, ?_, ?_, fun i => (h.keeps i).shiftHom r q,
    fun i => (h.keeps_inv i).shiftHom r q⟩
  · rw [← shiftHom_comp, ← shiftHom_id]
    exact h.hom_inv.shift r q
  · rw [← shiftHom_comp, ← shiftHom_id]
    exact h.inv_hom.shift r q

/-- Equivalent complexes stacked, the upper ones with other numbers of points on top. -/
theorem stack {Z : TangleKom k (b + c)} {Z' : TangleKom k (b + b')} {Y Y' : TangleKom k (a + b)}
    {S : ι → Spot Z} {S' : ι → Spot Z'} {T : κ → Spot Y} {T' : κ → Spot Y'}
    (h : SpotEquiv strict S S') (h' : SpotEquiv strict T T') :
    SpotEquiv strict (Sum.elim (fun i => (S i).upper Y) fun j => Spot.lower Z (T j))
      (Sum.elim (fun i => (S' i).upper Y') fun j => Spot.lower Z' (T' j)) := by
  obtain rfl := h.choose
  obtain ⟨f, g, h⟩ := iff.1 h
  obtain ⟨f', g', h'⟩ := iff.1 h'
  refine iff.2 ⟨stackHom f f', stackHom g g', ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [stackHom_comp, ← stackHom_id]
    exact h.hom_inv.stack h'.hom_inv
  · rw [stackHom_comp, ← stackHom_id]
    exact h.inv_hom.stack h'.inv_hom
  · exact match i with
    | .inl i => (h.keeps i).upper _
    | .inr j => (h'.keeps j).lower _
  · exact match i with
    | .inl i => (h.keeps_inv i).upper _
    | .inr j => (h'.keeps_inv j).lower _

/-- One of many complexes on top of equivalent ones. -/
theorem stack_family {p : ℕ → ℕ} (P : ∀ b, TangleKom k (b + p b)) (T : ∀ b, κ → Spot (P b))
    (h : SpotEquiv strict S S') :
    SpotEquiv strict (Sum.elim (fun j => (T b j).upper X) fun i => Spot.lower (P b) (S i))
      (Sum.elim (fun j => (T b' j).upper X') fun i => Spot.lower (P b') (S' i)) := by
  obtain rfl := h.choose
  exact (refl (T b')).stack h

end SpotEquiv

/-- The dot at a place on top of a complex. -/
def topRimDot (X : TangleKom k (n + b)) (y : ℕ) : SpotDot X :=
  if h : y < b then rimDot X (boundaryEquiv n b (.inr ⟨y, h⟩)) else noDot X

theorem keeps_topRimDot {X X' : TangleKom k (n + b)} (f : X.1 ⟶ X'.1) (y : ℕ) :
    Keeps f (.inr (topRimDot X y)) (.inr (topRimDot X' y)) := by
  change CarriesDot f (topRimDot X y) (topRimDot X' y)
  unfold topRimDot
  split_ifs with h
  · exact carriesDot_rimDot f _
  · exact carriesDot_noDot f

/-- The two spots are dots at the same place below or on top of their complexes, or states given by
the degree. -/
inductive IsRimPair (X : TangleKom k (n + b)) (X' : TangleKom k (n + b')) : Spot X → Spot X' → Prop
  | bottom (y : ℕ) : IsRimPair X X' (.inr (bottomDot X y)) (.inr (bottomDot X' y))
  | top (y : ℕ) : IsRimPair X X' (.inr (topRimDot X y)) (.inr (topRimDot X' y))
  | state (v : ℤ → Bool) : IsRimPair X X' (.inl fun i _ => v i) (.inl fun i _ => v i)

/-- More spots that are kept: some of the old ones, and points of the boundary. -/
theorem SpotEquiv.extend {strict : Prop} {ι κ : Type} {X : TangleKom k (n + b)}
    {X' : TangleKom k (n + b')} {S : ι → Spot X} {S' : ι → Spot X'} (h : SpotEquiv strict S S')
    {T : κ → Spot X} {T' : κ → Spot X'}
    (r : ∀ j, (∃ i, S i = T j ∧ S' i = T' j) ∨ IsRimPair X X' (T j) (T' j)) :
    SpotEquiv strict T T' := by
  obtain rfl := h.choose
  obtain ⟨f, g, h⟩ := iff.1 h
  refine iff.2 ⟨f, g, h.1, h.2, fun j => ?_, fun j => ?_⟩
  · obtain ⟨i, hi, hi'⟩ | hj := r j
    · exact hi ▸ hi' ▸ h.keeps i
    · generalize T j = s, T' j = s' at hj
      cases hj with
      | bottom y => exact keeps_bottomDot rfl f y
      | top y => exact keeps_topRimDot f y
      | state v => exact fun _ _ _ _ => rfl
  · obtain ⟨i, hi, hi'⟩ | hj := r j
    · exact hi ▸ hi' ▸ h.keeps_inv i
    · generalize T j = s, T' j = s' at hj
      cases hj with
      | bottom y => exact keeps_bottomDot rfl g y
      | top y => exact keeps_topRimDot g y
      | state v => exact fun _ _ _ _ => rfl

end FoamCat

end

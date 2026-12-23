/-
Homotopy coherent diagrams supported on the two ends of a morphism.
-/
import Canon.Lemmas.HomotopyCoherent.Basic
import Canon.Lemmas.HomotopyCoherent.HocolimMap
import Canon.Lemmas.HomotopyCoherent.Restrict

/-!
# Diagrams supported on the two ends of a morphism

Let `C` be a category with at most one morphism between two objects and no two different
objects with morphisms in both directions, and let `f : v ⟶ w` be a morphism between two
different objects such that no third object lies between `v` and `w`. A homotopy coherent
diagram `D` on `C` whose spaces away from `v` and `w` have one point is *strict*: the map of
every sequence of composable morphisms only depends on the two ends of the sequence, because
a sequence between `v` and `w` is the morphism `f` and identities.

Suppose that the map `e` of `f` is a homotopy equivalence in the following strong sense: there
are a pointed map `g` in the other direction and pointed homotopies `L` from the identity to
`g ∘ e` and `G₀` from the identity to `e ∘ g` with `e ∘ L_u = G₀_u ∘ e` at every time `u`. Let
`K` be a diagram on `C` with the space of `D` at `w` at every object and identity maps, and let
`P` be its restriction to the two objects `v` and `w`. Then `(e, id)` is a strict map from `D`
to `P`, `(g, e ∘ g)` is a strict map from `P` to `D`, and `(L, G₀)` is a homotopy through strict
maps from the identity of `D` to the composite of the two.

## Main definitions

* `HomotopyCoherentDiagram.arrowMap D x y`: the map of the diagram along a morphism from `x`
  to `y`, or the constant map if there is none.

## Main results

* `HomotopyCoherentDiagram.map_eq_of_forall_noIdentity`: a diagram whose maps on the sequences
  of non-identity morphisms only depend on the ends of the sequence is strict.
* `HomotopyCoherentDiagram.map_eq_arrowMap`: a diagram supported on the two ends of a morphism
  is strict.
* `HomotopyCoherentDiagram.exists_strictMap_pair`: the two strict maps and the homotopy.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {base : ∀ c, X c}

/-- A homotopy coherent diagram whose maps on the sequences of non-identity morphisms are
given by maps `val x y` that only depend on the two ends of the sequence has these maps on all
sequences. -/
theorem map_eq_of_forall_noIdentity (D : HomotopyCoherentDiagram X base)
    (val : ∀ x y : C, X x → X y)
    (h : ∀ {x y : C} (p : Quiver.Path x y), Burnside.NoIdentity p →
      ∀ (t : Fin (p.length - 1) → unitInterval) (a : X x), D.map p (t, a) = val x y a)
    {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X x) :
    D.map p (t, a) = val x y a := by
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y), p.length = n →
      ∀ (t : Fin (p.length - 1) → unitInterval) (a : X x), D.map p (t, a) = val x y a from
    key _ p rfl t a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p hn t a
    by_cases hp : Burnside.NoIdentity p
    · exact h p hp t a
    · obtain ⟨c, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      have hlen : (p₁.comp ((𝟙 c : c ⟶ c).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      by_cases h1 : p₁.length = 0
      · obtain rfl := Quiver.Path.eq_of_length_zero p₁ h1
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p₁ h1
        rw [Quiver.Path.nil_comp, D.map_id_first]
        exact ih q₁.length (by omega) q₁ rfl _ a
      · by_cases h2 : q₁.length = 0
        · obtain rfl := Quiver.Path.eq_of_length_zero q₁ h2
          obtain rfl := Quiver.Path.eq_nil_of_length_zero q₁ h2
          exact (D.map_id_last p₁ t' a).trans (ih p₁.length (by omega) p₁ rfl _ a)
        · rw [D.map_id_middle p₁ q₁ t' a h1 h2]
          exact ih (p₁.comp q₁).length (by rw [Quiver.Path.length_comp]; omega) (p₁.comp q₁)
            rfl _ a

section ArrowMap

variable (D : HomotopyCoherentDiagram X base)

/-- The sequence that consists of one identity has the identity map. -/
theorem map_id_toPath (x : C)
    (t : Fin ((𝟙 x : x ⟶ x).toPath.length - 1) → unitInterval) (a : X x) :
    D.map (𝟙 x : x ⟶ x).toPath (t, a) = a := by
  have ht : t = fun j : Fin ((𝟙 x : x ⟶ x).toPath.length - 1) =>
      (fun _ : ℕ => (0 : unitInterval)) j.val := funext fun j => j.elim0
  rw [ht]
  exact (D.map_id_last (Quiver.Path.nil : Quiver.Path x x) (fun _ => 0) a).trans
    (D.map_nil x _ a)

open Classical in
/-- The map of the diagram `D` along a morphism from `x` to `y`, if there is one, and the
constant map to the base point otherwise. -/
noncomputable def arrowMap (x y : C) (a : X x) : X y :=
  if h : Nonempty (x ⟶ y) then D.map h.some.toPath (fun _ => 0, a) else base y

/-- Where there is at most one morphism from `x` to `y`, the map along a morphism is the map of
the diagram on that morphism. -/
theorem arrowMap_of_hom [Quiver.IsThin C] {x y : C} (k : x ⟶ y) (a : X x) :
    D.arrowMap x y a = D.map k.toPath (fun _ => 0, a) := by
  have hk : (⟨k⟩ : Nonempty (x ⟶ y)).some = k := Subsingleton.elim _ _
  rw [arrowMap, dif_pos ⟨k⟩, hk]

/-- The maps along morphisms keep the base points. -/
theorem arrowMap_base (x y : C) : D.arrowMap x y (base x) = base y := by
  unfold arrowMap
  split_ifs with h
  · exact D.map_base _ _
  · rfl

/-- The map along a morphism from an object to itself is the identity. -/
theorem arrowMap_self [Quiver.IsThin C] (x : C) (a : X x) : D.arrowMap x x a = a :=
  (D.arrowMap_of_hom (𝟙 x) a).trans (D.map_id_toPath x _ a)

/-- The maps along morphisms are continuous. -/
theorem continuous_arrowMap (x y : C) : Continuous (D.arrowMap x y) := by
  by_cases h : Nonempty (x ⟶ y)
  · have he : D.arrowMap x y = fun a => D.map h.some.toPath (fun _ => 0, a) :=
      funext fun a => dif_pos h
    rw [he]
    exact (D.map _).continuous.comp (continuous_const.prodMk continuous_id)
  · have he : D.arrowMap x y = fun _ => base y := funext fun a => dif_neg h
    rw [he]
    exact continuous_const

end ArrowMap

section PairHomotopy

variable {ι : Type u} {Y : ι → Type w} [∀ c, TopologicalSpace (Y c)] {v w : ι}
  (G₀ : C(unitInterval × Y w, Y w)) (L : C(unitInterval × Y v, Y v))

open Classical in
/-- The family of homotopies that is `L` at the index `v`, `G₀` at the index `w` and constant
at the other indices. -/
noncomputable def pairHomotopy (c : ι) : C(unitInterval × Y c, Y c) :=
  if h : c = v then h ▸ L else if h' : c = w then h' ▸ G₀ else ContinuousMap.snd

/-- The family of homotopies at the index `v`. -/
theorem pairHomotopy_left : pairHomotopy G₀ L v = L :=
  dif_pos rfl

/-- The family of homotopies at the index `w`. -/
theorem pairHomotopy_right (hvw : v ≠ w) : pairHomotopy G₀ L w = G₀ := by
  rw [pairHomotopy, dif_neg (Ne.symm hvw), dif_pos rfl]

/-- The family of homotopies at an index other than `v` and `w`. -/
theorem pairHomotopy_of_ne {c : ι} (h : c ≠ v) (h' : c ≠ w) :
    pairHomotopy G₀ L c = ContinuousMap.snd := by
  rw [pairHomotopy, dif_neg h, dif_neg h']

end PairHomotopy

section TwoObjects

variable [Quiver.IsThin C] (hC : ∀ ⦃x y : C⦄, (x ⟶ y) → (y ⟶ x) → x = y)
  (D : HomotopyCoherentDiagram X base) {v w : C} (f : v ⟶ w) (hvw : v ≠ w)
  (hS : IsConvex ({v, w} : Set C)) (hX : ∀ z, z ≠ v → z ≠ w → Subsingleton (X z))

include hC hS in
/-- A sequence of non-identity morphisms between two of the objects `v` and `w` has at most one
morphism. -/
theorem length_le_one_of_noIdentity_pair {x y : C} (hx : x ∈ ({v, w} : Set C))
    (hy : y ∈ ({v, w} : Set C)) (p : Quiver.Path x y) (hp : Burnside.NoIdentity p) :
    p.length ≤ 1 := by
  cases p with
  | nil => exact Nat.zero_le 1
  | @cons z _ p' e =>
    rw [Burnside.noIdentity_cons] at hp
    have hz : z ∈ ({v, w} : Set C) := hS ⟨composePath p'⟩ ⟨e⟩ hx hy
    cases p' with
    | nil => exact le_refl 1
    | @cons z' _ p'' e' =>
      exfalso
      rw [Burnside.noIdentity_cons] at hp
      have hz' : z' ∈ ({v, w} : Set C) := hS ⟨composePath p''⟩ ⟨e'⟩ hx hz
      have h1 : z' ≠ z := fun h => by
        subst h
        exact hp.1.2 rfl (Subsingleton.elim _ _)
      have h2 : z ≠ y := fun h => by
        subst h
        exact hp.2 rfl (Subsingleton.elim _ _)
      have h3 : z' = y := by
        rcases hz' with h | h <;> rcases hz with h' | h' <;> rcases hy with h'' | h''
        · exact absurd (h.trans h'.symm) h1
        · exact absurd (h.trans h'.symm) h1
        · exact h.trans h''.symm
        · exact absurd (h'.trans h''.symm) h2
        · exact absurd (h'.trans h''.symm) h2
        · exact h.trans h''.symm
        · exact absurd (h.trans h'.symm) h1
        · exact absurd (h.trans h'.symm) h1
      subst h3
      exact h1 (hC e' e)

include hC hS hX in
/-- **A diagram supported on the two ends of a morphism is strict**: the map of every sequence
of composable morphisms from `x` to `y` is the map along a morphism from `x` to `y`, at all
parameters. -/
theorem map_eq_arrowMap {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
    (a : X x) : D.map p (t, a) = D.arrowMap x y a := by
  refine map_eq_of_forall_noIdentity D (fun x y => D.arrowMap x y) (fun {x y} p hp t a => ?_)
    p t a
  by_cases hy : y ∈ ({v, w} : Set C)
  · by_cases hx : x ∈ ({v, w} : Set C)
    · have hlen := length_le_one_of_noIdentity_pair hC hS hx hy p hp
      cases p with
      | nil => exact (D.map_nil x t a).trans (D.arrowMap_self x a).symm
      | @cons z _ p' e =>
        cases p' with
        | nil =>
          rw [D.arrowMap_of_hom e a]
          exact congrArg (fun s => D.map e.toPath (s, a)) (funext fun j => j.elim0)
        | cons p'' e' =>
          rw [Quiver.Path.length_cons, Quiver.Path.length_cons] at hlen
          omega
    · have hsub : Subsingleton (X x) :=
        hX x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
      rw [Subsingleton.elim a (base x), D.map_base, D.arrowMap_base]
  · have hsub : Subsingleton (X y) := hX y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))
    exact Subsingleton.elim _ _

include hC hS hX in
/-- The maps along two composable morphisms compose to the map along the composite. -/
theorem arrowMap_arrowMap {x y z : C} (k₁ : x ⟶ y) (k₂ : y ⟶ z) (a : X x) :
    D.arrowMap y z (D.arrowMap x y a) = D.arrowMap x z a := by
  rw [D.arrowMap_of_hom k₁, D.arrowMap_of_hom k₂]
  exact (D.map_zero k₁.toPath k₂.toPath (fun _ => 0) a rfl).symm.trans
    (map_eq_arrowMap hC D hS hX (k₁.toPath.comp k₂.toPath) _ a)

variable (g : C(X w, X v)) (hg : g (base w) = base v)
  (G₀ : C(unitInterval × X w, X w)) (L : C(unitInterval × X v, X v))
  (K : HomotopyCoherentDiagram (fun _ : C => X w) (fun _ => base w))
  (hK : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X w),
    K.map p (t, a) = a)

include hC f hX hK in
/-- The strict map from a diagram `D` supported on the two ends of a morphism `f : v ⟶ w` to
the restriction to `v` and `w` of a diagram `K` of identity maps of the space of `D` at `w`:
the map of `f` at `v` and the identity at `w`. -/
theorem exists_strictMap_toPair :
    ∃ α : StrictMap D (K.restrict {v, w} hS), ∀ c a, (α.toFun c a).1 = D.arrowMap c w a := by
  have hval : ∀ c (a : X c), c ∈ ({v, w} : Set C) ∨ D.arrowMap c w a = base w := fun c a => by
    by_cases hc : c ∈ ({v, w} : Set C)
    · exact Or.inl hc
    · have hsub : Subsingleton (X c) := hX c (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))
      rw [Subsingleton.elim a (base c), D.arrowMap_base]
      exact Or.inr rfl
  refine ⟨⟨fun c => ⟨fun a => ⟨D.arrowMap c w a, hval c a⟩,
    (D.continuous_arrowMap c w).subtype_mk _⟩, fun c => Subtype.ext (D.arrowMap_base c w),
    fun {x y} p t a => Subtype.ext ?_⟩, fun c a => rfl⟩
  by_cases hxy : x ∈ ({v, w} : Set C) ∧ y ∈ ({v, w} : Set C)
  · obtain ⟨k₂⟩ : Nonempty (y ⟶ w) := by
      rcases hxy.2 with h | h
      · exact ⟨eqToHom h ≫ f⟩
      · exact ⟨eqToHom h⟩
    refine (restrictMap_of_mem K p hxy.1 hxy.2 t _).trans ((hK p t _).trans ?_)
    change D.arrowMap x w a = D.arrowMap y w (D.map p (t, a))
    rw [map_eq_arrowMap hC D hS hX p t a,
      arrowMap_arrowMap hC D hS hX (composePath p) k₂ a]
  · refine (congrArg Subtype.val (restrictMap_of_not K p hxy t _)).trans ?_
    change base w = D.arrowMap y w (D.map p (t, a))
    by_cases hy : y ∈ ({v, w} : Set C)
    · have hx : x ∉ ({v, w} : Set C) := fun hx => hxy ⟨hx, hy⟩
      have hsub : Subsingleton (X x) := hX x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
      rw [Subsingleton.elim a (base x), D.map_base, D.arrowMap_base]
    · have hsub : Subsingleton (X y) := hX y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))
      rw [Subsingleton.elim (D.map p (t, a)) (base y), D.arrowMap_base]

include hC f hX hK hg in
/-- The strict map to a diagram `D` supported on the two ends of a morphism `f : v ⟶ w` from
the restriction to `v` and `w` of a diagram `K` of identity maps of the space of `D` at `w`,
given by a pointed map `g` from the space at `w` to the space at `v`: the map `g` at `v`, and
`g` followed by the map of `f` at `w`. -/
theorem exists_strictMap_ofPair :
    ∃ β : StrictMap (K.restrict {v, w} hS) D, ∀ c b, β.toFun c b = D.arrowMap v c (g b.1) := by
  refine ⟨⟨fun c => ⟨fun b => D.arrowMap v c (g b.1),
    (D.continuous_arrowMap v c).comp (g.continuous.comp continuous_subtype_val)⟩,
    fun c => ?_, fun {x y} p t b => ?_⟩, fun c b => rfl⟩
  · change D.arrowMap v c (g (base w)) = base c
    rw [hg, D.arrowMap_base]
  · change D.map p (t, D.arrowMap v x (g b.1)) =
      D.arrowMap v y (g ((K.restrict {v, w} hS).map p (t, b)).1)
    rw [map_eq_arrowMap hC D hS hX p t _]
    by_cases hy : y ∈ ({v, w} : Set C)
    · by_cases hx : x ∈ ({v, w} : Set C)
      · obtain ⟨k₁⟩ : Nonempty (v ⟶ x) := by
          rcases hx with h | h
          · exact ⟨eqToHom h.symm⟩
          · exact ⟨f ≫ eqToHom h.symm⟩
        rw [arrowMap_arrowMap hC D hS hX k₁ (composePath p)]
        exact congrArg (fun b' => D.arrowMap v y (g b'))
          (((restrictMap_of_mem K p hx hy t b).trans (hK p t _)).symm)
      · have hb : b.1 = base w := b.2.resolve_left hx
        have hb' : ((K.restrict {v, w} hS).map p (t, b)).1 = base w :=
          congrArg Subtype.val (restrictMap_of_not K p (fun h => hx h.1) t b)
        rw [hb, hb', hg, D.arrowMap_base, D.arrowMap_base, D.arrowMap_base]
    · have hsub : Subsingleton (X y) := hX y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))
      exact Subsingleton.elim _ _

include hC f hvw hX hK hg in
/-- **The retraction of a diagram supported on the two ends of a morphism.** Let `D` be a
diagram supported on the two ends of `f : v ⟶ w`, let `e` be the map of `f`, let `g` be a
pointed map from the space at `w` to the space at `v`, and let `L` and `G₀` be pointed
homotopies from the identities of the spaces at `v` and at `w` to `g ∘ e` and to `e ∘ g` that
commute with `e` at every time. Let `P` be the restriction to `v` and `w` of a diagram of
identity maps of the space of `D` at `w`. Then there are strict maps `α` from `D` to `P` and
`β` from `P` to `D` and a homotopy through strict maps of `D`, fixing the base points, from the
identity to `β ∘ α`. -/
theorem exists_strictMap_pair (hG0 : ∀ y, G₀ (0, y) = y) (hL0 : ∀ a, L (0, a) = a)
    (hG1 : ∀ y, G₀ (1, y) = D.map f.toPath (fun _ => 0, g y))
    (hL1 : ∀ a, L (1, a) = g (D.map f.toPath (fun _ => 0, a)))
    (hGpt : ∀ u, G₀ (u, base w) = base w) (hLpt : ∀ u, L (u, base v) = base v)
    (hcomm : ∀ u a,
      D.map f.toPath (fun _ => 0, L (u, a)) = G₀ (u, D.map f.toPath (fun _ => 0, a))) :
    ∃ (α : StrictMap D (K.restrict {v, w} hS)) (β : StrictMap (K.restrict {v, w} hS) D)
      (φ : ∀ c, C(unitInterval × X c, X c)), (∀ c a, φ c (0, a) = a) ∧
      (∀ c a, φ c (1, a) = β.toFun c (α.toFun c a)) ∧ (∀ c u, φ c (u, base c) = base c) ∧
      ∀ (u : unitInterval) {x y : C} (p : Quiver.Path x y)
        (t : Fin (p.length - 1) → unitInterval) (a : X x),
        D.map p (t, φ x (u, a)) = φ y (u, D.map p (t, a)) := by
  obtain ⟨α, hα⟩ := exists_strictMap_toPair hC D f hS hX K hK
  obtain ⟨β, hβ⟩ := exists_strictMap_ofPair hC D f hS hX g hg K hK
  have hsub : ∀ c, c ≠ v → c ≠ w → ∀ a b : X c, a = b := fun c h h' a b =>
    (hX c h h').elim a b
  have hsnd : ∀ c, c ≠ v → c ≠ w → pairHomotopy G₀ L c = ContinuousMap.snd := fun c h h' =>
    pairHomotopy_of_ne G₀ L h h'
  have hpt : ∀ c u, pairHomotopy G₀ L c (u, base c) = base c := fun c u => by
    by_cases h : c = v
    · subst h
      rw [pairHomotopy_left]
      exact hLpt u
    · by_cases h' : c = w
      · subst h'
        rw [pairHomotopy_right G₀ L hvw]
        exact hGpt u
      · rw [hsnd c h h']
        rfl
  refine ⟨α, β, pairHomotopy G₀ L, fun c a => ?_, fun c a => ?_, hpt, fun u x y p t a => ?_⟩
  · by_cases h : c = v
    · subst h
      rw [pairHomotopy_left]
      exact hL0 a
    · by_cases h' : c = w
      · subst h'
        rw [pairHomotopy_right G₀ L hvw]
        exact hG0 a
      · rw [hsnd c h h']
        rfl
  · rw [hβ, hα]
    by_cases h : c = v
    · subst h
      rw [pairHomotopy_left, hL1, D.arrowMap_self, D.arrowMap_of_hom f]
    · by_cases h' : c = w
      · subst h'
        rw [pairHomotopy_right G₀ L hvw, hG1, D.arrowMap_self, D.arrowMap_of_hom f]
      · exact hsub c h h' _ _
  · rw [map_eq_arrowMap hC D hS hX p t _, map_eq_arrowMap hC D hS hX p t a]
    by_cases hy : y = v
    · subst hy
      by_cases hx : x = y
      · subst hx
        rw [D.arrowMap_self, D.arrowMap_self]
      · by_cases hx' : x = w
        · subst hx'
          exact absurd (hC f (composePath p)) hvw
        · rw [hsub x hx hx' (pairHomotopy G₀ L x (u, a)) (base x),
            hsub x hx hx' a (base x), D.arrowMap_base, hpt]
    · by_cases hy' : y = w
      · subst hy'
        by_cases hx : x = v
        · subst hx
          rw [pairHomotopy_left, pairHomotopy_right G₀ L hvw, D.arrowMap_of_hom f,
            D.arrowMap_of_hom f]
          exact hcomm u a
        · by_cases hx' : x = y
          · subst hx'
            rw [D.arrowMap_self, D.arrowMap_self]
          · rw [hsub x hx hx' (pairHomotopy G₀ L x (u, a)) (base x),
              hsub x hx hx' a (base x), D.arrowMap_base, hpt]
      · exact hsub y hy hy' _ _

end TwoObjects

end HomotopyCoherentDiagram

/-
Strict maps between the restrictions of homotopy coherent diagrams to convex sets of objects.
-/
import Canon.Lemmas.HomotopyCoherent.Basic
import Canon.Lemmas.HomotopyCoherent.HocolimMap
import Canon.Lemmas.HomotopyCoherent.Restrict

/-!
# Maps between restrictions of a homotopy coherent diagram

Let `G` be a homotopy coherent diagram on a category `C` and let `S` and `U` be convex sets of
objects.  The restriction of `G` to `S` maps to the restriction of `G` to `U` by the identity of
the spaces at the objects of `U` and the constant maps elsewhere; this family commutes with the
maps of the two diagrams as soon as every morphism from an object of `S` to an object of `U`
starts in `U` and ends in `S`.  Two cases are the inclusion of the restriction to a subset `T`
of `S` that no morphism leaves inside `S`, and the collapse of the restriction to `S` onto the
restriction to a subset `U` of `S` that no morphism enters inside `S`.

A family of maps between the spaces of two diagrams that commutes with the maps of the
sequences that start and end in a convex set `S` restricts to a strict map between the
restrictions to `S`, compatibly with these maps.

## Main definitions

* `HomotopyCoherentDiagram.IsRestrictable S U`: every morphism from `S` to `U` starts in `U`
  and ends in `S`.
* `HomotopyCoherentDiagram.restrictTo G hS hU h`: the strict map from the restriction to `S` to
  the restriction to `U`.
* `HomotopyCoherentDiagram.IsCofibreTriple T S U`: `T` is a subset of the convex set `S` that
  no morphism leaves inside `S`, and `U` is its complement in `S`.
* `HomotopyCoherentDiagram.StrictMapOn S G G'`: a family of maps of the spaces that is strict on
  the sequences in `S`.
* `HomotopyCoherentDiagram.StrictMapOn.restrict φ hS`: the strict map of the restrictions to
  `S`.
-/

universe v u w w'

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

/-- Every morphism from an object of `S` to an object of `U` starts in `U` and ends in `S`.
Then the restriction of a diagram to `S` maps to its restriction to `U`. -/
def IsRestrictable (S U : Set C) : Prop :=
  ∀ ⦃x y : C⦄, Nonempty (x ⟶ y) → x ∈ S → y ∈ U → x ∈ U ∧ y ∈ S

/-- A set of objects is restrictable to itself. -/
theorem isRestrictable_refl (S : Set C) : IsRestrictable S S := fun _ _ _ hx hy => ⟨hx, hy⟩

/-- A subset closed under the morphisms in `S` is restrictable to `S`. -/
theorem IsForwardClosedIn.isRestrictable {T S : Set C} (h : IsForwardClosedIn T S) :
    IsRestrictable T S := fun _ _ hxy hx hy => ⟨h.1 hx, h.2 hxy hx hy⟩

/-- A set is restrictable to the complement of a subset closed under the morphisms. -/
theorem IsForwardClosedIn.isRestrictable_diff {T S : Set C} (h : IsForwardClosedIn T S) :
    IsRestrictable S (S \ T) := fun _ _ hxy hx hy =>
  ⟨⟨hx, fun hxT => hy.2 (h.2 hxy hxT hy.1)⟩, hy.1⟩

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}

open Classical in
/-- The map from the space at `c` of the restriction to `S` to the space at `c` of the
restriction to `U`: the identity if `c` lies in `U`, and the constant map otherwise. -/
noncomputable def restrictToFun (X : C → Type w) [∀ c, TopologicalSpace (X c)] (base : ∀ c, X c)
    (S U : Set C) (c : C) : C(RestrictSpace X base S c, RestrictSpace X base U c) :=
  if hc : c ∈ U then ⟨fun a => ⟨a.1, Or.inl hc⟩, continuous_subtype_val.subtype_mk _⟩
  else ContinuousMap.const _ (RestrictSpace.pt X base U c)

omit [Category.{v} C] in
/-- At an object of `U` the map between the restrictions is the identity of the space. -/
theorem val_restrictToFun_of_mem {S U : Set C} {c : C} (hc : c ∈ U)
    (a : RestrictSpace X base S c) : (restrictToFun X base S U c a).1 = a.1 := by
  rw [restrictToFun, dif_pos hc]
  rfl

omit [Category.{v} C] in
/-- At an object outside `U` the map between the restrictions is constant. -/
theorem restrictToFun_of_notMem {S U : Set C} {c : C} (hc : c ∉ U)
    (a : RestrictSpace X base S c) :
    restrictToFun X base S U c a = RestrictSpace.pt X base U c := by
  rw [restrictToFun, dif_neg hc]
  rfl

omit [Category.{v} C] in
/-- The maps between the restrictions keep the base points. -/
theorem restrictToFun_pt (S U : Set C) (c : C) :
    restrictToFun X base S U c (RestrictSpace.pt X base S c) = RestrictSpace.pt X base U c := by
  by_cases hc : c ∈ U
  · exact Subtype.ext (val_restrictToFun_of_mem hc _)
  · exact restrictToFun_of_notMem hc _

omit [Category.{v} C] in
/-- The value of the map between the restrictions: the point itself, or the base point. -/
theorem val_restrictToFun (S U : Set C) (c : C) (a : RestrictSpace X base S c) :
    (restrictToFun X base S U c a).1 = a.1 ∨
      (c ∉ U ∧ (restrictToFun X base S U c a).1 = base c) := by
  by_cases hc : c ∈ U
  · exact Or.inl (val_restrictToFun_of_mem hc a)
  · exact Or.inr ⟨hc, by rw [restrictToFun_of_notMem hc]; rfl⟩

/-- **The strict map between two restrictions of a diagram.**  If every morphism from an object
of `S` to an object of `U` starts in `U` and ends in `S`, the restriction of `G` to `S` maps to
the restriction of `G` to `U` by the identity at the objects of `U` and the constant maps at the
other objects. -/
noncomputable def restrictTo (G : HomotopyCoherentDiagram X base) {S U : Set C} (hS : IsConvex S)
    (hU : IsConvex U) (h : IsRestrictable S U) :
    StrictMap (G.restrict S hS) (G.restrict U hU) where
  toFun := restrictToFun X base S U
  map_pt := restrictToFun_pt S U
  map_map {x y} p t a := by
    refine Subtype.ext ?_
    change (restrictMap G U p (t, restrictToFun X base S U x a)).1 =
      (restrictToFun X base S U y (restrictMap G S p (t, a))).1
    by_cases hy : y ∈ U
    · rw [restrictMap_val_of_mem G p hy, val_restrictToFun_of_mem hy]
      by_cases hx : x ∈ S
      · obtain ⟨hxU, hyS⟩ := h ⟨composePath p⟩ hx hy
        rw [val_restrictToFun_of_mem hxU, restrictMap_val_of_mem G p hyS]
      · have ha : a = RestrictSpace.pt X base S x := RestrictSpace.eq_pt_of_notMem hx a
        have h1 : restrictMap G S p (t, RestrictSpace.pt X base S x) =
            RestrictSpace.pt X base S y := (G.restrict S hS).map_base p t
        rw [ha, restrictToFun_pt, h1]
        exact G.map_base p t
    · rw [restrictMap_of_not G p (fun hh => hy hh.2), restrictToFun_of_notMem hy]

omit [Category.{v} C] in
/-- Two maps between restrictions compose to the map between the outer restrictions, if the
middle set contains the common part of the outer ones. -/
theorem restrictToFun_restrictToFun {S M U : Set C} (hM : S ∩ U ⊆ M) (c : C)
    (a : RestrictSpace X base S c) :
    restrictToFun X base M U c (restrictToFun X base S M c a) = restrictToFun X base S U c a := by
  by_cases hc : c ∈ U
  · refine Subtype.ext ?_
    rw [val_restrictToFun_of_mem hc, val_restrictToFun_of_mem hc]
    by_cases hcM : c ∈ M
    · exact val_restrictToFun_of_mem hcM a
    · rw [restrictToFun_of_notMem hcM]
      have hcS : c ∉ S := fun hcS => hcM (hM ⟨hcS, hc⟩)
      exact (a.2.resolve_left hcS).symm
  · rw [restrictToFun_of_notMem hc, restrictToFun_of_notMem hc]

omit [Category.{v} C] in
/-- The map from a restriction to itself is the identity. -/
theorem restrictToFun_self (S : Set C) (c : C) (a : RestrictSpace X base S c) :
    restrictToFun X base S S c a = a := by
  by_cases hc : c ∈ S
  · exact Subtype.ext (val_restrictToFun_of_mem hc a)
  · rw [restrictToFun_of_notMem hc, RestrictSpace.eq_pt_of_notMem hc a]

omit [Category.{v} C] in
/-- The map between the restrictions to two sets without a common object that lies in the first
is constant. -/
theorem restrictToFun_of_disjoint {S U : Set C} (h : Disjoint S U) (c : C)
    (a : RestrictSpace X base S c) :
    restrictToFun X base S U c a = RestrictSpace.pt X base U c := by
  by_cases hc : c ∈ U
  · refine Subtype.ext ?_
    rw [val_restrictToFun_of_mem hc]
    exact a.2.resolve_left fun hcS => Set.disjoint_left.1 h hcS hc
  · exact restrictToFun_of_notMem hc a

omit [Category.{v} C] in
/-- Two ways from the restriction to `S` to the restriction to `U`, through the restrictions to
`M` and to `M'`, agree when `M` and `M'` contain the same objects of the common part of `S` and
`U`. -/
theorem restrictToFun_restrictToFun_comm {S M M' U : Set C}
    (h : ∀ c, c ∈ S → c ∈ U → (c ∈ M ↔ c ∈ M')) (c : C) (a : RestrictSpace X base S c) :
    restrictToFun X base M U c (restrictToFun X base S M c a) =
      restrictToFun X base M' U c (restrictToFun X base S M' c a) := by
  by_cases hc : c ∈ U
  · refine Subtype.ext ?_
    rw [val_restrictToFun_of_mem hc, val_restrictToFun_of_mem hc]
    by_cases hcS : c ∈ S
    · by_cases hcM : c ∈ M
      · rw [val_restrictToFun_of_mem hcM, val_restrictToFun_of_mem ((h c hcS hc).1 hcM)]
      · rw [restrictToFun_of_notMem hcM,
          restrictToFun_of_notMem (fun hcM' => hcM ((h c hcS hc).2 hcM'))]
        rfl
    · rcases val_restrictToFun S M c a with h1 | h1 <;>
        rcases val_restrictToFun S M' c a with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2.2, a.2.resolve_left hcS]
      · rw [h1.2, h2, a.2.resolve_left hcS]
      · rw [h1.2, h2.2]
  · rw [restrictToFun_of_notMem hc, restrictToFun_of_notMem hc]

/-- The sets `T`, `S` and `U` of objects form a **cofibre triple**: `S` is convex, `T` is a
subset of `S` closed in `S` under the morphisms, and `U` is the complement of `T` in `S`.  Then
the restriction of a diagram to `T` maps to its restriction to `S`, which maps to its
restriction to `U`. -/
structure IsCofibreTriple (T S U : Set C) : Prop where
  /-- The middle set is convex. -/
  isConvex : IsConvex S
  /-- The first set is closed in the middle set under the morphisms. -/
  isForwardClosedIn : IsForwardClosedIn T S
  /-- The last set is the complement of the first set in the middle set. -/
  eq_diff : U = S \ T

namespace IsCofibreTriple

variable {T S U : Set C}

/-- The first set of a cofibre triple is convex. -/
theorem isConvex_left (h : IsCofibreTriple T S U) : IsConvex T :=
  h.isForwardClosedIn.isConvex h.isConvex

/-- The last set of a cofibre triple is convex. -/
theorem isConvex_right (h : IsCofibreTriple T S U) : IsConvex U := by
  rw [h.eq_diff]
  exact h.isForwardClosedIn.isConvex_diff h.isConvex

/-- The first set of a cofibre triple is restrictable to the middle set. -/
theorem isRestrictable_left (h : IsCofibreTriple T S U) : IsRestrictable T S :=
  h.isForwardClosedIn.isRestrictable

/-- The middle set of a cofibre triple is restrictable to the last set. -/
theorem isRestrictable_right (h : IsCofibreTriple T S U) : IsRestrictable S U := by
  rw [h.eq_diff]
  exact h.isForwardClosedIn.isRestrictable_diff

/-- The first set of a cofibre triple is a subset of the middle set. -/
theorem subset_left (h : IsCofibreTriple T S U) : T ⊆ S :=
  h.isForwardClosedIn.1

/-- The last set of a cofibre triple is a subset of the middle set. -/
theorem subset_right (h : IsCofibreTriple T S U) : U ⊆ S := by
  rw [h.eq_diff]
  exact Set.sdiff_subset

end IsCofibreTriple

section StrictMapOn

variable {X' : C → Type w'} [∀ c, TopologicalSpace (X' c)] {base' : ∀ c, X' c}

/-- A **strict map on a set `S` of objects** between two homotopy coherent diagrams: a family
of continuous maps of the spaces that keep the base points and commute with the maps of the two
diagrams for the sequences of composable morphisms that start and end in `S`. -/
structure StrictMapOn (S : Set C) (G : HomotopyCoherentDiagram X base)
    (G' : HomotopyCoherentDiagram X' base') where
  /-- The maps of the spaces. -/
  toFun : ∀ c, C(X c, X' c)
  /-- The maps keep the base points. -/
  map_pt : ∀ c, toFun c (base c) = base' c
  /-- The maps commute with the maps of the sequences that start and end in the set. -/
  map_map : ∀ {x y : C} (p : Quiver.Path x y), x ∈ S → y ∈ S →
    ∀ (t : Fin (p.length - 1) → unitInterval) (a : X x),
      G'.map p (t, toFun x a) = toFun y (G.map p (t, a))

variable {G : HomotopyCoherentDiagram X base} {G' : HomotopyCoherentDiagram X' base'}

/-- A strict map of diagrams is strict on every set of objects. -/
def StrictMap.on (φ : StrictMap G G') (S : Set C) : StrictMapOn S G G' where
  toFun := φ.toFun
  map_pt := φ.map_pt
  map_map p _ _ t a := φ.map_map p t a

/-- A family of maps of the spaces of two diagrams commutes with the maps of all the sequences of
composable morphisms that start and end in a set `S` as soon as it commutes with the maps of
the sequences without identities that start and end in `S`. -/
theorem map_map_of_noIdentity {S : Set C} (G : HomotopyCoherentDiagram X base)
    (G' : HomotopyCoherentDiagram X' base') (f : ∀ c, X c → X' c)
    (h : ∀ {x y : C} (p : Quiver.Path x y), Burnside.NoIdentity p → x ∈ S → y ∈ S →
      ∀ (t : Fin (p.length - 1) → unitInterval) (a : X x),
        G'.map p (t, f x a) = f y (G.map p (t, a)))
    {x y : C} (p : Quiver.Path x y) (hx : x ∈ S) (hy : y ∈ S)
    (t : Fin (p.length - 1) → unitInterval) (a : X x) :
    G'.map p (t, f x a) = f y (G.map p (t, a)) := by
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y), p.length = n → x ∈ S → y ∈ S →
      ∀ (t : Fin (p.length - 1) → unitInterval) (a : X x),
        G'.map p (t, f x a) = f y (G.map p (t, a)) from key _ p rfl hx hy t a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p hn hx hy t a
    by_cases hp : Burnside.NoIdentity p
    · exact h p hp hx hy t a
    · obtain ⟨w, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      by_cases h1 : p₁.length = 0
      · obtain rfl := Quiver.Path.eq_of_length_zero p₁ h1
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p₁ h1
        rw [Quiver.Path.nil_comp, G.map_id_first, G'.map_id_first]
        exact ih q₁.length (by omega) q₁ rfl hx hy _ a
      · by_cases h2 : q₁.length = 0
        · obtain rfl := Quiver.Path.eq_of_length_zero q₁ h2
          obtain rfl := Quiver.Path.eq_nil_of_length_zero q₁ h2
          exact (G'.map_id_last p₁ t' _).trans
            ((ih p₁.length (by omega) p₁ rfl hx hy _ a).trans
              (congrArg (f _) (G.map_id_last p₁ t' a).symm))
        · rw [G.map_id_middle p₁ q₁ t' a h1 h2, G'.map_id_middle p₁ q₁ t' _ h1 h2]
          exact ih (p₁.comp q₁).length (by rw [Quiver.Path.length_comp]; omega) (p₁.comp q₁)
            rfl hx hy _ a

namespace StrictMapOn

/-- A strict map on a set of objects is strict on every subset. -/
def mono {S T : Set C} (φ : StrictMapOn S G G') (h : T ⊆ S) : StrictMapOn T G G' where
  toFun := φ.toFun
  map_pt := φ.map_pt
  map_map p hx hy t a := φ.map_map p (h hx) (h hy) t a

/-- The strict map of the restrictions to a convex set `S` given by a strict map on `S`: the
maps of the spaces at the objects of `S`, and the maps of the points elsewhere. -/
def restrict {S : Set C} (φ : StrictMapOn S G G') (hS : IsConvex S) :
    StrictMap (G.restrict S hS) (G'.restrict S hS) where
  toFun c := ⟨fun a => ⟨φ.toFun c a.1, a.2.imp (fun hc => hc) fun ha => by rw [ha, φ.map_pt]⟩,
    ((φ.toFun c).continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_pt c := Subtype.ext (φ.map_pt c)
  map_map {x y} p t a := by
    refine Subtype.ext ?_
    change (restrictMap G' S p (t, _)).1 = φ.toFun y (restrictMap G S p (t, a)).1
    by_cases hxy : x ∈ S ∧ y ∈ S
    · rw [restrictMap_val_of_mem G' p hxy.2, restrictMap_val_of_mem G p hxy.2]
      exact φ.map_map p hxy.1 hxy.2 t a.1
    · rw [restrictMap_of_not G' p hxy, restrictMap_of_not G p hxy]
      exact (φ.map_pt y).symm

/-- The value of the restriction of a strict map on a set. -/
@[simp]
theorem val_restrict_toFun {S : Set C} (φ : StrictMapOn S G G') (hS : IsConvex S) (c : C)
    (a : RestrictSpace X base S c) : ((φ.restrict hS).toFun c a).1 = φ.toFun c a.1 :=
  rfl

/-- The restrictions of a strict map on a set `M` commute with the maps between the
restrictions to two subsets of `M`. -/
theorem restrict_toFun_restrictToFun {M S U : Set C} (φ : StrictMapOn M G G') (hSM : S ⊆ M)
    (hUM : U ⊆ M) (hS : IsConvex S) (hU : IsConvex U) (c : C) (a : RestrictSpace X base S c) :
    ((φ.mono hUM).restrict hU).toFun c (restrictToFun X base S U c a) =
      restrictToFun X' base' S U c (((φ.mono hSM).restrict hS).toFun c a) := by
  refine Subtype.ext ?_
  by_cases hc : c ∈ U
  · rw [val_restrictToFun_of_mem hc, val_restrict_toFun, val_restrictToFun_of_mem hc,
      val_restrict_toFun]
    rfl
  · rw [restrictToFun_of_notMem hc, restrictToFun_of_notMem hc, ((φ.mono hUM).restrict hU).map_pt]

open Classical in
/-- The inverse of a strict map on a set `S` whose maps at the objects of `S` are
homeomorphisms: the inverse homeomorphisms at the objects of `S`, and the constant maps to the
base points elsewhere. -/
noncomputable def symmOfHomeomorph {S : Set C} (φ : StrictMapOn S G G')
    (e : ∀ c, c ∈ S → X c ≃ₜ X' c) (he : ∀ c hc a, φ.toFun c a = e c hc a) :
    StrictMapOn S G' G where
  toFun c := if hc : c ∈ S then ⟨(e c hc).symm, (e c hc).symm.continuous⟩
    else ContinuousMap.const _ (base c)
  map_pt c := by
    by_cases hc : c ∈ S
    · rw [dif_pos hc]
      change (e c hc).symm (base' c) = base c
      rw [Homeomorph.symm_apply_eq, ← he, φ.map_pt]
    · rw [dif_neg hc]
      rfl
  map_map {x y} p hx hy t a := by
    rw [dif_pos hx, dif_pos hy]
    change G.map p (t, (e x hx).symm a) = (e y hy).symm (G'.map p (t, a))
    rw [Homeomorph.eq_symm_apply, ← he y hy, ← φ.map_map p hx hy, he x hx,
      Homeomorph.apply_symm_apply]

/-- At an object of the set, the inverse of a strict map on the set is the inverse
homeomorphism. -/
theorem symmOfHomeomorph_toFun {S : Set C} (φ : StrictMapOn S G G')
    (e : ∀ c, c ∈ S → X c ≃ₜ X' c) (he : ∀ c hc a, φ.toFun c a = e c hc a) {c : C} (hc : c ∈ S)
    (a : X' c) : (φ.symmOfHomeomorph e he).toFun c a = (e c hc).symm a := by
  unfold symmOfHomeomorph
  simp only [dif_pos hc]
  rfl

end StrictMapOn

end StrictMapOn

end HomotopyCoherentDiagram

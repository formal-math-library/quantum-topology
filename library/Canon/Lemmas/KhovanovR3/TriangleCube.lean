import Canon.Lemmas.KhovanovR3.EdgeTransfer

section

/-
A small circle at one end of an edge of a cube of circles.
-/

/-!
# A small circle at one end of an edge of a cube of circles

Let an edge of a cube of circles (see `Canon.Lemmas.Khovanov.BigonCube`) join a state in which
the points of a set `W` form a circle of their own to a state in which this circle is part of
another circle, everything else being the same (`KhovanovR3.Absorbs`).  The generators over the
first state in which the small circle carries a given label then correspond bijectively to the
generators over the second state (`KhovanovR3.SmallLift`), and along the edge the incidence
number between a generator with the small circle labelled by the unit (when the edge merges it)
or by the dual of the counit (when the edge splits it off) and a generator at the other end is
the sign of the edge if the two correspond and zero otherwise.

## Main definitions and results

* `KhovanovR3.Absorbs`, `KhovanovR3.absorbs_of_merge`, `KhovanovR3.absorbs_of_split`;
* `KhovanovR3.SmallLift`, `KhovanovR3.exists_smallLift`, `KhovanovR3.SmallLift.unique_fine`,
  `KhovanovR3.SmallLift.unique_coarse`, `KhovanovR3.exists_coarse`;
* `KhovanovR3.inc_split_of_smallLift`, `KhovanovR3.inc_merge_of_smallLift` and the vanishing
  statements `KhovanovR3.inc_split_eq_zero`, `KhovanovR3.inc_merge_eq_zero`.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace

variable {Λ : Type*} [CommRing Λ]

section Absorb

variable {X α β : Type*}

/-- The points of `W` form a circle of `fine`; in `coarse` this circle is joined to another one,
and nothing else changes: away from `W` two points lie on one circle of `coarse` exactly when
they lie on one circle of `fine`. -/
structure Absorbs (fine : X → α) (coarse : X → β) (W : Set X) : Prop where
  small : ∀ w ∈ W, ∀ y, fine w = fine y ↔ y ∈ W
  same : ∀ x, x ∉ W → ∀ y, y ∉ W → (coarse x = coarse y ↔ fine x = fine y)
  absorb : ∃ Z, Z ∉ W ∧ ∀ w ∈ W, coarse w = coarse Z

/-- If a small circle of `fine` passes through exactly one of the two points `p`, `q` and
`coarse` merges the circles through `p` and `q`, the small circle is absorbed. -/
theorem absorbs_of_refines {fine : X → α} {coarse : X → β} {p q : X} {W : Set X}
    (h : Refines fine coarse p q) (hsmall : ∀ w ∈ W, ∀ y, fine w = fine y ↔ y ∈ W)
    (hpq : (p ∈ W ∧ q ∉ W) ∨ (q ∈ W ∧ p ∉ W)) : Absorbs fine coarse W := by
  rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · have hA := absorb_of_refines (Z := q) h hsmall (Or.inl ⟨hp, rfl⟩)
    exact ⟨hsmall, hA.1, q, hq, hA.2⟩
  · have hA := absorb_of_refines (Z := p) h hsmall (Or.inr ⟨hq, rfl⟩)
    exact ⟨hsmall, hA.1, p, hp, hA.2⟩

/-- An edge that merges or splits, starting at a state with a small circle through exactly one
of the marked points, absorbs the small circle. -/
theorem absorbs_of_merge {f : X → α} {g : X → β} {p q : X} {W : Set X}
    (h : MergeOrSplit f g p q) (hsmall : ∀ w ∈ W, ∀ y, f w = f y ↔ y ∈ W)
    (hpq : (p ∈ W ∧ q ∉ W) ∨ (q ∈ W ∧ p ∉ W)) : Absorbs f g W := by
  have hne : f p ≠ f q := by
    rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact fun e => hq ((hsmall p hp q).1 e)
    · exact fun e => hp ((hsmall q hq p).1 e.symm)
  exact absorbs_of_refines (h.merge hne) hsmall hpq

/-- An edge that merges or splits, ending at a state with a small circle through exactly one of
the marked points, splits the small circle off. -/
theorem absorbs_of_split {f : X → α} {g : X → β} {p q : X} {W : Set X}
    (h : MergeOrSplit f g p q) (hsmall : ∀ w ∈ W, ∀ y, g w = g y ↔ y ∈ W)
    (hpq : (p ∈ W ∧ q ∉ W) ∨ (q ∈ W ∧ p ∉ W)) : Absorbs g f W := by
  have hne : g p ≠ g q := by
    rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact fun e => hq ((hsmall p hp q).1 e)
    · exact fun e => hp ((hsmall q hq p).1 e.symm)
  exact absorbs_of_refines (h.resolve_left fun h' => hne h'.2.1) hsmall hpq

/-- A point off the small circle lies on no circle with a point of the small circle. -/
theorem Absorbs.notMem_of_eq {fine : X → α} {coarse : X → β} {W : Set X}
    (h : Absorbs fine coarse W) {x y : X} (hx : x ∉ W) (hxy : fine x = fine y) : y ∉ W :=
  fun hy => hx ((h.small y hy x).1 hxy.symm)

end Absorb

section Lift

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*} {circ : ∀ s, X → Circ s}
  {W : Set X}

/-- The generator `F`, over a state in which the points of `W` form a circle, labels this circle
by `v` and agrees with the generator `C` away from `W`. -/
def SmallLift (circ : ∀ s, X → Circ s) (W : Set X) (v : Bool) (C F : Gen Circ) : Prop :=
  (∀ w ∈ W, F.2 (circ F.1 w) = v) ∧ ∀ x, x ∉ W → F.2 (circ F.1 x) = C.2 (circ C.1 x)

omit [DecidableEq ι] in
/-- Every generator over the state without the small circle has a lift with the small circle
labelled as prescribed. -/
theorem exists_smallLift (hsurj : ∀ s, Surjective (circ s)) (C : Gen Circ) {sf : ι → Bool}
    (hA : Absorbs (circ sf) (circ C.1) W) (v : Bool) :
    ∃ F : Gen Circ, F.1 = sf ∧ SmallLift circ W v C F := by
  classical
  obtain ⟨l, hl⟩ := exists_label hsurj sf (fun x => if x ∈ W then v else C.2 (circ C.1 x)) (by
    intro x y hxy
    by_cases hx : x ∈ W
    · have hy : y ∈ W := (hA.small x hx y).1 hxy
      rw [if_pos hx, if_pos hy]
    · have hy : y ∉ W := hA.notMem_of_eq hx hxy
      rw [if_neg hx, if_neg hy, (hA.same x hx y hy).2 hxy])
  refine ⟨⟨sf, l⟩, rfl, fun w hw => ?_, fun x hx => ?_⟩
  · show l (circ sf w) = v
    rw [hl, if_pos hw]
  · show l (circ sf x) = C.2 (circ C.1 x)
    rw [hl, if_neg hx]

omit [DecidableEq ι] in
/-- Two lifts of the same generator over the same state, with the same label on the small circle,
are equal. -/
theorem SmallLift.unique_fine (hsurj : ∀ s, Surjective (circ s)) {v : Bool} {C F F' : Gen Circ}
    (h : SmallLift circ W v C F) (h' : SmallLift circ W v C F') (hst : F.1 = F'.1) : F = F' := by
  classical
  refine gen_ext hsurj hst fun z => ?_
  by_cases hz : z ∈ W
  · rw [h.1 z hz, h'.1 z hz]
  · rw [h.2 z hz, h'.2 z hz]

omit [DecidableEq ι] in
/-- A generator is a lift of at most one generator over a given state. -/
theorem SmallLift.unique_coarse (hsurj : ∀ s, Surjective (circ s)) {v v' : Bool}
    {C C' F : Gen Circ} (hA : Absorbs (circ F.1) (circ C.1) W) (h : SmallLift circ W v C F)
    (h' : SmallLift circ W v' C' F) (hst : C.1 = C'.1) : C = C' := by
  classical
  have key : ∀ z, z ∉ W → C.2 (circ C.1 z) = C'.2 (circ C'.1 z) := fun z hz => by
    rw [← h.2 z hz, ← h'.2 z hz]
  obtain ⟨Z, hZ, hZabs⟩ := hA.absorb
  refine gen_ext hsurj hst fun z => ?_
  by_cases hz : z ∈ W
  · have e1 : circ C.1 z = circ C.1 Z := hZabs z hz
    have e2 : circ C'.1 z = circ C'.1 Z := by
      obtain ⟨s, l⟩ := C
      obtain ⟨s', l'⟩ := C'
      dsimp only at hst
      subst hst
      exact e1
    rw [e1, e2]
    exact key Z hZ
  · exact key z hz

omit [DecidableEq ι] in
/-- Every generator over the state with the small circle agrees, away from the small circle,
with a generator over the state without it. -/
theorem exists_coarse (hsurj : ∀ s, Surjective (circ s)) (F : Gen Circ) {sc : ι → Bool}
    (hA : Absorbs (circ F.1) (circ sc) W) :
    ∃ C : Gen Circ, C.1 = sc ∧ ∀ x, x ∉ W → F.2 (circ F.1 x) = C.2 (circ C.1 x) := by
  classical
  obtain ⟨Z, hZ, hZabs⟩ := hA.absorb
  have hval : ∀ x y, x ∉ W → y ∉ W → circ sc x = circ sc y →
      F.2 (circ F.1 x) = F.2 (circ F.1 y) := fun x y hx hy hxy => by
    rw [(hA.same x hx y hy).1 hxy]
  obtain ⟨l, hl⟩ := exists_label hsurj sc
    (fun x => if x ∈ W then F.2 (circ F.1 Z) else F.2 (circ F.1 x)) (by
    intro x y hxy
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
    · rw [if_pos hx, if_pos hy]
    · rw [if_pos hx, if_neg hy]
      exact hval Z y hZ hy ((hZabs x hx).symm.trans hxy)
    · rw [if_neg hx, if_pos hy]
      exact hval x Z hx hZ (hxy.trans (hZabs y hy))
    · rw [if_neg hx, if_neg hy]
      exact hval x y hx hy hxy)
  refine ⟨⟨sc, l⟩, rfl, fun x hx => ?_⟩
  show F.2 (circ F.1 x) = l (circ sc x)
  rw [hl, if_neg hx]

end Lift

section Incidence

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*} {circ : ∀ s, X → Circ s}
  {p q : ι → X} {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {W : Set X}

/-- Along an edge that splits off the small circle, the incidence number from a generator to its
lift with the small circle labelled `true` is the sign of the edge. -/
theorem inc_split_of_smallLift (hI : IsCubeIncidence circ p q m Δ sgn inc) (hU : IsUnital m Δ)
    {κ : ι} {C F : Gen Circ} (hκ : C.1 κ = false) (hF : F.1 = update C.1 κ true)
    (hms : MergeOrSplit (circ C.1) (circ (update C.1 κ true)) (p κ) (q κ))
    (hsmall : ∀ w ∈ W, ∀ y, circ (update C.1 κ true) w = circ (update C.1 κ true) y ↔ y ∈ W)
    (hpq : (p κ ∈ W ∧ q κ ∉ W) ∨ (q κ ∈ W ∧ p κ ∉ W)) (h : SmallLift circ W true C F) :
    inc C F = sgn C.1 κ := by
  rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · exact (inc_split_small hI hU hκ hms hq hsmall (Or.inl ⟨hp, rfl⟩) rfl hF h.1).1 h.2
  · exact (inc_split_small hI hU hκ hms hp hsmall (Or.inr ⟨hq, rfl⟩) rfl hF h.1).1 h.2

/-- Along an edge that splits off the small circle, the incidence number from a generator to a
generator with the small circle labelled `true` which is not its lift vanishes. -/
theorem inc_split_eq_zero (hI : IsCubeIncidence circ p q m Δ sgn inc) (hU : IsUnital m Δ)
    {κ : ι} {C F : Gen Circ} (hκ : C.1 κ = false) (hF : F.1 = update C.1 κ true)
    (hms : MergeOrSplit (circ C.1) (circ (update C.1 κ true)) (p κ) (q κ))
    (hsmall : ∀ w ∈ W, ∀ y, circ (update C.1 κ true) w = circ (update C.1 κ true) y ↔ y ∈ W)
    (hpq : (p κ ∈ W ∧ q κ ∉ W) ∨ (q κ ∈ W ∧ p κ ∉ W)) (hW : ∀ w ∈ W, F.2 (circ F.1 w) = true)
    (h : ¬ SmallLift circ W true C F) : inc C F = 0 := by
  have h' : ¬ ∀ z, z ∉ W → F.2 (circ F.1 z) = C.2 (circ C.1 z) := fun h2 => h ⟨hW, h2⟩
  rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · exact (inc_split_small hI hU hκ hms hq hsmall (Or.inl ⟨hp, rfl⟩) rfl hF hW).2 h'
  · exact (inc_split_small hI hU hκ hms hp hsmall (Or.inr ⟨hq, rfl⟩) rfl hF hW).2 h'

/-- Along an edge that merges the small circle into another one, the incidence number from the
lift with the small circle labelled `false` to the generator it lifts is the sign of the edge. -/
theorem inc_merge_of_smallLift (hI : IsCubeIncidence circ p q m Δ sgn inc) (hU : IsUnital m Δ)
    {κ : ι} {C F : Gen Circ} (hκ : F.1 κ = false) (hC : C.1 = update F.1 κ true)
    (hms : MergeOrSplit (circ F.1) (circ (update F.1 κ true)) (p κ) (q κ))
    (hsmall : ∀ w ∈ W, ∀ y, circ F.1 w = circ F.1 y ↔ y ∈ W)
    (hpq : (p κ ∈ W ∧ q κ ∉ W) ∨ (q κ ∈ W ∧ p κ ∉ W)) (h : SmallLift circ W false C F) :
    inc F C = sgn F.1 κ := by
  rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · exact (inc_merge_small hI hU hκ hms hq hsmall (Or.inl ⟨hp, rfl⟩) rfl hC h.1).1 h.2
  · exact (inc_merge_small hI hU hκ hms hp hsmall (Or.inr ⟨hq, rfl⟩) rfl hC h.1).1 h.2

/-- Along an edge that merges the small circle into another one, the incidence number from a
generator with the small circle labelled `false` to a generator of which it is not the lift
vanishes. -/
theorem inc_merge_eq_zero (hI : IsCubeIncidence circ p q m Δ sgn inc) (hU : IsUnital m Δ)
    {κ : ι} {C F : Gen Circ} (hκ : F.1 κ = false) (hC : C.1 = update F.1 κ true)
    (hms : MergeOrSplit (circ F.1) (circ (update F.1 κ true)) (p κ) (q κ))
    (hsmall : ∀ w ∈ W, ∀ y, circ F.1 w = circ F.1 y ↔ y ∈ W)
    (hpq : (p κ ∈ W ∧ q κ ∉ W) ∨ (q κ ∈ W ∧ p κ ∉ W)) (hW : ∀ w ∈ W, F.2 (circ F.1 w) = false)
    (h : ¬ SmallLift circ W false C F) : inc F C = 0 := by
  have h' : ¬ ∀ z, z ∉ W → F.2 (circ F.1 z) = C.2 (circ C.1 z) := fun h2 => h ⟨hW, h2⟩
  rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · exact (inc_merge_small hI hU hκ hms hq hsmall (Or.inl ⟨hp, rfl⟩) rfl hC hW).2 h'
  · exact (inc_merge_small hI hU hκ hms hp hsmall (Or.inr ⟨hq, rfl⟩) rfl hC hW).2 h'

end Incidence

end KhovanovR3


end

section

/-
A triangle in a cube of circles: the two matchings of the third Reidemeister move.
-/

/-!
# The matchings of a triangle in a cube of circles

Let a cube of circles (see `Canon.Lemmas.Khovanov.BigonCube`) have three crossings `k₁`, `k₂`,
`k₃` such that in the states which resolve `k₁` by `1`, `k₂` by `0` and `k₃` by `b₃` the points of
a set `W` form a circle of their own, as the three sides of a triangular face of a link diagram do
when its three corners are cut off (`KhovanovR3.IsTriangleCube`).

The edge at `k₁` into such a state splits the small circle off, and the edge at `k₂` out of it
merges the small circle into another circle.  The first matches the generators over the states
`(k₁, k₂, k₃) = (0, 0, b₃)` with the generators over `(1, 0, b₃)` in which the small circle is
labelled `true`; the second matches the generators over `(1, 0, b₃)` in which the small circle is
labelled `false` with the generators over `(1, 1, b₃)`.  The incidence number of a matched pair
is the sign of its edge, and there is no other incidence from a source of a matched pair to a
target of a matched pair.  The generators left over are those over the states with `k₃` resolved
by `!b₃` and over the states `(0, 1, b₃)`.

## Main definitions and results

* `KhovanovR3.IsTriangleCube`: the hypotheses;
* `KhovanovR3.Src`, `KhovanovR3.Tgt`, `KhovanovR3.Rest`: the three families of generators;
* `KhovanovR3.IsTriangleMatching`: a bijection from two copies of `Src ⊕ Tgt` and one copy of
  `Rest` onto the generators, made of the matched pairs and the remaining generators;
* `KhovanovR3.IsTriangleCube.exists_matching`: it exists;
* `KhovanovR3.IsTriangleMatching.inc_matched`: the incidence numbers between the sources and the
  targets of the matched pairs.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace

variable {Λ : Type*} [CommRing Λ]

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}

/-- The crossings `k₁`, `k₂`, `k₃` of a cube of circles form a triangle with inner points `W`:
in the states that resolve `k₁` by `1`, `k₂` by `0` and `k₃` by `b₃` the points of `W` form a
circle of their own; exactly one of the two marked points of each of the three crossings lies in
`W`, no marked point of another crossing does, and every edge of the cube merges two circles or
splits one. -/
structure IsTriangleCube (circ : ∀ s, X → Circ s) (p q : ι → X) (k₁ k₂ k₃ : ι) (b₃ : Bool)
    (W : Set X) : Prop where
  surj : ∀ s, Surjective (circ s)
  ne₁₂ : k₁ ≠ k₂
  ne₁₃ : k₁ ≠ k₃
  ne₂₃ : k₂ ≠ k₃
  nonempty : W.Nonempty
  small : ∀ s, s k₁ = true → s k₂ = false → s k₃ = b₃ →
    ∀ w ∈ W, ∀ y, circ s w = circ s y ↔ y ∈ W
  pq₁ : (p k₁ ∈ W ∧ q k₁ ∉ W) ∨ (q k₁ ∈ W ∧ p k₁ ∉ W)
  pq₂ : (p k₂ ∈ W ∧ q k₂ ∉ W) ∨ (q k₂ ∈ W ∧ p k₂ ∉ W)
  pq₃ : (p k₃ ∈ W ∧ q k₃ ∉ W) ∨ (q k₃ ∈ W ∧ p k₃ ∉ W)
  pq_other : ∀ c, c ≠ k₁ → c ≠ k₂ → c ≠ k₃ → p c ∉ W ∧ q c ∉ W
  ms : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c)

/-- The generators over the states `(k₁, k₂, k₃) = (0, 0, b₃)`: the sources of the first
matching. -/
abbrev Src (Circ : (ι → Bool) → Type*) (k₁ k₂ k₃ : ι) (b₃ : Bool) : Type _ :=
  {T : Gen Circ // T.1 k₁ = false ∧ T.1 k₂ = false ∧ T.1 k₃ = b₃}

/-- The generators over the states `(k₁, k₂, k₃) = (1, 1, b₃)`: the targets of the second
matching. -/
abbrev Tgt (Circ : (ι → Bool) → Type*) (k₁ k₂ k₃ : ι) (b₃ : Bool) : Type _ :=
  {T : Gen Circ // T.1 k₁ = true ∧ T.1 k₂ = true ∧ T.1 k₃ = b₃}

/-- The generators over the states with `k₃` resolved by `!b₃` and over the states
`(k₁, k₂, k₃) = (0, 1, b₃)`: the generators that the two matchings leave over. -/
abbrev Rest (Circ : (ι → Bool) → Type*) (k₁ k₂ k₃ : ι) (b₃ : Bool) : Type _ :=
  {T : Gen Circ // T.1 k₃ ≠ b₃ ∨ (T.1 k₁ = false ∧ T.1 k₂ = true)}

/-- The bijection `e` lists the generators of a cube with a triangle as the sources of the two
matchings (first summand), their targets (second summand) and the remaining generators: the
source of a pair of the first matching is a generator `T` over `(0, 0, b₃)` and its target is
the lift of `T` over the state with `k₁` resolved by `1` in which the small circle is labelled
`true`; the target of a pair of the second matching is a generator `T` over `(1, 1, b₃)` and its
source is the lift of `T` over the state with `k₂` resolved by `0` in which the small circle is
labelled `false`. -/
structure IsTriangleMatching (circ : ∀ s, X → Circ s) (k₁ k₂ k₃ : ι) (b₃ : Bool) (W : Set X)
    (e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
      (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ) :
    Prop where
  src : ∀ T : Src Circ k₁ k₂ k₃ b₃, e (Sum.inl (Sum.inl T)) = T.1
  srcLift : ∀ T : Src Circ k₁ k₂ k₃ b₃,
    (e (Sum.inr (Sum.inl (Sum.inl T)))).1 = update T.1.1 k₁ true ∧
      SmallLift circ W true T.1 (e (Sum.inr (Sum.inl (Sum.inl T))))
  tgtLift : ∀ T : Tgt Circ k₁ k₂ k₃ b₃,
    (e (Sum.inl (Sum.inr T))).1 = update T.1.1 k₂ false ∧
      SmallLift circ W false T.1 (e (Sum.inl (Sum.inr T)))
  tgt : ∀ T : Tgt Circ k₁ k₂ k₃ b₃, e (Sum.inr (Sum.inl (Sum.inr T))) = T.1
  rest : ∀ w : Rest Circ k₁ k₂ k₃ b₃, e (Sum.inr (Sum.inr w)) = w.1

section States

omit [DecidableEq ι] in
/-- Two generators whose states differ at a crossing are different. -/
theorem ne_of_state_ne {x y : Gen Circ} {c : ι} {v v' : Bool} (hx : x.1 c = v) (hy : y.1 c = v')
    (hv : v ≠ v') : x ≠ y := by
  rintro rfl
  exact hv (hx.symm.trans hy)

/-- A state resolved by `v` at `c` is the update at `c` by `v` of any of its updates at `c`. -/
theorem update_update_of_eq {s : ι → Bool} {c : ι} {v : Bool} (h : s c = v) (v' : Bool) :
    update (update s c v') c v = s := by
  rw [update_idem, update_eq_self_iff]
  exact h.symm

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X}

omit [DecidableEq ι] in
/-- Transport of `Absorbs` along an equality of states. -/
theorem Absorbs.congr_coarse {sf s t : ι → Bool} (h : s = t)
    (hA : Absorbs (circ sf) (circ s) W) : Absorbs (circ sf) (circ t) W := h ▸ hA

/-- The edge at `k₁` into a state with the small circle splits it off. -/
theorem IsTriangleCube.absorbs₁ (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) {s : ι → Bool}
    (h1 : s k₁ = false) (h2 : s k₂ = false) (h3 : s k₃ = b₃) :
    Absorbs (circ (update s k₁ true)) (circ s) W :=
  absorbs_of_split (hT.ms s k₁ h1)
    (hT.small _ (update_self k₁ true s) (by rw [update_of_ne hT.ne₁₂.symm, h2])
      (by rw [update_of_ne hT.ne₁₃.symm, h3])) hT.pq₁

/-- The edge at `k₂` out of a state with the small circle merges it into another circle. -/
theorem IsTriangleCube.absorbs₂ (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) {s : ι → Bool}
    (h1 : s k₁ = true) (h2 : s k₂ = false) (h3 : s k₃ = b₃) :
    Absorbs (circ s) (circ (update s k₂ true)) W :=
  absorbs_of_merge (hT.ms s k₂ h2) (hT.small s h1 h2 h3) hT.pq₂

/-- The edge at `k₃` into a state with the small circle splits it off. -/
theorem IsTriangleCube.absorbs₃_split (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    {s : ι → Bool} (h1 : s k₁ = true) (h2 : s k₂ = false) (h3 : s k₃ = false) (hb : b₃ = true) :
    Absorbs (circ (update s k₃ true)) (circ s) W :=
  absorbs_of_split (hT.ms s k₃ h3)
    (hT.small _ (by rw [update_of_ne hT.ne₁₃, h1]) (by rw [update_of_ne hT.ne₂₃, h2])
      (by rw [update_self, hb])) hT.pq₃

/-- The edge at `k₃` out of a state with the small circle merges it into another circle. -/
theorem IsTriangleCube.absorbs₃_merge (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    {s : ι → Bool} (h1 : s k₁ = true) (h2 : s k₂ = false) (h3 : s k₃ = false) (hb : b₃ = false) :
    Absorbs (circ s) (circ (update s k₃ true)) W :=
  absorbs_of_merge (hT.ms s k₃ h3) (hT.small s h1 h2 (h3.trans hb.symm)) hT.pq₃

end States

section Matching

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X}

/-- **The matchings of a triangle exist.** -/
theorem IsTriangleCube.exists_matching (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) :
    ∃ e, IsTriangleMatching circ k₁ k₂ k₃ b₃ W e := by
  classical
  have hft : false ≠ true := by decide
  have htf : true ≠ false := by decide
  obtain ⟨w₀, hw₀⟩ := hT.nonempty
  -- the lifts
  have exC : ∀ T : Src Circ k₁ k₂ k₃ b₃, ∃ F : Gen Circ, F.1 = update T.1.1 k₁ true ∧
      SmallLift circ W true T.1 F := fun T =>
    exists_smallLift hT.surj T.1 (hT.absorbs₁ T.2.1 T.2.2.1 T.2.2.2) true
  have exU : ∀ T : Tgt Circ k₁ k₂ k₃ b₃, ∃ F : Gen Circ, F.1 = update T.1.1 k₂ false ∧
      SmallLift circ W false T.1 F := fun T => by
    have hA := hT.absorbs₂ (s := update T.1.1 k₂ false)
      (by rw [update_of_ne hT.ne₁₂, T.2.1]) (update_self k₂ false T.1.1)
      (by rw [update_of_ne hT.ne₂₃.symm, T.2.2.2])
    exact exists_smallLift hT.surj T.1
      (hA.congr_coarse (update_update_of_eq T.2.2.1 false)) false
  choose fC hfC using exC
  choose fU hfU using exU
  -- the states of the lifts
  have hC1 : ∀ T, (fC T).1 k₁ = true := fun T => by rw [(hfC T).1, update_self]
  have hC2 : ∀ T, (fC T).1 k₂ = false := fun T => by
    rw [(hfC T).1, update_of_ne hT.ne₁₂.symm, T.2.2.1]
  have hC3 : ∀ T, (fC T).1 k₃ = b₃ := fun T => by
    rw [(hfC T).1, update_of_ne hT.ne₁₃.symm, T.2.2.2]
  have hU1 : ∀ T, (fU T).1 k₁ = true := fun T => by
    rw [(hfU T).1, update_of_ne hT.ne₁₂, T.2.1]
  have hU2 : ∀ T, (fU T).1 k₂ = false := fun T => by rw [(hfU T).1, update_self]
  have hU3 : ∀ T, (fU T).1 k₃ = b₃ := fun T => by
    rw [(hfU T).1, update_of_ne hT.ne₂₃.symm, T.2.2.2]
  have hCW : ∀ T, (fC T).2 (circ (fC T).1 w₀) = true := fun T => (hfC T).2.1 w₀ hw₀
  have hUW : ∀ T, (fU T).2 (circ (fU T).1 w₀) = false := fun T => (hfU T).2.1 w₀ hw₀
  have hAC : ∀ T : Src Circ k₁ k₂ k₃ b₃, Absorbs (circ (fC T).1) (circ T.1.1) W := fun T => by
    rw [(hfC T).1]
    exact hT.absorbs₁ T.2.1 T.2.2.1 T.2.2.2
  have hAU : ∀ T : Tgt Circ k₁ k₂ k₃ b₃, Absorbs (circ (fU T).1) (circ T.1.1) W := fun T => by
    have hA := hT.absorbs₂ (hU1 T) (hU2 T) (hU3 T)
    refine hA.congr_coarse ?_
    rw [(hfU T).1]
    exact update_update_of_eq T.2.2.1 false
  have injC : ∀ T T', fC T = fC T' → T = T' := fun T T' h => by
    have hst : T.1.1 = T'.1.1 := by
      have h1 : update T.1.1 k₁ true = update T'.1.1 k₁ true := by
        rw [← (hfC T).1, ← (hfC T').1, h]
      exact eq_of_update_eq h1 (T.2.1.trans T'.2.1.symm)
    exact Subtype.ext ((hfC T).2.unique_coarse hT.surj (hAC T) (h ▸ (hfC T').2) hst)
  have injU : ∀ T T', fU T = fU T' → T = T' := fun T T' h => by
    have hst : T.1.1 = T'.1.1 := by
      have h1 : update T.1.1 k₂ false = update T'.1.1 k₂ false := by
        rw [← (hfU T).1, ← (hfU T').1, h]
      exact eq_of_update_eq h1 (T.2.2.1.trans T'.2.2.1.symm)
    exact Subtype.ext ((hfU T).2.unique_coarse hT.surj (hAU T) (h ▸ (hfU T').2) hst)
  obtain ⟨e, e1, e2, e3⟩ := exists_equiv_of_three
    (Sum.elim (fun T : Src Circ k₁ k₂ k₃ b₃ => T.1) fU)
    (Sum.elim fC (fun T : Tgt Circ k₁ k₂ k₃ b₃ => T.1))
    (fun w : Rest Circ k₁ k₂ k₃ b₃ => w.1)
    (by
      rintro (T | T) (T' | T') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h (ne_of_state_ne T.2.1 (hU1 T') hft)
      · exact absurd h (ne_of_state_ne (hU1 T) T'.2.1 htf)
      · exact congrArg Sum.inr (injU T T' h))
    (by
      rintro (T | T) (T' | T') h
      · exact congrArg Sum.inl (injC T T' h)
      · exact absurd h (ne_of_state_ne (hC2 T) T'.2.2.1 hft)
      · exact absurd h (ne_of_state_ne T.2.2.1 (hC2 T') htf)
      · exact congrArg Sum.inr (Subtype.ext h))
    (fun w w' h => Subtype.ext h)
    (by
      rintro (T | T) (T' | T')
      · exact ne_of_state_ne T.2.1 (hC1 T') hft
      · exact ne_of_state_ne T.2.1 T'.2.1 hft
      · intro h
        have h1 := hUW T
        rw [show fU T = fC T' from h, hCW T'] at h1
        exact Bool.noConfusion h1
      · exact ne_of_state_ne (hU2 T) T'.2.2.1 hft)
    (by
      rintro (T | T) w h
      · rcases w.2 with h3 | ⟨-, h2⟩
        · exact h3 ((show T.1 = w.1 from h) ▸ T.2.2.2)
        · exact absurd ((show T.1 = w.1 from h) ▸ T.2.2.1) (by rw [h2]; exact htf)
      · rcases w.2 with h3 | ⟨h1, -⟩
        · exact h3 ((show fU T = w.1 from h) ▸ hU3 T)
        · exact absurd ((show fU T = w.1 from h) ▸ hU1 T) (by rw [h1]; exact hft))
    (by
      rintro (T | T) w h
      · rcases w.2 with h3 | ⟨h1, -⟩
        · exact h3 ((show fC T = w.1 from h) ▸ hC3 T)
        · exact absurd ((show fC T = w.1 from h) ▸ hC1 T) (by rw [h1]; exact hft)
      · rcases w.2 with h3 | ⟨h1, -⟩
        · exact h3 ((show T.1 = w.1 from h) ▸ T.2.2.2)
        · exact absurd ((show T.1 = w.1 from h) ▸ T.2.1) (by rw [h1]; exact hft))
    (by
      intro y
      by_cases h3 : y.1 k₃ = b₃
      · cases h1 : y.1 k₁ <;> cases h2 : y.1 k₂
        · exact Or.inl ⟨Sum.inl ⟨y, h1, h2, h3⟩, rfl⟩
        · exact Or.inr (Or.inr ⟨⟨y, Or.inr ⟨h1, h2⟩⟩, rfl⟩)
        · -- a state with the small circle
          have hsm := hT.small y.1 h1 h2 h3
          cases hv : y.2 (circ y.1 w₀)
          · -- the small circle is labelled `false`: a source of the second matching
            have hA := hT.absorbs₂ h1 h2 h3
            obtain ⟨C, hC, hCy⟩ := exists_coarse hT.surj y hA
            have hCT : C.1 k₁ = true ∧ C.1 k₂ = true ∧ C.1 k₃ = b₃ := by
              rw [hC]
              exact ⟨by rw [update_of_ne hT.ne₁₂, h1], update_self k₂ true y.1,
                by rw [update_of_ne hT.ne₂₃.symm, h3]⟩
            have hlift : SmallLift circ W false C y :=
              ⟨fun w hw => by rw [← (hsm w₀ hw₀ w).2 hw, hv], hCy⟩
            refine Or.inl ⟨Sum.inr ⟨C, hCT⟩, ?_⟩
            refine (hfU ⟨C, hCT⟩).2.unique_fine hT.surj hlift ?_
            rw [(hfU ⟨C, hCT⟩).1]
            show update C.1 k₂ false = y.1
            rw [hC]
            exact update_update_of_eq h2 true
          · -- the small circle is labelled `true`: a target of the first matching
            have hA := hT.absorbs₁ (s := update y.1 k₁ false) (update_self k₁ false y.1)
              (by rw [update_of_ne hT.ne₁₂.symm, h2]) (by rw [update_of_ne hT.ne₁₃.symm, h3])
            have hA' : Absorbs (circ y.1) (circ (update y.1 k₁ false)) W := by
              have e : update (update y.1 k₁ false) k₁ true = y.1 := update_update_of_eq h1 false
              rw [e] at hA
              exact hA
            obtain ⟨C, hC, hCy⟩ := exists_coarse hT.surj y hA'
            have hCT : C.1 k₁ = false ∧ C.1 k₂ = false ∧ C.1 k₃ = b₃ := by
              rw [hC]
              exact ⟨update_self k₁ false y.1, by rw [update_of_ne hT.ne₁₂.symm, h2],
                by rw [update_of_ne hT.ne₁₃.symm, h3]⟩
            have hlift : SmallLift circ W true C y :=
              ⟨fun w hw => by rw [← (hsm w₀ hw₀ w).2 hw, hv], hCy⟩
            refine Or.inr (Or.inl ⟨Sum.inl ⟨C, hCT⟩, ?_⟩)
            refine (hfC ⟨C, hCT⟩).2.unique_fine hT.surj hlift ?_
            rw [(hfC ⟨C, hCT⟩).1]
            show update C.1 k₁ true = y.1
            rw [hC]
            exact update_update_of_eq h1 false
        · exact Or.inr (Or.inl ⟨Sum.inr ⟨y, h1, h2, h3⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨y, Or.inl h3⟩, rfl⟩))
  refine ⟨e, fun T => e1 (Sum.inl T), fun T => ?_, fun T => ?_, fun T => e2 (Sum.inr T), e3⟩
  · rw [e2]
    exact hfC T
  · rw [e1]
    exact hfU T

end Matching

section Incidence

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X}
  {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ} {inc : Gen Circ → Gen Circ → Λ}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}

/-- The sign of a matched pair: the sign of the edge at `k₁` out of the source of a pair of the
first matching, and of the edge at `k₂` into the target of a pair of the second matching. -/
def matchSign (sgn : (ι → Bool) → ι → Λ) (k₁ k₂ k₃ : ι) (b₃ : Bool) :
    Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃ → Λ :=
  Sum.elim (fun T => sgn T.1.1 k₁) (fun T => sgn (update T.1.1 k₂ false) k₂)

/-- The signs of the matched pairs of integer signs, read in a ring. -/
theorem matchSign_intCast {Λ : Type*} [CommRing Λ] (sgn : (ι → Bool) → ι → ℤ) (k₁ k₂ k₃ : ι)
    (b₃ : Bool) (k : Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) :
    ((matchSign sgn k₁ k₂ k₃ b₃ k : ℤ) : Λ) =
      matchSign (fun s c => (sgn s c : Λ)) k₁ k₂ k₃ b₃ k := by
  cases k <;> rfl

/-- The source of a pair of the second matching lies over a state with the small circle. -/
theorem IsTriangleMatching.tgtLift_state (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (T : Tgt Circ k₁ k₂ k₃ b₃) :
    (e (Sum.inl (Sum.inr T))).1 k₁ = true ∧ (e (Sum.inl (Sum.inr T))).1 k₂ = false ∧
      (e (Sum.inl (Sum.inr T))).1 k₃ = b₃ := by
  rw [(hM.tgtLift T).1]
  exact ⟨by rw [update_of_ne hT.ne₁₂, T.2.1], update_self k₂ false T.1.1,
    by rw [update_of_ne hT.ne₂₃.symm, T.2.2.2]⟩

/-- The target of a pair of the first matching lies over a state with the small circle. -/
theorem IsTriangleMatching.srcLift_state (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (T : Src Circ k₁ k₂ k₃ b₃) :
    (e (Sum.inr (Sum.inl (Sum.inl T)))).1 k₁ = true ∧
      (e (Sum.inr (Sum.inl (Sum.inl T)))).1 k₂ = false ∧
      (e (Sum.inr (Sum.inl (Sum.inl T)))).1 k₃ = b₃ := by
  rw [(hM.srcLift T).1]
  exact ⟨update_self k₁ true T.1.1, by rw [update_of_ne hT.ne₁₂.symm, T.2.2.1],
    by rw [update_of_ne hT.ne₁₃.symm, T.2.2.2]⟩

/-- **Matched pairs.**  The incidence number from the source of a matched pair to its target is
the sign of the pair. -/
theorem IsTriangleMatching.inc_matched (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hU : IsUnital m Δ) (k : Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) :
    inc (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) = matchSign sgn k₁ k₂ k₃ b₃ k := by
  rcases k with T | T
  · rw [hM.src T]
    obtain ⟨hF, hL⟩ := hM.srcLift T
    exact inc_split_of_smallLift hI hU (κ := k₁) T.2.1 hF (hT.ms _ _ T.2.1)
      (hT.small _ (update_self k₁ true T.1.1) (by rw [update_of_ne hT.ne₁₂.symm, T.2.2.1])
        (by rw [update_of_ne hT.ne₁₃.symm, T.2.2.2])) hT.pq₁ hL
  · rw [hM.tgt T]
    obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨h1, h2, h3⟩ := hM.tgtLift_state hT T
    have hC : T.1.1 = update (e (Sum.inl (Sum.inr T))).1 k₂ true := by
      rw [hG]
      exact (update_update_of_eq T.2.2.1 false).symm
    have key := inc_merge_of_smallLift hI hU (κ := k₂) h2 hC (hT.ms _ _ h2)
      (hT.small _ h1 h2 h3) hT.pq₂ hK
    rw [hG] at key
    exact key

/-- **No other incidence between matched generators.**  The incidence number from the source of
a matched pair to the target of another matched pair vanishes. -/
theorem IsTriangleMatching.inc_offdiag (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hU : IsUnital m Δ) {k k' : Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃} (hkk' : k ≠ k') :
    inc (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0 := by
  obtain ⟨w₀, hw₀⟩ := hT.nonempty
  rcases k with T | T <;> rcases k' with T' | T'
  · -- a source of the first matching and the target of another pair of the first matching
    rw [hM.src T]
    obtain ⟨hF, hL⟩ := hM.srcLift T'
    by_cases hst : T.1.1 = T'.1.1
    · refine inc_split_eq_zero hI hU (κ := k₁) T.2.1 (hst ▸ hF) (hT.ms _ _ T.2.1)
        (hT.small _ (update_self k₁ true T.1.1) (by rw [update_of_ne hT.ne₁₂.symm, T.2.2.1])
          (by rw [update_of_ne hT.ne₁₃.symm, T.2.2.2])) hT.pq₁ hL.1 fun hL' => hkk' ?_
      have hA : Absorbs (circ (e (Sum.inr (Sum.inl (Sum.inl T')))).1) (circ T.1.1) W := by
        rw [hF, ← hst]
        exact hT.absorbs₁ T.2.1 T.2.2.1 T.2.2.2
      exact congrArg Sum.inl (Subtype.ext (hL'.unique_coarse hT.surj hA hL hst))
    · by_contra h0
      obtain ⟨c, hc, hy⟩ := hI.support _ _ h0
      rw [hF] at hy
      by_cases hck : c = k₁
      · subst hck
        exact hst (eq_of_update_eq hy.symm (T.2.1.trans T'.2.1.symm))
      · have h1 := congrFun hy k₁
        rw [update_self, update_of_ne (Ne.symm hck), T.2.1] at h1
        exact Bool.noConfusion h1
  · -- a source of the first matching and a target of the second: two crossings differ
    rw [hM.src T, hM.tgt T']
    by_contra h0
    obtain ⟨c, hc, hy⟩ := hI.support _ _ h0
    by_cases hck : c = k₁
    · have h2 := congrFun hy k₂
      rw [hck, update_of_ne hT.ne₁₂.symm, T'.2.2.1, T.2.2.1] at h2
      exact Bool.noConfusion h2
    · have h1 := congrFun hy k₁
      rw [update_of_ne (Ne.symm hck), T'.2.1, T.2.1] at h1
      exact Bool.noConfusion h1
  · -- a source of the second matching and a target of the first: the small circle keeps its label
    obtain ⟨hF, hL⟩ := hM.srcLift T'
    obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨hx1, hx2, hx3⟩ := hM.tgtLift_state hT T
    obtain ⟨-, hy2, hy3⟩ := hM.srcLift_state hT T'
    by_contra h0
    obtain ⟨c, hc, hyx⟩ := hI.support _ _ h0
    have hc1 : c ≠ k₁ := by
      rintro rfl
      rw [hx1] at hc
      exact Bool.noConfusion hc
    have hc2 : c ≠ k₂ := by
      rintro rfl
      have h := congrFun hyx c
      rw [update_self, hy2] at h
      exact Bool.noConfusion h
    have hc3 : c ≠ k₃ := by
      rintro rfl
      have h := congrFun hyx c
      rw [update_self, hy3, ← hx3, hc] at h
      exact Bool.noConfusion h
    have hag : Agree circ p q (e (Sum.inl (Sum.inr T))) (e (Sum.inr (Sum.inl (Sum.inl T')))) c := by
      by_contra hna
      exact h0 (hI.of_not_agree _ _ c hc hyx hna)
    have hsm := hT.small _ hx1 hx2 hx3
    obtain ⟨hp, hq⟩ := hT.pq_other c hc1 hc2 hc3
    have h1 := hag w₀ (fun e' => hp ((hsm w₀ hw₀ _).1 e')) (fun e' => hq ((hsm w₀ hw₀ _).1 e'))
    rw [hL.1 w₀ hw₀, hK.1 w₀ hw₀] at h1
    exact Bool.noConfusion h1
  · -- a source of the second matching and the target of another pair of the second matching
    rw [hM.tgt T']
    obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨hx1, hx2, hx3⟩ := hM.tgtLift_state hT T
    have hTs : T.1.1 = update (e (Sum.inl (Sum.inr T))).1 k₂ true := by
      rw [hG]
      exact (update_update_of_eq T.2.2.1 false).symm
    by_cases hst : T'.1.1 = T.1.1
    · refine inc_merge_eq_zero hI hU (κ := k₂) hx2 (hst.trans hTs) (hT.ms _ _ hx2)
        (hT.small _ hx1 hx2 hx3) hT.pq₂ hK.1 fun hK' => hkk' ?_
      have hA : Absorbs (circ (e (Sum.inl (Sum.inr T))).1) (circ T.1.1) W := by
        rw [hTs]
        exact hT.absorbs₂ hx1 hx2 hx3
      exact congrArg Sum.inr (Subtype.ext (hK.unique_coarse hT.surj hA hK' hst.symm))
    · by_contra h0
      obtain ⟨c, hc, hy⟩ := hI.support _ _ h0
      by_cases hck : c = k₂
      · subst hck
        exact hst (hy.trans hTs.symm)
      · have h2 := congrFun hy k₂
        rw [update_of_ne (Ne.symm hck), T'.2.2.1, hx2] at h2
        exact Bool.noConfusion h2

end Incidence

end KhovanovR3


end

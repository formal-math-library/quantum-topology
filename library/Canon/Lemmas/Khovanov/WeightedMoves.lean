/-
The matchings of the Reidemeister moves respect the weights of circles.
-/
import Canon.Lemmas.Khovanov.WeightedMatch
import Canon.Lemmas.Khovanov.BigonMatching
import Canon.Lemmas.KhovanovR3.TriangleCube

/-!
# The moves on cubes with weighted circles

The proofs of the invariance of Khovanov homology match the generators of a cube of circles in
pairs at a curl, a bigon or a triangle and leave generators that correspond to those of the other
cube.  Here the circles carry weights (`Canon/Lemmas/Khovanov/WeightedMatch.lean`): the small
circle of the move has weight zero and the circles away from it keep their weights.  Then every
pair has the same sum over weighted circles, the weighted relabelling operator preserves the
three families of generators and acts alike on both members of the pairs, and it acts alike on
the generators that are left and on those that they correspond to.

## Main results

* `KhovanovB.WeightedCube.Respects`, `KhovanovB.WeightedCube.SameWeights`: the conclusions.
* `KhovanovB.WeightedCube.respects_of_curl_false`, `KhovanovB.WeightedCube.respects_of_curl_true`,
  `KhovanovB.WeightedCube.respects_of_bigon`, `KhovanovB.WeightedCube.respects_of_triangle`:
  the matchings of the moves.
* `KhovanovB.WeightedCube.sameWeights_of_lift`, `KhovanovB.WeightedCube.sameWeights_of_genMatches`:
  the generators that are left.
-/

namespace KhovanovB

namespace WeightedCube

open Function ReidemeisterII CubeFace KhovanovR3

variable {ι ι' X X' Y : Type*} {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {circ' : ∀ s, X' → Circ' s}
  {ε : ∀ s, Circ s → ℤ} {ε' : ∀ s, Circ' s → ℤ}

/-- A division of the generators of a cube into two matched families and a third respects the
weights: matched generators have the same sums over weighted circles, the weighted relabelling
operator joins no generators of different families, and it has the same entries on the two
matched families. -/
structure Respects {K R : Type*} (ε : ∀ s, Circ s → ℤ) (e : K ⊕ K ⊕ R ≃ Gen Circ) : Prop where
  sum_pair : ∀ g : ℤ → Bool → ℤ, (∀ b, g 0 b = 0) → ∀ k,
    ∑ C, g (ε (e (Sum.inl k)).1 C) ((e (Sum.inl k)).2 C) =
      ∑ C, g (ε (e (Sum.inr (Sum.inl k))).1 C) ((e (Sum.inr (Sum.inl k))).2 C)
  lower_pair : ∀ k k', lowerEntry ε (e (Sum.inl k)) (e (Sum.inl k')) =
    lowerEntry ε (e (Sum.inr (Sum.inl k))) (e (Sum.inr (Sum.inl k')))
  inl_mid : ∀ k k', lowerEntry ε (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0
  mid_inl : ∀ k k', lowerEntry ε (e (Sum.inr (Sum.inl k))) (e (Sum.inl k')) = 0
  inl_rest : ∀ k r, lowerEntry ε (e (Sum.inl k)) (e (Sum.inr (Sum.inr r))) = 0
  rest_inl : ∀ r k, lowerEntry ε (e (Sum.inr (Sum.inr r))) (e (Sum.inl k)) = 0
  mid_rest : ∀ k r, lowerEntry ε (e (Sum.inr (Sum.inl k))) (e (Sum.inr (Sum.inr r))) = 0
  rest_mid : ∀ r k, lowerEntry ε (e (Sum.inr (Sum.inr r))) (e (Sum.inr (Sum.inl k))) = 0

/-- Two families of generators with the same index have the same sums over weighted circles and
the same entries of the weighted relabelling operator. -/
structure SameWeights {R : Type*} (ε : ∀ s, Circ s → ℤ) (ε' : ∀ s, Circ' s → ℤ) (a : R → Gen Circ)
    (a' : R → Gen Circ') : Prop where
  sum : ∀ g : ℤ → Bool → ℤ, (∀ b, g 0 b = 0) → ∀ r,
    ∑ C, g (ε' (a' r).1 C) ((a' r).2 C) = ∑ C, g (ε (a r).1 C) ((a r).2 C)
  lower : ∀ r r', lowerEntry ε' (a' r) (a' r') = lowerEntry ε (a r) (a r')

section Criteria

variable {φ : Y → X} {φ' : Y → X'} {O : Set X'}

/-- The weighted relabelling operator has the same entry on two pairs of generators that lie
over each other. -/
theorem lowerEntry_eq_of_over {x y : Gen Circ} {x' y' : Gen Circ'} {v : Bool}
    (hst : y'.1 = x'.1 ↔ y.1 = x.1)
    (hC : Corr φ φ' O (circ x.1) (circ' x'.1) (ε x.1) (ε' x'.1))
    (hx : Over φ φ' O circ circ' v x x') (hy : Over φ φ' O circ circ' v y y') :
    lowerEntry ε' x' y' = lowerEntry ε x y := by
  by_cases h : y.1 = x.1
  · obtain ⟨s, lx⟩ := x
    obtain ⟨t, ly⟩ := y
    obtain ⟨s', lx'⟩ := x'
    obtain ⟨t', ly'⟩ := y'
    have h' := hst.2 h
    dsimp only at h h'
    subst h
    subst h'
    exact hC.lowerEntry_eq hx hy
  · rw [lowerEntry_eq_zero_of_state h, lowerEntry_eq_zero_of_state fun h' => h (hst.1 h')]

omit [∀ s, Fintype (Circ' s)] in
/-- The weighted relabelling operator joins no two generators whose labels differ at a circle of
weight zero. -/
theorem lowerEntry_eq_zero_of_point {x y : Gen Circ} (z : X) (h0 : ε x.1 (circ x.1 z) = 0)
    (hne : y.2 (circ y.1 z) ≠ x.2 (circ x.1 z)) : lowerEntry ε x y = 0 := by
  by_cases h : y.1 = x.1
  · obtain ⟨s, lx⟩ := x
    obtain ⟨t, ly⟩ := y
    dsimp only at h
    subst h
    exact lowerEntry_eq_zero_of_label h0 hne
  · exact lowerEntry_eq_zero_of_state h

omit [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)] in
/-- A smoothing with a small circle of weight zero corresponds to the smoothing in which that
circle is absorbed, when the other circles keep their weights. -/
theorem corr_of_absorbs {s t : ι → Bool} {W : Set X} (hs : Surjective (circ s))
    (ht : Surjective (circ t)) (hA : Absorbs (circ t) (circ s) W)
    (hzero : ∀ w ∈ W, ε t (circ t w) = 0)
    (hw : ∀ z, z ∉ W → ε t (circ t z) = ε s (circ s z)) :
    Corr (fun z : {z // z ∉ W} => z.1) (fun z : {z // z ∉ W} => z.1) W (circ s) (circ t) (ε s)
      (ε t) where
  surj a := by
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨Z, hZ, hZa⟩ := hA.absorb
    by_cases hx : x ∈ W
    · exact ⟨⟨Z, hZ⟩, (hZa x hx).symm⟩
    · exact ⟨⟨x, hx⟩, rfl⟩
  surj' a := by
    obtain ⟨x, rfl⟩ := ht a
    by_cases hx : x ∈ W
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
  iff y₁ y₂ := (hA.same _ y₁.2 _ y₂.2).symm
  sep o ho y h := y.2 ((hA.small o ho _).1 h)
  weight y := hw _ y.2
  zero := hzero

omit [∀ s, Fintype (Circ s)] in
/-- A generator with a small circle lies over the generator in which it is absorbed. -/
theorem over_of_smallLift {W : Set X} {v : Bool} {C F : Gen Circ}
    (h : SmallLift circ W v C F) :
    Over (fun z : {z // z ∉ W} => z.1) (fun z : {z // z ∉ W} => z.1) W circ circ v C F :=
  ⟨fun y => h.2 _ y.2, h.1⟩

end Criteria

section Face

variable [DecidableEq ι] [DecidableEq ι'] {p q : ι → X} {p' q' : ι' → X'} {j : ι → ι'}
  {ext : (ι → Bool) → ι' → Bool} {φ : X → X'} {O : Set X'}

omit [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)] in
/-- The states of a face correspond to those of the small cube. -/
theorem corr_of_isFace (hF : IsFace circ p q circ' p' q' j ext φ O) (s : ι → Bool)
    (hw : ∀ x, ε' (ext s) (circ' (ext s) (φ x)) = ε s (circ s x))
    (hzero : ∀ o ∈ O, ε' (ext s) (circ' (ext s) o) = 0) :
    Corr id φ O (circ s) (circ' (ext s)) (ε s) (ε' (ext s)) where
  surj := hF.surj s
  surj' a := by
    obtain ⟨x, rfl⟩ := hF.surj' s a
    by_cases hx : x ∈ O
    · exact Or.inl ⟨x, hx, rfl⟩
    · obtain ⟨y, hy⟩ := hF.cover s x hx
      exact Or.inr ⟨y, hy.symm⟩
  iff := hF.iff s
  sep o ho y := hF.circ_ne s ho y
  weight := hw
  zero := hzero

omit [DecidableEq ι] [DecidableEq ι'] [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)] in
/-- A lift lies over the generator of the small cube. -/
theorem over_of_lift {ℓ : Bool} {x : Gen Circ} {x' : Gen Circ'}
    (h : Lift circ circ' ext φ O ℓ x x') : Over id φ O circ circ' ℓ x x' :=
  ⟨h.2.1, h.2.2⟩

/-- **The generators of a face.**  The lifts of the generators of a small cube to a face have
the same weighted sums and the same entries of the weighted relabelling operator, when the
circles keep their weights and the spectator has weight zero. -/
theorem sameWeights_of_lift (hF : IsFace circ p q circ' p' q' j ext φ O)
    (hw : ∀ s x, ε' (ext s) (circ' (ext s) (φ x)) = ε s (circ s x))
    (hzero : ∀ s, ∀ o ∈ O, ε' (ext s) (circ' (ext s) o) = 0) {R : Type*} {ℓ : Bool}
    {a : R → Gen Circ} {a' : R → Gen Circ'} (h : ∀ r, Lift circ circ' ext φ O ℓ (a r) (a' r)) :
    SameWeights ε ε' a a' where
  sum g hg r := by
    have hC := corr_of_isFace (ε := ε) (ε' := ε') hF (a r).1 (hw _) (hzero _)
    rw [← (h r).1] at hC
    exact hC.sum_eq (over_of_lift (h r)) g hg
  lower r r' := by
    have hC := corr_of_isFace (ε := ε) (ε' := ε') hF (a r).1 (hw _) (hzero _)
    rw [← (h r).1] at hC
    refine lowerEntry_eq_of_over ?_ hC (over_of_lift (h r)) (over_of_lift (h r'))
    rw [(h r).1, (h r').1]
    exact hF.ext_injective.eq_iff

end Face

/-- **Generators that correspond along common points.**  Generators of two cubes that correspond
along common points have the same weighted sums and the same entries of the weighted
relabelling operator, when the circles through common points have the same weights and the
correspondence of states is injective. -/
theorem sameWeights_of_genMatches {φ : Y → X} {φ' : Y → X'} (hsurj : ∀ s, Surjective (circ s))
    (hsurj' : ∀ s, Surjective (circ' s)) {R : Type*} {a : R → Gen Circ} {a' : R → Gen Circ'}
    (h : ∀ r, GenMatches φ φ' circ circ' (a r) (a' r))
    (hst : ∀ r r', (a' r').1 = (a' r).1 ↔ (a r').1 = (a r).1)
    (hw : ∀ r y, ε' (a' r).1 (circ' (a' r).1 (φ' y)) = ε (a r).1 (circ (a r).1 (φ y))) :
    SameWeights ε ε' a a' := by
  have hC : ∀ r, Corr φ φ' ∅ (circ (a r).1) (circ' (a' r).1) (ε (a r).1) (ε' (a' r).1) := fun r =>
    { surj := fun c => by
        obtain ⟨x, rfl⟩ := hsurj _ c
        obtain ⟨y, hy⟩ := (h r).1.cover x
        exact ⟨y, hy.symm⟩
      surj' := fun c => by
        obtain ⟨x, rfl⟩ := hsurj' _ c
        obtain ⟨y, hy⟩ := (h r).1.cover' x
        exact Or.inr ⟨y, hy.symm⟩
      iff := fun y₁ y₂ => ((h r).1.iff y₁ y₂).symm
      sep := fun o ho => absurd ho (Set.notMem_empty o)
      weight := hw r
      zero := fun o ho => absurd ho (Set.notMem_empty o) }
  have hO : ∀ r, Over φ φ' ∅ circ circ' false (a r) (a' r) := fun r =>
    ⟨(h r).2, fun o ho => absurd ho (Set.notMem_empty o)⟩
  exact ⟨fun g hg r => (hC r).sum_eq (hO r) g hg,
    fun r r' => lowerEntry_eq_of_over (hst r r') (hC r) (hO r) (hO r')⟩

section Curl

variable [DecidableEq ι] [DecidableEq ι'] {p q : ι → X} {p' q' : ι' → X'} {j : ι → ι'}
  {κ : ι'} {ext : Bool → (ι → Bool) → ι' → Bool} {φ : X → X'} {W : Set X'} {Z : X'} {b : Bool}

omit [∀ s, Fintype (Circ s)] in
/-- Lifts to the two resolutions of a curl are joined by no relabelling. -/
theorem lowerEntry_eq_zero_of_curl (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    {O O' : Set X'} {ℓ ℓ' t t' : Bool} (ht : t' ≠ t) {k k' : Gen Circ} {x y : Gen Circ'}
    (hx : Lift circ circ' (ext t) φ O ℓ k x) (hy : Lift circ circ' (ext t') φ O' ℓ' k' y) :
    lowerEntry ε' x y = 0 := by
  refine lowerEntry_eq_zero_of_state fun h => ht ?_
  have h' := congrFun h κ
  rwa [hx.1, hy.1, hC.ext_κ, hC.ext_κ] at h'

omit [∀ s, Fintype (Circ s)] in
/-- Lifts that label the small circle of a curl differently are joined by no relabelling. -/
theorem lowerEntry_eq_zero_of_curl_label (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hzero : ∀ s, ∀ w ∈ W, ε' (ext b s) (circ' (ext b s) w) = 0) {ℓ ℓ' : Bool} (hℓ : ℓ' ≠ ℓ)
    {k k' : Gen Circ} {x y : Gen Circ'} (hx : Lift circ circ' (ext b) φ W ℓ k x)
    (hy : Lift circ circ' (ext b) φ W ℓ' k' y) : lowerEntry ε' x y = 0 := by
  obtain ⟨w, hw⟩ := hC.nonempty
  refine lowerEntry_eq_zero_of_point (circ := circ') w ?_ ?_
  · rw [hx.1]
    exact hzero _ w hw
  · rw [hy.2.2 w hw, hx.2.2 w hw]
    exact hℓ

variable (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
  CubeCommutes.MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))

include hMS'

/-- The two families matched at a curl agree in the weights. -/
theorem sameWeights_of_curl (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hw : ∀ t s x, ε' (ext t s) (circ' (ext t s) (φ x)) = ε s (circ s x))
    (hzero : ∀ s, ∀ w ∈ W, ε' (ext b s) (circ' (ext b s) w) = 0) {R : Type*} {ℓ ℓ' : Bool}
    {a : R → Gen Circ} {x y : R → Gen Circ'}
    (hx : ∀ r, Lift circ circ' (ext b) φ W ℓ (a r) (x r))
    (hy : ∀ r, Lift circ circ' (ext (!b)) φ ∅ ℓ' (a r) (y r)) :
    SameWeights ε' ε' x y := by
  have h1 := sameWeights_of_lift (ε := ε) (ε' := ε') (hC.faceO hMS') (hw b) hzero hx
  have h2 := sameWeights_of_lift (ε := ε) (ε' := ε') hC.face (hw (!b))
    (fun _ o ho => absurd ho (Set.notMem_empty o)) hy
  exact ⟨fun g hg r => (h2.sum g hg r).trans (h1.sum g hg r).symm,
    fun r r' => (h2.lower r r').trans (h1.lower r r').symm⟩

/-- **A curl whose small circle appears for the resolution `false`.**  The matching respects the
weights. -/
theorem respects_of_curl_false (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z false)
    (hw : ∀ t s x, ε' (ext t s) (circ' (ext t s) (φ x)) = ε s (circ s x))
    (hzero : ∀ s, ∀ w ∈ W, ε' (ext false s) (circ' (ext false s) w) = 0)
    (e : Gen Circ ⊕ Gen Circ ⊕ Gen Circ ≃ Gen Circ')
    (h₁ : ∀ k, Lift circ circ' (ext false) φ W false k (e (Sum.inl k)))
    (h₂ : ∀ k, Lift circ circ' (ext true) φ ∅ false k (e (Sum.inr (Sum.inl k))))
    (h₃ : ∀ r, Lift circ circ' (ext false) φ W true r (e (Sum.inr (Sum.inr r)))) :
    Respects ε' e := by
  have h := sameWeights_of_curl (ε := ε) hMS' hC hw hzero h₁ h₂
  exact
    { sum_pair := fun g hg k => (h.sum g hg k).symm
      lower_pair := fun k k' => (h.lower k k').symm
      inl_mid := fun k k' => lowerEntry_eq_zero_of_curl hC (by decide) (h₁ k) (h₂ k')
      mid_inl := fun k k' => lowerEntry_eq_zero_of_curl hC (by decide) (h₂ k) (h₁ k')
      inl_rest := fun k r =>
        lowerEntry_eq_zero_of_curl_label hC hzero (by decide) (h₁ k) (h₃ r)
      rest_inl := fun r k =>
        lowerEntry_eq_zero_of_curl_label hC hzero (by decide) (h₃ r) (h₁ k)
      mid_rest := fun k r => lowerEntry_eq_zero_of_curl hC (by decide) (h₂ k) (h₃ r)
      rest_mid := fun r k => lowerEntry_eq_zero_of_curl hC (by decide) (h₃ r) (h₂ k) }

/-- **A curl whose small circle appears for the resolution `true`.**  The matching respects the
weights. -/
theorem respects_of_curl_true (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z true)
    (hw : ∀ t s x, ε' (ext t s) (circ' (ext t s) (φ x)) = ε s (circ s x))
    (hzero : ∀ s, ∀ w ∈ W, ε' (ext true s) (circ' (ext true s) w) = 0)
    (e : Gen Circ ⊕ Gen Circ ⊕ Gen Circ ≃ Gen Circ')
    (h₁ : ∀ k, Lift circ circ' (ext false) φ ∅ false k (e (Sum.inl k)))
    (h₂ : ∀ k, Lift circ circ' (ext true) φ W true k (e (Sum.inr (Sum.inl k))))
    (h₃ : ∀ r, Lift circ circ' (ext true) φ W false r (e (Sum.inr (Sum.inr r)))) :
    Respects ε' e := by
  have h := sameWeights_of_curl (ε := ε) hMS' hC hw hzero h₂ h₁
  exact
    { sum_pair := fun g hg k => h.sum g hg k
      lower_pair := fun k k' => h.lower k k'
      inl_mid := fun k k' => lowerEntry_eq_zero_of_curl hC (by decide) (h₁ k) (h₂ k')
      mid_inl := fun k k' => lowerEntry_eq_zero_of_curl hC (by decide) (h₂ k) (h₁ k')
      inl_rest := fun k r => lowerEntry_eq_zero_of_curl hC (by decide) (h₁ k) (h₃ r)
      rest_inl := fun r k => lowerEntry_eq_zero_of_curl hC (by decide) (h₃ r) (h₁ k)
      mid_rest := fun k r =>
        lowerEntry_eq_zero_of_curl_label hC hzero (by decide) (h₂ k) (h₃ r)
      rest_mid := fun r k =>
        lowerEntry_eq_zero_of_curl_label hC hzero (by decide) (h₃ r) (h₂ k) }

end Curl

section SmallCircle

variable {W : Set X}

/-- A generator with a small circle of weight zero and the generator in which it is absorbed
have the same weighted sums. -/
theorem sum_eq_of_smallLift (hsurj : ∀ s, Surjective (circ s)) {v : Bool} {C F : Gen Circ}
    (hA : Absorbs (circ F.1) (circ C.1) W) (hzero : ∀ w ∈ W, ε F.1 (circ F.1 w) = 0)
    (hw : ∀ z, z ∉ W → ε F.1 (circ F.1 z) = ε C.1 (circ C.1 z)) (h : SmallLift circ W v C F)
    (g : ℤ → Bool → ℤ) (hg : ∀ b, g 0 b = 0) :
    ∑ D, g (ε F.1 D) (F.2 D) = ∑ D, g (ε C.1 D) (C.2 D) :=
  (corr_of_absorbs (hsurj _) (hsurj _) hA hzero hw).sum_eq (over_of_smallLift h) g hg

/-- The weighted relabelling operator has the same entries on generators with a small circle and
on those in which it is absorbed. -/
theorem lowerEntry_eq_of_smallLift (hsurj : ∀ s, Surjective (circ s)) {v : Bool}
    {C F C' F' : Gen Circ} (hst : F'.1 = F.1 ↔ C'.1 = C.1)
    (hA : Absorbs (circ F.1) (circ C.1) W) (hzero : ∀ w ∈ W, ε F.1 (circ F.1 w) = 0)
    (hw : ∀ z, z ∉ W → ε F.1 (circ F.1 z) = ε C.1 (circ C.1 z)) (h : SmallLift circ W v C F)
    (h' : SmallLift circ W v C' F') : lowerEntry ε F F' = lowerEntry ε C C' :=
  lowerEntry_eq_of_over hst (corr_of_absorbs (hsurj _) (hsurj _) hA hzero hw)
    (over_of_smallLift h) (over_of_smallLift h')

end SmallCircle

section Bigon

variable [DecidableEq ι] [DecidableEq ι'] {φ : X → X'} {p q : ι → X} {p' q' : ι' → X'}
  {j : ι → ι'} {ext : (ι → Bool) → ι' → Bool} {a b : ι'} {W : Set X'} {A B : X'}

omit [∀ s, Fintype (Circ s)] [DecidableEq ι] in
/-- **A bigon.**  The matching of a bigon respects the weights, when in the states with the
small circle this circle has weight zero and the other circles have the weights that they have
after either of the two changes of resolution that absorb it. -/
theorem respects_of_bigon (hB : IsBigon circ' p' q' a b W A B)
    (hFa : ∀ s, ext s a = false) (hFb : ∀ s, ext s b = true)
    (hzero : ∀ s, s a = true → s b = false → ∀ w ∈ W, ε' s (circ' s w) = 0)
    (hwa : ∀ s, s a = true → s b = false → ∀ z, z ∉ W →
      ε' s (circ' s z) = ε' (update s a false) (circ' (update s a false) z))
    (hwb : ∀ s, s a = true → s b = false → ∀ z, z ∉ W →
      ε' s (circ' s z) = ε' (update s b true) (circ' (update s b true) z))
    (e : ({T : Gen Circ' // T.1 a = false ∧ T.1 b = false} ⊕
          {T : Gen Circ' // T.1 a = true ∧ T.1 b = true}) ⊕
        ({T : Gen Circ' // T.1 a = false ∧ T.1 b = false} ⊕
          {T : Gen Circ' // T.1 a = true ∧ T.1 b = true}) ⊕ Gen Circ ≃ Gen Circ')
    (h₀ : ∀ T, e (Sum.inl (Sum.inl T)) = T.1)
    (hU : ∀ T, UnitLift circ' a b W T.1 (e (Sum.inl (Sum.inr T))))
    (hK : ∀ T, CounitLift circ' a b W T.1 (e (Sum.inr (Sum.inl (Sum.inl T)))))
    (h₁ : ∀ T, e (Sum.inr (Sum.inl (Sum.inr T))) = T.1)
    (hR : ∀ r, Lift circ circ' ext φ ∅ false r (e (Sum.inr (Sum.inr r)))) :
    Respects ε' e := by
  have hAU : ∀ {S T : Gen Circ'}, UnitLift circ' a b W T S →
      Absorbs (circ' S.1) (circ' T.1) W ∧
        (∀ z, z ∉ W → ε' S.1 (circ' S.1 z) = ε' T.1 (circ' T.1 z)) ∧
        (∀ w ∈ W, ε' S.1 (circ' S.1 w) = 0) ∧ SmallLift circ' W false T S := by
    intro S T h
    obtain ⟨ha, hb, hT, hW, hN⟩ := h
    rw [hT]
    exact ⟨⟨hB.small _ ha hb, hB.same_b _ ha hb, B, hB.B_notMem, hB.absorb_b _ ha hb⟩,
      hwb _ ha hb, hzero _ ha hb, hW, hN⟩
  have hAK : ∀ {S T : Gen Circ'}, CounitLift circ' a b W T S →
      Absorbs (circ' S.1) (circ' T.1) W ∧
        (∀ z, z ∉ W → ε' S.1 (circ' S.1 z) = ε' T.1 (circ' T.1 z)) ∧
        (∀ w ∈ W, ε' S.1 (circ' S.1 w) = 0) ∧ SmallLift circ' W true T S := by
    intro S T h
    obtain ⟨ha, hb, hT, hW, hN⟩ := h
    rw [hT]
    exact ⟨⟨hB.small _ ha hb, hB.same_a _ ha hb, A, hB.A_notMem, hB.absorb_a _ ha hb⟩,
      hwa _ ha hb, hzero _ ha hb, hW, hN⟩
  have hstU : ∀ T T', (e (Sum.inl (Sum.inr T'))).1 = (e (Sum.inl (Sum.inr T))).1 ↔
      T'.1.1 = T.1.1 := by
    intro T T'
    constructor
    · intro h
      rw [(hU T).2.2.1, (hU T').2.2.1, h]
    · intro h
      exact eq_of_update_eq (((hU T').2.2.1.symm.trans h).trans (hU T).2.2.1)
        ((hU T').2.1.trans (hU T).2.1.symm)
  have hstK : ∀ T T', (e (Sum.inr (Sum.inl (Sum.inl T')))).1 =
      (e (Sum.inr (Sum.inl (Sum.inl T)))).1 ↔ T'.1.1 = T.1.1 := by
    intro T T'
    constructor
    · intro h
      rw [(hK T).2.2.1, (hK T').2.2.1, h]
    · intro h
      exact eq_of_update_eq (((hK T').2.2.1.symm.trans h).trans (hK T).2.2.1)
        ((hK T').1.trans (hK T).1.symm)
  -- generators over states that differ at `a` or at `b` are not joined
  have hne : ∀ (c : ι') (x y : Gen Circ') (v w : Bool), x.1 c = v → y.1 c = w → w ≠ v →
      lowerEntry ε' x y = 0 := by
    intro c x y v w hx hy hvw
    refine lowerEntry_eq_zero_of_state fun h => hvw ?_
    rw [← hx, ← hy, h]
  have hft : false ≠ true := Bool.noConfusion
  have htf : true ≠ false := Bool.noConfusion
  have hUa := fun T => (hU T).1
  have hUb := fun T => (hU T).2.1
  have hKa := fun T => (hK T).1
  have hKb := fun T => (hK T).2.1
  have hRa : ∀ r, (e (Sum.inr (Sum.inr r))).1 a = false := fun r => by rw [(hR r).1]; exact hFa _
  have hRb : ∀ r, (e (Sum.inr (Sum.inr r))).1 b = true := fun r => by rw [(hR r).1]; exact hFb _
  obtain ⟨w₀, hw₀⟩ := hB.nonempty
  refine ⟨fun g hg k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases k with T | T
    · obtain ⟨hA, hw', hz, hS⟩ := hAK (hK T)
      rw [h₀ T]
      exact (sum_eq_of_smallLift hB.surj hA hz hw' hS g hg).symm
    · obtain ⟨hA, hw', hz, hS⟩ := hAU (hU T)
      rw [h₁ T]
      exact sum_eq_of_smallLift hB.surj hA hz hw' hS g hg
  · rintro (T | T) (T' | T')
    · obtain ⟨hA, hw', hz, hS⟩ := hAK (hK T)
      rw [h₀ T, h₀ T']
      exact (lowerEntry_eq_of_smallLift hB.surj (hstK T T') hA hz hw' hS
        (hAK (hK T')).2.2.2).symm
    · rw [h₀ T, h₁ T', hne a _ _ _ _ T.2.1 (hUa T') htf, hne b _ _ _ _ (hKb T) T'.2.2 htf]
    · rw [h₁ T, h₀ T', hne a _ _ _ _ (hUa T) T'.2.1 hft, hne b _ _ _ _ T.2.2 (hKb T') hft]
    · obtain ⟨hA, hw', hz, hS⟩ := hAU (hU T)
      rw [h₁ T, h₁ T']
      exact lowerEntry_eq_of_smallLift hB.surj (hstU T T') hA hz hw' hS (hAU (hU T')).2.2.2
  · rintro (T | T) (T' | T')
    · rw [h₀ T]; exact hne a _ _ _ _ T.2.1 (hKa T') htf
    · rw [h₀ T, h₁ T']; exact hne a _ _ _ _ T.2.1 T'.2.1 htf
    · refine lowerEntry_eq_zero_of_point (circ := circ') w₀ (hzero _ (hUa T) (hUb T) w₀ hw₀) ?_
      rw [(hU T).2.2.2.1 w₀ hw₀, (hK T').2.2.2.1 w₀ hw₀]
      exact htf
    · rw [h₁ T']; exact hne b _ _ _ _ (hUb T) T'.2.2 htf
  · rintro (T | T) (T' | T')
    · rw [h₀ T']; exact hne a _ _ _ _ (hKa T) T'.2.1 hft
    · refine lowerEntry_eq_zero_of_point (circ := circ') w₀ (hzero _ (hKa T) (hKb T) w₀ hw₀) ?_
      rw [(hK T).2.2.2.1 w₀ hw₀, (hU T').2.2.2.1 w₀ hw₀]
      exact hft
    · rw [h₁ T, h₀ T']; exact hne a _ _ _ _ T.2.1 T'.2.1 hft
    · rw [h₁ T]; exact hne b _ _ _ _ T.2.2 (hUb T') hft
  · rintro (T | T) r
    · rw [h₀ T]; exact hne b _ _ _ _ T.2.2 (hRb r) htf
    · exact hne a _ _ _ _ (hUa T) (hRa r) hft
  · rintro r (T | T)
    · rw [h₀ T]; exact hne b _ _ _ _ (hRb r) T.2.2 hft
    · exact hne a _ _ _ _ (hRa r) (hUa T) htf
  · rintro (T | T) r
    · exact hne a _ _ _ _ (hKa T) (hRa r) hft
    · rw [h₁ T]; exact hne a _ _ _ _ T.2.1 (hRa r) hft
  · rintro r (T | T)
    · exact hne a _ _ _ _ (hRa r) (hKa T) htf
    · rw [h₁ T]; exact hne a _ _ _ _ (hRa r) T.2.1 htf

end Bigon

section Triangle

variable [DecidableEq ι] {p q : ι → X} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X}

/-- **A triangle.**  The matching of a cube with a triangle respects the weights, when in the
states with the small circle this circle has weight zero and the other circles have the weights
that they have after either of the two changes of resolution that absorb it. -/
theorem respects_of_triangle (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (hzero : ∀ s, s k₁ = true → s k₂ = false → s k₃ = b₃ → ∀ w ∈ W, ε s (circ s w) = 0)
    (hw₁ : ∀ s, s k₁ = true → s k₂ = false → s k₃ = b₃ → ∀ z, z ∉ W →
      ε s (circ s z) = ε (update s k₁ false) (circ (update s k₁ false) z))
    (hw₂ : ∀ s, s k₁ = true → s k₂ = false → s k₃ = b₃ → ∀ z, z ∉ W →
      ε s (circ s z) = ε (update s k₂ true) (circ (update s k₂ true) z))
    {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
      (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
    (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e) : Respects ε e := by
  have hne : ∀ (c : ι) (x y : Gen Circ) (v w : Bool), x.1 c = v → y.1 c = w → w ≠ v →
      lowerEntry ε x y = 0 := by
    intro c x y v w hx hy hvw
    refine lowerEntry_eq_zero_of_state fun h => hvw ?_
    rw [← hx, ← hy, h]
  have hft : false ≠ true := Bool.noConfusion
  have htf : true ≠ false := Bool.noConfusion
  -- the states of the lifts
  have hS : ∀ T, (e (Sum.inr (Sum.inl (Sum.inl T)))).1 k₁ = true ∧
      (e (Sum.inr (Sum.inl (Sum.inl T)))).1 k₂ = false ∧
      (e (Sum.inr (Sum.inl (Sum.inl T)))).1 k₃ = b₃ := fun T => by
    rw [(hM.srcLift T).1]
    exact ⟨update_self k₁ true T.1.1, by rw [update_of_ne hT.ne₁₂.symm, T.2.2.1],
      by rw [update_of_ne hT.ne₁₃.symm, T.2.2.2]⟩
  have hG := hM.tgtLift_state hT
  have hSst : ∀ T : Src Circ k₁ k₂ k₃ b₃,
      T.1.1 = update (e (Sum.inr (Sum.inl (Sum.inl T)))).1 k₁ false := fun T => by
    rw [(hM.srcLift T).1, update_idem, update_eq_self_iff.2 T.2.1.symm]
  have hGst : ∀ T : Tgt Circ k₁ k₂ k₃ b₃,
      T.1.1 = update (e (Sum.inl (Sum.inr T))).1 k₂ true := fun T => by
    rw [(hM.tgtLift T).1, update_idem, update_eq_self_iff.2 T.2.2.1.symm]
  have hAS : ∀ T : Src Circ k₁ k₂ k₃ b₃,
      Absorbs (circ (e (Sum.inr (Sum.inl (Sum.inl T)))).1) (circ T.1.1) W := fun T => by
    rw [(hM.srcLift T).1]
    exact hT.absorbs₁ T.2.1 T.2.2.1 T.2.2.2
  have hAG : ∀ T : Tgt Circ k₁ k₂ k₃ b₃,
      Absorbs (circ (e (Sum.inl (Sum.inr T))).1) (circ T.1.1) W := fun T => by
    rw [hGst T]
    exact hT.absorbs₂ (hG T).1 (hG T).2.1 (hG T).2.2
  have hwS : ∀ (T : Src Circ k₁ k₂ k₃ b₃) z, z ∉ W →
      ε (e (Sum.inr (Sum.inl (Sum.inl T)))).1 (circ (e (Sum.inr (Sum.inl (Sum.inl T)))).1 z) =
        ε T.1.1 (circ T.1.1 z) := fun T z hz => by
    rw [hSst T]
    exact hw₁ _ (hS T).1 (hS T).2.1 (hS T).2.2 z hz
  have hwG : ∀ (T : Tgt Circ k₁ k₂ k₃ b₃) z, z ∉ W →
      ε (e (Sum.inl (Sum.inr T))).1 (circ (e (Sum.inl (Sum.inr T))).1 z) =
        ε T.1.1 (circ T.1.1 z) := fun T z hz => by
    rw [hGst T]
    exact hw₂ _ (hG T).1 (hG T).2.1 (hG T).2.2 z hz
  obtain ⟨w₀, hw₀⟩ := hT.nonempty
  refine ⟨fun g hg k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases k with T | T
    · rw [hM.src T]
      exact (sum_eq_of_smallLift hT.surj (hAS T) (hzero _ (hS T).1 (hS T).2.1 (hS T).2.2)
        (hwS T) (hM.srcLift T).2 g hg).symm
    · rw [hM.tgt T]
      exact sum_eq_of_smallLift hT.surj (hAG T) (hzero _ (hG T).1 (hG T).2.1 (hG T).2.2)
        (hwG T) (hM.tgtLift T).2 g hg
  · rintro (T | T) (T' | T')
    · rw [hM.src T, hM.src T']
      refine (lowerEntry_eq_of_smallLift hT.surj ⟨fun h => ?_, fun h => ?_⟩ (hAS T)
        (hzero _ (hS T).1 (hS T).2.1 (hS T).2.2) (hwS T) (hM.srcLift T).2
        (hM.srcLift T').2).symm
      · rw [hSst T, hSst T', h]
      · rw [(hM.srcLift T).1, (hM.srcLift T').1, h]
    · rw [hM.src T, hM.tgt T', hne k₁ _ _ _ _ T.2.1 (hG T').1 htf,
        hne k₂ _ _ _ _ (hS T).2.1 T'.2.2.1 htf]
    · rw [hM.tgt T, hM.src T', hne k₁ _ _ _ _ (hG T).1 T'.2.1 hft,
        hne k₂ _ _ _ _ T.2.2.1 (hS T').2.1 hft]
    · rw [hM.tgt T, hM.tgt T']
      refine lowerEntry_eq_of_smallLift hT.surj ⟨fun h => ?_, fun h => ?_⟩ (hAG T)
        (hzero _ (hG T).1 (hG T).2.1 (hG T).2.2) (hwG T) (hM.tgtLift T).2 (hM.tgtLift T').2
      · rw [hGst T, hGst T', h]
      · rw [(hM.tgtLift T).1, (hM.tgtLift T').1, h]
  · rintro (T | T) (T' | T')
    · rw [hM.src T]; exact hne k₁ _ _ _ _ T.2.1 (hS T').1 htf
    · rw [hM.src T, hM.tgt T']; exact hne k₁ _ _ _ _ T.2.1 T'.2.1 htf
    · refine lowerEntry_eq_zero_of_point (circ := circ) w₀
        (hzero _ (hG T).1 (hG T).2.1 (hG T).2.2 w₀ hw₀) ?_
      rw [(hM.tgtLift T).2.1 w₀ hw₀, (hM.srcLift T').2.1 w₀ hw₀]
      exact htf
    · rw [hM.tgt T']; exact hne k₂ _ _ _ _ (hG T).2.1 T'.2.2.1 htf
  · rintro (T | T) (T' | T')
    · rw [hM.src T']; exact hne k₁ _ _ _ _ (hS T).1 T'.2.1 hft
    · refine lowerEntry_eq_zero_of_point (circ := circ) w₀
        (hzero _ (hS T).1 (hS T).2.1 (hS T).2.2 w₀ hw₀) ?_
      rw [(hM.srcLift T).2.1 w₀ hw₀, (hM.tgtLift T').2.1 w₀ hw₀]
      exact hft
    · rw [hM.tgt T, hM.src T']; exact hne k₁ _ _ _ _ T.2.1 T'.2.1 hft
    · rw [hM.tgt T]; exact hne k₂ _ _ _ _ T.2.2.1 (hG T').2.1 hft
  all_goals
    have hR : ∀ (r : Rest Circ k₁ k₂ k₃ b₃) (x : Gen Circ) (v₁ v₂ : Bool), x.1 k₁ = v₁ →
        x.1 k₂ = v₂ → x.1 k₃ = b₃ → (v₁ = true ∨ v₂ = false) →
        r.1.1 ≠ x.1 := by
      intro r x v₁ v₂ h1 h2 h3 hv h
      rcases r.2 with hr | ⟨hr1, hr2⟩
      · exact hr (h ▸ h3)
      · rcases hv with rfl | rfl
        · exact hft ((h ▸ hr1 : x.1 k₁ = false).symm.trans h1)
        · exact hft (h2.symm.trans (h ▸ hr2 : x.1 k₂ = true))
  · rintro (T | T) r
    · rw [hM.src T, hM.rest r]
      exact lowerEntry_eq_zero_of_state (hR r _ _ _ T.2.1 T.2.2.1 T.2.2.2 (Or.inr rfl))
    · rw [hM.rest r]
      exact lowerEntry_eq_zero_of_state (hR r _ _ _ (hG T).1 (hG T).2.1 (hG T).2.2 (Or.inl rfl))
  · rintro r (T | T)
    · rw [hM.src T, hM.rest r]
      exact lowerEntry_eq_zero_of_state (hR r _ _ _ T.2.1 T.2.2.1 T.2.2.2 (Or.inr rfl)).symm
    · rw [hM.rest r]
      exact lowerEntry_eq_zero_of_state
        (hR r _ _ _ (hG T).1 (hG T).2.1 (hG T).2.2 (Or.inl rfl)).symm
  · rintro (T | T) r
    · rw [hM.rest r]
      exact lowerEntry_eq_zero_of_state (hR r _ _ _ (hS T).1 (hS T).2.1 (hS T).2.2 (Or.inl rfl))
    · rw [hM.tgt T, hM.rest r]
      exact lowerEntry_eq_zero_of_state (hR r _ _ _ T.2.1 T.2.2.1 T.2.2.2 (Or.inl rfl))
  · rintro r (T | T)
    · rw [hM.rest r]
      exact lowerEntry_eq_zero_of_state
        (hR r _ _ _ (hS T).1 (hS T).2.1 (hS T).2.2 (Or.inl rfl)).symm
    · rw [hM.tgt T, hM.rest r]
      exact lowerEntry_eq_zero_of_state (hR r _ _ _ T.2.1 T.2.2.1 T.2.2.2 (Or.inl rfl)).symm

end Triangle

end WeightedCube

end KhovanovB

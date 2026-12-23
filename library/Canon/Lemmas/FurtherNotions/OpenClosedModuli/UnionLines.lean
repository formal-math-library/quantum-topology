/-
The determinant line of a disjoint union of surfaces as the determinant of a direct sum.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Products
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.UnionSplitting

/-!
# Determinant lines of disjoint unions of surfaces

The cohomology of a disjoint union of surfaces, relative to the outgoing open boundaries, is the
direct sum of that of its parts.  The isomorphism of determinant lines for the disjoint union, which
is defined by the cohomology relative to all outgoing boundaries, is the determinant of this direct
sum: the outgoing circles do not contribute, because their Euler characteristic is zero.

## Main results

* `FurtherNotions.OpenClosedModuli.IsUnionIso.isLineProduct`: products relative to the outgoing open
  boundaries.
* `FurtherNotions.OpenClosedModuli.isUnionIso_iff`: the isomorphism in terms of bases of the summands.
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set Topology
  StatementNotions.OpenModuli
open scoped TensorProduct

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} {α α' β β' : OpenClosedBoundary L} {n : ℕ}

section Circles

/-- The collars of all closed boundaries are the same. -/
def moveCollar (k : Fin β.numClosed) (l : Fin β'.numClosed) (q : ClosedCollar β n k) :
    ClosedCollar β' n l :=
  (q.1, ⟨q.2.1, q.2.2⟩)

theorem isOpenEmbedding_moveCollar (k : Fin β.numClosed) (l : Fin β'.numClosed) :
    IsOpenEmbedding (moveCollar (n := n) k l) :=
  IsOpenEmbedding.id

/-- The closed collars of the first part of a disjoint union. -/
def leftCollars (β β' : OpenClosedBoundary L) (n : ℕ) :
    C(Σ k, ClosedCollar β n k, Σ k, ClosedCollar (β.union β') n k) :=
  ⟨Sigma.map (Fin.castAdd _) fun k => moveCollar (β' := β.union β') k (Fin.castAdd β'.numClosed k),
    continuous_sigma_map.2 fun _ => (isOpenEmbedding_moveCollar _ _).continuous⟩

/-- The closed collars of the second part of a disjoint union. -/
def rightCollars (β β' : OpenClosedBoundary L) (n : ℕ) :
    C(Σ k, ClosedCollar β' n k, Σ k, ClosedCollar (β.union β') n k) :=
  ⟨Sigma.map (Fin.natAdd _) fun k => moveCollar (β' := β.union β') k (Fin.natAdd β.numClosed k),
    continuous_sigma_map.2 fun _ => (isOpenEmbedding_moveCollar _ _).continuous⟩

theorem rightCollars_ne (p q) : rightCollars β β' n p ≠ leftCollars β β' n q := fun h =>
  absurd (congrArg (fun p => p.1.1) h) (by
    have := q.1.2
    change β.numClosed + p.1.1 ≠ q.1.1
    omega)

/-- The closed collars of a disjoint union are those of its parts. -/
theorem isPairGluing_collars (β β' : OpenClosedBoundary L) (n : ℕ) :
    IsPairGluing (∅ : Set (Σ k, ClosedCollar β' n k)) (∅ : Set (Σ k, ClosedCollar β n k))
      (∅ : Set (Σ k, ClosedCollar (β.union β') n k)) (rightCollars β β' n)
        (leftCollars β β' n) where
  left := (isOpenEmbedding_sigmaMap (f₂ := fun k => moveCollar (β' := β.union β') k
    (Fin.natAdd β.numClosed k)) (Fin.natAdd_injective _ _)).2 fun _ =>
      isOpenEmbedding_moveCollar _ _
  right := (isOpenEmbedding_sigmaMap (f₂ := fun k => moveCollar (β' := β.union β') k
    (Fin.castAdd β'.numClosed k)) (Fin.castAdd_injective _ _)).2 fun _ =>
      isOpenEmbedding_moveCollar _ _
  mem_range := by
    rintro ⟨k, q⟩
    refine Fin.addCases (motive := fun k => ∀ q : ClosedCollar (β.union β') n k, (⟨k, q⟩ :
      Σ k, ClosedCollar (β.union β') n k) ∈ range (rightCollars β β' n) ∨ ⟨k, q⟩ ∈
        range (leftCollars β β' n)) (fun k q => .inr ⟨⟨k, q⟩, rfl⟩) (fun k q => .inl ⟨⟨k, q⟩, rfl⟩)
          k q
  isOpen := isOpen_empty
  mem_left p := ⟨False.elim, fun h => h.elim id fun ⟨q, hq⟩ => rightCollars_ne p q hq.symm⟩
  mem_right _ := .rfl
  exists_cocycle _ := ⟨0, fun _ _ h => (rightCollars_ne _ _ (h 0)).elim⟩

theorem areDual_of_collars {a : relativeCohomology ℤ (Σ k, ClosedCollar (β.union β') n k) ℤ ∅ 0}
    {b : relativeCohomology ℤ (Σ k, ClosedCollar (β.union β') n k) ℤ ∅ 1}
    (hl : AreDual (relativeCohomology.map ℤ ℤ 0 (leftCollars β β' n) (mapsTo_empty _ ∅) a)
      (relativeCohomology.map ℤ ℤ 1 (leftCollars β β' n) (mapsTo_empty _ ∅) b))
    (hr : AreDual (relativeCohomology.map ℤ ℤ 0 (rightCollars β β' n) (mapsTo_empty _ ∅) a)
      (relativeCohomology.map ℤ ℤ 1 (rightCollars β β' n) (mapsTo_empty _ ∅) b)) :
    AreDual a b := by
  refine Fin.addCases (fun k p => ?_) fun k p => ?_
  · have := hl k p
    rw [relativeCohomology.map_map ℤ ℤ 0 (leftCollars β β' n) (.sigmaMk k) _ _ a
      (mapsTo_empty _ _), relativeCohomology.map_map ℤ ℤ 1 (leftCollars β β' n) (.sigmaMk k) _ _ b
      (mapsTo_empty _ _)] at this
    exact this
  · have := hr k p
    rw [relativeCohomology.map_map ℤ ℤ 0 (rightCollars β β' n) (.sigmaMk k) _ _ a
      (mapsTo_empty _ _), relativeCohomology.map_map ℤ ℤ 1 (rightCollars β β' n) (.sigmaMk k) _ _ b
      (mapsTo_empty _ _)] at this
    exact this

/-- The orientation of the closed collars whose value at dual bases is `1`. -/
def IsDualOrientation (o : PairOrientation (∅ : Set (Σ k, ClosedCollar β n k))) : Prop :=
  ∀ (m : ℕ) (x : Basis (Fin m) ℤ _) (y : Basis (Fin m) ℤ _), (∀ k, AreDual (x k) (y k)) →
    o.1 m m x y = 1

theorem isDualOrientation_of_apply {o : PairOrientation (∅ : Set (Σ k, ClosedCollar β n k))} {m : ℕ}
    {x : Basis (Fin m) ℤ _} {y : Basis (Fin m) ℤ _} (h : ∀ k, AreDual (x k) (y k))
    (ho : o.1 m m x y = 1) : IsDualOrientation o := fun m' x' y' h' => by
  obtain ⟨D, hD, -⟩ := exists_dualEquiv β n
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x'.indexEquiv x⟩
  obtain rfl : y = x.map D := Basis.eq_of_apply_eq fun k => ((hD _ _).1 (h k)).symm
  obtain rfl : y' = x'.map D := Basis.eq_of_apply_eq fun k => ((hD _ _).1 (h' k)).symm
  refine Units.ext ((o.2 _ _ x x' (x.map D) (x'.map D)).trans ?_)
  rw [ho, Basis.det_map, show D.symm ∘ x'.map D = x' from funext fun k => by simp, Units.val_one,
    mul_one]
  exact Int.isUnit_mul_self (x.isUnit_det x')

variable (β n) in
theorem exists_isDualOrientation :
    ∃ o : PairOrientation (∅ : Set (Σ k, ClosedCollar β n k)), IsDualOrientation o := by
  obtain ⟨D, hD, ⟨b⟩⟩ := exists_dualEquiv β n
  obtain ⟨o⟩ := Orientation.nonempty_of_res (Classical.arbitrary
    (Res (relCoboundary (∅ : Set (Σ k, ClosedCollar β n k)))))
  have h : ∀ k, AreDual (b k) (b.map D k) := fun k => (hD _ _).2 (b.map_apply D k).symm
  rcases Int.units_eq_one_or (o.toPair.1 _ _ b (b.map D)) with ho | ho
  · exact ⟨_, isDualOrientation_of_apply h ho⟩
  · exact ⟨-o.toPair, isDualOrientation_of_apply h ((congrArg _ ho).trans (neg_neg 1))⟩

theorem isDualOrientation_of_isGlued {o : PairOrientation (∅ : Set (Σ k, ClosedCollar β' n k))}
    {o' : PairOrientation (∅ : Set (Σ k, ClosedCollar β n k))} {o'' : PairOrientation _}
    (H : PairOrientation.IsGlued (rightCollars β β' n) (leftCollars β β' n) o o' o'')
    (ho : IsDualOrientation o) (ho' : IsDualOrientation o') : IsDualOrientation o'' := by
  have h := isPairGluing_collars β β' n
  obtain ⟨D, hD, ⟨b⟩⟩ := exists_dualEquiv β n
  obtain ⟨D', hD', ⟨b'⟩⟩ := exists_dualEquiv β' n
  have hne := rightCollars_ne (β := β) (β' := β') (n := n)
  have key := h.apply_eq_of_isGlued (Classical.arbitrary _) (Classical.arbitrary _)
    h.nonempty_res.some H (h.isAdapted_joinBasis hne b' (b'.map D') b (b.map D))
  have hr : ∀ {k} (hk : k < 2) {p q : ℕ} (x : Basis (Fin p) ℤ _) (y : Basis (Fin q) ℤ _) (l),
      relativeCohomology.map ℤ ℤ k (rightCollars β β' n) (mapsTo_empty _ ∅)
        (h.joinBasis hne hk x y (finSumFinEquiv l)) = (x.prod y l).1 := fun hk _ _ x y l =>
    congrArg Prod.fst (h.restrictParts_joinBasis hne hk x y l)
  have hl : ∀ {k} (hk : k < 2) {p q : ℕ} (x : Basis (Fin p) ℤ _) (y : Basis (Fin q) ℤ _) (l),
      relativeCohomology.map ℤ ℤ k (leftCollars β β' n) (mapsTo_empty _ ∅)
        (h.joinBasis hne hk x y (finSumFinEquiv l)) = (x.prod y l).2 := fun hk _ _ x y l =>
    congrArg Prod.snd (h.restrictParts_joinBasis hne hk x y l)
  refine isDualOrientation_of_apply (x := h.joinBasis hne two_pos b' b)
    (y := h.joinBasis hne one_lt_two (b'.map D') (b.map D)) (fun k => ?_) (key.trans ?_)
  · obtain ⟨l, rfl⟩ := finSumFinEquiv.surjective k
    refine areDual_of_collars ?_ ?_
    · rw [hl, hl, hD]
      rcases l with l | l <;> simp
    · rw [hr, hr, hD']
      rcases l with l | l <;> simp
  · have e := o.apply_reindex rfl (zero_add _).symm b' (b'.map D')
    have e' := o'.apply_reindex (zero_add _).symm rfl b (b.map D)
    rw [ho _ _ _ fun k => (hD' _ _).2 (b'.map_apply D' k).symm] at e
    rw [ho' _ _ _ fun k => (hD _ _).2 (b.map_apply D k).symm] at e'
    simp only [finCongr_refl, Basis.reindex_refl] at e e'
    rw [e, e', mul_one, mul_one]
    exact ((Even.add_self β.numClosed).mul_left _).neg_one_pow

end Circles

section Unions

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
  {Z : OpenClosedFamily (α.union β) (α'.union β') n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion X Y Z i j)

/-- A disjoint union is glued from its parts relative to the outgoing open boundaries, too. -/
theorem isPairGluing_outgoingPart : IsPairGluing Y.outgoingPart X.outgoingPart Z.outgoingPart
    (totalMap h.right.1.1) (totalMap h.left.1.1) where
  left := isOpenEmbedding_totalMap _
  right := isOpenEmbedding_totalMap _
  mem_range := (isPairGluing_union h).mem_range
  isOpen := (isPairGluing_circleMap Z).isOpen
  mem_left := by
    rintro ⟨b, y⟩
    constructor
    · rintro ⟨k, z, hz⟩
      exact .inl ⟨Fin.natAdd _ k, z, (h.outgoing_right (.inr k) b z z rfl).trans (congrArg _ hz)⟩
    · rintro (⟨k, z, hz⟩ | ⟨q, hq⟩)
      · induction k using Fin.addCases with
        | left k => exact (h.ne b _ y ((h.outgoing_left (.inr k) b z z rfl).symm.trans hz)).elim
        | right k => exact ⟨k, z, h.right.1.1.1 b
            ((h.outgoing_right (.inr k) b z z rfl).symm.trans hz)⟩
      · exact (totalMap_ne h _ _ hq.symm).elim
  mem_right := by
    rintro ⟨b, x⟩
    constructor
    · rintro ⟨k, z, hz⟩
      exact ⟨Fin.castAdd _ k, z, (h.outgoing_left (.inr k) b z z rfl).trans (congrArg _ hz)⟩
    · rintro ⟨k, z, hz⟩
      induction k using Fin.addCases with
      | left k => exact ⟨k, z, h.left.1.1.1 b
          ((h.outgoing_left (.inr k) b z z rfl).symm.trans hz)⟩
      | right k => exact (h.ne b x _
          ((h.outgoing_right (.inr k) b z z rfl).symm.trans hz).symm).elim
  exists_cocycle _ := ⟨0, fun _ _ hpq => (totalMap_ne h _ _ (hpq 0)).elim⟩

variable (β n) in
theorem eulerChar_collars :
    eulerChar (relCoboundary (∅ : Set (Σ k, ClosedCollar β n k))) = 0 := by
  obtain ⟨D, -⟩ := exists_dualEquiv β n
  have h := D.finrank_eq
  rw [(relH0Equiv _).finrank_eq, (relH1Equiv _).finrank_eq] at h
  exact sub_eq_zero.2 (congrArg Nat.cast h)

/-- The orientations of the parts relative to the outgoing open boundaries have the product that
their orientations relative to all outgoing boundaries have. -/
theorem isGlued_outgoingPart {a : PairOrientation (outgoingEnds Y)}
    {a' : PairOrientation (outgoingEnds X)} {a'' : PairOrientation (outgoingEnds Z)}
    {c : PairOrientation (∅ : Set (Σ k, ClosedCollar β' n k))}
    {c' : PairOrientation (∅ : Set (Σ k, ClosedCollar α' n k))}
    {c'' : PairOrientation (∅ : Set (Σ k, ClosedCollar (α'.union β') n k))}
    {b : PairOrientation Y.outgoingPart} {b' : PairOrientation X.outgoingPart}
    {b'' : PairOrientation Z.outgoingPart}
    (ha : PairOrientation.IsGlued (totalMap h.right.1.1) (totalMap h.left.1.1) a a' a'')
    (hc : PairOrientation.IsGlued (rightCollars α' β' n) (leftCollars α' β' n) c c' c'')
    (hb : PairOrientation.IsGlued (.id _) (circleMap Y) a c b)
    (hb' : PairOrientation.IsGlued (.id _) (circleMap X) a' c' b')
    (hb'' : PairOrientation.IsGlued (.id _) (circleMap Z) a'' c'' b'') :
    PairOrientation.IsGlued (totalMap h.right.1.1) (totalMap h.left.1.1) b b' b'' := by
  have key := (isPairGluing_circleMap Z).isGlued_interchange (isPairGluing_union h)
    (isPairGluing_collars α' β' n) (isPairGluing_outgoingPart h) (isPairGluing_circleMap Y)
    (isPairGluing_circleMap X) (fun _ => rfl)
    (fun q => Prod.ext rfl (h.outgoing_left (.inl q.1) q.2.1 q.2.2 _ rfl).symm) (fun _ => rfl)
    (fun q => Prod.ext rfl (h.outgoing_right (.inl q.1) q.2.1 q.2.2 _ rfl).symm) hb'' ha hc hb hb'
  rwa [if_pos (by rw [eulerChar_collars, zero_mul]; exact Even.zero)] at key

section Lines

variable {K : Type u} [CommRing K] {d : ℤ}

/-- The elements of the lines relative to all outgoing boundaries and relative to the open ones that
correspond to an element of the determinant line have the same coordinate. -/
theorem eq_smul_power_of_isRelative {X : OpenClosedFamily α β n}
    {a : PairOrientation (outgoingEnds X)} {c : PairOrientation (∅ : Set (Σ k, ClosedCollar β n k))}
    {b : PairOrientation X.outgoingPart} (hc : IsDualOrientation c)
    (hb : PairOrientation.IsGlued (.id _) (circleMap X) a c b) {s : surfaceLine K d X.outgoingPart}
    {r : K} (hr : endEquiv X s = r • a.power K d) {t : pairLine K d X.outgoingPart}
    (ht : s.IsRelative t) : t = r • b.power K d := by
  obtain ⟨t', u, m, x, y, ht', hxy, hu, H⟩ := isEndRelative_iff.2 (rfl : endEquiv X s = _)
  obtain ⟨e, he⟩ := X.exists_relativeEquiv K d
  obtain rfl : t = t' := ((he _ _).1 ht).symm.trans ((he _ _).1 ht')
  have hu' : u = (1 : K) • c.power K d := by
    refine (c.eq_smul_power u x y).trans (congrArg (· • _) ?_)
    rw [hu, hc m x y hxy, one_zpow, one_smul]
  exact ((isPairGluing_circleMap X).isLineProduct_iff hb hr hu').1 H |>.trans (by rw [one_mul])

variable {φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
  surfaceLine K d Z.outgoingPart}

/-- The isomorphism for a disjoint union takes tensor products to products relative to the outgoing
open boundaries. -/
theorem IsUnionIso.isLineProduct (hφ : IsUnionIso h φ) {s : surfaceLine K d X.outgoingPart}
    {s' : surfaceLine K d Y.outgoingPart} {t : pairLine K d X.outgoingPart}
    {t' : pairLine K d Y.outgoingPart} {t'' : pairLine K d Z.outgoingPart} (ht : s.IsRelative t)
    (ht' : s'.IsRelative t') (ht'' : (φ (s ⊗ₜ s')).IsRelative t'') :
    IsLineProduct (totalMap h.right.1.1) (totalMap h.left.1.1) t' t t'' := by
  have := X.nonempty_res
  have := Y.nonempty_res
  obtain ⟨a⟩ := nonempty_orientation X
  obtain ⟨a'⟩ := nonempty_orientation Y
  obtain ⟨a'', ha⟩ := (isPairGluing_union h).exists_isGlued a' a
  obtain ⟨c, hc⟩ := exists_isDualOrientation α' n
  obtain ⟨c', hc'⟩ := exists_isDualOrientation β' n
  obtain ⟨c'', hc''⟩ := (isPairGluing_collars α' β' n).exists_isGlued c' c
  obtain ⟨b, hb⟩ := (isPairGluing_circleMap X).exists_isGlued a c
  obtain ⟨b', hb'⟩ := (isPairGluing_circleMap Y).exists_isGlued a' c'
  obtain ⟨b'', hb''⟩ := (isPairGluing_circleMap Z).exists_isGlued a'' c''
  obtain ⟨r, hr⟩ := exists_eq_smul_power (endEquiv X s) a
  obtain ⟨r', hr'⟩ := exists_eq_smul_power (endEquiv Y s') a'
  have hr'' := IsProductIso.endEquiv_eq hφ (isPairGluing_union h) ha hr' hr
  exact ((isPairGluing_outgoingPart h).isLineProduct_iff
    (isGlued_outgoingPart h ha hc'' hb' hb hb'') (eq_smul_power_of_isRelative hc' hb' hr' ht')
      (eq_smul_power_of_isRelative hc hb hr ht)).2 (eq_smul_power_of_isRelative
        (isDualOrientation_of_isGlued hc'' hc' hc) hb'' hr'' ht'')

/-- The isomorphism for a disjoint union is the determinant of the direct sum of the cohomology
groups of the parts, relative to the outgoing open boundaries: the coordinates at bases of the
summands are multiplied, up to the sign of the exchange of `(det H¹(Y))⁻¹` with the line of `X`. -/
theorem isUnionIso_iff {p q t e : ℕ}
    (x₀ : Basis (Fin q) ℤ (relativeCohomology ℤ _ ℤ X.outgoingPart 0))
    (x₁ : Basis (Fin e) ℤ (relativeCohomology ℤ _ ℤ X.outgoingPart 1))
    (y₀ : Basis (Fin p) ℤ (relativeCohomology ℤ _ ℤ Y.outgoingPart 0))
    (y₁ : Basis (Fin t) ℤ (relativeCohomology ℤ _ ℤ Y.outgoingPart 1)) :
    IsUnionIso h φ ↔ ∀ {s : surfaceLine K d X.outgoingPart} {s' : surfaceLine K d Y.outgoingPart}
      {a a' a''}, s.IsRelative a → s'.IsRelative a' → (φ (s ⊗ₜ s')).IsRelative a'' →
        a''.1 _ _ ((isPairGluing_outgoingPart h).joinBasis (totalMap_ne h) two_pos y₀ x₀)
          ((isPairGluing_outgoingPart h).joinBasis (totalMap_ne h) one_lt_two y₁ x₁) =
            (d * (t * (q + e))).negOnePow • (a.1 _ _ x₀ x₁ * a'.1 _ _ y₀ y₁) := by
  have := X.nonempty_res
  have := Y.nonempty_res
  have key : ∀ {ψ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}, IsUnionIso h ψ → ∀ {s : surfaceLine K d X.outgoingPart}
      {s' : surfaceLine K d Y.outgoingPart} {a a' a''}, s.IsRelative a → s'.IsRelative a' →
        (ψ (s ⊗ₜ s')).IsRelative a'' → a''.1 _ _
          ((isPairGluing_outgoingPart h).joinBasis (totalMap_ne h) two_pos y₀ x₀)
            ((isPairGluing_outgoingPart h).joinBasis (totalMap_ne h) one_lt_two y₁ x₁) =
              (d * (t * (q + e))).negOnePow • (a.1 _ _ x₀ x₁ * a'.1 _ _ y₀ y₁) :=
    fun hψ _ _ _ _ _ ha ha' ha'' => ((isPairGluing_outgoingPart h).isLineProduct_iff_joinBasis
      (totalMap_ne h) y₀ y₁ x₀ x₁).1 (hψ.isLineProduct h ha ha' ha'')
  refine ⟨fun hφ => key hφ, fun H => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isUnionIso K d h
  obtain ⟨f, hf⟩ := X.exists_relativeEquiv K d
  obtain ⟨g, hg⟩ := Y.exists_relativeEquiv K d
  obtain ⟨k, hk⟩ := Z.exists_relativeEquiv K d
  have hφψ : φ = ψ := LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun s s' =>
    k.injective (linePower.ext_apply _ _
      ((H ((hf _ _).2 rfl) ((hg _ _).2 rfl) ((hk _ _).2 rfl)).trans
        (key hψ ((hf _ _).2 rfl) ((hg _ _).2 rfl) ((hk _ _).2 rfl)).symm)))
  exact hφψ ▸ hψ

end Lines

end Unions

end FurtherNotions.OpenClosedModuli

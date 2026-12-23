/-
The determinant line of a composite surface and the Mayer–Vietoris sequence.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.Coordinates
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Seam

/-!
# Composite surfaces and the Mayer–Vietoris sequence

A composite surface `Z` consists of a surface `X` and a later surface `Y`, sewn together along the
outgoing boundaries of `X`.  If these are `C` circles and `O` intervals, the Mayer–Vietoris sequence
is `0 → H⁰(Z) → H⁰(X) ⊕ H⁰(Y) → ℤ ^ (C + O) → H¹(Z) → H¹(X) ⊕ H¹(Y) → ℤ ^ C → 0`.  It gives the
isomorphism of the determinant lines of composites.

## Main definitions

* `FurtherNotions.OpenClosedModuli.IsMayerVietoris`: the isomorphism of lines that the sequence gives.

## Main results

* `FurtherNotions.OpenClosedModuli.isGluing_iff_isMayerVietoris`
-/

open AlgebraicTopology hiding restrictPair
open ChainFactorization DetCohomology Function Module RefinedNotions.DeterminantSequence Set
  StatementNotions.OpenModuli Topology
open scoped TensorProduct

universe u v

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- An identity of signs. -/
theorem units_eq {e f g n s t v w x y z : ℤˣ} (h : z * (f * w) = e * (s * t)) (hg : g = e * f) :
    v * (z * n) = x * y * v * g * (y * (t * n) * (x * (s * w))) := by
  have hz : z = e * (s * t) * (f * w) := by rw [← h, mul_assoc, Int.units_mul_self, mul_one]
  rw [hz, hg]
  refine Eq.trans ?_ (b := x * x * (y * y) * (v * (e * (s * t) * (f * w) * n))) (by ac_rfl)
  rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]

/-- A space without points has no cohomology. -/
theorem subsingleton_of_isEmpty {S : Type} [TopologicalSpace S] [IsEmpty S] {k : ℕ} (hk : k < 2) :
    Subsingleton (relativeCohomology ℤ S ℤ ∅ k) := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have : Subsingleton (relFunctions (∅ : Set S)) :=
      ⟨fun f g => Subtype.ext (funext fun x => isEmptyElim x)⟩
    exact (relH0Equiv ∅).injective.subsingleton
  · have : Subsingleton (relCocycles (∅ : Set S)) :=
      ⟨fun f g => Subtype.ext (funext fun x => isEmptyElim x)⟩
    exact (relH1Equiv ∅).injective.subsingleton

section Composites

variable {L : Type u} {N : ℕ} {α β γ : OpenClosedBoundary L} {X : OpenClosedFamily α β N}
  {Y : OpenClosedFamily β γ N} {Z : OpenClosedFamily α γ N}
  {i : ExtendedSimplex N → X.carrier → Z.carrier} {j : ExtendedSimplex N → Y.carrier → Z.carrier}

/-- The pieces of a composite have the outgoing collars of the earlier one in common. -/
theorem isPairGluing_seam (h : OpenClosedFamily.IsComposite X Y Z i j) :
    IsPairGluing (outgoingEnds X) (∅ : Set (ExtendedSimplex N × Y.carrier))
      (∅ : Set (ExtendedSimplex N × Z.carrier)) (totalMap h.left.1.1) (totalMap h.right.1.1) := by
  refine isPairGluing_of_subset (isPairGluing_composite h) ?_ (hasPart_outgoingEnds X)
  rintro ⟨b, z⟩ ⟨k, w, hw⟩
  exact ⟨(b, Y.outgoing k b w), Prod.ext rfl ((h.outgoing k b w).symm.trans hw)⟩

open FurtherNotions in
theorem mem_outgoingPart_iff (h : OpenClosedFamily.IsComposite X Y Z i j)
    (q : ExtendedSimplex N × Y.carrier) :
    q ∈ Y.outgoingPart ↔ totalMap h.right.1.1 q ∈ Z.outgoingPart := by
  obtain ⟨b, y⟩ := q
  refine exists_congr fun k => exists_congr fun z => ?_
  change _ ↔ Z.outgoing (.inr k) b z = j b y
  rw [h.outgoing, (h.right.injective b).eq_iff]

/-- A composite relative to its outgoing open boundaries is glued from the earlier piece relative to
all its outgoing boundaries and the later one relative to its open ones. -/
theorem isPairGluing_open (h : OpenClosedFamily.IsComposite X Y Z i j) :
    IsPairGluing (outgoingEnds X) Y.outgoingPart Z.outgoingPart (totalMap h.left.1.1)
      (totalMap h.right.1.1) where
  left := (isPairGluing_seam h).left
  right := (isPairGluing_seam h).right
  mem_range := (isPairGluing_seam h).mem_range
  isOpen := (isPairGluing_circleMap Z).isOpen
  mem_left x := ((isPairGluing_seam h).mem_left x).trans ⟨fun hx => .inr (hx.resolve_left id),
    fun hx => .inr (hx.elim (fun hx => outgoingPart_subset h hx) id)⟩
  mem_right := mem_outgoingPart_iff h
  exists_cocycle c := by
    obtain ⟨e, he⟩ := (isPairGluing_seam h).exists_cocycle
      ⟨c.1, c.2.trans, c.2.homotopic, fun p hp => (hp 0).elim⟩
    refine ⟨⟨e.1, e.2.trans, e.2.homotopic, fun p hp => ?_⟩, he⟩
    let q := liftPath (isPairGluing_seam h).right (p.map (totalMap h.left.1.1).continuous)
      fun t => outgoingPart_subset h (hp t)
    have hq : ∀ t, totalMap h.right.1.1 (q t) = totalMap h.left.1.1 (p t) :=
      apply_liftPath (isPairGluing_seam h).right _ _
    refine (he p q fun t => (hq t).symm).trans (c.2.eq_zero q fun t => ?_)
    rw [mem_outgoingPart_iff h, hq]
    exact hp t

/-- The outgoing open collars of the later piece are those of the composite. -/
theorem openZero_map (h : OpenClosedFamily.IsComposite X Y Z i j)
    (hm : MapsTo (totalMap h.right.1.1) Y.outgoingPart Z.outgoingPart)
    (c : relativeCohomology ℤ Z.outgoingPart ℤ ∅ 0) :
    openZero Y (relativeCohomology.map ℤ ℤ 0 (restrictPair (totalMap h.right.1.1) hm)
      (mapsTo_empty _ ∅) c) = openZero Z c :=
  funext fun k => (pointValue_map _ _ c).trans (congrArg (pointValue · c) (Subtype.ext
    (Prod.ext rfl (h.outgoing (.inr k) _ _).symm)))

/-- The cohomology of the total space of a family of surfaces. -/
abbrev surfaceCohomology (X : OpenClosedFamily α β N) (k : ℕ) : Type :=
  relativeCohomology ℤ (ExtendedSimplex N × X.carrier) ℤ ∅ k

variable {K : Type v} [CommRing K] {d : ℤ}

/-- The isomorphism `φ` of determinant lines is the power `d` of the one that the Mayer–Vietoris
sequence `0 → H⁰(Z) → H⁰(X) ⊕ H⁰(Y) → ℤ ^ (C + O) → H¹(Z) → H¹(X) ⊕ H¹(Y) → ℤ ^ C → 0` gives.  The
coordinate of a product is the product of the coordinates, up to a sign, at all bases whose volume
elements correspond under the determinant of the sequence; the groups of the `C` circles and `O`
intervals have their standard bases.  The maps to them are restrictions from `X` minus those from
`Y`.

The sign is that of the exchange of factors: of `(det H¹(X))⁻¹` with the line of `Y`, of this line
with that of the intervals, of `(det H¹(Z))⁻¹` with the later factors, and of the lines of the
circles and of the intervals.  The signs `pairSign` belong to the lines of single surfaces. -/
def IsMayerVietoris (h : OpenClosedFamily.IsComposite X Y Z i j)
    (φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart) : Prop :=
  ∀ (p q r u m n a c : ℕ) (e₀ : m + n = p + q) (e₁ : β.numClosed + β.numOpen = r + q)
    (e₂ : a + c = u + β.numClosed) (z₀ : Basis (Fin p) ℤ (surfaceCohomology Z 0))
    (z₁ : Basis (Fin (r + u)) ℤ (surfaceCohomology Z 1))
    (x₀ : Basis (Fin m) ℤ (surfaceCohomology X 0)) (x₁ : Basis (Fin a) ℤ (surfaceCohomology X 1))
    (y₀ : Basis (Fin n) ℤ (surfaceCohomology Y 0)) (y₁ : Basis (Fin c) ℤ (surfaceCohomology Y 1)),
    Corresponds (toPieces (totalMap h.left.1.1) (totalMap h.right.1.1) 0)
      (seamZero X ∘ₗ toPart (partMap (isPairGluing_seam h)) 0)
      (fromPart (isPairGluing_seam h) ∘ₗ (seamZero X).symm)
      (toPieces (totalMap h.left.1.1) (totalMap h.right.1.1) 1)
      (seamOne X ∘ₗ toPart (partMap (isPairGluing_seam h)) 1) z₀
      ((x₀.prod y₀).reindex (finSumFinEquiv.trans (finCongr e₀)))
      ((Pi.basisFun ℤ _).reindex (finSumFinEquiv.trans (finCongr e₁))) z₁
      ((x₁.prod y₁).reindex (finSumFinEquiv.trans (finCongr e₂))) (Pi.basisFun ℤ _) →
    ∀ s s', (φ (s' ⊗ₜ s)).1 _ _ ((z₀.prod (.ofEquivFun (openZero Z))).reindex finSumFinEquiv) z₁ =
      (pairSign X.outgoingPart * pairSign Y.outgoingPart * pairSign Z.outgoingPart *
        (-1) ^ (a * (n + c) + (n + c) * β.numOpen + u * (q + β.numClosed) +
          β.numClosed * β.numOpen)) ^ d •
          (s'.1 _ _ ((y₀.prod (.ofEquivFun (openZero Y))).reindex finSumFinEquiv) y₁ *
            s.1 _ _ ((x₀.prod (.ofEquivFun (openZero X))).reindex finSumFinEquiv) x₁)

end Composites

section Orientations

/-- The orientation of the closed collars with the value `1` at dual bases. -/
theorem exists_circleOrientation {L : Type u} (β : OpenClosedBoundary L) (n : ℕ) :
    ∃ κ : Orient (∅ : Set (Σ k, ClosedCollar β n k)), IsCircleOrientation κ := by
  obtain ⟨D, hD, ⟨b⟩⟩ := exists_dualEquiv β n
  obtain ⟨κ, hκ⟩ : ∃ κ : Orient (∅ : Set (Σ k, ClosedCollar β n k)),
      κ.toPair.1 _ _ b (b.map D) = 1 := by
    obtain ⟨κ⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary
      (∅ : Set (Σ k, ClosedCollar β n k)))))
    rcases Int.units_eq_one_or (κ.toPair.1 _ _ b (b.map D)) with h | h
    · exact ⟨κ, h⟩
    · refine ⟨-κ, ?_⟩
      rw [Orientation.toPair_neg]
      exact (congrArg Neg.neg h).trans (neg_neg 1)
  refine ⟨κ, fun m x y h => ?_⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x.indexEquiv b⟩
  obtain rfl : y = x.map D := Basis.eq_of_apply_eq fun i => ((hD _ _).1 (h i)).symm
  rw [κ.toPair.apply_eq b x (b.map D), unit_det_map, Int.units_mul_self, one_mul, hκ]

variable {L K : Type u} [CommRing K] {d : ℤ} {N : ℕ} {α β γ : OpenClosedBoundary L}
  {X : OpenClosedFamily α β N} {Y : OpenClosedFamily β γ N} {Z : OpenClosedFamily α γ N}
  {i : ExtendedSimplex N → X.carrier → Z.carrier} {j : ExtendedSimplex N → Y.carrier → Z.carrier}

/-- The element of the line relative to the open ends in terms of an orientation. -/
theorem IsEndRelative.isRelative {κ : Orient (∅ : Set (Σ k, ClosedCollar β N k))}
    (hκ : IsCircleOrientation κ) {P : Orient (outgoingEnds X)} {P' : Orient X.outgoingPart}
    (hP : IsProduct (isPairGluing_circleMap X).extension
      (relRestrict (circleMap X) (isPairGluing_circleMap X).mapsTo_right) P.toLine κ.toLine
        P'.toLine)
    {s : surfaceLine K d X.outgoingPart} {c : K} (h : IsEndRelative X s (c • P.toPair.power K d)) :
    surfaceLine.IsRelative s (c • P'.toPair.power K d) := by
  obtain ⟨r, u, m, x, y, hr, hxy, hu, H⟩ := h
  have hu' : u = (1 : K) • κ.toPair.power K d := by
    refine (κ.toPair.eq_smul_power u x y).trans ?_
    rw [hκ m x y hxy, hu, one_zpow, one_smul]
  rw [(isPairGluing_circleMap X).isLineProduct_iff
    ((isPairGluing_circleMap X).isGlued_toPair_iff.2 hP) rfl hu', one_mul] at H
  exact H ▸ hr

/-- The coordinates of multiples of powers of orientations at bases that correspond under the
Mayer–Vietoris sequence. -/
theorem apply_eq_of_orientations (h : OpenClosedFamily.IsComposite X Y Z i j)
    {P : Orient (outgoingEnds X)} {κ : Orient (∅ : Set (Σ k, ClosedCollar β N k))}
    {P' : Orient X.outgoingPart} {Q : Orient Y.outgoingPart} {R : Orient Z.outgoingPart} {t t' : K}
    (hκ : IsCircleOrientation κ)
    (hP : IsProduct (isPairGluing_circleMap X).extension
      (relRestrict (circleMap X) (isPairGluing_circleMap X).mapsTo_right) P.toLine κ.toLine
        P'.toLine)
    (hR : IsProduct (isPairGluing_open h).extension
      (relRestrict (totalMap h.right.1.1) (isPairGluing_open h).mapsTo_right) P.toLine Q.toLine
        R.toLine) {s : surfaceLine K d X.outgoingPart} {s' : surfaceLine K d Y.outgoingPart}
    {s'' : surfaceLine K d Z.outgoingPart}
    (hs : surfaceLine.IsRelative s (t • P'.toPair.power K d))
    (hs' : surfaceLine.IsRelative s' (t' • Q.toPair.power K d))
    (hs'' : surfaceLine.IsRelative s'' ((t' * t) • R.toPair.power K d))
    {p q r u m n a c : ℕ} {e₀ : m + n = p + q} {e₁ : β.numClosed + β.numOpen = r + q}
    {e₂ : a + c = u + β.numClosed} {z₀ : Basis (Fin p) ℤ (surfaceCohomology Z 0)}
    {z₁ : Basis (Fin (r + u)) ℤ (surfaceCohomology Z 1)}
    {x₀ : Basis (Fin m) ℤ (surfaceCohomology X 0)} {x₁ : Basis (Fin a) ℤ (surfaceCohomology X 1)}
    {y₀ : Basis (Fin n) ℤ (surfaceCohomology Y 0)} {y₁ : Basis (Fin c) ℤ (surfaceCohomology Y 1)}
    (H : Corresponds (toPieces (totalMap h.left.1.1) (totalMap h.right.1.1) 0)
      (toPart (partMap (isPairGluing_seam h)) 0) (fromPart (isPairGluing_seam h))
      (toPieces (totalMap h.left.1.1) (totalMap h.right.1.1) 1)
      (toPart (partMap (isPairGluing_seam h)) 1) z₀
      ((x₀.prod y₀).reindex (finSumFinEquiv.trans (finCongr e₀)))
      ((Basis.ofEquivFun (seamZero X)).reindex (finSumFinEquiv.trans (finCongr e₁))) z₁
      ((x₁.prod y₁).reindex (finSumFinEquiv.trans (finCongr e₂))) (.ofEquivFun (seamOne X))) :
    s''.1 _ _ ((z₀.prod (.ofEquivFun (openZero Z))).reindex finSumFinEquiv) z₁ =
      (pairSign X.outgoingPart * pairSign Y.outgoingPart * pairSign Z.outgoingPart *
        (-1) ^ (a * (n + c) + (n + c) * β.numOpen + u * (q + β.numClosed) +
          β.numClosed * β.numOpen)) ^ d •
          (s'.1 _ _ ((y₀.prod (.ofEquivFun (openZero Y))).reindex finSumFinEquiv) y₁ *
            s.1 _ _ ((x₀.prod (.ofEquivFun (openZero X))).reindex finSumFinEquiv) x₁) := by
  have hq : (relRestrict (restrictPair (totalMap h.right.1.1) (isPairGluing_open h).mapsTo_right)
      (mapsTo_empty _ (∅ : Set Z.outgoingPart))).IsQuis :=
    isQuis_relRestrict (isOpenEmbedding_restrictPair (isPairGluing_open h))
      (surjective_restrictPair (isPairGluing_open h) (outgoingPart_subset h)) fun _ => .rfl
  let ω := (Orientation.nonempty_of_res (basesRes (n := 0) (.ofEquivFun (openZero X))
    (.empty _))).some
  let ν := (Orientation.nonempty_of_res (basesRes (n := 0) (.ofEquivFun (openZero Z))
    (.empty _))).some
  have hσ := Orientation.exists_isProduct (hasPart_outgoingPart X).isShortExact P' ω
  have hτ := Orientation.exists_isProduct (hasPart_outgoingPart Y).isShortExact Q (ν.map hq)
  have hζ := Orientation.exists_isProduct (hasPart_outgoingPart Z).isShortExact R ν
  have hα := exists_seamOrientation hκ hP hσ.choose_spec
  have h₁ := toPair_mul_toPair (hasPart_outgoingEnds X) (isPairGluing_seam h) (apply_partMap _)
    hα.choose_spec.1 (isProduct_of_subset (isPairGluing_open h) (outgoingPart_subset h)
      (isPairGluing_seam h) (hasPart_outgoingPart Y) (hasPart_outgoingPart Z) hq hR hτ.choose_spec
        hζ.choose_spec) H
  have h₂ : (ν.map hq).toPair.1 _ 0 (.ofEquivFun (openZero Y)) (.empty _) =
      ν.toPair.1 _ 0 (.ofEquivFun (openZero Z)) (.empty _) := by
    rw [← Orientation.pull_toPair (bijective_map_of_isQuis hq) hq ν]
    refine congrArg₂ (ν.toPair.1 _ _) (Basis.eq_of_apply_eq fun k => ?_)
      (Basis.eq_of_apply_eq fun k => k.elim0)
    rw [Basis.map_apply, LinearEquiv.symm_apply_eq, ← (openZero Y).injective.eq_iff]
    refine Eq.trans ?_ (openZero_map h _ _).symm
    simp
  have h₃ : ∀ (l : ℕ) (e : β.numClosed + β.numOpen = l),
      hα.choose.toPair.1 _ _ ((Basis.ofEquivFun (seamZero X)).reindex
        (finSumFinEquiv.trans (finCongr e))) (.ofEquivFun (seamOne X)) =
      (-1) ^ (β.numClosed * β.numOpen) * ω.toPair.1 _ 0 (.ofEquivFun (openZero X)) (.empty _) := by
    rintro _ rfl
    exact hα.choose_spec.2
  rw [h₃] at h₁
  rw [apply_eq_of_isRelative (hasPart_outgoingPart X) hσ.choose_spec hs x₀ x₁ _ (.empty _),
    apply_eq_of_isRelative (hasPart_outgoingPart Y) hτ.choose_spec hs' y₀ y₁ _ (.empty _),
    apply_eq_of_isRelative (hasPart_outgoingPart Z) hζ.choose_spec hs'' z₀ z₁ _ (.empty _), h₂,
    smul_mul_smul_comm, smul_smul, ← mul_zpow, ← mul_zpow]
  congr 2
  have h₄ : (-1 : ℤˣ) ^ ((n + c) * (r + q + β.numClosed)) = (-1) ^ ((n + c) * β.numOpen) := by
    rw [← e₁, show (n + c) * (β.numClosed + β.numOpen + β.numClosed) =
      2 * ((n + c) * β.numClosed) + (n + c) * β.numOpen by ring, pow_add,
      (even_two_mul _).neg_one_pow, one_mul]
  refine units_eq h₁ ?_
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, h₄]
  ac_rfl

/-- The isomorphism of determinant lines is one that the Mayer–Vietoris sequence gives. -/
theorem IsGluing.isMayerVietoris {h : OpenClosedFamily.IsComposite X Y Z i j}
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} (hφ : IsGluing h φ) : IsMayerVietoris h φ := by
  intro p q r u m n a c e₀ e₁ e₂ z₀ z₁ x₀ x₁ y₀ y₁ H s s'
  have h₀ := isPairGluing_composite h
  have hκ := exists_circleOrientation β N
  have hκ' := exists_circleOrientation γ N
  let P := (Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary
    (outgoingEnds X))))).some
  let Q := (Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary
    (outgoingEnds Y))))).some
  have hR := Orientation.exists_isProduct h₀.isShortExact P Q
  have hP := Orientation.exists_isProduct (isPairGluing_circleMap X).isShortExact P hκ.choose
  have hQ := Orientation.exists_isProduct (isPairGluing_circleMap Y).isShortExact Q hκ'.choose
  have hR' := Orientation.exists_isProduct (isPairGluing_circleMap Z).isShortExact hR.choose
    hκ'.choose
  have hu := exists_coordinate K d X P.toPair
  have hv := exists_coordinate K d Y Q.toPair
  have hw := exists_coordinate K d Z hR.choose.toPair
  have key := (h₀.isLineProduct_iff (h₀.isGlued_toPair_iff.2 hR.choose_spec) rfl rfl).1
    ((hφ φ).1 rfl s s' _ _ _ ((hu.choose_spec _ _).2 rfl) ((hv.choose_spec _ _).2 rfl)
      ((hw.choose_spec _ _).2 rfl))
  exact apply_eq_of_orientations (e₀ := e₀) (e₁ := e₁) (e₂ := e₂) h hκ.choose_spec hP.choose_spec
    (h₀.assoc (isPairGluing_circleMap Z) (isPairGluing_circleMap Y) (isPairGluing_open h)
      (fun _ => rfl) (fun q => Prod.ext rfl (h.outgoing (.inl q.1) q.2.1 q.2.2).symm)
        hR.choose_spec hR'.choose_spec hQ.choose_spec)
    (((hu.choose_spec _ _).2 rfl).isRelative hκ.choose_spec hP.choose_spec)
    (((hv.choose_spec _ _).2 rfl).isRelative hκ'.choose_spec hQ.choose_spec)
    (((hw.choose_spec _ _).2 key.symm).isRelative hκ'.choose_spec hR'.choose_spec)
    ((corresponds_basisFun_iff _ (seamZero X) (seamOne X)).1 H)

/-- **The isomorphism of determinant lines** of a composite surface is the one that the
Mayer–Vietoris sequence gives.  By `tmul_assoc`, the two isomorphisms for a composite of three
surfaces agree. -/
theorem isGluing_iff_isMayerVietoris (h : OpenClosedFamily.IsComposite X Y Z i j)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} : IsGluing h φ ↔ IsMayerVietoris h φ := by
  refine ⟨IsGluing.isMayerVietoris, fun H => ?_⟩
  obtain ⟨φ', hφ', -⟩ := existsUnique_isGluing K d h
  suffices φ = φ' from this ▸ hφ'
  have h' := isPairGluing_seam h
  have hk := apply_partMap h'
  obtain ⟨_, _, ⟨z₀⟩, ⟨z₁⟩⟩ := Z.nonempty_res_empty.elim StatementNotions.OpenModuli.exists_bases
  obtain ⟨_, _, ⟨x₀⟩, ⟨x₁⟩⟩ := X.nonempty_res_empty.elim StatementNotions.OpenModuli.exists_bases
  obtain ⟨_, _, ⟨y₀⟩, ⟨y₁⟩⟩ := Y.nonempty_res_empty.elim StatementNotions.OpenModuli.exists_bases
  have := Module.Finite.of_basis z₀
  have := Module.Finite.of_basis z₁
  have := Module.Free.of_basis z₀
  have := Module.Free.of_basis z₁
  obtain ⟨p, q, r, u, e₀, e₁, e₂, a₀, a₁, hc⟩ := exists_corresponds_of_bases
    (injective_toPieces h') (exact_toPieces_toPart h' hk) (exact_toPart_fromPart h' hk)
    (exact_fromPart_toPieces h') (exact_toPieces_toPart_one h' hk)
    (surjective_toPart (hasPart_outgoingEnds X)) (x₀.prod y₀) finSumFinEquiv
    (Basis.ofEquivFun (seamZero X)) finSumFinEquiv (x₁.prod y₁) finSumFinEquiv
    (.ofEquivFun (seamOne X)) fun hz => by
      have hZ : IsEmpty (ExtendedSimplex N × Z.carrier) := not_nonempty_iff.1 fun hne =>
        one_ne_zero ((relativeCohomology.smul_unitClass_eq_zero_iff ℤ (S := ∅) rfl 1).1
          (hz.elim _ _))
      have hX : IsEmpty (ExtendedSimplex N × X.carrier) := (totalMap h.left.1.1).1.isEmpty
      have hY : IsEmpty (ExtendedSimplex N × Y.carrier) := (totalMap h.right.1.1).1.isEmpty
      have key (k : ℕ) (hk : k < 2) : Subsingleton (surfaceCohomology X k × surfaceCohomology Y k) ∧
          Subsingleton (relativeCohomology ℤ (outgoingEnds X) ℤ ∅ k) := by
        have := subsingleton_of_isEmpty (S := ExtendedSimplex N × X.carrier) hk
        have := subsingleton_of_isEmpty (S := ExtendedSimplex N × Y.carrier) hk
        exact ⟨inferInstance, subsingleton_of_isEmpty hk⟩
      exact ⟨(key 0 two_pos).1, (key 0 two_pos).2, key 1 one_lt_two⟩
  have key {ψ} (H : IsMayerVietoris (K := K) (d := d) h ψ) := H p q r u _ _ _ _ e₀ e₁ e₂ a₀ a₁ x₀
    x₁ y₀ y₁ ((corresponds_basisFun_iff _ (seamZero X) (seamOne X)).2 hc)
  exact LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun s' s =>
    linePower.ext_apply _ _ ((key H s s').trans (key hφ'.isMayerVietoris s s').symm))

end Orientations

end FurtherNotions.OpenClosedModuli

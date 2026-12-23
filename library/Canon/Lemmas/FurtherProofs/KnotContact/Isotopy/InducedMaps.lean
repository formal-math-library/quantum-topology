/-
Maps of the triples of enhanced knot contact homology.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.CokernelMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.TripleMap

/-!
# Induced maps of triples

Values on the chords of lowest degree that carry relations to relations give maps of the ring and of
the modules.  They carry the product to the product if they do so for two chords.

## Main definitions

* `KnotContact.LinkChoices.IsInduced`: the maps that values on the chords give.

## Main results

* `KnotContact.LinkChoices.lowestProduct_eq`: the product by the products of the chords.
* `KnotContact.LinkChoices.exists_isInduced`: the maps exist.
* `KnotContact.LinkChoices.IsInduced.map_lowestProduct`: they preserve the product.
-/

open MulOpposite

noncomputable section

namespace KnotContact

namespace LinkChoices

variable {K K' : SpaceKnot} {D : LinkChoices K} {D' : LinkChoices K'}

/-- The fibre sphere does not meet the conormal torus. -/
theorem notMem_unitConormal (D : LinkChoices K) {x : Phase} (hx : x ∈ unitFibre D.point) :
    x ∉ unitConormal K := by
  rintro ⟨s, hs, -⟩
  exact D.isRegular.notMem s (hs.trans hx.1)

section Product

variable (hD : D.HasFiniteCounts)

/-- A chord of degree `0` among all chords goes back to itself. -/
private theorem toDegreeZero_fromDegreeZero {p : Space} (a : ChordAlgebra (PureChord K p 0)) :
    toDegreeZero (fromDegreeZero a) = a := by
  induction a using WordAlgebra.induction with
  | inl γ => simp [toDegreeZero, fromDegreeZero]
  | letter a => simp [toDegreeZero, fromDegreeZero, chordLetter, wordElement, a.2.2]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, ha]

private theorem sum_fromLowest {p : Space} {P : LinkChord K p → Prop} {k : ℕ}
    (x : {c : LinkChord K p // P c ∧ c.degree = k} →₀ ChordAlgebra (PureChord K p 0)) {N : Type}
    [AddCommMonoid N] {h : {c : LinkChord K p // P c} → ChordAlgebra (AnyPureChord K p) → N}
    (h₀ : ∀ c, h c 0 = 0) (hadd : ∀ c r s, h c (r + s) = h c r + h c s) :
    (fromLowest x).sum h = x.sum fun c r ↦ h ⟨c.1, c.2.1⟩ (fromDegreeZero r) := by
  rw [fromLowest, Finsupp.sum_mapDomain_index h₀ hadd, Finsupp.sum_mapRange_index fun _ ↦ h₀ _]

/-- The product on chains of lowest degree by the products of their chords. -/
theorem lowestProduct_eq (x : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0))
    (y : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) :
    lowestProduct hD x y = x.sum fun b r ↦ y.sum fun c s ↦ toCokernelRing (dA hD) r *
      toCokernelRing (dA hD) (toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩)) *
        toCokernelRing (dA hD) s := by
  have h₁ (a : AnyToKnotChord K D.point) (r : ChordAlgebra (AnyPureChord K D.point)) :
      ((fromLowest y).sum fun c s ↦ r * product hD a c * s) =
        y.sum fun c s ↦ r * product hD a ⟨c.1, c.2.1⟩ * fromDegreeZero s :=
    sum_fromLowest y (fun _ ↦ mul_zero _) fun _ _ _ ↦ mul_add _ _ _
  rw [lowestProduct, mu, extendProduct, sum_fromLowest]
  · simp only [h₁, map_finsuppSum, map_mul, toDegreeZero_fromDegreeZero]
  · simp
  · simp [add_mul]

variable (x x' : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0))
  (y y' : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0))
  (r : ChordAlgebra (PureChord K D.point 0))

/-- The product on chains of lowest degree from the free algebra. -/
theorem lowestProduct_eq_extendProduct :
    lowestProduct hD x y = toCokernelRing (dA hD) (extendProduct
      (fun b c ↦ toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩)) x y) := by
  simp only [lowestProduct_eq, extendProduct, map_finsuppSum, map_mul]

theorem lowestProduct_add_left :
    lowestProduct hD (x + x') y = lowestProduct hD x y + lowestProduct hD x' y := by
  simp only [lowestProduct_eq]
  exact Finsupp.sum_add_index' (fun b ↦ by simp) fun b r s ↦ by
    simp only [map_add, add_mul, Finsupp.sum_add]

theorem lowestProduct_add_right :
    lowestProduct hD x (y + y') = lowestProduct hD x y + lowestProduct hD x y' := by
  simp only [lowestProduct_eq, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Finsupp.sum_add_index' (fun c ↦ by simp) fun c r s ↦ by rw [map_add, mul_add]

theorem lowestProduct_smul_left :
    lowestProduct hD (r • x) y = toCokernelRing (dA hD) r * lowestProduct hD x y := by
  rw [lowestProduct_eq, lowestProduct_eq, Finsupp.sum_smul_index' fun b ↦ by simp]
  refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_) (Finsupp.mul_sum _ x).symm
  refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_) (Finsupp.mul_sum _ y).symm
  simp only [smul_eq_mul, map_mul, mul_assoc]

theorem lowestProduct_smul_right :
    lowestProduct hD x (op r • y) = lowestProduct hD x y * toCokernelRing (dA hD) r := by
  rw [lowestProduct_eq, lowestProduct_eq]
  refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_) (Finsupp.sum_mul _ x).symm
  refine (Finsupp.sum_smul_index' fun c ↦ by simp).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_) (Finsupp.sum_mul _ y).symm
  simp only [op_smul_eq_mul, map_mul, mul_assoc]

theorem lowestProduct_zero_right : lowestProduct hD x 0 = 0 := by
  simpa using lowestProduct_smul_right hD x 0 0

end Product

namespace LowestValues

variable (F : LowestValues D D')

theorem left_add (x y : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0)) :
    F.left (x + y) = F.left x + F.left y :=
  Finsupp.sum_add_index' (fun b ↦ by simp) fun b r s ↦ by rw [map_add, add_smul]

theorem left_single (b : ToKnotChord K D.point 0) (r : ChordAlgebra (PureChord K D.point 0)) :
    F.left (Finsupp.single b r) = wordHom F.pure r • F.toKnot b :=
  Finsupp.sum_single_index (by simp)

theorem right_add (x y : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) :
    F.right (x + y) = F.right x + F.right y :=
  Finsupp.sum_add_index' (fun c ↦ by simp) fun c r s ↦ by rw [map_add, op_add, add_smul]

theorem right_single (c : FromKnotChord K D.point 1) (s : ChordAlgebra (PureChord K D.point 0)) :
    F.right (Finsupp.single c s) = op (wordHom F.pure s) • F.fromKnot c :=
  Finsupp.sum_single_index (by simp)

end LowestValues

variable {hD : D.HasFiniteCounts} {hD' : D'.HasFiniteCounts} {F : LowestValues D D'}

/-- The maps of the ring and of the modules that values on the chords give. -/
structure IsInduced (F : LowestValues D D') (f : RingKK hD →+* RingKK hD')
    (g : ModKp hD →ₛₗ[f] ModKp hD') (h : ModPK hD →ₛₗ[f.op] ModPK hD') : Prop where
  /-- The map of the rings. -/
  ring : ∀ z, f (toCokernelRing (dA hD) z) = toCokernelRing (dA hD') (wordHom F.pure z)
  /-- The map of the left modules. -/
  left : ∀ x, g (leftClass (dA hD) (dB hD) x) = leftClass (dA hD') (dB hD') (F.left x)
  /-- The map of the right modules. -/
  right : ∀ y, h (rightClass (dA hD) (dC hD) y) = rightClass (dA hD') (dC hD') (F.right y)

/-- Values that carry relations to relations give maps of the ring and of the modules. -/
theorem exists_isInduced (hA : ∀ c, toCokernelRing (dA hD') (wordHom F.pure (dA hD c)) = 0)
    (hB : ∀ c, leftClass (dA hD') (dB hD') (F.left (dB hD c)) = 0)
    (hC : ∀ c, rightClass (dA hD') (dC hD') (F.right (dC hD c)) = 0) :
    ∃ f g h, IsInduced (hD := hD) (hD' := hD') F f g h := by
  obtain ⟨f, hf⟩ := exists_cokernelMap (dA := dA hD) (dA' := dA hD') (wordHom F.pure).toRingHom hA
  obtain ⟨g, hg⟩ := exists_leftMap hf F.toKnot hB
  obtain ⟨h, hh⟩ := exists_rightMap hf F.fromKnot hC
  exact ⟨f, g, h, hf, hg, hh⟩

namespace IsInduced

variable {f : RingKK hD →+* RingKK hD'} {g : ModKp hD →ₛₗ[f] ModKp hD'}
  {h : ModPK hD →ₛₗ[f.op] ModPK hD'} (i : IsInduced F f g h)

include i

theorem map_torusClass (γ : Multiplicative (ℤ × ℤ)) :
    f (torusClass (dA hD) γ) = torusClass (dA hD') γ :=
  (i.ring _).trans (congrArg _ (wordHom_inl F.pure γ))

theorem map_pureClass (a : PureChord K D.point 0) :
    f (pureClass hD a) = toCokernelRing (dA hD') (F.pure a) :=
  (i.ring _).trans (congrArg _ (wordHom_chordLetter F.pure a))

theorem map_toKnotClass (b : ToKnotChord K D.point 0) :
    g (toKnotClass hD b) = leftClass (dA hD') (dB hD') (F.toKnot b) := by
  refine (i.left _).trans (congrArg _ ?_)
  rw [F.left_single, map_one, one_smul]

theorem map_fromKnotClass (c : FromKnotChord K D.point 1) :
    h (fromKnotClass hD c) = rightClass (dA hD') (dC hD') (F.fromKnot c) := by
  refine (i.right _).trans (congrArg _ ?_)
  rw [F.right_single, map_one]
  exact Finsupp.ext fun d ↦ mul_one (F.fromKnot c d)

/-- The maps carry the product to the product. -/
theorem map_lowestProduct (hF : F.IsTripleMap hD hD')
    (x : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0))
    (y : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) :
    f (lowestProduct hD x y) = lowestProduct hD' (F.left x) (F.right y) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [LowestValues.left, Finsupp.sum_zero_index, lowestProduct_eq, lowestProduct_eq,
      Finsupp.sum_zero_index, Finsupp.sum_zero_index, map_zero]
  | add x x' hx hx' =>
    rw [F.left_add, lowestProduct_add_left, lowestProduct_add_left, map_add, hx, hx']
  | single b r =>
    rw [F.left_single, lowestProduct_smul_left]
    induction y using Finsupp.induction_linear with
    | zero =>
      rw [LowestValues.right, Finsupp.sum_zero_index, lowestProduct_zero_right,
        lowestProduct_zero_right, map_zero, mul_zero]
    | add y y' hy hy' =>
      rw [F.right_add, lowestProduct_add_right, lowestProduct_add_right, map_add, hy, hy', mul_add]
    | single c s =>
      rw [F.right_single, lowestProduct_smul_right, lowestProduct_eq,
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_mul, map_mul,
        i.ring, i.ring, i.ring, hF.product, mul_assoc]

end IsInduced

end LinkChoices

end KnotContact

end

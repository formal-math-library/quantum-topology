/-
Lemmas only: a sector with a free axis is a sector in a plane.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.PlaneShare
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignShare
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Sectors with a free axis

Where a sector reaches no sheet on one axis and the signs of its faces do not change across that
axis, its indicator and its sign share are those of a sector in the plane of the other two axes,
turned so that it is closed upwards.

## Main definitions

* `FloerLinks.Lattice.IsPlanarAt`, `IsShareOfSign`, `PlaneModel`

## Main results

* `FloerLinks.Lattice.IsPlanarAt.exists_planeModel`
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- On the axis `C` the sector reaches no sheet and the signs of its faces do not change. -/
structure IsPlanarAt (sheets : Set Square) (neg : Square → Bool) (v : Vertex) (o : Octant)
    (A B C : Plane) : Prop where
  /-- The plane has two axes. -/
  ne : A ≠ B
  /-- The free axis is a third. -/
  neA : A ≠ C
  /-- The free axis is a third. -/
  neB : B ≠ C
  /-- No face of the sector is normal to the free axis. -/
  free : ∀ a, SameSector sheets v o a → ¬IsExposed sheets v a C
  /-- The signs do not change across the free axis. -/
  sign : ∀ a r, SameSector sheets v o a → IsExposed sheets v a r →
    (IsNegFace sheets neg v (a.flip C) r ↔ IsNegFace sheets neg v a r)

/-- All faces of the sector weighted on both sides have the sign `s`. -/
def IsShareOfSign (sheets : Set Square) (neg : Square → Bool) (v : Vertex) (o : Octant)
    (p : ℝ × ℝ × ℝ) (s : ℝ) : Prop :=
  ∀ a r, SameSector sheets v o a → IsExposed sheets v a r → 0 < octantWeight v a p →
    0 < octantWeight v (a.flip r) p → faceUnit sheets neg v a r = s

/-- The share of one side on an axis. -/
def axisShare (v : Vertex) (A : Plane) (up : Bool) (p : ℝ × ℝ × ℝ) : ℝ :=
  sideWeight up (pointCoord A p - normalCoord A v)

/-- The octant with the given sides. -/
def ofSide (f : Plane → Bool) : Octant := (f .yz, f .xz, f .xy)

/-- The sides of the octant with the given sides. -/
@[simp] theorem side_ofSide (f : Plane → Bool) (q : Plane) : (ofSide f).side q = f q := by
  cases q <;> rfl

/-- What a sector with a free axis shows in the plane of the two others. -/
structure PlaneModel (sheets : Set Square) (neg : Square → Bool) (v : Vertex) (o : Octant)
    (A B : Plane) where
  /-- The sides to which the sector is closed. -/
  up : Plane → Bool
  /-- The sector in the plane. -/
  sector : Bool → Bool → Bool
  /-- The signs of the faces on the first axis. -/
  signA : Bool → Bool → ℝ
  /-- The signs of the faces on the second axis. -/
  signB : Bool → Bool → ℝ
  /-- It is closed upwards. -/
  isUp : IsUpSector sector
  /-- The signs are units. -/
  unitA : ∀ i j, signA i j = 1 ∨ signA i j = -1
  /-- The signs are units. -/
  unitB : ∀ i j, signB i j = 1 ∨ signB i j = -1
  /-- The indicator is that in the plane. -/
  fun_eq : ∀ p, sectorFun sheets v o p =
    planeFun sector (axisShare v A (up A) p) (axisShare v B (up B) p)
  /-- The sign share is that in the plane. -/
  share_eq : ∀ p, signShare sheets neg v o p =
    planeShare sector signA signB (axisShare v A (up A) p) (axisShare v B (up B) p)
  /-- The weights of the faces are those in the plane. -/
  faceShare_eq : ∀ p, faceShare sheets v o p =
    planeShare sector (fun _ _ => 1) (fun _ _ => 1) (axisShare v A (up A) p)
      (axisShare v B (up B) p)
  /-- Faces of one sign are the same in the plane. -/
  pure_iff : ∀ p s, IsShareOfSign sheets neg v o p s ↔
    IsPlanePure sector signA signB (axisShare v A (up A) p) (axisShare v B (up B) p) s
  /-- The sector reaches sheets on the first axis exactly when it has an edge there. -/
  exposed_iff : (∃ a, SameSector sheets v o a ∧ IsExposed sheets v a A) ↔
    ¬∀ i j, sector (!i) j = sector i j

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {o : Octant} {A B C : Plane}

/-- A unit is minus one or one. -/
theorem faceUnit_unit (a : Octant) (r : Plane) :
    faceUnit sheets neg v a r = 1 ∨ faceUnit sheets neg v a r = -1 := by
  rw [faceUnit]
  split_ifs <;> simp

/-- Exchanging the axes keeps planarity. -/
theorem IsPlanarAt.swap (h : IsPlanarAt sheets neg v o A B C) :
    IsPlanarAt sheets neg v o B A C :=
  ⟨h.ne.symm, h.neB, h.neA, h.free, h.sign⟩

/-- A step across the free axis keeps the sector. -/
theorem IsPlanarAt.sameSector_flip (h : IsPlanarAt sheets neg v o A B C) {a : Octant}
    (ha : SameSector sheets v o a) : SameSector sheets v o (a.flip C) :=
  ha.trans (SameSector.flip (h.free a ha))

/-- A sector is closed to the side from which it reaches sheets. -/
theorem exists_closedSide (hac : IsAcuteAt sheets v) (o : Octant) (r : Plane) :
    ∃ u : Bool, ∀ a, SameSector sheets v o a → a.side r = (!u) →
      SameSector sheets v o (a.flip r) := by
  by_cases hex : ∃ b, SameSector sheets v o b ∧ IsExposed sheets v b r
  · obtain ⟨b, hb, hbe⟩ := hex
    refine ⟨b.side r, fun a ha hside => ha.trans (SameSector.flip fun he => ?_)⟩
    have := hac a b r (ha.symm.trans hb) he hbe
    rw [hside] at this
    simp at this
  · exact ⟨true, fun a ha _ => ha.trans (SameSector.flip fun he => hex ⟨a, ha, he⟩)⟩

/-- **A sector with a free axis has a model in the plane.** -/
theorem IsPlanarAt.exists_planeModel (h : IsPlanarAt sheets neg v o A B C)
    (hac : IsAcuteAt sheets v) : Nonempty (PlaneModel sheets neg v o A B) := by
  classical
  have hall : ∀ q : Plane, q = A ∨ q = B ∨ q = C := fun q => by
    have := h.ne; have := h.neA; have := h.neB
    cases q <;> cases A <;> cases B <;> cases C <;> simp_all
  choose up hup using exists_closedSide hac o
  let oct : Bool → Bool → Bool → Octant := fun i j c => ofSide fun q =>
    if q = A then i == up A else if q = B then j == up B else c
  have hoA : ∀ i j c, (oct i j c).side A = (i == up A) := fun i j c => by simp [oct]
  have hoB : ∀ i j c, (oct i j c).side B = (j == up B) := fun i j c => by
    simp [oct, h.ne.symm]
  have hoC : ∀ i j c, (oct i j c).side C = c := fun i j c => by
    simp [oct, h.neA.symm, h.neB.symm]
  have hext : ∀ {a b : Octant}, a.side A = b.side A → a.side B = b.side B →
      a.side C = b.side C → a = b := fun ha hb hc => Octant.ext_side fun q => by
    rcases hall q with rfl | rfl | rfl
    exacts [ha, hb, hc]
  have hnot : ∀ i u : Bool, (!(i == u)) = ((!i) == u) := fun i u => by cases i <;> cases u <;> rfl
  have hflipA : ∀ i j c, (oct i j c).flip A = oct (!i) j c := fun i j c => hext
    (by rw [Octant.side_flip_self, hoA, hoA, hnot])
    (by rw [Octant.side_flip_of_ne _ h.ne.symm, hoB, hoB])
    (by rw [Octant.side_flip_of_ne _ h.neA.symm, hoC, hoC])
  have hflipB : ∀ i j c, (oct i j c).flip B = oct i (!j) c := fun i j c => hext
    (by rw [Octant.side_flip_of_ne _ h.ne, hoA, hoA])
    (by rw [Octant.side_flip_self, hoB, hoB, hnot])
    (by rw [Octant.side_flip_of_ne _ h.neB.symm, hoC, hoC])
  have hflipC : ∀ i j c, (oct i j c).flip C = oct i j (!c) := fun i j c => hext
    (by rw [Octant.side_flip_of_ne _ h.neA, hoA, hoA])
    (by rw [Octant.side_flip_of_ne _ h.neB, hoB, hoB])
    (by rw [Octant.side_flip_self, hoC, hoC])
  have hbij : Function.Bijective fun x : Bool × Bool × Bool => oct x.1 x.2.1 x.2.2 := by
    refine Function.Injective.bijective_of_nat_card_le (fun x y hxy => ?_) le_rfl
    have e₁ := congrArg (fun a : Octant => a.side A) hxy
    have e₂ := congrArg (fun a : Octant => a.side B) hxy
    have e₃ := congrArg (fun a : Octant => a.side C) hxy
    simp only [hoA, hoB, hoC] at e₁ e₂ e₃
    have : ∀ i i' u : Bool, (i == u) = (i' == u) → i = i' := by decide
    exact Prod.ext (this _ _ _ e₁) (Prod.ext (this _ _ _ e₂) e₃)
  let m : Bool → Bool → Bool := fun i j => decide (SameSector sheets v o (oct i j false))
  have hmem : ∀ i j c, SameSector sheets v o (oct i j c) ↔ m i j = true := fun i j c => by
    simp only [m, decide_eq_true_iff]
    cases c
    · rfl
    · refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> simpa [hflipC] using h.sameSector_flip hs
  have hexA : ∀ i j c, m i j = true →
      (IsExposed sheets v (oct i j c) A ↔ m (!i) j = false) := fun i j c hm => by
    rw [← Bool.not_eq_true, ← hmem (!i) j c, ← hflipA]
    exact ⟨fun he hs => (hac.sameSector_flip_iff.1 (((hmem i j c).2 hm).symm.trans hs)) he,
      fun hn => by_contra fun he => hn (((hmem i j c).2 hm).trans (SameSector.flip he))⟩
  have hexB : ∀ i j c, m i j = true →
      (IsExposed sheets v (oct i j c) B ↔ m i (!j) = false) := fun i j c hm => by
    rw [← Bool.not_eq_true, ← hmem i (!j) c, ← hflipB]
    exact ⟨fun he hs => (hac.sameSector_flip_iff.1 (((hmem i j c).2 hm).symm.trans hs)) he,
      fun hn => by_contra fun he => hn (((hmem i j c).2 hm).trans (SameSector.flip he))⟩
  let σ : Bool → Bool → ℝ := fun i j => faceUnit sheets neg v (oct i j false) A
  let τ : Bool → Bool → ℝ := fun i j => faceUnit sheets neg v (oct i j false) B
  have hsign : ∀ i j c r, m i j = true → IsExposed sheets v (oct i j c) r →
      faceUnit sheets neg v (oct i j false) r = faceUnit sheets neg v (oct i j c) r := by
    intro i j c r hm he
    cases c
    · rfl
    · have := h.sign _ r ((hmem i j true).2 hm) he
      rw [hflipC] at this
      simp only [Bool.not_true] at this
      simp [faceUnit, this]
  let X : ℝ × ℝ × ℝ → ℝ := axisShare v A (up A)
  let Z : ℝ × ℝ × ℝ → ℝ := axisShare v B (up B)
  have hwt : ∀ (i u : Bool) (t : ℝ), sideWeight (i == u) t = planeWeight i (sideWeight u t) :=
    fun i u t => by cases i <;> cases u <;> simp [sideWeight, planeWeight]
  have hweight : ∀ i j c p, octantWeight v (oct i j c) p =
      planeWeight i (X p) * planeWeight j (Z p) *
        sideWeight c (pointCoord C p - normalCoord C v) := fun i j c p => by
    rw [octantWeight, show planes = {A, B, C} from
      (Finset.ext fun q => by simpa using hall q), prod_insert (by simp [h.ne, h.neA]),
      prod_insert (by simp [h.neB]), prod_singleton, hoA, hoB, hoC, hwt, hwt, mul_assoc]
    rfl
  have hsum : ∀ G : Octant → ℝ, ∑ a ∈ sector sheets v o, G a =
      ∑ i, ∑ j, if m i j then G (oct i j true) + G (oct i j false) else 0 := fun G => by
    rw [show sector sheets v o = univ.filter fun a => SameSector sheets v o a from
      Finset.ext fun a => by simp [mem_sector], sum_filter,
      ← (Equiv.ofBijective _ hbij).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [Equiv.ofBijective_apply, hmem]
    cases m i j <;> simp
  have hC1 : ∀ p, sideWeight true (pointCoord C p - normalCoord C v) +
      sideWeight false (pointCoord C p - normalCoord C v) = 1 := fun p => sideWeight_add _ _
  have hshare : ∀ f : Octant → Plane → ℝ, (∀ i j c r, m i j = true →
      IsExposed sheets v (oct i j c) r → f (oct i j false) r = f (oct i j c) r) →
      ∀ p, ∑ x ∈ sectorFaces sheets v o, f x.1 x.2 * faceWeight v x.1 x.2 p =
        planeShare m (fun i j => f (oct i j false) A) (fun i j => f (oct i j false) B)
          (X p) (Z p) := by
    intro f hs p
    rw [sectorFaces, sum_filter, sum_product, hsum, planeShare]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hm : m i j = true
    swap
    · simp [hm]
    rw [if_pos hm, if_pos hm,
      show planes = {A, B, C} from (Finset.ext fun q => by simpa using hall q),
      sum_insert (by simp [h.ne, h.neA]), sum_insert (by simp [h.neB]), sum_singleton,
      sum_insert (by simp [h.ne, h.neA]), sum_insert (by simp [h.neB]), sum_singleton]
    simp only [if_neg (h.free _ ((hmem i j true).2 hm)), if_neg (h.free _ ((hmem i j false).2 hm)),
      hexA i j _ hm, hexB i j _ hm, add_zero]
    simp only [faceWeight, hweight, hoA, hoB, hnot, hwt]
    rw [add_add_add_comm]
    congr 1
    · by_cases hA : m (!i) j = false
      · rw [if_pos hA, if_pos hA, if_neg (by simp [hA]),
          ← hs i j true A hm ((hexA i j true hm).2 hA)]
        linear_combination (norm := (simp only [X, Z, axisShare]; ring))
          (f (oct i j false) A * planeWeight i (X p) * planeWeight j (Z p) *
          planeWeight (!i) (X p)) * hC1 p
      · rw [if_neg hA, if_neg hA, if_pos (by simpa using hA), add_zero]
    · by_cases hB : m i (!j) = false
      · rw [if_pos hB, if_pos hB, if_neg (by simp [hB]),
          ← hs i j true B hm ((hexB i j true hm).2 hB)]
        linear_combination (norm := (simp only [X, Z, axisShare]; ring))
          (f (oct i j false) B * planeWeight i (X p) * planeWeight j (Z p) *
          planeWeight (!j) (Z p)) * hC1 p
      · rw [if_neg hB, if_neg hB, if_pos (by simpa using hB), add_zero]
  refine ⟨⟨up, m, σ, τ, ⟨?_, fun j hj => ?_, fun i hi => ?_⟩, fun i j => faceUnit_unit _ _,
    fun i j => faceUnit_unit _ _, fun p => ?_, fun p => ?_, fun p => ?_, fun p s => ?_, ?_⟩⟩
  rotate_left 1
  · have := hup A _ ((hmem false j false).2 hj) (by rw [hoA]; cases up A <;> rfl)
    rwa [hflipA, hmem] at this
  · have := hup B _ ((hmem i false false).2 hi) (by rw [hoB]; cases up B <;> rfl)
    rwa [hflipB, hmem] at this
  · rw [sectorFun, hsum, planeFun]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [hweight, hweight, ← mul_add, hC1, mul_one]
    · rfl
  · exact hshare (faceUnit sheets neg v) hsign p
  · simpa [faceShare] using hshare (fun _ _ => 1) (fun _ _ _ _ _ _ => rfl) p
  · -- faces weighted on both sides
    have hX : 0 ≤ X p ∧ X p ≤ 1 := ⟨sideWeight_nonneg _ _, by
      show sideWeight (up A) (pointCoord A p - normalCoord A v) ≤ 1
      linarith [sideWeight_add (up A) (pointCoord A p - normalCoord A v),
        sideWeight_nonneg (!up A) (pointCoord A p - normalCoord A v)]⟩
    have hZ : 0 ≤ Z p ∧ Z p ≤ 1 := ⟨sideWeight_nonneg _ _, by
      show sideWeight (up B) (pointCoord B p - normalCoord B v) ≤ 1
      linarith [sideWeight_add (up B) (pointCoord B p - normalCoord B v),
        sideWeight_nonneg (!up B) (pointCoord B p - normalCoord B v)]⟩
    have hw0 : ∀ i {x : ℝ}, 0 ≤ x ∧ x ≤ 1 → 0 ≤ planeWeight i x := fun i x hx => by
      cases i <;> simp [planeWeight] <;> linarith
    have hC0 : ∀ c, 0 ≤ sideWeight c (pointCoord C p - normalCoord C v) := fun c =>
      sideWeight_nonneg _ _
    have hIoo : ∀ {x : ℝ}, 0 ≤ x ∧ x ≤ 1 → ∀ i, (0 < planeWeight i x ∧ 0 < planeWeight (!i) x ↔
        x ∈ Set.Ioo 0 1) := fun {x} _ i => by
      cases i <;> simp [planeWeight, and_comm]
    have hpos : ∀ i j c, 0 < octantWeight v (oct i j c) p ↔ 0 < planeWeight i (X p) ∧
        0 < planeWeight j (Z p) ∧ 0 < sideWeight c (pointCoord C p - normalCoord C v) := by
      intro i j c
      rw [hweight, (mul_nonneg (mul_nonneg (hw0 i hX) (hw0 j hZ)) (hC0 c)).lt_iff_ne',
        mul_ne_zero_iff, mul_ne_zero_iff, (hw0 i hX).lt_iff_ne', (hw0 j hZ).lt_iff_ne',
        (hC0 c).lt_iff_ne', and_assoc]
    obtain ⟨c, hc⟩ : ∃ c, 0 < sideWeight c (pointCoord C p - normalCoord C v) := by
      by_contra! hn
      linarith [hC1 p, hn true, hn false]
    refine ⟨fun hp => ⟨fun i j hw => ?_, fun i j hw => ?_⟩, fun ⟨hpA, hpB⟩ a r ha he hw hw' => ?_⟩
    · obtain ⟨hm, hm', hx, hz⟩ := hw
      obtain ⟨hx₁, hx₂⟩ := (hIoo hX i).2 hx
      have := hp (oct i j c) A ((hmem i j c).2 hm) ((hexA i j c hm).2 hm')
        ((hpos i j c).2 ⟨hx₁, hz, hc⟩) (by rw [hflipA]; exact (hpos _ j c).2 ⟨hx₂, hz, hc⟩)
      rwa [← hsign i j c A hm ((hexA i j c hm).2 hm')] at this
    · obtain ⟨hm, hm', hz, hx⟩ := hw
      obtain ⟨hz₁, hz₂⟩ := (hIoo hZ j).2 hz
      have := hp (oct i j c) B ((hmem i j c).2 hm) ((hexB i j c hm).2 hm')
        ((hpos i j c).2 ⟨hx, hz₁, hc⟩) (by rw [hflipB]; exact (hpos i _ c).2 ⟨hx, hz₂, hc⟩)
      rwa [← hsign i j c B hm ((hexB i j c hm).2 hm')] at this
    · obtain ⟨⟨i, j, c'⟩, rfl⟩ := hbij.2 a
      have hm := (hmem i j c').1 ha
      obtain ⟨hx, hz, -⟩ := (hpos i j c').1 hw
      rcases hall r with rfl | rfl | rfl
      · rw [hflipA] at hw'
        rw [← hsign i j c' r hm he]
        exact hpA i j ⟨hm, (hexA i j c' hm).1 he,
          (hIoo hX i).1 ⟨hx, ((hpos _ j c').1 hw').1⟩, hz⟩
      · rw [hflipB] at hw'
        rw [← hsign i j c' r hm he]
        exact hpB i j ⟨hm, (hexB i j c' hm).1 he,
          (hIoo hZ j).1 ⟨hz, ((hpos i _ c').1 hw').2.1⟩, hx⟩
      · exact absurd he (h.free _ ha)
  · refine ⟨fun ⟨a, ha, he⟩ hn => ?_, fun hn => by_contra fun hex => hn fun i j => ?_⟩
    · obtain ⟨⟨i, j, c⟩, rfl⟩ := hbij.2 a
      have hm := (hmem i j c).1 ha
      simpa [(hexA i j c hm).1 he, hm] using hn i j
    · by_contra hne
      cases hm : m i j
      · have hm' : m (!i) j = true := by simpa [hm] using hne
        exact hex ⟨oct (!i) j false, (hmem _ j false).2 hm',
          (hexA _ j false hm').2 (by rwa [Bool.not_not])⟩
      · exact hex ⟨oct i j false, (hmem i j false).2 hm,
          (hexA i j false hm).2 (by simpa [hm] using hne)⟩
  · obtain ⟨⟨i, j, c⟩, e⟩ := hbij.2 o
    have h1 : m i j = true := (hmem i j c).1 ((e : oct i j c = o).symm ▸ .refl)
    have h2 : m true j = true := by
      cases i
      · have := hup A _ ((hmem false j false).2 h1) (by rw [hoA]; cases up A <;> rfl)
        rwa [hflipA, hmem] at this
      · exact h1
    cases j
    · have := hup B _ ((hmem true false false).2 h2) (by rw [hoB]; cases up B <;> rfl)
      rwa [hflipB, hmem] at this
    · exact h2

end FloerLinks.Lattice

end

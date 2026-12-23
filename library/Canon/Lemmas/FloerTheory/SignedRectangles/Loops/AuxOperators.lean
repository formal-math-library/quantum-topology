/-
Lemmas only: signed discs and loops of the pairs of the auxiliary quadruple in every multiplicity.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.ExponentLevels
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.LensSums
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.LoopUnits
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPairs

/-!
# Signed discs of the auxiliary pairs

In a pair of the auxiliary quadruple let every lens to a flip have a unit as signed count and let
the two lenses at each flip of a tuple of upper crossings cancel.  Then a loop at one of the two
families flips one band at a time in each sector, so where signed pairs of discs add up to zero
over each class the signed discs are zero in every multiplicity.  A loop off the pair has the
operator zero, and on the auxiliary family and the longitude the two loops are opposite (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Section 9.1,
with signs).

## Main definitions

* `FloerTheory.SignedRectangles.IsSignedLensPath`: what is used of the signs of a path.

## Main results

* `FloerTheory.SignedRectangles.IsSignedLensPath.isFlipped`: the flips of a sector.
* `FloerTheory.SignedRectangles.IsSignedLensPath.levels_eq_zero`: the discs are zero.
* `FloerTheory.SignedRectangles.loopLevels_auxLoop_true`: the two loops are opposite.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Degeneration (Gen Cls Disc Composable exponent)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {hε8 : ε < 1 / 8}
  {hr : ε ≤ F.radius} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Λ : Type*} [CommRing Λ] {R : Type*} [CommRing R]

variable (hε hε' hε8 hr hS hconn) in
/-- What is used of the signs of a path of two families: a table in which every lens to a flip
has a unit as signed count and the two lenses at each flip of a tuple of upper crossings cancel. -/
def IsSignedLensPath (U : Λ) (a b : Fin 4) (hab : a ≠ b)
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (sg : ∀ y x, Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x → R) : Prop :=
  ∃ T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b)),
    F.IsAuxTable T ∧
      IsLensPair (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T Sum.inl
        (auxValues t U) (F.auxPoints ε) (auxBaseIndex t) J ∧
      (∀ (y x : ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).Generator) i s,
        IsFlip T Sum.inl y.1 x.1 i →
        IsUnit (lensSign (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T sg
          y x (i, s))) ∧
      ∀ (top y : ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).Generator) i,
        lowerCount T Sum.inl top.1 = 0 → IsFlip T Sum.inl top.1 y.1 i →
        lensSign (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T sg top y (i, true) +
          lensSign (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T sg top y
            (i, false) = 0

variable {F}

omit [RiemannSurface S] [Nonempty S] in
/-- A tuple of upper crossings has no lower one. -/
theorem lowerCount_auxTuple_upper {a b : Fin 4}
    {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
    (hT : F.IsAuxTable T) (p : ↥(F.auxMeets hε hε' a b)) :
    lowerCount T Sum.inl (F.auxTuple ε a b (fun _ => true) p) = 0 := by
  simpa using hT.lowerCount_auxTuple (fun _ => true) p

namespace IsSignedLensPath

variable {U : Λ} {a b : Fin 4} {hab : a ≠ b}
  {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {sg : ∀ y x, Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x → R}
  (h : IsSignedLensPath F hε hε' hε8 hr hS hconn U a b hab sg)
include h

/-- It is such a path without the signs. -/
theorem isAuxLensPath : F.IsAuxLensPath hε hε' hε8 hr hS hconn U a b hab J :=
  h.imp fun _ hT => ⟨hT.1, hT.2.1⟩

/-- **The tuples of upper crossings are cycles** in every multiplicity. -/
theorem levelCount_eq_zero {p : S} (hp : p ∈ F.auxMeets hε hε' a b)
    {top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (htop : top.1 = F.auxTuple ε a b (fun _ => true) p)
    (y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)) (n : ℤ) :
    levelCount (sg top y) (fun d m => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' b) (F.auxPoints ε (auxBaseIndex t)) d.1.1 m) n = 0 := by
  obtain ⟨T, hT, hl, -, hcancel⟩ := h
  have h0 : lowerCount T Sum.inl top.1 = 0 := htop ▸ lowerCount_auxTuple_upper hT ⟨p, hp⟩
  exact levelCount_top_eq_zero hl (top := top) h0 (fun y i => hcancel top y i h0) y n

/-- **A loop at one of the families flips one band at a time** in each sector. -/
theorem isFlipped [Fintype (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))]
    [DecidableEq (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))]
    (hε20 : ε < 1 / 20) (hlt : a < b) {third : Bool}
    (hc : auxLoopFamily third = a ∨ auxLoopFamily third = b) :
    ∃ D : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) → ℕ,
      ∀ p ∈ F.auxMeets hε hε' a b, ∀ top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b),
        top.1 = F.auxTuple ε a b (fun _ => true) p →
      D top = 0 ∧ (¬(a = 0 ∧ b = 2) → ∀ x, D x = 0 → x = top) ∧
      IsFlipped (fun i => loopLevels (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
          (F.auxPoints ε) (auxBaseIndex t) sg (auxLoopValues third i)) D top
        {x | a = 0 → b = 2 → (F.lowCrossing ε ∈ SymmetricProductSpace.points x.1 ↔
          F.lowCrossing ε ∈ SymmetricProductSpace.points top.1)} := by
  obtain ⟨T, hT, hl, hunit, -⟩ := h
  have hε4 : ε < 1 / 4 := by linarith
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  obtain ⟨side, c, hac⟩ := exists_lensValue_auxLoopValues_eq (Λ := R) F hT hε20 hlt hc
  refine ⟨fun x => lowerCount T Sum.inl x.1, fun p hp top htop => ?_⟩
  have h0 : lowerCount T Sum.inl top.1 = 0 := htop ▸ lowerCount_auxTuple_upper hT ⟨p, hp⟩
  refine ⟨h0, fun h02 x hx => Subtype.ext (hT.eq_of_lowerCount_eq_zero hε4 hr hlt hd x.2 top.2 hx h0
    fun ha hb => absurd ⟨ha, hb⟩ h02), ?_⟩
  have hflipped := isFlipped_loopLevels (a := fun i => auxLoopValues third i) (c := fun _ => c)
    (side := fun _ => side) hl hunit (fun i j s => (hac i j s).trans (by convert rfl))
    (X := {x | a = 0 → b = 2 → (F.lowCrossing ε ∈ SymmetricProductSpace.points x.1 ↔
      F.lowCrossing ε ∈ SymmetricProductSpace.points top.1)})
    (fun x hx y hxy ha hb => by
      subst ha hb
      obtain ⟨φ⟩ := hxy
      exact (F.lowCrossing_mem_iff_of_class hε hε' hε4 hr φ).symm.trans (hx rfl rfl))
    (top := top) (fun _ _ => Iff.rfl)
    (fun x hx h' => Subtype.ext (hT.eq_of_lowerCount_eq_zero hε4 hr hlt hd x.2 top.2 h' h0 hx))
    fun x hx i hi => by
      obtain ⟨y, hy, hflip, hs⟩ := hT.exists_flip hε4 hr hd x.2 hi
      exact ⟨⟨y, hy⟩, fun ha hb => (hs ha hb).trans (hx ha hb), hflip⟩
  obtain ⟨hmem, hclosed, hraise, hflip⟩ := hflipped
  exact ⟨hmem, hclosed, hraise, fun x hx hne => by
    obtain ⟨i, y, hy, hD, v, hv⟩ := hflip x hx hne
    exact ⟨i, y, hy, hD, v, fun x' => (hv x').trans (by
      split_ifs <;> first | rfl | contradiction)⟩⟩

/-- **The signed discs are zero in every multiplicity** where one of the families has a loop and
signed pairs of discs add up to zero over each class. -/
theorem levels_eq_zero [Fintype (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))]
    (hε20 : ε < 1 / 20) (hlt : a < b) {third : Bool}
    (hc : auxLoopFamily third = a ∨ auxLoopFamily third = b)
    (hlev : DiscLevelled (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε)
      (auxBaseIndex t) J)
    (hsum : ∀ x z e,
      Finite {d : Composable (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J x z //
        exponent (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε)
          (Degeneration.glue d) = e} →
      ∑ᶠ d : {d : Composable (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J x z //
        exponent (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε)
          (Degeneration.glue d) = e}, sg x d.1.1 d.1.2.1 * sg d.1.1 z d.1.2.2 = 0)
    (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)) (n : ℤ) :
    levelCount (sg x y) (fun d m => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' b) (F.auxPoints ε (auxBaseIndex t)) d.1.1 m) n = 0 := by
  classical
  have hε4 : ε < 1 / 4 := by linarith
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  have hoff := fun k c j (hm : F.auxPoints ε k ∈ range (F.auxFamilies hε hε' c j)) =>
    F.auxPoints_notMem hε hε' hε8 hr k c (mem_iUnion.2 ⟨j, hm⟩)
  refine levels_eq_zero_of_sectors
    (D := fun p q => levelCount (sg p q) fun d m => IsClassMultiplicity
      (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxPoints ε (auxBaseIndex t)) d.1.1 m)
    (E := fun i => loopLevels (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε)
      (auxBaseIndex t) sg (auxLoopValues third i))
    (fun z => ?_) (fun x y k hk => ?_) (fun i x z k => ?_) x y n
  · obtain ⟨T, hT, -⟩ := id h
    obtain ⟨s, p, hz⟩ := hT.exists_eq_auxTuple hd z.2
    let top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) :=
      ⟨_, F.auxTuple_mem hε hε' (fun _ => true) p.2⟩
    obtain ⟨D, hD⟩ := h.isFlipped hε20 hlt hc
    obtain ⟨-, -, hflip⟩ := hD p.1 p.2 top rfl
    refine ⟨D, top, _, ?_, hflip, h.levelCount_eq_zero p.2 (top := top) rfl⟩
    intro ha hb
    subst ha hb
    rw [hz]
    exact (hT.mem_auxTuple_meet_iff s p ⟨F.lowCrossing ε, (F.mem_auxMeets_iff hε hε' hε4 hr hlt).2
      (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩)⟩).trans (hT.mem_auxTuple_meet_iff (fun _ => true) p _).symm
  · have : IsEmpty {d : Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J x y //
        IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
          (F.auxPoints ε (auxBaseIndex t)) d.1.1 k} :=
      ⟨fun d => absurd ((hlev x y).nonneg _ d.1 k d.2) (by omega)⟩
    exact finsum_of_isEmpty _
  · rw [add_comm]
    exact convolve_loopLevels_add_eq_zero
      (fun k j => ⟨hoff k a j, hoff k b j⟩) hlev k (hsum x z) (auxLoopValues third i)

end IsSignedLensPath

variable {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
  TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}

omit [RiemannSurface S] [Nonempty S] in
/-- The points are off the two curves of each index. -/
theorem auxPoints_notMem_range (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius) (k : Fin (auxCount t))
    (a : Fin 4) (j : Fin (t + 1)) : F.auxPoints ε k ∉ range (F.auxFamilies hε hε' a j) :=
  fun hm => F.auxPoints_notMem hε hε' hε8 hr k a (mem_iUnion.2 ⟨j, hm⟩)

/-- **A loop off a pair has the operator zero** in every multiplicity. -/
theorem loopLevels_auxLoop_eq_zero (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius) {a b : Fin 4}
    {sg : ∀ y x, Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x → R} {third : Bool}
    (ha : auxLoopFamily third ≠ a) (hb : auxLoopFamily third ≠ b)
    (hlev : DiscLevelled (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε)
      (auxBaseIndex t) J) (i : Fin t)
    (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)) (n : ℤ) :
    loopLevels (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε) (auxBaseIndex t)
      sg (auxLoopValues third i) x y n = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun d =>
    (congrArg (· * sg x y d.1) (sum_exponent_auxLoop_eq_zero F hε8 hr ha hb d.1.1.1
      (fun k r => (hlev x y).nonneg k d.1 r) i)).trans (zero_mul _)

/-- **On the auxiliary family and the longitude the two operators are opposite.** -/
theorem loopLevels_auxLoop_true (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    {sg : ∀ y x, Disc (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) J y x → R}
    (hlev : DiscLevelled (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) (F.auxPoints ε)
      (auxBaseIndex t) J) (i : Fin t)
    (x y : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)) (n : ℤ) :
    loopLevels (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) (F.auxPoints ε) (auxBaseIndex t)
        sg (auxLoopValues true i) x y n =
      -loopLevels (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) (F.auxPoints ε)
        (auxBaseIndex t) sg (auxLoopValues false i) x y n := by
  rw [loopLevels, loopLevels, levelCount, levelCount, ← finsum_neg_distrib]
  exact finsum_congr fun d => (congrArg (· * sg x y d.1) (sum_exponent_auxLoop_true F hε8 hr
    d.1.1.1 (fun k r => (hlev x y).nonneg k d.1 r) i)).trans (neg_mul _ _)

end FloerTheory.SignedRectangles

/-
Lemmas only: signs turned by the jumps at the loops, read from the multiplicities.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.JumpWeight
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.GlobalTurn
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.UnitLensPaths

/-!
# The turn of the lenses read from multiplicities

The turn by the jumps at the loops is a weight by differences of multiplicities at the points
beside the loops, so it multiplies where multiplicities add and is, for a disc, the turn of its
domain.  Units at the lenses stay units under it, and one turn makes the tops of the three pairs
of consecutive families cancel (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.loopTurn`: the weight.
* `FloerTheory.SignedRectangles.turnedDiscs`: signs of discs with that weight.

## Main results

* `FloerTheory.SignedRectangles.IsUnitLensPath.turn`: units stay units.
* `FloerTheory.SignedRectangles.exists_turn_isSignedLensPath`: the three pairs at once.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Degeneration (Gen Disc)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The product, over the bands and families, of a sign to the power of the difference of the
multiplicities that `M` reads at the two points beside the loop. -/
def loopTurn (ε : ℝ) (u : Fin t → Fin 4 → ℤˣ) (M : S → ℤ → Prop) : ℤ :=
  multiWeight (fun c : Fin t × Fin 4 => u c.1 c.2)
    (fun c => M (F.loopPoint ε c.1 (ε / 10) c.2)) (fun c => M (F.loopPoint ε c.1 (-(ε / 10)) c.2))

/-- The turn in a ring is the weight of the images of the signs. -/
theorem intCast_loopTurn {R : Type*} [CommRing R] (u : Fin t → Fin 4 → ℤˣ) (M : S → ℤ → Prop) :
    (loopTurn F ε u M : R) =
      multiWeight (fun c : Fin t × Fin 4 => Units.map (Int.castRingHom R).toMonoidHom (u c.1 c.2))
        (fun c => M (F.loopPoint ε c.1 (ε / 10) c.2))
        (fun c => M (F.loopPoint ε c.1 (-(ε / 10)) c.2)) := by
  rw [loopTurn, ← eq_intCast (Int.castRingHom R), multiWeight, multiWeight, map_prod]
  exact Finset.prod_congr rfl fun c _ => by simp only [jumpWeight, ← map_zpow]; rfl

variable {M M' M'' : S → ℤ → Prop} {f : S → ℤ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
  (hr : ε ≤ F.radius) (u : Fin t → Fin 4 → ℤˣ)
  (hM : ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∃! n, M q n)
include hε8 hr hM

/-- Read from a function, the turn is that of the function. -/
theorem loopTurn_eq (hf : ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), M q (f q)) :
    loopTurn F ε u M = (jumpTurn F ε u f : ℤ) := by
  have habs : |ε / 10| = ε / 10 := abs_of_pos (by linarith)
  have habs' : |-(ε / 10)| = ε / 10 := by rwa [abs_neg]
  rw [loopTurn, multiWeight, jumpTurn, Units.coe_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hp := F.loopPoint_notMem hε hε' hε8 hr i c habs
  have hn := F.loopPoint_notMem hε hε' hε8 hr i c habs'
  exact jumpWeight_eq (u i c) (hM _ hp) (hM _ hn) (hf _ hp) (hf _ hn)

/-- The turn multiplies where the multiplicities add. -/
theorem loopTurn_mul (hM' : ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∃! n, M' q n)
    (hM'' : ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∃! n, M'' q n)
    (hadd : ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∀ k l, M q k → M' q l →
      M'' q (k + l)) :
    loopTurn F ε u M * loopTurn F ε u M' = loopTurn F ε u M'' := by
  have habs : |ε / 10| = ε / 10 := abs_of_pos (by linarith)
  have habs' : |-(ε / 10)| = ε / 10 := by rwa [abs_neg]
  have hp := fun c : Fin t × Fin 4 => F.loopPoint_notMem hε hε' hε8 hr c.1 c.2 habs
  have hn := fun c : Fin t × Fin 4 => F.loopPoint_notMem hε hε' hε8 hr c.1 c.2 habs'
  exact multiWeight_mul _ (fun c => hM _ (hp c)) (fun c => hM _ (hn c)) (fun c => hM' _ (hp c))
    (fun c => hM' _ (hn c)) (fun c => hM'' _ (hp c)) (fun c => hM'' _ (hn c))
    (fun c => hadd _ (hp c)) fun c => hadd _ (hn c)

omit hM

variable [RiemannSurface S] [Nonempty S]
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ} {Λ : Type*}
  [CommRing Λ] {U : Λ}

omit hε8 hr in
/-- The signs of discs with the turn. -/
def turnedDiscs {a b : Fin 4}
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (sg : ∀ y x, Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x → ℤ)
    (y x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))
    (d : Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x) : ℤ :=
  loopTurn F ε u (fun q => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' b) q d.1.1) * sg y x d

variable {a b : Fin 4} {hab : a ≠ b}
  {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {sg : ∀ y x, Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x → ℤ}

/-- The turned signs of a disc with a domain are the turn of the domain times the signs. -/
theorem turnedDiscs_eq {y x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (d : Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x)
    (hf : IsDomain (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b) d.1.1 f) :
    turnedDiscs F hε hε' u sg y x d = (jumpTurn F ε u f : ℤ) * sg y x d := by
  have hoff : ∀ q ∉ ⋃ c, circleSet (F.auxFamilies hε hε' c),
      ∀ c k, q ∉ range (F.auxFamilies hε hε' c k) :=
    fun q hq c k h => hq (mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨k, h⟩⟩)
  exact congrArg (· * sg y x d) (loopTurn_eq F hε hε' hε8 hr u
    (fun q hq => CLS.existsUnique_hasClassMultiplicity (hoff q hq a) (hoff q hq b) _)
    fun q hq => (hf q (fun h => h.elim (fun h => (mem_iUnion.1 h).elim fun k => hoff q hq a k)
      fun h => (mem_iUnion.1 h).elim fun k => hoff q hq b k) _).2 rfl)

/-- The turn of a lens. -/
theorem lensSign_turnedDiscs
    {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
    (y x : ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).Generator) (n : Fin t × Bool) :
    lensSign (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T
        (turnedDiscs F hε hε' u sg) y x n =
      (jumpTurn F ε u (T.spread (Pi.single n 1)) : ℤ) *
        lensSign (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T sg y x n :=
  lensSign_jumpTurn F hab u (fun _ _ d _ hf => turnedDiscs_eq F hε hε' hε8 hr u d hf) y x n

variable (h : IsUnitLensPath F hε hε' hε8 hr hS hconn U a b hab sg)
include h

/-- **Units at the lenses stay units.** -/
theorem IsUnitLensPath.turn :
    IsUnitLensPath F hε hε' hε8 hr hS hconn U a b hab (turnedDiscs F hε hε' u sg) := by
  obtain ⟨T, hT, hl, hu⟩ := h
  refine ⟨T, hT, hl, fun y x i s hf => ?_⟩
  rw [lensSign_turnedDiscs]
  exact (Units.isUnit _).mul (hu y x i s hf)

omit h

/-- **One turn for the three pairs of consecutive families.** -/
theorem exists_turn_isSignedLensPath (hε20 : ε < 1 / 20)
    {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (sg : ∀ (a b : Fin 4) (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)),
      Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (J a b) x y → ℤ)
    (hunit : ∀ a b (h : a < b), a.1 + 1 = b.1 →
      IsUnitLensPath F hε hε' hε8 hr hS hconn U a b h.ne (sg a b)) :
    ∃ u : Fin t → Fin 4 → ℤˣ, ∀ a b (h : a < b), a.1 + 1 = b.1 →
      IsSignedLensPath F hε hε' hε8 hr hS hconn U a b h.ne (turnedDiscs F hε hε' u (sg a b)) := by
  choose T hT hl hu using fun c : Fin 3 =>
    hunit c.castSucc c.succ Fin.castSucc_lt_succ (by simp)
  obtain ⟨u, hcancel⟩ := exists_jumpTurn_lensSign_cancel F hε20 hr hS hconn hT
    (fun c => sg c.castSucc c.succ) hu
  refine ⟨u, fun a b hab hnext => ?_⟩
  obtain ⟨c, rfl, rfl⟩ : ∃ c : Fin 3, a = c.castSucc ∧ b = c.succ :=
    ⟨⟨a.1, by omega⟩, rfl, Fin.ext hnext.symm⟩
  refine ⟨T c, hT c, hl c, fun y x i s hf => ?_, fun top y i h0 hf => ?_⟩
  · rw [lensSign_turnedDiscs]
    exact (Units.isUnit _).mul (hu c y x i s hf)
  · rw [lensSign_turnedDiscs, lensSign_turnedDiscs]
    exact hcancel c top y i h0 hf

end FloerTheory.SignedRectangles

end

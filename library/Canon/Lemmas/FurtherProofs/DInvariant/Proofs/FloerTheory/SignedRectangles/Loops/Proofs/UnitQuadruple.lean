import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.AuxTransfer
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.Proofs.PlumbedLevels
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.Proofs.TurnedSigns
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.SignedRectangles.Loops.Proofs.SignedFibres
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.SignedRectangles.Loops.Proofs.TurnedFibres

/-!
# The unit quadruple of turned systems

At good paths and regular families of the auxiliary quadruple let a turn make the lenses of the
systems of the six pairs units and the tops of three pairs cancel.  The signs of the discs and of
the four orientations of triangles, so turned, then make a unit quadruple for each truncation
that has a plumbed family with class sums (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Section 9.1, with signs).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.SignedRectangles.IsTurn.isUnitQuadruple`: the quadruple.
* `FurtherProofs.DInvariant.FloerTheory.SignedRectangles.intCast_turnedDiscs_systemSigns`,
  `FurtherProofs.DInvariant.FloerTheory.SignedRectangles.intCast_turnedTriangles`: its signs as
  weighted signs.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerAnalysis.Degeneration (Gen Disc Composable exponent exponent_of_isFull)

open FloerAnalysis.Weighted (Triangle)

open FarFloer.ContactIndependence (TriangleOrientation)

open FloerTheory.TriangleLevels (levelEnds_and_signedLeibniz signOf)

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.SignedRectangles

open _root_.FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {hε8 : ε < 1 / 8}
  {hr : ε ≤ F.radius} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hconn)}
  {os : ∀ (a b : Fin 4) (h : a < b), CoherentOrientation
    {P : (F.auxQuadruple hε hε' hε8 hr hS hconn).PathOn | (Δ.pairData a b h.ne).IsPath P}
    (torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve a))
    (torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve b))}
  {J : Fin 4 → Fin 4 → (F.auxQuadruple hε hε' hε8 hr hS hconn).PathOn}
  {u : Fin t → Fin 4 → ℤˣ}

/-- The turned signs of a system in a ring are weighted signs of discs. -/
theorem intCast_turnedDiscs_systemSigns {R : Type*} [CommRing R] {a b : Fin 4} (hab : a < b)
    (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))
    (d : Disc ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b) (J a b) x y) :
    (turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J a b) x y d : R) =
      multiWeight (fun c : Fin t × Fin 4 => Units.map (Int.castRingHom R).toMonoidHom (u c.1 c.2))
          (fun c => IsClassMultiplicity (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
            (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
            (F.loopPoint ε c.1 (ε / 10) c.2) d.1.1)
          (fun c => IsClassMultiplicity (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
            (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
            (F.loopPoint ε c.1 (-(ε / 10)) c.2) d.1.1) *
        ((os a b hab).diskSign (x := x) (y := y) (J a b) d.1.1 d.2.1 : R) := by
  simp only [turnedDiscs, systemSigns, dif_pos hab, Int.cast_mul, intCast_loopTurn]
  rfl

omit os in
/-- The turned signs of triangles in a ring are weighted signs. -/
theorem intCast_turnedTriangles {R : Type*} [CommRing R] {a b c : Fin 4}
    {K : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (s : ∀ x y v, Triangle (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
      (F.auxFamilies hε hε' c) K x y v → ℤ)
    (x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))
    (y : Gen (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c))
    (v : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c))
    (d : Triangle (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c) K
      x y v) :
    (turnedTriangles F hε hε' u s x y v d : R) =
      multiWeight (fun e : Fin t × Fin 4 => Units.map (Int.castRingHom R).toMonoidHom (u e.1 e.2))
          (fun e => IsTriangleMultiplicity (F.loopPoint ε e.1 (ε / 10) e.2) d.1.1)
          (fun e => IsTriangleMultiplicity (F.loopPoint ε e.1 (-(ε / 10)) e.2) d.1.1) *
        (s x y v d : R) := by
  rw [turnedTriangles, Int.cast_mul, intCast_loopTurn]

omit os in
include hε8 hr in
/-- The turn multiplies when classes of discs are juxtaposed. -/
private theorem loopTurn_juxtapose {a b : Fin 4}
    {x y z : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (φ : Degeneration.Cls (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x y)
    (ψ : Degeneration.Cls (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) y z) :
    loopTurn F ε u (fun q => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) q φ) *
      loopTurn F ε u (fun q => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) q ψ) =
    loopTurn F ε u fun q => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' b) q (juxtapose φ ψ) := by
  have hoff := fun q (hq : q ∉ ⋃ c, circleSet (F.auxFamilies hε hε' c)) =>
    notMem_range_of_notMem F hε hε' hq
  exact loopTurn_mul F hε hε' hε8 hr u
    (fun q hq => CLS.existsUnique_hasClassMultiplicity (hoff q hq a) (hoff q hq b) φ)
    (fun q hq => CLS.existsUnique_hasClassMultiplicity (hoff q hq a) (hoff q hq b) ψ)
    (fun q hq => CLS.existsUnique_hasClassMultiplicity (hoff q hq a) (hoff q hq b) _)
    fun q hq _ _ hn hm => isClassMultiplicity_juxtapose
      (fun h => h.elim (fun h => (mem_iUnion.1 h).elim (hoff q hq a))
        (fun h => (mem_iUnion.1 h).elim (hoff q hq b))) x.2 y.2 z.2 hn hm

omit os in
include hε8 hr in
/-- Two full classes have one exponent and one turn. -/
private theorem exponent_and_loopTurn_eq {a b : Fin 4}
    {x y x' y' : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    {φ : Degeneration.Cls (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x y}
    {φ' : Degeneration.Cls (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x' y'}
    (h : Degeneration.IsFull (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) φ)
    (h' : Degeneration.IsFull (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) φ') :
    exponent (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε) φ =
        exponent (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε) φ' ∧
      loopTurn F ε u (fun q => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) q φ) =
      loopTurn F ε u fun q => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) q φ' := by
  have hoff := fun q (hq : q ∉ ⋃ c, circleSet (F.auxFamilies hε hε' c)) =>
    notMem_range_of_notMem F hε hε' hq
  have hmem : ∀ q ∉ ⋃ c, circleSet (F.auxFamilies hε hε' c),
      q ∈ offCurves (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b) :=
    fun q hq h => h.elim (fun h => (mem_iUnion.1 h).elim (hoff q hq a))
      (fun h => (mem_iUnion.1 h).elim (hoff q hq b))
  have hoff' : ∀ c, F.auxPoints ε c ∈
      offCurves (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b) :=
    fun c h => h.elim (F.auxPoints_notMem hε hε' hε8 hr c a)
      (F.auxPoints_notMem hε hε' hε8 hr c b)
  refine ⟨(exponent_of_isFull hoff' h).trans (exponent_of_isFull hoff' h').symm, ?_⟩
  exact (loopTurn_eq F hε hε' hε8 hr u
      (fun q hq => CLS.existsUnique_hasClassMultiplicity (hoff q hq a) (hoff q hq b) φ)
      (f := fun _ => 1) fun q hq => h q (hmem q hq)).trans
    (loopTurn_eq F hε hε' hε8 hr u
      (fun q hq => CLS.existsUnique_hasClassMultiplicity (hoff q hq a) (hoff q hq b) φ')
      (f := fun _ => 1) fun q hq => h' q (hmem q hq)).symm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ (3 : ℝ≥0∞))]
  {K₁ K₂ K₃ K₄ : (F.auxQuadruple hε hε' hε8 hr hS hconn).FamilyOn}
  {G₁ G₄ : Set ((F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 0 1)}
  {G₂ : Set ((F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 0 2)}
  {G₃ : Set ((F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 1 2)}
  {𝒦₁ 𝒦₂ 𝒦₃ 𝒦₄ : Set (EndomorphismFamily
    𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hconn).d → ℂ)
    (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hconn).Surface
      (F.auxQuadruple hε hε' hε8 hr hS hconn).d))}

omit [Fact (1 ≤ p)] [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A point of the list is off the circles of the auxiliary quadruple. -/
private theorem auxPoints_notMem_curve (c : Fin (auxCount t)) (e : Fin 4)
    (f : Fin (F.auxQuadruple hε hε' hε8 hr hS hconn).d) :
    F.auxPoints ε c ∉ range ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve e f) :=
  fun h => F.auxPoints_notMem hε hε' hε8 hr c e (mem_iUnion.2 ⟨f, h⟩)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The triangles of a regular family have levels. -/
private theorem triangleLevelled_of_levelEnds {a b c : Fin 4}
    {K : (F.auxQuadruple hε hε' hε8 hr hS hconn).FamilyOn} (hK : Δ.IsRegularFamily p J a b c K)
    {m : Fin (F.auxQuadruple hε hε' hε8 hr hS hconn).k}
    (he : MinusTriangle.LevelEnds ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve c)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).w m) (J a b) (J b c) (J a c) K) :
    TriangleLevelled ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve c) (F.auxPoints ε) (auxBaseIndex t) K := by
  intro x y v
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hw := auxPoints_notMem_curve (F := F) (hε := hε) (hε' := hε') (hε8 := hε8) (hr := hr)
    (hS := hS) (hconn := hconn)
  refine ⟨fun i d => existsUnique_isTriangleMultiplicity (hw i a) (hw i b) (hw i c) _,
    fun i d n hn => (Δ.multiplicity_nonneg_of_triangle hfam d.2.2
      (fun h => (mem_iUnion.1 h).elim fun e h => (mem_iUnion.1 h).elim fun f => hw i e f) hn).1,
    fun n => ?_⟩
  rw [show F.auxPoints ε (auxBaseIndex t) = (F.auxQuadruple hε hε' hε8 hr hS hconn).w m from
    (F.auxPoints_base ε 0 1).1]
  exact he.finite x y v n

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The discs of a good path have levels. -/
private theorem discLevelled_of_finite {a b : Fin 4} (hab : a < b)
    (hgood : Δ.IsGoodPath p a b hab.ne (J a b))
    {m : Fin (F.auxQuadruple hε hε' hε8 hr hS hconn).k}
    (hfin : ∀ (x y : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator a b) (n : ℤ),
      Finite (DiscLevels.LevelDisc ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
        ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
        ((F.auxQuadruple hε hε' hε8 hr hS hconn).w m) (J a b) x y n)) :
    DiscLevelled ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
      (F.auxPoints ε) (auxBaseIndex t) (J a b) := by
  intro x y
  have hw := auxPoints_notMem_curve (F := F) (hε := hε) (hε' := hε') (hε8 := hε8) (hr := hr)
    (hS := hS) (hconn := hconn)
  refine ⟨fun i d => CLS.existsUnique_hasClassMultiplicity (hw i a) (hw i b) _,
    fun i d n hn => ?_, fun n => ?_⟩
  · obtain ⟨w, hw', -⟩ := d.2.2
    exact GLUA.isClassMultiplicity_nonneg (Δ.pairData a b hab.ne).toNearlySymmetricData
      hgood.path hw' (fun h => h.elim (F.auxPoints_notMem hε hε' hε8 hr i a)
        (F.auxPoints_notMem hε hε' hε8 hr i b)) hn
  · rw [show F.auxPoints ε (auxBaseIndex t) = (F.auxQuadruple hε hε' hε8 hr hS hconn).w m from
      (F.auxPoints_base ε 0 1).1]
    exact hfin x y n

/-- Turned pairs of discs add up to zero over each exponent. -/
private theorem finsum_turned_square_eq_zero {a b : Fin 4} (hab : a < b)
    (h3 : Δ.IsRegularPath 3 a b hab.ne (J a b))
    (x z : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator a b) (e : Fin (auxCount t) →₀ ℕ)
    (hfin : Finite {d : Composable ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b) (J a b) x z //
      exponent ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
        ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
        (F.auxPoints ε) (Degeneration.glue d) = e}) :
    ∑ᶠ d : {d : Composable ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b) (J a b) x z //
      exponent ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
        ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
        (F.auxPoints ε) (Degeneration.glue d) = e},
      turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J a b) x d.1.1 d.1.2.1 *
        turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J a b) d.1.1 z
          d.1.2.2 = 0 := by
  let M := F.auxQuadruple hε hε' hε8 hr hS hconn
  have hreg : (M.pair a b hab.ne).IsMinusRegular 3 (J a b) := fun x y φ w hw hne => by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨-, hW, -, hhol⟩ := id hw
    exact h3.regular h3.path x y w ⟨hW, hhol⟩
      ⟨z, ⟨-Complex.I, by simp⟩, fun e => hz (e.trans (hW.1 _ rfl))⟩
  let x' : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) := x
  let z' : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) := z
  refine Eq.trans (finsum_congr fun d => ?_) (@finsum_composable_weighted_eq_zero
    (M.pair a b hab.ne) _ (Δ.pairData a b hab.ne) rfl _ h3.path hreg _ (fun _ h => h)
    (os a b hab) _ x z
    (fun χ : Degeneration.Cls (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x' z' =>
      exponent (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε) χ)
    (fun χ : Degeneration.Cls (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x' z' =>
      loopTurn F ε u fun q => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) q χ) (fun χ χ' h h' =>
      exponent_and_loopTurn_eq (hε8 := hε8) (hr := hr) h h') e hfin)
  simp only [turnedDiscs, systemSigns, dif_pos hab]
  rw [mul_mul_mul_comm]
  exact congrArg (· * _) (loopTurn_juxtapose (hε8 := hε8) (hr := hr) d.1.2.1.1.1 d.1.2.2.1.1)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Turned configurations of a triple add up to zero over each class. -/
private theorem finsum_turned_triple_eq_zero {a b c : Fin 4} (hab : a < b) (hbc : b < c)
    (hac : a < c) (hp : 2 < p) (hp' : p ≠ ⊤) (gab : Δ.IsGoodPath p a b hab.ne (J a b))
    (gbc : Δ.IsGoodPath p b c hbc.ne (J b c)) (gac : Δ.IsGoodPath p a c hac.ne (J a c))
    {K : (F.auxQuadruple hε hε' hε8 hr hS hconn).FamilyOn} (hK : Δ.IsRegularFamily p J a b c K)
    (m : Fin (F.auxQuadruple hε hε' hε8 hr hS hconn).k)
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hconn).d → ℂ)
      (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hconn).Surface
        (F.auxQuadruple hε hε' hε8 hr hS hconn).d))}
    {G : Set ((F.auxQuadruple hε hε' hε8 hr hS hconn).Generator a b)}
    (o : TriangleOrientation (os a b hab) (os b c hbc) (os a c hac) (J a b) (J b c) (J a c) 𝒦 G)
    (hm : K ∈ 𝒦) {x : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator a b}
    {y : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator b c}
    {v : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator a c}
    (ψ : (F.auxQuadruple hε hε' hε8 hr hS hconn).TriClass x y v)
    (hfin : Finite {d // MinusTriangle.glue
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve c)
      (J a b) (J b c) (J a c) K x y v d = ψ}) :
    ∑ᶠ d : {d // MinusTriangle.glue (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve a)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve c)
      (J a b) (J b c) (J a c) K x y v d = ψ},
      FarFloer.Signs.configurationSign
        (turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J a b))
        (turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J b c))
        (turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J a c))
        (turnedTriangles (K := K) F hε hε' u
          fun x y v d => o.triangleSign (x := x) (y := y) (v := v) K d.1.1 d.2.1)
        (fun x => (-1) ^ (o.degree x).val) x y v d.1 = 0 := by
  refine @finsum_turned_configurationSign_triangles_eq_zero S _ _ _ _ _ F _ hε hε' u hε8 hr J
    (systemSigns F hε hε' hε8 hr hS hconn os J) a b c K _ _ x y v ψ hfin ?_
  refine Eq.trans (finsum_congr fun d => ?_) (finsum_signOf_weighted_eq_zero Δ hab.ne hbc.ne hac.ne
    hp hp' gab.toIsRegularPath gbc.toIsRegularPath gac.toIsRegularPath
    hK rfl m o hm (1 : ℤ) ψ)
  rcases d with ⟨(d | d) | d, -⟩ <;>
    simp only [FarFloer.Signs.configurationSign, signOf, systemSigns, dif_pos hab, dif_pos hbc,
      dif_pos hac, one_mul] <;> rfl

set_option maxHeartbeats 600000 in
/-- **Turned systems make a unit quadruple.** -/
theorem IsTurn.isUnitQuadruple (hu : IsTurn F hε hε' hε8 hr hS hconn os J u)
    (hadm : (F.auxQuadruple hε hε' hε8 hr hS hconn).IsAdmissible)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hp : 2 < p) (hp' : p ≠ ⊤) (hgood : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
    (hreg : ∀ a b (h : a < b), Δ.IsRegularPath 3 a b h.ne (J a b))
    (hK₁ : Δ.IsRegularFamily p J 0 1 2 K₁) (hK₂ : Δ.IsRegularFamily p J 0 2 3 K₂)
    (hK₃ : Δ.IsRegularFamily p J 1 2 3 K₃) (hK₄ : Δ.IsRegularFamily p J 0 1 3 K₄)
    (o₁ : TriangleOrientation (os 0 1 (by decide)) (os 1 2 (by decide)) (os 0 2 (by decide))
      (J 0 1) (J 1 2) (J 0 2) 𝒦₁ G₁) (hm₁ : K₁ ∈ 𝒦₁)
    (o₂ : TriangleOrientation (os 0 2 (by decide)) (os 2 3 (by decide)) (os 0 3 (by decide))
      (J 0 2) (J 2 3) (J 0 3) 𝒦₂ G₂) (hm₂ : K₂ ∈ 𝒦₂)
    (o₃ : TriangleOrientation (os 1 2 (by decide)) (os 2 3 (by decide)) (os 1 3 (by decide))
      (J 1 2) (J 2 3) (J 1 3) 𝒦₃ G₃) (hm₃ : K₃ ∈ 𝒦₃)
    (o₄ : TriangleOrientation (os 0 1 (by decide)) (os 1 3 (by decide)) (os 0 3 (by decide))
      (J 0 1) (J 1 3) (J 0 3) 𝒦₄ G₄) (hm₄ : K₄ ∈ 𝒦₄)
    {m : Fin (F.auxQuadruple hε hε' hε8 hr hS hconn).k} {N : ℕ} {σ : ℝ → ℝ} {T a₀ b₀ : ℝ}
    {Jr : RectangleFields (F.auxQuadruple hε hε' hε8 hr hS hconn).Surface
      (F.auxQuadruple hε hε' hε8 hr hS hconn).d}
    (hPl : IsRegularPlumbing Δ p 0 1 2 3 J K₁ K₂ K₃ K₄ N σ T a₀ b₀ Jr)
    {r : ∀ (x : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 0 1)
      (y : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 1 2)
      (z : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 2 3)
      (v : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 0 3),
      Weighted.Rectangle ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve 0)
        ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve 1)
        ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve 2)
        ((F.auxQuadruple hε hε' hε8 hr hS hconn).curve 3) Jr x y z v → ℤ}
    {κ : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 0 1 → ℤ}
    {κ' : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 0 1 →
      (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 1 2 → ℤ}
    {μ : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 0 1 → ℤ}
    (θη : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 0 1)
    (θ : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 1 2)
    (θ' : (F.auxQuadruple hε hε' hε8 hr hS hconn).Generator 2 3)
    (hsum : ∀ v, HasClassSumsAt J K₁ K₂ K₃ K₄ Jr m N
      (fun x y d => (os 0 1 (by decide)).diskSign (x := x) (y := y) (J 0 1) d.1.1 d.2.1)
      (fun x y d => (os 1 2 (by decide)).diskSign (x := x) (y := y) (J 1 2) d.1.1 d.2.1)
      (fun x y d => (os 2 3 (by decide)).diskSign (x := x) (y := y) (J 2 3) d.1.1 d.2.1)
      (fun x y d => (os 0 3 (by decide)).diskSign (x := x) (y := y) (J 0 3) d.1.1 d.2.1)
      (fun x y v d => o₁.triangleSign (x := x) (y := y) (v := v) K₁ d.1.1 d.2.1)
      (fun x y v d => o₂.triangleSign (x := x) (y := y) (v := v) K₂ d.1.1 d.2.1)
      (fun x y v d => o₃.triangleSign (x := x) (y := y) (v := v) K₃ d.1.1 d.2.1)
      (fun x y v d => o₄.triangleSign (x := x) (y := y) (v := v) K₄ d.1.1 d.2.1)
      r κ κ' μ θη θ θ' v) (hμ : IsUnit (μ θη)) :
    IsUnitQuadruple F hε hε' hε8 hr hS hconn (0 : ℤ)
      (fun a b => turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J a b))
      (turnedTriangles (K := K₁) F hε hε' u
        fun x y v d => o₁.triangleSign (x := x) (y := y) (v := v) K₁ d.1.1 d.2.1)
      (turnedTriangles (K := K₂) F hε hε' u
        fun x y v d => o₂.triangleSign (x := x) (y := y) (v := v) K₂ d.1.1 d.2.1)
      (turnedTriangles (K := K₃) F hε hε' u
        fun x y v d => o₃.triangleSign (x := x) (y := y) (v := v) K₃ d.1.1 d.2.1)
      (turnedTriangles (K := K₄) F hε hε' u
        fun x y v d => o₄.triangleSign (x := x) (y := y) (v := v) K₄ d.1.1 d.2.1)
      (turnedRectangles F hε hε' u r) κ κ' μ (fun x => (-1) ^ (o₂.degree x).val)
      (fun x => (-1) ^ (o₃.degree x).val) (fun x => (-1) ^ (o₄.degree x).val) θη θ θ' N := by
  let M := F.auxQuadruple hε hε' hε8 hr hS hconn
  have hk : M.k = 1 := rfl
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have hw₀ : F.auxPoints ε (auxBaseIndex t) = M.w m := (F.auxPoints_base ε 0 1).1
  have hw := auxPoints_notMem_curve (F := F) (hε := hε) (hε' := hε') (hε8 := hε8) (hr := hr)
    (hS := hS) (hconn := hconn)
  have e₁ := (levelEnds_and_signedLeibniz Δ (by decide : (0 : Fin 4) ≠ 1)
    (by decide : (1 : Fin 4) ≠ 2)
    (by decide : (0 : Fin 4) ≠ 2) hp hp' hK₁ hk m o₁ hm₁ (hgood 0 1 (by decide))
    (hgood 1 2 (by decide)) (hgood 0 2 (by decide)) hadm).1
  have e₂ := (levelEnds_and_signedLeibniz Δ (by decide : (0 : Fin 4) ≠ 2)
    (by decide : (2 : Fin 4) ≠ 3)
    (by decide : (0 : Fin 4) ≠ 3) hp hp' hK₂ hk m o₂ hm₂ (hgood 0 2 (by decide))
    (hgood 2 3 (by decide)) (hgood 0 3 (by decide)) hadm).1
  have e₃ := (levelEnds_and_signedLeibniz Δ (by decide : (1 : Fin 4) ≠ 2)
    (by decide : (2 : Fin 4) ≠ 3)
    (by decide : (1 : Fin 4) ≠ 3) hp hp' hK₃ hk m o₃ hm₃ (hgood 1 2 (by decide))
    (hgood 2 3 (by decide)) (hgood 1 3 (by decide)) hadm).1
  have e₄ := (levelEnds_and_signedLeibniz Δ (by decide : (0 : Fin 4) ≠ 1)
    (by decide : (1 : Fin 4) ≠ 3)
    (by decide : (0 : Fin 4) ≠ 3) hp hp' hK₄ hk m o₄ hm₄ (hgood 0 1 (by decide))
    (hgood 1 3 (by decide)) (hgood 0 3 (by decide)) hadm).1
  have hdisc : ∀ a b (hab : a < b) (x y : M.Generator a b) (n : ℤ),
      Finite (DiscLevels.LevelDisc (M.curve a) (M.curve b) (M.w m) (J a b) x y n) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    exacts [e₁.finite_ab, e₁.finite_ac, e₂.finite_ac, e₁.finite_bc, e₃.finite_ac, e₂.finite_bc]
  have hl₁ := triangleLevelled_of_levelEnds hK₁ e₁
  have hl₂ := triangleLevelled_of_levelEnds hK₂ e₂
  have hl₃ := triangleLevelled_of_levelEnds hK₃ e₃
  have hl₄ := triangleLevelled_of_levelEnds hK₄ e₄
  refine
    { levels := fun a b hab => discLevelled_of_finite hab (hgood a b hab) (hdisc a b hab)
      levels₁ := hl₁
      levels₂ := hl₂
      levels₃ := hl₃
      levels₄ := hl₄
      levels_rect := hPl.rectangleLevelled (by decide) (by decide) (by decide) hp hp' hadm hJ hgood
        hK₁ hK₂ hK₃ hK₄ (F.auxPoints ε) (auxBaseIndex t) hw₀ hw
      lens := hu.lens
      tree := hu.tree
      square := fun a b hab x z e (hfin : Finite _) => ?_
      leibniz₂ := fun p v ψ hfin => finsum_turned_triple_eq_zero (a := 0) (b := 2) (c := 3)
        (by decide) (by decide) (by decide) hp hp' (hgood 0 2 (by decide)) (hgood 2 3 (by decide))
        (hgood 0 3 (by decide))
        hK₂ m o₂ hm₂ ψ hfin
      leibniz₃ := fun v ψ hfin => finsum_turned_triple_eq_zero (a := 1) (b := 2) (c := 3)
        (by decide) (by decide) (by decide) hp hp' (hgood 1 2 (by decide)) (hgood 2 3 (by decide))
        (hgood 1 3 (by decide))
        hK₃ m o₃ hm₃ ψ hfin
      leibniz₄ := fun q v ψ hfin => finsum_turned_triple_eq_zero (a := 0) (b := 1) (c := 3)
        (by decide) (by decide) (by decide) hp hp' (hgood 0 1 (by decide)) (hgood 1 3 (by decide))
        (hgood 0 3 (by decide))
        hK₄ m o₄ hm₄ ψ hfin
      assoc := fun v k hk' hfin => @finsum_turned_configurationSign_eq_zero S _ _ _ _ _ F _ hε hε'
        u hε8 hr J (systemSigns F hε hε' hε8 hr hS hconn os J) K₁ K₂ K₃ K₄ Jr _ _ _ _ r κ κ' μ
        θη θ θ' v k hfin ?_
      isUnit_μ := hμ
      sq_κ₄ := by rw [← pow_add, ← two_mul, pow_mul]; norm_num }
  · have hlt : a < b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact finsum_turned_square_eq_zero hlt (hreg a b hlt) x z e hfin
  · refine Eq.trans (finsum_congr fun d => ?_)
      ((hsum v).finsum_eq_zero (by decide) (by decide) (by decide) k
        (fun e he => hk' e (hw₀.symm ▸ he)) hfin)
    rfl

end FurtherProofs.DInvariant.FloerTheory.SignedRectangles

end

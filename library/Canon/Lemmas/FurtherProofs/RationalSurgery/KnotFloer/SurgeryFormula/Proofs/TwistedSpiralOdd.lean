/-
The odd count and the labels of the triangles from the descent of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.CutTriangleOdd
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSpiral

/-!
# The odd count at the spirals

In the quadruple of the twisted surgery triangle the lower circles, the second family and the
cores have one triangle at a crossing tuple of the descent, the corner of its strand and the
tuple of the cores.  The product passes the points beside the meridian at the radius of the
longitude as often as the label of the crossing says, so every class free of the basepoint with
these vertices that has a triangle has as difference of its multiplicities there this label.

## Main definitions

* `KnotFloer.SurgeryFormula.spiralHeight`: the height of the crossing.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.hasOddCountAt_spiral`,
  `eventually_odd_rigid_spiral`: the count.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.spiral_label`: the label.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (cutTriangle)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The height at which the strand of the residue `k` and the label `l` takes the angle of the
tuple on the meridian. -/
def spiralHeight {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d m : ℕ}
    (F : WindingFrame S d) (q a : ℕ) (ε b : ℝ) (ρ : Fin d → Circle) (k : Fin q) (l : ZMod m) : ℝ :=
  descentHeight m a
    (b + slotLevel q ε (IsTwistedSystem.descentStrand q a k l) - coreLevel F.s₀ (ρ F.μ))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) [NeZero m]
  {ρ : Fin (t + 1) → Circle} (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ)
  (k : Fin q) (l : ZMod m)

include D hρ

/-- The spiral is in cut position. -/
theorem isCutPosition_spiralHeight :
    F.IsCutPosition (fractionalFamily F δ) ρ
      (descentLevel q m a ε (b + c) (descentStrand q a k l)) (coreLevel F.s₀ (ρ F.μ))
      (spiralHeight F q a ε (b + c) ρ k l) :=
  isCutPosition_spiral D hρ k l

omit [RiemannSurface S] in
/-- **The periods beside the meridian.**  The period `P` of the point at the height `h = ± 1 / 4`
of the radius of the longitude is in the triangle exactly when it is one of the turns of the
label on the side of `h`. -/
theorem mem_spiral_iff {h : ℝ} (hh : h = -(1 / 4) ∨ h = 1 / 4) (P : ℤ) :
    ((F.s₀ + P * (2 * π), h) : ℝ × ℝ) ∈ cutTriangle
        (descentLevel q m a ε (b + c) (descentStrand q a k l)) (coreLevel F.s₀ (ρ F.μ))
        (spiralHeight F q a ε (b + c) ρ k l) ↔
      (h = 1 / 4 ∧ P ∈ Ico 0 (((l + (a : ZMod m)).val : ℤ) - a)) ∨
        (h = -(1 / 4) ∧ P ∈ Ico (((l + (a : ZMod m)).val : ℤ) - a) 0) := by
  obtain ⟨hv, hv', hθ, he⟩ : _ ∧ _ ∧ spiralHeight F q a ε (b + c) ρ k l ∈
      Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ _ :=
    spiral_height_spec D hρ k l
  obtain ⟨i, hi⟩ := exists_coreLevel_mem hρ
  obtain ⟨hL1, hL2⟩ := D.coreLevel_bounds hi
  obtain ⟨hlo, hhi⟩ := twistDescent_side D.turns_lt hv he
  have hq := D.first.strands.pos
  have hπ := Real.pi_pos
  have hη := D.first.gap.pos
  set i' : ℤ := ((l + (a : ZMod m)).val : ℤ) - a with hi'
  set e : ℝ := b + c + ε * (k : ℕ) - F.s₀ with he'
  have hk : ε * (k : ℕ) < ε * q :=
    mul_lt_mul_of_pos_left (by exact_mod_cast k.2) D.width_pos
  have he0 : 0 < e := by
    have : 0 ≤ ε * (k : ℕ) := mul_nonneg D.width_pos.le (Nat.cast_nonneg _)
    linarith [D.radius_lt]
  have he1 : e < π := by linarith [D.lt_half, D.neg]
  have hslot : slotLevel q ε (descentStrand q a k l) =
      ε * (k : ℕ) + ((l + (a : ZMod m)).val : ℤ) * (2 * π) := by
    rw [descentStrand, mul_comm (q : ℤ), slotLevel_add_mul hq, slotLevel,
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast k.2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.2)]
    push_cast
    ring
  have hM : descentLevel q m a ε (b + c) (descentStrand q a k l) h =
      F.s₀ + e - π + i' * (2 * π) := by
    rw [descentLevel, twistDescent_middle (by rcases hh with rfl | rfl <;> norm_num), hslot, he',
      hi']
    push_cast
    ring
  have hvM : b + c + slotLevel q ε (descentStrand q a k l) - coreLevel F.s₀ (ρ F.μ) -
      π * (2 * a + 1) = F.s₀ + e - π + i' * (2 * π) - coreLevel F.s₀ (ρ F.μ) := by
    rw [hslot, he', hi']
    push_cast
    ring
  simp only [cutTriangle, mem_ofPred_eq, hM, mem_Ico]
  rcases lt_or_gt_of_ne hv' with hV | hV
  · have hneg : spiralHeight F q a ε (b + c) ρ k l < -(1 / 4) := (hlo hV).2
    rw [uIcc_of_ge (by linarith : spiralHeight F q a ε (b + c) ρ k l ≤ 0),
      uIcc_of_ge (by linarith)]
    have hi0 : i' ≤ 0 := by
      by_contra hc
      have : (1 : ℝ) ≤ i' := by exact_mod_cast (by omega : (1 : ℤ) ≤ i')
      nlinarith
    rcases hh with rfl | rfl
    · simp only [mem_Icc, show ¬ (-(1 / 4) : ℝ) = 1 / 4 by norm_num, false_and, false_or, true_and]
      constructor
      · rintro ⟨-, h1, h2⟩
        have h3 : ((P : ℤ) : ℝ) < 0 := by nlinarith
        have h4 : ((i' - 1 : ℤ) : ℝ) < P := by push_cast; nlinarith
        have h4' : i' - 1 < P := by exact_mod_cast h4
        exact ⟨by omega, by exact_mod_cast h3⟩
      · rintro ⟨h1, h2⟩
        have h3 : (i' : ℝ) ≤ P := by exact_mod_cast h1
        have h4 : ((P : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : P ≤ -1)
        exact ⟨⟨hneg.le, by norm_num⟩, by nlinarith, by nlinarith⟩
    · simp only [mem_Icc, show ¬ (1 / 4 : ℝ) = -(1 / 4) by norm_num, false_and, or_false, true_and]
      exact ⟨fun h => absurd h.1.2 (by norm_num), fun h => absurd h.2 (by omega)⟩
  · have hpos : 1 / 4 < spiralHeight F q a ε (b + c) ρ k l := (hhi hV).1
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ spiralHeight F q a ε (b + c) ρ k l),
      uIcc_of_le (by linarith)]
    have hi0 : 0 ≤ i' := by
      by_contra hc
      have : (i' : ℝ) ≤ -1 := by exact_mod_cast (by omega : i' ≤ -1)
      nlinarith
    rcases hh with rfl | rfl
    · simp only [mem_Icc, show ¬ (-(1 / 4) : ℝ) = 1 / 4 by norm_num, false_and, false_or, true_and]
      exact ⟨fun h => absurd h.1.1 (by norm_num), fun h => absurd h.1 (by omega)⟩
    · simp only [mem_Icc, show ¬ (1 / 4 : ℝ) = -(1 / 4) by norm_num, false_and, or_false, true_and]
      constructor
      · rintro ⟨-, h1, h2⟩
        have h3 : ((-1 : ℤ) : ℝ) < P := by push_cast; nlinarith
        have h4 : ((P : ℤ) : ℝ) < i' := by nlinarith
        have h3' : -1 < P := by exact_mod_cast h3
        exact ⟨by omega, by exact_mod_cast h4⟩
      · rintro ⟨h1, h2⟩
        have h3 : (0 : ℝ) ≤ P := by exact_mod_cast h1
        have h4 : ((P + 1 : ℤ) : ℝ) ≤ i' := by exact_mod_cast (by omega : P + 1 ≤ i')
        push_cast at h4
        exact ⟨⟨by norm_num, hpos.le⟩, by nlinarith, by nlinarith⟩

section Diagram

variable [Nonempty S] (p : S) (hp : ∀ i, p ∉ circleSet (families F φ γ δ i))
  (hfar : ∀ j (r : ℝ × ℝ), |r.2| ≤ 1 / 2 → F.band j r ≠ p)
  (hrig : WindingFrame.IsRigidOutside (M := D.quadruple p hp) F ρ
    (descentLevel q m a ε (b + c) (descentStrand q a k l)) (coreLevel F.s₀ (ρ F.μ))
    (spiralHeight F q a ε (b + c) ρ k l) 0 2 3)
  {x : (D.quadruple p hp).Generator 0 2} {y : (D.quadruple p hp).Generator 2 3}
  {v : (D.quadruple p hp).Generator 0 3}
  {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (hx : x.1 = SymmetricProductSpace.mk fun j =>
    fractionalFamily F δ j ((D.twistTuple hX hη (.inr ((⟨ρ, hρ⟩, k), l))).1 j))
  (hy : y.1 = SymmetricProductSpace.mk fun j =>
    fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j))
  (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (ρ j))

omit [Nonempty S] in
include hfar in
/-- The basepoint is outside the triangles. -/
theorem basepoint_notMem_spiral (i : Fin (t + 1)) :
    p ∉ F.band i '' F.cutRegion ρ (descentLevel q m a ε (b + c) (descentStrand q a k l))
        (coreLevel F.s₀ (ρ F.μ)) (spiralHeight F q a ε (b + c) ρ k l) i :=
  fun ⟨r, hr, he⟩ => hfar i r ((isCutPosition_spiralHeight D hρ k l).abs_snd_le hr) he

include hx in
/-- The first vertex in the form of the bands. -/
theorem spiral_start_eq : x.1 = SymmetricProductSpace.mk fun i =>
    F.band i (F.cutLevel ρ (coreLevel F.s₀ (ρ F.μ)) i, F.cutHeight ρ (coreLevel F.s₀ (ρ F.μ))
        (spiralHeight F q a ε (b + c) ρ k l) i) :=
  hx.trans (congrArg _ (funext fun i => (band_spiral_start D k l hX hη ⟨ρ, hρ⟩ i).symm))

omit [NeZero m] hρ in
include hy in
/-- The second vertex in the form of the bands. -/
theorem spiral_top_eq : y.1 = SymmetricProductSpace.mk fun i =>
    F.band i (F.cutVertex (descentLevel q m a ε (b + c) (descentStrand q a k l)) i, 0) :=
  hy.trans (congrArg _ (funext fun i => (band_spiral_top D k l i).symm))

include k l hv in
/-- The third vertex in the form of the bands. -/
theorem spiral_core_eq : v.1 = SymmetricProductSpace.mk fun i =>
    F.band i (F.cutLevel ρ (coreLevel F.s₀ (ρ F.μ)) i, 0) :=
  hv.trans (congrArg _ (funext fun i =>
    ((isCutPosition_spiralHeight D hρ k l).band_level_zero i).symm))

include hfar hrig hx hy hv

/-- **The odd count.**  Along families that tend to the complex structure the triangles of index
zero at the crossing tuple, the corner and the tuple of the cores in the classes that vanish at
the test points of the spiral are eventually odd in number. -/
theorem hasOddCountAt_spiral (Δ : MultiAnalyticData (D.quadruple p hp)) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : 2 < r) (hr' : r ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    (hindex : HasTriangleFredholmIndex (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r) :
    HasOddCountAt Δ 0 2 3 x.1 y.1 v.1
      (WindingFrame.cutTestPoints (M := D.quadruple p hp) F ρ
          (descentLevel q m a ε (b + c) (descentStrand q a k l)) (coreLevel F.s₀ (ρ F.μ))
          (spiralHeight F q a ε (b + c) ρ k l)) :=
  WindingFrame.IsCutPosition.hasOddCountAt (M := D.quadruple p hp) (i := 0) (j := 2) (l := 3)
    (isCutPosition_spiralHeight D hρ k l) rfl rfl
    (fun _ i => basepoint_notMem_spiral D hρ k l p hfar i) (by decide) (by decide) (by decide)
    hrig (spiral_start_eq D hρ k l p hp hX hη hx) (spiral_top_eq D k l p hp hy)
    (spiral_core_eq D hρ k l p hp hv) Δ hr hr' hfred hindex

/-- **The rigid triangles are eventually odd in number.**  All rigid triangles at these vertices
lie in the classes that vanish at the test points. -/
theorem eventually_odd_rigid_spiral (Δ : MultiAnalyticData (D.quadruple p hp)) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : 2 < r) (hr' : r ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    (hindex : HasTriangleFredholmIndex (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (D.quadruple p hp).d → ℂ)
        (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple p hp).d)}
    (hJ : ∀ i j, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hlim : ∀ j, Tendsto (fun i => J i j) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple p
          hp).d))))
    {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (D.quadruple p hp).d → ℂ)
      (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple p hp).d)}
    (hfam : ∀ i, IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (J i 0) (J i 1) (J i 2) 1 (K i))
    (hK : Tendsto K atTop
      (𝓝 fun _ => complexStructure (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple
          p hp).d))) :
    ∀ᶠ i in atTop, Odd (rigidTriangles (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      (D.quadruple p hp).w (K i) x.1 y.1 v.1).ncard := by
  filter_upwards [hasOddCountAt_spiral D hρ k l p hp hfar hrig hX hη hx hy hv Δ hr hr' hfred hindex
    J hJ hlim K hfam hK] with i hi
  rwa [WindingFrame.IsCutPosition.rigidTriangles_eq (M := D.quadruple p hp) (i := 0) (j := 2)
    (l := 3) (isCutPosition_spiralHeight D hρ k l) rfl rfl
    (fun _ i => basepoint_notMem_spiral D hρ k l p hfar i) (by decide) (by decide) (by decide)
    hrig (spiral_start_eq D hρ k l p hp hX hη hx) (spiral_top_eq D k l p hp hy)
    (spiral_core_eq D hρ k l p hp hv) Δ (hfam i)]

/-- **The label.**  In a class free of the basepoint with a triangle at these vertices the
multiplicities at the points beside the meridian differ by the turns of the label. -/
theorem spiral_label (Δ : MultiAnalyticData (D.quadruple p hp))
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple p hp).d,
      TangentSpace 𝓘(ℝ, Fin (D.quadruple p hp).d → ℂ) x →L[ℝ] TangentSpace
          𝓘(ℝ, Fin (D.quadruple p hp).d → ℂ) x}
    {T₀ : ℝ} {K : (D.quadruple p hp).FamilyOn}
    (hfam : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T₀ K)
    {ψ : (D.quadruple p hp).TriClass x y v} (hψ : IsWFreeTriangle (D.quadruple p hp).w ψ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (D.quadruple p hp).Surface
        (D.quadruple p hp).d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin (D.quadruple p hp).d → ℂ) K ψ) {nw nz : ℤ}
    (hnw : IsTriangleMultiplicity (show (D.quadruple p hp).Surface from F.band F.μ (F.s₀, -(1 /
        4))) ψ nw)
    (hnz : IsTriangleMultiplicity (show (D.quadruple p hp).Surface from F.band F.μ (F.s₀, 1 / 4))
        ψ nz) :
    nz - nw = ((l + (a : ZMod m)).val : ℤ) - a ∧ ((nz - nw : ℤ) : ZMod m) = l := by
  classical
  set i' : ℤ := ((l + (a : ZMod m)).val : ℤ) - a with hi'
  have hP := isCutPosition_spiralHeight D hρ k l
  have hx' := spiral_start_eq D hρ k l p hp hX hη hx
  have hy' := spiral_top_eq D k l p hp hy
  have hv' := spiral_core_eq D hρ k l p hp hv
  have hw := fun (_ : Fin 1) i => basepoint_notMem_spiral D hρ k l p hfar i
  obtain ⟨ψ₀, u₀, Ψ, hΨ, hu₀, hu₀m, hmult, hO⟩ := WindingFrame.IsCutPosition.exists_class
    (M := D.quadruple p hp) (i := 0) (j := 2) (l := 3) hP rfl rfl hx' hy' hv'
  obtain ⟨hW, -⟩ := id hu₀m
  have hW₀ : IsWhitneyTriangle (torus (range ∘ F.lower))
      (torus (range ∘ fractionalFamily F δ)) (torus (range ∘ F.core)) x.1 y.1 v.1 u₀ := hW
  have key : ∀ h : ℝ, (h = -(1 / 4) ∨ h = 1 / 4) → ∀ (s : Finset ℤ),
      (∀ P : ℤ, P ∈ s ↔ ((F.s₀ + P * (2 * π), h) : ℝ × ℝ) ∈ cutTriangle
          (descentLevel q m a ε (b + c) (descentStrand q a k l)) (coreLevel F.s₀ (ρ F.μ))
          (spiralHeight F q a ε (b + c) ρ k l)) →
      ∀ N, IsTriangleMultiplicity (show (D.quadruple p hp).Surface from F.band F.μ (F.s₀, h)) ψ N →
        N = s.card := by
    intro h hh s hs N hN
    have hh4 : |h| ≤ 1 / 4 := by rcases hh with rfl | rfl <;> norm_num
    have hh1 : |h| < 1 := hh4.trans_lt (by norm_num)
    have h0 : h ≠ 0 := by rcases hh with rfl | rfl <;> norm_num
    have hseg := D.segment_notMem hh4
    simp only [mem_union, not_or] at hseg
    have hcore := F.notMem_core hh1 h0
    have hoff : F.band F.μ (F.s₀, h) ∉
        (⋃ i, ⋃ c, range ((D.quadruple p hp).curve i c) : Set S) := by
      intro hm
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      fin_cases i
      exacts [hseg.1.1 hi, hseg.1.2 hi, hseg.2 hi, hcore hi]
    have hinj : Injective fun P : ℤ => ((F.s₀ + P * (2 * π), h) : ℝ × ℝ) := fun P P' e => by
      simpa [Real.pi_ne_zero] using congrArg Prod.fst e
    have hN₀ : IsTriangleMultiplicity (show (D.quadruple p hp).Surface from F.band F.μ (F.s₀, h)) ψ₀
        s.card := by
      rw [← Finset.card_map ⟨_, hinj⟩]
      refine hmult _ _ (hP.hasMultiplicity_product hΨ hu₀ hW₀ hseg.1.1 hseg.2 hcore F.μ _
        (fun r => ⟨fun hr => ?_, fun hr => ?_⟩) fun j hj hm => ?_)
      · obtain ⟨h2, j, hj⟩ := (F.isBand F.μ).injective r (F.s₀, h) (hP.abs_snd_lt hr.1) hh1 hr.2
        have e : r = (F.s₀ + j * (2 * π), h) := Prod.ext (by simp only at hj ⊢; linarith) h2
        refine Finset.mem_map.2 ⟨j, (hs j).2 ?_, e.symm⟩
        rw [← e]
        simpa [WindingFrame.cutRegion] using hr.1
      · obtain ⟨P, hPs, rfl⟩ := Finset.mem_map.1 hr
        exact ⟨by simpa [WindingFrame.cutRegion] using (hs P).1 hPs,
          (F.isBand F.μ).periodic_int _ _ _⟩
      · obtain ⟨r, hr, he⟩ := hm
        exact hj (F.band_disjoint j F.μ r _ (hP.abs_snd_lt hr) hh1 he)
    exact (existsUnique_isTriangleMultiplicity
      ((D.quadruple p hp).notMem_circle hoff 0) ((D.quadruple p hp).notMem_circle hoff 2)
      ((D.quadruple p hp).notMem_circle hoff 3) ψ).unique hN
        ((hrig.multiplicity_eq hw (by decide) (by decide) (by decide) Δ hfam hO hψ hu hoff _).2
          hN₀)
  have hz := key (1 / 4) (Or.inr rfl) (Finset.Ico 0 i') (fun P => by
    rw [mem_spiral_iff D hρ k l (Or.inr rfl) P]
    norm_num [hi']) nz hnz
  have hwn := key (-(1 / 4)) (Or.inl rfl) (Finset.Ico i' 0) (fun P => by
    rw [mem_spiral_iff D hρ k l (Or.inl rfl) P]
    norm_num [hi']) nw hnw
  have e : nz - nw = i' := by
    rw [hz, hwn, Int.card_Ico, Int.card_Ico, sub_zero, zero_sub, Int.toNat_sub_toNat_neg]
  refine ⟨e, ?_⟩
  rw [e, hi']
  simp

end Diagram

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

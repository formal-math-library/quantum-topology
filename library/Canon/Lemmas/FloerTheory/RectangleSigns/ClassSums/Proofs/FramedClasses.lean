/-
Lemmas only: the classes of a plumbed family oriented by a framed quadruple.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FramedOrientation
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.ClassClause
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.RigidDouble

/-!
# The classes of a plumbed family at a framed quadruple

The rectangles of a class of index zero of a regular plumbed family above the height a fifth have
regular readings in each of the four frames, so the orientations that a framed quadruple defines
orient the class once the turns carry them with signs.  Below that height the signs of any
rectangle in the first and third frames differ by the sign of two turns (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.hasRegularReadings_frames`: regular readings in the four frames.
* `FloerTheory.RectangleSigns.exists_isOrientedClass_frameOrientation_of_ends`: the oriented class.
* `FloerTheory.RectangleSigns.exists_isOrientedClass_frameOrientation`: up to a truncation.
* `FloerTheory.RectangleSigns.rigidRectangleSign_frameOrientation_third`: the first and third frames.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {Jr : RectangleFields D.Surface D.d} {Δ : MultiAnalyticData D}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o)
  {P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o}, D.RectClass x y z v → Prop} {ς : ℝ → ℝ} {T a₀ b₀ : ℝ}
  (hPl : IsPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ P ς T a₀ b₀ Jr)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
include hJ hij hjl hlo hPl he hF hsgn

variable {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}

/-- **Regular readings in the four frames.** -/
theorem hasRegularReadings_frames (k : D.RectClass x y z v)
    (hk : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0)
    (hkP : P k) :
    HasRegularReadings (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
        {q ∈ rectangleModuli Jr k | 1 / 5 < q.1} ∧
      HasRegularReadings (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
        {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1} ∧
      HasRegularReadings (D.curve l) (D.curve o) (D.curve i) (D.curve j)
        (turnedFamily (turnedFamily Jr))
        {q ∈ rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)) |
          1 / 5 < q.1} ∧
      HasRegularReadings (D.curve o) (D.curve i) (D.curve j) (D.curve l)
        (turnedFamily (turnedFamily (turnedFamily Jr)))
        {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
          (turnClass (turnClass (turnClass k))) | 1 / 5 < q.1} := by
  have hio := (hij.trans hjl).trans hlo
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  obtain ⟨ho₀, ho₁, -⟩ := isRectangleOrientation_frameOrientation Δ hij.ne hjl.ne hlo.ne hio.ne hP
    hPl.family.moved (he i j hij.ne) hF hsgn k
  have hS := isRectangleSpace_high Δ hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved
    (he i j hij.ne) k
  have hS₁ := isRectangleSpace_high Δ hjl.ne hlo.ne hio.ne' hij.ne' hP₁ hPl.family.moved.turned
    (he i j hij.ne) (turnClass k)
  have hk₁ := hk.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve o) (D.pair i j hij.ne).crosses (D.pair i o hio.ne).crosses
  have hreg₀ : HasRegularReadings (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1} :=
    hasRegularReadings_of_regular hS hk (sep_subset _ _)
      fun q hq => (hPl.high x y z v k hkP hk q hq.1).1 hq.2
  have hreg₁ : HasRegularReadings (D.curve j) (D.curve l) (D.curve o) (D.curve i)
      (turnedFamily Jr) {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1} :=
    hasRegularReadings_of_regular hS₁ hk₁ (sep_subset _ _) fun q hq => by
      set a : ↥(rectangleModuli Jr k) := (turnHomeomorph k).symm ⟨q, hq.1⟩
      have hq' : turnPair a.1 = q :=
        congrArg Subtype.val ((turnHomeomorph k).apply_symm_apply ⟨q, hq.1⟩)
      rw [← hq'] at hq ⊢
      exact (hPl.high x y z v k hkP hk a.1 a.2).2 hq.2
  refine ⟨hreg₀, hreg₁, ?_, ?_⟩
  · refine hreg₀.doubleTurn Δ hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved hS
      (isRectangleSpace_high Δ hlo.ne hio.ne' hij.ne hjl.ne'
        (isNearlySymmetricPathFor_turnedPaths hP₁) hPl.family.moved.turned.turned (he i j hij.ne)
        (turnClass (turnClass k))) ho₀ fun q hq => ?_
    set a := ((turnHomeomorph (J := Jr) k).trans (turnHomeomorph (turnClass k))).symm ⟨q, hq.1⟩
    have hq' : turnPair (turnPair a.1) = q := congrArg Subtype.val
      (((turnHomeomorph (J := Jr) k).trans (turnHomeomorph (turnClass k))).apply_symm_apply
        ⟨q, hq.1⟩)
    exact ⟨a.1, ⟨a.2, lt_of_lt_of_eq hq.2
      ((congrArg Prod.fst hq').symm.trans (fst_turnPair_twice a.2.1))⟩, hq'⟩
  · refine hreg₁.doubleTurn Δ hjl.ne hlo.ne hio.ne' hij.ne' hP₁ hPl.family.moved.turned hS₁
      (isRectangleSpace_high Δ hio.ne' hij.ne hjl.ne hlo.ne'
        (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP₁))
        hPl.family.moved.turned.turned.turned (he i j hij.ne)
        (turnClass (turnClass (turnClass k)))) ho₁ fun q hq => ?_
    set T₂ := (turnHomeomorph (J := turnedFamily Jr) (turnClass k)).trans
      (turnHomeomorph (turnClass (turnClass k)))
    have hq' : turnPair (turnPair (T₂.symm ⟨q, hq.1⟩).1) = q :=
      congrArg Subtype.val (T₂.apply_symm_apply ⟨q, hq.1⟩)
    exact ⟨_, ⟨(T₂.symm ⟨q, hq.1⟩).2,
      lt_of_lt_of_eq hq.2 ((congrArg Prod.fst hq').symm.trans
        (fst_turnPair_twice (T₂.symm ⟨q, hq.1⟩).2.1))⟩, hq'⟩

/-- **The oriented class** of the orientations in the four frames. -/
theorem exists_isOrientedClass_frameOrientation_of_ends {k : D.RectClass x y z v}
    (hk : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0)
    (hkP : P k) {hemb : IsEmbedding e}
    (hends : D.HasEndsOver hemb (D.indexSelection i j l o) J Jr K₁ K₂ K₃ K₄ k) {σ η₂ η₃ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hη₂ : η₂ = 1 ∨ η₂ = -1) (hη₃ : η₃ = 1 ∨ η₃ = -1)
    (hturn : IsTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1}
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1)
      σ)
    (h₀₂ : IsDoubleTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)) |
        1 / 5 < q.1}
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 2)
      η₂)
    (h₁₃ : IsDoubleTurnSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass k))) | 1 / 5 < q.1}
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 3)
      η₃) :
    ∃ C C₁ C₂ C₃, IsOrientedClass (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr k C C₁ C₂ C₃
      (-σ) (-σ * η₂) (-σ * η₂ * η₃)
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1)
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 2)
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 3) := by
  obtain ⟨ho₀, ho₁, ho₂, ho₃⟩ := isRectangleOrientation_frameOrientation Δ hij.ne hjl.ne hlo.ne
    ((hij.trans hjl).trans hlo).ne
    (P := ![J i j, J j l, J l o, J i o]) (fun c => by fin_cases c <;> exact hJ _ _)
    hPl.family.moved (he i j hij.ne) hF hsgn k
  obtain ⟨hr₀, hr₁, hr₂, hr₃⟩ := hasRegularReadings_frames hJ hij hjl hlo hPl he hF hsgn k hk hkP
  exact exists_isOrientedClass_of_plumbing hJ hij hjl hlo hPl he hends ho₀ hr₀ ho₁ hr₁ ho₂ hr₂ ho₃
    hr₃ hσ hη₂ hη₃ hturn h₀₂ h₁₃

/-- **The first and third frames below a fifth.**  The signs of a rectangle differ by the sign of
two turns. -/
theorem rigidRectangleSign_frameOrientation_third (R : D.RectClass x y z v)
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ rectangleModuli Jr R) (hlow : q.1 ≤ 1 / 5) {η : ℤ}
    (hturn : IsDoubleTurnSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass R) | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass R))) | 1 / 5 < q.1}
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 3)
      η) :
    rigidRectangleSign (D.curve o) (D.curve i) (D.curve j) (D.curve l)
        (turnedFamily (turnedFamily (turnedFamily Jr)))
        (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 3) (turnPair (turnPair (turnPair q))) =
      η * rigidRectangleSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
        (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1) (turnPair q) := by
  have hio := (hij.trans hjl).trans hlo
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  obtain ⟨-, ho₁, -, ho₃⟩ := isRectangleOrientation_frameOrientation Δ hij.ne hjl.ne hlo.ne hio.ne
    hP hPl.family.moved (he i j hij.ne) hF hsgn R
  have hhigh := fifth_lt_dualHeight hq.1 hlow
  exact rigidRectangleSign_doubleTurn_eq Δ hjl.ne hlo.ne hio.ne' hij.ne' hP₁
    hPl.family.moved.turned
    (isRectangleSpace_high Δ hjl.ne hlo.ne hio.ne' hij.ne' hP₁ hPl.family.moved.turned
      (he i j hij.ne) (turnClass R))
    (isRectangleSpace_high Δ hio.ne' hij.ne hjl.ne hlo.ne'
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP₁))
      hPl.family.moved.turned.turned.turned (he i j hij.ne) (turnClass (turnClass (turnClass R))))
    ho₁ ho₃ ⟨turnPair_mem hq, hhigh⟩
    ⟨turnPair_mem (turnPair_mem (turnPair_mem hq)),
      by rw [fst_turnPair_twice (turnPair_mem hq).1]; exact hhigh⟩ hhigh.le hturn

omit hJ hij hjl hlo hPl he hF hsgn in
/-- **The oriented class** of a class up to the truncation. -/
theorem exists_isOrientedClass_frameOrientation (hJ : ∀ a b,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hij : i < j) (hjl : j < l) (hlo : l < o) {β : ℕ}
    (hPl : IsRegularPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ β ς T a₀ b₀ Jr)
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) (hF : F.ExtendsLocally)
    (hsgn : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
    [Subsingleton (Fin D.k)] (m : Fin D.k)
    (hadm : D.IsAdmissible) (hgood : ∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b))
    (hK₁ : Δ.IsRegularFamily 4 J i j l K₁) (hK₂ : Δ.IsRegularFamily 4 J i l o K₂)
    (hK₃ : Δ.IsRegularFamily 4 J j l o K₃) (hK₄ : Δ.IsRegularFamily 4 J i j o K₄)
    (k : D.RectClass x y z v)
    (hk : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0)
    (hkβ : ∀ r', HasRectangleWinding (D.w m) k r' → r' ≤ (β : ℤ)) {σ η₂ η₃ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hη₂ : η₂ = 1 ∨ η₂ = -1) (hη₃ : η₃ = 1 ∨ η₃ = -1)
    (hturn : IsTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1}
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1)
      σ)
    (h₀₂ : IsDoubleTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)) |
        1 / 5 < q.1}
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 2)
      η₂)
    (h₁₃ : IsDoubleTurnSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass k))) | 1 / 5 < q.1}
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 3)
      η₃) :
    ∃ C C₁ C₂ C₃, IsOrientedClass (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr k C C₁ C₂ C₃
      (-σ) (-σ * η₂) (-σ * η₂ * η₃)
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0) (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1)
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 2)
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 3) :=
  exists_isOrientedClass_frameOrientation_of_ends hJ hij hjl hlo hPl he hF hsgn hk
    (fun c r hr => hkβ r (Subsingleton.elim c m ▸ hr))
    (hPl.hasEndsOver (by norm_num) (by norm_num) hadm hJ hgood hij hjl hlo hK₁ hK₂ hK₃ hK₄ m he hk
      hkβ) hσ hη₂ hη₃ hturn h₀₂ h₁₃

end FloerTheory.RectangleSigns

end

/-
Lemmas only: the class sums from the signs of the six kinds of ends in the frames that read them.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Oriented
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.FromEnds
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.Readings

/-!
# Class sums from the signs in four frames

The values of the configurations of a class are its end signs when the class is oriented through
four frames and, in the frame that reads an end, the signs of the bijective slices at a neck and
of the border by the height and the disc at a vertex are the value of the configuration times the
signs of the turns to that frame.  Above the height a fifth the first and last vertices are read in
the frame itself and the middle ones in the second turn, below it in the first and third turns.
End signs over every class up to the truncation give the class sums (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16, with
signs).

## Main definitions

* `FloerTheory.RectangleSigns.HasEndSigns`: values of configurations that the ends of a class have.

## Main results

* `FloerTheory.RectangleSigns.hasClassSumsOver_of_endSigns`: the class sums.
* `FloerTheory.RectangleSigns.hasClassSumsAt_of_endSigns`: the class sums up to a truncation.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles
open scoped Manifold ContDiff Topology ENNReal Real
open Duality (halfTurn)

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}
  (J : Fin N → Fin N → D.PathOn) (K₁ K₂ K₃ K₄ : D.FamilyOn) (Jr : RectangleFields D.Surface D.d)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} (hemb : IsEmbedding e)
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
  (k : D.RectClass x y z v)
  (σ : Weighted.RectangleConfigurations (D.curve i) (D.curve j) (D.curve l) (D.curve o)
    (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr x y z v → ℤ)

/-- The configurations over the class have the values `σ`, one or minus one, as the signs of their
ends in the frames `o₀`, `o₁`, `o₂`, `o₃` through which coordinates orient it. -/
def HasEndSigns : Prop :=
  ∃ C C₁ C₂ C₃ ε₁ ε₂ ε₃ o₀ o₁ o₂ o₃,
    IsOrientedClass (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr k C C₁ C₂ C₃ ε₁ ε₂ ε₃
      o₀ o₁ o₂ o₃ ∧
    (∀ t, Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k →
      σ t = 1 ∨ σ t = -1) ∧
    (∀ t : UpperEnds D (D.indexSelection i j l o) k K₁ K₂,
      ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
        {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R : ℝ}
        {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)},
      IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 t.1.1.1 z.1 v.1 K₁ K₂
        t.1.2.1.2.1 t.1.2.2.2.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q →
      IsPlumbable R puncturedTriangle puncturedTriangle K₁ K₂ (J i l) →
      HasNeckSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr (rectangleModuli Jr k) o₀
        Φ₁ Φ₂ Ψ₁ Ψ₂ (fun S => rectangleFamily S K₁ K₂) (ρ / 2) Q
        (σ (.inl (.inl (.inl (.inl (.inl t.1))))))) ∧
    (∀ t : LowerEnds D (D.indexSelection i j l o) k K₃ K₄,
      ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
        {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R R₀ B : ℝ}
        {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)},
      IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) y.1 z.1 t.1.1.1 v.1 x.1 K₃
        (rotateFamily (rotateFamily K₄)) t.1.2.1.2.1 (turnedUpperTriangle t.1.2.2.2.1) Φ₁ Φ₂ Ψ₁ Ψ₂
        V₁ V₂ W₁ W₂ ρ R Q →
      R + 1 ≤ R₀ → HasNeckCoefficients Q Φ₁ Φ₂ (fun S ζ => turnedFamily Jr (2 * S, ζ)) R₀ B →
      HasNeckSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
        (rectangleModuli (turnedFamily Jr) (turnClass k)) o₁ Φ₁ Φ₂ Ψ₁ Ψ₂
        (fun S ζ => turnedFamily Jr (2 * S, ζ)) (ρ / 2) Q
        (ε₁ * σ (.inl (.inl (.inl (.inl (.inr t.1))))))) ∧
    (∀ t : FirstEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
      (1 / 5 < t.1.2.2.2.1.1 → HasVertexSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) true
        t.1.1.1 y.1 z.1 v.1 x.1 t.1.2.2.2.1 u Jr (J i j) hemb (rectangleModuli Jr k) o₀
        (σ (.inl (.inl (.inl (.inr t.1)))))) ∧
      (t.1.2.2.2.1.1 ≤ 1 / 5 → HasVertexSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) false
        y.1 z.1 v.1 t.1.1.1 x.1 (turnPair t.1.2.2.2.1) (halfTurn u) (turnedFamily Jr)
        (turnedPaths ![J i j, J j l, J l o, J i o] 3) hemb
        (rectangleModuli (turnedFamily Jr) (turnClass k)) o₁
        (ε₁ * σ (.inl (.inl (.inl (.inr t.1))))))) ∧
    (∀ t : SecondEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
      (1 / 5 < t.1.2.2.2.1.1 → HasVertexSign (D.curve l) (D.curve o) (D.curve i) (D.curve j) false
        z.1 v.1 x.1 t.1.1.1 y.1 (turnPair (turnPair t.1.2.2.2.1)) (halfTurn u)
        (turnedFamily (turnedFamily Jr))
        (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o]) 3) hemb
        (rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k))) o₂
        (ε₂ * (ε₁ * σ (.inl (.inl (.inr t.1)))))) ∧
      (t.1.2.2.2.1.1 ≤ 1 / 5 → HasVertexSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) true
        t.1.1.1 z.1 v.1 x.1 y.1 (turnPair t.1.2.2.2.1) u (turnedFamily Jr)
        (turnedPaths ![J i j, J j l, J l o, J i o] 0) hemb
        (rectangleModuli (turnedFamily Jr) (turnClass k)) o₁
        (ε₁ * σ (.inl (.inl (.inr t.1)))))) ∧
    (∀ t : ThirdEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
      (1 / 5 < t.1.2.2.2.1.1 → HasVertexSign (D.curve l) (D.curve o) (D.curve i) (D.curve j) true
        t.1.1.1 v.1 x.1 y.1 z.1 (turnPair (turnPair t.1.2.2.2.1)) u
        (turnedFamily (turnedFamily Jr))
        (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o]) 0) hemb
        (rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k))) o₂
        (ε₂ * (ε₁ * σ (.inl (.inr t.1))))) ∧
      (t.1.2.2.2.1.1 ≤ 1 / 5 → HasVertexSign (D.curve o) (D.curve i) (D.curve j) (D.curve l) false
        v.1 x.1 y.1 t.1.1.1 z.1 (turnPair (turnPair (turnPair t.1.2.2.2.1))) (halfTurn u)
        (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnedPaths (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o])) 3) hemb
        (rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
          (turnClass (turnClass (turnClass k)))) o₃ (ε₃ * (ε₂ * (ε₁ * σ (.inl (.inr t.1))))))) ∧
    ∀ t : LastEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.2.2.1,
      (1 / 5 < t.1.2.1.2.1.1 → HasVertexSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) false
        x.1 y.1 z.1 t.1.1.1 v.1 t.1.2.1.2.1 u Jr (J i o) hemb (rectangleModuli Jr k) o₀
        (σ (.inr t.1))) ∧
      (t.1.2.1.2.1.1 ≤ 1 / 5 → HasVertexSign (D.curve o) (D.curve i) (D.curve j) (D.curve l) true
        t.1.1.1 x.1 y.1 z.1 v.1 (turnPair (turnPair (turnPair t.1.2.1.2.1))) (halfTurn u)
        (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnedPaths (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o])) 0) hemb
        (rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
          (turnClass (turnClass (turnClass k)))) o₃ (ε₃ * (ε₂ * (ε₁ * σ (.inr t.1)))))

variable {J K₁ K₂ K₃ K₄ Jr} {Δ : MultiAnalyticData D} {ς : ℝ → ℝ} {T a₀ b₀ : ℝ}
  [FiniteDimensional ℝ W]

/-- **The class sums over the classes with `P`** from end signs over each of them, if the pieces of
these classes have `P` too. -/
theorem hasClassSumsOver_of_endSigns (hJ : ∀ a b,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpath : ∀ a b (h : a < b), Δ.IsRegularPath 4 a b h.ne (J a b))
    (hij : i < j) (hjl : j < l) (hlo : l < o)
    (hK₁ : Δ.IsRegularFamily 4 J i j l K₁) (hK₂ : Δ.IsRegularFamily 4 J i l o K₂)
    (hK₃ : Δ.IsRegularFamily 4 J j l o K₃) (hK₄ : Δ.IsRegularFamily 4 J i j o K₄)
    {P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
      {v : D.Generator i o}, D.RectClass x y z v → Prop} (hkept : IsKeptByPieces J P)
    (hPl : IsPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ P ς T a₀ b₀ Jr)
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {a : ∀ x x', Degeneration.Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ}
    {b : ∀ y y', Degeneration.Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ}
    {c : ∀ z z', Degeneration.Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ}
    {d : ∀ v v', Degeneration.Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ}
    {s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ}
    {s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ}
    {s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ}
    {s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ}
    {r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o),
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → ℤ}
    {κ : D.Generator i j → ℤ} {κ' : D.Generator i j → D.Generator j l → ℤ}
    {μ : D.Generator i j → ℤ}
    (hends : ∀ k : D.RectClass x y z v,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0 → P k →
      D.HasEndsOver hemb (D.indexSelection i j l o) J Jr K₁ K₂ K₃ K₄ k)
    (hsigns : ∀ k : D.RectClass x y z v,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0 → P k →
      HasEndSigns J K₁ K₂ K₃ K₄ Jr hemb k
        (configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v)) :
    HasClassSumsOver J K₁ K₂ K₃ K₄ Jr a b c d s₁ s₂ s₃ s₄ r κ κ' μ
      fun k : D.RectClass x y z v => P k := by
  intro k hk hkP hfin
  obtain ⟨C, C₁, C₂, C₃, ε₁, ε₂, ε₃, o₀, o₁, o₂, o₃, hO, hσ, hup, hlow, hfi, hse, hth, hla⟩ :=
    hsigns k hk hkP
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hends := hends k hk hkP
  have hch := hends.chart
  have hch₁ := exists_chart_turned hch
  have hch₂ := exists_chart_turned hch₁
  have hch₃ := exists_chart_turned hch₂
  have hS₀ := isRectangleSpace_high Δ hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved
    (he i j hij.ne) k
  have hS₁ := isRectangleSpace_high Δ hjl.ne hlo.ne hio.ne' hij.ne'
    (isNearlySymmetricPathFor_turnedPaths hP) hPl.family.moved.turned (he i j hij.ne) (turnClass k)
  have hS₂ := isRectangleSpace_high Δ hlo.ne hio.ne' hij.ne hjl.ne'
    (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
    hPl.family.moved.turned.turned (he i j hij.ne) (turnClass (turnClass k))
  have hS₃ := isRectangleSpace_high Δ hio.ne' hij.ne hjl.ne hlo.ne'
    (isNearlySymmetricPathFor_turnedPaths
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP)))
    hPl.family.moved.turned.turned.turned (he i j hij.ne) (turnClass (turnClass (turnClass k)))
  have g₀ := exists_coordinate_growing_of_frame hS₀ hO.frame₀.orientation hch hO.frame₀.agree
  have g₁ := exists_coordinate_growing_of_frame hS₁ hO.frame₁.orientation hch₁ hO.frame₁.agree
  have g₂ := exists_coordinate_growing_of_frame hS₂ hO.frame₂.orientation hch₂ hO.frame₂.agree
  have g₃ := exists_coordinate_growing_of_frame hS₃ hO.frame₃.orientation hch₃ hO.frame₃.agree
  have dual : ∀ {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      0 < q.1 → q.1 ≤ 1 / 5 → 1 / 5 < (turnPair q).1 := fun h0 h => fifth_lt_dualHeight h0 h
  have two : ∀ {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      0 < q.1 → (turnPair (turnPair q)).1 = q.1 := fun h0 => dualHeight_dualHeight h0
  refine Eq.trans ?_ (finsum_rectangleGlue_eq_zero_of_directions hJ hpath hij hjl hlo
    hK₁ hK₂ hK₃ hK₄ hkept hPl hemb hkP hends hO.orienting hO.carried₁ hO.sign₁ hO.carried₂ hO.sign₂
    hO.carried₃ hO.sign₃
    (isHeightDirected_of_frame hS₀ hO.frame₀.orientation hch hO.frame₀.agree)
    (isHeightDirected_of_frame hS₁ hO.frame₁.orientation hch₁ hO.frame₁.agree) hσ hup hlow
    (fun t u hu => ?_) (fun t u hu => ?_) (fun t u hu => ?_) (fun t u hu => ?_) ℤ)
  · simp
  · exact ⟨fun h => isDirectedVertex_of_readings hemb h g₀ ((hfi t u hu).1 h),
      fun h => isDirectedVertex_of_readings hemb (dual t.1.2.2.2.2.1 h) g₁ ((hfi t u hu).2 h)⟩
  · exact ⟨fun h => isDirectedVertex_of_readings hemb
        (by rwa [two t.1.2.2.2.2.1]) g₂ ((hse t u hu).1 h),
      fun h => isDirectedVertex_of_readings hemb (dual t.1.2.2.2.2.1 h) g₁ ((hse t u hu).2 h)⟩
  · exact ⟨fun h => isDirectedVertex_of_readings hemb
        (by rwa [two t.1.2.2.2.2.1]) g₂ ((hth t u hu).1 h),
      fun h => isDirectedVertex_of_readings hemb
        (by rw [two (dualHeight_pos t.1.2.2.2.2.1)]; exact dual t.1.2.2.2.2.1 h) g₃
        ((hth t u hu).2 h)⟩
  · exact ⟨fun h => isDirectedVertex_of_readings hemb h g₀ ((hla t u hu).1 h),
      fun h => isDirectedVertex_of_readings hemb
        (by rw [two (dualHeight_pos t.1.2.1.2.2.1)]; exact dual t.1.2.1.2.2.1 h) g₃
        ((hla t u hu).2 h)⟩

/-- **The class sums at four corners** from end signs over every class up to the truncation. -/
theorem hasClassSumsAt_of_endSigns [Subsingleton (Fin D.k)] (m : Fin D.k) (hadm : D.IsAdmissible)
    (hJ : ∀ a b,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hgood : ∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b))
    (hij : i < j) (hjl : j < l) (hlo : l < o)
    (hK₁ : Δ.IsRegularFamily 4 J i j l K₁) (hK₂ : Δ.IsRegularFamily 4 J i l o K₂)
    (hK₃ : Δ.IsRegularFamily 4 J j l o K₃) (hK₄ : Δ.IsRegularFamily 4 J i j o K₄) {β : ℕ}
    (hPl : IsRegularPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ β ς T a₀ b₀ Jr)
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {a : ∀ x x', Degeneration.Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ}
    {b : ∀ y y', Degeneration.Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ}
    {c : ∀ z z', Degeneration.Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ}
    {d : ∀ v v', Degeneration.Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ}
    {s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ}
    {s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ}
    {s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ}
    {s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ}
    {r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o),
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → ℤ}
    {κ : D.Generator i j → ℤ} {κ' : D.Generator i j → D.Generator j l → ℤ}
    {μ : D.Generator i j → ℤ}
    (hsigns : ∀ k : D.RectClass x y z v,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0 →
      (∀ r', HasRectangleWinding (D.w m) k r' → r' ≤ (β : ℤ)) →
      HasEndSigns J K₁ K₂ K₃ K₄ Jr hemb k
        (configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v)) :
    HasClassSumsAt J K₁ K₂ K₃ K₄ Jr m β a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v :=
  fun k hk hkβ => hasClassSumsOver_of_endSigns hemb hJ
    (fun a b h => (hgood a b h).toIsRegularPath) hij hjl hlo hK₁ hK₂ hK₃ hK₄
    (isKeptByPieces_winding_le hJ hij.ne hjl.ne hlo.ne ((hij.trans hjl).trans hlo).ne β) hPl he
    (fun k hk hkP => hPl.hasEndsOver (by norm_num) (by norm_num) hadm hJ hgood hij hjl hlo hK₁ hK₂
      hK₃ hK₄ m he hk (hkP m))
    (fun k hk hkP => hsigns k hk (hkP m)) k hk fun c r hr => hkβ r (Subsingleton.elim c m ▸ hr)

end FloerTheory.RectangleSigns

end

/-
Lemmas only: the class sums at two middle corners from the signs of the ends in the four frames.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.AtCorners
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Values

/-!
# The class sums at two middle corners

Let the classes with the middle corners `θ` and `θ'` be oriented through four frames by turns
whose signs depend on the corners alone.  Suppose that in the frame that reads an end the signs at
the necks are the products of the two triangles, with a unit of the first corner below, and those
at the vertices the products of the disc, the rectangle and a unit of their corners, which is one
at the first and last vertex above the height a fifth and the turn of the rectangle times that of
the class below.  Then the products sum to zero over each class, with the values of `cornerValue`
for the rectangles (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 8.16, with signs).

## Main definitions

* `FloerTheory.RectangleSigns.HasFrameLaws`: the signs in the frames that read the ends.

## Main results

* `FloerTheory.RectangleSigns.hasClassSumsAt_cornerValue`: the class sums.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles
open scoped Manifold ContDiff Topology ENNReal Real
open Duality (halfTurn)

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {Jr : RectangleFields D.Surface D.d}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} (hemb : IsEmbedding e)

variable (J K₁ K₂ K₃ K₄ Jr) in
/-- The signs in the frames that read the ends of the classes at the corners `x`, `θ`, `θ'`, `v`:
products over the pieces with units of their corners, and one value of the isolated rectangles
beside the last vertex in the first and third frames. -/
def HasFrameLaws (m : Fin D.k) (β : ℕ) (θ : D.Generator j l) (θ' : D.Generator l o)
    (a : ∀ x x', Degeneration.Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ)
    (b : ∀ y y', Degeneration.Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ)
    (c : ∀ z z', Degeneration.Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ)
    (d : ∀ v v', Degeneration.Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ)
    (s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ)
    (s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ)
    (s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ)
    (s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ)
    (o₀ o₁ o₂ o₃ : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o →
      RectangleSignFunction D.Surface D.d)
    (ε₁ ε₂ ε₃ : D.Generator i j → D.Generator i o → ℤ)
    (η : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ)
    (η' : D.Generator i j → D.Generator i o → ℤ)
    (k₂ k₂' : D.Generator i j → D.Generator j l → D.Generator i o → ℤ)
    (k₃ k₃' : D.Generator i j → D.Generator l o → D.Generator i o → ℤ)
    (μ : D.Generator i j → ℤ) (x : D.Generator i j) (v : D.Generator i o) : Prop :=
  (∀ k : D.RectClass x θ θ' v,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0 →
      (∀ r', HasRectangleWinding (D.w m) k r' → r' ≤ (β : ℤ)) →
      ∃ C C₁ C₂ C₃, IsOrientedClass (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr k C C₁ C₂ C₃
          (ε₁ x v) (ε₂ x v) (ε₃ x v) (o₀ x θ θ' v) (o₁ x θ θ' v) (o₂ x θ θ' v) (o₃ x θ θ' v) ∧
        (∀ t, Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
            (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr
            (x := x) (y := θ) (z := θ') (v := v) t = k →
          IsUnit (configurationSign a b c d s₁ s₂ s₃ s₄ (cornerValue (D.curve i) (D.curve j)
            (D.curve l) (D.curve o) Jr o₀ o₁ o₂ o₃ ε₁ ε₂ ε₃ θ θ' η k₂ k₂' k₃ k₃')
            (fun _ => 1) (fun _ _ => 1) μ x θ θ' v t)) ∧
        (∀ t : UpperEnds D (D.indexSelection i j l o) k K₁ K₂,
          ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
            {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R : ℝ}
            {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4
              (Fin 0 → ℝ)},
          IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
            (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 θ.1 t.1.1.1 θ'.1 v.1 K₁ K₂
            t.1.2.1.2.1 t.1.2.2.2.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q →
          IsPlumbable R puncturedTriangle puncturedTriangle K₁ K₂ (J i l) →
          HasNeckSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr (rectangleModuli Jr k)
            (o₀ x θ θ' v) Φ₁ Φ₂ Ψ₁ Ψ₂ (fun S => rectangleFamily S K₁ K₂) (ρ / 2) Q
            (s₁ x θ t.1.1 t.1.2.1 * s₂ t.1.1 θ' v t.1.2.2)) ∧
        (∀ t : LowerEnds D (D.indexSelection i j l o) k K₃ K₄,
          ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
            {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R R₀ B : ℝ}
            {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4
              (Fin 0 → ℝ)},
          IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
            (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) θ.1 θ'.1 t.1.1.1 v.1 x.1 K₃
            (rotateFamily (rotateFamily K₄)) t.1.2.1.2.1 (turnedUpperTriangle t.1.2.2.2.1) Φ₁ Φ₂
            Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q →
          R + 1 ≤ R₀ →
          HasNeckCoefficients Q Φ₁ Φ₂ (fun S ζ => turnedFamily Jr (2 * S, ζ)) R₀ B →
          HasNeckSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
            (rectangleModuli (turnedFamily Jr) (turnClass k)) (o₁ x θ θ' v) Φ₁ Φ₂ Ψ₁ Ψ₂
            (fun S ζ => turnedFamily Jr (2 * S, ζ)) (ρ / 2) Q
            (ε₁ x v * (μ x * (s₃ θ θ' t.1.1 t.1.2.1 * s₄ x t.1.1 v t.1.2.2)))) ∧
        (∀ t : FirstEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
          (1 / 5 < t.1.2.2.2.1.1 → HasVertexSign (D.curve i) (D.curve j) (D.curve l) (D.curve o)
            true t.1.1.1 θ.1 θ'.1 v.1 x.1 t.1.2.2.2.1 u Jr (J i j) hemb (rectangleModuli Jr k)
            (o₀ x θ θ' v) (a x t.1.1 t.1.2.1 * rigidRectangleSign (D.curve i) (D.curve j)
              (D.curve l) (D.curve o) Jr (o₀ t.1.1 θ θ' v) t.1.2.2.2.1)) ∧
          (t.1.2.2.2.1.1 ≤ 1 / 5 → HasVertexSign (D.curve j) (D.curve l) (D.curve o) (D.curve i)
            false θ.1 θ'.1 v.1 t.1.1.1 x.1 (turnPair t.1.2.2.2.1) (halfTurn u) (turnedFamily Jr)
            (turnedPaths ![J i j, J j l, J l o, J i o] 3) hemb
            (rectangleModuli (turnedFamily Jr) (turnClass k)) (o₁ x θ θ' v)
            (ε₁ x v * η t.1.1 θ θ' v * (a x t.1.1 t.1.2.1 * rigidRectangleSign (D.curve j)
              (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr) (o₁ t.1.1 θ θ' v)
              (turnPair t.1.2.2.2.1))))) ∧
        (∀ t : SecondEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
          (1 / 5 < t.1.2.2.2.1.1 → HasVertexSign (D.curve l) (D.curve o) (D.curve i) (D.curve j)
            false θ'.1 v.1 x.1 t.1.1.1 θ.1 (turnPair (turnPair t.1.2.2.2.1)) (halfTurn u)
            (turnedFamily (turnedFamily Jr))
            (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o]) 3) hemb
            (rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)))
            (o₂ x θ θ' v) (b θ t.1.1 t.1.2.1 * (k₂ x t.1.1 v * rigidRectangleSign (D.curve l)
              (D.curve o) (D.curve i) (D.curve j) (turnedFamily (turnedFamily Jr))
              (o₂ x t.1.1 θ' v) (turnPair (turnPair t.1.2.2.2.1))))) ∧
          (t.1.2.2.2.1.1 ≤ 1 / 5 → HasVertexSign (D.curve j) (D.curve l) (D.curve o) (D.curve i)
            true t.1.1.1 θ'.1 v.1 x.1 θ.1 (turnPair t.1.2.2.2.1) u (turnedFamily Jr)
            (turnedPaths ![J i j, J j l, J l o, J i o] 0) hemb
            (rectangleModuli (turnedFamily Jr) (turnClass k)) (o₁ x θ θ' v)
            (b θ t.1.1 t.1.2.1 * (k₂' x t.1.1 v * rigidRectangleSign (D.curve j) (D.curve l)
              (D.curve o) (D.curve i) (turnedFamily Jr) (o₁ x t.1.1 θ' v)
              (turnPair t.1.2.2.2.1))))) ∧
        (∀ t : ThirdEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
          (1 / 5 < t.1.2.2.2.1.1 → HasVertexSign (D.curve l) (D.curve o) (D.curve i) (D.curve j)
            true t.1.1.1 v.1 x.1 θ.1 θ'.1 (turnPair (turnPair t.1.2.2.2.1)) u
            (turnedFamily (turnedFamily Jr))
            (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o]) 0) hemb
            (rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)))
            (o₂ x θ θ' v) (c θ' t.1.1 t.1.2.1 * (k₃ x t.1.1 v * rigidRectangleSign (D.curve l)
              (D.curve o) (D.curve i) (D.curve j) (turnedFamily (turnedFamily Jr))
              (o₂ x θ t.1.1 v) (turnPair (turnPair t.1.2.2.2.1))))) ∧
          (t.1.2.2.2.1.1 ≤ 1 / 5 → HasVertexSign (D.curve o) (D.curve i) (D.curve j) (D.curve l)
            false v.1 x.1 θ.1 t.1.1.1 θ'.1 (turnPair (turnPair (turnPair t.1.2.2.2.1))) (halfTurn u)
            (turnedFamily (turnedFamily (turnedFamily Jr)))
            (turnedPaths (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o])) 3) hemb
            (rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
              (turnClass (turnClass (turnClass k)))) (o₃ x θ θ' v)
            (c θ' t.1.1 t.1.2.1 * (k₃' x t.1.1 v * rigidRectangleSign (D.curve o) (D.curve i)
              (D.curve j) (D.curve l) (turnedFamily (turnedFamily (turnedFamily Jr)))
              (o₃ x θ t.1.1 v) (turnPair (turnPair (turnPair t.1.2.2.2.1))))))) ∧
        ∀ t : LastEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.2.2.1,
          (1 / 5 < t.1.2.1.2.1.1 → HasVertexSign (D.curve i) (D.curve j) (D.curve l) (D.curve o)
            false x.1 θ.1 θ'.1 t.1.1.1 v.1 t.1.2.1.2.1 u Jr (J i o) hemb (rectangleModuli Jr k)
            (o₀ x θ θ' v) (rigidRectangleSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
              (o₀ x θ θ' t.1.1) t.1.2.1.2.1 * d t.1.1 v t.1.2.2)) ∧
          (t.1.2.1.2.1.1 ≤ 1 / 5 → HasVertexSign (D.curve o) (D.curve i) (D.curve j) (D.curve l)
            true t.1.1.1 x.1 θ.1 θ'.1 v.1 (turnPair (turnPair (turnPair t.1.2.1.2.1))) (halfTurn u)
            (turnedFamily (turnedFamily (turnedFamily Jr)))
            (turnedPaths (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o])) 0) hemb
            (rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
              (turnClass (turnClass (turnClass k)))) (o₃ x θ θ' v)
            (ε₃ x v * (ε₂ x v * ε₁ x v) * η' x t.1.1 * (rigidRectangleSign (D.curve o) (D.curve i)
              (D.curve j) (D.curve l) (turnedFamily (turnedFamily (turnedFamily Jr)))
              (o₃ x θ θ' t.1.1) (turnPair (turnPair (turnPair t.1.2.1.2.1))) *
                d t.1.1 v t.1.2.2)))) ∧
  ∀ v' (t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
        x θ θ' v'), t.2.1.1 ≤ 1 / 5 →
      η' x v' * rigidRectangleSign (D.curve o) (D.curve i) (D.curve j) (D.curve l)
          (turnedFamily (turnedFamily (turnedFamily Jr))) (o₃ x θ θ' v')
          (turnPair (turnPair (turnPair t.2.1))) =
        η x θ θ' v' * rigidRectangleSign (D.curve j) (D.curve l) (D.curve o) (D.curve i)
          (turnedFamily Jr) (o₁ x θ θ' v') (turnPair t.2.1)

variable {Δ : MultiAnalyticData D} [Subsingleton (Fin D.k)] (m : Fin D.k)
  (hadm : D.IsAdmissible)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hgood : ∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o)
  (hK₁ : Δ.IsRegularFamily 4 J i j l K₁) (hK₂ : Δ.IsRegularFamily 4 J i l o K₂)
  (hK₃ : Δ.IsRegularFamily 4 J j l o K₃) (hK₄ : Δ.IsRegularFamily 4 J i j o K₄)
  {β : ℕ} {ς : ℝ → ℝ} {T a₀ b₀ : ℝ}
  (hPl : IsRegularPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ β ς T a₀ b₀ Jr)
  [FiniteDimensional ℝ W]
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
include m hadm hJ hgood hij hjl hlo hK₁ hK₂ hK₃ hK₄ hPl he

variable {θ : D.Generator j l} {θ' : D.Generator l o}

omit [Fact ((1 : ℝ≥0∞) ≤ 4)] m hadm hJ hgood hij hjl hlo hK₁ hK₂ hK₃ hK₄ hPl he
  [Subsingleton (Fin D.k)] [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- An equal value is the sign of the border as well. -/
theorem HasVertexSign.congr {a b c e' : Fin D.d → Circle → D.Surface} {q : Bool}
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {p : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {J : RectangleFields D.Surface D.d}
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
    {f : RectangleSignFunction D.Surface D.d} {σ σ' : ℤ}
    (h : HasVertexSign a b c e' q x y z v w p u J K hemb M f σ) (he : σ = σ') :
    HasVertexSign a b c e' q x y z v w p u J K hemb M f σ' :=
  he ▸ h

/-- **The class sums at two middle corners.** -/
theorem hasClassSumsAt_cornerValue
    {a : ∀ x x', Degeneration.Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ}
    {b : ∀ y y', Degeneration.Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ}
    {c : ∀ z z', Degeneration.Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ}
    {d : ∀ v v', Degeneration.Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ}
    {s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ}
    {s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ}
    {s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ}
    {s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ}
    {o₀ o₁ o₂ o₃ : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o →
      RectangleSignFunction D.Surface D.d}
    {ε₁ ε₂ ε₃ : D.Generator i j → D.Generator i o → ℤ}
    {η : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ}
    {η' : D.Generator i j → D.Generator i o → ℤ}
    {k₂ k₂' : D.Generator i j → D.Generator j l → D.Generator i o → ℤ}
    {k₃ k₃' : D.Generator i j → D.Generator l o → D.Generator i o → ℤ}
    {μ : D.Generator i j → ℤ} {x : D.Generator i j} {v : D.Generator i o}
    (h : HasFrameLaws J K₁ K₂ K₃ K₄ Jr hemb m β θ θ' a b c d s₁ s₂ s₃ s₄ o₀ o₁ o₂ o₃ ε₁ ε₂ ε₃ η
      η' k₂ k₂' k₃ k₃' μ x v) :
    HasClassSumsAt J K₁ K₂ K₃ K₄ Jr m β a b c d s₁ s₂ s₃ s₄ (cornerValue (D.curve i) (D.curve j)
      (D.curve l) (D.curve o) Jr o₀ o₁ o₂ o₃ ε₁ ε₂ ε₃ θ θ' η k₂ k₂' k₃ k₃')
      (fun _ => 1) (fun _ _ => 1) μ x θ θ' v := by
  obtain ⟨hclass, hrigid⟩ := h
  refine hasClassSumsAt_of_endSigns hemb m hadm hJ hgood hij hjl hlo hK₁ hK₂ hK₃ hK₄ hPl he
    fun k hk hkβ => ?_
  obtain ⟨C, C₁, C₂, C₃, hO, hu, hup, hlow, hfi, hse, hth, hla⟩ := hclass k hk hkβ
  have h₁ : ε₁ x v * ε₁ x v = 1 := by rcases hO.sign₁ with h | h <;> simp [h]
  have h₂ : ε₂ x v * ε₂ x v = 1 := by rcases hO.sign₂ with h | h <;> simp [h]
  have h₃ : ε₃ x v * ε₃ x v = 1 := by rcases hO.sign₃ with h | h <;> simp [h]
  refine ⟨C, C₁, C₂, C₃, _, _, _, _, _, _, _, hO, fun t ht => Int.isUnit_iff.1 (hu t ht), hup,
    fun t => hlow t, fun t u hu => ?_, fun t u hu => ?_, fun t u hu => ?_, fun t u hu => ?_⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · refine ((hfi t u hu).1 h).congr hemb ?_
      simp only [configurationSign, cornerValue, absorbedValue_top, topValue]
      rw [if_pos h]
    · refine ((hfi t u hu).2 h).congr hemb ?_
      simp only [configurationSign, cornerValue, absorbedValue_top, topValue]
      rw [if_neg (not_lt.2 h)]
      ring
  · have hne : t.1.1 ≠ θ := (ne_of_disc (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
      (D.pair j l hjl.ne).crosses t.1.2.1).symm
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine ((hse t u hu).1 h).congr hemb ?_
      simp only [configurationSign, cornerValue, absorbedValue_second hne, secondValue, one_mul]
      rw [if_pos h]
      linear_combination -b θ t.1.1 t.1.2.1 * k₂ x t.1.1 v * rigidRectangleSign (D.curve l)
        (D.curve o) (D.curve i) (D.curve j) (turnedFamily (turnedFamily Jr)) (o₂ x t.1.1 θ' v)
        (turnPair (turnPair t.1.2.2.2.1)) * ((ε₁ x v * ε₁ x v) * h₂ + h₁)
    · refine ((hse t u hu).2 h).congr hemb ?_
      simp only [configurationSign, cornerValue, absorbedValue_second hne, secondValue, one_mul]
      rw [if_neg (not_lt.2 h)]
      linear_combination -b θ t.1.1 t.1.2.1 * k₂' x t.1.1 v * rigidRectangleSign (D.curve j)
        (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr) (o₁ x t.1.1 θ' v)
        (turnPair t.1.2.2.2.1) * h₁
  · have hne : t.1.1 ≠ θ' := (ne_of_disc (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.pair l o hlo.ne).crosses t.1.2.1).symm
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine ((hth t u hu).1 h).congr hemb ?_
      simp only [configurationSign, cornerValue, absorbedValue_third hne, thirdValue, one_mul]
      rw [if_pos h]
      linear_combination -c θ' t.1.1 t.1.2.1 * k₃ x t.1.1 v * rigidRectangleSign (D.curve l)
        (D.curve o) (D.curve i) (D.curve j) (turnedFamily (turnedFamily Jr)) (o₂ x θ t.1.1 v)
        (turnPair (turnPair t.1.2.2.2.1)) * ((ε₁ x v * ε₁ x v) * h₂ + h₁)
    · refine ((hth t u hu).2 h).congr hemb ?_
      simp only [configurationSign, cornerValue, absorbedValue_third hne, thirdValue, one_mul]
      rw [if_neg (not_lt.2 h)]
      linear_combination -c θ' t.1.1 t.1.2.1 * k₃' x t.1.1 v * rigidRectangleSign (D.curve o)
        (D.curve i) (D.curve j) (D.curve l) (turnedFamily (turnedFamily (turnedFamily Jr)))
        (o₃ x θ t.1.1 v) (turnPair (turnPair (turnPair t.1.2.2.2.1))) *
          ((ε₂ x v * ε₂ x v) * (ε₁ x v * ε₁ x v) * h₃ + (ε₁ x v * ε₁ x v) * h₂ + h₁)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · refine ((hla t u hu).1 h).congr hemb ?_
      simp only [configurationSign, cornerValue, absorbedValue_top, topValue]
      rw [if_pos h]
    · refine ((hla t u hu).2 h).congr hemb ?_
      simp only [configurationSign, cornerValue, absorbedValue_top, topValue]
      rw [if_neg (not_lt.2 h), ← hrigid t.1.1 t.1.2.1 h]
      ring

end FloerTheory.RectangleSigns

end

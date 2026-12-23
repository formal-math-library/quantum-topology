/-
Lemmas only: the class sums of a plumbed family from the directions at its six kinds of ends.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.Proofs.OfPlumbing
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.Proofs.Assembly
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedAssociativity
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedEnds
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# Class sums from the directions at the ends

Let coordinates orient the rectangles of a class of index zero of a regular plumbed family and let
the three turns carry them with signs.  If values of the configurations over the class direct
them, at the pairs of triangles as signs of the bijective slices and at the discs in the frames
where their vertex is at an infinite end, then the values add up to zero (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16, with
signs).

## Main results

* `FloerTheory.RectangleSigns.finsum_rectangleGlue_eq_zero_of_directions`: the sum over a class.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles
open scoped Manifold ContDiff Topology ENNReal Real
open Duality (halfTurn)

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {J : Fin N → Fin N → D.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hpath : ∀ a b (h : a < b), Δ.IsRegularPath 4 a b h.ne (J a b))
  {i j l o : Fin N} (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
  (hK₁ : Δ.IsRegularFamily 4 J i j l K₁) (hK₂ : Δ.IsRegularFamily 4 J i l o K₂)
  (hK₃ : Δ.IsRegularFamily 4 J j l o K₃) (hK₄ : Δ.IsRegularFamily 4 J i j o K₄)
  {P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o}, D.RectClass x y z v → Prop} (hkept : IsKeptByPieces J P)
  {ς : ℝ → ℝ} {T a b : ℝ} {Jr : RectangleFields D.Surface D.d}
  (hPl : IsPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ P ς T a b Jr)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} (hemb : IsEmbedding e)
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
  {k : D.RectClass x y z v} (hkP : P k)
  (hends : D.HasEndsOver hemb (D.indexSelection i j l o) J Jr K₁ K₂ K₃ K₄ k)

include hJ hpath hij hjl hlo hK₁ hK₂ hK₃ hK₄ hkept hPl hkP hends

/-- **The values over a class add up to zero** if they direct the six kinds of ends. -/
theorem finsum_rectangleGlue_eq_zero_of_directions
    [Finite {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k}]
    {C : Set (Set ↥(rectangleModuli Jr k) × (↥(rectangleModuli Jr k) → ℝ))}
    (hC : GLUB.IsOrientingFamily C)
    {C₁ : Set (Set ↥(rectangleModuli (turnedFamily Jr) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily Jr) (turnClass k)) → ℝ))} {ε₁ : ℤ}
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    {C₂ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k))) ×
      (↥(rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k))) → ℝ))}
    {ε₂ : ℤ}
    (hC₂ : CarriesCoordinates (turnHomeomorph (turnClass k)) C₁ C₂ ε₂) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {C₃ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
      (turnClass (turnClass (turnClass k)))) × (↥(rectangleModuli (turnedFamily (turnedFamily
      (turnedFamily Jr))) (turnClass (turnClass (turnClass k)))) → ℝ))}
    {ε₃ : ℤ}
    (hC₃ : CarriesCoordinates (turnHomeomorph (turnClass (turnClass k))) C₂ C₃ ε₃)
    (hε₃ : ε₃ = 1 ∨ ε₃ = -1) {sgn sgn₁ : RectangleSignFunction D.Surface D.d}
    (hgrow : IsHeightDirected (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      (rectangleModuli Jr k) C sgn)
    (hgrow₁ : IsHeightDirected (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
      (rectangleModuli (turnedFamily Jr) (turnClass k)) C₁ sgn₁)
    {σ : Weighted.RectangleConfigurations (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr x y z v → ℤ}
    (hσ : ∀ t, Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k →
      σ t = 1 ∨ σ t = -1)
    (hupper : ∀ t : UpperEnds D (D.indexSelection i j l o) k K₁ K₂,
      ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
        {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R : ℝ}
        {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)},
      IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 t.1.1.1 z.1 v.1 K₁ K₂
        t.1.2.1.2.1 t.1.2.2.2.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q →
      IsPlumbable R puncturedTriangle puncturedTriangle K₁ K₂ (J i l) →
      HasNeckSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr (rectangleModuli Jr k) sgn
        Φ₁ Φ₂ Ψ₁ Ψ₂ (fun S => rectangleFamily S K₁ K₂) (ρ / 2) Q
        (σ (.inl (.inl (.inl (.inl (.inl t.1)))))))
    (hlower : ∀ t : LowerEnds D (D.indexSelection i j l o) k K₃ K₄,
      ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
        {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R R₀ B : ℝ}
        {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)},
      IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) y.1 z.1 t.1.1.1 v.1 x.1 K₃
        (rotateFamily (rotateFamily K₄)) t.1.2.1.2.1 (turnedUpperTriangle t.1.2.2.2.1) Φ₁ Φ₂ Ψ₁ Ψ₂
        V₁ V₂ W₁ W₂ ρ R Q →
      R + 1 ≤ R₀ → HasNeckCoefficients Q Φ₁ Φ₂ (fun S ζ => turnedFamily Jr (2 * S, ζ)) R₀ B →
      HasNeckSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
        (rectangleModuli (turnedFamily Jr) (turnClass k)) sgn₁ Φ₁ Φ₂ Ψ₁ Ψ₂
        (fun S ζ => turnedFamily Jr (2 * S, ζ)) (ρ / 2) Q
        (ε₁ * σ (.inl (.inl (.inl (.inl (.inr t.1)))))))
    (hfirst : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      ∀ t : FirstEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
        (1 / 5 < t.1.2.2.2.1.1 → IsDirectedVertex true t.1.1.1 y.1 z.1 v.1 x.1 t.1.2.2.2.1 u Jr
          (J i j) 4 C (σ (.inl (.inl (.inl (.inr t.1)))))) ∧
        (t.1.2.2.2.1.1 ≤ 1 / 5 → IsDirectedVertex false y.1 z.1 v.1 t.1.1.1 x.1
          (turnPair t.1.2.2.2.1) (halfTurn u) (turnedFamily Jr)
          (turnedPaths ![J i j, J j l, J l o, J i o] 3) 4 C₁
          (ε₁ * σ (.inl (.inl (.inl (.inr t.1)))))))
    (hsecond : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      ∀ t : SecondEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
        (1 / 5 < t.1.2.2.2.1.1 → IsDirectedVertex false z.1 v.1 x.1 t.1.1.1 y.1
          (turnPair (turnPair t.1.2.2.2.1)) (halfTurn u) (turnedFamily (turnedFamily Jr))
          (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o]) 3) 4 C₂
          (ε₂ * (ε₁ * σ (.inl (.inl (.inr t.1)))))) ∧
        (t.1.2.2.2.1.1 ≤ 1 / 5 → IsDirectedVertex true t.1.1.1 z.1 v.1 x.1 y.1
          (turnPair t.1.2.2.2.1) u (turnedFamily Jr)
          (turnedPaths ![J i j, J j l, J l o, J i o] 0) 4 C₁
          (ε₁ * σ (.inl (.inl (.inr t.1))))))
    (hthird : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      ∀ t : ThirdEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
        (1 / 5 < t.1.2.2.2.1.1 → IsDirectedVertex true t.1.1.1 v.1 x.1 y.1 z.1
          (turnPair (turnPair t.1.2.2.2.1)) u (turnedFamily (turnedFamily Jr))
          (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o]) 0) 4 C₂
          (ε₂ * (ε₁ * σ (.inl (.inr t.1))))) ∧
        (t.1.2.2.2.1.1 ≤ 1 / 5 → IsDirectedVertex false v.1 x.1 y.1 t.1.1.1 z.1
          (turnPair (turnPair (turnPair t.1.2.2.2.1))) (halfTurn u)
          (turnedFamily (turnedFamily (turnedFamily Jr)))
          (turnedPaths (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o])) 3) 4 C₃
          (ε₃ * (ε₂ * (ε₁ * σ (.inl (.inr t.1)))))))
    (hlast : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      ∀ t : LastEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.2.2.1,
        (1 / 5 < t.1.2.1.2.1.1 → IsDirectedVertex false x.1 y.1 z.1 t.1.1.1 v.1 t.1.2.1.2.1 u Jr
          (J i o) 4 C (σ (.inr t.1))) ∧
        (t.1.2.1.2.1.1 ≤ 1 / 5 → IsDirectedVertex true t.1.1.1 x.1 y.1 z.1 v.1
          (turnPair (turnPair (turnPair t.1.2.1.2.1))) (halfTurn u)
          (turnedFamily (turnedFamily (turnedFamily Jr)))
          (turnedPaths (turnedPaths (turnedPaths ![J i j, J j l, J l o, J i o])) 0) 4 C₃
          (ε₃ * (ε₂ * (ε₁ * σ (.inr t.1))))))
    (R : Type*) [CommRing R] :
    ∑ᶠ t : {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k},
      (σ t.1 : R) = 0 := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hdisc : ∀ c d (hcd : c < d) (r s : D.Generator c d) (φ : D.DiscClass r s),
      IsMaslovIndex (range ∘ D.curve c) (range ∘ D.curve d) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J c d) (torus (range ∘ D.curve c))
        (torus (range ∘ D.curve d)) r.1 s.1 φ,
      TR.IsRegularDisc 4 (J c d) (torus (range ∘ D.curve c)) (torus (range ∘ D.curve d)) r.1 s.1
        u := fun c d hcd r s φ hφ u hu => by
    obtain ⟨-, hW, -, hhol⟩ := id hu
    exact (hpath c d hcd).regular (hpath c d hcd).path r s u ⟨hW, hhol⟩
      (D.exists_ne_of_index_one hcd.ne hφ hu)
  refine finsum_rectangleGlue_fibre_eq_zero (he := hemb) hij hjl hlo hends hC (fun t => ?_)
    (fun t => ?_) (fun t u hu => ?_) (fun t u hu => ?_) (fun t u hu => ?_) (fun t u hu => ?_) R
  · exact isSignedEnd_upperEnds hJ hij hjl hlo hPl hemb hK₁ hK₂ t (hσ _ t.2) hgrow (hupper t)
  · have key := isSignedEnd_lowerEnds hJ hij hjl hlo hPl hemb hK₃ hK₄ t
      (τ := ε₁ * σ (.inl (.inl (.inl (.inl (.inr t.1))))))
      (Int.isUnit_iff.1 ((Int.isUnit_iff.2 hε₁).mul (Int.isUnit_iff.2 (hσ _ t.2)))) hC₁ hε₁
      hgrow₁ (hlower t)
    rwa [← mul_assoc, show ε₁ * ε₁ = 1 by rcases hε₁ with rfl | rfl <;> rfl, one_mul] at key
  all_goals obtain ⟨hlow, hhigh⟩ := by first
    | exact hfirst t u hu | exact hsecond t u hu | exact hthird t u hu | exact hlast t u hu
  · have hτ := hσ (.inl (.inl (.inl (.inr t.1)))) t.2
    obtain ⟨⟨x', ⟨⟨φ, hφ⟩, O, hO⟩, ⟨⟨R', hR⟩, q, hq⟩⟩, hs⟩ := t
    obtain ⟨-, hum⟩ := GLUB.eq_setOf_isTranslate hO hu
    have hb := hkept.first _ hum (hs.symm ▸ hkP)
    exact isSignedEnd_first Δ hemb hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved (by norm_num)
      (by norm_num) hil.ne hjo.ne (hPl.frames _ _ _ _ R' hb hR q hq) hR hq hφ hum
      (hdisc i j hij _ _ φ hφ u hum) hs.symm hτ hends.chart hC₁ hε₁ hlow hhigh
  · have hτ := hσ (.inl (.inl (.inr t.1))) t.2
    obtain ⟨⟨y', ⟨⟨φ, hφ⟩, O, hO⟩, ⟨⟨R', hR⟩, q, hq⟩⟩, hs⟩ := t
    obtain ⟨-, hum⟩ := GLUB.eq_setOf_isTranslate hO hu
    have hb := hkept.second _ hum (hs.symm ▸ hkP)
    exact isSignedEnd_second Δ hemb hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved (by norm_num)
      (by norm_num) hil.ne hjo.ne (hPl.frames _ _ _ _ R' hb hR q hq) hR hq hφ hum
      (hdisc j l hjl _ _ φ hφ u hum) hs.symm hτ hends.chart hC₁ hε₁ hC₂ hε₂ hlow hhigh
  · have hτ := hσ (.inl (.inr t.1)) t.2
    obtain ⟨⟨z', ⟨⟨φ, hφ⟩, O, hO⟩, ⟨⟨R', hR⟩, q, hq⟩⟩, hs⟩ := t
    obtain ⟨-, hum⟩ := GLUB.eq_setOf_isTranslate hO hu
    have hb := hkept.third _ hum (hs.symm ▸ hkP)
    exact isSignedEnd_third Δ hemb hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved (by norm_num)
      (by norm_num) hil.ne hjo.ne (hPl.frames _ _ _ _ R' hb hR q hq) hR hq hφ hum
      (hdisc l o hlo _ _ φ hφ u hum) hs.symm hτ hends.chart hC₁ hε₁ hC₂ hε₂ hC₃ hε₃ hlow
      hhigh
  · have hτ := hσ (.inr t.1) t.2
    obtain ⟨⟨v', ⟨⟨R', hR⟩, q, hq⟩, ⟨⟨φ, hφ⟩, O, hO⟩⟩, hs⟩ := t
    obtain ⟨-, hum⟩ := GLUB.eq_setOf_isTranslate hO hu
    have hb := hkept.last _ hum (hs.symm ▸ hkP)
    exact isSignedEnd_last Δ hemb hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved (by norm_num)
      (by norm_num) hil.ne hjo.ne (hPl.frames _ _ _ _ R' hb hR q hq) hR hq hφ hum
      (hdisc i o hio _ _ φ hφ u hum) hs.symm hτ hends.chart hC₁ hε₁ hC₂ hε₂ hC₃ hε₃ hlow
      hhigh

end FloerTheory.RectangleSigns

end

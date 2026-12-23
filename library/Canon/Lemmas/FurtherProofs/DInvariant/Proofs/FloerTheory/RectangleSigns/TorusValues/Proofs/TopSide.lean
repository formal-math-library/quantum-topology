import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.AuxTransfer
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.AuxParities
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.DiscWeights
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.WeightedTops

/-!
# The tops with weights

Let integral values of the discs and triangles of the auxiliary quadruple, read as weighted signs
on the pairs `(1, 2)`, `(2, 3)` and the triangles of the upper families, make a unit quadruple,
let one triangle with a unit be counted at the labels `0`, `1` of the upper tops and units at those
of the auxiliary tops.  Then the labelled counts at the tops are symmetric up to a sign `σ`, so
with `-σ⁻¹` across the meridian as one more weight the tops are cycles with product zero, over
every commutative ring (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, proof of Theorem 9.12, with signs).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.exists_weight_tops_eq_zero`: the three
  vanishings.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerAnalysis.Degeneration (Gen Disc)

open FloerAnalysis.Weighted (Triangle Rectangle triangleExponent)

open FloerTheory.SignedRectangles

open FarFloer.ContactIndependence (TriangleOrientation)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.RectangleSigns

open _root_.FloerTheory _root_.FloerTheory.RectangleSigns

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Λ : Type*} [CommRing Λ] {U : Λ}

variable {Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc)}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {sg : ∀ (a b : Fin 4) (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)),
    Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (J a b) x y → ℤ}
  {s₁ : ∀ (x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1))
    (y : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2))
    (v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)),
    Triangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) K₁ x y v → ℤ}
  {s₂ : ∀ (x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2))
    (y : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3))
    (v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)),
    Triangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) K₂ x y v → ℤ}
  {s₃ : ∀ (x : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2))
    (y : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3))
    (v : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)),
    Triangle (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) K₃ x y v → ℤ}
  {s₄ : ∀ (x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1))
    (y : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3))
    (v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)),
    Triangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 3) K₄ x y v → ℤ}
  {θη : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)}
  {θ : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)}
  {θ' : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3)}
  {θN : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)}
  {θW : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)}
  {𝒥12 𝒥23 𝒥13 : Set (EndomorphismPath 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
    (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
      (F.auxQuadruple hε hε' hε8 hr hS hc).d))}
  {o12 : CoherentOrientation 𝒥12
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1))
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2))}
  {o23 : CoherentOrientation 𝒥23
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2))
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3))}
  {o13 : CoherentOrientation 𝒥13
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1))
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
    (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
      (F.auxQuadruple hε hε' hε8 hr hS hc).d))}
  {G : Set ((F.auxQuadruple hε hε' hε8 hr hS hc).Generator 1 2)}
  {o : TriangleOrientation o12 o23 o13 (J 1 2) (J 2 3) (J 1 3) 𝒦 G} {T : ℝ}

open scoped Classical in
/-- **With one more weight the tops are cycles with product zero.** -/
theorem exists_weight_tops_eq_zero (hε20 : ε < 1 / 20)
    (hfam : IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (J 1 2) (J 2 3) (J 1 3) T K₃)
    (h : ∀ N : ℕ, ∃ (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
        (r : ∀ (x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1))
          (y : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2))
          (z : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3))
          (v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)),
          Rectangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
            (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) Jr x y z v → ℤ)
        (κ : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) → ℤ)
        (κ' : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) →
          Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2) → ℤ)
        (μ : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) → ℤ)
        (κ₂ : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2) → ℤ)
        (κ₃ : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2) → ℤ)
        (κ₄ : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) → ℤ),
      IsUnitQuadruple F hε hε' hε8 hr hS hc U sg s₁ s₂ s₃ s₄ r κ κ' μ κ₂ κ₃ κ₄ θη θ θ' N)
    (hθη : θη.1 = F.auxTopFirst ε) (hθ : θ.1 = F.topFirst ε) (hθ' : θ'.1 = F.topSecond ε)
    (hθN : θN.1 = F.topThird) (hθW : θW.1 = F.auxTopThird ε)
    (hcorner : ∀ k : ℤ, k = 0 ∨ k = 1 →
      ∃ t₀ : Triangle (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
          (F.auxFamilies hε hε' 3) K₃ θ θ' θN,
        IsUnit (s₃ θ θ' θN t₀) ∧ ∀ q n,
          (labelledLevels (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
            (F.auxFamilies hε hε' 3) (F.auxPoints ε) (auxBaseIndex t) s₃ (auxSteps t)
            θ θ' q n).coeff (k, 0) = if q = θN ∧ n = 0 then s₃ θ θ' θN t₀ else 0)
    (hmap : ∀ j : ℤ, j = 0 ∨ j = 1 →
      IsUnit ((labelledLevels (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
        (F.auxFamilies hε hε' 3) (F.auxPoints ε) (auxBaseIndex t) s₄
        (auxSteps t) θη θN θW 0).coeff (0, j)))
    {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (us : ι → Rˣ) (Ps Qs : ι → S)
    (hd₁ : ∀ y (d : Disc (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2) (J 1 2) θ y),
      (sg 1 2 θ y d : R) = multiWeight us
          (fun e => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' 1)
            (range ∘ F.auxFamilies hε hε' 2) (Ps e) d.1.1)
          (fun e => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' 1)
            (range ∘ F.auxFamilies hε hε' 2) (Qs e) d.1.1) *
        (o12.diskSign (x := θ) (y := y) (J 1 2) d.1.1 d.2.1 : R))
    (hd₂ : ∀ y (d : Disc (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) (J 2 3) θ' y),
      (sg 2 3 θ' y d : R) = multiWeight us
          (fun e => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' 2)
            (range ∘ F.auxFamilies hε hε' 3) (Ps e) d.1.1)
          (fun e => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' 2)
            (range ∘ F.auxFamilies hε hε' 3) (Qs e) d.1.1) *
        (o23.diskSign (x := θ') (y := y) (J 2 3) d.1.1 d.2.1 : R))
    (ht : ∀ y (s : Triangle (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
        (F.auxFamilies hε hε' 3) K₃ θ θ' y),
      (s₃ θ θ' y s : R) = multiWeight us (fun e => IsTriangleMultiplicity (Ps e) s.1.1)
          (fun e => IsTriangleMultiplicity (Qs e) s.1.1) *
        (o.triangleSign (x := θ) (y := θ') (v := y) K₃ s.1.1 s.2.1 : R))
    (m : Fin (F.auxQuadruple hε hε' hε8 hr hS hc).k) :
    ∃ v : Rˣ,
      (∀ y n, weightedDiscs (D := F.auxQuadruple hε hε' hε8 hr hS hc) (Option.elim' v us)
        (Option.elim' (RectangleSigns.meridianPoint (S := S) F ε true) Ps)
        (Option.elim' (RectangleSigns.meridianPoint (S := S) F ε false) Qs) o12 (J 1 2)
        ((F.auxQuadruple hε hε' hε8 hr hS hc).w m) θ y n = 0) ∧
      (∀ y n, weightedDiscs (D := F.auxQuadruple hε hε' hε8 hr hS hc) (Option.elim' v us)
        (Option.elim' (RectangleSigns.meridianPoint (S := S) F ε true) Ps)
        (Option.elim' (RectangleSigns.meridianPoint (S := S) F ε false) Qs) o23 (J 2 3)
        ((F.auxQuadruple hε hε' hε8 hr hS hc).w m) θ' y n = 0) ∧
      ∀ y n, weightedTriangles (D := F.auxQuadruple hε hε' hε8 hr hS hc) (Option.elim' v us)
        (Option.elim' (RectangleSigns.meridianPoint (S := S) F ε true) Ps)
        (Option.elim' (RectangleSigns.meridianPoint (S := S) F ε false) Qs) o K₃
        ((F.auxQuadruple hε hε' hε8 hr hS hc).w m) θ θ' y n = 0 := by
  let φ := Int.castRingHom R
  have hε4 : ε < 1 / 4 := by linarith
  have hw : F.auxPoints ε (auxBaseIndex t) = (F.auxQuadruple hε hε' hε8 hr hS hc).w m :=
    (F.auxPoints_base ε 0 1).1
  have hmeet : ∀ {a b : Fin 4}, a < b →
      F.squeezedTorus ε (auxMeetCoord a b) ∈ F.auxMeets hε hε' a b := fun hab =>
    (F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inl rfl)
  obtain ⟨t₀, hu₀, h₀⟩ := hcorner 0 (Or.inl rfl)
  obtain ⟨t₁, hu₁, h₁⟩ := hcorner 1 (Or.inr rfl)
  let σ : ℤˣ := hu₁.unit * hu₀.unit
  have hsq : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
  have hbase : ∀ q, (labelledLevels (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) (F.auxPoints ε) (auxBaseIndex t) s₃
      (auxSteps t) θ θ' q 0).coeff (0, 0) = if q = θN then (hu₀.unit : ℤ) else 0 := fun q => by
    rw [h₀, IsUnit.unit_spec]
    simp
  have hmap' : ∀ j : ℤ, j = 0 ∨ j = 0 + 1 → IsUnit ((labelledLevels (F.auxFamilies hε hε' 0)
      (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)
      (F.auxPoints ε) (auxBaseIndex t) s₄ (auxSteps t) θη θN θW 0).coeff (0, j)) :=
    fun j hj => hmap j (by simpa using hj)
  obtain ⟨_, _, _, _, _, _, _, _, h0⟩ := h 0
  have hcast : ∀ q n e, (labelledLevels (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) (F.auxPoints ε) (auxBaseIndex t)
      (fun x y v d => φ (s₃ x y v d)) (auxSteps t) θ θ' q n).coeff e =
      φ ((labelledLevels (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3)
        (F.auxPoints ε) (auxBaseIndex t) s₃ (auxSteps t)
        θ θ' q n).coeff e) := fun q n e => coeff_labelledLevels_map φ h0.levels₃ _ _ _ _ _ _ _
  let σR : Rˣ := Units.map φ.toMonoidHom σ
  have hσ : σR * σR = 1 := by rw [← map_mul, hsq, map_one]
  have hrefl : ∀ k y n, (labelledLevels (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) (F.auxPoints ε) (auxBaseIndex t)
      (fun x y v d => φ (s₃ x y v d)) (auxSteps t) θ θ' y n).coeff (0 + (1 - k), 0) =
      σR * (labelledLevels (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
        (F.auxFamilies hε hε' 3) (F.auxPoints ε) (auxBaseIndex t)
        (fun x y v d => φ (s₃ x y v d)) (auxSteps t) θ θ' y n).coeff (0 + k, 0) := fun k y n => by
    obtain ⟨Jr, r, κ, κ', μ, κ₂, κ₃, κ₄, hN⟩ := h n.toNat
    exact (hN.isSignedQuadruple hε20 hθη hθ hθ' hθN hθW hbase hmap' φ).reflect hε20
      (hasParities_auxParity F hε hε' hε20 hr hθη hθ hθ' J
        K₁ K₂ K₃ K₄) hθη hθ hθ' hθN hθW (k₀ := 0) (l₀ := 0)
      (σ₀ := Units.map φ.toMonoidHom hu₀.unit) (s := (σR : R))
      (by rw [← Units.val_mul, hσ, Units.val_one])
      (fun q n => by
        rw [hcast, h₀]
        split_ifs <;> simp [φ])
      (fun q n => by
        rw [hcast, hcast, zero_add, h₀, h₁]
        split_ifs
        · have e : σ * hu₀.unit = hu₁.unit := by rw [mul_assoc, hsq, mul_one]
          change φ (s₃ θ θ' θN t₁) = φ (σ : ℤ) * φ (s₃ θ θ' θN t₀)
          rw [← map_mul, ← hu₁.unit_spec, ← hu₀.unit_spec, ← Units.val_mul, e]
        · simp)
      (fun j hj => by
        rw [coeff_labelledLevels_map φ hN.levels₄]
        exact (hmap' j hj).map φ) k y (Int.self_le_toNat n)
  refine ⟨-σR⁻¹, fun y n => ?_, fun y n => ?_, fun y n => ?_⟩
  · refine weightedDiscs_upper_eq_zero _ us Ps Qs (a := 1) (b := 2) (by decide) (by decide)
      o12 (J 1 2) _ θ y n ?_
    have hz := (h0.tree 1 2 (by decide) rfl).levelCount_eq_zero (hmeet (by decide)) (top := θ)
      (hθ.trans (F.topFirst_eq_auxTuple ε)) y n
    have := (h0.levels 1 2 (by decide) θ y).finite n
    have hz' := congrArg φ hz
    rw [map_levelCount, map_zero] at hz'
    simp only [weightedDiscs, DiscLevels.weightCount]
    simp only [SignedRectangles.levelCount, φ, eq_intCast] at hz'
    rw [hw] at hz'
    refine Eq.trans ?_ hz'
    exact finsum_congr fun d => (hd₁ y d.1).symm
  · refine weightedDiscs_upper_eq_zero _ us Ps Qs (a := 2) (b := 3) (by decide) (by decide)
      o23 (J 2 3) _ θ' y n ?_
    have hz := (h0.tree 2 3 (by decide) rfl).levelCount_eq_zero (hmeet (by decide)) (top := θ')
      (hθ'.trans (F.topSecond_eq_auxTuple ε)) y n
    have := (h0.levels 2 3 (by decide) θ' y).finite n
    have hz' := congrArg φ hz
    rw [map_levelCount, map_zero] at hz'
    simp only [weightedDiscs, DiscLevels.weightCount]
    simp only [SignedRectangles.levelCount, φ, eq_intCast] at hz'
    rw [hw] at hz'
    refine Eq.trans ?_ hz'
    exact finsum_congr fun d => (hd₂ y d.1).symm
  · refine weightedTriangles_eq_zero_of_reflect Δ o hfam σR hσ us Ps Qs θ θ' y m n
      (hw ▸ (h0.levels₃ θ θ' y).finite n) fun k => ?_
    have hk := hrefl k y n
    rw [zero_add, zero_add] at hk
    simp only [labelledLevels, hw] at hk
    simp only [φ, eq_intCast, ht y] at hk
    exact hk

end FurtherProofs.DInvariant.FloerTheory.RectangleSigns

end

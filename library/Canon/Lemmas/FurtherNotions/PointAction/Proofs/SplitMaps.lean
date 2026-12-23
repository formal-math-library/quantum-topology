/-
Weighted rings round the strands of all banded points as a sum of composites of linear maps.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitStrands
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughStrands

/-!
# Weighted rings factor through the surface without points

A tangle of the cylinder over a surface which runs through between banded points acts by a linear
map.  For the straight strands of all points with weighted rings round them, and a framed link
beside them, the sum of these maps is a sum of composites: strands of the points are joined among
each other, the link acts on the surface without points, and new strands begin.

## Main results

* `FurtherNotions.PointAction.exists_splitMaps`
-/

noncomputable section

open BordismB hiding cylinder
open Function Metric Set
open Canon (PlanarMatching)
open Canon.PlanarMatching (rowMap)
open Canon.Skein.Encircling (rootPoly)
open Canon.TL (gramMatrix)
open Skein (FramedLink)
open GilmerMasbaum
open WRT (BandedPoints PointFilling)
open WRT.PointStateSpace (cylinderBox)
open FurtherNotions.QuantumAction (cylinder squeeze)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- **Weighted rings factor through the surface without points.**  This is `exists_splitStrands`
for the linear maps of tangles that run through. -/
theorem exists_splitMaps (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
    {q : Polynomial ℂ} (hq : ∀ i, rootPoly A (P.colour i) ∣ q)
    (hdet : ∀ i, IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (P.colour i)).det)
    {r : ℝ} (hr : 0 < r) {T : ℕ → Finset ℝ} (hTc : ∀ j ≤ q.natDegree, (T j).card = j)
    (hT : ∀ j ≤ q.natDegree, (T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
    (hT1 : ∀ j ≤ q.natDegree, ∀ t ∈ T j, |t| + r ≤ 1) :
    ∃ (low up : (∀ i, PlanarMatching 0 (P.colour i)) → Set (cylinder S).toBordismB.carrier)
      (hlow : ∀ m, IsThrough P (BandedPoints.empty S) (cylinder S).toBordismB (low m))
      (hup : ∀ m, IsThrough (BandedPoints.empty S) P (cylinder S).toBordismB (up m)),
      (∀ m i (k k' : Fin (P.colour i)), (k : ℕ) + 1 = k' → rowMap (m i) k = k' →
        ∃ a ∈ Ioo (0 : ℝ) 1, IsConnected (up m ∩ cylinderBox P i k k' a) ∧
          ∃ O, IsOpen O ∧ up m ∩ O = up m ∩ cylinderBox P i k k' a) ∧
      ∀ (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)),
        (∀ y ∈ K, |y.2| ≤ 1 ∧ ∀ i, y.1 ∉ E i '' closedBall 0 13) →
        ∀ (hK : IsThrough (BandedPoints.empty S) (BandedPoints.empty S) (cylinder S).toBordismB
            (squeeze S.surface '' K))
          {X : (Fin P.count → ℕ) → Set (cylinder S).toBordismB.carrier}
          (hX : ∀ k, IsThrough P P (cylinder S).toBordismB (X k)),
          (∀ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
            X k = squeeze S.surface '' ((K : Set _) ∪
              ⋃ i, ((E i ∘ ellipse) '' sphere 0 1) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) ∪
                P.strands) →
          ∑ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
            (∏ i, q.coeff (k i)) • throughMap hp hA (hX k) =
          ∑ m, ∑ m', (∏ i, q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) *
            (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (P.colour i))⁻¹ (m i) (m' i)) •
              throughMap hp hA (hup m) ∘ₗ throughMap hp hA hK ∘ₗ throughMap hp hA (hlow m') := by
  obtain ⟨low, up, hlow, hup, hturn, h⟩ :=
    exists_splitStrands hp hA hEs hEi hEo hEd hE hq hdet hr hTc hT hT1
  have hlow' := fun m => (isThrough_empty_right (M := (cylinder S).toBordismB)).2 (hlow m)
  have hup' := fun m => (isThrough_empty_left (M := (cylinder S).toBordismB)).2 (hup m)
  refine ⟨low, up, hlow', hup', hturn, fun K hKE hK X hX hXk => raw_hom_ext fun F => ?_⟩
  obtain ⟨Z, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 (cylinder S)
  obtain ⟨X₁, X₂, i₁, i₂, k₁, k₂, l₁, l₂, h1, h2, h3, hsum⟩ := h hj
  have hF₁ := fun m => (hlow' m).isTangle h1
  have hF₂ := fun m => hK.isTangle (F := ⟨F.1, X₁, _, hF₁ m⟩) h2
  have hG := fun m m' => (hup' m).isTangle (F := ⟨F.1, X₂, _, hF₂ m'⟩) h3
  have e₁ := fun m => throughMap_rawMk hp hA (hlow' m) (F := F) (hF₁ m) h1 rfl
  have e₂ := fun m => throughMap_rawMk hp hA hK (F := ⟨F.1, X₁, _, hF₁ m⟩) (hF₂ m) h2 rfl
  have e₃ := fun m m' => throughMap_rawMk hp hA (hup' m) (F := ⟨F.1, X₂, _, hF₂ m'⟩) (hG m m') h3
    rfl
  have hl := fun k => throughMap_rawMk hp hA (hX k) (F := F) ((hX k).isTangle hj) hj rfl
  have hr := fun m m' => (congrArg (throughMap hp hA (hup' m))
    ((congrArg (throughMap hp hA hK) (e₁ m')).trans (e₂ m'))).trans (e₃ m m')
  have key := hsum K hKE (fun k => (hX k).isTangle hj)
    (fun k hk => congrArg (fun Y => j₁ '' F.2.2.1 ∪ j₂ '' Y) (hXk k hk)) hG fun _ _ => rfl
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine (Finset.sum_congr rfl fun k _ => congrArg _ (hl k)).trans (Eq.trans ?_
    (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => congrArg _ (hr m m').symm))
  simp only [← Fintype.sum_prod_type'] at key ⊢
  exact sum_smul_rawMk_eq hp hA key

end FurtherNotions.PointAction

end

/-
The maps of lollipops round a hole in a cut cylinder.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingValue
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle

/-!
# Lollipops round the hole of a cut cylinder

The cylinder over a surface is cut into two parts.  A lollipop of the first part followed by
lollipops with meridians of the second one gives flat tangles of the cylinder, as soon as the links
which they make in closed 3-manifolds consist of both lollipops round one hole in suitable
coordinates.

## Main results

* `FurtherTheorems.GraphLikeBasis.sum_throughMap_door_eq`
-/

noncomputable section

open BordismB Function Set Module CategoryTheory
open Canon (PlanarMatching)
open Canon.BHMVPlanar
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.Encircling (rootPoly)
open Canon.Skein.LineKink (Space)
open FurtherNotions.PointAction
open WRT (BandedPoints IsSwept PointFilling)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S T : ExtendedSurface} {P Q : BandedPoints S} {p : ℕ} {A : ℂˣ} {δ : ℂ}
  {D : ExtendedBordismB S T} {C : ExtendedBordismB T S} {Z : ExtendedBordismB S S}
  {i₁ : D.toBordismB.carrier → Z.toBordismB.carrier}
  {i₂ : C.toBordismB.carrier → Z.toBordismB.carrier}

/-- **Two lollipops round a hole.**  The lower lollipops `TD j` have the matchings `M j`, and `r`
chooses one for each matching. -/
theorem sum_throughMap_door_eq (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0) (hDC : D.IsGluing C Z i₁ i₂)
    {a b : Fin 1 → ℕ} (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (a j) (b j))
    {q : Polynomial ℂ} (hq : rootPoly A (a 0 + b 0) ∣ q)
    (hdet : IsUnit (Canon.TL.gramMatrix δ (a 0 + b 0)).det)
    {m n : ℕ} {x : Fin m → ℝ} {x' : Fin n → ℝ} (hx : ∀ r, |x r - 3| < 2)
    (hx' : ∀ r, |x' r - 3| < 2) (hxi : Function.Injective x) (hxi' : Function.Injective x')
    (cR : PlanarMatching (petalSize b) n → ℂ) {ι : Type*} {M : ι → PlanarMatching m (petalSize a)}
    {r : PlanarMatching m (petalSize a) → ι} (hr : ∀ R, M (r R) = R)
    {T₁ : ι → Set (ℝ × ℝ)} {T₂ : PlanarMatching (petalSize b) n → Set (ℝ × ℝ)}
    {k₁ : ι → ℕ} {k₂ : PlanarMatching (petalSize b) n → ℕ}
    (hT₁ : ∀ j, IsPlanarTangle x (petalRow a) (-2) (-(4 / 5)) (T₁ j) (M j) (k₁ j))
    (hT₁' : ∀ j, ∀ w ∈ T₁ j, |w.1 - 3| < 2)
    (hT₂ : ∀ R, IsPlanarTangle (petalRow b) x' (netHeight 1 + 4 / 5) 9 (T₂ R) R (k₂ R))
    (hT₂' : ∀ R, ∀ w ∈ T₂ R, |w.1 - 3| < 2)
    {τ : ℕ → Finset ℝ} (hτ : ∀ i ≤ q.natDegree, (τ i).card = i ∧ ∀ t ∈ τ i, |t| < 3 / 4)
    {W : PlanarMatching m n → Set (ℝ × ℝ)} {k : PlanarMatching m n → ℕ}
    (hW : ∀ v, IsPlanarTangle (stripRow x) (stripRow x') (-1) 1 (W v) v (k v))
    (hW' : ∀ v, ∀ z ∈ W v, |z.1| < 1)
    {TD : ι → Set D.toBordismB.carrier}
    {TC : PlanarMatching (petalSize b) n → ℕ → Set C.toBordismB.carrier}
    {V : PlanarMatching m n → Set Z.toBordismB.carrier}
    (hTD : ∀ j, IsThrough P (BandedPoints.empty T) D.toBordismB (TD j))
    (hTC : ∀ R i, IsThrough (BandedPoints.empty T) Q C.toBordismB (TC R i))
    (hV : ∀ v, IsThrough P Q Z.toBordismB (V v))
    (hlink : ∀ (F : PointFilling P) (t : PointFilling.Test Q) (WZ : ExtendedBordismB F.1.1 S)
      (j₁ j₂) (X : ExtendedBordismB F.1.1 t.1.1) (g₁ g₂), F.2.1.IsGluing Z WZ j₁ j₂ →
      WZ.IsGluing t.2.1 X g₁ g₂ →
      ∃ (Φ : Space → X.toBordismB.toOther.carrier)
        (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
        (L : ι → PlanarMatching (petalSize b) n → ℕ →
          Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier)
        (L' : PlanarMatching m n →
          Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
        IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation Φ ∧
        Disjoint (Bundle.TotalSpace.proj '' O) (range Φ) ∧
        (∀ j R, ∀ i ≤ q.natDegree, (L j R i).support =
          O ∪ sectorLinkSet (Canon.collarModel 2) Φ B x x' (T₁ j) (T₂ R) (τ i)) ∧
        (∀ v, (L' v).support = O ∪ flatLinkSet (Canon.collarModel 2) Φ x x' (W v)) ∧
        (∀ j R, ∀ i ≤ q.natDegree, IsSwept X (L j R i)
          (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD j ∪ i₂ '' TC R i)) ∪ g₂ '' t.2.2.1)) ∧
        ∀ v, IsSwept X (L' v) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' V v) ∪ g₂ '' t.2.2.1))
    (j : ι) {cV : PlanarMatching m n → ℂ}
    (hTL : δ ^ k₁ j • Canon.TL.diagram δ (M j) ≫ Canon.TL.petalBand δ a b ≫
      ∑ R, cR R • Canon.TL.diagram δ R = ∑ v, cV v • Canon.TL.diagram δ v) :
    (∑ R, ∑ i ∈ Finset.range (q.natDegree + 1), (cR R * (δ ^ k₂ R)⁻¹ * q.coeff i) •
        throughMap hp hA (hTC R i)) ∘ₗ throughMap hp hA (hTD j) =
      q.eval δ • ∑ v, (cV v * (δ ^ k v)⁻¹) • throughMap hp hA (hV v) := by
  classical
  refine raw_hom_ext fun F => ?_
  obtain ⟨WZ, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 Z
  have hU := fun R i => (hTD j).union hDC.1 (hTC R i)
  have hmk := fun R i => throughMap_rawMk hp hA (hU R i) ((hU R i).isTangle hj) hj rfl
  have hmk' := fun v => throughMap_rawMk hp hA (hV v) ((hV v).isTangle hj) hj rfl
  have hcomp := fun R i => LinearMap.congr_fun
    (throughMap_comp hp hA hDC (hTD j) (hTC R i) (hU R i) rfl) (rawMk p A F)
  simp only [LinearMap.comp_apply] at hcomp
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, ← hcomp, hmk, hmk',
    Finset.smul_sum, smul_smul]
  have key := sum_smul_rawMk_eq hp hA
    (s := (Finset.univ : Finset (PlanarMatching (petalSize b) n)) ×ˢ Finset.range (q.natDegree + 1))
    (s' := (Finset.univ : Finset (PlanarMatching m n)))
    (a := fun z => cR z.1 * (δ ^ k₂ z.1)⁻¹ * q.coeff z.2)
    (b := fun v => q.eval δ * (cV v * (δ ^ k v)⁻¹))
    (F := fun z => (⟨F.1, WZ, _, (hU z.1 z.2).isTangle hj⟩ : PointFilling Q))
    (G := fun v => (⟨F.1, WZ, _, (hV v).isTangle hj⟩ : PointFilling Q)) fun t => ?_
  · simpa only [Finset.sum_product] using key
  obtain ⟨X, g₁, g₂, hX⟩ := ExtendedBordismB.exists_extendedGluing WZ t.2.1
  obtain ⟨Φ, O, L, L', hΦ, hO, hL, hL', hs, hs'⟩ := hlink F t WZ j₁ j₂ X g₁ g₂ hj hX
  have := F.1.2
  have := t.1.2
  obtain ⟨ev, hev⟩ := WRT.exists_skeinFunctional hp hA X
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
    simp [finrank_prod]
  have hv := fun v => testValue_eq_of_isSwept (t := t) hp hA
    (G := ⟨F.1, WZ, _, (hV v).isTangle hj⟩) hX hev (hs' v)
  have hv' := fun R i hi => testValue_eq_of_isSwept (t := t) hp hA
    (G := ⟨F.1, WZ, _, (hU R i).isTangle hj⟩) hX hev (hs j R i hi)
  -- the lower lollipop `j` in place of the chosen one with its matching
  let r' : PlanarMatching m (petalSize a) → ι := update r (M j) j
  have hr' : ∀ R, M (r' R) = R := fun R => by
    rcases eq_or_ne R (M j) with rfl | h
    · simp [r']
    · simp [r', h, hr]
  have h := congrArg ev (sum_smul_mk_sector_eq hδA hδ hE hΦ B hq hdet hx hx' hxi hxi'
    (Pi.single (M j) (δ ^ k₁ j)) cR (T₁ := fun R => T₁ (r' R)) (k₁ := fun R => k₁ (r' R))
    (fun R => by simpa only [hr'] using hT₁ (r' R)) (fun R => hT₁' _) hT₂ hT₂' hτ hO
    (L := fun R => L (r' R)) (fun R => hL _) Finset.univ cV (fun v _ => hW v) (fun v _ => hW' v)
    (fun v _ => hL' v) ?_)
  · rw [Finset.sum_eq_single (M j) (fun R _ hR => by simp [Pi.single_eq_of_ne hR])
      fun h => (h (Finset.mem_univ _)).elim] at h
    simp only [r', Pi.single_eq_same, update_self, ne_eq, hδ, not_false_eq_true, pow_eq_zero_iff',
      false_and, mul_inv_cancel₀, one_mul, map_sum, map_smul, smul_eq_mul] at h
    rw [Finset.sum_product]
    refine Eq.trans (Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun i hi =>
      congrArg _ (hv' R i (by simpa [Nat.lt_succ_iff] using hi))) (h.trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hv, ← mul_assoc]
  · rw [← hTL, Finset.sum_eq_single (M j) (fun R _ hR => by simp [Pi.single_eq_of_ne hR])
      fun h => (h (Finset.mem_univ _)).elim]
    simp only [Pi.single_eq_same, mul_smul, ← Finset.smul_sum, Preadditive.comp_sum,
      Linear.comp_smul]

end FurtherTheorems.GraphLikeBasis

end

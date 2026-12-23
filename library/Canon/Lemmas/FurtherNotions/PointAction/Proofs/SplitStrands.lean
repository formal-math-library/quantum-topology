/-
Weighted rings round the strands of all banded points split a cylinder into three.
-/
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.CapPictures
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingPoint
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitCylinder
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitRings

/-!
# Weighted rings split the strands of a cylinder

Let `P` be banded points of a surface.  In the cylinder over the surface, glued behind a 3-manifold
with a tangle, rings round the strands of all points are weighted by a polynomial.  They are worth a
sum of three cylinders: the first one joins the strands of the tangle among each other, the last one
begins anew with arcs between strands, and in the middle there is only the link beside the points.

## Main results

* `FurtherNotions.PointAction.sum_testValue_bands_eq`: the rings as vertical bands.
* `FurtherNotions.PointAction.exists_splitStrands`: the three cylinders.
-/

noncomputable section

open BordismB hiding cylinder
open Function Metric Set
open Canon (PlanarMatching)
open Canon.BHMVPlanar (stripRow)
open Canon.PlanarMatching (rowMap)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.Encircling (rootPoly)
open Canon.TL (gramMatrix)
open Skein (FramedLink)
open GilmerMasbaum
open WRT (BandedPoints PointFilling cableRow)
open WRT.PointStateSpace (cylinderBox)
open FurtherNotions.QuantumAction (cylinder squeeze)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

/-- A ring round a banded point is the vertical band over the boundary of the ellipse. -/
theorem ringAt_eq {S : ClosedOrientedManifold 2} {e : EuclideanSpace ℝ (Fin 2) → S.carrier}
    {g : ℝ → ℝ} (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y) {r t : ℝ}
    (ht : |t| + r ≤ 1) :
    ringAt e g (2 / 11 * r) (-(2 / 11 * t)) =
      QuantumAction.squeeze S '' (((e ∘ ellipse) '' sphere 0 1) ×ˢ Icc (t - r) (t + r)) := by
  have ht' := abs_le.1 (show |t| ≤ 1 - r by linarith)
  have hpt : ∀ q : Canon.Skein.LineKink.Space, |q 1| ≤ 1 → ringChart e g q =
      QuantumAction.squeeze S (e (ellipse ⟨4 / 3 * q 0, -(4 / 3 * q 2)⟩), -(11 / 2 * q 1)) := by
    intro q hq
    show QuantumAction.squeeze S (e !₂[(3 + 24 * q 0 - 3) / (3 / 2), 1 / 2 + 2 * q 2 - 1 / 2],
      7 / 2 - g (q 1)) = _
    rw [hgl _ hq]
    congr 2
    · congr 2
      ext k
      fin_cases k <;> simp <;> ring
    · ring
  ext x
  constructor
  · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hq1
    rw [hpt q (abs_le.2 ⟨by linarith [ht'.1, ht'.2], by linarith [ht'.1, ht'.2]⟩)]
    refine mem_image_of_mem _ ⟨⟨_, ?_, rfl⟩, by linarith, by linarith⟩
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    linear_combination 16 / 9 * hq
  · rintro ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
    have hz' := Complex.sq_norm z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.normSq_apply] at hz'
    have hw1 := hw.1
    have hw2 := hw.2
    refine ⟨!₂[3 / 4 * z.re, -(2 / 11 * w), -(3 / 4 * z.im)], ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩, ?_⟩
    · simp
      linarith
    · show -(2 / 11 * r) ≤ -(2 / 11 * w) - -(2 / 11 * t)
      linarith
    · show -(2 / 11 * w) - -(2 / 11 * t) ≤ 2 / 11 * r
      linarith
    · rw [hpt _ (show |-(2 / 11 * w)| ≤ 1 from abs_le.2 ⟨by linarith, by linarith⟩)]
      congr 2
      · simp [ellipse]
        ring_nf
      · simp
        ring

/-- The plane is carried into a disc, with a smaller disc fixed, keeping the orientation. -/
theorem exists_discMap {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ ψ ∧ Injective ψ ∧
      (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) ψ ∧
      (∀ w, ‖ψ w‖ < b) ∧ ∀ w, ‖w‖ ≤ a → ψ w = w := by
  obtain ⟨ψ, σ, hψ, hσ, hb, hσψ, -, hfix, -⟩ :=
    Manifold.exists_radialSqueeze (E := EuclideanSpace ℝ (Fin 2)) ha.le hab
  have hd : ∀ w, Bijective (mfderiv (𝓡 2) (𝓡 2) ψ w) := fun w => by
    have h : HasFDerivAt (σ ∘ ψ) ((fderiv ℝ σ (ψ w)).comp (fderiv ℝ ψ w)) w :=
      ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hb w)))).differentiableAt
        (by simp)).hasFDerivAt.comp w (hψ.differentiable (by simp) w).hasFDerivAt
    rw [show σ ∘ ψ = id from funext hσψ] at h
    have hi : Injective (fderiv ℝ ψ w) := LeftInverse.injective (g := fderiv ℝ σ (ψ w)) fun u =>
      DFunLike.congr_fun (h.unique (hasFDerivAt_id w)) u
    rw [mfderiv_eq_fderiv]
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w).toLinearMap) hi⟩
  refine ⟨ψ, hψ, LeftInverse.injective hσψ, fun w => ?_, hb, hfix⟩
  have h0 : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2) ψ
      0 := (Manifold.Orientation.Preserves.id _ 0).congr_of_eventuallyEq <| by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) ha] with w hw
    exact (hfix w (mem_closedBall_zero_iff.1 hw)).symm
  exact h0.of_isPreconnected isPreconnected_univ
    (fun x _ => hψ.contMDiff.contMDiffAt.of_le (by simp)) (fun x _ => hd x) (mem_univ _)
    (mem_univ w)

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

section Bands

variable (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
  (hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
  (hEo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (E i))
  (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
  (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
  {q : Polynomial ℂ} (hq : ∀ i, rootPoly A (P.colour i) ∣ q)
  (hdet : ∀ i, IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (P.colour i)).det)
  {r : ℝ} (hr : 0 < r) {T : ℕ → Finset ℝ} (hTc : ∀ j ≤ q.natDegree, (T j).card = j)
  (hT : ∀ j ≤ q.natDegree, (T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
  (hT1 : ∀ j ≤ q.natDegree, ∀ t ∈ T j, |t| + r ≤ 1)
include hp hA hEs hEi hEo hEd hE hq hdet hr hTc hT hT1

/-- **Weighted vertical bands round the strands of all points**, beside a framed link of the
thickened surface. -/
theorem sum_testValue_bands_eq {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
    (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
    {C C' : ∀ l, PlanarMatching 0 (P.colour l) → Set (ℝ × ℝ)}
    (hC : ∀ l m m', ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ)
      (a : Fin M → ℝ × ℝ → ℝ × ℝ), (∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) ∧
        IsPlanarTangle (stripRow (cableRow (3 / 2) (P.colour l)))
          (stripRow (cableRow (3 / 2) (P.colour l))) (-1) 1 W (m.reflect.comp m') 0 ∧
        IsFlatPicture (P.colour l) (P.colour l) (stickSet (P.colour l) W) b a ∧
          _root_.Skein.bandSet b ∪ _root_.Skein.arcSet a = C l m ∪ C' l m')
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
    (hK : ∀ y ∈ K, ∀ i, y.1 ∉ E i '' closedBall 0 13) {F : PointFilling P}
    {X : ExtendedBordismB F.1.1 S} {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (cylinder S) X j₁ j₂)
    {R : (Fin P.count → ℕ) → Set X.toBordismB.carrier}
    (hR : ∀ k, P.IsTangle X.toBordismB.outCollar (R k))
    (hRk : ∀ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
      R k = j₁ '' F.2.2.1 ∪ j₂ '' (squeeze S.surface '' ((K : Set _) ∪
        ⋃ i, ((E i ∘ ellipse) '' sphere 0 1) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) ∪ P.strands))
    {G : (∀ i, PlanarMatching 0 (P.colour i)) → (∀ i, PlanarMatching 0 (P.colour i)) →
      Set X.toBordismB.carrier} (hG : ∀ m m', P.IsTangle X.toBordismB.outCollar (G m m'))
    (hGm : ∀ m m', G m m' = j₁ '' F.2.2.1 ∪ j₂ '' (squeeze S.surface '' K ∪
      ⋃ l, pictureChart P θ l '' (C l (m l) ∪ C' l (m' l)))) (t : PointFilling.Test P) :
    ∑ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
        (∏ i, q.coeff (k i)) * PointFilling.testValue p A t ⟨F.1, X, R k, hR k⟩ =
      ∑ m, ∑ m', (∏ i, q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) *
        (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (P.colour i))⁻¹ (m i) (m' i)) *
          PointFilling.testValue p A t ⟨F.1, X, G m m', hG m m'⟩ := by
  classical
  obtain ⟨g, hg, hg', hgl, hgb⟩ := exists_ringHeight
  obtain ⟨ψ, hψ, hψi, hψo, hψb, hψa⟩ :=
    exists_discMap (show (0 : ℝ) < 12 by norm_num) (show (12 : ℝ) < 13 by norm_num)
  -- the remaining link
  obtain ⟨Q, hQ⟩ := exists_isFramedBands (by simp)
    (BordismB.cylinder S.surface).orientation.toOther (K.map (squeeze S.surface))
  rw [FramedLink.coe_map (QuantumAction.contMDiff_squeeze _) (QuantumAction.injective_squeeze _)
    (QuantumAction.preserves_squeeze _)] at hQ
  have hell : ∀ i, ((E i ∘ ψ) ∘ ellipse) '' sphere 0 1 = (E i ∘ ellipse) '' sphere 0 1 :=
    fun i => image_congr fun z hz => congrArg (E i) <| hψa _ <| by
      have h1 := Complex.sq_norm z
      rw [mem_sphere_zero_iff_norm.1 hz, Complex.normSq_apply] at h1
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
      simp only [ellipse, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [mul_self_nonneg z.im]
  refine sum_testValue_rings_eq hp hA hθ hθτ (E := fun i => E i ∘ ψ)
    (fun i => (hEs i).comp hψ.contMDiff) (fun i => (hEi i).comp hψi) (fun i x => ?_)
    (fun i j h => (hEd h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
    (fun i t ht => ?_) hg hg' hgl hgb hq hdet (τ := fun j => (T j).image fun t => -(2 / 11 * t))
    (η := 2 / 11 * r) (by positivity) (fun j hj => ⟨?_, ?_, ?_⟩) hQ ?_
    hC hj hR (fun k hk => ?_) hG hGm t
  · exact (hEo i _).comp (hψo x) ((hEs i).mdifferentiable (by simp) _)
      (hψ.contMDiff.mdifferentiable (n := ∞) (by simp) x)
  · refine (congrArg (E i) (hψa _ ?_)).trans (hE i t ht)
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [ht.1, ht.2]
  · rw [Finset.card_image_of_injective _ fun s t h => by linarith [neg_inj.1 h], hTc j hj]
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    have := hT1 j hj t ht
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 11)]
    linarith
  · intro s hs s' hs' hne
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hs'
    have := hT j hj ht ht' fun h => hne (h ▸ rfl)
    rw [show -(2 / 11 * t) - -(2 / 11 * t') = -(2 / 11 * (t - t')) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 11)]
    linarith
  · rintro _ ⟨y, hy, rfl⟩ i hi
    rw [(cylinderDiffeomorph_squeeze y).2] at hi
    obtain ⟨u, hu⟩ := hi
    exact hK y hy i ⟨ψ u, mem_closedBall_zero_iff.2 (hψb u).le, hu⟩
  · have hk' : ∀ l, k l ≤ q.natDegree := fun l =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk l))
    have hrings : ∀ l, (⋃ t ∈ (T (k l)).image fun t => -(2 / 11 * t),
        ringAt (E l ∘ ψ) g (2 / 11 * r) t) = squeeze S.surface ''
          (((E l ∘ ellipse) '' sphere 0 1) ×ˢ ⋃ t ∈ T (k l), Icc (t - r) (t + r)) := fun l => by
      rw [Finset.set_biUnion_finset_image, prod_iUnion₂, image_iUnion₂]
      refine iUnion₂_congr fun t ht => ?_
      rw [ringAt_eq hgl (hT1 _ (hk' l) t ht), hell]
    refine (hRk k hk).trans (congrArg (fun Z => _ ∪ j₂ '' (Z ∪ P.strands)) ?_)
    rw [image_union, image_iUnion]
    exact congrArg _ (iUnion_congr fun l => (hrings l).symm)

end Bands

/-- **Weighted rings split the strands.**  There are tangles `low m` of the incoming end and `up m`
of the outgoing end of the cylinder, for planar matchings `m` of the strands of the points, with the
following property.  Put rings round the strands of all points of a cylinder behind a 3-manifold
with a tangle, and weight their numbers by a polynomial `q`.  For every test this is the sum, over
two matchings `m` and `m'`, of the values of three cylinders behind the 3-manifold, the first one
with `low m'`, the second one with the remaining link only and the third one with `up m`.  If `m`
joins two neighbours, then `up m` turns back there. -/
theorem exists_splitStrands (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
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
    ∃ low up : (∀ i, PlanarMatching 0 (P.colour i)) → Set (BordismB.cylinder S.surface).carrier,
      (∀ m, P.IsTangle (BordismB.cylinder S.surface).inCollar (low m)) ∧
      (∀ m, P.IsTangle (BordismB.cylinder S.surface).outCollar (up m)) ∧
      (∀ m i (k k' : Fin (P.colour i)), (k : ℕ) + 1 = k' → rowMap (m i) k = k' →
        ∃ a ∈ Ioo (0 : ℝ) 1, IsConnected (up m ∩ cylinderBox P i k k' a) ∧
          ∃ O, IsOpen O ∧ up m ∩ O = up m ∩ cylinderBox P i k k' a) ∧
      ∀ {F : PointFilling P} {X : ExtendedBordismB F.1.1 S}
        {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
        {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier},
        F.2.1.IsGluing (cylinder S) X j₁ j₂ →
        ∃ (X₁ X₂ : ExtendedBordismB F.1.1 S)
          (i₁ : F.2.1.toBordismB.carrier → X₁.toBordismB.carrier)
          (i₂ : (BordismB.cylinder S.surface).carrier → X₁.toBordismB.carrier)
          (k₁ : X₁.toBordismB.carrier → X₂.toBordismB.carrier)
          (k₂ : (BordismB.cylinder S.surface).carrier → X₂.toBordismB.carrier)
          (l₁ : X₂.toBordismB.carrier → X.toBordismB.carrier)
          (l₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
          F.2.1.IsGluing (cylinder S) X₁ i₁ i₂ ∧ X₁.IsGluing (cylinder S) X₂ k₁ k₂ ∧
          X₂.IsGluing (cylinder S) X l₁ l₂ ∧
          ∀ (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)),
            (∀ y ∈ K, |y.2| ≤ 1 ∧ ∀ i, y.1 ∉ E i '' closedBall 0 13) →
          ∀ {R : (Fin P.count → ℕ) → Set X.toBordismB.carrier}
            (hR : ∀ k, P.IsTangle X.toBordismB.outCollar (R k)),
            (∀ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
              R k = j₁ '' F.2.2.1 ∪ j₂ '' (squeeze S.surface '' ((K : Set _) ∪
                ⋃ i, ((E i ∘ ellipse) '' sphere 0 1) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) ∪
                  P.strands)) →
          ∀ {G : (∀ i, PlanarMatching 0 (P.colour i)) → (∀ i, PlanarMatching 0 (P.colour i)) →
              Set X.toBordismB.carrier}
            (hG : ∀ m m', P.IsTangle X.toBordismB.outCollar (G m m')),
            (∀ m m', G m m' = l₁ '' (k₁ '' (i₁ '' F.2.2.1 ∪ i₂ '' low m') ∪
              k₂ '' (squeeze S.surface '' K)) ∪ l₂ '' up m) →
          ∀ t : PointFilling.Test P,
            ∑ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
              (∏ i, q.coeff (k i)) * PointFilling.testValue p A t ⟨F.1, X, R k, hR k⟩ =
            ∑ m, ∑ m', (∏ i, q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) *
              (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (P.colour i))⁻¹ (m i) (m' i)) *
                PointFilling.testValue p A t ⟨F.1, X, G m m', hG m m'⟩ := by
  classical
  obtain ⟨θ, hθ, hθτ⟩ := exists_spotLevels
  choose T₁ n₁ c₁ b₁ a₁ v h1 h2 h3 h4 h5 h6 using fun l => exists_cupPicture (P.colour l)
  choose T₂ n₂ c₂ b₂ a₂ g1 g2 g3 g4 using fun l => exists_capPicture (P.colour l)
  obtain ⟨β, κ, ν, hβ, hνc, hνi, hνl, hνr, hlow, hup, hthree⟩ := exists_threeCylinders S
  let C := fun l m => _root_.Skein.bandSet (b₁ l m) ∪ _root_.Skein.arcSet (a₁ l m)
  let C' := fun l m => _root_.Skein.bandSet (b₂ l m) ∪ _root_.Skein.arcSet (a₂ l m)
  let up₀ := fun m : ∀ i, PlanarMatching 0 (P.colour i) => ⋃ l, pictureChart P θ l '' C l (m l)
  let low₀ := fun m : ∀ i, PlanarMatching 0 (P.colour i) => ⋃ l, pictureChart P θ l '' C' l (m l)
  have hσ := lt_sigmoid
  have hup₀ : ∀ m, ∀ w ∈ up₀ m, Real.sigmoid (9 / 4) <
      ((cylinderDiffeomorph S.surface w).1 : ℝ) := fun m w hw => by
    obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hw
    have hz' := (h3 l (m l)).subset_window hz
    rw [(pictureChart_coords (P := P) hθ l hz'.2).1]
    refine lt_of_eq_of_lt ?_ (hθ.bounds.2.2.1 hz'.2 (by norm_num) (h4 l (m l) z hz))
    rw [hθτ _ (by norm_num)]
    norm_num
  have hlow₀ : ∀ m, ∀ w ∈ low₀ m, ((cylinderDiffeomorph S.surface w).1 : ℝ) < 1 / 10 :=
    fun m w hw => by
      obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hw
      have hz' := (g3 l (m l)).subset_window hz
      rw [(pictureChart_coords (P := P) hθ l hz'.2).1]
      have h := hθ.bounds.2.2.1 (by norm_num) hz'.2 (g4 l (m l) z hz)
      rw [hθτ (23 / 4) (by norm_num), show (7 / 2 - 23 / 4 : ℝ) = -(9 / 4) by norm_num,
        Real.sigmoid_neg] at h
      linarith
  refine ⟨fun m => κ ⁻¹' low₀ m, fun m => ν ⁻¹' up₀ m, fun m => hlow P _ ?_ (hlow₀ m),
    fun m => hup P _ (isTangle_cylinder_outCollar P (fun _ => hθ) P.colour fun l => h3 l (m l))
      fun w hw => hσ.trans (hup₀ m w hw), fun m i k k' hk hm => ?_, ?_⟩
  · have h := isTangle_cylinder_inCollar P (θ := fun _ => θ) (fun _ => hθ) P.colour
      (fun l => g3 l (m l)) (k := 0) (b₀ := fun j => j.elim0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) fun i => disjoint_left.2 fun x ⟨j, _⟩ => j.elim0
    have h0 : _root_.Skein.bandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ →
        (BordismB.cylinder S.surface).carrier)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
    rwa [h0, empty_union] at h
  · obtain ⟨hconn, hsep⟩ := h6 i (m i) k k' hk hm
    have hv : v i (m i) ∈ Ioo (-24 : ℝ) 24 := ⟨by linarith [(h5 i (m i)).1], by
      linarith [(h5 i (m i)).2]⟩
    obtain ⟨hc, hO⟩ := isolated_pictures (P := P) hθ (fun l => (h3 l (m l)).subset_window) hv hconn
      hsep
    have hlt : θ (v i (m i)) < 1 := by
      rw [← hθ.bounds.1]
      exact hθ.bounds.2.2.1 (by norm_num) (Ioo_subset_Icc_self hv) hv.1
    exact exists_preimage_box hβ hνc hνi hνl (by norm_num) hνr hσ (Real.sigmoid_lt_one _) (hup₀ m)
      hlt hc hO
  intro F X j₁ j₂ hj
  obtain ⟨X₁, X₂, i₁, i₂, k₁, k₂, l₁, l₂, q1, q2, q3, hset⟩ := hthree hj
  refine ⟨X₁, X₂, i₁, i₂, k₁, k₂, l₁, l₂, q1, q2, q3, fun K hK R hR hRk G hG hGm t => ?_⟩
  refine sum_testValue_bands_eq hp hA hEs hEi hEo hEd hE hq hdet hr hTc hT hT1 hθ hθτ (C := C)
    (C' := C') (fun l m m' => exists_splitPicture (h1 l m) (h2 l m) (h3 l m) (h4 l m) (g1 l m')
      (g2 l m') (g3 l m') (g4 l m')) (fun y hy => (hK y hy).2) hj hR hRk hG
    (fun m m' => (hGm m m').trans ((hset F.2.2.1 (low₀ m') (squeeze S.surface '' K) (up₀ m)
      (hlow₀ m') ?_ fun w hw => hσ.trans (hup₀ m w hw)).trans (congrArg
        (fun Z => j₁ '' F.2.2.1 ∪ j₂ '' (squeeze S.surface '' K ∪ Z)) ?_))) t
  · rintro _ ⟨y, hy, rfl⟩
    rw [(cylinderDiffeomorph_squeeze y).1]
    exact sigmoid_mem_Icc (hK y hy).1
  · exact (union_comm _ _).trans ((iUnion_union_distrib _ _).symm.trans
      (iUnion_congr fun l => (image_union _ _ _).symm))

end FurtherNotions.PointAction

end

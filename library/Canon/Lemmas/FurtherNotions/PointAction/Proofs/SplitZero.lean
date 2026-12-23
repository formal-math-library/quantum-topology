/-
Weighted rings round the strands of two neighbouring banded points of different colours.
-/
import Canon.Lemmas.FurtherNotions.PointAction.JoinPoints
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.BlockTurnback
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointedSurface
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitStrands

/-!
# Weighted rings round two banded points

A ring round the strands of two neighbouring banded points, weighted by a suitable polynomial, is a
sum over planar matchings of all these strands.  When the points have different colours every
matching joins two neighbouring strands of one of them, so the weighted rings act by zero on the
vector space of the surface with these points.

## Main results

* `FurtherNotions.PointAction.sum_smul_markedMap_eq_zero`: for strands which turn back.
* `FurtherNotions.PointAction.sum_smul_markedMap_joinPoints_eq_zero`: for different colours.
-/

noncomputable section

open BordismB hiding cylinder
open Function Metric Set
open Canon (PlanarMatching)
open Canon.PlanarMatching (rowMap)
open Canon.Skein.Encircling (rootPoly)
open Canon.TL (gramMatrix)
open Skein (FramedLink SkeinModule cableStrand)
open GilmerMasbaum
open WRT (BandedPoints PointFilling PointStateSpace)
open WRT.PointStateSpace (cylinderBox)
open FurtherNotions.QuantumAction (cylinder squeeze)
open QuantumRep (punctured shadow)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface} {P Q B W : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- A framed link of the thickened surface that misses the intervals acts by gluing in the
collar. -/
theorem exists_markedMap_mk (hp : 3 ≤ p) (hA : orderOf A = 2 * p) (F : PointFilling P)
    {j₁ : F.2.1.toBordismB.carrier → F.2.1.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → F.2.1.toBordismB.carrier}
    (hj : F.2.1.IsGluing (cylinder S) F.2.1 j₁ j₂)
    (hjs : j₁ '' F.2.2.1 ∪ j₂ '' P.strands = F.2.2.1)
    (hjc : ∀ w, j₂ w ∈ F.2.2.1 ↔ (cylinderDiffeomorph S.surface w).2 ∈ P.cableSet)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ))
    (hL : Disjoint (shadow L) (intervalSet P ×ˢ univ)) :
    ∃ hT : P.IsTangle F.2.1.toBordismB.outCollar
        (j₁ '' F.2.2.1 ∪ j₂ '' (squeeze S.surface '' shadow L ∪ P.strands)),
      markedMap P hp hA (SkeinModule.mk (markedOrientation P) ℂ A L) (PointStateSpace.mk p A F) =
        PointStateSpace.mk p A ⟨F.1, F.2.1, _, hT⟩ := by
  obtain ⟨K, -, hK⟩ := ColouredCylinder.exists_image_eq (f := offInclusion P) isOpen_univ
    (fun q _ => isLocalDiffeomorph_offInclusion q) (offInclusion_embedding P).2.1.injOn L
    fun q hq => by
      have hq' : (q.1 : S.surface.carrier) ∉ intervalSet P := fun h =>
        disjoint_left.1 hL (mem_image_of_mem _ hq) ⟨h, trivial⟩
      exact ⟨(⟨q.1, fun h => hq' ((isClosed_intervalSet P).closure_eq ▸ h)⟩, q.2), trivial, rfl⟩
  have h2 : offSqueeze P '' K = squeeze S.surface '' shadow L := by
    rw [shadow, ← hK, image_image, image_image]
    rfl
  have hT := isTangle_collar hj hjc K
  rw [image_union_union j₂ _ hjs, h2] at hT
  exact ⟨hT, markedMap_mk_mk hp hA L hL hT hj rfl⟩

/-- **Weighted rings round strands which turn back** act by zero.  Let banded points `B` have the
same strands as banded points `W`, and let every planar matching of the strands of `W` join two
neighbours which are also neighbouring strands of one point of `B`, with the same gap between them.
Then the rings round the strands of all points of `W`, weighted by a polynomial, act by zero on the
vector space of the surface with the banded points `B`. -/
theorem sum_smul_markedMap_eq_zero (hp : 3 ≤ p) (hA : orderOf A = 2 * p) (hB : IsJoin P Q B)
    (hW : IsJoin P Q W) {E : Fin W.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = W.interval i t)
    {q : Polynomial ℂ} (hq : ∀ i, rootPoly A (W.colour i) ∣ q)
    (hdet : ∀ i, IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (W.colour i)).det)
    {r : ℝ} (hr : 0 < r) {T : ℕ → Finset ℝ} (hTc : ∀ j ≤ q.natDegree, (T j).card = j)
    (hT : ∀ j ≤ q.natDegree, (T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
    (hT1 : ∀ j ≤ q.natDegree, ∀ t ∈ T j, |t| + r ≤ 1)
    (hturn : ∀ m : ∀ i, PlanarMatching 0 (W.colour i), ∃ (i : Fin W.count)
      (k k' : Fin (W.colour i)) (j : Fin B.count) (l l' : Fin (B.colour j)),
        (k : ℕ) + 1 = k' ∧ rowMap (m i) k = k' ∧ (l : ℕ) + 1 = l' ∧
        B.interval j '' Icc (cableStrand _ l (-1)) (cableStrand _ l' 1) =
          W.interval i '' Icc (cableStrand _ k (-1)) (cableStrand _ k' 1))
    {L : (Fin W.count → ℕ) → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints B) × ℝ)}
    (hL : ∀ k ∈ Fintype.piFinset fun _ : Fin W.count => Finset.range (q.natDegree + 1),
      shadow (L k) =
        ⋃ i, ((E i ∘ ellipse) '' sphere 0 1) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r))
    (hLB : ∀ i, Disjoint ((E i ∘ ellipse) '' sphere 0 1) (intervalSet B)) :
    ∑ k ∈ Fintype.piFinset fun _ : Fin W.count => Finset.range (q.natDegree + 1),
      (∏ i, q.coeff (k i)) •
        markedMap B hp hA (SkeinModule.mk (markedOrientation B) ℂ A (L k)) = 0 := by
  classical
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨θ, hθ, hθτ⟩ := exists_spotLevels
  choose T₁ n₁ c₁ b₁ a₁ v h1 h2 h3 h4 h5 h6 using fun l => exists_cupPicture (W.colour l)
  choose T₂ n₂ c₂ b₂ a₂ g1 g2 g3 g4 using fun l => exists_capPicture (W.colour l)
  let C := fun l m => _root_.Skein.bandSet (b₁ l m) ∪ _root_.Skein.arcSet (a₁ l m)
  let C' := fun l m => _root_.Skein.bandSet (b₂ l m) ∪ _root_.Skein.arcSet (a₂ l m)
  have hC := fun l m m' => exists_splitPicture (h1 l m) (h2 l m) (h3 l m) (h4 l m) (g1 l m')
    (g2 l m') (g3 l m') (g4 l m')
  choose V N M b a hV hVT hpic hset using hC
  refine PointStateSpace.hom_ext fun F => ?_
  obtain ⟨j₁, j₂, hj, hjs, -, hjc⟩ := exists_isGluing_collar F
  have hBW : ∀ {X : Type} [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
      {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X},
      B.IsTangle c L ↔ W.IsTangle c L := hB.isTangle_iff hW
  let FW : PointFilling W := ⟨F.1, F.2.1, F.2.2.1, hBW.1 F.2.2.2⟩
  have hstr : B.strands = W.strands := by
    rw [BandedPoints.strands, BandedPoints.strands, hB.cableSet_eq, hW.cableSet_eq]
  -- the rings
  let I := Fintype.piFinset fun _ : Fin W.count => Finset.range (q.natDegree + 1)
  let κ : (Fin W.count → ℕ) → Fin W.count → ℕ := fun k i => min (k i) q.natDegree
  have hκ : ∀ k, κ k ∈ I := fun k => Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
  have hκk : ∀ k ∈ I, κ k = k := fun k hk => funext fun i =>
    min_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i)))
  have hoff : ∀ k ∈ I, Disjoint (shadow (L k)) (intervalSet B ×ˢ univ) := fun k hk => by
    rw [hL k hk, disjoint_iUnion_left]
    exact fun i => disjoint_left.2 fun y hy hy' => disjoint_left.1 (hLB i) hy.1 hy'.1
  choose hR hRv using fun k => exists_markedMap_mk hp hA F hj hjs hjc (L (κ k)) (hoff _ (hκ k))
  -- the pictures
  have hG : ∀ m m' : ∀ i, PlanarMatching 0 (W.colour i), B.IsTangle F.2.1.toBordismB.outCollar
      (j₁ '' F.2.2.1 ∪ j₂ '' ⋃ l, pictureChart W θ l '' (C l (m l) ∪ C' l (m' l))) := fun m m' => by
    have h := isTangle_union_pictures W (θ := fun _ => θ) (fun _ => hθ) W.colour W.colour
      (fun l => hpic l (m l) (m' l)) FW F.2.1 hj
    simp only [hset] at h
    exact hBW.2 h
  let R : (Fin W.count → ℕ) → PointFilling B := fun k => ⟨F.1, F.2.1, _, hR k⟩
  let G : (∀ i, PlanarMatching 0 (W.colour i)) → (∀ i, PlanarMatching 0 (W.colour i)) →
    PointFilling B := fun m m' => ⟨F.1, F.2.1, _, hG m m'⟩
  let c : (∀ i, PlanarMatching 0 (W.colour i)) → (∀ i, PlanarMatching 0 (W.colour i)) → ℂ :=
    fun m m' => ∏ i, q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) *
      (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (W.colour i))⁻¹ (m i) (m' i)
  have hsum : ∑ k ∈ I, (∏ i, q.coeff (k i)) • PointStateSpace.mk p A (R k) =
      ∑ m, ∑ m', c m m' • PointStateSpace.mk p A (G m m') := by
    have h := PointStateSpace.mkLinear_eq_zero_of_testEval hp hA' (P := B)
      (a := ∑ k ∈ I, Finsupp.single (R k) (∏ i, q.coeff (k i)) -
        ∑ m, ∑ m', Finsupp.single (G m m') (c m m')) fun t => ?_
    · rw [map_sub, sub_eq_zero, map_sum, map_sum] at h
      simpa only [map_sum, PointStateSpace.mkLinear_single] using h
    rw [map_sub, sub_eq_zero, map_sum, map_sum]
    simp only [map_sum, PointFilling.testEval_single]
    refine sum_testValue_bands_eq (P := W) hp hA' hEs hEi hEo hEd hE hq hdet hr hTc hT hT1 hθ hθτ
      (fun l m m' => ⟨_, _, _, _, _, hV l m m', hVT l m m', hpic l m m', hset l m m'⟩) (K := ∅)
      (fun y hy => hy.elim) (F := FW) hj (fun k => hBW.1 (hR k)) (fun k hk => ?_)
      (fun m m' => hBW.1 (hG m m')) (fun m m' => ?_) (⟨t.1, t.2.1, t.2.2.1, hBW.1 t.2.2.2⟩)
    · show j₁ '' F.2.2.1 ∪ j₂ '' (squeeze S.surface '' shadow (L (κ k)) ∪ B.strands) = _
      rw [hκk k hk, hL k hk, hstr, FramedLink.coe_empty, empty_union]
    · show j₁ '' F.2.2.1 ∪ _ = _
      rw [FramedLink.coe_empty, image_empty, empty_union]
  have hzero : ∀ m m', PointStateSpace.mk p A (G m m') = 0 := fun m m' => by
    obtain ⟨i, k, k', j, l, l', hk, hm, hl, hint⟩ := hturn m
    obtain ⟨hconn, hsep⟩ := h6 i (m i) k k' hk hm
    have hv := h5 i (m i)
    -- the caps are above the cups
    have hlow : ∀ D : Set (ℝ × ℝ), (∀ z ∈ D, z.2 ≤ v i (m i)) →
        (C i (m i) ∪ C' i (m' i)) ∩ D = C i (m i) ∩ D := fun D hD => by
      rw [union_inter_distrib_right, union_eq_left]
      exact fun z hz => absurd (g4 i (m' i) z hz.1) (by linarith [hD z hz.2, hv.2])
    obtain ⟨hc, O, hO, hGO⟩ := isolated_pictures (P := W) hθ (i := i) (k := k) (k' := k')
      (v := v i (m i)) (C := fun l => C l (m l) ∪ C' l (m' l))
      (fun l => union_subset (h3 l (m l)).subset_window (g3 l (m' l)).subset_window)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by rwa [hlow _ fun z hz => hz.1])
      (by rwa [hlow _ fun z hz => hz.1.le, hlow _ fun z hz => hz.1])
    have hbox : cylinderBox W i k k' (θ (v i (m i))) = cylinderBox B j l l' (θ (v i (m i))) := by
      rw [cylinderBox, cylinderBox, hint]
    rw [hbox] at hc hGO
    have hθv : θ (v i (m i)) ∈ Ioo (0 : ℝ) 1 := by
      have hv' : v i (m i) ∈ Icc (-24 : ℝ) 24 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      exact ⟨hθ.bounds.2.1 ▸ hθ.bounds.2.2.1 hv' (by norm_num) (by linarith [hv.2]),
        hθ.bounds.1 ▸ hθ.bounds.2.2.1 (by norm_num) hv' (by linarith [hv.1])⟩
    exact PointStateSpace.mk_cylinder_turnback_eq_zero hp hA' hl hθv hc hO hGO hj (hG m m') rfl
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k hk => ?_) (hsum.trans ?_)
  · rw [LinearMap.smul_apply, ← hRv k, hκk k hk]
  · simp only [hzero, smul_zero, Finset.sum_const_zero]

/-- The image of a part of an interval after an affine change of the parameter. -/
theorem image_Icc_affine {α : Type*} {f g : ℝ → α} {a b s d : ℝ} (hs : 0 < s)
    (h : ∀ u ∈ Icc a b, f (s * u + d) = g u) : f '' Icc (s * a + d) (s * b + d) = g '' Icc a b := by
  rw [← image_affine_Icc' hs, image_image]
  exact image_congr h

/-- **Weighted rings round two neighbouring banded points of different colours** act by zero.  For
the planes `E i` and `F i` of `exists_wideCharts`, the surface has the banded points `P` and further
ones on the segments `[1/2, 3/4]` of the real axes of the `E i`, and the rings stand over the
circles of radius `9`. -/
theorem sum_smul_markedMap_joinPoints_eq_zero (hp : 3 ≤ p) (hA : orderOf A = 2 * p)
    {E : Fin P.count → ℂ → S.surface.carrier}
    (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hEt : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (1 / 4 * t : ℝ) = P.interval i t) {v : ℂ}
    (hv : v = (1 / 8 : ℝ)) (hv0 : v ≠ 0) {N : Fin P.count → ℕ}
    (hPQ : Disjoint (intervalSet P) (intervalSet (segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 N)))
    {c : Fin (P.count + P.count) → ℕ}
    (hc : (fun i : Fin P.count => c (i.castAdd _)) ≠ fun i => c (i.natAdd _))
    {F : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hF : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F i)) (hFi : ∀ i, Injective (F i))
    (hFd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))
    (hFo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (F i))
    (hFE : ∀ i z, 1 ≤ ‖z‖ → F i !₂[4 / 3 * z.re, z.im / 6] = E i z)
    (hFP : ∀ i (k k' : Fin (c (i.castAdd _))),
      ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
        F i !₂[(1 + u) * (c (i.castAdd _) / (c (i.castAdd _) + c (i.natAdd _) : ℕ)) - 1, 0] =
          P.interval i u)
    (hFQ : ∀ i (k k' : Fin (c (i.natAdd _))),
      ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
        F i !₂[1 - (1 - u) * (c (i.natAdd _) / (c (i.castAdd _) + c (i.natAdd _) : ℕ)), 0] =
          E i (5 / 8 + 1 / 8 * u : ℝ))
    {q : Polynomial ℂ} (hq : ∀ i : Fin P.count, rootPoly A (c (i.castAdd _) + c (i.natAdd _)) ∣ q)
    (hdet : ∀ i : Fin P.count, IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2))
      (c (i.castAdd _) + c (i.natAdd _))).det)
    {r : ℝ} (hr : 0 < r) {T : ℕ → Finset ℝ} (hTc : ∀ j ≤ q.natDegree, (T j).card = j)
    (hT : ∀ j ≤ q.natDegree, (T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
    (hT1 : ∀ j ≤ q.natDegree, ∀ t ∈ T j, |t| + r ≤ 1)
    {L : (Fin P.count → ℕ) → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured (markedPoints (joinPoints P _ hPQ)) × ℝ)}
    (hL : ∀ k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1),
      shadow (L k) = ⋃ i, (E i '' sphere 0 9) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) :
    ∑ k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1),
      (∏ i, q.coeff (k i)) • markedMap { joinPoints P _ hPQ with colour := c } hp hA
        (SkeinModule.mk (markedOrientation (joinPoints P _ hPQ)) ℂ A (L k)) = 0 := by
  let B : BandedPoints S := { joinPoints P _ hPQ with colour := c }
  have hw0 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  let W := segmentPoints hF hFi hFd 0 hw0 fun i => c (i.castAdd _) + c (i.natAdd _)
  have hWi : ∀ i t, F i !₂[t, 0] = W.interval i t := fun i t => congrArg (F i) (by
    ext k
    fin_cases k <;> simp)
  have hW : IsJoin { P with colour := fun i => c (i.castAdd _) }
      (segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 fun i => c (i.natAdd _)) W :=
    isJoin_segmentPoints P hE hEi hEd hF hFi hFd hFP hFQ hv hv0 rfl hw0
  have hB : IsJoin { P with colour := fun i => c (i.castAdd _) }
      (segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 fun i => c (i.natAdd _)) B :=
    (congrArg (IsJoin _ _) (joinPoints_colour hPQ c)).mpr (isJoin_joinPoints _)
  have hring : ∀ i, (F i ∘ ellipse) '' sphere 0 1 = E i '' sphere 0 9 := fun i => by
    have h : ∀ z : ℂ, ‖z‖ = 1 → F i (ellipse z) = E i (9 * (starRingEnd ℂ) z) := fun z hz => by
      rw [← hFE i (9 * (starRingEnd ℂ) z) (by simp [hz])]
      congr 1
      ext k
      fin_cases k
      · simp [ellipse]
        ring
      · simp [ellipse]
        ring
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨9 * (starRingEnd ℂ) z, by simpa using hz, (h z (by simpa using hz)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖(starRingEnd ℂ) z / 9‖ = 1 := by
        rw [mem_sphere_zero_iff_norm] at hz
        simp [hz]
      refine ⟨(starRingEnd ℂ) z / 9, by simpa using hz', (h _ hz').trans (congrArg (E i) ?_)⟩
      rw [map_div₀, Complex.conj_conj, map_ofNat, mul_div_cancel₀ _ (by norm_num)]
  refine sum_smul_markedMap_eq_zero (B := B) (W := W) hp hA hB hW (E := F)
    (fun i => (hF i).contMDiff) hFi hFo hFd (fun i t _ => hWi i t) hq hdet hr hTc hT hT1 ?_ (L := L)
    (fun k hk => ?_) fun i => ?_
  · intro M
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    obtain ⟨k, k', hk, hkn, hm⟩ := exists_block_turnback hi (M i)
    have hpos : (0 : ℝ) < (c (i.castAdd _) + c (i.natAdd _) : ℕ) := by exact_mod_cast k.pos
    rcases hkn with hkn | hkn
    · obtain ⟨k, rfl⟩ : ∃ κ, Fin.castAdd _ κ = k := ⟨⟨k, by omega⟩, rfl⟩
      obtain ⟨k', rfl⟩ : ∃ κ, Fin.castAdd _ κ = k' := ⟨⟨k', hkn⟩, rfl⟩
      refine ⟨i, _, _, i.castAdd _, k, k', hk.symm, hm, hk.symm, ?_⟩
      have hn : (0 : ℝ) < c (i.castAdd _) := by exact_mod_cast k.pos
      have h := image_Icc_affine (f := W.interval i) (g := P.interval i) (div_pos hn hpos)
        (d := c (i.castAdd _) / (c (i.castAdd _) + c (i.natAdd _) : ℕ) - 1) fun u hu => by
          rw [← hWi, ← hFP i k k' u hu]
          ring_nf
      refine (congrArg (· '' _) (interval_joinPoints_castAdd hPQ i)).trans (h.symm.trans
        (congrArg (W.interval i '' ·) (congrArg₂ Icc ?_ ?_)))
      all_goals
        refine Eq.trans ?_ (cableStrand_castAdd _ _ _).symm
        ring
    · obtain ⟨k, rfl⟩ : ∃ κ, Fin.natAdd _ κ = k := ⟨⟨k - c (i.castAdd _), by omega⟩, Fin.ext (by
        simp [hkn])⟩
      obtain ⟨k', rfl⟩ : ∃ κ, Fin.natAdd _ κ = k' := ⟨⟨k' - c (i.castAdd _), by omega⟩, Fin.ext (by
        simp; omega)⟩
      simp only [Fin.val_natAdd] at hk
      refine ⟨i, _, _, i.natAdd _, k, k', hk.symm, hm, by omega, ?_⟩
      have hn : (0 : ℝ) < c (i.natAdd _) := by exact_mod_cast k.pos
      have h := image_Icc_affine (f := W.interval i)
        (g := (segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 N).interval i) (div_pos hn hpos)
        (a := cableStrand _ k (-1)) (b := cableStrand _ k' 1)
        (d := 1 - c (i.natAdd _) / (c (i.castAdd _) + c (i.natAdd _) : ℕ)) fun u hu => by
          refine (hWi i _).symm.trans ((congrArg (fun x => F i !₂[x, 0]) (by ring)).trans
            ((hFQ i k k' u hu).trans (congrArg (E i) ?_)))
          rw [hv, Complex.real_smul]
          push_cast
          ring
      refine (congrArg (· '' _) (interval_joinPoints_natAdd hPQ i)).trans (h.symm.trans
        (congrArg (W.interval i '' ·) (congrArg₂ Icc ?_ ?_)))
      all_goals
        refine Eq.trans ?_ (cableStrand_natAdd _ _ _).symm
        ring
  · exact (hL k hk).trans (iUnion_congr fun i => congrArg (· ×ˢ _) (hring i).symm)
  · refine (congrArg (Disjoint · (intervalSet B)) (hring i)).mpr (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ h
    have hE' : ∀ j z', ‖z'‖ < 9 → E j z' ≠ E i z := fun j z' hz' h => by
      obtain rfl : j = i := by_contra fun hij => disjoint_left.1 (hEd hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
      rw [hEi j h, mem_sphere_zero_iff_norm.1 hz] at hz'
      exact hz'.false
    have h' : E i z ∈ intervalSet (joinPoints P _ hPQ) := h
    rw [intervalSet_joinPoints] at h'
    rcases h' with h' | h'
    · obtain ⟨j, t, ht, h'⟩ := (mem_intervalSet _).1 h'
      refine hE' j (1 / 4 * t : ℝ) ?_ ((hEt j t ht).trans h')
      rw [Complex.norm_real]
      exact (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |1 / 4 * t| ≤ 1).trans_lt
        (by norm_num)
    · obtain ⟨j, t, ht, h'⟩ := (mem_intervalSet _).1 h'
      refine hE' j ((5 / 8 : ℝ) + t • v) ((norm_add_le _ _).trans_lt ?_) h'
      rw [hv, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs t]
      have := abs_le.2 ht
      norm_num
      linarith

end FurtherNotions.PointAction

end

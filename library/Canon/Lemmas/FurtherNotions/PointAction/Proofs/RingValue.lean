/-
A ring round the strands of a banded point multiplies by the eigenvalue of its colour.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CylinderAbsorption
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SideTangles
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.OddSticks
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingExpansion
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingLinks

/-!
# A ring round the strands of a banded point

The cylinder over a surface with banded points, with the straight strands and a ring round those of
one point, is glued behind a 3-manifold with a tangle.  Its vector is the eigenvalue of the colour
of the point times the vector of the 3-manifold: the ring expands into flat tangles of the strands,
and all but the straight one turn back.

## Main results

* `FurtherNotions.PointAction.mk_ring_eq`
-/

noncomputable section

open BordismB Function Set Module
open Canon (PlanarMatching)
open Canon.BHMVPlanar (stripRow)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.Encircling (loopEigen)
open GilmerMasbaum
open WRT (BandedPoints IsSwept PointFilling PointStateSpace cableRow)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- The value of a test is the value of the functional on a link which is swept out. -/
theorem testValue_eq_of_isSwept (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {t : PointFilling.Test P} {G : PointFilling P} {X : ExtendedBordismB G.1.1 t.1.1}
    {g₁ : G.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier} (hX : G.2.1.IsGluing t.2.1 X g₁ g₂)
    {ev : Canon.SkeinModule (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ℂ A
      →ₗ[ℂ] ℂ}
    (hev : ∀ (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      WRT.IsExtendedValue p A X K z → z = ev (Canon.SkeinModule.mk (I := Canon.collarModel 2)
        X.toBordismB.toOther.orientation ℂ A (X.toBordismB.toOtherLink K)))
    {L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier}
    (hL : IsSwept X L (g₁ '' G.2.2.1 ∪ g₂ '' t.2.2.1)) :
    PointFilling.testValue p A t G = ev (Canon.SkeinModule.mk (I := Canon.collarModel 2)
      X.toBordismB.toOther.orientation ℂ A L) := by
  have := G.1.2
  have := t.1.2
  obtain ⟨K, z, hK, hz⟩ := hL.exists_value (p := p) (A := A)
  rw [PointFilling.testValue_eq hp hA (⟨X, K, g₁, g₂, hX, hK, hz⟩ :
    G.IsGluedValue p A t.2.1 t.2.2.1 z)]
  exact hL.value_eq hev ⟨K, hK, hz⟩

/-- The stick of a matching of a cable with itself, straight for the straight matching. -/
theorem exists_stick (c : ℕ) (v : PlanarMatching c c) :
    ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsPlanarTangle (stripRow (cableRow (3 / 2) c)) (stripRow (cableRow (3 / 2) c)) (-1) 1 W v 0 ∧
        (∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) ∧ IsStick c v W b a ∧
        (v = PlanarMatching.id c → stickSet c W = strandLines c (Icc (-24) 24)) := by
  by_cases hv : v = PlanarMatching.id c
  · subst hv
    have hlam : (3 / 2 : ℝ) ∈ Ioc (0 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
    obtain ⟨N, M, b, a, hp, hset⟩ := exists_straightPicture c
    have hinj : Injective (stripRow (cableRow (3 / 2) c)) := fun r r' h =>
      (WRT.cableRow_spec hlam c).2 (by simp only [stripRow] at h; linarith)
    have hT := Canon.Skein.BoxAlgebra.isPlanarTangle_segments hinj (a := -1) (b := 1) (by norm_num)
    refine ⟨_, N, M, b, a, hT, fun w hw => ⟨?_, hT.level_mem hw⟩, ⟨(stickSet_straight c).symm ▸ hp,
      fun _ => hset, fun h => absurd rfl h⟩, fun _ => stickSet_straight c⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 hw
    have h := (WRT.cableRow_spec hlam c).1 r
    rw [(Canon.Skein.mem_graphPiece.1 hr).2, stripRow, abs_div, abs_two]
    linarith
  · obtain ⟨W, N, M, b, a, hT, hW, hS⟩ := exists_stickPicture_all c v
    exact ⟨W, N, M, b, a, hT, hW, hS, fun h => absurd h hv⟩

/-- **A ring round the strands of a banded point.** -/
theorem mk_ring_eq (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {θ : ℝ → ℝ}
    (hθ : IsPictureLevels θ 1) (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
    {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y)
    (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y) (hgb : ∀ y, |g y| < 11) (i : Fin P.count)
    (hi : P.colour i ≤ 1 ∨ (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0) {F : PointFilling P}
    {X : ExtendedBordismB F.1.1 S} {LX : Set X.toBordismB.carrier}
    (hLX : P.IsTangle X.toBordismB.outCollar LX)
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      X j₁ j₂)
    (hset : LX = j₁ '' F.2.2.1 ∪
      j₂ '' (Skein.bandSet (ringBand (ringChart (E i) g) (2 / 11)) ∪ P.strands)) :
    PointStateSpace.mk p A (⟨F.1, X, LX, hLX⟩ : PointFilling P) =
      (loopEigen A (P.colour i) : ℂ) • PointStateSpace.mk p A F := by
  classical
  have hE3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
    simp [finrank_prod]
  choose W N M b a hT hW hS hid using fun l => exists_stick (P.colour l)
  let vid : ∀ l, PlanarMatching (P.colour l) (P.colour l) := fun l => PlanarMatching.id (P.colour l)
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_row_coefficients.{0} (Canon.collarModel 2) hE3 A hi
    (ringRow_spec (P.colour i)).1 (ringRow_spec (P.colour i)).2
  let G : PlanarMatching (P.colour i) (P.colour i) → PointFilling P := fun D =>
    ⟨F.1, X, _, isTangle_union_pictures P (θ := fun _ => θ) (fun _ => hθ) P.colour P.colour
      (fun l => (hS l (update vid i D l)).1) F X hj⟩
  have hstraight : (⋃ l, pictureChart P θ l '' (Skein.bandSet (b l (vid l)) ∪
      Skein.arcSet (a l (vid l)))) = P.strands := by
    rw [← iUnion_straightPictures P (θ := fun _ => θ) (fun _ => hθ)]
    exact iUnion_congr fun l => congrArg _ ((hS l _).2.1 rfl)
  let R : PointFilling P := ⟨F.1, X, LX, hLX⟩
  have hsum : PointStateSpace.mk p A R = ∑ D, ℓ D • PointStateSpace.mk p A (G D) := by
    have h := PointStateSpace.mkLinear_eq_zero_of_testEval hp hA (P := P)
      (a := Finsupp.single R 1 - ∑ D, Finsupp.single (G D) (ℓ D)) fun t => ?_
    · rw [map_sub, map_sum, sub_eq_zero] at h
      simpa using h
    obtain ⟨Y, g₁, g₂, hY⟩ := ExtendedBordismB.exists_extendedGluing X t.2.1
    obtain ⟨ψ, L, L', h1, h2, h3, h4, h5, h6⟩ := exists_ringLinks hθ hθτ hEs hEi hEo hEd hE hg hg'
      hgl hgb (fun l v => (hS l v).1) hW i (hT i) (hid i _ rfl) F t X hj hY
    have := F.1.2
    have := t.1.2
    obtain ⟨ev, hev⟩ := WRT.exists_skeinFunctional hp hA Y
    rw [map_sub, map_sum, PointFilling.testEval_single, one_mul, sub_eq_zero,
      testValue_eq_of_isSwept (G := R) hp hA hY hev (L := L')
        (by rw [hstraight, ← hset] at h6; exact h6), hexp _ _ ψ L' L h1 h2 h4 h3, map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [PointFilling.testEval_single, testValue_eq_of_isSwept (G := G D) hp hA hY hev (h5 D),
      map_smul, smul_eq_mul]
  refine hsum.trans ((Finset.sum_eq_single (PlanarMatching.id _) (fun D _ hD => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_)
  · obtain ⟨k, k', hk, hc, hU⟩ := (hS i (update vid i D i)).2.2 (by rwa [update_self])
    rw [show PointStateSpace.mk p A (G D) = 0 from mk_pictures_eq_zero hp hA
      (θ := fun _ => θ) (fun _ => hθ) (fun l => (hS l (update vid i D l)).1) hk
      (by constructor <;> norm_num) hU hc hj (G D).2.2.2 rfl, smul_zero]
  · rw [hℓ, show PointStateSpace.mk p A (G (PlanarMatching.id _)) = PointStateSpace.mk p A F from
      PointFilling.mk_cylinder_eq hp hA F hj (G _).2.2.2 ?_]
    show j₁ '' F.2.2.1 ∪ j₂ '' (⋃ l, pictureChart P θ l ''
      (Skein.bandSet (b l (update vid i (vid i) l)) ∪
        Skein.arcSet (a l (update vid i (vid i) l)))) = _
    rw [update_eq_self, hstraight]

end FurtherNotions.PointAction

end

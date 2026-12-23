/-
The classes of the torsion generators of the windings of a frame.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Generators
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.CirclesRead
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Counting
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.PartCount
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Realisation

/-!
# Torsion structures on the windings of a frame

The windings of no index present a rational homology sphere, whose diagram has as many parts as
the absolute determinant of its intersection numbers.  The intersection numbers of the winding of
a set of indices have the columns of the wound ones, by the periodic domains, in the span of the
others, and those are the columns of the winding of none.  So when the parts of the first go
injectively to torsion parts of the second, these are all its torsion parts, and each class with the
right pairings is that of a torsion generator.

Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.count_of_lift`: the count on the winding of a set.
-/

open scoped Manifold ContDiff
open Set Function Matrix Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerTheory.GradingAgreement
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k) {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- The intersection numbers of a winding are those without turns and translates. -/
theorem intersectionMatrix_family (hh : F.IsSmallTranslate n h) (A : Finset (Fin k))
    (i j : Fin d) : intersectionMatrix F.lower (F.family A n h) i j =
      intersectionMatrix F.lower (F.family A 0 0) i j := by
  have := F.isOfType.compactSpace
  obtain ⟨H, hH, h0, h1⟩ :=
    F.exists_homotopy_family A n (fun l => (hh.contDiff l).continuous) hh.periodic j
  exact (algebraicIntersection_eq_of_homotopic (F.lower_isSmoothEmbedding i)
    (F.isSmoothEmbedding_family A 0 contDiff_const (fun _ => rfl) fun _ =>
      abs_zero.trans_lt one_pos)
    (F.isSmoothEmbedding_family A n (hh.contDiff j) (hh.periodic j) (hh.abs_lt j))
    (isTransversePair_of_crosses (F.crosses_lower_family_zero A) i j)
    (isTransversePair_of_crosses (hh.crosses_lower_family A) i j) hH h0 h1).symm

omit [RiemannSurface X] in
/-- Off the wound indices the circles without turns and translates are those of no index. -/
theorem family_zero_of_notMem {A : Finset (Fin k)} {j : Fin d} (hj : ∀ i ∈ A, F.idx i ≠ j) :
    F.family A 0 0 j = F.family ∅ 0 0 j := by
  by_cases hr : j ∈ range F.idx
  · obtain ⟨i, rfl⟩ := hr
    rw [family, family, F.windBand_of_notMem 0 fun hi => hj i hi rfl,
      F.windBand_of_notMem 0 (Finset.notMem_empty i)]
  · rw [family, family, F.windBand_of_notMem_range A 0 hr, F.windBand_of_notMem_range ∅ 0 hr]

/-- Each vector has one with zeros at the wound circles and the same value under the intersection
numbers of a winding. -/
theorem exists_mulVec_family_eq (A : Finset (Fin k)) (w : Fin d → ℤ) :
    ∃ w' : Fin d → ℤ, (∀ q ∈ A, w' (F.idx q) = 0) ∧
      intersectionMatrix F.lower (F.family A 0 0) *ᵥ w' =
        intersectionMatrix F.lower (F.family A 0 0) *ᵥ w := by
  have := F.isOfType.compactSpace
  obtain ⟨x, y, hxy, -, -, hy⟩ := F.exists_frame_jumps
  have ha := F.isAttachingFamily_lower F.z_notMem_lower
  obtain ⟨hc, hac⟩ := F.isAttachingFamily_core
  have hker : ∀ b ∈ A, intersectionMatrix F.lower (F.family A 0 0) *ᵥ y b = 0 :=
      fun b hb => funext fun i => by
    obtain ⟨u, hu⟩ := GenusDetection.exists_isDualMap (ha.1 i)
    have h := hxy b u
    simp only [degree_eq_zero_of_isAttachingFamily ha hu, mul_zero, Finset.sum_const_zero,
      zero_add, fun j => degree_eq_algebraicIntersection (ha.1 i) (hc.1 j) (hac i j) hu] at h
    show ∑ j, intersectionMatrix F.lower (F.family A 0 0) i j * y b j = 0
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [mul_comm]
    rcases eq_or_ne (y b j) 0 with h0 | h0
    · simp [h0]
    · by_cases hj : j ∈ range F.idx
      · obtain ⟨q, rfl⟩ := hj
        obtain rfl : q = b := by by_contra hne; simp [hy, hne] at h0
        rw [intersectionMatrix_apply, ← F.family_univ_zero, family, family,
          F.windBand_of_mem 0 hb, F.windBand_of_mem 0 (Finset.mem_univ q)]
      · rw [intersectionMatrix_apply, F.family_zero_of_notMem fun i _ e => hj ⟨i, e⟩,
          ← F.family_univ_zero,
          F.family_zero_of_notMem (A := Finset.univ) fun i _ e => hj ⟨i, e⟩]
  refine ⟨w + ∑ b ∈ A, w (F.idx b) • y b, fun q hq => ?_, ?_⟩
  · simp [Finset.sum_apply, hy, hq]
  · rw [mulVec_add, mulVec_sum, Finset.sum_eq_zero fun b hb => by
      rw [mulVec_smul, hker b hb, smul_zero], add_zero]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Z : Type} [TopologicalSpace Z] [T2Space Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **The count on a winding** of any indices, when the parts of the winding of none go
injectively to its torsion parts: each torsion part is the image of one of those, and on a diagram
with any basepoint each class that pairs with every periodic domain to twice its value at the
basepoint of the frame is that of one of these generators. -/
theorem count_of_lift (hd : 0 < d) {A : Finset (Fin k)}
    {n₀ : ℤ} {h₀ : Fin d → ℝ → ℝ} (hh₀ : F.IsSmallTranslate n₀ h₀)
    (hA₀ : IsPreconnected (circleSet (F.family ∅ n₀ h₀))ᶜ)
    (hz₀ : F.z ∉ circleSet F.lower ∪ circleSet (F.family ∅ n₀ h₀))
    (hh : F.IsSmallTranslate n h)
    (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
    (hz : F.z ∉ circleSet F.lower ∪ circleSet (F.family A n h))
    (hZ : Manifold3.IsRationalHomologySphere (𝓡 3) Z)
    (hN : (hh₀.diagram hd ∅ hA₀ F.z hz₀).IsDiagramOf oZ)
    (lift : (hh₀.diagram hd ∅ hA₀ F.z hz₀).Generator → (hh.diagram hd A hA F.z hz).Generator)
    (hlift : ∀ x, IsTorsionAt (hh.diagram hd A hA F.z hz) (lift x))
    (hinj : ∀ x y, lift y ∈ part (hh.diagram hd A hA F.z hz) (lift x) →
      y ∈ part (hh₀.diagram hd ∅ hA₀ F.z hz₀) x)
    {D : AnalyticDiagram o} (hdd : D.genus + 1 - 1 = d) {e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (he : IsOrientationPreservingOn e univ)
    (hl : range (fun i => range (e ∘ F.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (e ∘ F.family A n h i)) = range (range ∘ D.upper)) :
    (∀ x, IsTorsionAt (hh.diagram hd A hA F.z hz) x →
      ∃ y, x ∈ part (hh.diagram hd A hA F.z hz) (lift y)) ∧
    ∀ {s : Manifold.VectorFieldClass (𝓡 3) Y}, (∀ P : D.Surface → ℤ,
      IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) {D.basepoint} P →
        HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
          (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s (2 * P (e F.z))) →
      ∃ y r, (lift y).1 = SymmetricProductSpace.mk r ∧ ∃ y' ∈ D.spinGenerators s,
        y'.1 = SymmetricProductSpace.mk fun i => e (r (Fin.cast hdd i)) := by
  classical
  obtain ⟨hdet, rep, hrep⟩ :=
    exists_parts_of_isRationalHomologySphere hZ (P := hh₀.diagram hd ∅ hA₀ F.z hz₀) rfl hN
  obtain rfl : D.genus = d := by omega
  have he' := fun x => he x (mem_univ x)
  obtain ⟨-, hla, hub, -⟩ := isAttachingFamily_diagram D
  have hez : e F.z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    show e F.z ∉ circleSet D.lower ∪ circleSet D.upper
    rw [Transport.circleSet_eq_image hl, Transport.circleSet_eq_image hu, ← image_union]
    exact fun h => hz (e.injective.mem_set_image.1 h)
  obtain ⟨σ, τ, εa, εb, hread⟩ := exists_units_intersectionMatrix_read he'
    F.lower_isSmoothEmbedding
    (fun j => F.isSmoothEmbedding_family A n (hh.contDiff j) (hh.periodic j)
      (hh.abs_lt j))
    hla.1 hub.1 hla.2.1 hub.2.1 hl hu
  -- the generators
  have hhd : 0 < D.genus + 1 - 1 := hd
  let D' := (pointed D hhd).atPoint rfl hez
  obtain ⟨G, hG, hGr⟩ := exists_generatorMap (D := hh.diagram hd A hA F.z hz) (D' := D') (e := e)
    ⟨he, hl, hu, by
      show e '' range (fun _ : Fin 1 => F.z) = range fun _ : Fin 1 => e F.z
      rw [range_const, range_const, image_singleton]⟩ rfl
  have hpart (x y : D.Generator) : y ∈ part (pointed D hhd) x ↔ y ∈ part D' x :=
    (mem_part_iff (D := pointed D hhd) rfl).trans (mem_part_iff (D := D') rfl).symm
  -- the columns
  set M₀ := intersectionMatrix F.lower (F.family ∅ n₀ h₀) with hM₀
  set K : Finset (Fin D.genus) := A.image fun q => τ (F.idx q) with hK
  set C : Matrix (Fin D.genus) (Fin D.genus) ℤ := diagonal (fun i => (εa (σ.symm i) : ℤ)) *
    M₀.submatrix σ.symm τ.symm * diagonal fun j => (εb (τ.symm j) : ℤ) with hC
  have hCdet : C.det.natAbs = M₀.det.natAbs := by
    have hunit : ∀ (ε : Fin D.genus → ℤˣ) (π : Equiv.Perm (Fin D.genus)),
        (∏ i, (ε (π i) : ℤ)).natAbs = 1 := fun ε π => by
      rw [← Units.coe_prod]
      exact Int.units_natAbs _
    rw [hC, det_mul, det_mul, det_diagonal, det_diagonal, Int.natAbs_mul, Int.natAbs_mul, hunit,
      hunit, one_mul, mul_one]
    exact Int.natAbs_eq_natAbs_iff.2
      (abs_eq_abs.1 (abs_det_submatrix_equiv_equiv σ.symm τ.symm M₀))
  have hread' : ∀ (u : Fin D.genus → ℤ) i, (intersectionMatrix D.lower D.upper *ᵥ u) (σ i) =
      εa i * (intersectionMatrix F.lower (F.family A 0 0) *ᵥ fun j => εb j * u (τ j)) i :=
      fun u i => by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine (Equiv.sum_comp τ fun j : Fin D.genus =>
      intersectionMatrix D.lower D.upper (σ i) j * u j).symm.trans ?_
    exact Finset.sum_congr rfl fun j _ => by
      rw [hread, F.intersectionMatrix_family hh]
      ring
  have hM : ∀ w, ∃ w', (∀ k ∈ K, w' k = 0) ∧
      intersectionMatrix D.lower D.upper *ᵥ w = intersectionMatrix D.lower D.upper *ᵥ w' :=
      fun w => by
    obtain ⟨w', hw', hww⟩ := F.exists_mulVec_family_eq A fun j => εb j * w (τ j)
    refine ⟨fun j => εb (τ.symm j) * w' (τ.symm j), fun j hj => ?_, funext fun i => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
      simp [hw' q hq]
    · obtain ⟨i, rfl⟩ := σ.surjective i
      simp only [hread', Equiv.symm_apply_apply, ← mul_assoc, Int.units_mul_self, ← Units.val_mul,
        Units.val_one, one_mul, hww]
  have hCM : ∀ i, ∀ j ∉ K, C i j = intersectionMatrix D.lower D.upper i j := fun i j hj => by
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := τ.surjective j
    rw [hread, hC]
    simp only [mul_diagonal, diagonal_mul, submatrix_apply, Equiv.symm_apply_apply]
    rw [hM₀, F.intersectionMatrix_family hh, F.intersectionMatrix_family hh₀,
      intersectionMatrix_apply, intersectionMatrix_apply, F.family_zero_of_notMem (A := A)
        fun q hq e => hj (Finset.mem_image.2 ⟨q, hq, congrArg τ e⟩)]
    ring
  have hC0 : C.det ≠ 0 := Int.natAbs_ne_zero.1 (hCdet ▸ Int.natAbs_ne_zero.2 hdet)
  have hrep' : ∀ i, IsTorsionAt D' (G (lift (rep i))) := fun i m hm =>
    hlift _ m ((hG _ _ _).1 hm)
  have hinj' : ∀ i j, G (lift (rep j)) ∈ part (pointed D hhd) (G (lift (rep i))) → i = j :=
    fun i j hij => by
      obtain ⟨m, hm⟩ := (hpart _ _).1 hij
      exact hrep i j (hinj _ _ ⟨m, (hG _ _ _).1 hm⟩)
  have hcard : C.det.natAbs ≤ Nat.card (Fin M₀.det.natAbs) := by rw [hCdet, Nat.card_fin]
  refine ⟨fun x hx => ?_, fun hs => ?_⟩
  · obtain ⟨i, hi⟩ := exists_mem_part_of_torsion_parts D hhd K C hC0 hM hCM hcard _ hez hrep' hinj'
      (x := G x) fun m hm => hx m ((hG _ _ _).1 hm)
    obtain ⟨m, hm⟩ := (hpart _ _).1 hi
    exact ⟨rep i, m, (hG _ _ _).1 hm⟩
  · obtain ⟨i, hi⟩ := exists_mem_spinGenerators_of_torsion_parts D hhd K C hC0 hM hCM hcard _ hez
      hrep' hinj' hs
    obtain ⟨r, hr⟩ := SymmetricProductSpace.mk_surjective (lift (rep i)).1
    exact ⟨rep i, r, hr.symm, _, hi, hGr _ r hr.symm⟩

end FloerTheory.TorsionNonvanishing.WindFrame

end

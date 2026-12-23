/-
Equal volume systems of horoballs: areas of the cusp tori, scaling, existence.
-/
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.HoroballVolume

/-!
# Equal volume systems

The volume of a horoball neighbourhood of a cusp is half the area of its torus and falls with the
square of the height of the horoball. So a system of horoballs, shrunk to the heights `c i`, is
of equal volume exactly when the areas of the tori divided by the squares of the heights agree,
and every cusped structure with a horoball system has one of equal volume.

## Main results

* `Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem.horoballVolume_eq`: half the area.
* `Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem.horoballVolume_mul_dilationMatrix`:
  the height `c` divides the volume by `c²`.
* `Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem.isEqualVolumeSystem_iff`.
* `Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem.exists_isEqualVolumeSystem`.
-/

noncomputable section

open Matrix Set Complex ComplexConjugate MeasureTheory

namespace Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {g : Fin k → SpecialLinearGroup (Fin 2) ℂ}

theorem image_horoball_inter_subset (hg : B.IsHoroballSystem g) {i : Fin k}
    {U : Set UpperHalfSpace} (hU : U ⊆ horoball (g i)) :
    ∀ γ ∈ S.Γ, (γ '' U ∩ U).Nonempty → γ ∈ Subgroup.closure
      {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := fun γ hγ hne =>
  have hsub : U ⊆ closedHoroball (g i) :=
    hU.trans (image_mono fun p (hp : 1 < p.t) => show 1 ≤ p.t from hp.le)
  (hg.2.1 i i γ hγ (hne.mono (inter_subset_inter (image_mono hsub) hsub))).2

/-- The neighbourhood of the `i`-th cusp has half the area of its torus as its volume, and at the
height `c ≥ 1` this divided by `c²`. -/
theorem horoballVolume_mul_dilationMatrix_eq (hg : B.IsHoroballSystem g) (i : Fin k) {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift a p)
    (hl : ∀ p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift b p)
    {c : ℝ} (hc : 1 ≤ c) :
    S.horoballVolume (g i * dilationMatrix c (one_pos.trans_le hc)) =
      ENNReal.ofReal (|(conj a * b).im| / (2 * c ^ 2)) := by
  have hc0 : 0 < c := one_pos.trans_le hc
  have hsub : horoball (g i * dilationMatrix c hc0) ⊆ horoball (g i) := by
    rw [horoball_mul_dilationMatrix]
    exact image_mono fun p hp => hc.trans_lt hp
  refine (iSup_volume_horoball_eq S (linearIndependent_pair_div hab hc0.ne') (B.meridian i).2
    (B.longitude i).2 (apply_mul_dilationMatrix_smul hm _ _) (apply_mul_dilationMatrix_smul hl _ _)
    (hg.image_horoball_inter_subset hsub)).trans (congrArg ENNReal.ofReal ?_)
  have e : conj (a / (c : ℂ)) * (b / c) = ((1 / c ^ 2 : ℝ) : ℂ) * (conj a * b) := by
    rw [map_div₀, Complex.conj_ofReal]
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / c ^ 2)]
  ring

/-- The neighbourhood of the `i`-th cusp has half the area of its torus as its volume. -/
theorem horoballVolume_eq (hg : B.IsHoroballSystem g) (i : Fin k) {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift a p)
    (hl : ∀ p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift b p) :
    S.horoballVolume (g i) = ENNReal.ofReal (|(conj a * b).im| / 2) :=
  iSup_volume_horoball_eq S hab (B.meridian i).2 (B.longitude i).2 hm hl
    (hg.image_horoball_inter_subset subset_rfl)

/-- The horoball of height `c ≥ 1` bounds the volume of the horoball divided by `c²`. -/
theorem horoballVolume_mul_dilationMatrix (hg : B.IsHoroballSystem g) (i : Fin k) {c : ℝ}
    (hc : 1 ≤ c) :
    S.horoballVolume (g i * dilationMatrix c (one_pos.trans_le hc)) =
      S.horoballVolume (g i) / ENNReal.ofReal (c ^ 2) := by
  obtain ⟨a, b, hab, hm, hl⟩ := hg.1 i
  have hc0 : 0 < c := one_pos.trans_le hc
  rw [hg.horoballVolume_mul_dilationMatrix_eq i hab hm hl hc, hg.horoballVolume_eq i hab hm hl,
    ← ENNReal.ofReal_div_of_pos (by positivity), div_div]

/-- Horoballs of heights above one in the coordinates of a horoball system form a horoball
system. -/
theorem mul_dilationMatrix (hg : B.IsHoroballSystem g) (c : Fin k → ℝ) (hc : ∀ i, 1 < c i) :
    B.IsHoroballSystem fun i => g i * dilationMatrix (c i) (one_pos.trans (hc i)) := by
  choose a b hab hm hl using hg.1
  obtain ⟨K, hK, hcov⟩ := hg.2.2
  have hsub : ∀ i, horoball (g i) ⊆ closedHoroball (g i) := fun i =>
    image_mono fun p (hp : 1 < p.t) => show 1 ≤ p.t from hp.le
  exact S.closed_cusps_mul_dilationMatrix hab hm hl
    (fun i j γ hγ hne => hg.2.1 i j γ hγ
      (hne.mono (inter_subset_inter (image_mono (hsub i)) (hsub j)))) hK hcov c hc

/-- A horoball system shrunk to the heights `c i` is of equal volume exactly when the areas of
the tori of its cusps are proportional to the squares of the heights. -/
theorem isEqualVolumeSystem_iff (hg : B.IsHoroballSystem g) {a b : Fin k → ℂ}
    (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (b i) p)
    (c : Fin k → ℝ) (hc : ∀ i, 1 < c i) :
    S.IsEqualVolumeSystem (fun i => g i * dilationMatrix (c i) (one_pos.trans (hc i))) ↔
      ∀ i j, |(conj (a i) * b i).im| / c i ^ 2 = |(conj (a j) * b j).im| / c j ^ 2 := by
  have key : ∀ i j,
      S.horoballVolume (g i * dilationMatrix (c i) (one_pos.trans (hc i))) =
          S.horoballVolume (g j * dilationMatrix (c j) (one_pos.trans (hc j))) ↔
        |(conj (a i) * b i).im| / c i ^ 2 = |(conj (a j) * b j).im| / c j ^ 2 := fun i j => by
    have h : ∀ i, S.horoballVolume (g i * dilationMatrix (c i) (one_pos.trans (hc i))) =
        ENNReal.ofReal (|(conj (a i) * b i).im| / c i ^ 2 / 2) := fun i => by
      rw [hg.horoballVolume_mul_dilationMatrix_eq i (hab i) (hm i) (hl i) (hc i).le]
      congr 1
      ring
    rw [h, h, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
    exact div_left_inj' two_ne_zero
  exact ⟨fun h i j => (key i j).1 (h.2 i j),
    fun h => ⟨⟨B, hg.mul_dilationMatrix c hc⟩, fun i j => (key i j).2 (h i j)⟩⟩

/-- Every structure with a horoball system has one of equal volume, got by changing the heights
cusp by cusp. -/
theorem exists_isEqualVolumeSystem (hg : B.IsHoroballSystem g) :
    ∃ (c : Fin k → ℝ) (hc : ∀ i, 1 < c i),
      S.IsEqualVolumeSystem fun i => g i * dilationMatrix (c i) (one_pos.trans (hc i)) := by
  choose a b hab hm hl using hg.1
  set A : Fin k → ℝ := fun i => |(conj (a i) * b i).im| with hAdef
  have hA : ∀ i, 0 < A i := fun i => abs_pos.2 (by
    have := re_mul_im_sub_im_mul_re_ne_zero (hab i)
    simpa [Complex.mul_im, sub_eq_add_neg, add_comm] using this)
  obtain ⟨m, hm0, hmA⟩ : ∃ m > 0, ∀ i, m ≤ A i := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i₀, -, h⟩ := Finset.exists_min_image Finset.univ A Finset.univ_nonempty
      exact ⟨A i₀, hA i₀, fun i => h i (Finset.mem_univ i)⟩
  have hc : ∀ i, 1 < 2 * √(A i / m) := fun i => by
    have : 1 ≤ √(A i / m) := Real.one_le_sqrt.2 ((one_le_div hm0).2 (hmA i))
    linarith
  refine ⟨_, hc, (hg.isEqualVolumeSystem_iff hab hm hl _ hc).2 fun i j => ?_⟩
  have h : ∀ i, A i / (2 * √(A i / m)) ^ 2 = m / 4 := fun i => by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [(hA i).ne']
    ring
  exact (h i).trans (h j).symm

end Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem

end

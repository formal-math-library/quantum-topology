import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.DualCurveComplement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.Model
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.RimCurve
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Generation

/-!
# Generation on the standard surface

The curves of Wajnryb's configuration on the standard surface are smooth and cross in Humphries'
pattern, so the left-handed twists about them generate the mapping class group.

## Main results

* `FurtherProofs.DInvariant.Canon.StandardSurface.isHumphriesSystem_stdCurve`
* `FurtherProofs.DInvariant.Canon.StandardSurface.exists_isDehnTwist_stdCurve`
* `FurtherProofs.DInvariant.Canon.StandardSurface.closure_twists_stdCurve_eq_top`
-/

noncomputable section

open Set Function

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon _root_.Canon.StandardSurface

open FurtherProofs.DInvariant

open HandlebodyProfile RegularFunction

open Canon.Skein.Torus (planeManifoldOrientation planeOrientation)

variable {g : ℕ}

/-- Each curve of the configuration is the middle line of a positive band. -/
theorem exists_positiveBand_stdCurve (hg : 2 ≤ g) {n : ℕ} (hn : n ≤ 2 * g) :
    ∃ (e : ℝ × ℝ → Surface g) (_ : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g) e ∧
      (range fun x : ℝ => e (x, 0)) = stdCurve g n := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact ⟨_, isAnnularBand_holesBand (by norm_num) hg,
      isOrientationPreserving_holesBand (by norm_num) hg, rfl⟩
  rcases stdCurve_cases g h with ⟨k, rfl, e⟩ | ⟨k, hk, rfl, e⟩
  · obtain ⟨a, ha⟩ := exists_smooth_rimCircle g k
    obtain ⟨b, hb, hcore, hpos⟩ := a.exists_band (StandardCollar.orientation g) planeOrientation
    exact ⟨b, hb, hpos, (congrArg range (funext hcore)).trans (ha.trans e.symm)⟩
  · obtain ⟨b, hb, hpos, -, hcore, -⟩ := exists_gapTwist (g := g) (k := k) (by omega) hk
    exact ⟨b, hb, hpos, hcore.trans e.symm⟩

/-- The curves of the configuration form a Humphries system. -/
theorem isHumphriesSystem_stdCurve (hg : 2 ≤ g) :
    _root_.Surface.IsHumphriesSystem g (stdCurve g) := by
  have : ConnectedSpace (Surface g) := (closedOriented g).isOfType.connectedSpace
  have hS : ∀ x : Surface g, ∃ e : OpenPartialHomeomorph (Surface g) ℂ, x ∈ e.source := fun x =>
    let ⟨Φ, hx⟩ := exists_complexChart x; ⟨Φ.toOpenPartialHomeomorph, hx⟩
  have hle : ∀ i ∈ _root_.Surface.humphriesIndices g, i ≤ 2 * g := fun i hi => by
    rw [_root_.Surface.humphriesIndices, if_pos hg, Finset.mem_range] at hi
    omega
  have hchain := isCurveChain_stdCurve (g := g) hg
  have hsucc : ∀ i, 1 ≤ i → i + 1 ≤ 2 * g →
      _root_.Surface.CrossOnce (stdCurve g i) (stdCurve g (i + 1)) := fun i h1 h2 => by
    have h := hchain.crossOnce ⟨i - 1, by omega⟩ ⟨i, by omega⟩ (by show i = i - 1 + 1; omega)
    simp only [show i - 1 + 1 = i by omega] at h
    exact h
  have hfar : ∀ i j, 1 ≤ i → i + 1 < j → j ≤ 2 * g →
      Disjoint (stdCurve g i) (stdCurve g j) := fun i j h1 h2 h3 => by
    have h := hchain.disjoint ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ (by simp; omega)
    simp only [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at h
    exact h
  have hmeet : ∀ i j, i ≤ 2 * g → j ≤ 2 * g → _root_.Surface.humphriesMeets i j →
      _root_.Surface.CrossOnce (stdCurve g i) (stdCurve g j) := by
    rintro i j hi hj (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hsucc i h1 hj, (hsucc j h1 hi).symm, crossOnce_stdCurve_zero hg,
      (crossOnce_stdCurve_zero hg).symm]
  refine ⟨fun i hi => ?_, fun i hi j hj h => hmeet i j (hle i hi) (hle j hj) h,
    fun i hi j hj hij h => ?_⟩
  · have hi' := hle i hi
    obtain ⟨j, hj, hij⟩ : ∃ j ≤ 2 * g, _root_.Surface.humphriesMeets i j := by
      simp only [_root_.Surface.humphriesMeets]
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact ⟨4, by omega, by simp⟩
      rcases lt_or_eq_of_le hi' with h' | h'
      · exact ⟨i + 1, by omega, .inl ⟨h, rfl⟩⟩
      · exact ⟨i - 1, by omega, .inr (.inl ⟨by omega, by omega⟩)⟩
    have hsc := isSimpleClosedCurve_stdCurve hg hi'
    have hx := hmeet i j hi' hj hij
    have hsc' := isSimpleClosedCurve_stdCurve hg hj
    refine ⟨hsc, ?_, Surface.isPreconnected_compl_of_crossOnce hS hsc hsc' hx⟩
    obtain ⟨φ, -, -, hφ, -⟩ := hx
    refine ⟨φ (0, 1), fun hm => ?_⟩
    have : ((0 : ℝ), (1 : ℝ)) ∈ φ ⁻¹' stdCurve g i := hm
    rw [hφ] at this
    exact one_ne_zero (this : (1 : ℝ) = 0)
  · have hi' := hle i hi
    have hj' := hle j hj
    simp only [_root_.Surface.humphriesMeets, not_or] at h
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact disjoint_stdCurve_zero hg (by omega) (by omega) hj'
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact (disjoint_stdCurve_zero hg hi0 (by omega) hi').symm
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact hfar i j hi0 (by omega) hj'
    · exact (hfar j i hj0 (by omega) hi').symm

/-- Each curve of the configuration has a Dehn twist. -/
theorem exists_isDehnTwist_stdCurve (hg : 2 ≤ g) {n : ℕ} (hn : n ≤ 2 * g) :
    ∃ τ, _root_.Surface.IsDehnTwist (leftOrientation g) ∅ (stdCurve g n) τ := by
  obtain ⟨e, he, hpos, hcore⟩ := exists_positiveBand_stdCurve hg hn
  rw [← hcore]
  exact _root_.Surface.exists_isDehnTwist_of_band (leftOrientation g) he
    (by rw [toOther_leftOrientation]; exact hpos) (disjoint_empty _)

/-- **Generation.** Left-handed twists about the curves of the configuration generate the mapping
class group of the standard surface. -/
theorem closure_twists_stdCurve_eq_top (hg : 2 ≤ g)
    {T : Fin (2 * g + 1) → _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g))}
    (hT : ∀ i : Fin (2 * g + 1),
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (stdCurve g i) (T i)) :
    Subgroup.closure (range T) = ⊤ := by
  have hmem : ∀ i, i ∈ _root_.Surface.humphriesIndices g ↔ i < 2 * g + 1 := fun i => by
    rw [_root_.Surface.humphriesIndices, if_pos hg, Finset.mem_range]
  have hex : ∀ i ∈ _root_.Surface.humphriesIndices g, ∃ τ,
      _root_.Surface.IsDehnTwist (leftOrientation g) ∅ (stdCurve g i) τ := fun i hi =>
    exists_isDehnTwist_stdCurve hg (Nat.lt_succ_iff.1 ((hmem i).1 hi))
  let T' : ℕ → _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)) := fun i =>
    T (Fin.ofNat _ i)
  have h := (closedOriented g).closure_leftTwists_eq_top (by omega)
    (isHumphriesSystem_stdCurve hg) hex (T := T') fun i hi => by
      have := hT (Fin.ofNat _ i)
      rwa [Fin.val_ofNat, Nat.mod_eq_of_lt ((hmem i).1 hi)] at this
  refine top_le_iff.1 (h ▸ Subgroup.closure_mono ?_)
  rintro _ ⟨i, -, rfl⟩
  exact mem_range_self _

end FurtherProofs.DInvariant.Canon.StandardSurface

end

/-
The winding diagrams of the large surgeries are official triple diagrams of surgeries.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple
import Canon.Lemmas.Links2.SmallTranslate.SineGraph
import Canon.Lemmas.Links2.Proofs.WindingTriple.WindingFamily
import Canon.Lemmas.Links2.WindingTriple.Positive

/-!
# Winding frames

The proof of the large surgery formula starts with a frame: bands about the upper circles of a
diagram of the knot, and a longitude across the band of the meridian.  The middle half of this band
is an official winding region.  In the families of the frame the longitude, wound or not, and small
translates of the other circles take the place of the upper circles.  These are official winding
families.  With reversed circles the region is positive, and the triple diagrams of the frame are
official triple diagrams of surgeries.

## Main definitions

* `Published2.Links.WindingTriple.frameRegion`: the winding region of a frame.
* `Published2.Links.WindingTriple.surgeryTriple`: the triple diagrams of a frame.

## Main results

* `Published2.Links.WindingTriple.isWindingFamily_longFamily_iff`: the family with the longitude.
* `Published2.Links.WindingTriple.isWindingFamily_winding_iff`: the family with the wound longitude.
* `Published2.Links.WindingTriple.isPositive_reverse_frameRegion`: the orientation.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open Published2.WindingTriple Published2.Links.DehnTwist
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Published2.Links.WindingTriple

attribute [local instance] SmoothEmbedding.isManifold_real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

/-- The middle half of the band of the meridian. -/
def frameBand : Published2.DehnTwist.AnnularBand 𝓘(ℝ, ℂ) S :=
  partOfBand (F.isBand F.μ) (r := 1 / 2) (by norm_num) (by norm_num)

/-- The middle half in the coordinates of the band. -/
theorem frameBand_exp (θ : ℝ) (t : Icc (0 : ℝ) 1) :
    ∃ τ : ℝ, |τ| ≤ 1 / 2 ∧ frameBand F (Circle.exp θ, t) = F.band F.μ (θ, τ) :=
  ⟨_, by rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2],
    partOfBand_exp (F.isBand F.μ) _ _ θ t⟩

/-- The common points of a set with the middle half, when they form radii. -/
theorem inter_range_frameBand {A : Set S} {Z : Set Circle}
    (h : ∀ θ τ : ℝ, |τ| < 1 → (F.band F.μ (θ, τ) ∈ A ↔ Circle.exp θ ∈ Z)) :
    A ∩ range (frameBand F) = frameBand F '' (Z ×ˢ univ) := by
  have key : ∀ p, frameBand F p ∈ A ↔ p.1 ∈ Z := fun ⟨z, t⟩ => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨τ, hτ, e⟩ := frameBand_exp F θ t
    rw [e, h θ τ (hτ.trans_lt (by norm_num))]
  ext x
  constructor
  · rintro ⟨hx, p, rfl⟩
    exact ⟨p, ⟨(key p).1 hx, mem_univ _⟩, rfl⟩
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨(key p).2 hp, mem_range_self p⟩

/-- **The winding region of a frame**: the middle half of the band of the meridian, with the
longitude of the frame. -/
def frameRegion : WindingRegion F.lower F.core where
  meridian := F.μ
  band := frameBand F
  longitude := F.long
  angle := Circle.exp F.s₀
  range_core := by
    refine congrArg range (funext fun z => ?_)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have h := partOfBand_exp (F.isBand F.μ) (r := 1 / 2) (by norm_num) (by norm_num) θ
      ⟨1 / 2, by norm_num, by norm_num⟩
    rw [show (1 / 2 : ℝ) * (2 * (1 / 2) - 1) = 0 by norm_num] at h
    exact h.trans (F.core_exp F.μ θ).symm
  disjoint_band j hj := disjoint_left.2 fun x ⟨p, hp⟩ ⟨u, hu⟩ => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    obtain ⟨τ, hτ, e⟩ := frameBand_exp F θ p.2
    obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
    rw [hθ] at e
    exact hj (F.band_disjoint j F.μ (s, 0) (θ, τ) (by simp) (hτ.trans_lt (by norm_num))
      (hs.symm.trans (hu.trans (hp.symm.trans e))))
  exists_inter_band i := ⟨{v | F.core F.μ v ∈ range (F.lower i)},
    ((finite_crossings F.isCurveFamily_lower F.isCurveFamily_core F.crosses_lower_core i
      F.μ).image Prod.snd).subset fun v ⟨u, hu⟩ => ⟨(u, v), hu, rfl⟩,
    inter_range_frameBand F fun θ τ hτ => by
      rw [(F.isRadial F.μ).mem_iff i (θ, τ) hτ, mem_ofPred_eq, F.core_exp,
        (F.isRadial F.μ).mem_iff i (θ, 0) (by simp)]⟩
  isSmoothEmbedding_longitude := F.isRadius.isSmoothEmbedding
  disjoint_longitude j hj := disjoint_left.2 fun x ⟨u, hu⟩ ⟨v, hv⟩ => by
    obtain ⟨s, -, hs⟩ := F.exists_core_eq j v
    exact F.long_notMem_band j (s, 0) u hj (by simp) (hu.trans (hv.symm.trans hs))
  longitude_inter_band := inter_range_frameBand F fun θ τ hτ => by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨-, k, hk⟩ := F.eq_of_long_eq hτ hu
      exact Circle.exp_eq_exp.2 ⟨k, by linarith [show θ - F.s₀ = k * (2 * π) from hk]⟩
    · intro h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp θ = Circle.exp F.s₀ from h)
      rw [hk, (F.isBand F.μ).periodic_int, ← F.isRadius.apply_exp τ hτ]
      exact mem_range_self _

/-- A family with the translates of the frame is a winding family when its circle for the meridian
is a winding curve.  The set to avoid may be any set that misses the other bands. -/
theorem isWindingFamily_iff_isWindingCurve {c : Fin d → Circle → S} {avoid : Set S} {n : ℤ}
    (hc : ∀ j ≠ F.μ, c j = F.longFamily j)
    (ha : ∀ j ≠ F.μ, ∀ p : ℝ × ℝ, |p.2| < 1 → F.band j p ∉ avoid) :
    (frameRegion F).IsWindingFamily avoid n c ↔ (frameRegion F).IsWindingCurve n (c F.μ) := by
  refine and_iff_left_of_imp fun h j hj => ?_
  have hlong : ∀ i ≠ F.μ, F.longFamily i = graphCircle (F.band i) fun t => 1 / 4 * Real.sin t :=
    fun i hi => (Function.update_of_ne hi _ _).trans (congrArg (graphCircle (F.band i))
      (funext fun t => (div_eq_inv_mul _ _).trans (by norm_num)))
  have key : ∀ p : ℝ × ℝ, |p.2| < 1 →
      F.band j p ∉ avoid ∪ ⋃ i ≠ j, (range (F.core i) ∪ range (c i)) := fun p hp hx => by
    rcases hx with hx | hx
    · exact ha j hj p hp hx
    · simp only [mem_iUnion] at hx
      obtain ⟨i, hi, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := hx
      · obtain ⟨s, -, hs⟩ := F.exists_core_eq i u
        exact hi (F.band_disjoint i j (s, 0) p (by simp) hp (hs.symm.trans hu))
      rcases eq_or_ne i F.μ with rfl | hi'
      · by_cases hb : F.band j p ∈ range (frameBand F)
        · obtain ⟨⟨z, t⟩, hz⟩ := hb
          obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
          obtain ⟨τ, hτ, e⟩ := frameBand_exp F θ t
          exact hj (F.band_disjoint j F.μ p (θ, τ) hp (hτ.trans_lt (by norm_num))
            (hz.symm.trans e))
        · obtain ⟨v, hv⟩ := (h.2.1.subset ⟨⟨u, hu⟩, hb⟩).1
          exact F.long_notMem_band j p v hj hp hv
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        have hs : |1 / 4 * Real.sin s| < 1 := by
          rw [abs_mul]
          norm_num
          linarith [Real.abs_sin_le_one s]
        rw [hc i hi', hlong i hi', graphCircle, Manifold.circleDescent_exp
          ((F.isBand i).periodic_graph fun s => by simp [Real.sin_add_two_pi])] at hu
        exact hi (F.band_disjoint i j _ p hs hp hu)
  rw [hc j hj, hlong j hj]
  exact ⟨SmallTranslate.isSmallTranslate_mul_sine (F.isBand j) (by norm_num) (by norm_num) key,
    SmallTranslate.isHamiltonianTranslate_mul_sine (F.isBand j) (by norm_num) (by norm_num) key⟩

/-- **The family with the longitude** of a frame is an official winding family, exactly for `0`
turns. -/
theorem isWindingFamily_longFamily_iff {avoid : Set S} {n : ℤ}
    (ha : ∀ j ≠ F.μ, ∀ p : ℝ × ℝ, |p.2| < 1 → F.band j p ∉ avoid) :
    (frameRegion F).IsWindingFamily avoid n F.longFamily ↔ n = 0 := by
  rw [isWindingFamily_iff_isWindingCurve F (fun _ _ => rfl) ha, WindingFrame.longFamily,
    Function.update_self]
  exact ⟨fun h => h.unique isWindingCurve_zero, fun h => h ▸ isWindingCurve_zero⟩

/-- **The winding family** of a frame with the numbers `a` and `b` is an official winding family,
exactly for `-(a + b + 1)` turns. -/
theorem isWindingFamily_winding_iff (a b : ℕ) {avoid : Set S} {n : ℤ}
    (ha : ∀ j ≠ F.μ, ∀ p : ℝ × ℝ, |p.2| < 1 → F.band j p ∉ avoid) :
    (frameRegion F).IsWindingFamily avoid n (F.winding a b) ↔ n = -(a + b + 1) := by
  rw [isWindingFamily_iff_isWindingCurve F (fun j hj => Function.update_of_ne hj _ _) ha,
    F.winding_self]
  exact isWindingCurve_windingCurve_iff (F.isBand F.μ) (by norm_num) (by norm_num) rfl F.isRadius
    WindingFrame.isMiddle le_rfl a b

/-- The bands of a frame are positive with the angle first, so its winding region is positive with
reversed circles. -/
theorem isPositive_reverse_frameRegion : (frameRegion F).reverse.IsPositive := by
  refine (frameRegion F).isPositive_reverse_iff.2 fun h => ?_
  have hp : ((1 / 2 : ℂ).im, (1 / 2 : ℂ).re - 1 / 2) = ((0 : ℝ), (0 : ℝ)) := by norm_num
  set L : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.band F.μ) (0, 0)
  have hG : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.band F.μ)
      ((1 / 2 : ℂ).im, (1 / 2 : ℂ).re - 1 / 2) L :=
    hp ▸ ((F.isBand F.μ).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hA : HasFDerivAt (fun z : ℂ => (z.im, z.re - 1 / 2))
      (Complex.imCLM.prod Complex.reCLM) (1 / 2 : ℂ) :=
    Complex.imCLM.hasFDerivAt.prodMk (Complex.reCLM.hasFDerivAt.sub_const _)
  have e : (fun z : ℂ => (frameRegion F).band (Circle.exp z.im, projIcc 0 1 zero_le_one z.re))
      =ᶠ[𝓝 (1 / 2)] F.band F.μ ∘ fun z : ℂ => (z.im, z.re - 1 / 2) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show (1 / 2 : ℂ).re ∈ Ioo (0 : ℝ) 1 by norm_num))] with z hz
    refine (partOfBand_exp (F.isBand F.μ) (r := 1 / 2) (by norm_num) (by norm_num) _ _).trans
      (congrArg (F.band F.μ) (Prod.ext rfl ?_))
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz)]
    dsimp only
    ring
  have h0 : 0 < (L.comp (Complex.imCLM.prod Complex.reCLM)).det :=
    ((hG.comp (1 / 2) hA.hasMFDerivAt).congr_of_eventuallyEq e).mfderiv ▸ h (1 / 2) (by norm_num)
  have h1 : 0 < signedArea (L (1, 0)) (L (0, 1)) := F.band_pos F.μ (0, 0) (by simp)
  rw [det_eq_im_conj_mul] at h0
  simp [signedArea] at h0 h1
  linarith

/-- **The triple diagrams of a frame** are official triple diagrams of surgeries, with the winding
region of the frame, its circles reversed, and `a + b + 1` turns. -/
def surgeryTriple {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (F : WindingFrame S d) (a b : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0) :
    SurgeryTriple (a + b + 1) where
  toMultiDiagram := F.tripleAt a b ht h0
  region := (frameRegion F).reverse
  isPositive := isPositive_reverse_frameRegion F
  isWindingFamily := by
    have h : (frameRegion F).IsWindingFamily (range (F.tripleAt a b ht h0).w) (-(a + b + 1))
        (F.winding a b) := by
      refine (isWindingFamily_winding_iff F a b fun j hj p hp => ?_).2 rfl
      rintro ⟨_, h⟩
      exact hj (F.band_disjoint j F.μ p (F.s₀, t) hp (ht.trans_lt (by norm_num)) h.symm)
    exact neg_neg (a + b + 1 : ℤ) ▸ h.reverse

end Published2.Links.WindingTriple

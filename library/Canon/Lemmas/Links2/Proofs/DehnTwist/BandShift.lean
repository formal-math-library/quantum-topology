/-
Twists in band coordinates with any shift as official Dehn twists.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.Links2.DehnTwist.Strip
import Canon.Lemmas.Links2.Proofs.DehnTwist.Twist
import Canon.Published2.DehnTwist.MappingClass

/-!
# Twists in band coordinates

The proofs on Heegaard Floer homology twist a surface in band coordinates `G (s, t)`, `s` modulo
`2π` and `|t| < 1`, by `G (s, t) ↦ G (s + h t, t)`. The shift `h` is any smooth function that takes
values in `2πℤ` for `|t| ≥ δ`, where `δ < 1`. The official Dehn twists along the closed parts of the
band are the twists with the monotone shifts `2π n f`, and every twist in band coordinates is
isotopic to an official Dehn twist, by the number of turns that the shift makes.

## Main results

* `Published2.Links.DehnTwist.bandShift_eq_twist_iff`: the shifts that give an official Dehn twist.
* `Published2.Links.DehnTwist.exists_mk_eq_twistClass`: the mapping class of a twist in band
  coordinates is the official class of a Dehn twist, for every shift.
-/

open Set Function
open scoped Manifold ContDiff
open FloerAnalysis.Isotopy (IsBand)
open FloerAnalysis.Surgery (IsShift bandShift)
open Surface.AnnulusExtension Surface.AnnulusSpin

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand Profile)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
  {G : ℝ × ℝ → S} (hG : IsBand G) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)

/-- The points of the closed part of a band are points of the band. -/
theorem exists_eq_partOfBand (p : Circle × Icc (0 : ℝ) 1) :
    ∃ q : ℝ × ℝ, |q.2| ≤ r ∧ G q = partOfBand hG hr hr1 p := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
  refine ⟨(θ, r * (2 * (p.2 : ℝ) - 1)), ?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith [p.2.2.1, p.2.2.2]
  · rw [← partOfBand_exp hG hr hr1, hθ]

/-- The points of a band at a height of the closed part are in the closed part. -/
theorem exists_partOfBand_eq {t : ℝ} (ht : |t| ≤ r) :
    ∃ u : Icc (0 : ℝ) 1, (u : ℝ) = (t / r + 1) / 2 ∧
      ∀ θ, partOfBand hG hr hr1 (Circle.exp θ, u) = G (θ, t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have h3 : -1 ≤ t / r := by rwa [le_div_iff₀ hr, neg_one_mul]
  have h4 : t / r ≤ 1 := (div_le_one hr).2 h2
  refine ⟨⟨(t / r + 1) / 2, by linarith, by linarith⟩, rfl, fun θ =>
    (partOfBand_exp hG hr hr1 θ _).trans (congrArg G (Prod.ext rfl ?_))⟩
  change r * (2 * ((t / r + 1) / 2) - 1) = t
  field_simp
  ring

/-- The official Dehn twist along the closed part of a band, in the coordinates of the band. -/
theorem twist_partOfBand (f : Profile) (n : ℤ) {θ t : ℝ} (ht : |t| < 1) :
    (partOfBand hG hr hr1).twist f n (G (θ, t)) =
      G (θ + 2 * Real.pi * n * f ((t / r + 1) / 2), t) := by
  by_cases htr : |t| ≤ r
  · obtain ⟨u, hu, hGu⟩ := exists_partOfBand_eq hG hr hr1 htr
    rw [← hGu, AnnularBand.twist_apply, ← hGu, ← hu]
    refine congrArg (partOfBand hG hr hr1) (Prod.ext ?_ rfl)
    change Circle.exp θ * Circle.exp (2 * Real.pi * f _) ^ n = Circle.exp _
    rw [← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 1
    ring
  · rw [AnnularBand.twist_apply_of_notMem]
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, f ((t / r + 1) / 2) = k := by
        obtain ⟨a, ha, hfa⟩ := f.eq_zero
        obtain ⟨b, hb, hfb⟩ := f.eq_one
        rcases lt_abs.1 (not_le.1 htr) with h | h
        · have h1 : 1 < t / r := (one_lt_div hr).2 h
          exact ⟨1, by rw [hfb _ (by linarith), Int.cast_one]⟩
        · have h1 : t / r < -1 := by rw [div_lt_iff₀ hr]; linarith
          exact ⟨0, by rw [hfa _ (by linarith), Int.cast_zero]⟩
      rw [hk, show θ + 2 * Real.pi * n * k = θ + (n * k : ℤ) * (2 * Real.pi) by push_cast; ring,
        hG.periodic_int]
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq, hqp⟩ := exists_eq_partOfBand hG hr hr1 p
      have h : q.2 = t := (hG.injective _ _ (hq.trans_lt hr1) ht (hqp.trans hp)).1
      exact htr (h ▸ hq)

/-- **The shifts that give an official Dehn twist.** The twist in band coordinates with the shift
`h` is the official Dehn twist by `n` turns along the closed part `|t| ≤ r` of the band, with angle
function `f`, exactly when `h` is `2π n f` up to multiples of `2π`, `f` being read on `[-r, r]`. -/
theorem bandShift_eq_twist_iff (f : Profile) (n : ℤ) (h : ℝ → ℝ) :
    bandShift G h = (partOfBand hG hr hr1).twist f n ↔ ∀ t, |t| < 1 →
      ∃ k : ℤ, h t = 2 * Real.pi * n * f ((t / r + 1) / 2) + k * (2 * Real.pi) := by
  constructor
  · intro H t ht
    have h1 := congrFun H (G (0, t))
    rw [hG.bandShift_apply h ht, twist_partOfBand hG hr hr1 f n ht] at h1
    obtain ⟨-, k, hk⟩ := hG.injective _ _ ht ht h1
    exact ⟨k, by linarith⟩
  · intro H
    funext x
    by_cases hx : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x
    · rw [FloerAnalysis.Surgery.bandShift_of_notMem h hx, AnnularBand.twist_apply_of_notMem]
      rintro ⟨p, hp⟩
      obtain ⟨q, hq, hqp⟩ := exists_eq_partOfBand hG hr hr1 p
      exact hx q (hq.trans_lt hr1) (hqp.trans hp)
    · push Not at hx
      obtain ⟨⟨θ, t⟩, ht, rfl⟩ := hx
      obtain ⟨k, hk⟩ := H t ht
      rw [hG.bandShift_apply h ht, twist_partOfBand hG hr hr1 f n ht, hk, ← add_assoc,
        hG.periodic_int]

/-- **The mapping class of a twist in band coordinates.**  For every shift `h`, the diffeomorphism
`IsBand.shiftDiffeomorph` preserves orientation, and its mapping class is the official class of the
Dehn twist along the band by the number of turns that `h` makes from `-1` to `1`. -/
theorem exists_mk_eq_twistClass (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) {δ : ℝ} {h : ℝ → ℝ}
    (hh : IsShift δ h) (hδ : δ < r) :
    ∃ (F : Surface.diffeoGroup o (∅ : Set S)) (n : ℤ),
      (F : S ≃ₜ S) = (hG.shiftDiffeomorph hh).toHomeomorph ∧ h 1 - h (-1) = n * (2 * Real.pi) ∧
        (QuotientGroup.mk F : Surface.Mod o (∅ : Set S)) =
          (partOfBand hG hr hr1).twistClass o (disjoint_empty _) n := by
  set b := partOfBand hG hr hr1
  set d := max δ 0
  have hd0 : 0 ≤ d := le_max_right _ _
  have hdr : d < r := max_lt hδ hr
  obtain ⟨k, hk⟩ := hh.period (-1) (by simpa using hh.lt_one.le)
  obtain ⟨l, hl⟩ := hh.period 1 (by simpa using hh.lt_one.le)
  have hconst : ∀ A : Set ℝ, IsPreconnected A → (∀ t ∈ A, δ ≤ |t|) → ∀ s ∈ A, ∀ t ∈ A, h s = h t :=
    fun A hA hAδ s hs t ht => hA.constant_of_mapsTo
      (T := (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ))
      ⟨inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi)))⟩
      hh.contDiff.continuous.continuousOn (fun u hu => by
        obtain ⟨m, hm⟩ := hh.period u (hAδ u hu)
        exact ⟨m, by rw [hm]; simp⟩) hs ht
  have hlow : ∀ t ≤ -d, h t = k * (2 * Real.pi) := fun t ht => by
    rw [← hk]
    refine hconst (Iic (-d)) isPreconnected_Iic (fun u hu => ?_) t ht _ ?_
    · rw [abs_of_nonpos (le_trans hu (by linarith))]
      linarith [le_max_left δ 0, show u ≤ -d from hu]
    · exact neg_le_neg (hdr.trans hr1).le
  have hhigh : ∀ t, d ≤ t → h t = l * (2 * Real.pi) := fun t ht => by
    rw [← hl]
    refine hconst (Ici d) isPreconnected_Ici (fun u hu => ?_) t ht _ (hdr.trans hr1).le
    rw [abs_of_nonneg (hd0.trans hu)]
    exact (le_max_left δ 0).trans hu
  obtain ⟨a, ha, hfa⟩ := stepProfile.eq_zero
  obtain ⟨c, hc, hfc⟩ := stepProfile.eq_one
  have hf := stepProfile.contDiff
  let Θ : ℝ → C(ℝ, ℝ) := fun τ => ⟨fun s => (1 - τ) * h (r * (2 * s - 1)) +
    τ * (k * (2 * Real.pi) + (l - k) * (2 * Real.pi * stepProfile s)), by
      have := hh.contDiff.continuous
      have := hf.continuous
      fun_prop⟩
  have hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => h (r * (2 * q.2 - 1)) :=
      hh.contDiff.comp (contDiff_const.mul ((contDiff_const.mul contDiff_snd).sub contDiff_const))
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => stepProfile q.2 := hf.comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul
      (contDiff_const.add (contDiff_const.mul (contDiff_const.mul h2))))
  have hdr' : d / r < 1 := (div_lt_one hr).2 hdr
  have hΘlow : ∀ τ s, s ≤ min a ((1 - d / r) / 2) → Circle.exp (Θ τ s) = 1 := fun τ s hs => by
    have h1 : r * (2 * s - 1) ≤ -d := by
      have h2 : 2 * s - 1 ≤ -(d / r) := by linarith [hs.trans (min_le_right _ _)]
      calc r * (2 * s - 1) ≤ r * -(d / r) := mul_le_mul_of_nonneg_left h2 hr.le
        _ = -d := by field_simp
    change Circle.exp ((1 - τ) * h (r * (2 * s - 1)) +
      τ * (k * (2 * Real.pi) + (l - k) * (2 * Real.pi * stepProfile s))) = 1
    rw [hlow _ h1, hfa s (hs.trans (min_le_left _ _)), show (1 - τ) * (k * (2 * Real.pi)) +
      τ * (k * (2 * Real.pi) + (l - k) * (2 * Real.pi * 0)) = k * (2 * Real.pi) by ring,
      Circle.exp_int_mul_two_pi]
  have hΘhigh : ∀ τ s, max c ((1 + d / r) / 2) ≤ s → Circle.exp (Θ τ s) = 1 := fun τ s hs => by
    have h1 : d ≤ r * (2 * s - 1) := by
      have h2 : d / r ≤ 2 * s - 1 := by linarith [(le_max_right _ _).trans hs]
      calc d = r * (d / r) := by field_simp
        _ ≤ r * (2 * s - 1) := mul_le_mul_of_nonneg_left h2 hr.le
    change Circle.exp ((1 - τ) * h (r * (2 * s - 1)) +
      τ * (k * (2 * Real.pi) + (l - k) * (2 * Real.pi * stepProfile s))) = 1
    rw [hhigh _ h1, hfc s ((le_max_left _ _).trans hs), show (1 - τ) * (l * (2 * Real.pi)) +
      τ * (k * (2 * Real.pi) + (l - k) * (2 * Real.pi * 1)) = l * (2 * Real.pi) by ring,
      Circle.exp_int_mul_two_pi]
  obtain ⟨F, hF, hFs, hFb, hFo⟩ := exists_rotation_family o b.isEmbedding.injective b.contMDiff
    b.bijective_mfderiv (disjoint_empty _) (lt_min ha (by linarith)) (max_lt hc (by linarith)) hΘ
    hΘlow hΘhigh
  refine ⟨⟨F 0, hF 0⟩, l - k, Homeomorph.ext fun x => ?_, by rw [hl, hk]; push_cast; ring, ?_⟩
  · change F 0 x = bandShift G h x
    by_cases hx : x ∈ range b
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
      have ht : |r * (2 * (p.2 : ℝ) - 1)| < 1 := by
        refine lt_of_le_of_lt ?_ hr1
        rw [abs_le]
        constructor <;> nlinarith [p.2.2.1, p.2.2.2]
      have hp : b p = G (θ, r * (2 * (p.2 : ℝ) - 1)) := by
        rw [← partOfBand_exp hG hr hr1, hθ]
      refine (hFb 0 p).trans ?_
      rw [hp, hG.bandShift_apply h ht, ← partOfBand_exp hG hr hr1]
      refine congrArg b (Prod.ext ?_ rfl)
      change p.1 * Circle.exp ((1 - 0) * h (r * (2 * (p.2 : ℝ) - 1)) + 0 * _) = Circle.exp (θ + h _)
      rw [← hθ, ← Circle.exp_add, sub_zero, one_mul, zero_mul, add_zero]
    · refine (hFo 0 x hx).trans (hG.bandShift_eq_self hh fun q hq hqx => hx ?_).symm
      obtain ⟨u, -, hu⟩ := exists_partOfBand_eq hG hr hr1 (hq.trans hδ).le
      exact ⟨_, (hu q.1).trans hqx⟩
  · rw [← AnnularBand.mk_twistDiffeo (f := stepProfile)]
    refine Surface.Mod.mk_eq_mk_iff.2 ⟨F, hF, hFs, rfl, AnnularBand.eq_twist (fun p => ?_) (hFo 1)⟩
    rw [hFb]
    refine congrArg b (Prod.ext ?_ rfl)
    change p.1 * Circle.exp ((1 - 1) * h (r * (2 * (p.2 : ℝ) - 1)) +
      1 * (k * (2 * Real.pi) + (l - k) * (2 * Real.pi * stepProfile p.2))) =
      p.1 * Circle.exp (2 * Real.pi * stepProfile p.2) ^ (l - k)
    rw [← Circle.exp_intCast_mul, sub_self, zero_mul, zero_add, one_mul, Circle.exp_add,
      Circle.exp_int_mul_two_pi, one_mul]
    push_cast
    rfl

end Published2.Links.DehnTwist

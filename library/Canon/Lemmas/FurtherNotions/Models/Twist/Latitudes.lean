/-
Links of latitudes of a great sphere with any framings.
-/
import Canon.Lemmas.Knot.RigidFamily
import Canon.Lemmas.Lasagna.Twist.Winding.Separate
import Canon.Lemmas.FurtherNotions.Models.Twist.SplitUnion
import Canon.Lemmas.FurtherNotions.Models.Twist.UnlinkBase
import Canon.Models.StatementNotions.DotSlide.Cut

/-!
# Latitudes with any framings

A rotation carries a great sphere of the three-sphere with its axis to the standard one.  A
latitude of this one is, seen from its centre, a great circle, on which every framing is ignored,
and the highest of finitely many latitudes lies off a chart ball that holds the others.  So every
framing of a link of latitudes is ignored.

## Main results

* `Lasagna.exists_sphereRotation`: the rotation.
* `Lasagna.Theory.ignoresFraming_roundUnknot`: the round unknot.
* `Lasagna.Theory.HasUnlinkValues.ignoresFraming_of_latitudes`: links of latitudes.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Set Function Module
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The end of a smooth path of rotations. -/
private theorem exists_of_path {R : ℝ → E4 ≃ₗᵢ[ℝ] E4} (h0 : R 0 = LinearIsometryEquiv.refl ℝ E4)
    (hR : ContDiff ℝ ∞ fun q : ℝ × E4 => R q.1 q.2) :
    ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl g ∧
      ∀ p : S3, (g p : E4) = R 1 p := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun s =>
    { toEquiv := Manifold.sphereEquiv (R s)
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) (R s)).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3) (R s).symm).of_le le_top }
  refine ⟨Ψ 1, .of_family (Ψ := Ψ) ?_ (fun x => Subtype.ext ?_) fun _ => rfl, fun _ => rfl⟩
  · exact (hR.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere _
  · show R 0 x = x
    rw [h0]
    rfl

/-- **Rotations to the last two axes.**  An isotopy of the sphere carries an orthonormal pair to
the vectors of the last two axes. -/
theorem exists_sphereRotation {u v : E4} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl g ∧
      ∀ p : S3, (g p : E4) 2 = ⟪v, p⟫ ∧ (g p : E4) 3 = ⟪u, p⟫ := by
  have h1 : ∀ i : Fin 4, ‖(EuclideanSpace.single i (1 : ℝ) : E4)‖ = 1 := by simp
  have h2 : ∀ i j : Fin 4, i ≠ j →
      ⟪(EuclideanSpace.single i (1 : ℝ) : E4), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  obtain ⟨R, hR0, hRv, hR, -, -⟩ := InnerProductGeometry.exists_rotation_path_fixing (h1 2) hv
    (h1 0) (h2 2 0 (by decide))
  obtain ⟨Q, hQ0, hQu, hQ, -, hfix⟩ := InnerProductGeometry.exists_rotation_path_fixing
    (p := R 1 u) (h1 3) (by rw [LinearIsometryEquiv.norm_map, hu]) (h1 0) (h2 3 0 (by decide))
  obtain ⟨g, hg, hgR⟩ := exists_of_path hR0 hR
  obtain ⟨h, hh, hhQ⟩ := exists_of_path hQ0 hQ
  have hQv : Q 1 (R 1 v) = EuclideanSpace.single 2 1 := by
    rw [hRv]
    exact hfix _ (h2 3 2 (by decide)) (by rw [← hRv, LinearIsometryEquiv.inner_map_map, huv])
      (h2 0 2 (by decide)) 1
  have hcoord : ∀ (p : S3) (i : Fin 4),
      ((g.trans h) p : E4) i = ⟪EuclideanSpace.single i (1 : ℝ), Q 1 (R 1 p)⟫ := fun p i => by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, ← hgR, ← hhQ]
    rfl
  refine ⟨g.trans h, hg.trans hh, fun p => ⟨?_, ?_⟩⟩
  · rw [hcoord, ← hQv, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  · rw [hcoord, ← hQu, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

/-- The points of a chart ball in the great sphere `x₂ = 0` are those below a height. -/
private theorem norm_lt_iff_height {c : ℝ} (hc : |c| < 1) {y : Slice}
    (hy : (sliceChart y : E4) 2 = 0) :
    (‖y‖ < √((1 + c) / (1 - c)) ↔ (sliceChart y : E4) 3 < c) ∧
      (‖y‖ ≤ √((1 + c) / (1 - c)) ↔ (sliceChart y : E4) 3 ≤ c) := by
  obtain ⟨hc0, hc1⟩ := abs_lt.1 hc
  have hx : ∀ i, spaceOfSlice y i = ![y.1.re, y.1.im, y.2] i := fun i => by
    fin_cases i <;> rfl
  have hpos : 0 < ‖spaceOfSlice y‖ ^ 2 + 1 := by positivity
  rw [sliceChart, Knot.stereoInv_apply] at hy ⊢
  have h2 : y.2 = 0 := by
    simpa [hpos.ne', hx] using hy
  have hn : ‖spaceOfSlice y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three, hx, hx, hx, Prod.norm_def, h2, norm_zero,
      max_eq_left (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have h1 : 0 < 1 - c := by linarith
  simp only [Matrix.cons_val]
  rw [Real.lt_sqrt (norm_nonneg _), Real.le_sqrt (norm_nonneg _), lt_div_iff₀ h1, le_div_iff₀ h1,
    div_lt_iff₀ hpos, div_le_iff₀ hpos, hn]
  · constructor <;> constructor <;> intro h <;> nlinarith
  · exact (div_pos (by linarith) h1).le

namespace Theory

section

variable {R : Type w} [CommRing R] {N : ℕ}

/-- The round unknot with any framing. -/
theorem ignoresFraming_roundUnknot (A : Theory.{v} R N) : A.IgnoresFraming roundUnknot := by
  refine A.ignoresFraming_of_carrier_eq_greatCircle
    (Subtype.val_injective.image_injective (DotSlide.image_roundUnknot_carrier.trans ?_))
  ext x
  exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨p, hp, e⟩ => e ▸ ⟨p.2, hp⟩⟩

/-- One latitude with any framing. -/
private theorem ignoresFraming_of_carrier_eq_latitude (A : Theory.{v} R N) {K : SphereLink} {s : ℝ}
    (hs : |s| < 1) (hK : K.carrier = {p : S3 | (p : E4) 2 = 0 ∧ (p : E4) 3 = s}) :
    A.IgnoresFraming K := by
  obtain ⟨g, hg, hge⟩ := exists_centreShift (c := EuclideanSpace.single 3 s) (by simpa using hs)
  obtain ⟨K', hK'⟩ := K.exists_isMappedTo g
  refine (ignoresFraming_iff_of_isMappedTo hg hK').2
    (A.ignoresFraming_of_carrier_eq_greatCircle ?_)
  rw [OrientedFramedLink.carrier_eq_image hK', hK]
  ext q
  constructor
  · rintro ⟨p, ⟨h2, h3⟩, rfl⟩
    simp [hge, h2, h3]
  · rintro ⟨h2, h3⟩
    have hs2 : 0 < 1 - s ^ 2 := by
      have := sq_lt_one_iff_abs_lt_one s |>.2 hs
      linarith
    have hq := Knot.norm_sq_eq_sum_four (q : E4)
    rw [norm_eq_of_mem_sphere, h2, h3] at hq
    have hn : ‖√(1 - s ^ 2) • (q : E4) + EuclideanSpace.single 3 s‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_four]
      have := Real.sq_sqrt hs2.le
      simp [h2, h3]
      nlinarith
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, ⟨by simp [h2], by simp [h3]⟩, Subtype.ext ?_⟩
    rw [hge]
    simp only [add_sub_cancel_right]
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_smul_smul₀ (Real.sqrt_pos.2 hs2).ne']

end

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- Latitudes of the great sphere `x₂ = 0`. -/
private theorem ignoresFraming_of_standard_latitudes (hA : A.HasUnlinkValues) {S : Finset ℝ}
    (hS : ∀ s ∈ S, |s| < 1) {K : SphereLink}
    (hK : K.carrier = {p : S3 | (p : E4) 2 = 0 ∧ (p : E4) 3 ∈ S}) : A.IgnoresFraming K := by
  induction S using Finset.induction_on_max generalizing K with
  | empty => exact A.ignoresFraming_of_carrier_eq_empty (by simpa using hK)
  | insert s S hlt ih =>
    obtain ⟨hs0, hs1⟩ := abs_lt.1 (hS s (Finset.mem_insert_self s S))
    obtain ⟨c, hcS, hcs⟩ : ∃ c, (∀ t ∈ insert (-1) S, t < c) ∧ c < s := by
      obtain ⟨c, h1, h2⟩ := exists_between
        ((Finset.max'_lt_iff (insert (-1) S) (Finset.insert_nonempty _ _)).2
          (fun t ht => (Finset.mem_insert.1 ht).elim (fun e => e ▸ hs0) (hlt t)))
      exact ⟨c, fun t ht => (Finset.le_max' _ t ht).trans_lt h1, h2⟩
    have hc : |c| < 1 := abs_lt.2 ⟨hcS _ (Finset.mem_insert_self _ _), hcs.trans hs1⟩
    have hcS' : ∀ t ∈ S, t < c := fun t ht => hcS t (Finset.mem_insert_of_mem ht)
    have hcoord : Continuous fun p : S3 => (p : E4) 3 := by fun_prop
    have hB : IsClosed {p : S3 | (p : E4) 3 ≤ c} := isClosed_le hcoord continuous_const
    have hO : IsOpen {p : S3 | (p : E4) 3 < c} := isOpen_lt hcoord continuous_const
    have hOB : {p : S3 | (p : E4) 3 < c} ⊆ {p : S3 | (p : E4) 3 ≤ c} :=
      fun p (hp : (p : E4) 3 < c) => show (p : E4) 3 ≤ c from hp.le
    have hmem : ∀ p ∈ K.carrier, (p : E4) 2 = 0 ∧
        ((p : E4) 3 = s ∨ (p : E4) 3 < c ∧ (p : E4) 3 ∈ S) := fun p hp => by
      obtain ⟨h2, h3⟩ := hK.subset hp
      exact ⟨h2, (Finset.mem_insert.1 h3).imp_right fun h => ⟨hcS' _ h, h⟩⟩
    obtain ⟨H, hHt, hHf⟩ := K.exists_part hB hO hOB fun p hp =>
      (hmem p hp.1).2.elim (fun h => absurd (h ▸ hp.2 : s ≤ c) (not_le.2 hcs)) And.left
    obtain ⟨K₀, hKt, hKf⟩ := K.exists_part hO.isClosed_compl hB.isOpen_compl
      (compl_subset_compl.2 hOB) fun p hp hpB =>
        (hmem p hp.1).2.elim (fun h => absurd (h ▸ hpB : s ≤ c) (not_le.2 hcs)) fun h => hp.2 h.1
    have hpart : ∀ {H : SphereLink} {B : Set S3}, H.tangents = {v ∈ K.tangents | v.proj ∈ B} →
        H.carrier = K.carrier ∩ B := fun {H B} h => by
      rw [OrientedFramedLink.carrier, h]
      ext p
      constructor
      · rintro ⟨v, ⟨hv, hvB⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hv, hvB⟩
      · rintro ⟨⟨v, hv, rfl⟩, hvB⟩
        exact ⟨v, ⟨hv, hvB⟩, rfl⟩
    have hHc : H.carrier = {p : S3 | (p : E4) 2 = 0 ∧ (p : E4) 3 ∈ S} := by
      rw [hpart hHt]
      refine Subset.antisymm (fun p hp => ⟨(hmem p hp.1).1, (hmem p hp.1).2.elim
        (fun h => absurd (h ▸ hp.2 : s ≤ c) (not_le.2 hcs)) And.right⟩) fun p hp => ⟨?_, ?_⟩
      · exact hK.symm.subset ⟨hp.1, Finset.mem_insert_of_mem hp.2⟩
      · exact (hcS' _ hp.2).le
    have hKc : K₀.carrier = {p : S3 | (p : E4) 2 = 0 ∧ (p : E4) 3 = s} := by
      rw [hpart hKt]
      refine Subset.antisymm (fun p hp => ⟨(hmem p hp.1).1, (hmem p hp.1).2.elim id
        fun h => absurd h.1 hp.2⟩) fun p hp => ⟨?_, ?_⟩
      · exact hK.symm.subset ⟨hp.1, hp.2 ▸ Finset.mem_insert_self _ _⟩
      · exact not_lt.2 (hcs.le.trans hp.2.ge)
    have hunion : ∀ {U V W : Set (TangentBundle (𝓡 3) S3)},
        V = {v ∈ U | v.proj ∈ {p : S3 | (p : E4) 3 < c}ᶜ} →
        W = {v ∈ U | v.proj ∈ {p : S3 | (p : E4) 3 ≤ c}} → U = V ∪ W := by
      rintro U _ _ rfl rfl
      ext v
      refine ⟨fun hv => ?_, fun hv => hv.elim And.left And.left⟩
      rcases lt_or_ge ((v.proj : E4) 3) c with h | h
      exacts [Or.inr ⟨hv, h.le⟩, Or.inl ⟨hv, not_lt.2 h⟩]
    refine SphereLink.of_split_union (P := A.IgnoresFraming)
      (fun hi hm hI => hI.of_isMappedTo hi hm) hA.ignoresFraming_of_hemispheres
      contMDiff_sliceChart sliceChart_injective mfderiv_sliceChart_injective (a := 0)
      (r := √((1 + c) / (1 - c)))
      (Real.sqrt_pos.2 (div_pos (by linarith [(abs_lt.1 hc).1]) (by linarith [(abs_lt.1 hc).2])))
      ?_ ?_ (hunion hKt hHt) (hunion hKf hHf) (A.ignoresFraming_of_carrier_eq_latitude
        (abs_lt.2 ⟨hs0, hs1⟩) hKc) (ih (fun t ht => hS t (Finset.mem_insert_of_mem ht)) hHc)
    · rw [hHc]
      rintro p ⟨h2, h3⟩
      have hp : sliceChart (spaceOfSlice.symm (Knot.stereoProj p)) = p := by
        rw [sliceChart, ContinuousLinearEquiv.apply_symm_apply]
        exact Subtype.ext (Knot.stereoInv_stereoProj (norm_eq_of_mem_sphere p)
          (((hcS' _ h3).trans hcs).trans hs1).ne)
      refine ⟨_, mem_ball_zero_iff.2 ((norm_lt_iff_height hc ?_).1.2 ?_), hp⟩
      · rw [hp, h2]
      · rw [hp]
        exact hcS' _ h3
    · rw [hKc, Set.disjoint_left]
      rintro _ ⟨h2, h3⟩ ⟨y, hy, rfl⟩
      exact absurd (((norm_lt_iff_height hc h2).2.1 (mem_closedBall_zero_iff.1 hy)).trans_lt hcs)
        h3.ge.not_gt

/-- **Latitudes with any framings.**  `gl₂` Khovanov–Rozansky homology ignores every framing of a
link whose points are finitely many latitudes of the great sphere orthogonal to `v` about the axis
`u`. -/
theorem HasUnlinkValues.ignoresFraming_of_latitudes (hA : A.HasUnlinkValues) {u v : E4}
    (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {S : Finset ℝ} (hS : ∀ s ∈ S, |s| < 1) {K : SphereLink}
    (hK : K.carrier = {p : S3 | ⟪v, p⟫ = 0 ∧ ⟪u, p⟫ ∈ S}) : A.IgnoresFraming K := by
  obtain ⟨g, hg, hge⟩ := exists_sphereRotation hu hv huv
  obtain ⟨K', hK'⟩ := K.exists_isMappedTo g
  refine (ignoresFraming_iff_of_isMappedTo hg hK').2
    (ignoresFraming_of_standard_latitudes hA hS ?_)
  rw [OrientedFramedLink.carrier_eq_image hK', hK]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [hge] using hp
  · intro hq
    obtain ⟨p, rfl⟩ := g.surjective q
    exact ⟨p, by simpa [hge] using hq, rfl⟩

end Theory

end Lasagna

end

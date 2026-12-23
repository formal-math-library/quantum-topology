/-
Tubes of the images of the meridians in a band about a surface.
-/
import Canon.Knot.SeifertMatrix
import Canon.Knot.Tube
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.FactorizationHomology.IntervalSqueeze
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyDisc
import Canon.Lemmas.Knot.LinkingJump

/-!
# Tubes of the meridians in a band

The cut standard surface is carried onto an oriented surface in `ℝ³` so that the bands of
meridians become immersed bands `σ i`, and a normal push of width `δ` is one-to-one over them.
Then the middle circles of the bands are knots with disjoint tubes that are products in the band
coordinates: abscissa on the surface, height along the normal.  Their linking numbers with one
another and with their parallels are those with small push-offs.

## Main results

* `Knot.HalfSolvable.exists_meridianTubes`: the tubes.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardSolid

variable {g : ℕ}

/-- The meridians are periodic in the angle. -/
theorem meridianPoint_add_int_mul (k : Fin g) (t w : ℝ) (m : ℤ) :
    meridianPoint k (t + m * (2 * Real.pi)) w = meridianPoint k t w := by
  unfold meridianPoint
  rw [Circle.exp_eq_exp.2 ⟨m, rfl⟩]

/-- Meridians in the bands are equal only if their parameters agree modulo the period. -/
theorem eq_of_meridianPoint_eq {k l : Fin g} {t t' w w' : ℝ} (hw : |w| ≤ bandWidth g)
    (hw' : |w'| ≤ bandWidth g) (h : meridianPoint k t w = meridianPoint l t' w') :
    k = l ∧ w = w' ∧ ∃ m : ℤ, t - t' = m * (2 * Real.pi) := by
  have hkl : k = l := by
    by_contra hne
    have h0 : holeCentre g k + w = holeCentre g l + w' := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simpa only [meridianPoint, discPoint_zero] using this
    have hr := holeRadius_pos k
    have hb : bandWidth g ≤ holeRadius g := half_le_self hr.le
    have := two_radius_lt_abs_sub hne (x := holeCentre g k + w)
      (show |holeCentre g k + w - holeCentre g l| ≤ holeRadius g by
        rw [h0, add_sub_cancel_left]; linarith)
    rw [add_sub_cancel_left] at this
    linarith
  subst hkl
  have := congrArg (discCoord k) h
  unfold meridianPoint at this
  rw [discCoord_discPoint k hw (Circle.norm_coe _).le,
    discCoord_discPoint k hw' (Circle.norm_coe _).le, Prod.mk.injEq] at this
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext this.1)
  exact ⟨rfl, this.2, m, by rw [hm]; ring⟩

end Surface.StandardSolid

namespace Knot.HalfSolvable

open Surface (StandardCut.carrier)
open Surface.StandardSolid (bandWidth meridianPoint meridianPoint_mem)

variable {g : ℕ}

/-- The inner halves of the bands of meridians, carried by `σ`. -/
def meridianBands (σ : Fin g → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, σ i '' (Icc 0 (2 * Real.pi) ×ˢ Icc (-(bandWidth g / 2)) (bandWidth g / 2))

/-- The arc tangent lies between `-2` and `2`. -/
theorem abs_arctan_lt_two (x : ℝ) : |Real.arctan x| < 2 := by
  have := Real.pi_le_four
  rw [abs_lt]
  constructor <;>
    linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan x]

/-- The inverse of the squeeze `s ↦ δ s / (1 + |s|)` is strictly increasing. -/
theorem div_sub_abs_lt {δ u v : ℝ} (hu : |u| < δ) (hv : |v| < δ) (h : u < v) :
    u / (δ - |u|) < v / (δ - |v|) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hδ : 0 < δ := (abs_nonneg u).trans_lt hu
  rcases abs_cases u with ⟨e, hu'⟩ | ⟨e, hu'⟩ <;> rcases abs_cases v with ⟨e', hv'⟩ | ⟨e', hv'⟩ <;>
    rw [e, e'] <;> nlinarith

/-- The bands are compact and lie off the knot, on the surface. -/
theorem isCompact_meridianBands {F : Set (EuclideanSpace ℝ (Fin 3))}
    {C : Set (EuclideanSpace ℝ (Fin 3))}
    (e : StandardCut.carrier g ≃ₜ F) {σ : Fin g → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ k t w (hw : |w| < bandWidth g),
      σ k (t, w) = e ⟨meridianPoint k t w, meridianPoint_mem k t hw.le⟩ ∧
      ContDiffAt ℝ ∞ (σ k) (t, w) ∧ Function.Injective (fderiv ℝ (σ k) (t, w)) ∧
      σ k (t, w) ∉ C) :
    IsCompact (meridianBands σ) ∧ Disjoint (meridianBands σ) C ∧ meridianBands σ ⊆ F := by
  have hlt : ∀ (k : Fin g) w, w ∈ Icc (-(bandWidth g / 2)) (bandWidth g / 2) →
      |w| < bandWidth g := fun k w hw =>
    (abs_le.2 hw).trans_lt (half_lt_self (Surface.StandardSolid.bandWidth_pos k))
  refine ⟨isCompact_iUnion fun k => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    fun q hq => (hσ k q.1 q.2 (hlt k _ hq.2)).2.1.continuousAt.continuousWithinAt,
    Set.disjoint_left.2 fun x hx => ?_, fun x hx => ?_⟩ <;>
    obtain ⟨k, ⟨t, w⟩, hq, rfl⟩ := mem_iUnion.1 hx
  · exact (hσ k t w (hlt k _ hq.2)).2.2.2
  · rw [(hσ k t w (hlt k _ hq.2)).1]
    exact Subtype.coe_prop _

/-- The images of the meridians at abscissae up to half the width lie in the bands. -/
theorem mem_meridianBands {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (e : StandardCut.carrier g ≃ₜ F)
    {σ : Fin g → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ k t w (hw : |w| < bandWidth g),
      σ k (t, w) = e ⟨meridianPoint k t w, meridianPoint_mem k t hw.le⟩ ∧
      ContDiffAt ℝ ∞ (σ k) (t, w) ∧ Function.Injective (fderiv ℝ (σ k) (t, w)) ∧
      σ k (t, w) ∉ C)
    (k : Fin g) (t : ℝ) {w : ℝ} (hw : |w| ≤ bandWidth g / 2) :
    σ k (t, w) ∈ meridianBands σ := by
  have hw' : |w| < bandWidth g :=
    hw.trans_lt (half_lt_self (Surface.StandardSolid.bandWidth_pos k))
  obtain ⟨s, hs, m, hm⟩ := ThinTube.exists_mem_Ico_add_int_mul t
  refine mem_iUnion.2 ⟨k, (s, w), ⟨Ico_subset_Icc_self hs, abs_le.1 hw⟩, ?_⟩
  rw [hm, (hσ k s w hw').1, (hσ k _ w hw').1]
  simp only [Surface.StandardSolid.meridianPoint_add_int_mul]

/-- **Tubes of the meridians in the band.**  The middle circles `σ i (·, 0)` of bands of meridians
on an oriented surface with a normal push that is one-to-one over the bands have disjoint tubes
that are `σ i (t, w x) + δ s / (1 + |s|) ν`, `s = σ' y`, at the disc coordinate `x + y i`.  Their
linking numbers with one another and with the parallels are those with small push-offs. -/
theorem exists_meridianTubes {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface k F ν) (e : StandardCut.carrier g ≃ₜ F)
    {σ : Fin g → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ i t w (hw : |w| < bandWidth g),
      σ i (t, w) = e ⟨meridianPoint i t w, meridianPoint_mem i t hw.le⟩ ∧
      ContDiffAt ℝ ∞ (σ i) (t, w) ∧ Function.Injective (fderiv ℝ (σ i) (t, w)) ∧
      σ i (t, w) ∉ k.carrier)
    {V : Matrix (Fin g) (Fin g) ℤ} (hlk : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      curveLinkingNumber (fun t => σ i (t, 0))
        (IsSeifertMatrix.pushOff ν ε fun t => σ j (t, 0)) = V i j)
    {δ : ℝ} (hδ : 0 < δ)
    (hpush : ∀ p q : F, (p : EuclideanSpace ℝ (Fin 3)) ∈ meridianBands σ →
      (q : EuclideanSpace ℝ (Fin 3)) ∈ meridianBands σ → ∀ u v : ℝ, |u| < δ → |v| < δ →
      (p : EuclideanSpace ℝ (Fin 3)) + u • ν p = q + v • ν q → p = q ∧ u = v) :
    ∃ (K : Fin g → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : ∀ i, Tube (K i)) (ρ τ : ℝ → ℝ),
      (IsOpenEmbedding ρ ∧ ρ 0 = 0 ∧ ∀ (_ : Fin g) x, |ρ x| < bandWidth g / 2) ∧
      (IsOpenEmbedding τ ∧ τ 0 = 0 ∧ ∀ y, |τ y| < 1) ∧
      (∀ i t z, T i 0 (t, z) = σ i (t, ρ z.re) +
        (δ * (τ z.im / (1 + |τ z.im|))) • ν (σ i (t, ρ z.re))) ∧
      (∀ i j, i ≠ j → Disjoint (T i).closedTube (T j).closedTube) ∧
      (∀ i, linkingIntegral (K i 0) (fun t => T i 0 (t, 1)) = 4 * Real.pi * V i i) ∧
      ∀ i j, i ≠ j → linkingIntegral (K i 0) (K j 0) = 4 * Real.pi * V i j := by
  classical
  obtain ⟨-, -, -, hν, hunit, ho⟩ := hF
  obtain ⟨a, ha, hab⟩ : ∃ a > 0, ∀ _ : Fin g, a ≤ bandWidth g / 4 := by
    rcases isEmpty_or_nonempty (Fin g) with h | ⟨⟨i⟩⟩
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨bandWidth g / 4, by linarith [Surface.StandardSolid.bandWidth_pos i], fun _ => le_rfl⟩
  let h : ℝ → ℝ := fun x => a * Real.arctan (x / a)
  have hh0 : h 0 = 0 := by simp [h]
  have hhb : ∀ (_ : Fin g) x, |h x| < bandWidth g / 2 := fun i x => by
    simp only [h, abs_mul, abs_of_pos ha]
    have := mul_lt_mul_of_pos_left (abs_arctan_lt_two (x / a)) ha
    linarith [hab i]
  have hhw : ∀ (_ : Fin g) x, |h x| < bandWidth g := fun i x =>
    (hhb i x).trans (half_lt_self (Surface.StandardSolid.bandWidth_pos i))
  have hhd : HasDerivAt h 1 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).div_const a).arctan.const_mul a
    simpa [ha.ne'] using this
  have hhm : StrictMono h := fun x y hxy =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono (by gcongr)) ha
  have hhs : ContDiff ℝ ∞ h := contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_id.div_const a))
  -- the bands, made global
  let S : Fin g → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i q => σ i (q.1, h q.2.1)
  have hSs : ∀ i, ContDiff ℝ ∞ (S i) := fun i => contDiff_iff_contDiffAt.2 fun q =>
    ((hσ i q.1 (h q.2.1) (hhw i _)).2.1).comp q
      (contDiffAt_fst.prodMk (hhs.comp (contDiff_fst.comp contDiff_snd)).contDiffAt)
  have hSmem : ∀ i q, S i q ∈ F := fun i q => by
    rw [show S i q = _ from (hσ i q.1 _ (hhw i q.2.1)).1]
    exact Subtype.coe_prop _
  have hper : ∀ i t (m : ℤ) x, σ i (t + m * (2 * Real.pi), h x) = σ i (t, h x) := fun i t m x => by
    rw [(hσ i _ _ (hhw i x)).1, (hσ i _ _ (hhw i x)).1]
    simp only [Surface.StandardSolid.meridianPoint_add_int_mul]
  have hSQ : ∀ i q, S i q ∈ meridianBands σ := fun i q =>
    mem_meridianBands e hσ i q.1 (hhb i _).le
  let G : Fin g → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i q => S i q + q.2.2 • ν (S i q)
  have hGs : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
    (hSs i).add ((contDiff_snd.comp contDiff_snd).smul (hν.comp (hSs i)))
  have hGp : ∀ i t x, G i (t + 2 * Real.pi, x) = G i (t, x) := fun i t x => by
    have := hper i t 1 x.1
    simp only [Int.cast_one, one_mul] at this
    simp only [G, S, this]
  have hGeq : ∀ {i j} {q q' : ℝ × ℝ × ℝ}, |q.2.2| < δ → |q'.2.2| < δ → G i q = G j q' →
      i = j ∧ q.2 = q'.2 ∧ ∃ m : ℤ, q.1 - q'.1 = m * (2 * Real.pi) := by
    intro i j q q' hu hu' hq
    obtain ⟨hp, huv⟩ := hpush ⟨_, hSmem i q⟩ ⟨_, hSmem j q'⟩ (hSQ i q) (hSQ j q') _ _ hu hu' hq
    have hp' : σ i (q.1, h q.2.1) = σ j (q'.1, h q'.2.1) := congrArg Subtype.val hp
    rw [(hσ i _ _ (hhw i _)).1, (hσ j _ _ (hhw j _)).1] at hp'
    obtain ⟨hij, hw, hm⟩ := Surface.StandardSolid.eq_of_meridianPoint_eq (hhw i _).le (hhw i _).le
      (congrArg Subtype.val (e.injective (Subtype.ext hp')))
    exact ⟨hij, Prod.ext (hhm.injective hw) huv, hm⟩
  -- the differential along the middle circles
  have hGd : ∀ i t, ∃ L : (ℝ × ℝ × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)),
      (L : ℝ × ℝ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3))) = fderiv ℝ (G i) (t, 0) := by
    intro i t
    have h0 : |(0 : ℝ)| < bandWidth g := by
      simpa using Surface.StandardSolid.bandWidth_pos i
    obtain ⟨-, hd, hinj, -⟩ := hσ i t 0 h0
    set Dσ := fderiv ℝ (σ i) (t, 0)
    have hσd : HasFDerivAt (σ i) Dσ (t, 0) := (hd.differentiableAt (by simp)).hasFDerivAt
    set p := σ i (t, 0) with hp
    have hpF : p ∈ F := by rw [hp, (hσ i t 0 h0).1]; exact Subtype.coe_prop _
    have htan : ∀ v, inner ℝ (ν p) (Dσ v) = (0 : ℝ) := by
      intro v
      obtain ⟨b, hb, hbv⟩ : ∃ b > 0, ∀ x, |v.2 * (b * Real.arctan (x / b))| < bandWidth g := by
        refine ⟨bandWidth g / (2 * (|v.2| + 1)), ?_, fun x => ?_⟩
        · have := Surface.StandardSolid.bandWidth_pos i
          positivity
        · have hB := Surface.StandardSolid.bandWidth_pos i
          set b := bandWidth g / (2 * (|v.2| + 1))
          have hb : 0 < b := by positivity
          have e1 : (|v.2| + 1) * (b * 2) = bandWidth g := by simp only [b]; field_simp
          rw [abs_mul, abs_mul, abs_of_pos hb]
          calc |v.2| * (b * |Real.arctan (x / b)|) ≤ |v.2| * (b * 2) := by
                gcongr; exact (abs_arctan_lt_two _).le
            _ < (|v.2| + 1) * (b * 2) := by nlinarith
            _ = bandWidth g := e1
      have hφ : HasDerivAt (fun x => b * Real.arctan (x / b)) 1 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).div_const b).arctan.const_mul b
        simpa [hb.ne'] using this
      have hc : HasDerivAt (fun x => (t + v.1 * (b * Real.arctan (x / b)),
          v.2 * (b * Real.arctan (x / b)))) v 0 := by
        simpa using ((hφ.const_mul v.1).const_add t).prodMk (hφ.const_mul v.2)
      have hcomp := (show HasFDerivAt (σ i) Dσ
        (t + v.1 * (b * Real.arctan (0 / b)), v.2 * (b * Real.arctan (0 / b))) by
          simpa using hσd).comp_hasDerivAt 0 hc
      have hmem : ∀ x : ℝ, σ i (t + v.1 * (b * Real.arctan (x / b)),
          v.2 * (b * Real.arctan (x / b))) ∈ F := fun x => by
        rw [(hσ i _ _ (hbv x)).1]
        exact Subtype.coe_prop _
      simpa [hp] using (ho _ _ (fun x _ => hmem x) hcomp.hasDerivWithinAt).1
    have hS : HasFDerivAt (S i)
        (Dσ.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        (t, 0) := by
      have hin : HasFDerivAt (fun q : ℝ × ℝ × ℝ => h q.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t, 0) := by
        have := hhd.comp_hasFDerivAt (t, (0 : ℝ × ℝ))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
        simpa [Function.comp_def] using this
      exact (show HasFDerivAt (σ i) Dσ ((fun q : ℝ × ℝ × ℝ => (q.1, h q.2.1)) (t, 0)) by
        simpa [hh0] using hσd).comp (t, (0 : ℝ × ℝ)) (hasFDerivAt_fst.prodMk hin)
    have hG := hS.fun_add
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := (t, (0 : ℝ × ℝ)))).fun_smul
        (((hν.differentiable (by simp)) _).hasFDerivAt.comp (t, (0 : ℝ × ℝ)) hS))
    set L := fderiv ℝ (G i) (t, 0) with hL
    have hLv : ∀ v, L v = Dσ (v.1, v.2.1) + v.2.2 • ν p := fun v => by
      rw [hL, show fderiv ℝ (G i) (t, 0) = _ from hG.fderiv]
      simp [S, hh0, hp]
    have hLinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
      rw [hLv] at hv
      have h2 : v.2.2 = 0 := by
        have := congrArg (fun x => inner ℝ (ν p) x) hv
        simpa [inner_add_right, htan, real_inner_smul_right, hunit p hpF] using this
      rw [h2, zero_smul, add_zero] at hv
      have h01 := (Prod.ext_iff.1 (hinj (hv.trans (map_zero Dσ).symm) : (v.1, v.2.1) = (0, 0)))
      exact Prod.ext h01.1 (Prod.ext h01.2 h2)
    exact ⟨(LinearMap.linearEquivOfInjective L.toLinearMap hLinj
      (by simp)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩
  have hε : ∀ i, ∃ ε > 0, ∀ t x, ‖x‖ < ε → ∃ L : (ℝ × ℝ × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)),
      (L : ℝ × ℝ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3))) = fderiv ℝ (G i) (t, x) := fun i =>
    ThinTube.exists_pos_forall_fderiv_invertible ((hGs i).of_le (by norm_cast))
      (hGp i) (hGd i)
  choose η hη hηinv using hε
  obtain ⟨c, hc, hcδ, hcη⟩ : ∃ c > 0, c ≤ δ / 4 ∧ ∀ i, c ≤ η i / 2 := by
    rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · exact ⟨δ / 4, by linarith, le_rfl, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min η
      exact ⟨min (δ / 4) (η i₀ / 2), lt_min (by linarith) (by linarith [hη i₀]), min_le_left _ _,
        fun i => (min_le_right _ _).trans (by linarith [hi₀ i])⟩
  let χ : ℂ → ℝ × ℝ := fun z => (c * Real.arctan z.re, c * Real.arctan z.im)
  have hχlt : ∀ z, |(χ z).1| < 2 * c ∧ |(χ z).2| < 2 * c := fun z => by
    simp only [χ, abs_mul, abs_of_pos hc]
    constructor <;> nlinarith [abs_arctan_lt_two z.re, abs_arctan_lt_two z.im]
  have hχδ : ∀ z, |(χ z).2| < δ / 2 := fun z => (hχlt z).2.trans_le (by linarith)
  have hχs : ContDiff ℝ ∞ χ :=
    (contDiff_const.mul (Real.contDiff_arctan.comp Complex.reCLM.contDiff)).prodMk
      (contDiff_const.mul (Real.contDiff_arctan.comp Complex.imCLM.contDiff))
  have hχi : Function.Injective χ := fun z z' he => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact Complex.ext (Real.arctan_strictMono.injective (mul_left_cancel₀ hc.ne' h1))
      (Real.arctan_strictMono.injective (mul_left_cancel₀ hc.ne' h2))
  let Φ : Fin g → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i q => G i (q.1, χ q.2)
  have hΦs : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i =>
    (hGs i).comp (contDiff_fst.prodMk (hχs.comp contDiff_snd))
  have hΦeq : ∀ {i j s t} {w w' : ℂ}, Φ i (s, w) = Φ j (t, w') →
      i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun {i j s t w w'} he => by
    obtain ⟨h1, h2, h3⟩ := hGeq (q := (s, χ w)) (q' := (t, χ w'))
      ((hχδ w).trans (by linarith)) ((hχδ w').trans (by linarith)) he
    exact ⟨h1, hχi h2, h3⟩
  have hΦinj : ∀ i q, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Φ i) q) := by
    intro i q
    have hm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Φ i) q = fderiv ℝ (Φ i) q := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact mfderiv_eq_fderiv
    obtain ⟨L, hL⟩ := hηinv i q.1 (χ q.2) (by
      have := hcη i
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt ((hχlt q.2).1.trans_le (by linarith)) ((hχlt q.2).2.trans_le (by linarith)))
    set A : ℂ →L[ℝ] ℝ × ℝ := (((c * (1 / (1 + q.2.re ^ 2))) • Complex.reCLM).prod
      ((c * (1 / (1 + q.2.im ^ 2))) • Complex.imCLM))
    have hA : HasFDerivAt χ A q.2 :=
      (((Real.hasDerivAt_arctan q.2.re).const_mul c).comp_hasFDerivAt q.2
          Complex.reCLM.hasFDerivAt).prodMk
        (((Real.hasDerivAt_arctan q.2.im).const_mul c).comp_hasFDerivAt q.2
          Complex.imCLM.hasFDerivAt)
    have hGq : HasFDerivAt (G i) (L : ℝ × ℝ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3))) (q.1, χ q.2) := by
      rw [hL]
      exact ((hGs i).differentiable (by simp) _).hasFDerivAt
    have hΦd : HasFDerivAt (Φ i) ((L : ℝ × ℝ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3))).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) q :=
      HasFDerivAt.comp (f := fun p : ℝ × ℂ => (p.1, χ p.2)) q hGq
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
          (HasFDerivAt.comp (f := fun p : ℝ × ℂ => p.2) q hA hasFDerivAt_snd))
    rw [hm, hΦd.fderiv]
    refine L.injective.comp fun x y hxy => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    have hne : ∀ r : ℝ, c * (1 / (1 + r ^ 2)) ≠ 0 := fun r => by positivity
    exact Prod.ext h1 (Complex.ext (mul_left_cancel₀ (hne _) h3) (mul_left_cancel₀ (hne _) h4))
  have hΦp : ∀ i t w, Φ i (t + 2 * Real.pi, w) = Φ i (t, w) := fun i t w => hGp i t _
  have hχ0 : χ 0 = 0 := by simp [χ]
  have hΦ0 : ∀ i t, Φ i (t, 0) = σ i (t, 0) := fun i t => by simp [Φ, G, S, hχ0, hh0]
  let K : Fin g → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := fun i =>
    { toFun := fun _ t => σ i (t, 0)
      contMDiff' := fun _ => by
        have hk : ContDiff ℝ ∞ fun t : ℝ => Φ i (t, 0) :=
          (hΦs i).comp (contDiff_id.prodMk contDiff_const)
        simpa only [hΦ0] using contMDiff_iff_contDiff.2 hk
      periodic' := fun _ t => by
        show σ i (t + 2 * Real.pi, 0) = σ i (t, 0)
        rw [← hΦ0, ← hΦ0, hΦp]
      mfderiv_ne_zero' := fun _ t => by
        rw [show (fun t => σ i (t, 0)) = fun t => Φ i (t, (0 : ℂ)) from
          funext fun t => (hΦ0 i t).symm]
        exact Tube.mfderiv_comp_ne_zero (by
            rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
            exact contMDiff_iff_contDiff.2 (hΦs i))
          (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hΦinj i _)
      injective' := fun _ _ s t he => by
        rw [← hΦ0, ← hΦ0] at he
        exact ⟨Subsingleton.elim _ _, (hΦeq he).2.2⟩ }
  let T : ∀ i, Tube (K i) := fun i =>
    { toFun := fun _ => Φ i
      contMDiff' := fun _ => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contMDiff_iff_contDiff.2 (hΦs i)
      periodic' := fun _ => hΦp i
      mfderiv_injective' := fun _ => hΦinj i
      injective' := fun _ _ s t w w' he => ⟨Subsingleton.elim _ _, (hΦeq he).2⟩
      core' := fun _ t => hΦ0 i t }
  let ρ : ℝ → ℝ := fun x => h (c * Real.arctan x)
  let τ : ℝ → ℝ := fun y => c * Real.arctan y / (δ - |c * Real.arctan y|)
  have hu : ∀ y, |c * Real.arctan y| < δ / 2 := fun y => hχδ ⟨0, y⟩
  have hmul : ∀ x y : ℝ, x < y → c * Real.arctan x < c * Real.arctan y := fun x y hxy =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono hxy) hc
  have hω : IsOpenEmbedding ρ := IntervalSqueeze.isOpenEmbedding_of_strictMono
    (hhs.continuous.comp (continuous_const.mul Real.continuous_arctan))
    (fun x y hxy => hhm (hmul x y hxy))
  have hτ : IsOpenEmbedding τ := IntervalSqueeze.isOpenEmbedding_of_strictMono
    ((continuous_const.mul Real.continuous_arctan).div
      (continuous_const.sub (continuous_const.mul Real.continuous_arctan).abs)
      (fun y => by show δ - |c * Real.arctan y| ≠ 0; linarith [hu y]))
    (fun x y hxy => div_sub_abs_lt ((hu x).trans (by linarith)) ((hu y).trans (by linarith))
      (hmul x y hxy))
  have hτb : ∀ y, |τ y| < 1 := fun y => by
    simp only [τ]
    rw [abs_div, abs_of_pos (show 0 < δ - |c * Real.arctan y| by linarith [hu y]),
      div_lt_one (by linarith [hu y])]
    linarith [hu y]
  have hτu : ∀ y, δ * (τ y / (1 + |τ y|)) = c * Real.arctan y := fun y => by
    have hp : 0 < δ - |c * Real.arctan y| := by linarith [hu y]
    simp only [τ]
    rw [abs_div, abs_of_pos hp]
    field_simp
    ring
  -- the linking numbers
  obtain ⟨ε, hεlk, hεpos, hεle⟩ :=
    (hlk.and (Ioc_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith))).exists
  have hV : ∀ (i j : Fin g) x, i ≠ j ∨ x ≠ 0 →
      linkingIntegral (K i 0) (fun t => G j (t, x, 0)) = 4 * Real.pi * V i j := by
    intro i j x hx
    have hKc : ContDiff ℝ ∞ (K i 0) := ((K i).contMDiff 0).contDiff
    have hK2 : ContDiff ℝ 2 fun q : ℝ × ℝ => K i 0 q.2 :=
      (hKc.comp contDiff_snd).of_le (by norm_cast)
    have hKG : ∀ s, K i 0 s = G i (s, 0) := fun s => by simp [K, G, S, hh0]
    have hne : ∀ y u, |u| < δ → (i = j → y = 0 → u ≠ 0) →
        ∀ s t, K i 0 s ≠ G j (t, y, u) := fun y u hu' hh' s t he => by
      rw [hKG] at he
      obtain ⟨h1, h2, -⟩ := hGeq (q := (s, (0 : ℝ × ℝ))) (q' := (t, y, u)) (by simpa using hδ)
        hu' he
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
      exact hh' h1 h3.symm h4.symm
    have eA : linkingIntegral (K i 0) (fun t => G j (t, x, 0)) =
        linkingIntegral (K i 0) (fun t => G j (t, x, ε)) := by
      refine linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => K i 0)
        (g₂ := fun v t => G j (t, x, v)) hK2
        (((hGs j).comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))).of_le
          (by norm_cast)) (fun _ => (K i).periodic 0) (fun _ t => hGp j t _) fun v hv => ?_
      rw [uIcc_of_le hεpos.le] at hv
      exact hne x v (by rw [abs_of_nonneg hv.1]; linarith [hv.2])
        fun hij hx0 => absurd hx0 (hx.resolve_left (not_not.2 hij))
    have eB : linkingIntegral (K i 0) (fun t => G j (t, x, ε)) =
        linkingIntegral (K i 0) (fun t => G j (t, 0, ε)) :=
      linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => K i 0)
        (g₂ := fun y t => G j (t, y, ε)) hK2
        (((hGs j).comp (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))).of_le
          (by norm_cast)) (fun _ => (K i).periodic 0) (fun _ t => hGp j t _) fun y _ =>
        hne y ε (by rw [abs_of_pos hεpos]; linarith) fun _ _ => hεpos.ne'
    rw [eA, eB]
    obtain ⟨n, hn⟩ := exists_int_linkingIntegral (hKc.of_le (by norm_cast))
      (((hGs j).comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_cast))
      ((K i).periodic 0) (fun t => hGp j t _)
      (hne 0 ε (by rw [abs_of_pos hεpos]; linarith) fun _ _ => hεpos.ne')
    have hn' : linkingIntegral (K i 0) (fun t => G j (t, 0, ε)) = 4 * Real.pi * n := hn
    have := hεlk i j
    rw [curveLinkingNumber, show linkingIntegral (fun t => σ i (t, 0))
        (IsSeifertMatrix.pushOff ν ε fun t => σ j (t, 0)) =
          linkingIntegral (K i 0) (fun t => G j (t, 0, ε)) by
        congr 1
        funext t
        simp [IsSeifertMatrix.pushOff, G, S, hh0], hn',
      mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi : ℝ) ≠ 0), round_intCast] at this
    rw [hn', this]
  refine ⟨K, T, ρ, τ, ⟨hω, by simp [ρ, hh0], fun i x => hhb i _⟩, ⟨hτ, by simp [τ], hτb⟩,
    fun i t z => ?_, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [hτu]
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨_, ⟨s, w⟩, -, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨_, ⟨t, w'⟩, -, he⟩ := mem_iUnion.1 hx'
    exact hij (hΦeq he).1.symm
  · have hx : c * Real.arctan 1 ≠ 0 :=
      mul_ne_zero hc.ne' (by simp [Real.arctan_one, Real.pi_ne_zero])
    simpa [T, Φ, χ] using hV i i _ (Or.inr hx)
  · simpa [K, G, S, hh0] using hV i j 0 (Or.inl hij)

end Knot.HalfSolvable

/-
A chart ball separated from a link by an equatorial sphere.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Moebius
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.Lasagna.Twist.Winding.Agree
import Canon.Lemmas.Lasagna.Twist.Winding.Moves
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Separation of a chart ball

If a link misses a closed ball of a chart, an isotopy of the sphere carries the ball into the
hemisphere `0 < x₀` and the link into `x₀ < 0`: the ball is squeezed to a small one off the link,
and dilations of the sphere blow this one up.

## Main results

* `Manifold.exists_isSupportedFamily_squeeze`: a ball squeezed inside an open set.
* `Lasagna.Winding.exists_isotopic_separating`: the separation.
* `Lasagna.SphereLink.exists_split_union`: a union carried to a split one.
* `Lasagna.SphereLink.of_split_union`: the rule for unions in a chart ball.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A ball squeezed inside an open set.**  A family supported in an open set that holds a
closed ball carries the ball as near as wanted to each of its points. -/
theorem exists_isSupportedFamily_squeeze {V : Set E} (hV : IsOpen V) {a c : E} {r ε : ℝ}
    (hBV : closedBall a r ⊆ V) (hc : c ∈ closedBall a r) (hε : 0 < ε) :
    ∃ Θ, IsSupportedFamily V Θ ∧ ∀ x ∈ closedBall a r, Θ 1 x ∈ closedBall c ε := by
  obtain ⟨χ, hχ, hχc, hχV, -, W, -, hBW, hχ1⟩ :=
    DiracSystem.exists_cutoff (isCompact_closedBall a r) hV hBV
  set G : ℝ → E → E := fun q x => q • (χ x • (c - x))
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    contDiff_fst.smul ((hχ.comp contDiff_snd).smul (contDiff_const.sub contDiff_snd))
  obtain ⟨δ, hδ, hsmall⟩ := exists_forall_isSupportedFamily_add hG (fun x => zero_smul _ _) hχc
    hχV fun q x hx => by simp [G, image_eq_zero_of_notMem_tsupport hx]
  set s : ℝ := min (δ / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs1 : s ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : ℝ → E → E,
      Θ = fun t x => x + G (s * Real.smoothTransition t) x := ⟨_, rfl⟩
  have hΘ : IsSupportedFamily V Θ := hΘdef ▸
    hsmall _ (contDiff_const.mul Real.smoothTransition.contDiff) (by simp) fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs0.le (Real.smoothTransition.nonneg t))]
      exact ((mul_le_of_le_one_right hs0.le (Real.smoothTransition.le_one t)).trans
        (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hstep : ∀ x ∈ closedBall a r,
      Θ 1 x ∈ closedBall a r ∧ ‖Θ 1 x - c‖ = (1 - s) * ‖x - c‖ := fun x hx => by
    have e : Θ 1 x = (1 - s) • x + s • c := by
      simp only [hΘdef, G, Real.smoothTransition.one, mul_one, hχ1 x (hBW hx), one_smul]
      module
    refine ⟨e ▸ (convex_closedBall a r) hx hc (by linarith) hs0.le (by ring), ?_⟩
    rw [e, show (1 - s) • x + s • c - c = (1 - s) • (x - c) by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have key : ∀ n : ℕ, ∃ Φ, IsSupportedFamily V Φ ∧ ∀ x ∈ closedBall a r,
      Φ 1 x ∈ closedBall a r ∧ ‖Φ 1 x - c‖ = (1 - s) ^ n * ‖x - c‖ := fun n => by
    induction n with
    | zero => exact ⟨fun _ x => x, .refl V, fun x hx => ⟨hx, by simp⟩⟩
    | succ n ih =>
      obtain ⟨Φ, hΦ, h⟩ := ih
      refine ⟨fun t x => Θ t (Φ t x), hΘ.comp hΦ, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := hstep _ (h x hx).1
      exact ⟨h1, by rw [h2, (h x hx).2]; ring⟩
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.1 hc)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < 2 * r + 1 by linarith))
    (show 1 - s < 1 by linarith)
  obtain ⟨Φ, hΦ, h⟩ := key n
  refine ⟨Φ, hΦ, fun x hx => ?_⟩
  rw [mem_closedBall, dist_eq_norm, (h x hx).2]
  have hxc : ‖x - c‖ ≤ 2 * r + 1 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x c a, mem_closedBall.1 hx, mem_closedBall.1 hc]
  calc (1 - s) ^ n * ‖x - c‖ ≤ ε / (2 * r + 1) * (2 * r + 1) :=
        mul_le_mul hn.le hxc (norm_nonneg _) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by linarith)

end Manifold

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

namespace Winding

open GlTwo

/-- **The dilation of the sphere.**  For two points and a positive factor it is isotopic to the
identity and reads `Lasagna.GlTwo.dilMap`. -/
theorem exists_sphereDilation {e q : S3} (hne : q ≠ e) {t : ℝ} (ht : 0 < t) :
    ∃ D : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl D ∧
      ∀ x : S3, (D x : E4) = dilMap (e : E4) (dilAxis (e : E4) q) t x := by
  have hw := inner_dilAxis (norm_eq_of_mem_sphere e) (norm_eq_of_mem_sphere q)
    fun h => hne (Subtype.ext h)
  set A := dilation (norm_eq_of_mem_sphere e) hw
  refine ⟨A.sphereDiffeo (Real.log t),
    .of_family (Ψ := fun u => A.sphereDiffeo (u * Real.log t)) ?_ (fun x => Subtype.ext ?_)
      fun x => by rw [one_mul], fun x => ?_⟩
  · have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun u : ℝ => u * Real.log t :=
      (contDiff_id.mul contDiff_const).contMDiff
    exact A.contMDiff_sphereDiffeo.comp (f := fun x : ℝ × S3 => (x.1 * Real.log t, x.2))
      ((hu.comp contMDiff_fst).prodMk contMDiff_snd)
  · rw [A.coe_sphereDiffeo, dilation_coord, zero_mul, Real.exp_zero, dilMap_one]
  · rw [A.coe_sphereDiffeo, dilation_coord, Real.exp_log ht]

/-- A dilation fixes its first point. -/
theorem dilMap_self (e w : E4) (t : ℝ) : dilMap e w t e = e := by
  simp [dilMap, dilNumer]

/-- The southern end of the first axis. -/
def southPoint : S3 := ⟨EuclideanSpace.single 0 (-1), by simp⟩

/-- **Separation.**  An isotopy of the sphere carries a closed ball of a chart above the equator
`x₀ = 0` and a compact set off the ball below it. -/
theorem exists_isotopic_separating {q : Slice → S3} (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (hinj : Injective q) (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) {a : Slice}
    {r : ℝ} (hr : 0 < r) {K : Set S3} (hK : IsCompact K) (hdisj : Disjoint K (q '' closedBall a r)) :
    ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl g ∧
      (∀ x ∈ q '' closedBall a r, 0 < (g x : E4) 0) ∧ ∀ x ∈ K, (g x : E4) 0 < 0 := by
  -- a point of the ball which is not the southern end
  obtain ⟨c, hc, hcS⟩ : ∃ c ∈ closedBall a r, q c ≠ southPoint := by
    by_cases ha : q a = southPoint
    · refine ⟨a + ((0 : ℂ), r), by simp [mem_closedBall, Prod.norm_def, abs_of_pos hr, hr.le], fun h => ?_⟩
      exact hr.ne' (by simpa using congrArg Prod.snd (hinj (h.trans ha.symm)))
    · exact ⟨a, mem_closedBall_self hr.le, ha⟩
  set N : E4 := EuclideanSpace.single 0 1
  have hNS : (southPoint : E4) ≠ N := fun h => by
    have h0 := congrArg (fun x : E4 => x 0) h
    norm_num [southPoint, N] at h0
  let north : S3 := ⟨N, by simp [N]⟩
  have hne₂ : north ≠ southPoint := fun h => hNS (congrArg Subtype.val h).symm
  have hval : Continuous fun x : S3 => (x : E4) := continuous_subtype_val
  have hcoord : Continuous fun x : E4 => x 0 := (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hcv : (q c : E4) ≠ (southPoint : E4) := fun h => hcS (Subtype.ext h)
  -- the second dilation brings the point above the equator
  obtain ⟨t₂, ht₂q, ht₂⟩ := ((eventually_dilMap_mem (e := (southPoint : E4)) (q := N)
    hNS.symm (isCompact_singleton (x := (q c : E4))) (fun h => hcv (mem_singleton_iff.1 h).symm)
    ((isOpen_lt continuous_const hcoord).mem_nhds
      (show 0 < N 0 by simp [N]))).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨D₂, hD₂, hD₂v⟩ := exists_sphereDilation hne₂ (mem_Ioi.1 ht₂)
  set W₂ : Set S3 := {x | (D₂ x : E4) 0 < 0}
  have hW₂ : IsOpen W₂ := isOpen_lt (hcoord.comp (hval.comp D₂.continuous)) continuous_const
  have hSW₂ : southPoint ∈ W₂ := by
    show (D₂ southPoint : E4) 0 < 0
    rw [hD₂v, dilMap_self]
    simp [southPoint]
  -- the first dilation draws the set towards the southern end
  obtain ⟨U, hU, hUW⟩ : ∃ U : Set E4, IsOpen U ∧ (fun x : S3 => (x : E4)) ⁻¹' U = W₂ :=
    isOpen_induced_iff.1 hW₂
  obtain ⟨t₁, ht₁K, ht₁⟩ := ((eventually_dilMap_mem (e := (q c : E4)) (q := (southPoint : E4))
    hcv.symm (hK.image hval) (by
      rintro ⟨x, hx, e⟩
      exact Set.disjoint_left.1 hdisj hx ⟨c, hc, (Subtype.ext e).symm⟩)
    (hU.mem_nhds (show (southPoint : E4) ∈ U from hUW.symm.subset hSW₂))).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨D₁, hD₁, hD₁v⟩ := exists_sphereDilation hcS.symm (mem_Ioi.1 ht₁)
  -- the ball is squeezed to where both dilations put it above
  set W : Set Slice := {p | 0 < (D₂ (D₁ (q p)) : E4) 0}
  have hW : IsOpen W := isOpen_lt continuous_const
    (hcoord.comp (hval.comp (D₂.continuous.comp (D₁.continuous.comp hq.continuous))))
  have hcW : c ∈ W := by
    show 0 < (D₂ (D₁ (q c)) : E4) 0
    rw [show D₁ (q c) = q c from Subtype.ext (by rw [hD₁v, dilMap_self]), hD₂v]
    exact ht₂q _ rfl
  obtain ⟨ε, hε, hεW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hcW)
  set V : Set Slice := q ⁻¹' Kᶜ
  have hV : IsOpen V := hK.isClosed.isOpen_compl.preimage hq.continuous
  obtain ⟨Θ, hΘ, hΘc⟩ := Manifold.exists_isSupportedFamily_squeeze hV
    (fun p hp hpK => Set.disjoint_left.1 hdisj hpK ⟨p, hp, rfl⟩) hc hε
  obtain ⟨d, hd, hdq, hdo⟩ := exists_diffeomorph_of_family hV hq.contMDiffOn hinj.injOn
    (fun p _ => himm p) hΘ
  refine ⟨(d.trans D₁).trans D₂, (hd.trans hD₁).trans hD₂, ?_, fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    show 0 < (D₂ (D₁ (d (q p))) : E4) 0
    rw [hdq p fun hpK => Set.disjoint_left.1 hdisj hpK ⟨p, hp, rfl⟩]
    exact hεW (hΘc p hp)
  · show D₁ (d x) ∈ W₂
    rw [(hdo x fun ⟨p, hp, e⟩ => hp (e ▸ hx)).self_of_nhds, ← hUW]
    show (D₁ x : E4) ∈ U
    rw [hD₁v]
    exact ht₁K _ ⟨x, hx, rfl⟩

end Winding

namespace SphereLink

/-- **A union carried to a split one.**  A link in a chart ball and one off its closure are
carried by one isotopy of the sphere into the two hemispheres of `x₀`. -/
theorem exists_split_union {q : Slice → S3} (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (hinj : Injective q) (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) {a : Slice}
    {r : ℝ} (hr : 0 < r) {K H U : SphereLink} (hH : H.carrier ⊆ q '' ball a r)
    (hK : Disjoint K.carrier (q '' closedBall a r)) (ht : U.tangents = K.tangents ∪ H.tangents)
    (hf : U.framing = K.framing ∪ H.framing) :
    ∃ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K' H' U' : SphereLink),
      Manifold.IsSmoothlyIsotopicRefl g ∧ K.IsMappedTo g K' ∧ H.IsMappedTo g H' ∧
      U.IsMappedTo g U' ∧ (∀ x ∈ H'.carrier, 0 < (x : E4) 0) ∧
      (∀ x ∈ K'.carrier, (x : E4) 0 < 0) ∧
      U'.tangents = K'.tangents ∪ H'.tangents ∧ U'.framing = K'.framing ∪ H'.framing := by
  obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
  obtain ⟨g, hg, hup, hdown⟩ := Winding.exists_isotopic_separating hq hinj himm hr
    (isCompact_iff_compactSpace.2 e.compactSpace) hK
  obtain ⟨K', hK'⟩ := K.exists_isMappedTo g
  obtain ⟨H', hH'⟩ := H.exists_isMappedTo g
  obtain ⟨U', hU'⟩ := U.exists_isMappedTo g
  refine ⟨g, K', H', U', hg, hK', hH', hU', ?_, ?_, ?_, ?_⟩
  · rw [OrientedFramedLink.carrier_eq_image hH']
    rintro _ ⟨x, hx, rfl⟩
    exact hup x (image_mono ball_subset_closedBall (hH hx))
  · rw [OrientedFramedLink.carrier_eq_image hK']
    rintro _ ⟨x, hx, rfl⟩
    exact hdown x hx
  · rw [← hU'.1, ← hK'.1, ← hH'.1, ht, image_union]
  · rw [← hU'.2, ← hK'.2, ← hH'.2, hf, image_union]

/-- **The rule for unions in a chart ball.**  A property which passes along isotopies of the
sphere and to unions of links in the two hemispheres of `x₀` passes to unions of a link in a
chart ball with one off its closure. -/
theorem of_split_union {P : SphereLink → Prop}
    (hiso : ∀ {d : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' : SphereLink},
      Manifold.IsSmoothlyIsotopicRefl d → K.IsMappedTo d K' → P K → P K')
    (hhalves : ∀ {K H U : SphereLink}, (∀ x ∈ K.carrier, (x : E4) 0 < 0) →
      (∀ x ∈ H.carrier, 0 < (x : E4) 0) → U.tangents = K.tangents ∪ H.tangents →
      U.framing = K.framing ∪ H.framing → P K → P H → P U)
    {q : Slice → S3} (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) {a : Slice} {r : ℝ} (hr : 0 < r)
    {K H U : SphereLink} (hH : H.carrier ⊆ q '' ball a r)
    (hK : Disjoint K.carrier (q '' closedBall a r)) (ht : U.tangents = K.tangents ∪ H.tangents)
    (hf : U.framing = K.framing ∪ H.framing) (hPK : P K) (hPH : P H) : P U := by
  obtain ⟨g, K', H', U', hg, hKK', hHH', hUU', hup, hdown, ht', hf'⟩ :=
    exists_split_union hq hinj himm hr hH hK ht hf
  exact hiso hg.symm hUU'.symm
    (hhalves hdown hup ht' hf' (hiso hg hKK' hPK) (hiso hg hHH' hPH))

end SphereLink

end Lasagna

end

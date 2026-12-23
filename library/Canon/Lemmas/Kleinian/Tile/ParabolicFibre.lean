/-
The points of the circle which a Riemann map sends to a parabolic point.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Mathlib.Analysis.Complex.Schwarz

/-!
# The fibre of a boundary extension over a parabolic point

Let `φ` be a univalent map of the upper half-plane onto a domain of the plane, extended
continuously to the closed half-plane, and `F` a discrete commutative group of Möbius
transformations of the half-plane which `φ` carries to translations.  Suppose that for every `R`
a compact set meets the translates of every point of the domain which is not the centre of a disc
of radius `R` inside it, as is the case at a bounded parabolic point at infinity.  Then the
points of the circle sent to infinity are fixed by the whole of `F`.

## Main results

* `Kleinian.Tile.norm_sub_le_of_ball_subset`: a deep point is hardly moved by a translation.
* `Kleinian.Tile.forall_moebiusAtInfinity_eq_self`: collapse points of commuting sequences.
* `Kleinian.Tile.moebiusAtInfinity_eq_self_of_map_eq_infty`: the fibre over infinity.
-/

open Complex Filter Metric Set Topology Hyperbolic
open Kleinian.Uniformisation
open scoped MatrixGroups OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Tile

/-- A point which is the centre of a disc of radius `R` inside the image of a univalent map of the
upper half-plane is moved by at most `‖φ w - φ z‖ / R` in the pseudo-hyperbolic distance. -/
theorem norm_sub_le_of_ball_subset {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z | 0 < z.im})
    (hinj : InjOn φ {z | 0 < z.im}) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {R : ℝ}
    (hball : ball (φ z) R ⊆ φ '' {z | 0 < z.im}) (hd : ‖φ w - φ z‖ < R) :
    ‖w - z‖ * R ≤ ‖φ w - φ z‖ * ‖w - conj z‖ := by
  set ψ := Function.invFunOn φ {z : ℂ | 0 < z.im}
  have hR : 0 < R := (norm_nonneg _).trans_lt hd
  have hψd : DifferentiableOn ℂ ψ (ball (φ z) R) :=
    (differentiableOn_invFunOn (isOpen_lt continuous_const continuous_im) hφ hinj).mono hball
  have hψz : ∀ u : ℂ, 0 < u.im → ψ (φ u) = u := fun u hu => hinj.leftInvOn_invFunOn hu
  have hψim : ∀ t ∈ ball (φ z) R, 0 < (ψ t).im := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := hball ht
    rw [hψz u hu]
    exact hu
  have hne : ∀ u : ℂ, 0 < u.im → u - conj z ≠ 0 := fun u hu h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  set g : ℂ → ℂ := fun t => (ψ t - z) / (ψ t - conj z)
  have hgd : DifferentiableOn ℂ g (ball (φ z) R) :=
    (hψd.sub_const _).div (hψd.sub_const _) fun t ht => hne _ (hψim t ht)
  have hg0 : g (φ z) = 0 := by simp [g, hψz z hz]
  have hgm : MapsTo g (ball (φ z) R) (closedBall (g (φ z)) 1) := by
    intro t ht
    have him := hψim t ht
    rw [hg0, mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 (hne _ him)),
      Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
    nlinarith
  have h := dist_le_div_mul_dist_of_mapsTo_ball hgd hgm
    (show φ w ∈ ball (φ z) R by rwa [mem_ball, dist_eq_norm])
  rw [hg0, dist_zero_right, dist_eq_norm, norm_div, hψz w hw] at h
  rw [div_le_iff₀ (norm_pos_iff.2 (hne w hw))] at h
  calc ‖w - z‖ * R ≤ 1 / R * ‖φ w - φ z‖ * ‖w - conj z‖ * R := by gcongr
    _ = ‖φ w - φ z‖ * ‖w - conj z‖ := by field_simp

/-- Points of the plane converge to infinity in the sphere when their norms do. -/
theorem tendsto_coe_infty_iff {α : Type*} {l : Filter α} {z : α → ℂ} :
    Tendsto (fun n => (z n : OnePoint ℂ)) l (𝓝 ∞) ↔ Tendsto (fun n => ‖z n‖) l atTop := by
  rw [show Tendsto (fun n => ‖z n‖) l atTop ↔ Tendsto z l (comap norm atTop) from
      tendsto_comap_iff.symm, comap_norm_atTop, Metric.cobounded_eq_cocompact,
    ← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
  rfl

/-- If points converge and are moved less and less in the pseudo-hyperbolic distance, the moved
points converge to the same point of the sphere. -/
theorem tendsto_of_norm_sub_le {z w : ℕ → ℂ} {x : OnePoint ℂ}
    (hx : Tendsto (fun n => (z n : OnePoint ℂ)) atTop (𝓝 x))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ‖w n - z n‖ ≤ ε * ‖w n - conj (z n)‖) :
    Tendsto (fun n => (w n : OnePoint ℂ)) atTop (𝓝 x) := by
  have hkey : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᶠ n in atTop, ‖w n - z n‖ ≤ 4 * ε * ‖z n‖ := by
    intro ε hε hε2
    filter_upwards [h ε hε] with n hn
    have h1 : ‖w n - conj (z n)‖ ≤ ‖w n - z n‖ + 2 * ‖z n‖ := by
      calc ‖w n - conj (z n)‖ = ‖(w n - z n) + (z n - conj (z n))‖ := by ring_nf
        _ ≤ _ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_conj]
          linarith
    have h2 := hn.trans (mul_le_mul_of_nonneg_left h1 hε.le)
    nlinarith [norm_nonneg (w n - z n)]
  induction x using OnePoint.rec with
  | infty =>
    rw [tendsto_coe_infty_iff] at hx ⊢
    refine tendsto_atTop_mono' _ ?_ (hx.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hkey (1 / 8) (by norm_num) (by norm_num)] with n hn
    have := norm_le_norm_add_norm_sub' (z n) (w n)
    rw [norm_sub_rev] at this
    linarith
  | coe a =>
    replace hx : Tendsto z atTop (𝓝 a) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hx
    refine (OnePoint.continuous_coe.tendsto a).comp ?_
    have hb : ∀ᶠ n in atTop, ‖z n‖ ≤ ‖a‖ + 1 := by
      filter_upwards [hx.norm.eventually (eventually_le_nhds (lt_add_one ‖a‖))] with n hn using hn
    have h0 : Tendsto (fun n => w n - z n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, NormedAddGroup.tendsto_nhds_zero]
      intro δ hδ
      set ε := min (1 / 2) (δ / (8 * (‖a‖ + 1)))
      have hε : 0 < ε := lt_min (by norm_num) (by positivity)
      filter_upwards [hkey ε hε (min_le_left _ _), hb] with n hn hn'
      rw [norm_norm]
      calc ‖w n - z n‖ ≤ 4 * ε * ‖z n‖ := hn
        _ ≤ 4 * (δ / (8 * (‖a‖ + 1))) * (‖a‖ + 1) := by
          gcongr
          exact min_le_right _ _
        _ < δ := by
          rw [show 4 * (δ / (8 * (‖a‖ + 1))) * (‖a‖ + 1) = δ / 2 by field_simp; ring]
          linarith
    simpa using hx.add h0

/-- The attracting and the repelling point of a collapsing sequence are fixed by every Möbius
transformation commuting with the sequence. -/
theorem forall_moebiusAtInfinity_eq_self {g : ℕ → SL(2, ℂ)} {a b : OnePoint ℂ}
    (h : CollapsesTo g a b) {f : SL(2, ℂ)} (hf : ∀ n, Commute f (g n)) :
    moebiusAtInfinity f a = a ∧ moebiusAtInfinity f b = b := by
  have hcomm : ∀ n y, moebiusAtInfinity (g n) (moebiusAtInfinity f y) =
      moebiusAtInfinity f (moebiusAtInfinity (g n) y) := fun n y => by
    rw [← moebiusAtInfinity_mul, ← (hf n).eq, moebiusAtInfinity_mul]
  have hfi : Function.Injective (moebiusAtInfinity f) := (moebiusHomeomorph f).injective
  have hfa : moebiusAtInfinity f a = a := by
    obtain ⟨y, hyb, hy⟩ : ∃ y, y ≠ b ∧ moebiusAtInfinity f y ∉ ({b} : Set (OnePoint ℂ)) := by
      have hfin : ({b, moebiusAtInfinity f⁻¹ b} : Set (OnePoint ℂ)).Finite := by simp
      obtain ⟨y, hy⟩ := hfin.infinite_compl.nonempty
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
      refine ⟨y, hy.1, fun e => hy.2 ?_⟩
      rw [← mem_singleton_iff.1 e, moebiusAtInfinity_inv_apply]
    exact tendsto_nhds_unique
        (((continuous_moebiusAtInfinity f).tendsto a).comp (h.tendsto_apply hyb))
      ((h.tendsto_apply (fun e => hy (mem_singleton_iff.2 e))).congr fun n => hcomm n y)
  refine ⟨hfa, ?_⟩
  by_contra hfb
  obtain ⟨U, V, hU, hV, hbU, hfbV, hUV⟩ :=
    t2_separation (show b ≠ moebiusAtInfinity f⁻¹ b from fun e => hfb (by
      conv_lhs => rw [e]
      simpa using moebiusAtInfinity_inv_apply f⁻¹ b))
  obtain ⟨c, hc⟩ := (finite_singleton a).infinite_compl.nonempty
  have hca : c ≠ a := hc
  have hK1 : b ∉ Uᶜ := fun e => e hbU
  have hK2 : b ∉ moebiusAtInfinity f '' Vᶜ := by
    rintro ⟨y, hy, rfl⟩
    rw [moebiusAtInfinity_inv_apply] at hfbV
    exact hy hfbV
  have hne : moebiusAtInfinity f c ≠ a := fun e => hca (hfi (e.trans hfa.symm))
  obtain ⟨n, h1, h2⟩ := ((h.eventually_forall_mem hU.isClosed_compl.isCompact hK1
    (isOpen_compl_singleton.mem_nhds hca.symm)).and (h.eventually_forall_mem
      (hV.isClosed_compl.isCompact.image (continuous_moebiusAtInfinity f)) hK2
      (isOpen_compl_singleton.mem_nhds hne.symm))).exists
  obtain ⟨y, hy⟩ := (moebiusHomeomorph (g n)).surjective c
  rw [moebiusHomeomorph_apply] at hy
  by_cases hyU : y ∈ U
  · exact h2 _ ⟨y, fun hyV => hUV.ne_of_mem hyU hyV rfl, rfl⟩ (by rw [hcomm, hy]; rfl)
  · exact h1 y hyU hy

/-- **The fibre over infinity.**  Let a discrete commutative group `F` of Möbius transformations
of the upper half-plane be carried by a univalent map `φ` to translations, and let, for every
`R`, a compact set meet the translates of every point of the image that is not the centre of a
disc of radius `R` in it.  Then every point at which a continuous extension of `φ` to the closed
half-plane takes the value infinity is fixed by `F`. -/
theorem moebiusAtInfinity_eq_self_of_map_eq_infty {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ {z | 0 < z.im}) (hinj : InjOn φ {z | 0 < z.im})
    {Φ : OnePoint ℂ → OnePoint ℂ} (hΦ : ContinuousOn Φ closedUpper)
    (hΦφ : ∀ z : ℂ, 0 < z.im → Φ z = φ z)
    {F : Subgroup SL(2, ℂ)} [DiscreteTopology F] (hcomm : ∀ f ∈ F, ∀ g ∈ F, Commute f g)
    {τ : SL(2, ℂ) → ℂ} (hτ : ∀ f ∈ F, ∀ z : ℂ, 0 < z.im →
      ∃ w : ℂ, 0 < w.im ∧ moebiusAtInfinity f z = w ∧ φ w = φ z + τ f)
    (hcov : ∀ R : ℝ, ∃ Q : Set ℂ, IsCompact Q ∧ ∀ z : ℂ, 0 < z.im →
      (∃ f ∈ F, φ z - τ f ∈ Q) ∨ ball (φ z) R ⊆ φ '' {z | 0 < z.im})
    {x : OnePoint ℂ} (hx : x ∈ closedUpper) (hΦx : Φ x = ∞) {f : SL(2, ℂ)} (hf : f ∈ F) :
    moebiusAtInfinity f x = x := by
  have : FirstCountableTopology (OnePoint ℂ) := ⟨OnePoint.isCountablyGenerated_nhds⟩
  obtain ⟨p, hp, hpx⟩ := mem_closure_iff_seq_limit.1
    (show x ∈ closure ((↑) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ)) by rwa [closure_coe_upper])
  choose z hz hzp using hp
  obtain rfl : p = fun n => (z n : OnePoint ℂ) := funext fun n => (hzp n).symm
  have hmem : ∀ u : ℂ, 0 < u.im → (u : OnePoint ℂ) ∈ closedUpper := fun u hu =>
    coe_mem_closedUpper.2 hu.le
  have hlim : Tendsto (fun n => (φ (z n) : OnePoint ℂ)) atTop (𝓝 ∞) := by
    rw [← hΦx]
    refine ((hΦ x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hpx, Eventually.of_forall fun n => hmem _ (hz n)⟩)).congr fun n => ?_
    exact hΦφ _ (hz n)
  choose w hw hwz hwφ using fun n => hτ f hf (z n) (hz n)
  have hfz : Tendsto (fun n => (w n : OnePoint ℂ)) atTop (𝓝 (moebiusAtInfinity f x)) :=
    (((continuous_moebiusAtInfinity f).tendsto x).comp hpx).congr hwz
  -- the case of a frequently covered sequence
  by_cases hR : ∃ R : ℝ, ∃ Q : Set ℂ, IsCompact Q ∧ ∃ᶠ n in atTop, ∃ g ∈ F, φ (z n) - τ g ∈ Q
  swap
  · refine tendsto_nhds_unique hfz (tendsto_of_norm_sub_le hpx fun ε hε => ?_)
    obtain ⟨Q, hQ, hQcov⟩ := hcov (max (‖τ f‖ + 1) (‖τ f‖ / ε))
    have hev : ∀ᶠ n in atTop, ¬ ∃ g ∈ F, φ (z n) - τ g ∈ Q :=
      not_frequently.1 fun h => hR ⟨0, Q, hQ, h⟩
    filter_upwards [hev] with n hn
    have hball := (hQcov (z n) (hz n)).resolve_left hn
    have hd : ‖φ (w n) - φ (z n)‖ = ‖τ f‖ := by rw [hwφ, add_sub_cancel_left]
    have h := norm_sub_le_of_ball_subset hφ hinj (hz n) (hw n) hball
      (by rw [hd]; exact (lt_add_one _).trans_le (le_max_left _ _))
    rw [hd] at h
    have hpos : 0 < max (‖τ f‖ + 1) (‖τ f‖ / ε) :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine le_of_mul_le_mul_right (h.trans ?_) hpos
    calc ‖τ f‖ * ‖w n - conj (z n)‖ = ε * ‖w n - conj (z n)‖ * (‖τ f‖ / ε) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  -- an element carried to no translation fixes the half-plane
  by_cases hτf : τ f = 0
  · refine tendsto_nhds_unique hfz (hpx.congr fun n => ?_)
    exact congrArg _ (hinj (hw n) (hz n) (by rw [hwφ, hτf, add_zero])).symm
  obtain ⟨-, Q, hQ, hfr⟩ := hR
  obtain ⟨σ, hσ, hσQ⟩ := extraction_of_frequently_atTop hfr
  choose g hg hgQ using hσQ
  rcases exists_mem_forall_eq_or_tendsto hg with ⟨γ, -, ψ, hψ, hψγ⟩ | hg'
  · exfalso
    have hb := tendsto_coe_infty_iff.1 hlim
    obtain ⟨C, hC⟩ := hQ.isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := ((hb.comp (hσ.comp hψ).tendsto_atTop).eventually
      (eventually_gt_atTop (C + ‖τ γ‖))).exists
    have h1 := hC _ (hgQ (ψ n))
    rw [hψγ n] at h1
    have h2 := norm_le_norm_add_norm_sub' (φ (z (σ (ψ n)))) (τ γ)
    simp only [Function.comp_apply] at hn
    linarith
  obtain ⟨ψ, hψ, a, b, hab, -⟩ := exists_collapsesTo hg'
  obtain ⟨hfa, hfb⟩ := forall_moebiusAtInfinity_eq_self hab fun n => hcomm f hf _ (hg (ψ n))
  set W : Set (OnePoint ℂ) := closedUpper ∩ Φ ⁻¹' ((↑) '' Q)
  have hWc : IsCompact W := isCompact_closedUpper.of_isClosed_subset
    (hΦ.preimage_isClosed_of_isClosed isCompact_closedUpper.isClosed
      (hQ.image OnePoint.continuous_coe).isClosed) inter_subset_left
  have hbW : b ∉ W := by
    rintro ⟨hbc, q, -, hq⟩
    obtain ⟨p, hp, hpb⟩ := mem_closure_iff_seq_limit.1
      (show b ∈ closure ((↑) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ)) by rwa [closure_coe_upper])
    choose u hu hup using hp
    choose v hv hvu hvφ using fun n => hτ f hf (u n) (hu n)
    have hfv : Tendsto (fun n => (v n : OnePoint ℂ)) atTop (𝓝 b) := by
      rw [← hfb]
      exact (((continuous_moebiusAtInfinity f).tendsto b).comp hpb).congr fun n => by
        rw [Function.comp_apply, ← hup n, hvu n]
    have e1 : ∀ (s : ℕ → ℂ), (∀ n, 0 < (s n).im) →
        Tendsto (fun n => (s n : OnePoint ℂ)) atTop (𝓝 b) →
          Tendsto (fun n => φ (s n)) atTop (𝓝 q) := fun s hs hsb => by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff, hq]
      exact ((hΦ b hbc).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hsb, Eventually.of_forall fun n => hmem _ (hs n)⟩)).congr fun n => hΦφ _ (hs n)
    have h1 := e1 v hv hfv
    have h2 := (e1 u hu (hpb.congr fun n => (hup n).symm)).add_const (τ f)
    exact hτf (left_eq_add.1 (tendsto_nhds_unique (h1.congr hvφ) h2))
  choose t ht htz htφ using fun n =>
    hτ (g n)⁻¹ (inv_mem (hg n)) (z (σ n)) (hz _)
  have hz' : ∀ n, moebiusAtInfinity (g n) (t n) = (z (σ n) : OnePoint ℂ) := fun n => by
    rw [← htz n, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  have htQ : ∀ n, φ (t n) ∈ Q := fun n => by
    obtain ⟨u, hu, hue, huφ⟩ := hτ (g n) (hg n) (t n) (ht n)
    rw [hz', OnePoint.coe_eq_coe] at hue
    rw [← hue] at huφ
    rw [show φ (t n) = φ (z (σ n)) - τ (g n) by rw [huφ]; ring]
    exact hgQ n
  have hta : Tendsto (fun n => (z (σ (ψ n)) : OnePoint ℂ)) atTop (𝓝 a) :=
    (hab.tendsto hWc hbW (x := fun n => (t (ψ n) : OnePoint ℂ)) (Eventually.of_forall fun n =>
      ⟨hmem _ (ht _), by rw [mem_preimage, hΦφ _ (ht _)]; exact mem_image_of_mem _ (htQ _)⟩)).congr
      fun n => hz' (ψ n)
  have hxa : x = a := tendsto_nhds_unique (hpx.comp (hσ.comp hψ).tendsto_atTop) hta
  rw [hxa, hfa]

end Kleinian.Tile

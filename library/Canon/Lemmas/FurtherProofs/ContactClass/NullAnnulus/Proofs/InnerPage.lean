/-
The ring of a null tube as an inner page of two open books.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.NullTubes
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.ThinRing
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.StripPage

/-!
# The ring of a null tube as an inner page

A tube about a closed curve in a page that crosses one strip is thin near its core.  If it is a ring
for two open books, then it gives one inner page of both of them, in a common piece of their pages.

## Main results

* `FurtherProofs.ContactClass.IsPageRing.eventually_isThinRing`: rings are thin near their core.
* `FurtherProofs.ContactClass.IsPageRing.exists_isInnerPage`: the common inner page.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n n' d d' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ c s₀ : ℝ} {F : Fin d → ℝ × ℝ → M}
  {i : Fin d} {Λ : ℝ × ℂ → M}

/-- What holds near zero holds in all small balls. -/
theorem eventually_forall_norm_le {E : Type*} [NormedAddCommGroup E] {P : E → Prop}
    (h : ∀ᶠ z in 𝓝 0, P z) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, ‖z‖ ≤ r → P z := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr z hz
  exact h ((dist_zero_right z).trans_lt (hz.trans_lt hr.2))

omit [T2Space M] in
/-- Near its core a null tube misses a closed set that its core misses. -/
theorem IsNullTube.eventually_notMem (h : IsNullTube o Λ) {K : Set M} (hK : IsClosed K)
    (hΛ : ∀ β, Λ (β, 0) ∉ K) : ∀ᶠ z : ℂ in 𝓝 0, ∀ β, Λ (β, z) ∉ K := by
  have key : ∀ᶠ z : ℂ in 𝓝 0, ∀ β ∈ Icc (0 : ℝ) (0 + 2 * π), Λ (β, z) ∉ K := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun β _ => ?_
    have hc : Continuous fun q : ℂ × ℝ => Λ (q.2, q.1) := h.contMDiff.continuous.comp (by fun_prop)
    exact (hc.tendsto (0, β)).eventually (hK.isOpen_compl.mem_nhds (hΛ β))
  filter_upwards [key] with z hz β
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos β 0
  have h1 := hz _ (Ico_subset_Icc_self hm)
  have h2 : Λ (β + m * (2 * π), z) = Λ (β, z) :=
    Periodic.int_mul (f := fun β => Λ (β, z)) (fun β => h.periodic β z) m β
  rwa [zsmul_eq_mul, h2] at h1

/-- **Rings are thin** near their core. -/
theorem IsPageRing.eventually_isThinRing (h : IsPageRing o L ρ F i s₀ Λ)
    (hF : IsStripSystem ρ T δ F) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsThinRing L ρ F i s₀ Λ r := by
  -- the heights at which the tube is that of the strip
  obtain ⟨ε, ⟨hloc, hstr⟩, hε⟩ :=
    (((eventually_forall_norm_le h.eventually_isLocalDiffeomorphAt).and
      (eventually_forall_norm_le h.strip)).and self_mem_nhdsWithin).exists
  -- the other points of the strips
  let K : Set M := ⋃ j, F j '' {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) |
    j = i → ε ≤ |p.1 - s₀|}
  have hK : IsClosed K := by
    refine (isCompact_iUnion fun j => IsCompact.image_of_continuousOn ?_ ((hF.continuousOn j).mono
      fun p hp => ⟨hp.1.1, le_trans (by norm_num) hp.1.2.1, hp.1.2.2.trans (by norm_num)⟩)).isClosed
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    by_cases hj : j = i
    · simp only [hj, true_imp_iff]
      exact isClosed_le continuous_const (by fun_prop)
    · simp only [hj, false_imp_iff]
      exact isClosed_univ
  have hΛK : ∀ β, Λ (β, 0) ∉ K := fun β hβ => by
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hβ
    obtain ⟨rfl, h1⟩ := h.eq_of_mem j p hp.1 β he
    have h2 := hp.2 rfl
    rw [h1, sub_self, abs_zero] at h2
    exact h2.not_gt hε
  have hbox : ∀ᶠ y : ℝ in 𝓝 0, s₀ + y ∈ Ioo (0 : ℝ) 1 :=
    (continuous_const.add continuous_id).tendsto' (0 : ℝ) s₀ (add_zero s₀)
      (Ioo_mem_nhds hs₀.1 hs₀.2)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT Real.pi_pos, Ioo_mem_nhdsGT hε,
    eventually_forall_norm_le (h.eventually_notMem L.isClosed_carrier h.notMem),
    eventually_forall_norm_le h.angle, eventually_forall_norm_le hbox,
    eventually_forall_norm_le (h.eventually_notMem hK hΛK)] with r hr hrπ hrε hL hρ hb hrK
  have hinj : ∀ β β' z z', ‖z‖ ≤ ε → ‖z'‖ ≤ ε → Λ (β, z) = Λ (β', z') →
      z = z' ∧ ∃ k : ℤ, β - β' = k * (2 * π) := fun β β' z z' hz hz' =>
    (hloc (z, z') (max_le hz hz') β β').2
  have hle : ∀ {x : ℝ}, x ≤ r → x ≤ ε := fun hx => hx.trans hrε.2.le
  refine ⟨h.contMDiff.continuous, h.periodic, hr, hrπ.2, fun p => ?_,
    fun β β' z z' hz hz' => hinj β β' z z' (hle hz) (hle hz'), fun β z hz => hL z hz β,
    fun β z hz => hρ z hz β, hb, fun y hy => hstr y (hle hy), fun y hy β j p hp he => ?_⟩
  · exact (hloc (p.1.2, p.1.2) (max_le (hle p.2) (hle p.2)) p.1.1 p.1.1).1
  · have h1 : ¬ (j = i → ε ≤ |p.1 - s₀|) := fun h1 =>
      hrK ((y : ℂ) * Complex.I) ((norm_height y).trans_le hy) β
        (he ▸ mem_iUnion.2 ⟨j, p, ⟨hp, h1⟩, rfl⟩)
    push Not at h1
    obtain ⟨rfl, h2⟩ := h1
    refine ⟨rfl, ?_⟩
    have h3 := hstr (p.1 - s₀) h2.le (p.2 / 2)
        ⟨(le_div_iff₀ zero_lt_two).2 (le_trans (by norm_num) hp.2.1), (div_le_iff₀ zero_lt_two).2
        (hp.2.2.trans (by norm_num))⟩
    rw [add_sub_cancel, mul_div_cancel₀ _ two_ne_zero] at h3
    have h4 := (hinj _ _ _ _ ((norm_height _).trans_le h2.le) ((norm_height y).trans_le (hle hy))
      (h3.trans he)).1
    have h5 : p.1 - s₀ = y := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h4
    exact le_antisymm (sub_le_iff_le_add'.1 h5.le) (le_sub_iff_add_le'.1 h5.ge)

variable [CompactSpace M] [ConnectedSpace M] {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'}
  {ρ' : M → ℂ} {δ' : ℝ} {F' : Fin d' → ℝ × ℝ → M}

/-- The pages of an open book with strips are connected. -/
theorem IsStripBook.isPathConnected_openPage (hB : IsStripBook o T ρ δ F) :
    IsPathConnected (openPage L ρ) := by
  simpa [openPage] using isPathConnected_page hB.pos hB.isOpenBook.1 hB.apply_tube (-1)

/-- **The ring as an inner page.**  A null tube that is a ring for two open books gives an inner
page of both of them in a common piece of their pages. -/
theorem IsPageRing.exists_isInnerPage (hB : IsStripBook o T ρ δ F) (hB' : IsStripBook o T' ρ' δ' F')
    {i : Fin d} {i' : Fin d'} (hc : |c| < 1 / 4) {Λ : ℝ × ℂ → M}
    (h : IsPageRing o L ρ F i (crossTime c) Λ) (h' : IsPageRing o L' ρ' F' i' (crossTime c) Λ) :
    ∃ (Q A : Set M) (σ : ℝ → ℝ),
      IsInnerPage L ρ (fun j => contactStrip c (F j)) (fun _ : Unit => i) (fun _ => σ) Q ∧
      IsInnerPage L' ρ' (fun j => contactStrip c (F' j)) (fun _ : Unit => i') (fun _ => σ) Q ∧
      IsCommonPiece L ρ L' ρ' A ∧ closure Q ⊆ A ∧ Λ (π, 0) ∈ Q ∧
      EqOn (innerStrip (contactStrip c (F i)) σ) (innerStrip (contactStrip c (F' i')) σ)
        closedStrip := by
  obtain ⟨hmono, -, himage⟩ := crossShift_spec hc
  have hs₀ : crossTime c ∈ Ioo (0 : ℝ) 1 :=
    crossShift_half c ▸ himage (mem_image_of_mem _ (by norm_num))
  obtain ⟨r, h1, h2⟩ := ((h.eventually_isThinRing hB.isStripSystem hs₀).and
    (h'.eventually_isThinRing hB'.isStripSystem hs₀)).exists
  have hr := h1.pos
  -- the ends of the inner strip
  have hcont : Continuous (crossShift c) := by
    unfold crossShift
    fun_prop
  have hev := hcont.continuousAt.eventually (Icc_mem_nhds (a := crossTime c - r / 2)
    (b := crossTime c + r / 2) (x := crossShift c (1 / 2)) (by rw [crossShift_half]; linarith)
    (by rw [crossShift_half]; linarith))
  obtain ⟨x, hx, hx'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨y, hy, hy'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  obtain ⟨σ, hσ, rfl, rfl⟩ := exists_isStripChange ⟨hx'.1.le, hx'.2⟩ ⟨hy'.1, hy'.2.le⟩
  set a := crossShift c (σ 0) - crossTime c with ha
  set b := crossShift c (σ 1) - crossTime c with hb
  have h01 : σ 0 ∈ Icc (0 : ℝ) 1 ∧ σ 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨hσ.mapsTo (by simp), hσ.mapsTo (by simp)⟩
  have h3 := hmono h01.1 (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hx'.2
  have h4 := hmono (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) h01.2 hy'.1
  rw [crossShift_half] at h3 h4
  have ha0 : a < 0 := sub_neg.2 h3
  have hb0 : 0 < b := sub_pos.2 h4
  have har : -(r / 2) ≤ a := by linarith [hx.1]
  have hbr : b ≤ r / 2 := by linarith [hy.2]
  have hP := hB.isPathConnected_openPage
  have hP' := hB'.isPathConnected_openPage
  refine ⟨ringPart Λ (Ioo a b), ringPart Λ (Icc (-(r / 2)) (r / 2)), σ,
    h1.isInnerPage hB.isStripSystem hP (by linarith) (ha0.trans hb0) (by linarith) hc hσ
      (add_sub_cancel _ _).symm (add_sub_cancel _ _).symm,
    h2.isInnerPage hB'.isStripSystem hP' (by linarith) (ha0.trans hb0) (by linarith) hc hσ
      (add_sub_cancel _ _).symm (add_sub_cancel _ _).symm,
    h1.isCommonPiece h2 hB.isStripSystem hB'.isStripSystem hP hP'
      (fun x hx => (hB.isOpenBook.1 x hx).1.mdifferentiableAt (by simp)) (half_pos hr)
      (half_lt_self hr),
    closure_minimal (image_mono (prod_mono_right
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc har hbr)))) h1.isCompact_ringPart.isClosed,
    ⟨(π, 0), ⟨trivial, ha0, hb0⟩, by simp⟩, fun w hw => ?_⟩
  have hw' := hσ.mapsTo_changeStrip hw
  have hq := contactStrip_coord_mem (p := ((changeStrip σ w).re, (changeStrip σ w).im)) hc hw'
  have h5 := hmono.monotoneOn h01.1 hw'.1 (hσ.strictMonoOn.monotoneOn (by simp) hw.1 hw.1.1)
  have h6 := hmono.monotoneOn hw'.1 h01.2 (hσ.strictMonoOn.monotoneOn hw.1 (by simp) hw.1.2)
  have h7 : |crossShift c (changeStrip σ w).re - crossTime c| ≤ r :=
    abs_le.2 ⟨by linarith, by linarith⟩
  exact (h1.strip_eq hq.2 h7).symm.trans (h2.strip_eq hq.2 h7)

end FurtherProofs.ContactClass

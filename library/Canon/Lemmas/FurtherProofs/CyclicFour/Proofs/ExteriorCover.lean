/-
The exterior of the ball along a Whitney circle, in a simply connected covering.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.ComplementCover
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Exterior

/-!
# The exterior of a ball along a Whitney circle

A small ball along the frontier of a Whitney disc is pushed, inside an open set which misses the
frontier, onto its sphere.  So the exterior of the ball is a deformation retract of the set, and
its preimage in a simply connected covering of the set is simply connected.  The exterior is a
manifold with boundary.

## Main results

* `FurtherProofs.CyclicFour.exists_deformation_exterior`: the deformation.
* `FurtherProofs.CyclicFour.isSimplyConnected_preimage_exterior`: the covering.
* `FurtherProofs.CyclicFour.exists_manifold_exterior`: the manifold.
-/

open Set Function Filter Topology Metric Canon HandleCalculus.Wall SimplyConnectedFour
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.CyclicFour

/-- **Pushing off the frontier**, at all times: a small closed ball less the frontier is deformed
onto its sphere. -/
theorem exists_deformation_sphere {δ : ℝ} (hδ : δ < 1) :
    ∃ ρ : I × (ℂ × ℂ) → ℂ × ℂ,
      ContinuousOn ρ (univ ×ˢ {z | z.1 ∈ whitneyInterior ∧ ballExcess δ z ≤ 0}) ∧
      ∀ z : ℂ × ℂ, z.1 ∈ whitneyInterior → ballExcess δ z ≤ 0 →
        (∀ t, (ρ (t, z)).1 ∈ whitneyInterior ∧ ballExcess δ (ρ (t, z)) ≤ 0) ∧
        ballExcess δ (ρ (1, z)) = 0 ∧ ρ (0, z) = z ∧
        (ballExcess δ z = 0 → ∀ t, ρ (t, z) = z) := by
  set K : Set (ℂ × ℂ) := {z | z.1 ∈ whitneyInterior ∧ ballExcess δ z ≤ 0} with hK
  -- the factor, the new coordinate
  let top : ℂ × ℂ → ℝ := fun z => δ * discHeight z.1 / (discHeight z.1 ^ 2 + ‖z.2‖ ^ 2)
  let lam : I × (ℂ × ℂ) → ℝ := fun q => 1 + q.1 * (top q.2 - 1)
  let rad : I × (ℂ × ℂ) → ℝ := fun q =>
    √((lam q * discHeight q.2.1)⁻¹ - 1) / ‖discCoordinate q.2.1‖
  have hfacts : ∀ z ∈ K, 0 < discHeight z.1 ∧ 0 < discHeight z.1 ^ 2 + ‖z.2‖ ^ 2 ∧ 1 ≤ top z ∧
      top z * discHeight z.1 ≤ δ ∧ discCoordinate z.1 ≠ 0 := fun z hz => by
    have hh := discHeight_pos_iff.2 hz.1
    have hD : 0 < discHeight z.1 ^ 2 + ‖z.2‖ ^ 2 := by positivity
    have h := hz.2
    simp only [ballExcess] at h
    have hd0 : 0 < δ := by nlinarith
    have h1 : 1 ≤ top z := (one_le_div hD).2 (by linarith)
    have h2 : top z * discHeight z.1 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD]
      nlinarith [mul_nonneg hd0.le (sq_nonneg ‖z.2‖)]
    refine ⟨hh, hD, h1, h2, fun hc => ?_⟩
    have : discHeight z.1 = 1 := by rw [discHeight_of_mem hz.1, hc]; simp
    nlinarith
  have hl : ∀ z ∈ K, ∀ t : I, 1 ≤ lam (t, z) ∧ lam (t, z) ≤ top z := fun z hz t => by
    have h1 := (hfacts z hz).2.2.1
    have h2 := mul_nonneg t.2.1 (sub_nonneg.2 h1)
    have h3 := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.2 h1)
    exact ⟨by simp only [lam]; linarith, by simp only [lam]; linarith⟩
  have hexc : ∀ z ∈ K, ∀ t : I,
      ballExcess δ (discPoint (rad (t, z) • discCoordinate z.1), lam (t, z) • z.2) =
        lam (t, z) * (discHeight z.1 ^ 2 + ‖z.2‖ ^ 2) * (lam (t, z) - top z) := fun z hz t => by
    obtain ⟨hh, hD, h1, h2, hw⟩ := hfacts z hz
    obtain ⟨hl1, hl2⟩ := hl z hz t
    have hT : 0 < lam (t, z) * discHeight z.1 := by positivity
    have hT1 : lam (t, z) * discHeight z.1 ≤ 1 := by nlinarith
    have hn : ‖rad (t, z) • discCoordinate z.1‖ ^ 2 = (lam (t, z) * discHeight z.1)⁻¹ - 1 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_pow,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw), Real.sq_sqrt (sub_nonneg.2 ((one_le_inv₀ hT).2 hT1))]
    simp only [ballExcess]
    have ht : top z * (discHeight z.1 ^ 2 + ‖z.2‖ ^ 2) = δ * discHeight z.1 :=
      div_mul_cancel₀ _ hD.ne'
    rw [discHeight_discPoint, hn, add_sub_cancel, inv_inv, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ lam (t, z))]
    linear_combination lam (t, z) * ht
  have hfix : ∀ z ∈ K, ∀ t : I, lam (t, z) = 1 →
      (discPoint (rad (t, z) • discCoordinate z.1), lam (t, z) • z.2) = z := fun z hz t h1 => by
    have hr : rad (t, z) = 1 := by
      simp only [rad, h1, one_mul, discHeight_of_mem hz.1, inv_inv, add_sub_cancel_left,
        Real.sqrt_sq (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.2 (hfacts z hz).2.2.2.2)
    simp only [h1, hr, one_smul, discPoint_discCoordinate hz.1]
  have hhc : ContinuousOn (fun q : I × (ℂ × ℂ) => discHeight q.2.1) (univ ×ˢ K) := fun q hq =>
    ((contDiffAt_discHeight hq.2.1).continuousAt.comp (f := fun q : I × (ℂ × ℂ) => q.2.1)
      (by fun_prop)).continuousWithinAt
  have hwc : ContinuousOn (fun q : I × (ℂ × ℂ) => discCoordinate q.2.1) (univ ×ˢ K) := fun q hq =>
    ((contDiffAt_discCoordinate hq.2.1).continuousAt.comp (f := fun q : I × (ℂ × ℂ) => q.2.1)
      (by fun_prop)).continuousWithinAt
  have hlam : ContinuousOn lam (univ ×ˢ K) := by
    have h2 : ContinuousOn (fun q : I × (ℂ × ℂ) => ‖q.2.2‖ ^ 2) (univ ×ˢ K) := by fun_prop
    have ht : ContinuousOn (fun q : I × (ℂ × ℂ) => (q.1 : ℝ)) (univ ×ˢ K) := by fun_prop
    exact continuousOn_const.add (ht.mul (((continuousOn_const.mul hhc).div ((hhc.pow 2).add h2)
      fun q hq => (hfacts q.2 hq.2).2.1.ne').sub continuousOn_const))
  have hrad : ContinuousOn rad (univ ×ˢ K) :=
    (Real.continuous_sqrt.comp_continuousOn (((hlam.mul hhc).inv₀ fun q hq => (mul_pos
      (one_pos.trans_le (hl q.2 hq.2 q.1).1) (hfacts q.2 hq.2).1).ne').sub continuousOn_const)).div
        hwc.norm fun q hq => norm_ne_zero_iff.2 (hfacts q.2 hq.2).2.2.2.2
  refine ⟨fun q => (discPoint (rad q • discCoordinate q.2.1), lam q • q.2.2),
    (contDiff_discPoint.continuous.comp_continuousOn (hrad.smul hwc)).prodMk
      (hlam.smul (by fun_prop)), fun z hz hz' => ?_⟩
  have hzK : z ∈ K := ⟨hz, hz'⟩
  obtain ⟨hh, hD, h1, -, -⟩ := hfacts z hzK
  refine ⟨fun t => ⟨discPoint_mem _, ?_⟩, ?_, hfix z hzK 0 (by simp [lam]), fun h0 t => hfix z hzK t ?_⟩
  · rw [hexc z hzK t]
    obtain ⟨hl1, hl2⟩ := hl z hzK t
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hl2)
  · rw [hexc z hzK 1]
    simp [lam]
  · have htop : top z = 1 := by
      simp only [ballExcess] at h0
      exact (div_eq_one_iff_eq hD.ne').2 (by linarith)
    simp [lam, htop]

variable {X : ClosedFour} {S : Set X.carrier} {F G : SphereModel → X.carrier}
  {Φ : ℂ × ℂ → X.carrier} {U N : Set (ℂ × ℂ)} {δ : ℝ}

/-- **The exterior is a deformation retract.** -/
theorem exists_deformation_exterior (hΦ : IsFullModel S F G Φ U N) (hcap : closedWedge δ ⊆ U)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ h : C(I × ↥S, ↥S), (∀ y, h (0, y) = y) ∧
      (∀ y, (h (1, y) : X.carrier) ∈ exterior S (fun _ : Unit => Φ) δ) ∧
      ∀ t (y : ↥S), (y : X.carrier) ∈ exterior S (fun _ : Unit => Φ) δ → h (t, y) = y := by
  classical
  obtain ⟨ρ, hρc, hρ⟩ := exists_deformation_sphere hδ1
  have hΦ' : ∀ _ : Unit, IsFullModel S F G Φ U N := fun _ => hΦ
  have hdisj : Pairwise (Disjoint on fun _ : Unit => Φ '' U) := Subsingleton.pairwise
  have hext : ∀ z ∈ U, z.1 ∈ whitneyInterior →
      (Φ z ∈ exterior S (fun _ : Unit => Φ) δ ↔ 0 ≤ ballExcess δ z) := fun z hz hi =>
    apply_mem_exterior_iff hΦ' hdisj (fun _ => hcap) (k := ()) hz hi
  have hΦc : ContinuousOn Φ U := continuousOn_models hΦ' ()
  have hemb : IsClosedEmbedding ((closedWedge δ).domRestrict Φ) := by
    have := isCompact_iff_compactSpace.1 (isCompact_closedWedge hδ)
    exact Continuous.isClosedEmbedding (hΦc.mono hcap).domRestrict
      (injOn_iff_injective.1 (hΦ.injOn.mono hcap))
  let piece : Set ↥S := {x | (x : X.carrier) ∈ range ((closedWedge δ).domRestrict Φ)}
  -- the point of the piece in the model
  let pre : piece → closedWedge δ := fun x =>
    hemb.toHomeomorph.symm ⟨((x : ↥S) : X.carrier), x.2⟩
  have hpre : ∀ x : piece, Φ (pre x) = ((x : ↥S) : X.carrier) := fun x =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨((x : ↥S) : X.carrier), x.2⟩)
  have hprei : ∀ x : piece, (pre x : ℂ × ℂ).1 ∈ whitneyInterior ∧ ballExcess δ (pre x) ≤ 0 :=
    fun x => ⟨fst_mem_of_apply_mem hΦ' (fun _ => hcap) (k := ()) (pre x).2
      (by rw [hpre]; exact (x : ↥S).2), sub_nonpos.2 (pre x).2.2⟩
  have hpush : ∀ (t : I) (x : piece), ρ (t, pre x) ∈ U ∧ (ρ (t, pre x)).1 ∈ whitneyInterior :=
    fun t x => by
    obtain ⟨h1, h2⟩ := (hρ _ (hprei x).1 (hprei x).2).1 t
    exact ⟨hcap ⟨whitneyInterior_subset h1, sub_nonpos.1 h2⟩, h1⟩
  let R : I × ↥S → X.carrier := fun q =>
    if h : q.2 ∈ piece then Φ (ρ (q.1, pre ⟨q.2, h⟩)) else q.2
  have hRp : ∀ (t : I) (x : piece), R (t, x) = Φ (ρ (t, pre x)) := fun t x => dif_pos x.2
  have hRK : ∀ (t : I) (x : ↥S), (x : X.carrier) ∈ exterior S (fun _ : Unit => Φ) δ →
      R (t, x) = x := fun t x hx => by
    by_cases h : x ∈ piece
    · have h0 : ballExcess δ (pre ⟨x, h⟩) = 0 := le_antisymm (hprei ⟨x, h⟩).2
        ((hext _ (hcap (pre ⟨x, h⟩).2) (hprei ⟨x, h⟩).1).1 (by rw [hpre]; exact hx))
      rw [hRp t ⟨x, h⟩, (hρ _ (hprei ⟨x, h⟩).1 (hprei ⟨x, h⟩).2).2.2.2 h0 t, hpre]
    · exact dif_neg h
  have hRS : ∀ q, R q ∈ S := fun ⟨t, x⟩ => by
    by_cases h : x ∈ piece
    · obtain ⟨h1, h2⟩ := hpush t ⟨x, h⟩
      rw [hRp t ⟨x, h⟩]
      exact (hΦ.mem_iff _ (hΦ.subset h1)).2 (notMem_sheets_of_fst_mem h2)
    · rw [show R (t, x) = x from dif_neg h]
      exact x.2
  have hopen : IsOpen (Φ '' wedge δ) := isOpen_iff_mem_nhds.2 fun _ ⟨z, hz, hzx⟩ => hzx ▸ by
    obtain ⟨e, hze, heq⟩ := hΦ.isLocalDiffeomorphAt z
      (hΦ.subset (hcap (wedge_subset_closedWedge δ hz)))
    refine mem_of_superset ((e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (e.open_source.inter (isOpen_wedge δ)) inter_subset_left).mem_nhds
        ⟨z, ⟨hze, hz⟩, (heq hze).symm⟩) ?_
    rintro _ ⟨w, ⟨hw, hwb⟩, rfl⟩
    exact ⟨w, hwb, heq hw⟩
  have hRc : Continuous R := by
    let A : Set (I × ↥S) := {q | q.2 ∈ piece}
    let B : Set (I × ↥S) := {q | (q.2 : X.carrier) ∉ Φ '' wedge δ}
    have hB : ∀ q ∈ B, (q.2 : X.carrier) ∈ exterior S (fun _ : Unit => Φ) δ := fun q hq =>
      ⟨q.2.2, fun h => hq (by simpa using h)⟩
    have hAB : A ∪ B = univ := eq_univ_of_forall fun q => by
      by_cases h : (q.2 : X.carrier) ∈ Φ '' wedge δ
      · obtain ⟨z, hz, hzx⟩ := h
        exact Or.inl ⟨⟨z, wedge_subset_closedWedge δ hz⟩, hzx⟩
      · exact Or.inr h
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have hp : Continuous fun q : A => ((q : I × ↥S).1, (pre ⟨(q : I × ↥S).2, q.2⟩ : ℂ × ℂ)) :=
        (continuous_fst.comp continuous_subtype_val).prodMk (continuous_subtype_val.comp
          (hemb.toHomeomorph.symm.continuous.comp ((continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))
      exact (hΦc.comp_continuous (hρc.comp_continuous hp fun q => ⟨trivial, hprei _⟩)
        fun q => (hpush _ _).1).congr fun q => (hRp (q : I × ↥S).1 ⟨(q : I × ↥S).2, q.2⟩).symm
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun q hq =>
        hRK q.1 q.2 (hB q hq)
    · exact hemb.isClosed_range.preimage (continuous_subtype_val.comp continuous_snd)
    · exact hopen.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)
  refine ⟨⟨fun q => ⟨R q, hRS q⟩, hRc.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => ?_,
    fun t y hy => Subtype.ext (hRK t y hy)⟩
  · show R (0, y) = y
    by_cases h : y ∈ piece
    · rw [hRp 0 ⟨y, h⟩, (hρ _ (hprei ⟨y, h⟩).1 (hprei ⟨y, h⟩).2).2.2.1, hpre]
    · exact dif_neg h
  · show R (1, y) ∈ _
    by_cases h : y ∈ piece
    · obtain ⟨h1, h2⟩ := hpush 1 ⟨y, h⟩
      rw [hRp 1 ⟨y, h⟩]
      exact (hext _ h1 h2).2 (hρ _ (hprei ⟨y, h⟩).1 (hprei ⟨y, h⟩).2).2.1.ge
    · rw [show R (1, y) = y from dif_neg h]
      refine ⟨y.2, fun hw => h ?_⟩
      obtain ⟨_, z, hz, hzx⟩ := mem_iUnion.1 hw
      exact ⟨⟨z, wedge_subset_closedWedge δ hz⟩, hzx⟩

/-- **The exterior in a simply connected covering.** -/
theorem isSimplyConnected_preimage_exterior {E : Type*} [TopologicalSpace E]
    [SimplyConnectedSpace E] {q : E → ↥S} (hq : IsCoveringMap q) (hqs : Surjective q)
    (hΦ : IsFullModel S F G Φ U N) (hcap : closedWedge δ ⊆ U) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSimplyConnected (q ⁻¹' (Subtype.val ⁻¹' exterior S (fun _ : Unit => Φ) δ)) := by
  obtain ⟨h, h0, h1, hfix⟩ := exists_deformation_exterior hΦ hcap hδ hδ1
  refine DiscEmbedding.isSimplyConnected_preimage_of_push hq ?_ fun x hx K _ =>
    ⟨h, h0, fun t => hfix t x hx, fun t y hy => ?_, fun y _ => h1 y⟩
  · have : Nonempty E := inferInstance
    obtain ⟨e, he⟩ := hqs (h (1, q (Classical.arbitrary E)))
    exact ⟨e, by rw [mem_preimage, he]; exact h1 _⟩
  · rw [hfix t y hy]
    exact hy

/-- **The exterior is a manifold** with boundary the sphere of the ball; maps into it are smooth as
soon as they are smooth into the manifold around. -/
theorem exists_manifold_exterior (hS : IsOpen S) (hΦ : IsFullModel S F G Φ U N)
    (hcap : closedWedge δ ⊆ U) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 4) ↥(exterior S (fun _ : Unit => Φ) δ))
      (_ : IsManifold (𝓡∂ 4) ∞ ↥(exterior S (fun _ : Unit => Φ) δ)),
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
        (Subtype.val : ↥(exterior S (fun _ : Unit => Φ) δ) → X.carrier) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4)
        (Subtype.val : ↥(exterior S (fun _ : Unit => Φ) δ) → X.carrier) x)) ∧
      (∀ x : ↥(exterior S (fun _ : Unit => Φ) δ), (𝓡∂ 4).IsBoundaryPoint x ↔
        (x : X.carrier) ∈ ⋃ _ : Unit, Φ '' (closedWedge δ \ wedge δ)) ∧
      ∀ {E' H' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
        {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
        {f : Y → ↥(exterior S (fun _ : Unit => Φ) δ)} {s : Set Y} {y : Y},
        ContMDiffWithinAt J (𝓡∂ 4) ∞ (Subtype.val ∘ f) s y →
          ContMDiffWithinAt J (𝓡∂ 4) ∞ f s y := by
  have hΦ' : ∀ _ : Unit, IsFullModel S F G Φ U N := fun _ => hΦ
  have hdisj : Pairwise (Disjoint on fun _ : Unit => Φ '' U) := Subsingleton.pairwise
  have hnhds : ∀ x : ↥(exterior S (fun _ : Unit => Φ) δ), _ := fun x =>
    exterior_mem_nhds_iff hΦ' hdisj (fun _ => hcap) hS hδ hδ1 x.2
  obtain ⟨cs, hm, hval, hbij, hbd, hmaps⟩ := Manifold.exists_manifold_cut
    (K := exterior S (fun _ : Unit => Φ) δ) fun x hx => by
      by_cases hs : x ∈ ⋃ _ : Unit, Φ '' (closedWedge δ \ wedge δ)
      · obtain ⟨-, z, hz, rfl⟩ := mem_iUnion.1 hs
        exact Or.inr ⟨isInteriorPoint _, exists_regular_level hΦ' hdisj (fun _ => hcap) (k := ())
          hδ1 (hcap hz.1) (fst_mem_of_apply_mem hΦ' (fun _ => hcap) (k := ()) hz.1 hx.1)
          (le_antisymm (sub_nonpos.2 hz.1.2) (not_lt.1 fun hlt => hz.2
            ⟨fst_mem_of_apply_mem hΦ' (fun _ => hcap) (k := ()) hz.1 hx.1, sub_neg.1 hlt⟩))⟩
      · exact Or.inl ((hnhds ⟨x, hx⟩).2 hs)
  refine ⟨cs, hm, hval, hbij, fun x => ?_, hmaps⟩
  rw [hbd, hnhds, not_not, or_iff_right]
  exact fun hb => ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (isInteriorPoint _)

end FurtherProofs.CyclicFour

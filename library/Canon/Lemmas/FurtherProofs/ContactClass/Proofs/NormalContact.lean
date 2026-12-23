/-
A contact form in normal form with respect to an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedExistence
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.NormalForm
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.GreatCircleFix

/-!
# A contact form in normal form

An open book with an explicit page has an adapted contact form whose pages, away from the binding
and from one page, are charts with the Liouville form of the page.

## Main results

* `ContactClass.IsBookPage.exists_isSlabChart`: the contact form.
-/

open Set Function Module Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace ContactClass

/-- Above the seam the angle measured from it is smooth. -/
theorem neg_I_mul_mem_slitPlane_of_lt {z : ℂ} (h1 : ‖z‖ = 1) (h : -1 / 2 < z.im) :
    -Complex.I * z ∈ Complex.slitPlane := by
  have h2 := Complex.sq_norm_sub_sq_im z
  rw [Complex.mem_slitPlane_iff, show (-Complex.I * z).re = z.im by simp,
    show (-Complex.I * z).im = -z.re by simp, neg_ne_zero]
  by_contra! h3
  rw [h1, h3.2] at h2
  nlinarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ}

/-- The differential of a tube made thinner. -/
theorem mfderiv_scale_self (T : Knot.Tube L) {c : ℝ} (hc : c ≠ 0) (i : Fin n) (p v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.scale c hc i) p v =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (p.1, (c : ℂ) * p.2) (v.1, (c : ℂ) * v.2) := by
  have h := T.mfderiv_scale c hc i p v
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- The differential of the angle measured from a seam is the turning form of the angle. -/
theorem mfderiv_seamAngle {c : ℂ} {x : M} (hπ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hx : ‖π x‖ = 1) (hs : c * π x ∈ Complex.slitPlane) (v : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => seamAngle c (π x)) x v) =
      (conj (π x) * dC π x v).im := by
  refine (mfderiv_comp_apply x ((contDiffAt_seamAngle hs).contMDiffAt.mdifferentiableAt (by simp))
    (hπ.mdifferentiableAt (by simp)) v).trans ?_
  rw [mfderiv_eq_fderiv]
  exact fderiv_seamAngle hx hs _

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [Nonempty P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M} {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- **A contact form in normal form.**  Away from the closed tubes and from one page it is a
multiple of the angle added to the Liouville form of the page. -/
theorem IsBookPage.exists_isSlabChart (h : IsBookPage o π T H j B lam φ) :
    ∃ (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (C : ℝ), IsContactForm o α ∧
      IsSupportingOpenBook.IsAdapted o L π α ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
        0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))]) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T i p)
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0) ∧
      B.IsSlabChart lam α C
        {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im}
        (fun x => seamAngle (-Complex.I) (π x)) (pageCoord π H j φ (-Complex.I)) := by
  obtain ⟨μ, hμ, hμ', hpos, hrot, hW⟩ := h.exists_isAdapted
  have hB := h.isOpenBook
  have hsm := fun x hx => (hB.1 x hx).1
  set T' := T.scale (1 / 2 : ℝ) (by norm_num) with hT'
  have hT'o : T'.PreservesOrientation o :=
    Knot.Tube.scale_preservesOrientation' h.preservesOrientation one_half_pos
  have hπ' : ∀ i t (w : ℂ), w ≠ 0 → π (T' i (t, w)) = w / (‖w‖ : ℂ) := fun i t w hw => by
    rw [hT', Knot.Tube.scale_apply, h.angle_tube i t _ (mul_ne_zero (by norm_num) hw), norm_mul]
    have := norm_ne_zero_iff.2 hw
    push_cast
    field_simp
    norm_num
  have hF := ContactClass.contMDiff_bookFunction hsm hπ'
  -- the turning form does not see the direction of the tubes
  have e1 : ∀ w : ℂ, ((1 / 2 : ℝ) : ℂ) * (2 * w) = w := fun w => by
    push_cast
    ring
  have e2 : ∀ w : ℂ, (2 : ℂ) * (1 / 2 * w) = w := fun w => by ring
  have hTp : ∀ i (p : ℝ × ℂ), T i p = T' i (p.1, 2 * p.2) := fun i p => by
    rw [hT', Knot.Tube.scale_apply, e1]
  have hTd : ∀ i (p v : ℝ × ℂ), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (p.1, 2 * p.2) (v.1, 2 * v.2) := fun i p v => by
    rw [hT', mfderiv_scale_self]
    simp only [e1 v.2]
    exact congrArg (fun q => (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q v))
      (Prod.ext rfl (e1 p.2).symm : p = (p.1, ((1 / 2 : ℝ) : ℂ) * (2 * p.2)))
  have hF0 : ∀ i (p v : ℝ × ℂ), dC (bookFunction π T') (T i p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v) = fderiv ℝ radialMap (2 * p.2) (2 * v.2) :=
    fun i p v => by
      have h1 := mfderiv_bookFunction_apply hsm hπ' i (p.1, 2 * p.2) (v.1, 2 * v.2)
      rw [← hTd, ← hTp] at h1
      exact h1
  have hFt : ∀ i (p : ℝ × ℂ), dC (bookFunction π T') (T i p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))) = 0 := fun i p => by
    rw [hF0, mul_zero, map_zero]
  have hpos' : ∀ i (q : ℝ × ℂ), ‖q.2‖ ≤ 1 → ∀ q', q' = (q.1, 2 * q.2) →
      0 < μ (T' i q') ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) q' ((1 : ℝ), (0 : ℂ))] := by
    rintro i q hq _ rfl
    have h1 := hpos i q hq
    rw [hTd, hTp] at h1
    simpa only [mul_zero] using h1
  obtain ⟨C₀, hC₀⟩ := exists_isContactForm_add_smul hB hT'o hπ' hμ hμ' fun w hw i t _ =>
    hpos' i (t, 1 / 2 * w) (by
      have := mem_closedBall_zero_iff.1 hw
      rw [norm_mul]
      norm_num
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans this) (t, w) (by rw [e2])
  let C := max C₀ 1
  refine ⟨μ + C • turningForm (bookFunction π T'), C, hC₀ C (le_max_left _ _),
    isAdapted_add_smul_turningForm hB hπ' hμ hμ' C, fun i p hp => ?_, fun i p hp => ?_, ?_⟩
  · have h1 := turningForm_apply hF (T i p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)))
    rw [hFt, mul_zero, Complex.zero_im] at h1
    refine lt_of_lt_of_eq (hpos i p hp) ?_
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, h1, smul_zero, add_zero]
  · have h1 := extDeriv_turningForm_apply hF (T i p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2))
    rw [hFt, map_zero, zero_mul, Complex.zero_im, mul_zero] at h1
    rw [Manifold.extDeriv_add hμ ((isSmoothForm_turningForm hF).const_smul C),
      Manifold.extDeriv_smul]
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, h1, smul_zero, add_zero]
    exact hrot i p hp
  -- the slab chart
  have hL : ∀ x ∉ T'.closedTube, x ∉ ⋃ i, range (L i) := fun x hx hb => hx (by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hb
    exact mem_iUnion.2 ⟨j, (s, 0), ⟨mem_univ _, by simp⟩, T'.core j s⟩)
  have hslit : ∀ x ∉ ⋃ i, range (L i), -1 / 2 < (π x).im → -Complex.I * π x ∈ Complex.slitPlane :=
    fun x hx => neg_I_mul_mem_slitPlane_of_lt (hB.1 x hx).2.1
  have hc : ‖-Complex.I‖ = 1 := by simp
  have hWo : IsOpen {x | x ∉ T'.closedTube ∧ -1 / 2 < (π x).im} := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun x => (π x).im)
      (s := (T'.closedTube)ᶜ) (t := Ioi (-1 / 2)) (fun x hx => ?_)
      T'.isCompact_closedTube.isClosed.isOpen_compl isOpen_Ioi
    exact (Complex.continuous_im.continuousAt.comp
      (hsm x (hL x hx)).continuousAt).continuousWithinAt
  refine ⟨hWo, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_,
    lt_max_of_lt_right one_pos, fun x hx v => ?_⟩
  · have h1 := hslit x (hL x hx.1) hx.2
    exact ((contDiffAt_seamAngle h1).contMDiffAt.comp x (hsm x (hL x hx.1))).contMDiffWithinAt
  · exact (h.contMDiffAt_pageCoord hc (hL x hx.1) (hslit x (hL x hx.1) hx.2)).contMDiffWithinAt
  · obtain ⟨p, hp, hpx, -⟩ := h.exists_turn_eq hc (hL x hx.1)
    obtain ⟨p', hp', hpy, -⟩ := h.exists_turn_eq hc (hL y hy.1)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    have h3 : p = p' := h.injective_coord (hp.trans (h2.trans hp'.symm))
    have h1' : seamAngle (-Complex.I) (π x) = seamAngle (-Complex.I) (π y) := h1
    rw [← hpx, ← hpy, h1', h3]
  · obtain ⟨p, hp, -, h1⟩ := h.exists_turn_eq hc (hL x hx.1)
    rwa [hp] at h1
  · have he : bookFunction π T' =ᶠ[𝓝 x] π := by
      filter_upwards [T'.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx.1] with y hy
      exact bookFunction_of_notMem hπ' hy
    have h1 := turningForm_apply hF x v
    rw [he.self_of_nhds, show dC (bookFunction π T') x v = dC π x v from
      congrArg (fun A : Space3 →L[ℝ] ℂ => A v) he.mfderiv_eq,
      ← mfderiv_seamAngle (hsm x (hL x hx.1)) (hB.1 x (hL x hx.1)).2.1
        (hslit x (hL x hx.1) hx.2)] at h1
    rw [add_comm, ← hW x hx.1 hx.2 v, ← h1]
    rfl

end ContactClass

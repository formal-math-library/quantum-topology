/-
Legendrian loops at a point of a page are moved near this page, in general position.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.GrayFixed
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopDirections
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PositionFixing
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PushFixing
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.SlabDisc
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.GenericSystem
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold.DeRhamHomotopy

/-!
# Legendrian loops near a page

Dual loops that are Legendrian for a contact form are carried into a thin slab about a page of an
open book that supports this form, by an isotopy that fixes their common point.  There they are in
general position over the disc with bands.

## Main results

* `ContactClass.IsBookPage.exists_isGenericSystem`: the loops near the page.
-/

open Set Filter Function Manifold3 GaugeAnalysis.ContactExistence FurtherProofs.ContactClass
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {M : Type} [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}
  {P : Type} [TopologicalSpace P] [Nonempty P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {H : ℝ → M → M} {j : P → M} {φ : P → Y}

/-- **Legendrian loops near a page.**  Let an open book with an explicit page support the form `β`.
Dual loops that are Legendrian for `β` and begin at a point `w` of the page of angle `π`, over
neither the skeleton nor the middle of a band, are carried near this page by an isotopy that fixes
`w` and carries the contact structure of `β` to that of an adapted form with a slab chart.  There
they are in general position. -/
theorem IsBookPage.exists_isGenericSystem (h : IsBookPage o π T H j B lam φ)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hβ : IsSupportingOpenBook o β L π)
    {n' : ℕ} {L' : Knot.Link (𝓡 3) M n'} {π' : M → ℂ} {κ : Type*} [Finite κ]
    {F : κ → ℝ × ℝ → M} {w : M} {g : κ → ℝ → M} (hg : IsDualLoops π' L' F w g)
    (hgβ : ∀ i, IsLegendrianCurve β (g i)) (hw : bookFunction π T w = -1)
    (hwB : pageCoord π H j φ (-1) w ∉ B.skeleton ∪ B.cocores) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (C : ℝ) (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      IsContactForm o α ∧ IsSupportingOpenBook.IsAdapted o L π α ∧
      B.IsSlabChart lam α C
        {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π x)| < 1 / 4}
        (fun x => seamAngle (-1) (π x)) (pageCoord π H j φ (-1)) ∧
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ψ t w = w) ∧
      (∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
        α (ψ 1 x) ![mfderiv (𝓡 3) (𝓡 3) (ψ 1) x v] = r * β x ![v]) ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (g i u) ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
        |seamAngle (-1) (π (ψ 1 (g i u)))| < min ε (1 / 4)) ∧
      ∃ η > 0, IsGenericSystem B lam C η (fun i u => pageCoord π H j φ (-1) (ψ 1 (g i u)))
        (fun i u => seamAngle (-1) (π (ψ 1 (g i u)))) 0 1 := by
  obtain ⟨α, C, hα, hα', hpos, hrot, hW⟩ := h.exists_isSlabChart
  have hc : (0 : ℝ) ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by norm_num
  have hu : Complex.exp (-(0 : ℝ) * Complex.I) = 1 := by simp
  obtain ⟨N, hNW, hN, hNε, η, hη, hηN⟩ := h.exists_slab hW hc
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))
  have hpage := fun x => (h.mem_of_mul_bookFunction_eq hc x).1
  rw [hu] at hηN hpage
  have hwN : w ∈ N := hηN w (by simpa [hw] using hη)
  -- the slab chart with the seam `-1`
  have hW' := h.isSlabChart_turn hW hc
  have hH0 : H 0 = id := funext h.turn_zero
  rw [hH0, Manifold.pullback_id'] at hW'
  have hseam : ∀ x ∈ N, seamAngle (-1) (π x) = seamAngle (-Complex.I) (π x) ∧
      pageCoord π H j φ (-1) x = pageCoord π H j φ (-Complex.I) x := fun x hx => by
    have h1 := notMem_binding (hNW hx).1
    have h2 := abs_lt.1 ((hNε x hx).trans_le (min_le_right _ _))
    rw [sub_zero] at h2
    have h3 := Real.pi_gt_three
    have h4 := h.pageCoord_turn h1 (c := 0)
      (neg_exp_seamAngle (c := -Complex.I) (by simp) (h.isOpenBook.1 x h1).2.1)
      ⟨by linarith [h2.1], by linarith [h2.2]⟩ ⟨by linarith [h2.1], by linarith [h2.2]⟩
    rw [hH0] at h4
    exact ⟨h4.1, h4.2.2⟩
  -- the form is carried to an adapted one
  obtain ⟨-, -, β', hβ', hβ''⟩ := hβ
  have hβc : IsContactForm o β' := by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := hβ'
    exact h1 ▸ hA 1
  obtain ⟨ψ, hψ, hψw, f, -, hf, hψα⟩ := exists_isotopy_fixing_pullback_eq_smul
    (FloerTheory.ContactIsotopy.isContactIsotopic_trans hβ'
      (isContactIsotopic_of_isAdapted h.isOpenBook hβc hβ'' hα hα')) w
  have hψr : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
      α (ψ 1 x) ![mfderiv (𝓡 3) (𝓡 3) (ψ 1) x v] = r * β x ![v] := fun x =>
    ⟨f x, hf x, fun v => by
      have h1 := congrArg (fun A : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ => A ![v])
        (congrFun hψα x)
      refine Eq.trans (Eq.trans ?_ (Manifold.pullback_apply (ψ 1) α x ![v]).symm) h1
      exact congrArg (α (ψ 1 x)) (funext fun i => by fin_cases i; rfl)⟩
  -- the push
  obtain ⟨Φ, hΦ, hΦw, hΦη⟩ := hW.exists_push_fixing h.isLiouville h.isOpenBook hα hα'
    h.preservesOrientation h.angle_tube hpos hrot norm_one (fun x hx => (hpage x hx).1)
    (fun x hx => h.im_mul_dC_bookFunction (hpage x hx).1 norm_one hx) (fun x hx => (hpage x hx).2)
    (fun k => (hgβ k).comp hψr) (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) hη (w := w)
    (by rw [one_mul, hw])
  obtain ⟨Θ, hΘ, hΘw, hΘg⟩ := h.isLiouville.exists_isContactIsotopy_fixing hW hα hN hNW
    (fun k => ((hgβ k).comp hψr).comp (hΦ.exists_pos 1)) isCompact_Icc
    (fun k t ht => hηN _ (hΦη k t ht)) hwN (by rwa [← (hseam w hwN).2])
  have hΞ := hΦ.trans hΘ
  let Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t => (ψ t).trans ((Φ t).trans (Θ t))
  have hΨr : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
      α (Ψ 1 x) ![mfderiv (𝓡 3) (𝓡 3) (Ψ 1) x v] = r * β x ![v] := fun x => by
    obtain ⟨r, hr, hrv⟩ := hψr x
    obtain ⟨s, hs, hsv⟩ := hΞ.exists_pos 1 (ψ 1 x)
    refine ⟨s * r, mul_pos hs hr, fun v => ?_⟩
    rw [mul_assoc, ← hrv, ← hsv]
    exact congrArg (fun v => α (Ψ 1 x) ![v]) (mfderiv_comp_apply x
      (((Φ 1).trans (Θ 1)).contMDiff.mdifferentiable (by simp) _)
      ((ψ 1).contMDiff.mdifferentiable (by simp) _) v)
  have hΨN : ∀ i, ∀ u ∈ Icc (-1 : ℝ) 2, Ψ 1 (g i u) ∈ N := fun i u hu => (hΘg i).1 u hu
  have hI : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hΨW : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, Ψ 1 (g i u) ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π (Ψ 1 (g i u)))| < min ε (1 / 4) := fun i u hu => by
    have h1 := hΨN i u (hI hu)
    have h2 := hNε _ h1
    rw [sub_zero, ← (hseam _ h1).1] at h2
    exact ⟨(hNW h1).1, h2⟩
  have hder : ∀ i, ∀ u ∈ Icc (-1 : ℝ) 2, deriv (fun u => seamAngle (-1) (π (Ψ 1 (g i u)))) u =
      deriv (fun u => seamAngle (-Complex.I) (π (Ψ 1 (g i u)))) u := fun i u hu => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [((Ψ 1).contMDiff.continuous.comp (hg.contMDiff i).continuous).continuousAt
      (hN.mem_nhds (hΨN i u hu))] with v hv using (hseam _ hv).1
  refine ⟨α, C, Ψ, hα, hα', hW', ⟨?_, Diffeomorph.ext fun x => ?_, univ, isCompact_univ,
    fun t x hx => absurd (mem_univ x) hx⟩, fun t => ?_, hΨr, hΨW,
    FurtherProofs.ContactClass.exists_isGenericSystem hW' h.isLiouville hα
      (γ := fun i => Ψ 1 ∘ g i) (fun i => (hgβ i).comp hΨr)
      (fun i u hu => ⟨(hΨW i u hu).1, (hΨW i u hu).2.trans_le (min_le_right _ _)⟩)
      (fun i k u hu v hv => hg.eq_or_ne_smul (Ψ 1) hu hv) (fun i u hu => ?_) fun i u hu h0 => ?_⟩
  · exact hΞ.contMDiff.comp (contMDiff_fst.prodMk hψ.1)
  · exact (hΞ.zero_apply _).trans (congrArg (fun F : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M => F x) hψ.2.1)
  · exact (congrArg (fun x => Θ t (Φ t x)) (hψw t)).trans
      ((congrArg (Θ t) (hΦw t)).trans (hΘw t))
  · have h1 := (hΘg i).2.1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((h1.subset (sdiff_subset (t := {u}))).isClosed.isOpen_compl.mem_nhds (by simp)),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith [hu.1] : (-1 : ℝ) < u)
        (by linarith [hu.2] : u < 2))] with r h2 h3 h4 h5
    exact h3 ⟨⟨h4, (hder i r h4).symm.trans h5⟩, h2⟩
  · have h1 := (hΘg i).2.2.1 u (hI hu) ((hder i u (hI hu)).symm.trans h0)
    rw [show (pageCoord π H j φ (-1)) ((Ψ 1 ∘ g i) u) = _ from (hseam _ (hΨN i u (hI hu))).2]
    exact Or.inl h1

end ContactClass

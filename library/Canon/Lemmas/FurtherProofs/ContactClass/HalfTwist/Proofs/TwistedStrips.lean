/-
Half twists of open books with strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.RegularAngle
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.RegularTwist
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.RegularZeros
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TwistedPages
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PageType
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Rotate

/-!
# Half twists of open books with strips

## Main results

* `IsStripBook.exists_halfTwist`: after a half twist off the strips, an open book with strips has
  one strip more.
-/

open Set Function Filter Topology FarFloer.Contact Manifold3
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

/-- A part of a system of strips, with other numbers. -/
theorem FarFloer.Contact.IsStripSystem.comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {T : Knot.Tube L} {δ : ℝ} {κ κ' : Type*} {F : κ → ℝ × ℝ → M} (h : IsStripSystem π T δ F)
    {e : κ' → κ} (he : Injective e) : IsStripSystem π T δ fun i => F (e i) where
  pos := h.pos
  le_quarter := h.le_quarter
  continuousOn _ := h.continuousOn _
  injOn _ := h.injOn _
  disjoint _ _ hij := h.disjoint (he.ne hij)
  mem_page _ := h.mem_page _
  contMDiffOn _ := h.contMDiffOn _
  mfderiv_injective _ := h.mfderiv_injective _
  exists_end_one _ := h.exists_end_one _
  exists_end_zero _ := h.exists_end_zero _

namespace FurtherProofs.ContactClass

open HalfTwist

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ}
  {Φ : ℝ × ℂ → M} {ε θ : ℝ} {χ a : ℝ → ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ}

/-- **Half twists of open books with strips.**  After a half twist in a box off the strips there is
one strip more, in the box.  The old strips change the parameter near their ends. -/
theorem IsStripBook.exists_halfTwist [ConnectedSpace M] {T : Knot.Tube L} {δ β : ℝ} {d : ℕ}
    {F : Fin d → ℝ × ℝ → M} (hB : IsStripBook o T ρ δ F)
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hΦ : IsTwistBox o s Φ ε) (h : IsTwist 1 ε χ a) (hθ : |θ| + ε < Real.pi)
    (hdisj : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∉ Φ '' box ε) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 4) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ)
      (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (F' : Fin (d + 1) → ℝ × ℝ → M) (q : Fin d → ℝ → ℝ),
      L'.carrier = {x | twist χ a s Φ ε x = 0} ∧
      ρ' = (pageFunction θ fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ)) ∧
      IsStripBook o T' ρ' (β / 2) F' ∧ IsTurnedBook o T' ρ' H ∧
      (∀ i, ContDiff ℝ ∞ (q i) ∧ StrictMono (q i) ∧ q i 0 = 0 ∧ q i 1 = 1 ∧
        ∀ s ∈ Icc β (1 - β), q i s = s) ∧
      (∀ i p, F' i.castSucc p = F i (q i p.1, p.2)) ∧ IsTwistStrip Φ ε θ a (F' (Fin.last d)) ∧
      ∀ c, |c| < 1 / 4 → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
        H (2 * Real.pi) (F' (Fin.last d) (s, climb s)) ≠ F' (Fin.last d) (t, stripHeight c) := by
  obtain ⟨Q, b, hQ⟩ := hB.exists_isPageCut
  have hF := hΦ.contMDiff_twist hs.contMDiff h
  have hang := fun x hx => hΦ.exists_im_ne_zero h hs.contMDiff
    (fun x hx => hs.exists_im_ne_zero hB.isOpenBook hx) (x := x) hx
  have hε := hΦ.pos
  have hzero : twist χ a s Φ ε (Φ (-(3 * ε / 4), 1)) = 0 := by
    rw [hΦ.twist_apply χ a ⟨⟨by linarith, by linarith⟩, by simp⟩, twistModel,
      h.angle_eq_zero _ (by linarith)]
    simp
  obtain ⟨B, hBc, hBp⟩ := exists_openBook_of_regular_angle o hF
    (fun x hx => hΦ.surjective_mfderiv_twist h hs.contMDiff hs.surjective hx) hang ⟨_, hzero⟩
  obtain ⟨n', L', T', H, f, q, Q', b', hL', hH, hF', hQ', hq, hf, hret⟩ :=
    hΦ.exists_twistedPages h hθ hs hB.preservesOrientation hB.apply_tube hB.isStripSystem hdisj hQ
      hBp (fun x hx => B.isOpenBook.1 x fun hx' => hx (hBc.subset hx')) (β := 2 * β) (by linarith)
      (by linarith)
  have hn : 0 < n' := by
    obtain ⟨i, -⟩ := mem_iUnion.1 (hL'.symm.subset hzero)
    exact i.pos
  let e : Fin (d + 1) ≃ Option (Fin d) := finSuccEquivLast
  have hF'' : IsStripSystem (pageFunction θ B.proj) T' (β / 2) fun i =>
      (e i).elim f fun i p => F i (q i p.1, p.2) := by
    rw [show 2 * β / 4 = β / 2 by ring] at hF'
    exact hF'.comp e.injective
  have hQ'' := hQ'.comp e (φ := fun _ => id) (fun _ => continuousOn_id)
    (fun _ => strictMono_id.strictMonoOn _) (fun _ => rfl) fun _ => rfl
  refine ⟨n', L', T', pageFunction θ B.proj, H, fun i => (e i).elim f fun i p => F i (q i p.1, p.2),
    q, hL', by rw [hBp], ⟨hn, hH.isOpenBook, hH.preservesOrientation, hH.angle_tube, hF'',
      ⟨_, _, hQ''⟩, exists_isOfType_of_isPageCut o hn hH.isOpenBook.1 hH.angle_tube hF'' hQ''⟩, hH,
    fun i => ?_, fun i p => ?_, ?_, ?_⟩
  · have h1 := hq i
    rwa [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at h1
  · simp [e]
  · simpa [e] using hf
  · simpa [e] using hret

end FurtherProofs.ContactClass

/-
The page of a book before and after a half twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.SheetMap

/-!
# The page of a book before and after a half twist

A half twist glues two arcs of the boundary of a page: there is a map of the old closed page onto
the new one, the identity off the twist box, that identifies only the points of these two arcs.

## Main definitions

* `HalfTwist.closedPage`: the closed page of a complex function.

## Main results

* `HalfTwist.IsTwistBox.exists_pageMap`: the map.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] {θ : ℝ} {s : M → ℂ}

/-- The closed page of angle `θ` of the function `s`. -/
def closedPage (θ : ℝ) (s : M → ℂ) : Set M :=
  {x | ∃ r : ℝ, 0 ≤ r ∧ s x = r * Complex.exp (θ * Complex.I)}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {Φ : ℝ × ℂ → M} {ε : ℝ} {χ a : ℝ → ℝ}

/-- **The page before and after a half twist.** -/
theorem IsTwistBox.exists_pageMap (hΦ : IsTwistBox o s Φ ε) (h : IsTwist 1 ε χ a) 
    (hθ : |θ| + ε < Real.pi) :
    ∃ (t₁ : ℝ) (K : M → M), |t₁| < ε / 2 ∧ t₁ + a t₁ = Real.pi + θ ∧
      ContinuousOn K (closedPage θ s) ∧ K '' closedPage θ s = closedPage θ (twist χ a s Φ ε) ∧
      (∀ x ∉ Φ '' box ε, K x = x) ∧
      (∀ b, ∀ σ ∈ Icc (-1 : ℝ) 1,
        K (Φ (edgePoint ε t₁ b σ)) = Φ (t₁, Complex.exp (a t₁ / 2 * Complex.I) * σ)) ∧
      (∀ x ∈ closedPage θ s, ∀ y ∈ closedPage θ s, K x = K y → x = y ∨
        ∃ b, ∃ σ ∈ Icc (-1 : ℝ) 1, x = Φ (edgePoint ε t₁ b σ) ∧ y = Φ (edgePoint ε t₁ (!b) σ)) ∧
      ∀ x ∈ closedPage θ s, (twist χ a s Φ ε (K x) = 0 ↔
        s x = 0 ∧ ∀ b, x ∉ (fun σ => Φ (edgePoint ε t₁ b σ)) '' Ioo (-1) 1) := by
  classical
  have hε := hΦ.pos
  obtain ⟨t₁, R, ht₁, hπ, hR, himage, hid, hedge, hinj, hzero⟩ := h.exists_sheetMap hε hθ
  let K : M → M := fun x => if x ∈ Φ '' box ε then Φ (R (invFunOn Φ (box ε) x)) else x
  have hK : ∀ p ∈ box ε, K (Φ p) = Φ (R p) := fun p hp => by
    simp only [K, if_pos (mem_image_of_mem Φ hp), hΦ.injOn.leftInvOn_invFunOn hp]
  have hK' : ∀ x ∉ Φ '' box ε, K x = x := fun x hx => if_neg hx
  have hold : ∀ p ∈ box ε, (Φ p ∈ closedPage θ s ↔ p ∈ oldPage θ ε) := fun p hp => by
    simp only [closedPage, oldPage, mem_ofPred_eq, hΦ.apply_eq p hp, hp, true_and]
  have hnew : ∀ p ∈ box ε, (Φ p ∈ closedPage θ (twist χ a s Φ ε) ↔ p ∈ newPage θ χ a ε) :=
    fun p hp => by
      simp only [closedPage, newPage, mem_ofPred_eq, hΦ.twist_apply χ a hp, hp, true_and]
  have hRbox : ∀ p ∈ oldPage θ ε, R p ∈ box ε := fun p hp =>
    (himage.subset (mem_image_of_mem R hp)).1
  have hoff : ∀ x ∉ Φ '' box ε, twist χ a s Φ ε x = s x := fun x hx =>
    hΦ.twist_of_notMem h fun hx' => hx (image_mono (twistCore_subset_box hε) hx')
  have hebox : ∀ b, ∀ σ ∈ Icc (-1 : ℝ) 1, edgePoint ε t₁ b σ ∈ box ε := fun b σ hσ =>
    (edgePoint_mem_oldPage (θ := θ) hε ht₁ b hσ).1
  have hcont : ContinuousOn K (closedPage θ s) := by
    let C : Set (ℝ × ℂ) := twistCore (7 * (ε / 4))
    have hCb : C ⊆ box ε := fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, (twistCore_subset_box (by positivity) hp).2⟩
    have hC : IsClosed (Φ '' C) := ((isCompact_twistCore _).image_of_continuousOn fun p hp =>
      (hΦ.isLocalDiffeomorphAt p (hCb hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    intro x hx
    by_cases hxC : x ∈ Φ '' C
    · obtain ⟨p, hp, rfl⟩ := hxC
      have hp := hCb hp
      have hloc := hΦ.isLocalDiffeomorphAt p hp
      have hgp : hloc.localInverse (Φ p) = p :=
        hloc.localInverse_left_inv hloc.localInverse_mem_target
      have hgc := hloc.localInverse_contMDiffAt.continuousAt
      have hev : ∀ᶠ y in 𝓝 (Φ p), hloc.localInverse y ∈ box ε ∧ Φ (hloc.localInverse y) = y :=
        (hgc.eventually ((isOpen_box ε).mem_nhds (by rwa [hgp]))).and
          hloc.localInverse_eventuallyEq_right
      have hRp := hRbox p ((hold p hp).1 hx)
      have h1 : ContinuousWithinAt (fun y => Φ (R (hloc.localInverse y))) (closedPage θ s)
          (Φ p) := by
        have h2 : Tendsto hloc.localInverse (𝓝[closedPage θ s] (Φ p)) (𝓝[oldPage θ ε] p) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := hgc.continuousWithinAt (s := closedPage θ s)
            rwa [ContinuousWithinAt, hgp] at this
          · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with y hy hy'
            exact (hold _ hy'.1).1 (hy'.2.symm ▸ hy)
        have h3 : ContinuousAt Φ (R p) := (hΦ.isLocalDiffeomorphAt _ hRp).contMDiffAt.continuousAt
        show Tendsto _ _ (𝓝 (Φ (R (hloc.localInverse (Φ p)))))
        rw [hgp]
        exact h3.tendsto.comp ((hR p ((hold p hp).1 hx)).tendsto.comp h2)
      refine h1.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hev] with y hy
        rw [← hK _ hy.1, hy.2]
      · rw [hK p hp, hgp]
    · have h1 : ∀ y ∈ closedPage θ s, y ∉ Φ '' C → K y = y := fun y hy hyC => by
        by_cases hyb : y ∈ Φ '' box ε
        · obtain ⟨p, hp, rfl⟩ := hyb
          rw [hK p hp, hid p ((hold p hp).1 hy)]
          by_contra! h1
          refine hyC (mem_image_of_mem Φ ⟨?_, h1.2.le⟩)
          have := abs_le.1 h1.1.le
          exact ⟨by linarith, by linarith⟩
        · exact hK' y hyb
      refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (h1 x hx hxC)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hC.isOpen_compl.mem_nhds hxC)]
        with y hy hy' using h1 y hy hy'
  refine ⟨t₁, K, ht₁, hπ, hcont, Subset.antisymm ?_ ?_, hK', fun b σ hσ => ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxb : x ∈ Φ '' box ε
    · obtain ⟨p, hp, rfl⟩ := hxb
      have hp' := (hold p hp).1 hx
      rw [hK p hp, hnew _ (hRbox p hp'), ← himage]
      exact mem_image_of_mem R hp'
    · rw [hK' x hxb]
      obtain ⟨r, hr, hx⟩ := hx
      exact ⟨r, hr, (hoff x hxb).trans hx⟩
  · intro y hy
    by_cases hyb : y ∈ Φ '' box ε
    · obtain ⟨q, hq, rfl⟩ := hyb
      have hq' := (hnew q hq).1 hy
      rw [← himage] at hq'
      obtain ⟨p, hp, rfl⟩ := hq'
      exact ⟨Φ p, (hold p hp.1).2 hp, hK p hp.1⟩
    · obtain ⟨r, hr, hy⟩ := hy
      exact ⟨y, ⟨r, hr, (hoff y hyb).symm.trans hy⟩, hK' y hyb⟩
  · rw [hK _ (hebox b σ hσ), hedge b σ hσ]
  · intro x hx y hy hxy
    by_cases hxb : x ∈ Φ '' box ε
    · obtain ⟨p, hp, rfl⟩ := hxb
      have hp' := (hold p hp).1 hx
      by_cases hyb : y ∈ Φ '' box ε
      · obtain ⟨q, hq, rfl⟩ := hyb
        have hq' := (hold q hq).1 hy
        rw [hK p hp, hK q hq] at hxy
        rcases hinj p hp' q hq' (hΦ.injOn (hRbox p hp') (hRbox q hq') hxy) with
          rfl | ⟨b, σ, hσ, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, σ, hσ, rfl, rfl⟩
      · refine absurd ⟨R p, hRbox p hp', ?_⟩ hyb
        rw [← hK p hp, hxy, hK' y hyb]
    · by_cases hyb : y ∈ Φ '' box ε
      · obtain ⟨q, hq, rfl⟩ := hyb
        refine absurd ⟨R q, hRbox q ((hold q hq).1 hy), ?_⟩ hxb
        rw [← hK q hq, ← hxy, hK' x hxb]
      · rw [hK' x hxb, hK' y hyb] at hxy
        exact Or.inl hxy
  · intro x hx
    by_cases hxb : x ∈ Φ '' box ε
    · obtain ⟨p, hp, rfl⟩ := hxb
      have hp' := (hold p hp).1 hx
      rw [hK p hp, hΦ.twist_apply χ a (hRbox p hp'), hzero p hp', hΦ.apply_eq p hp,
        mul_eq_zero_iff_left (Complex.exp_ne_zero _), sub_eq_zero]
      refine and_congr_right fun _ => forall_congr' fun b => not_congr ⟨?_, ?_⟩
      · rintro ⟨σ, hσ, rfl⟩
        exact ⟨σ, hσ, rfl⟩
      · rintro ⟨σ, hσ, he⟩
        exact ⟨σ, hσ, hΦ.injOn (hebox b σ (Ioo_subset_Icc_self hσ)) hp he⟩
    · rw [hK' x hxb, hoff x hxb, iff_self_and]
      rintro - b ⟨σ, hσ, rfl⟩
      exact hxb (mem_image_of_mem Φ (hebox b σ (Ioo_subset_Icc_self hσ)))

end FurtherProofs.ContactClass.HalfTwist

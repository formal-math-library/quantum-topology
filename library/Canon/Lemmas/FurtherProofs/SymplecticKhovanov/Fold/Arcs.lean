import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.OrderedPaths
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.PairScale
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SumGradings
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcBraids
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcLinks

/-!
# Small arcs exist

Every graded submanifold of the fibre over the symmetric points gets a small arc in every gap.

## Main results

* `SeidelSmith.exists_isArc`
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov Topology
open FurtherProofs.SeidelSmith
open scoped ContDiff

namespace SeidelSmith

variable {n i : ℕ}

/-- A real pair beside real points. -/
theorem ofReal_insertPair (z : Fin (2 * n) → ℝ) (p q : ℝ) (k : Fin (2 * (n + 1))) :
    insertPair (fun k => (z k : ℂ)) p q k = (insertPair z p q k : ℝ) := by
  unfold insertPair
  split_ifs <;> rfl

/-- The points of an arc in another order. -/
theorem isConfigurationOf_insertPair_of_arcPoints (hi : i ≤ 2 * n) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {x : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ}
    (hx : IsConfigurationOf (fun k => (arcPoints n i η k : ℂ)) x) :
    IsConfigurationOf (insertPair (fun k => ((symmetricPoints n k - gap n i : ℝ) : ℂ)) (-η : ℂ) η)
      x := by
  refine isConfigurationOf_of_range_eq hx (injective_insertPair (injective_sub_gap n i)
    (fun h => ?_) (fun k h => ?_) fun k h => ?_) ?_
  · rw [neg_eq_self, Complex.ofReal_eq_zero] at h
    exact hη.1.ne' h
  · exact sq_ne_sq_sub_gap hη k (i := i) (by rw [h, neg_sq])
  · exact sq_ne_sq_sub_gap hη k (i := i) (by rw [h])
  · have h := congrArg (image Complex.ofReal) (range_arcPoints hi η)
    rw [← range_comp, ← range_comp] at h
    rw [← Complex.ofReal_neg, funext (ofReal_insertPair _ _ _)]
    exact h.symm

theorem contDiff_slide {m : ℕ} (t t' : Fin m → ℝ) : ContDiff ℝ ∞ (slide t t') :=
  contDiff_pi.2 fun _ => Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const))

theorem isOrdered_of_hasTrace_slide {m : ℕ} {t t' : Fin m → ℝ}
    {x y : UnorderedConfigurationSpace (Fin m) ℂ} {p : Path x y} (hp : HasTrace (slide t t') p) :
    IsOrdered p :=
  isOrdered_of_im_eq_zero hp (continuous_slide t t').continuousOn fun _ _ _ => Complex.ofReal_im _

/-- **Small arcs exist.** -/
theorem exists_isArc (hn : 1 ≤ n) (hi : i ≤ 2 * n) (A : GradedSubmanifold n) :
    ∃ L, IsArc i A L := by
  let c : Fin (2 * n) → ℂ := fun k => (symmetricPoints n k - gap n i : ℝ)
  have hc : Injective c := injective_sub_gap n i
  have h0 : ∀ k, c k ≠ 0 := fun k => Complex.ofReal_ne_zero.2 (sub_gap_ne_zero i k)
  have hA : IsExactPath (2 * n) (fun _ => fibre n c) A.carrier fun _ => id := by
    rw [fibre_sub_gap hn]
    exact A.isExactPath
  obtain ⟨α, hα, hα'⟩ := exists_exp_eq_productPhase n
  obtain ⟨ε, hε, H⟩ := exists_areScaled hn hc h0 hA A.isGrading
  have hε' : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo (0 : ℝ) ε ∧ η ∈ Ioo (0 : ℝ) (1 / 2) :=
    (eventually_mem_set.2 (Ioo_mem_nhdsGT hε)).and (Ioo_mem_nhdsGT one_half_pos)
  have hb := eventually_exists_isSumGrading hn hc h0 hA A.isGrading hα'
  -- the arc is made from one small pair
  have hs := strictMono_symmetricPoints (n + 1)
  obtain ⟨η₀, ⟨b₀, hb₀⟩, hη₀, hη₀'⟩ := (hb.and hε').exists
  have ht := strictMono_arcPoints hi hη₀'
  obtain ⟨x₀, hx₀⟩ : ∃ x, IsConfigurationOf (fun k => (arcPoints n i η₀ k : ℂ)) x :=
    ⟨_, isConfigurationOf_real ht⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y, IsConfigurationOf (fun k => (symmetricPoints (n + 1) k : ℂ)) y :=
    ⟨_, isConfigurationOf_real hs⟩
  obtain ⟨p₀, hp₀⟩ := exists_hasTrace_slide ht hs hx₀ hy₀
  have hx₀' := isConfigurationOf_insertPair_of_arcPoints hi hη₀' hx₀
  obtain ⟨b₁, hL₁, hb₁⟩ := H η₀ hη₀ η₀ hη₀ (p := Path.refl x₀) (fun s => by
    rwa [scaledPair, ← add_mul, sub_add_cancel, one_mul]) hb₀
  obtain ⟨L, b, hL, hL'⟩ := hL₁.exists_isExactPath (by omega) (contDiff_slide _ _) hp₀
  rw [slide_one] at hL'
  refine ⟨⟨L, b, hL', hL.isGrading, hL.isSpherePower (isSpherePower_productSphere hn
    (Complex.ofReal_ne_zero.2 hη₀.1.ne') (sq_ne_sq_sub_gap hη₀')
      (fibre_sub_gap hn i ▸ A.subset_fibre) A.isSpherePower)⟩, ?_⟩
  -- the other pairs grow to this one
  filter_upwards [hb, hε'] with η ⟨b₂, hb₂⟩ ⟨hη, hη'⟩ x y p hp
  refine ⟨α, hα, b₂, hb₂, ?_⟩
  change HasTrace (slide _ _) p at hp
  have hx := hp 0
  have hy := hp 1
  rw [Icc.coe_zero, slide_zero, Path.source] at hx
  rw [Icc.coe_one, slide_one, Path.target] at hy
  obtain rfl := eq_of_isConfigurationOf hy hy₀
  have hx' := isConfigurationOf_insertPair_of_arcPoints hi hη' hx
  obtain ⟨q, hq⟩ := exists_hasTrace (contDiff_scaledPair c η η₀).continuous (fun s hs => by
    have h2 := convex_Ioo (0 : ℝ) (1 / 2) hη' hη₀' (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    exact (isConfigurationOf_insertPair_of_arcPoints hi h2
      (isConfigurationOf_real (strictMono_arcPoints hi h2))).1)
    (by rwa [scaledPair_zero]) (by rwa [scaledPair_one])
  obtain ⟨b₃, hL₃, hb₃⟩ := H η hη η₀ hη₀ hq hb₂
  have oq : IsOrdered q := isOrdered_of_im_eq_zero hq
    (contDiff_scaledPair c η η₀).continuous.continuousOn fun s _ k => by
      rw [scaledPair, ← Complex.ofReal_neg, ofReal_insertPair]
      exact Complex.ofReal_im _
  refine (hL₃.trans (hL.add_int 0 (fun w hw => ?_) fun w _ => by simp)).of_homotopic
    ((oq.trans (isOrdered_of_hasTrace_slide hp₀)).homotopic (isOrdered_of_hasTrace_slide hp))
  obtain ⟨Q, hQ, N, hN, ht, hN', rfl⟩ := hw
  rw [hb₁.2 Q hQ N hN ht hN', hb₃.2 Q hQ N hN ht hN', Int.cast_zero, add_zero]

end SeidelSmith

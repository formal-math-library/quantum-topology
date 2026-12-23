/-
The band which changes a crossing.
-/
import Canon.Lemmas.Lasagna.Twist.Winding.Agree
import Canon.Lemmas.Lasagna.Twist.Winding.Bands
import Canon.Lemmas.Lasagna.Twist.Winding.Moves
import Canon.Lemmas.Lasagna.Twist.Winding.Pictures

/-!
# The first band

The link before a crossing change with the oval round the vertical line becomes, after an isotopy,
the link after the change by one merge.

## Main results

* `Lasagna.SphereLink.IsCrossingChange.exists_isMergeMove`: the merge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SphereLink

open Winding

/-- **The band of a crossing change.**  The union `U` of the first link and the oval and the
second link are carried by diffeomorphisms isotopic to the identity, which fix the points outside
the chart, to the two ends of a merge. -/
theorem IsCrossingChange.exists_isMergeMove {q : Slice → S3} {K K' M U : SphereLink}
    (h : IsCrossingChange q K K')
    (hMc : M.carrier = q '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)))
    (hM : M.IsPlanarLevel q ovalPart fun w => -straightLevel w)
    (ht : U.tangents = K.tangents ∪ M.tangents) (hf : U.framing = K.framing ∪ M.framing) :
    ∃ (d d' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (L L' : SphereLink),
      Manifold.IsSmoothlyIsotopicRefl d ∧ U.IsMappedTo d L ∧ (∀ y ∉ range q, d y = y) ∧
      Manifold.IsSmoothlyIsotopicRefl d' ∧ K'.IsMappedTo d' L' ∧ (∀ y ∉ range q, d' y = y) ∧
      IsMergeMove q axisDomain bandFamily L L' := by
  have hq := h.contMDiff
  have hinj := h.injective
  have himm := h.mfderiv_injective
  have hU : U.IsPlanarLevel q axisDomain fun w => -straightLevel w :=
    (h.picture.isPlanarLevel hinj).union_oval isOpen_axisDomain hinj hMc hM ht hf
  have hK' : K'.IsPlanarLevel q axisDomain fun w => -graphLevel (25 / 4) w :=
    h.picture'.isPlanarLevel hinj
  have hband : ∀ s, Differentiable ℝ fun w => -bandLevel s w := fun s =>
    ((contDiff_bandLevel.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).neg
  have hreg : ∀ s : ℝ, s = 0 ∨ s = 1 → ∀ w, ((w, 0) : Slice) ∈ axisDomain →
      -bandLevel s w = 0 → fderiv ℝ (fun z => -bandLevel s z) w ≠ 0 := fun s hs w _ h0 => by
    rw [fderiv_fun_neg]
    exact neg_ne_zero.2 (fderiv_bandLevel_ne_zero_of_end hs (neg_eq_zero.1 h0))
  -- the straightening, undone
  obtain ⟨θ, hθ, hθs⟩ := exists_isSupportedFamily_straighten
  obtain ⟨θ', hθ', hinv⟩ := hθ.exists_inverse
  obtain ⟨d, L, hd, hUL, hL, hdo⟩ := hU.exists_moved (h := fun w => -bandLevel 0 w)
    isOpen_axisDomain hq.contMDiffOn hinj.injOn (fun p _ => himm p) hθ'
    (fun w hw (e : w = 1) => by
      have h2 : w.re < -2 := hw.1.2
      rw [e, Complex.one_re] at h2
      linarith)
    ((contDiff_straightLevel.differentiable (by simp)).neg) (hband 0) (hreg 0 (Or.inl rfl))
    (fun w => by
      have e := hθs (θ' 1 w)
      rw [(hinv 1 w).2] at e
      rw [Real.sign_neg, Real.sign_neg, e]
      simp [bandLevel])
  -- the passing, undone
  obtain ⟨φ, hφ, hφs⟩ := exists_isSupportedFamily_pass
  obtain ⟨φ', hφ', hinv'⟩ := hφ.exists_inverse
  obtain ⟨d', L', hd', hKL, hL', hdo'⟩ := hK'.exists_moved (h := fun w => -bandLevel 1 w)
    isOpen_axisDomain hq.contMDiffOn hinj.injOn (fun p _ => himm p) hφ'
    (fun w hw (e : w = 1) => hw.2 ⟨by rw [e]; rfl, Or.inl (by rw [e]; rfl)⟩)
    ((contDiff_graphLevel (25 / 4)).differentiable (by simp)).neg (hband 1)
    (hreg 1 (Or.inr rfl))
    (fun w => by
      have e := hφs (φ' 1 w)
      rw [(hinv' 1 w).2] at e
      rw [Real.sign_neg, Real.sign_neg, e]
      norm_num [bandLevel])
  have hsub : q '' axisDomain ⊆ range q := image_subset_range _ _
  refine ⟨d, d', L, L', hd, hUL, fun y hy => (hdo y fun hy' => hy (hsub hy')).self_of_nhds, hd',
    hKL, fun y hy => (hdo' y fun hy' => hy (hsub hy')).self_of_nhds,
    isMergeMove_bandLevel isOpen_axisDomain hq.contMDiffOn hinj.injOn (fun p _ => himm p) hL hL'
      (fun s hs w h0 => ?_) fun v hv => ?_⟩
  · intro (e : w = 1)
    exact bandLevel_ne_zero hs (by rw [e]; rfl)
      (Or.inr (Or.inl ⟨by rw [e]; norm_num, by rw [e]; rfl⟩)) h0
  · have hvM : v.proj ∉ M.carrier := by
      rw [hMc]
      rintro ⟨_, ⟨θ, rfl⟩, e⟩
      refine hv ⟨((ovalPoint θ, (0 : ℝ)) : Slice), fun (e1 : ovalPoint θ = 1) => ?_, e⟩
      have hz := (mem_range_ovalPoint_iff.1 ⟨θ, e1⟩).2
      exact bandLevel_ne_zero (s := 0) (by simp) rfl (Or.inr (Or.inl ⟨by simp, le_rfl⟩)) hz
    have h1 := mem_iff_of_eventuallyEq hUL (hdo _ hv)
    have h2 := mem_iff_of_eventuallyEq hKL (hdo' _ hv)
    have h3 := mem_iff_of_union ht hf hvM
    suffices h4 : (v ∈ K.tangents ↔ v ∈ K'.tangents) ∧ (v ∈ K.framing ↔ v ∈ K'.framing) from
      ⟨h1.1.symm.trans (h3.1.symm.trans (h4.1.trans h2.1)),
        h1.2.symm.trans (h3.2.symm.trans (h4.2.trans h2.2))⟩
    by_cases hr : v.proj ∈ range q
    · obtain ⟨p, hp⟩ := hr
      obtain ⟨⟨a, r⟩, rfl⟩ : ∃ x, x = p := ⟨p, rfl⟩
      have ha : a = 1 := not_not.1 fun ha => hv ⟨(a, r), ha, hp⟩
      subst ha
      rw [h.picture.mem_tangents v ⟨_, hp⟩, h.picture'.mem_tangents v ⟨_, hp⟩,
        h.picture.mem_framing v ⟨_, hp⟩, h.picture'.mem_framing v ⟨_, hp⟩]
      have hno : ∀ c : ℝ, c = 0 ∨ c = 25 / 4 → ∀ y, v.proj ≠ q (graphPoint c y) := by
        intro c hc y e
        have e' := congrArg Prod.fst (hinj (hp.trans e))
        have e1 := congrArg Complex.im e'
        have e2 := congrArg Complex.re e'
        simp [graphPoint] at e1 e2
        rw [← e1, heightBump_zero] at e2
        rcases hc with rfl | rfl <;> norm_num at e2
      constructor
      · refine exists_congr fun l => and_congr_right fun _ =>
          or_congr_right' fun _ => iff_of_false ?_ ?_ <;> rintro ⟨y, hy⟩
        · exact hno 0 (Or.inl rfl) y (congrArg Bundle.TotalSpace.proj hy)
        · exact hno _ (Or.inr rfl) y (congrArg Bundle.TotalSpace.proj hy)
      · refine or_congr_right' fun _ => iff_of_false ?_ ?_ <;> rintro ⟨y, hy⟩
        · exact hno 0 (Or.inl rfl) y (congrArg Bundle.TotalSpace.proj hy)
        · exact hno _ (Or.inr rfl) y (congrArg Bundle.TotalSpace.proj hy)
    · exact h.mem_iff v hr

end SphereLink

end Lasagna

end

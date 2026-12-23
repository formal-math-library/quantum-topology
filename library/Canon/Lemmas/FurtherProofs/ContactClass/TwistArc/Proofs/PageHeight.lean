/-
The double of a page with a height whose non-negative part is the closed page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.FurtherProofs.LightFloer.Bordism.OpenSurgery.Tube

/-!
# The height of a page in its double

The closed page of angle `π` is the part of the double of the page where a regular height is not
negative.  Near the binding the height is the distance from it in the tubes.

## Main results

* `FurtherProofs.ContactClass.exists_pageHeight`: the double and the height.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ}

/-- **The closed page as a superlevel set.**  The closed page of angle `π` lies in a closed oriented
surface as the part where a regular height is not negative; the binding is the zero set, and near
it the height is the distance in the tubes. -/
theorem exists_pageHeight (o : Manifold.Orientation (𝓡 3) M) {T : Knot.Tube L}
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Manifold.Orientation (𝓡 2) X) (ι : X → M) (h : X → ℝ),
      IsEmbedding ι ∧ ContMDiff (𝓡 2) (𝓡 3) ∞ ι ∧
      range ι = {q | q ∈ (⋃ i, range (L i)) ∨ π q = 1 ∨ π q = -1} ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y)) ∧
      (∀ y, 0 ≤ h y ↔ ι y ∈ (⋃ i, range (L i)) ∪ {q | π q = -1}) ∧
      (∀ y, h y = 0 ↔ ι y ∈ ⋃ i, range (L i)) ∧
      (∀ y i t (r : ℝ), |r| ≤ 1 / 2 → ι y = T i (t, (r : ℂ)) → h y = -r) ∧
      ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
        {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → X}
        {s : Set Z}, ContMDiffOn J (𝓡 3) ∞ (ι ∘ g) s → ContMDiffOn J (𝓡 2) ∞ g s := by
  set B := ⋃ i, range (L i)
  obtain ⟨X, _, _, _, _, _, ι, -, ⟨R⟩, hemb, hι, -, hrange, -, -, -, -, -, hlift⟩ :=
    exists_doubleSurface o hsm hπ
  let π' : M → ℂ := fun x => -Complex.I * π x
  let T' := quarterTurnTube T
  have hπ' : ∀ i t (w : ℂ), w ≠ 0 → π' (T' i (t, w)) = w / (‖w‖ : ℂ) := fun i t w hw => by
    show -Complex.I * π (T i (t, Complex.I * w)) = _
    rw [hπ i t _ (mul_ne_zero Complex.I_ne_zero hw), norm_mul, Complex.norm_I, one_mul,
      ← mul_div_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hs' : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π' x := fun x hx =>
    ((ContinuousLinearMap.mul ℝ ℂ) (-Complex.I)).contDiff.contMDiff.contMDiffAt.comp x (hsm x hx).1
  set h : X → ℝ := fun y => bookHeight π' T' (ι y) with hh
  have hhs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := (contMDiff_bookHeight hs' hπ').comp hι
  have hcases : ∀ y, ι y ∈ B ∨ π (ι y) = 1 ∨ π (ι y) = -1 := fun y =>
    hrange.le (mem_range_self y)
  have hzero : ∀ y, h y = 0 ↔ ι y ∈ B := fun y => by
    rw [hh, bookHeight_eq_zero_iff (π := π') fun x hx => by
      show ‖-Complex.I * π x‖ = 1
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, (hsm x hx).2.1]]
    refine ⟨fun h0 => h0.elim id fun h1 => ?_, Or.inl⟩
    by_contra hB
    rcases (hcases y).resolve_left hB with he | he <;>
      simp [π', he, Complex.ext_iff] at h1
  have hrad : ∀ y i t (r : ℝ), |r| ≤ 1 / 2 → ι y = T i (t, (r : ℂ)) → h y = -r := by
    intro y i t r hr hy
    show bookHeight π' T' (ι y) = -r
    rw [hy, show T i (t, (r : ℂ)) = T' i (t, -Complex.I * r) by
      show T i (t, (r : ℂ)) = T i (t, Complex.I * (-Complex.I * r))
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul], bookHeight_eq_im hπ' i]
    · simp
    · simpa using hr
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, R, ι, h,
    hemb, hι, hrange, hhs, fun y hy => ?_, fun y => ?_, hzero, hrad, fun hg => hlift hg⟩
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((hzero y).1 hy)
    have : Nonempty X := ⟨y⟩
    let f : ℝ → M := fun r => T i (t, (r : ℂ))
    have hfm : ∀ r, f r ∈ range ι := fun r => by
      rw [hrange]
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · refine Or.inr (Or.inr ?_)
        rw [hπ i t _ (by exact_mod_cast hr.ne), Complex.norm_real, Real.norm_of_nonpos hr.le,
          Complex.ofReal_neg, div_neg, div_self (by exact_mod_cast hr.ne)]
      · exact Or.inl (mem_iUnion.2 ⟨i, t, by simp [f, T.core]⟩)
      · refine Or.inr (Or.inl ?_)
        rw [hπ i t _ (by exact_mod_cast hr.ne'), Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_self (by exact_mod_cast hr.ne')]
    let c : ℝ → X := fun r => invFun ι (f r)
    have hcf : ι ∘ c = f := funext fun r => invFun_eq (hfm r)
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c := contMDiffOn_univ.1 (hlift (by
      rw [hcf]
      exact ((T.contMDiff i).comp
        (contMDiff_const.prodMk Complex.ofRealCLM.contDiff.contMDiff)).contMDiffOn))
    have hc0 : c 0 = y := hemb.injective (by
      rw [← comp_apply (f := ι), hcf, ← ht]
      simp [f, T.core])
    have he : h ∘ c =ᶠ[𝓝 (0 : ℝ)] fun r => -r := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_half_pos (α := ℝ))] with r hr
      exact hrad _ i t r (by simpa using (mem_ball_zero_iff.1 hr).le) (congrFun hcf r)
    exact BordismB.surjective_mfderiv_of_hasDerivAt_comp' ((hhs _).mdifferentiableAt (by simp))
      ((hc 0).mdifferentiableAt (by simp)) ((hasDerivAt_neg' (0 : ℝ)).congr_of_eventuallyEq he)
      (by norm_num) hc0
  · rw [hh, nonneg_bookHeight_iff]
    refine or_congr_right' fun hB => ?_
    rcases (hcases y).resolve_left hB with he | he <;> simp [π', he]
    norm_num [Complex.ext_iff]

end FurtherProofs.ContactClass

/-
Isomorphisms of bundles which do not depend on the time on an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation

/-!
# Isomorphisms which are constant on an end

An isomorphism of two bundles which come from a slice on an end is continued over the end such that
late it does not depend on the time.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsConjugation.exists_constant`
-/

open scoped ContDiff Quaternion
open Set

namespace FurtherProofs.Orbifold

/-- A time which stops. -/
private theorem exists_stopped_time : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t ≤ 1, σ t = t) ∧
    (∀ t, 1 ≤ t → σ t ∈ Icc 1 2) ∧ ∀ t, 2 ≤ t → σ t = σ 2 := by
  set φ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 (t : ℝ) (ht : 2 ≤ t) : φ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun t => (1 - φ t) * t + φ t * (3 / 2), by fun_prop, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h1 : φ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [h1]
  · have h0 : 0 ≤ φ t := Real.smoothTransition.nonneg _
    have h1 : φ t ≤ 1 := Real.smoothTransition.le_one _
    obtain ht2 | ht2 := le_total t 2
    · constructor <;> nlinarith
    · simp only [h2 t ht2]
      norm_num
  · simp [h2 t ht, h2 2 le_rfl]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' (n + 1)}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃] {H₃ : Type*}
  [TopologicalSpace H₃] {J : ModelWithCorners ℝ E₃ H₃} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace J N] {S S' : MetricFrame J N n} {B : QuaternionBundle S} {B' : QuaternionBundle S'}

/-- **Isomorphisms become constant** on an end `c` where the bundles are cylinders.  The isomorphism
at the time `t` is the given one at the time `σ t`. -/
theorem QuaternionBundle.IsConjugation.exists_constant {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'} {V O : Set X} {hO : IsOpen O}
    {f : X → ℍ[ℝ]} (hf : F.IsConjugation F' (j.restrOpen O hO) V f)
    {c : OpenPartialHomeomorph (ℝ × N) X} (hc : c.source = Ioi 0 ×ˢ univ)
    (hcc : IsClosed (c '' (Ici 1 ×ˢ univ))) (hcj : c.target ⊆ j.source)
    (hB : B.cylinder.AgreesAlong F.toMetricBundle c)
    (hB' : B'.cylinder.AgreesAlong F'.toMetricBundle (c.trans j))
    (hcV : ∀ s t y, 0 < s → 0 < t → c (s, y) ∈ V → c (t, y) ∈ V)
    (hcO : ∀ x ∈ j.source, x ∉ c '' (Ioi 2 ×ˢ univ) → x ∈ O) :
    ∃ (σ : ℝ → ℝ) (f' : X → ℍ[ℝ]), Continuous σ ∧ (∀ t ≤ 1, σ t = t) ∧
      (∀ t, 1 ≤ t → σ t ∈ Icc 1 2) ∧ (∀ t, 2 ≤ t → σ t = σ 2) ∧ F.IsConjugation F' j V f' ∧
      (∀ x ∉ c '' (Ioi 1 ×ˢ univ), f' x = f x) ∧
        ∀ t y, 0 < t → f' (c (t, y)) = f (c (σ t, y)) := by
  classical
  obtain ⟨σ, hσ, h1, h2, h3⟩ := exists_stopped_time
  obtain ⟨U, hU, hUm, hUV⟩ := hf.exists_isCovered
  have hcs {t : ℝ} {y : N} : (t, y) ∈ c.source ↔ 0 < t := by simp [hc]
  have hσ0 {t : ℝ} (ht : 0 < t) : σ t ∈ Ioc 0 2 := by
    obtain h | h := le_total t 1
    · rw [h1 t h]
      exact ⟨ht, h.trans one_le_two⟩
    · exact ⟨one_pos.trans_le (h2 t h).1, (h2 t h).2⟩
  -- the point at the other time
  set k : X → X := fun x => if x ∈ c.target then c (σ (c.symm x).1, (c.symm x).2) else x with hk
  have hkc {t : ℝ} {y : N} (ht : 0 < t) : k (c (t, y)) = c (σ t, y) := by
    rw [hk]
    beta_reduce
    rw [if_pos (c.map_source (hcs.2 ht)), c.left_inv (hcs.2 ht)]
  have hcases (x : X) : x ∉ c.target ∨ ∃ t y, 0 < t ∧ c (t, y) = x := by
    refine (em (x ∈ c.target)).symm.imp_right fun hx => ?_
    exact ⟨_, _, hcs.1 (c.map_target hx), c.right_inv hx⟩
  have hk1 {x : X} (hx : x ∉ c '' (Ioi 1 ×ˢ univ)) : k x = x := by
    obtain hx' | ⟨t, y, ht, rfl⟩ := hcases x
    · exact if_neg hx'
    · rw [hkc ht, h1 t (not_lt.1 fun h => hx ⟨(t, y), ⟨h, mem_univ y⟩, rfl⟩)]
  have hkj {x : X} (hx : x ∈ j.source) : k x ∈ j.source ∩ O := by
    obtain hx' | ⟨t, y, ht, rfl⟩ := hcases x
    · rw [show k x = x from if_neg hx']
      refine ⟨hx, hcO x hx fun h => hx' ?_⟩
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact c.map_source (hcs.2 (two_pos.trans ht.1))
    · rw [hkc ht]
      have h4 : c (σ t, y) ∈ j.source := hcj (c.map_source (hcs.2 (hσ0 ht).1))
      refine ⟨h4, hcO _ h4 fun h => ?_⟩
      obtain ⟨⟨s, z⟩, hs, h5⟩ := h
      have h6 := c.injOn (hcs.2 (two_pos.trans hs.1)) (hcs.2 (hσ0 ht).1) h5
      exact absurd (lt_of_lt_of_eq hs.1 (congrArg Prod.fst h6)) (not_lt.2 (hσ0 ht).2)
  have hkV {x : X} (hx : x ∈ V) : k x ∈ V := by
    obtain hx' | ⟨t, y, ht, rfl⟩ := hcases x
    · rwa [show k x = x from if_neg hx']
    · rw [hkc ht]
      exact hcV _ _ y ht (hσ0 ht).1 hx
  refine ⟨σ, f ∘ k, hσ.continuous, h1, h2, h3, ⟨fun x => hf.norm_eq_one _, U ∘ k,
    .of_forall fun x hx => ?_, fun x => hUm _, fun x hx => hUV _ ⟨hkj hx.1, hkV hx.2⟩⟩,
      fun x hx => congrArg f (hk1 hx), fun t y ht => congrArg f (hkc ht)⟩
  obtain hx' | ⟨t, y, ht, rfl⟩ := hcases x
  · -- off the end nothing has changed
    refine ⟨U, ?_, j.restrOpen O hO, ?_, .rfl, hU⟩
    · have h4 : x ∉ c '' (Ici 1 ×ˢ univ) := fun h => hx' <| by
        obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
        exact c.map_source (hcs.2 (one_pos.trans_le ht.1))
      filter_upwards [hcc.isOpen_compl.mem_nhds h4] with z hz
      exact congrArg U (hk1 fun h => hz (image_mono (prod_mono_left Ioi_subset_Ici_self) h)).symm
    · have h4 := hkj hx
      rwa [show k x = x from if_neg hx'] at h4
  · have h4 := (hB.isCovered.trans hU).trans hB'.isCovered.symm
    let g : OpenPartialHomeomorph (ℝ × N) (ℝ × N) :=
      .ofSet (Ioi 0 ×ˢ univ) (isOpen_Ioi.prod isOpen_univ)
    have h5 := h4.comp_time (j := .refl N) (g := g) (θ := fun p => σ p.1) (fun p hp => ?_) ?_
      fun p hp => ?_
    · have h6 := (hB.isCovered.symm.trans h5).trans hB'.isCovered
      have h7 : c (t, y) ∈ c.target := c.map_source (hcs.2 ht)
      refine ⟨_, ?_, _, ?_, ?_, h6⟩
      · filter_upwards [c.open_target.mem_nhds h7] with x hx
        exact LinearIsometryEquiv.ext fun q => congrArg (U · q) (if_pos hx).symm
      · refine ⟨⟨h7, ?_⟩, ?_⟩
        · show c.symm (c (t, y)) ∈ Ioi 0 ×ˢ univ
          rw [c.left_inv (hcs.2 ht)]
          exact ⟨ht, mem_univ y⟩
        · show c.symm (c (t, y)) ∈ c.source ∧ c (c.symm (c (t, y))) ∈ j.source
          rw [c.left_inv (hcs.2 ht)]
          exact ⟨hcs.2 ht, hx⟩
      · filter_upwards [c.open_target.mem_nhds h7] with x hx
        exact congrArg j (c.right_inv hx)
    · exact ⟨mem_univ _, (c.trans j).left_inv ⟨hp.1.1, hp.1.2.1⟩⟩
    · exact hσ.contMDiff.comp contMDiff_fst
    · have h6 := hkj (x := c (p.1, p.2)) (hcj (c.map_source (hcs.2 hp.1)))
      rw [hkc hp.1] at h6
      have h7 : (σ p.1, p.2) ∈ c.source := hcs.2 (hσ0 hp.1).1
      exact ⟨⟨⟨h7, h6⟩, (c.trans j).map_source ⟨h7, h6.1⟩⟩, rfl⟩

end FurtherProofs.Orbifold

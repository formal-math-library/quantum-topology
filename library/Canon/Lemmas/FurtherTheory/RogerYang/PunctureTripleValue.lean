/-
A puncture triple whose classical value is not zero.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.Poisson.HeightArcs
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Setup
import Canon.Lemmas.Skein.RogerYang.Span.IdealArc
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.LocallyPlanarSphere
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Teichmuller.LambdaProportional
import Canon.Manifold.Orientation.Sphere

/-!
# A puncture triple with a value

On a sphere with four punctures a short arc between two of them, stacked on itself, has two ends at
one puncture.  With all horocycles of length `1` the square of its lambda length is the value of
the upper left side of a puncture triple, so the puncture relation is not vacuous.

## Main results

* `FurtherTheory.RogerYang.exists_sphere_arc`: the arc.
* `FurtherTheory.RogerYang.exists_puncture_triple_value`.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang Teichmuller

noncomputable section

namespace FurtherTheory.RogerYang

/-- The unit sphere of space, as a type. -/
abbrev UnitSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] LinkClass.monoid

/-- Around any point of the sphere there is a smooth immersed embedded segment over `[0, 2]`. -/
theorem exists_segment :
    ∃ k : ℝ → UnitSphere, InjOn k (Icc 0 2) ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) k (Icc 0 1) t) := by
  let p : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  let χ := chartAt (EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 χ.open_target _ (χ.map_source (mem_chart_source _ p))
  let d : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (ε / 4)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => χ p + t • d
  have hd : d ≠ 0 := fun h => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    simp [d] at this
    linarith
  have hmem : ∀ t ∈ Icc (0 : ℝ) 2, γ t ∈ χ.target := fun t ht => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have : ‖d‖ = ε / 4 := by simp [d, abs_of_pos hε]
    rw [this]
    nlinarith [ht.2])
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc le_rfl (by norm_num)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hsymm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ χ.symm χ.target := contMDiffOn_chart_symm
  refine ⟨χ.symm ∘ γ, fun t ht t' ht' e => ?_,
    hsymm.comp hγ.contMDiffOn fun t ht => hmem t (hsub ht), fun t ht => ?_⟩
  · exact smul_left_injective ℝ hd (add_left_cancel (χ.symm.injOn (hmem t ht) (hmem t' ht') e))
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      ((uniqueDiffOn_Icc zero_lt_one) t ht).uniqueMDiffWithinAt
    have hd₁ : MDifferentiableAt (𝓡 2) (𝓡 2) χ.symm (γ t) :=
      (mdifferentiable_chart (I := 𝓡 2) p).mdifferentiableAt_symm (hmem t (hsub ht))
    have hd₂ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc 0 1) t :=
      (hγ.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hfd := (((hasFDerivAt_id (𝕜 := ℝ) t).smul_const d).const_add (χ p)).hasFDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    rw [mfderiv_comp_mfderivWithin t hd₁ hd₂ hu, mfderivWithin_eq_fderivWithin]
    refine ((mdifferentiable_chart (I := 𝓡 2) p).symm.mfderiv_injective (hmem t (hsub ht))).comp ?_
    intro a b h
    have he := hfd.fderivWithin hu.uniqueDiffWithinAt
    replace h : fderivWithin ℝ (fun x => χ p + id x • d) (Icc 0 1) t a =
        fderivWithin ℝ (fun x => χ p + id x • d) (Icc 0 1) t b := h
    rw [he] at h
    exact smul_left_injective ℝ hd (show (fun r : ℝ => r • d) a = (fun r : ℝ => r • d) b from h)

/-- **An arc between two punctures.**  On a sphere with four punctures there is a crossingless link
that is one arc between two of them. -/
theorem exists_sphere_arc :
    ∃ (U : TopologicalSpace.Opens UnitSphere) (k : ℝ → UnitSphere)
      (α : Link (range (Subtype.val : U → UnitSphere))ᶜ),
      Surface.IsPuncturedSurface (Subtype.val : U → UnitSphere) 0 4 ∧ k 0 ≠ k 1 ∧
        α.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → UnitSphere × ℝ))
          fun _ : Fin 1 => Poisson.heightBand k fun q => q.2 := by
  classical
  obtain ⟨k, hinj, hk, hk'⟩ := exists_segment
  let S : Finset ℝ := {0, 1, 3 / 2, 2}
  have hS : (S : Set ℝ) ⊆ Icc 0 2 := by
    intro t ht
    simp [S] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  let U : TopologicalSpace.Opens UnitSphere :=
    ⟨(k '' (S : Set ℝ))ᶜ, (S.finite_toSet.image k).isClosed.isOpen_compl⟩
  have hr : (range (Subtype.val : U → UnitSphere))ᶜ = k '' (S : Set ℝ) := by
    rw [show range (Subtype.val : U → UnitSphere) = (k '' (S : Set ℝ))ᶜ from Subtype.range_coe,
      compl_compl]
  have hU : Surface.IsPuncturedSurface (Subtype.val : U → UnitSphere) 0 4 := by
    refine ⟨Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm),
      U.isOpen.isOpenEmbedding_subtypeVal,
      by rw [hr]; exact S.finite_toSet.image k, ?_⟩
    rw [hr, (hinj.mono hS).ncard_image, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> norm_num
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc le_rfl (by norm_num)
  have hV : ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ (range (Subtype.val : U → UnitSphere))ᶜ ↔ t = 0 ∨ t = 1 := by
    intro t ht
    rw [hr]
    refine ⟨fun ⟨t', ht', e⟩ => ?_, fun h => mem_image_of_mem k ?_⟩
    · obtain rfl := hinj (hS ht') (hsub ht) e
      simp [S] at ht'
      rcases ht' with h | h | h | h
      exacts [.inl h, .inr h, absurd ht.2 (by rw [h]; norm_num), absurd ht.2 (by rw [h]; norm_num)]
    · rcases h with rfl | rfl <;> simp [S]
  have hsys : Poisson.IsArcSystem (range (Subtype.val : U → UnitSphere))ᶜ fun _ : Fin 1 => k :=
    ⟨fun _ => hk, fun _ => hk', fun _ => hV⟩
  have hd : Poisson.HasDisjointInteriors fun _ : Fin 1 => k := fun j j' t ht t' ht' e =>
    ⟨Subsingleton.elim _ _,
      hinj (hsub (Ioo_subset_Icc_self ht)) (hsub (Ioo_subset_Icc_self ht')) e⟩
  have hG : Poisson.IsHeights (fun _ : Fin 1 => k) fun _ q => q.2 := by
    refine ⟨fun _ => contDiff_snd.contDiffOn, fun _ q hq => ?_, fun j j' t ht t' ht' e hne => ?_⟩
    · change 0 < fderivWithin ℝ Prod.snd bandRect q (0, 1)
      have hb : UniqueDiffOn ℝ bandRect :=
        (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
      rw [fderivWithin_snd (hb q hq)]
      simp
    · exact absurd (Prod.ext (Subsingleton.elim j j') (hinj (hsub ht) (hsub ht') e)) hne
  exact ⟨U, k, ⟨_, _, _, _, _, hG.isLinkParam hsys, rfl⟩, hU,
    fun e => zero_ne_one (hinj (hsub (left_mem_Icc.2 zero_le_one))
      (hsub (right_mem_Icc.2 zero_le_one)) e), hG.isCrossingless hsys hd rfl⟩

/-- **A puncture triple with a value.**  Over some four punctures of the sphere there are an
invariant with the classical relations for horocycles of length `1` and a puncture triple on which
it does not vanish. -/
theorem exists_puncture_triple_value :
    ∃ (V : Set UnitSphere) (W : Link V → ℂ) (v : V) (Lp Ll Lr : Link V),
      IsPunctureTriple (Manifold.sphereOrientation 2) v.1 Lp Ll Lr ∧ W Lp ≠ 0 ∧
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ L₀ LA LB, IsCrossingTriple (Manifold.sphereOrientation 2) L₀ LA LB →
        W L₀ = W LA + W LB) ∧
      (∀ (w : V) L₀ L₁ L₂, IsPunctureTriple (Manifold.sphereOrientation 2) w.1 L₀ L₁ L₂ →
        W L₀ = W L₁ + W L₂) ∧
      (∀ L L', IsTrivialLoopUnion (Manifold.sphereOrientation 2) L L' → W L' = -2 * W L) ∧
      (∀ (w : V) L L', IsPunctureLoopUnion (Manifold.sphereOrientation 2) w.1 L L' →
        W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty V) = 1 := by
  obtain ⟨U, k, α, hU, hk, hα⟩ := exists_sphere_arc
  obtain ⟨-, F, E, T, -⟩ := hU.isLocallyPlanar_sphere le_rfl
  obtain ⟨x, -⟩ := exists_point_lambdaLength hU T (y := fun _ => 1) fun _ => one_pos
  obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := Classical.exists_linkValue
    (Manifold.sphereOrientation 2) hU (by norm_num) ⟨x.forget, fun _ => ⟨1, one_pos⟩⟩
  have hWα : W α ≠ 0 := by
    rw [h₈ α _ _ _ _ hα, classicalValue, Fin.prod_univ_zero, one_mul, Fin.prod_univ_one, arcValue,
      if_pos (Span.isIdealArc_of_ne hU.2.1.isEmbedding hα 0 hk)]
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  -- two ends at the first puncture
  have hv : k 0 ∈ (range (Subtype.val : U → UnitSphere))ᶜ :=
    (hα.1.2.2.2.2.2.1 0 (0, 0) (by norm_num [bandRect])).2 (.inl rfl)
  have h1 : 1 ≤ Quantum.endsIn α {k 0} := by
    rw [Quantum.endsIn_eq hα.1 hα.2.1 (singleton_subset_iff.2 hv)]
    have : Nonempty {q : Fin 1 × Bool //
        Straighten.endPoint (Poisson.heightBand k fun p => p.2) q.2 ∈ ({k 0} : Set UnitSphere)} :=
      ⟨⟨(0, false), by simp [Straighten.endPoint, Poisson.heightBand, Straighten.endFlip]⟩⟩
    exact Nat.card_pos
  have h2 : 1 < Quantum.endsIn (α.stack α) {k 0} := by
    rw [Quantum.endsIn_stack (singleton_subset_iff.2 hv)]
    omega
  obtain ⟨n, m, c, a, q, q', hP, hL, hne, hq, hq'⟩ := Quantum.exists_ends_of_one_lt_endsIn hv h2
  obtain ⟨Ξ, L₁, Xl, Xr, φ, hΞ, -, hL₁, hφ, -, -, ⟨gp, gl, gr, gdl, gdr⟩, -⟩ :=
    Quantum.exists_topTriple (Manifold.sphereOrientation 2) hU.2.2.1 hv hP hL hne hq hq'
      isCompact_empty fun _ => Set.notMem_empty _
  obtain ⟨L'', hL'', hmk, -⟩ := hΞ.exists_link (α.stack α)
  obtain rfl : L'' = L₁ := Subtype.ext (hL''.trans hL₁.symm)
  have hW : W L'' = W α * W α := by
    rw [← h₆]
    exact congrArg (Quot.lift W h₁) hmk.symm
  refine ⟨_, W, ⟨k 0, hv⟩, L'', Xl, Xr, ⟨φ, hφ, gp, gl, gr, gdl, gdr⟩,
    by rw [hW]; exact mul_ne_zero hWα hWα, h₁, h₂, fun w L₀ L₁ L₂ h => ?_, h₄, h₅, h₆, h₇⟩
  simpa using h₃ w L₀ L₁ L₂ h

end FurtherTheory.RogerYang

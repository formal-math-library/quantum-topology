/-
Smooth maps that factor through an embedding, at a point.
-/
import Canon.Lemmas.Manifold.ImmersionFactor

/-!
# Maps that factor through an embedding, at a point

Let `ι` be a smooth topological embedding of a manifold, possibly with boundary, in another one,
with injective differentials.  A map `f` into the first manifold is smooth at a point as soon as
`ι ∘ f` is smooth there.

## Main results

* `Published2.contDiffOn_of_comp_left`: left cancellation of a map with invertible derivatives, for
  maps that are differentiable finitely many times.
* `Published2.contMDiffAt_of_comp_of_injective_mfderiv`: the statement for manifolds.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Published2

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Left cancellation of a smooth map with invertible derivatives, on sets with unique
derivatives: if `G` is smooth on `s'` with invertible derivative at every point of `s'`, and `h`
is a continuous map from `s` to `s'` such that `G ∘ h` is `n` times continuously differentiable on
`s`, then so is `h`. -/
theorem contDiffOn_of_comp_left [CompleteSpace E'] {G : E' → F} {h : E → E'} {s : Set E}
    {s' : Set E'} (hs : UniqueDiffOn ℝ s) (hs' : UniqueDiffOn ℝ s') (hG : ContDiffOn ℝ ∞ G s')
    (hinv : ∀ y ∈ s', (fderivWithin ℝ G s' y).IsInvertible) (hmaps : MapsTo h s s')
    (hc : ContinuousOn h s) {n : ℕ} (hg : ContDiffOn ℝ n (G ∘ h) s) : ContDiffOn ℝ n h s := by
  induction n with
  | zero => exact contDiffOn_zero.2 hc
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    have hder : ∀ u ∈ s, HasFDerivWithinAt h
        ((ContinuousLinearMap.inverse (fderivWithin ℝ G s' (h u))).comp
          (fderivWithin ℝ (G ∘ h) s u)) s u := by
      intro u hu
      obtain ⟨A, hA⟩ := hinv (h u) (hmaps hu)
      have h1 : HasFDerivWithinAt G (A : E' →L[ℝ] F) s' (h u) := by
        rw [hA]
        exact ((hG.differentiableOn (by simp)) (h u) (hmaps hu)).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (G ∘ h) (fderivWithin ℝ (G ∘ h) s u) s u :=
        ((hg.differentiableOn (by simp)) u hu).hasFDerivWithinAt
      have h3 : Tendsto h (𝓝[s] u) (𝓝[s'] (h u)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc u hu)
          (eventually_mem_nhdsWithin.mono fun x hx => hmaps hx)
      have h4 := Manifold.hasFDerivWithinAt_of_comp_left h3 h1 h2
      rwa [← hA, ContinuousLinearMap.inverse_equiv]
    have hih : ContDiffOn ℝ n h s := ih (hg.of_le (by rw [hn]; exact le_self_add))
    rw [hn, contDiffOn_succ_iff_fderivWithin hs]
    refine ⟨fun u hu => (hder u hu).differentiableWithinAt, fun h' => absurd h' (by simp), ?_⟩
    have h6 : ContDiffOn ℝ n
        (fun u => ContinuousLinearMap.inverse (fderivWithin ℝ G s' (h u))) s := by
      intro u hu
      obtain ⟨A, hA⟩ := hinv (h u) (hmaps hu)
      have h7 : ContDiffAt ℝ n (ContinuousLinearMap.inverse : (E' →L[ℝ] F) → F →L[ℝ] E')
          (fderivWithin ℝ G s' (h u)) := hA ▸ contDiffAt_map_inverse A
      exact h7.comp_contDiffWithinAt u
        ((hG.fderivWithin hs' (m := n) (mod_cast le_top)).comp hih hmaps u hu)
    have h8 : ContDiffOn ℝ n (fderivWithin ℝ (G ∘ h) s) s :=
      hg.fderivWithin hs (m := n) (by rw [hn])
    exact (h6.clm_comp h8).congr fun u hu => (hder u hu).fderivWithin (hs u hu)

end VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- Let `ι` be a smooth map between manifolds, possibly with boundary, that induces the topology of
its source.  A map `f` into the source is smooth at a point `x` if `ι ∘ f` is smooth at `x` and the
differential of `ι` at `f x` is injective. -/
theorem contMDiffAt_of_comp_of_injective_mfderiv {ι : M' → N} {f : M → M'} {x : M}
    (hι : ContMDiff I' J ∞ ι) (hind : IsInducing ι) (hd : Injective (mfderiv I' J ι (f x)))
    (hf : ContMDiffAt I J ∞ (ι ∘ f) x) : ContMDiffAt I I' ∞ f x := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨ρ, hρ⟩ := (mfderiv I' J ι (f x)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hd)
  let ρc : F →L[ℝ] E' := LinearMap.toContinuousLinearMap ρ
  set ψ := extChartAt I x with hψ
  set ψ' := extChartAt I' (f x) with hψ'
  set φ := extChartAt J (ι (f x)) with hφ
  obtain ⟨hfc, hk⟩ := contMDiffAt_iff.1 hf
  refine contMDiffAt_iff.2 ⟨hind.continuousAt_iff.2 hfc, contDiffWithinAt_infty.2 fun n => ?_⟩
  -- the part of the chart of `f x` that `ι` maps into the chart of `ι (f x)`
  obtain ⟨O₁, hO₁, hO₁'⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I') (f x)) _
    ((isOpen_extChartAt_source (I := J) (ι (f x))).preimage hι.continuous)
  have hmem₁ : ∀ y ∈ ψ'.target ∩ O₁, ι (ψ'.symm y) ∈ φ.source := fun y hy => by
    have h1 : y ∈ O₁ ∩ ψ'.target := ⟨hy.2, hy.1⟩
    rw [← hO₁'] at h1
    exact h1.1
  have hx₁ : ψ' (f x) ∈ ψ'.target ∩ O₁ := by
    have h1 : ψ' (f x) ∈ ψ'.symm ⁻¹' (ι ⁻¹' φ.source) ∩ ψ'.target := by
      refine ⟨?_, mem_extChartAt_target (f x)⟩
      rw [mem_preimage, ψ'.left_inv (mem_extChartAt_source (f x))]
      exact mem_extChartAt_source (ι (f x))
    rw [hO₁'] at h1
    exact ⟨h1.2, h1.1⟩
  -- the map `ι` in the charts, followed by a left inverse of its differential
  let g : E' → E' := ρc ∘ φ ∘ ι ∘ ψ'.symm
  have hs₁ : UniqueDiffOn ℝ (ψ'.target ∩ O₁) := (uniqueDiffOn_extChartAt_target (f x)).inter hO₁
  have hg : ContDiffOn ℝ ∞ g (ψ'.target ∩ O₁) := by
    refine contMDiffOn_iff_contDiffOn.1 (ρc.contMDiff.comp_contMDiffOn ?_)
    refine (contMDiffOn_extChartAt (I := J) (x := ι (f x))).comp
      (hι.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (f x)).mono inter_subset_left))
      fun y hy => ?_
    have h1 := hmem₁ y hy
    rwa [hφ, extChartAt_source] at h1
  have hg₀ : HasFDerivWithinAt g (ContinuousLinearMap.id ℝ E') (ψ'.target ∩ O₁) (ψ' (f x)) := by
    have h1 : HasMFDerivAt I' J ι (f x) (mfderiv I' J ι (f x)) :=
      ((hι (f x)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasFDerivWithinAt (φ ∘ ι ∘ ψ'.symm) (mfderiv I' J ι (f x)) (range I') (ψ' (f x)) :=
      h1.2
    have h3 : ψ'.target ∩ O₁ ⊆ range I' :=
      inter_subset_left.trans (extChartAt_target_subset_range (f x))
    have h4 : ρc.comp (mfderiv I' J ι (f x)) = ContinuousLinearMap.id ℝ E' := by
      ext v
      exact LinearMap.congr_fun hρ v
    exact (ρc.hasFDerivAt.comp_hasFDerivWithinAt (ψ' (f x)) (h2.mono h3)).congr_fderiv h4
  -- the points where its derivative is invertible
  obtain ⟨O₂, hO₂, hO₂'⟩ := continuousOn_iff'.1 (hg.continuousOn_fderivWithin hs₁ (by simp)) _
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E') (F := E'))
  have hs₂ : UniqueDiffOn ℝ (ψ'.target ∩ O₁ ∩ O₂) := hs₁.inter hO₂
  have hinv : ∀ y ∈ ψ'.target ∩ O₁ ∩ O₂,
      (fderivWithin ℝ g (ψ'.target ∩ O₁ ∩ O₂) y).IsInvertible := by
    intro y hy
    rw [fderivWithin_inter (hO₂.mem_nhds hy.2)]
    have h1 : y ∈ O₂ ∩ (ψ'.target ∩ O₁) := ⟨hy.2, hy.1⟩
    rw [← hO₂'] at h1
    exact h1.1
  have hx₂ : ψ' (f x) ∈ O₂ := by
    have h1 : ψ' (f x) ∈ fderivWithin ℝ g (ψ'.target ∩ O₁) ⁻¹'
        range ((↑) : (E' ≃L[ℝ] E') → E' →L[ℝ] E') ∩ (ψ'.target ∩ O₁) := by
      refine ⟨?_, hx₁⟩
      rw [mem_preimage, hg₀.fderivWithin (hs₁ _ hx₁)]
      exact ⟨ContinuousLinearEquiv.refl ℝ E', rfl⟩
    rw [hO₂'] at h1
    exact h1.1
  -- the part of the chart of `x` where `ι ∘ f` is often differentiable in the charts
  obtain ⟨u, hu, -, hku⟩ := (contDiffWithinAt_infty.1 hk n).contDiffOn le_rfl (by simp)
  obtain ⟨O₃, hO₃, hxO₃, hO₃u⟩ := mem_nhdsWithin.1 (nhdsWithin_mono _ (subset_insert _ _) hu)
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
    (hfc.eventually_mem ((isOpen_extChartAt_source (I := J) (ι (f x))).mem_nhds
      (mem_extChartAt_source (ι (f x)))))
  obtain ⟨O₄, hO₄, hO₄'⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) x) V hVo
  have hV₄ : ∀ y ∈ ψ.target ∩ (O₃ ∩ O₄), ι (f (ψ.symm y)) ∈ φ.source := fun y hy => by
    have h1 : y ∈ O₄ ∩ ψ.target := ⟨hy.2.2, hy.1⟩
    rw [← hO₄'] at h1
    exact hV _ h1.1
  have hk₄ : ContDiffOn ℝ n (φ ∘ ι ∘ f ∘ ψ.symm) (ψ.target ∩ (O₃ ∩ O₄)) :=
    hku.mono fun y hy => hO₃u ⟨hy.2.1, extChartAt_target_subset_range x hy.1⟩
  have hfc₄ : ContinuousOn (f ∘ ψ.symm) (ψ.target ∩ (O₃ ∩ O₄)) := by
    refine hind.continuousOn_iff.2 (((continuousOn_extChartAt_symm (I := J) (ι (f x))).comp
      hk₄.continuousOn fun y hy => φ.map_source (hV₄ y hy)).congr fun y hy => ?_)
    exact (φ.left_inv (hV₄ y hy)).symm
  -- the part that `f` maps into the points where the derivative above is invertible
  obtain ⟨O₅, hO₅, hO₅'⟩ := continuousOn_iff'.1 hfc₄ (ψ'.source ∩ ψ' ⁻¹' (O₁ ∩ O₂))
    ((continuousOn_extChartAt (f x)).isOpen_inter_preimage (isOpen_extChartAt_source (f x))
      (hO₁.inter hO₂))
  have hmem₅ : ∀ y ∈ ψ.target ∩ (O₃ ∩ O₄) ∩ O₅,
      f (ψ.symm y) ∈ ψ'.source ∧ ψ' (f (ψ.symm y)) ∈ O₁ ∩ O₂ := fun y hy => by
    have h1 : y ∈ O₅ ∩ (ψ.target ∩ (O₃ ∩ O₄)) := ⟨hy.2, hy.1⟩
    rw [← hO₅'] at h1
    exact h1.1
  have hψx : ψ.symm (ψ x) = x := ψ.left_inv (mem_extChartAt_source x)
  have hx₄ : ψ x ∈ O₄ := by
    have h1 : ψ x ∈ ψ.symm ⁻¹' V ∩ ψ.target :=
      ⟨by rwa [mem_preimage, hψx], mem_extChartAt_target x⟩
    rw [hO₄'] at h1
    exact h1.1
  have hx₅ : ψ x ∈ O₅ := by
    have h1 : ψ x ∈ f ∘ ψ.symm ⁻¹' (ψ'.source ∩ ψ' ⁻¹' (O₁ ∩ O₂)) ∩ (ψ.target ∩ (O₃ ∩ O₄)) := by
      refine ⟨?_, mem_extChartAt_target x, hxO₃, hx₄⟩
      rw [mem_preimage, comp_apply, hψx]
      exact ⟨mem_extChartAt_source (f x), hx₁.2, hx₂⟩
    rw [hO₅'] at h1
    exact h1.1
  have key : ContDiffOn ℝ n (ψ' ∘ f ∘ ψ.symm) (ψ.target ∩ (O₃ ∩ O₄) ∩ O₅) := by
    refine contDiffOn_of_comp_left
      (((uniqueDiffOn_extChartAt_target x).inter (hO₃.inter hO₄)).inter hO₅) hs₂
      (hg.mono inter_subset_left) hinv (fun y hy => ?_) ?_ ?_
    · exact ⟨⟨ψ'.map_source (hmem₅ y hy).1, (hmem₅ y hy).2.1⟩, (hmem₅ y hy).2.2⟩
    · exact (continuousOn_extChartAt (f x)).comp (hfc₄.mono inter_subset_left)
        fun y hy => (hmem₅ y hy).1
    · refine ((ρc.contDiff.comp_contDiffOn hk₄).mono inter_subset_left).congr fun y hy => ?_
      change ρc (φ (ι (ψ'.symm (ψ' (f (ψ.symm y)))))) = ρc (φ (ι (f (ψ.symm y))))
      rw [ψ'.left_inv (hmem₅ y hy).1]
  refine (key (ψ x) ⟨⟨mem_extChartAt_target x, hxO₃, hx₄⟩, hx₅⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem (inter_mem (extChartAt_target_mem_nhdsWithin x)
    (mem_nhdsWithin_of_mem_nhds ((hO₃.inter hO₄).mem_nhds ⟨hxO₃, hx₄⟩)))
    (mem_nhdsWithin_of_mem_nhds (hO₅.mem_nhds hx₅))

end Published2

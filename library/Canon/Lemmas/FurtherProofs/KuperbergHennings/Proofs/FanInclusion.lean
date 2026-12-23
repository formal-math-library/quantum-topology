/-
Fans carried by the inclusion of a piece of a manifold.
-/
import Canon.Lemmas.Kuperberg.FanNear
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Fans under inclusions of pieces

A fan of a handlebody `H` in `M` is carried to a fan by every injective local diffeomorphism of a
neighbourhood of `H`.

## Main results

* `Kuperberg.IsPresentedFraming.IsFan.map_injOn`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Kuperberg.IsPresentedFraming

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M]
  [TopologicalSpace M'] [ChartedSpace B' M']

/-- A frame carried by a map reads the carried vectors as the frame read the vectors. -/
theorem symm_apply_mfderiv {j : M → M'}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {p : M}
    (hG : ∀ v, G (j p) v = mfderiv I I' j p (F p v)) (w : TangentSpace I p) :
    (G (j p)).symm (mfderiv I I' j p w) = (F p).symm w := by
  rw [LinearEquiv.symm_apply_eq, hG, LinearEquiv.apply_symm_apply]

/-- An injective local diffeomorphism of an open set carries embeddings into it to embeddings. -/
theorem isEmbedding_comp_injOn {j : M → M'} {U : Set M} (hU : IsOpen U)
    (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p) (hinj : InjOn j U) {Z : Type*}
    [TopologicalSpace Z] {c : Z → M} (hc : Topology.IsEmbedding c) (hcU : ∀ z, c z ∈ U) :
    Topology.IsEmbedding (j ∘ c) := by
  have h1 : Topology.IsOpenEmbedding (j ∘ (Subtype.val : U → M)) := by
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (f := Subtype.val) (hj p p.2).contMDiffAt.continuousAt
        continuous_subtype_val.continuousAt) (hinj.injective) ?_
    have h2 : IsLocalHomeomorphOn j U := IsLocalDiffeomorphOn.isLocalHomeomorphOn fun p => hj p p.2
    refine IsOpenMap.of_nhds_le fun p => ?_
    rw [← map_map, hU.isOpenEmbedding_subtypeVal.map_nhds_eq, h2.map_nhds_eq p.2]
    exact le_rfl
  exact h1.isEmbedding.comp (hc.codRestrict U hcU)

/-- A smooth curve in the image of an open set on which `j` is an injective local diffeomorphism
lifts to a smooth curve. -/
theorem exists_lift_curve {j : M → M'} {U : Set M} (hU : IsOpen U)
    (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p) (hinj : InjOn j U) {c : ℝ → M'}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' ∞ c) (hmem : ∀ t, ∃ p ∈ U, j p = c t) :
    ∃ b : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ b ∧ ∀ t, b t ∈ U ∧ j (b t) = c t := by
  choose b hbU hb using hmem
  refine ⟨b, fun t => ?_, fun t => ⟨hbU t, hb t⟩⟩
  have hd := hj (b t) (hbU t)
  have h1 : hd.localInverse (c t) = b t := by
    rw [← hb t]; exact hd.localInverse_left_inv hd.localInverse_mem_target
  have h2 : ContMDiffAt I' I ∞ hd.localInverse (c t) := by
    rw [← hb t]; exact hd.localInverse_contMDiffAt
  refine (h2.comp t (hc t)).congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ q in 𝓝 (c t), hd.localInverse q ∈ U := h2.continuousAt.eventually (by
    rw [h1]; exact hU.mem_nhds (hbU t))
  have h4 : ∀ᶠ q in 𝓝 (c t), j (hd.localInverse q) = q := by
    rw [← hb t]; exact hd.localInverse_eventuallyEq_right
  filter_upwards [(hc t).continuousAt.eventually h3, (hc t).continuousAt.eventually h4]
    with s hs hs'
  exact hinj (hbU s) hs ((hb s).trans hs'.symm)

/-- An injective local diffeomorphism of a neighbourhood of the handlebody `H` which carries the
frame field `F` to the frame field `G` carries the fans of `H` for `F` to fans for `G`. -/
theorem IsFan.map_injOn {j : M → M'} {U : Set M} (hU : IsOpen U)
    (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p) (hinj : InjOn j U)
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) {H S : Set M} (hH : H ⊆ U)
    {H' S' : Set M'} (hH' : H' = j '' H) (hS : ∀ p ∈ U, j p ∈ S' ↔ p ∈ S) {g : ℕ}
    {γ : Fin g → Circle → M} {ε : ℝ} (hε : ε ≠ 0)
    {e Θ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFan F H S γ ε e Θ) :
    IsFan G H' S' (fun i => j ∘ γ i) ε (j ∘ e) (j ∘ Θ) := by
  subst hH'
  obtain ⟨h1, h2, h3, h4, ⟨d, hd, hdisj, himg, hbd⟩, h6, h7, h8, h9⟩ := h
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < ε * v 2} :=
    isOpen_lt continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (2 : Fin 3)).continuous))
  have hmemd : ∀ i z, d i z ∈ H := fun i z => (hd i).2.1 (mem_range_self z)
  have hmem₁ : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < ε * v 2 → Θ v ∈ H := fun v hv =>
    (himg.subset (mem_image_of_mem Θ hv)).1.1
  have hmem₀ : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → Θ v ∈ H := fun v hv => by
    rcases hbd (mem_image_of_mem Θ hv) with hv' | hv'
    · exact hv'.1
    · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hv'
      exact hz ▸ hmemd i z
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ ε * v 2 → Θ v ∈ H := fun v hv => by
    rcases hv.lt_or_eq with hv' | hv'
    · exact hmem₁ v hv'
    · exact hmem₀ v ((mul_eq_zero.1 hv'.symm).resolve_left hε)
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < ε * v 2 →
      MDifferentiableAt (𝓡 3) I Θ v := fun v hv =>
    ((h2.contMDiffAt (hopen.mem_nhds hv)).mdifferentiableAt (by simp))
  have hjd : ∀ p ∈ U, MDifferentiableAt I I' j p := fun p hp =>
    (hj p hp).mdifferentiableAt (by simp)
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < ε * v 2 → ∀ w : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) I' (j ∘ Θ) v w = mfderiv I I' j (Θ v) (mfderiv (𝓡 3) I Θ v w) :=
      fun v hv w => by
    rw [mfderiv_comp v (hjd _ (hH (hmem₁ v hv))) (hdiff v hv)]
    rfl
  have hvel : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < ε * v 2 →
      fanVelocity G (j ∘ Θ) v = fanVelocity F Θ v := fun v hv => by
    change (G (j (Θ v))).symm (mfderiv (𝓡 3) I' (j ∘ Θ) v (EuclideanSpace.single 2 1)) = _
    rw [hcomp v hv, symm_apply_mfderiv (hG _ (hH (hmem₁ v hv)))]
    rfl
  refine ⟨?_, ?_, ?_, fun v hv => ?_, ⟨fun i z => j (d i z),
      fun i => ⟨?_, ?_, ?_, ?_, fun z => ?_⟩, ?_, ?_, ?_⟩,
    fun v hv hv' => congrArg j (h6 v hv hv'), fun v hv => ?_, fun x hx hγ' => ?_,
    fun i => (h9 i).map hU hj hinj hG hH hS h1 (fun v hv => hH (hmem v hv)) hdiff (hH ?_)⟩
  · exact fun v hv => ContinuousAt.comp_continuousWithinAt
      (hj _ (hH (hmem v hv))).contMDiffAt.continuousAt (h1 v hv)
  · exact fun v hv => ((hj _ (hH (hmem₁ v hv))).contMDiffAt).comp_contMDiffWithinAt v (h2 v hv)
  · exact fun v hv w hw hvw => h3 hv hw (hinj (hH (hmem₁ v hv)) (hH (hmem₁ w hw)) hvw)
  · have : (mfderiv (𝓡 3) I' (j ∘ Θ) v : EuclideanSpace ℝ (Fin 3) → TangentSpace I' (j (Θ v))) =
        (mfderiv I I' j (Θ v)) ∘ (mfderiv (𝓡 3) I Θ v) := funext fun w => hcomp v hv w
    rw [this]
    exact ((hj _ (hH (hmem₁ v hv))).mfderivToContinuousLinearEquiv
      (by simp)).bijective.comp (h4 v hv)
  · exact isEmbedding_comp_injOn hU hj hinj (hd i).1 fun z => hH (hmemd i z)
  · rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem j (hmemd i z)
  · exact fun z => (hS _ (hH (hmemd i z))).trans ((hd i).2.2.1 z)
  · exact fun z u hzu => congrArg j ((hd i).2.2.2.1 z u hzu)
  · have h := ((hd i).2.2.2.2 z).map hU hj hinj hH hS ((hd i).2.1.trans hH) (hH (hmemd i z))
    rwa [← range_comp] at h
  · intro i i' hi
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
    exact Set.disjoint_left.1 (hdisj hi) (mem_range_self z)
      ⟨z', hinj (hH (hmemd i' z')) (hH (hmemd i z)) hz⟩
  · rw [image_comp, himg]
    ext q
    constructor
    · rintro ⟨p, ⟨⟨hp, hpS⟩, hpd⟩, rfl⟩
      refine ⟨⟨mem_image_of_mem j hp, fun h => hpS ((hS p (hH hp)).1 h)⟩, fun h => hpd ?_⟩
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, z, hinj (hH (hmemd i z)) (hH hp) hz⟩
    · rintro ⟨⟨⟨p, hp, rfl⟩, hpS⟩, hpd⟩
      refine ⟨p, ⟨⟨hp, fun h => hpS ((hS p (hH hp)).2 h)⟩, fun h => hpd ?_⟩, rfl⟩
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, z, congrArg j hz⟩
  · rintro _ ⟨v, hv, rfl⟩
    rcases hbd (mem_image_of_mem Θ hv) with hv' | hv'
    · exact .inl ⟨mem_image_of_mem j hv'.1, (hS _ (hH hv'.1)).2 hv'.2⟩
    · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hv'
      exact .inr (mem_iUnion.2 ⟨i, z, congrArg j hz⟩)
  · rw [hvel v hv]
    exact h7 v hv
  · obtain ⟨ν, hν, hν0, hnormal, hdisc⟩ := h8 x hx fun i hz => hγ' i (congrArg j hz)
    have hxU : Θ x ∈ U := hH (hmem₀ x hx)
    refine ⟨ν, hν.congr' ?_, hν0, fun c hc hmem hc0 => ?_, fun hS' => ?_⟩
    · filter_upwards [eventually_mem_nhdsWithin] with v hv
      rw [hvel v hv]
    · obtain ⟨b, hb, hbj⟩ := exists_lift_curve hU hj hinj hc fun t => by
        obtain ⟨p, hp, hpt⟩ := (hmem t).1
        exact ⟨p, hH hp, hpt⟩
      have hbH : ∀ t, b t ∈ H ∩ S := fun t => by
        obtain ⟨⟨p, hp, hpt⟩, ht⟩ := hmem t
        have hbp : b t = p := hinj (hbj t).1 (hH hp) ((hbj t).2.trans hpt.symm)
        exact ⟨hbp ▸ hp, (hS _ (hbj t).1).1 (by rw [(hbj t).2]; exact ht)⟩
      have hb0 : b 0 = Θ x := hinj (hbj 0).1 hxU ((hbj 0).2.trans hc0)
      have h := hnormal b hb hbH hb0
      obtain rfl : c = j ∘ b := funext fun t => (hbj t).2.symm
      rw [mfderiv_comp 0 (hjd _ (hbj 0).1) (hb.mdifferentiableAt (by simp))]
      change inner ℝ ν ((G (j (Θ x))).symm (mfderiv I I' j (b 0)
        (mfderiv 𝓘(ℝ, ℝ) I b 0 (1 : ℝ)))) = 0
      rw [hb0]
      exact (congrArg (inner ℝ ν) (symm_apply_mfderiv (hG _ hxU) _)).trans h
    · obtain ⟨hC, hT⟩ := hdisc fun hz => hS' ((hS _ hxU).2 hz)
      let P : EuclideanSpace ℝ (Fin 2) → M := fun p => Θ !₂[p 0, p 1, 0]
      have hP : P !₂[x 0, x 1] = Θ x := by
        refine congrArg Θ ?_
        ext i
        fin_cases i <;> simp [hx]
      refine ⟨?_, fun w r hw => hT w r ?_⟩
      · refine ContMDiffAt.comp (f := P) _ ?_ hC
        rw [hP]
        exact (hj _ hxU).contMDiffAt.of_le (by simp)
      · have hjP : MDifferentiableAt I I' j (P !₂[x 0, x 1]) := hP ▸ hjd _ hxU
        rw [← hw]
        change (F (Θ x)).symm (mfderiv (𝓡 2) I P !₂[x 0, x 1] w) =
          (G (j (Θ x))).symm (mfderiv (𝓡 2) I' (j ∘ P) !₂[x 0, x 1] w)
        rw [mfderiv_comp _ hjP (hC.mdifferentiableAt one_ne_zero)]
        change (F (Θ x)).symm _ = (G (j (Θ x))).symm (mfderiv I I' j (P !₂[x 0, x 1])
          (mfderiv (𝓡 2) I P !₂[x 0, x 1] w))
        rw [hP]
        exact (symm_apply_mfderiv (hG _ hxU) _).symm
  · rw [← (hd i).2.2.2.1 ⟨1, by simp⟩ 1 (by simp)]
    exact hmemd i _

end Kuperberg.IsPresentedFraming

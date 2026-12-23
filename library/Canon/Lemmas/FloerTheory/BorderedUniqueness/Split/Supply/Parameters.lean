/-
Lemmas only: the parameters of the scaled products on thin triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock
import Canon.Lemmas.FloerTheory.GenericPaths.ContractibleNeighbourhood

/-!
# Parameters of a block

Injective thin triangles pass finitely many marks at finitely many interior times.  Away from an
open set of times that holds these their tuples keep clear of a closed neighbourhood of the left
tuples with a mark, a repeated point or a point outside the interior of the left core.  Near this
set a scaled split path of data is the scaled product with a cut-off that vanishes on an open set,
also when the right path is the complex structure, where the cut-off does not matter.

## Main results

* `FloerTheory.BorderedUniqueness.finite_passageTimes`: the times.
* `FloerTheory.BorderedUniqueness.exists_switch_nhds`: the closed neighbourhood.
* `FloerTheory.BorderedUniqueness.exists_cutoff_of_isScaledSplit`: the cut-off of a split path.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric SymmetricProductSpace HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {dL dR : ℕ}

/-- **The passage times.**  Injective thin triangles pass finitely many marks off their circles
at finitely many interior times. -/
theorem finite_passageTimes {U P : Set S} {α β γ : Fin dL → Circle → S} {xL yL vL : Fin dL → S}
    {Ψ : Fin dL → C(closedBall (0 : ℂ) 1, S)}
    (hthin : IsThinTriangles U P α β γ xL yL vL Ψ) (hinj : ∀ k, Function.Injective (Ψ k))
    {M : Set S} (hM : M.Finite) (hoff : Disjoint M (circleSet α ∪ circleSet β ∪ circleSet γ)) :
    {z : ℂ | ∃ (hz : z ∈ closedBall (0 : ℂ) 1) (k : Fin dL), Ψ k ⟨z, hz⟩ ∈ M}.Finite ∧
      {z : ℂ | ∃ (hz : z ∈ closedBall (0 : ℂ) 1) (k : Fin dL), Ψ k ⟨z, hz⟩ ∈ M} ⊆
        ball (0 : ℂ) 1 := by
  refine ⟨(finite_iUnion fun k => ((hM.preimage ((hinj k).injOn)).image Subtype.val)).subset
    fun z ⟨hz, k, h⟩ => mem_iUnion.2 ⟨k, ⟨z, hz⟩, h, rfl⟩, fun z ⟨hz, k, h⟩ => ?_⟩
  refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => ?_)
  obtain ⟨-, -, -, ha, hb, hc⟩ := hthin.triangle k
  refine disjoint_left.1 hoff h ?_
  rcases le_total 0 z.re with hre | hre
  · exact Or.inl (Or.inl (mem_iUnion.2 ⟨k, ha ⟨z, hz⟩ h1 hre⟩))
  · rcases le_total z.im 0 with him | him
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨k, hb ⟨z, hz⟩ h1 hre him⟩))
    · exact Or.inr (mem_iUnion.2 ⟨k, hc ⟨z, hz⟩ h1 hre him⟩)

omit [Nonempty S] in
/-- **The switch neighbourhood.**  Thin triangles whose points, off some open times, are in the
interior of a core and off a closed set miss, at these times, a closed neighbourhood of the tuples
with a point of the set, a repeated point or a point outside this interior. -/
theorem exists_switch_nhds [CompactSpace S] {Ψ : Fin dL → C(closedBall (0 : ℂ) 1, S)}
    (hd : Pairwise (Function.onFun Disjoint fun k => range (Ψ k))) {C : Set S}
    {M : Set S} (hM : IsClosed M) {T : Set ℂ} (hT : IsOpen T)
    (hC : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ T → ∀ k, Ψ k z ∈ interior C)
    (hTM : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ T → ∀ k, Ψ k z ∉ M) :
    ∃ N : Set (SymmetricProductSpace S dL), IsClosed N ∧
      {x : SymmetricProductSpace S dL |
        x ∈ SymmetricProductSpace.mk '' {p : Fin dL → S | ¬ Function.Injective p} ∨
          ∃ p ∈ points x, p ∈ M ∨ p ∉ interior C} ⊆ interior N ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ T → thinPart Ψ z ∉ N := by
  have : CompactSpace (SymmetricProductSpace S dL) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hA : IsCompact (thinPart Ψ '' {z | (z : ℂ) ∉ T}) :=
    ((hT.isClosed_compl.preimage continuous_subtype_val).isCompact).image
      (map_continuous (thinPart Ψ))
  have hdisj : Disjoint (thinPart Ψ '' {z | (z : ℂ) ∉ T}) {x : SymmetricProductSpace S dL |
      x ∈ SymmetricProductSpace.mk '' {p : Fin dL → S | ¬ Function.Injective p} ∨
        ∃ p ∈ points x, p ∈ M ∨ p ∉ interior C} := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ (⟨p, hp, hpz⟩ | ⟨p, hp, hpM⟩)
    · rw [thinPart_apply] at hpz
      obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff (fun k => Ψ k z) p).1 hpz.symm
      refine hp (Function.Injective.comp (g := fun k => Ψ k z) (fun k l h => ?_) σ.injective)
      by_contra hkl
      exact disjoint_left.1 (hd hkl) ⟨z, rfl⟩ ⟨z, h.symm⟩
    · rw [thinPart_apply] at hp
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
      exact hpM.elim (hTM z hz k) fun h => h (hC z hz k)
  obtain ⟨O, O', hO, hO', hAO, hSO, hd'⟩ := SeparatedNhds.of_isCompact_isCompact hA
    (isClosed_setOf_switch hM _ isOpen_interior).isCompact hdisj
  refine ⟨Oᶜ, hO.isClosed_compl, hSO.trans (interior_maximal ?_ hO'),
    fun z hz h => h (hAO ⟨z, hz, rfl⟩)⟩
  exact hd'.symm.subset_compl_right

variable {O₁ O₂ C K : Set S} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂)
  (hCO : C ⊆ O₁) (hKO : K ⊆ O₂)
  {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)}
  (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace S dR,
    (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, J s y v = Complex.I • v)
  {P : EndomorphismPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR))}

include hCO hKO hJK in
/-- A split path is the scaled product with every cut-off that scales as the given one on the
cores and vanishes at tuples with a point outside the left core. -/
theorem eq_blockPath_of_forall {χ χ' : SymmetricProductSpace S dL → ℝ}
    (hχ'C : ∀ x, (∃ p ∈ points x, p ∉ C) → χ' x = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hbox : ∀ q ∈ coreBox (dL := dL) (dR := dR) C K, ∀ (v : Fin dL → ℂ) (τ : Fin dR → ℂ),
      P s (Stab.appendTuple q)
          (mfderiv ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) 𝓘(ℝ, Fin (dL + dR) → ℂ)
            Stab.appendTuple q ((v, τ) : (Fin dL → ℂ) × (Fin dR → ℂ))) =
        mfderiv ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) 𝓘(ℝ, Fin (dL + dR) → ℂ)
          Stab.appendTuple q ((Complex.I • v,
            Scaling.scaleToI (E := Fin dR → ℂ) (χ q.1) (Scaling.modelMap (J s q.2)) τ) :
              (Fin dL → ℂ) × (Fin dR → ℂ)))
    (hout : ∀ z ∉ Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K,
      ∀ v : Fin (dL + dR) → ℂ, P s z v = Complex.I • v)
    (hscale : ∀ q ∈ coreBox (dL := dL) (dR := dR) C K,
      Scaling.scaleToI (χ q.1) (Scaling.modelMap (J s q.2)) =
        Scaling.scaleToI (χ' q.1) (Scaling.modelMap (J s q.2))) :
    P s = blockPath hO₁ hO₂ hd χ' J s := by
  funext z
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hz : z ∈ Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K
  · obtain ⟨q, hq, rfl⟩ := hz
    have hqs := coreBox_subset_source hO₁ hO₂ hd hCO hKO hq
    obtain ⟨u, rfl⟩ : ∃ u, appendDeriv q u = v :=
      ⟨_, (appendDeriv_inverse hO₁ hO₂ hd hqs).2 v⟩
    refine (hbox q hq u.1 u.2).trans ?_
    rw [hscale q hq]
    exact (blockMap_apply hO₁ hO₂ hd hqs u.1 u.2).symm
  · exact (hout z hz v).trans (blockPath_apply_of_notMem hO₁ hO₂ hd hJK hχ'C hs hz v).symm

include hd hCO hKO hJK in
/-- **The cut-off of a split path of data.**  A split path that is standard on an open set with
the tuples with a repeated point or a mark is the scaled product with a cut-off that is one off
the switch and zero on an open set with the left tuples that are to switch. -/
theorem exists_cutoff_of_isScaledSplit [CompactSpace S]
    {V : Set (SymmetricProductSpace S dR)}
    (hV : SymmetricProductSpace.mk '' {p : Fin dR → S | ¬ Function.Injective p} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) (hC : IsClosed C)
    {U : Set (SymmetricProductSpace S dL)} (hU : IsOpen U) (h : IsScaledSplit C K J U P)
    {M : Set S} (hM : IsClosed M)
    (hMU : {x : SymmetricProductSpace S dL |
      x ∈ SymmetricProductSpace.mk '' {p : Fin dL → S | ¬ Function.Injective p} ∨
        ∃ p ∈ points x, p ∈ M ∨ p ∉ interior C} ⊆ U)
    {O : Set (SymmetricProductSpace S (dL + dR))} (hO : IsOpen O)
    (hOd : SymmetricProductSpace.mk '' {p : Fin (dL + dR) → S | ¬ Function.Injective p} ⊆ O)
    (hOM : ∀ z : SymmetricProductSpace S (dL + dR), (∃ p ∈ points z, p ∈ M) → z ∈ O)
    (hPO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ O, ∀ v : Fin (dL + dR) → ℂ, P s z v = Complex.I • v) :
    ∃ (χ : SymmetricProductSpace S dL → ℝ) (V₁ : Set (SymmetricProductSpace S dL)),
      ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ U, χ x = 1) ∧ IsOpen V₁ ∧
      SymmetricProductSpace.mk '' {p : Fin dL → S | ¬ Function.Injective p} ⊆ V₁ ∧
      (∀ x, (∃ p ∈ points x, p ∉ C) → x ∈ V₁) ∧ (∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) ∧
      (∀ x ∈ V₁, χ x = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, P s = blockPath hO₁ hO₂ hd χ J s := by
  obtain ⟨χ, hχ, hI, hχC, hχ1, h⟩ := h
  by_cases htriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace S dR,
      (∀ p ∈ points y, p ∈ K) → Scaling.modelMap (J s y) = Scaling.mulI (Fin dR → ℂ)
  · -- any cut-off gives the path
    have : CompactSpace (SymmetricProductSpace S dL) :=
      SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
    obtain ⟨ρ, h0, h1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      (I := 𝓘(ℝ, Fin dL → ℂ)) (n := ⊤) (isClosed_setOf_switch hM _ isOpen_interior)
      hU.isClosed_compl (disjoint_compl_right.mono_left hMU)
    obtain ⟨V₁, hV₁o, hSV, hV₁0⟩ := mem_nhdsSet_iff_exists.1 h0
    have hV₁C : ∀ x, (∃ p ∈ points x, p ∉ C) → x ∈ V₁ := fun x ⟨p, hp, hpC⟩ =>
      hSV (Or.inr ⟨p, hp, Or.inr fun h => hpC (interior_subset h)⟩)
    refine ⟨ρ, V₁, ρ.contMDiff, hρI, fun x hx => h1.self_of_nhdsSet x hx, hV₁o,
      fun x hx => hSV (Or.inl hx), hV₁C, fun x ⟨p, hp, hpM⟩ => hSV (Or.inr ⟨p, hp, Or.inl hpM⟩),
      fun x hx => hV₁0 hx, fun s hs => eq_blockPath_of_forall hO₁ hO₂ hd hCO hKO hJK
        (fun x hx => hV₁0 (hV₁C x hx)) hs (h s hs).1 (h s hs).2 fun q hq => ?_⟩
    rw [htriv s hs q.2 hq.2, Scaling.scaleToI_mulI, Scaling.scaleToI_mulI]
  · -- at a right tuple where the path turns the cut-off vanishes where it is standard
    push Not at htriv
    obtain ⟨s₀, hs₀, y, hy, hne⟩ := htriv
    refine ⟨χ, {x | ∃ p ∈ points x, p ∈ Cᶜ} ∪ (fun x => Stab.appendTuple (x, y)) ⁻¹' O, hχ, hI,
      hχ1, ?_, ?_, fun x hx => Or.inl hx, ?_, ?_,
      fun s hs => eq_blockPath_of_forall hO₁ hO₂ hd hCO hKO hJK hχC hs (h s hs).1 (h s hs).2
        fun _ _ => rfl⟩
    · refine IsOpen.union ?_
        (hO.preimage (Stab.continuous_appendTuple.comp (continuous_id.prodMk continuous_const)))
      have he : {x : SymmetricProductSpace S dL | ∃ p ∈ points x, p ∈ Cᶜ} =
          SymmetricProductSpace.mk '' ⋃ i, (fun p : Fin dL → S => p i) ⁻¹' Cᶜ := by
        ext x
        constructor
        · rintro ⟨p, hp, hpC⟩
          obtain ⟨r, rfl⟩ := mk_surjective x
          obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
          exact ⟨r, mem_iUnion.2 ⟨i, hpC⟩, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 hr
          exact ⟨_, mem_points_mk.2 ⟨i, rfl⟩, hi⟩
      rw [he]
      exact isOpenMap_mk _ (isOpen_iUnion fun i => hC.isOpen_compl.preimage (continuous_apply i))
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨r, rfl⟩ := mk_surjective y
      exact Or.inr (hOd ⟨Fin.append p r, fun h => hp (Fin.append_injective_iff.1 h).1,
        (Stab.appendTuple_mk p r).symm⟩)
    · rintro x ⟨p, hp, hpM⟩
      refine Or.inr (hOM _ ⟨p, ?_, hpM⟩)
      rw [Stab.points_appendTuple]
      exact Multiset.mem_add.2 (Or.inl hp)
    · rintro x (hx | hx)
      · exact hχC x hx
      by_cases hxC : ∃ p ∈ points x, p ∉ C
      · exact hχC x hxC
      push Not at hxC
      have hq : (x, y) ∈ coreBox C K := ⟨hxC, hy⟩
      have hqs := coreBox_subset_source hO₁ hO₂ hd hCO hKO hq
      have hscale : Scaling.scaleToI (χ x) (Scaling.modelMap (J s₀ y)) =
          Scaling.mulI (Fin dR → ℂ) := by
        refine ContinuousLinearMap.ext fun τ => ?_
        have h1 := (h s₀ hs₀).1 (x, y) hq 0 τ
        have h2 := (appendDeriv_smul_I hO₁ hO₂ hd hqs (0 : Fin dL → ℂ) τ).trans
          ((hPO s₀ hs₀ (Stab.appendTuple (x, y)) hx _).symm.trans h1)
        have h3 := (appendDeriv_inverse hO₁ hO₂ hd hqs).1
        exact (Prod.mk.inj ((h3 _).symm.trans ((congrArg _ h2).trans (h3 _)))).2.symm
      by_contra h0
      obtain ⟨hu, hut⟩ := Stab.isUnit_scaling hV hg hJ hs₀ (hI x) y
      have hsq : Scaling.modelMap (J s₀ y) * Scaling.modelMap (J s₀ y) = -1 :=
        ContinuousLinearMap.ext fun v => hJ.1.1 s₀ hs₀ y v
      refine hne ?_
      have h1 := GenericPaths.scaleToI_scaleToI (t := (χ x)⁻¹) hsq hu hut
      rwa [hscale, Scaling.scaleToI_mulI, inv_mul_cancel₀ h0, Scaling.scaleToI_one hsq hu,
        eq_comm] at h1

end FloerTheory.BorderedUniqueness

end

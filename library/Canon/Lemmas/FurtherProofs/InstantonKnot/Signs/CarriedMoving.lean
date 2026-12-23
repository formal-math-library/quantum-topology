/-
Isomorphisms carry classes of operators which move with a parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# Moving classes and isomorphisms

Isomorphisms carry classes of comparable operators to such classes.  If the isomorphisms respect
cutting and glueing, then glued operators are carried to glued ones.  If the classes move with a
parameter, for example with a metric, then so do the classes which are carried over, and their signs
do not jump.

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.carried`: classes of operators.
* `FurtherProofs.InstantonKnot.IsGlueing.carried`: glued operators.
* `FurtherProofs.InstantonKnot.OrientsMoving.carried`: **signs of classes which move**.
* `FurtherProofs.InstantonKnot.OrientsMoving.exists_isMultiple_carried`: signs for all parameters
  correspond up to one sign.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {𝒟 : Set (E →L[ℝ] F)}

theorem carried_symm_carried {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (S : E × U →L[ℝ] F × W) :
    carried a.symm b.symm (carried a b S) = S :=
  ContinuousLinearMap.ext fun x => by simp [carried, Prod.map]

theorem comp_comp_mem_carriedClass {T : E →L[ℝ] F} (hT : T ∈ 𝒟) :
    b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ carriedClass a b 𝒟 := by
  have h : b.symm.toContinuousLinearMap ∘L (b.toContinuousLinearMap ∘L T ∘L
      a.symm.toContinuousLinearMap) ∘L a.toContinuousLinearMap = T := by
    ext x
    simp
  exact (congrArg (· ∈ 𝒟) h).mpr hT

/-- Isomorphisms carry classes to classes. -/
theorem IsOperatorClass.carried (h : IsOperatorClass 𝒟) : IsOperatorClass (carriedClass a b 𝒟) where
  sub_mem {T T'} hT hT' := by
    convert comp_mem_approximable b.toContinuousLinearMap (mem_approximable_comp (h.sub_mem hT hT')
      a.symm.toContinuousLinearMap) using 1
    ext x
    simp
  exists_isInvertible := by
    obtain ⟨p, q, S, hS, i⟩ := h.exists_isInvertible
    refine ⟨p, q, _, ?_, isInvertible_carried (a := a) (b := b) i⟩
    rw [corner_carried]
    exact comp_comp_mem_carriedClass hS

/-- Isomorphisms which respect cutting carry glued operators along. -/
theorem IsGlueing.carried {E₁ F₁ E₂ F₂ G₁ H₁ G₂ H₂ ι : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] {a₁ : E₁ ≃L[ℝ] G₁}
    {b₁ : F₁ ≃L[ℝ] H₁} {a₂ : E₂ ≃L[ℝ] G₂} {b₂ : F₂ ≃L[ℝ] H₂} {l : Filter ι}
    {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {Q : ι → Pieces G H (G₁ × G₂) (H₁ × H₂)}
    {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (hQ : IsExhausting l Q)
    (hP : ∀ᶠ i in l, (P i).IsCarried (Q i) a b (a₁.prodCongr a₂) (b₁.prodCongr b₂)) :
    IsGlueing l Q (carriedClass a b 𝒟) (carriedClass a₁ b₁ 𝒟₁) (carriedClass a₂ b₂ 𝒟₂) where
  isExhausting := hQ
  whole := h.whole.carried
  first := h.first.carried
  second := h.second.carried
  exists_isSplit {T₁ T₂ ε} hT₁ hT₂ hε := by
    let c := max 1 (max (‖(b₁.prodCongr b₂).toContinuousLinearMap‖ *
      ‖a.symm.toContinuousLinearMap‖) (‖b.toContinuousLinearMap‖ *
        ‖(a₁.prodCongr a₂).symm.toContinuousLinearMap‖))
    have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
    filter_upwards [h.exists_isSplit hT₁ hT₂ (div_pos hε hc), hP] with i ⟨T, hT, hs⟩ hi
    refine ⟨_, comp_comp_mem_carriedClass hT, ?_⟩
    have h1 := hs.carried hi (div_pos hε hc).le ((le_max_left _ _).trans (le_max_right 1 _))
      ((le_max_right _ _).trans (le_max_right 1 _))
    rw [mul_div_cancel₀ ε hc.ne'] at h1
    convert h1 using 1
    ext x <;> simp

variable {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
  {σ : Z → BorderFunction E F}

/-- Isomorphisms carry classes which move to classes which move. -/
theorem IsMoving.carried (h : IsMoving D 𝒟) :
    IsMoving (fun z => b.toContinuousLinearMap ∘L D z ∘L a.symm.toContinuousLinearMap)
      fun z => carriedClass a b (𝒟 z) where
  continuous := continuous_const.clm_comp (h.continuous.clm_comp continuous_const)
  isOperatorClass z := (h.isOperatorClass z).carried
  add_mem {z T} hT z' := by
    have h1 := h.add_mem hT z'
    have h2 : b.symm.toContinuousLinearMap ∘L (T + (b.toContinuousLinearMap ∘L D z' ∘L
        a.symm.toContinuousLinearMap - b.toContinuousLinearMap ∘L D z ∘L
          a.symm.toContinuousLinearMap)) ∘L a.toContinuousLinearMap =
            b.symm.toContinuousLinearMap ∘L T ∘L a.toContinuousLinearMap + (D z' - D z) := by
      ext x
      simp
    exact (congrArg (· ∈ 𝒟 z') h2).mpr h1

/-- Isomorphisms carry signs which do not jump to such signs. -/
theorem OrientsMoving.carried [CompleteSpace G] [CompleteSpace H] (h : OrientsMoving D 𝒟 σ) :
    OrientsMoving (fun z => b.toContinuousLinearMap ∘L D z ∘L a.symm.toContinuousLinearMap)
      (fun z => carriedClass a b (𝒟 z)) fun z => (σ z).carried a b where
  toIsMoving := h.toIsMoving.carried
  orients z := (h.orients z).carried (h.isOperatorClass z)
  eventually_eq {z p q S} hS i := by
    filter_upwards [h.eventually_eq (corner_carried_symm_mem hS) (isInvertible_carried i)] with z'
      h1
    refine Eq.trans (congrArg (fun S => σ z' S) ?_) h1
    ext x <;> simp [moved, withCorner, InstantonKnot.carried]

/-- Signs along a continuous family of parameters. -/
private theorem OrientsMoving.comp {Z' : Type*} [TopologicalSpace Z'] {e : Z' → Z}
    (h : OrientsMoving D 𝒟 σ) (he : Continuous e) :
    OrientsMoving (fun z => D (e z)) (fun z => 𝒟 (e z)) fun z => σ (e z) where
  continuous := h.continuous.comp he
  isOperatorClass z := h.isOperatorClass (e z)
  add_mem hT z' := h.add_mem hT (e z')
  orients z := h.orients (e z)
  eventually_eq hS i := he.continuousAt.eventually (h.eventually_eq hS i)

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]

/-- Signs which correspond for one parameter correspond for all parameters, also if the isomorphisms
depend on the parameter. -/
private theorem OrientsMoving.isMultiple_carried [PreconnectedSpace Z] {D' : Z → G →L[ℝ] H}
    {𝒟' : Z → Set (G →L[ℝ] H)} {σ' : Z → BorderFunction G H} {b : Z → F ≃L[ℝ] H}
    (h : OrientsMoving D 𝒟 σ)
    (h' : OrientsMoving D' 𝒟' σ') (hb : Continuous fun z => (b z).toContinuousLinearMap)
    (h𝒟 : ∀ z, ∀ T ∈ 𝒟 z, (b z).toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟' z)
    {c : ℤ} {z₀ : Z} (hc : IsMultiple c (𝒟 z₀) (σ z₀) ((σ' z₀).carried a.symm (b z₀).symm))
    (z : Z) : IsMultiple c (𝒟 z) (σ z) ((σ' z).carried a.symm (b z).symm) := by
  have h1 (z : Z) : Orients (𝒟 z) ((σ' z).carried a.symm (b z).symm) := by
    have h1 := (h'.orients z).carried (a := a.symm) (b := (b z).symm) (h'.isOperatorClass z)
    exact ⟨fun hS hS' => h1.mul_eq_sign (h𝒟 z _ hS) (h𝒟 z _ hS')⟩
  choose s hs hs' using fun z => (h.orients z).exists_isMultiple (h1 z) (h.isOperatorClass z)
  have h2 : IsLocallyConstant s := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass z).exists_isInvertible
    obtain ⟨V, hV, h3⟩ := h'.exists_nhds z
    have h4 : Continuous fun z' => InstantonKnot.carried a (b z') (moved D z z' S) :=
      (hb.prod_mapL ℝ continuous_const).clm_comp
        ((continuous_moved h.continuous z S).clm_comp continuous_const)
    have h5 := h4.tendsto z
    rw [moved_self] at h5
    obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1
      (isInvertible_carried (a := a) (b := b z) i).eventually_nhds
    filter_upwards [(tendsto_moved h.continuous z S).eventually i.eventually_nhds,
      h.eventually_eq hS i, hV, h5 (Metric.ball_mem_nhds _ hr)] with z' j e hz' h7
    have h8 := hs' z' _ (h.corner_moved_mem hS z') j
    have h9 : σ' z' (InstantonKnot.carried a (b z') (moved D z z' S)) =
        σ' z (InstantonKnot.carried a (b z) S) := by
      refine h3 z' hz' z (mem_of_mem_nhds hV) ?_ ?_ fun R hR =>
        h6 R ((convex_ball _ r).segment_subset h7 (Metric.mem_ball_self hr) hR)
      · rw [corner_carried]
        exact h𝒟 z' _ (h.corner_moved_mem hS z')
      · rw [corner_carried]
        exact h𝒟 z _ hS
    have h10 := h8.symm.trans (h9.trans (hs' z S hS i))
    rw [e] at h10
    have h11 := (h.orients z).mul_self hS i
    linear_combination σ z S * h10 - (s z' - s z) * h11
  obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass z₀).exists_isInvertible
  have h3 := (hs' z₀ S hS i).symm.trans (hc S hS i)
  have h4 := (h.orients z₀).mul_self hS i
  have h5 : s z₀ = c := by linear_combination σ z₀ S * h3 - (s z₀ - c) * h4
  rw [← h5, h2.apply_eq_of_preconnectedSpace z₀ z]
  exact hs' z

/-- **Signs which belong to different parameters** correspond up to one sign, if the parameters are
joined by paths. -/
theorem OrientsMoving.exists_isMultiple_carried [Nonempty Z] {Z' : Type*} [TopologicalSpace Z']
    {D' : Z' → G →L[ℝ] H} {𝒟' : Z' → Set (G →L[ℝ] H)} {σ' : Z' → BorderFunction G H} {e : Z → Z'}
    {b : Z → F ≃L[ℝ] H} (h : OrientsMoving D 𝒟 σ) (h' : OrientsMoving D' 𝒟' σ')
    (h𝒟 : ∀ z, ∀ T ∈ 𝒟 z, (b z).toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈
      𝒟' (e z))
    (hZ : ∀ z₀ z₁, ∃ c : ℝ → Z, Continuous c ∧ (Continuous fun t => e (c t)) ∧
      (Continuous fun t => (b (c t)).toContinuousLinearMap) ∧ c 0 = z₀ ∧ c 1 = z₁) :
    ∃ s : ℤ, s * s = 1 ∧ ∀ z, IsMultiple s (𝒟 z) (σ z) ((σ' (e z)).carried a.symm (b z).symm) := by
  let z₀ : Z := Classical.arbitrary Z
  have h1 : Orients (𝒟 z₀) ((σ' (e z₀)).carried a.symm (b z₀).symm) := by
    have h1 := (h'.orients (e z₀)).carried (a := a.symm) (b := (b z₀).symm) (h'.isOperatorClass _)
    exact ⟨fun hS hS' => h1.mul_eq_sign (h𝒟 z₀ _ hS) (h𝒟 z₀ _ hS')⟩
  obtain ⟨s, hs, h2⟩ := (h.orients z₀).exists_isMultiple h1 (h.isOperatorClass z₀)
  refine ⟨s, hs, fun z => ?_⟩
  obtain ⟨c, hc, hc', hb, h0, rfl⟩ := hZ z₀ z
  exact (h.comp hc).isMultiple_carried (h'.comp hc') hb (fun t => h𝒟 (c t)) (z₀ := 0)
    (h0.symm ▸ h2) 1

end FurtherProofs.InstantonKnot

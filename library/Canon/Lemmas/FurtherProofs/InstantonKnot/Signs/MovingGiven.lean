/-
Given signs over a cylinder which move with a parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNormal

/-!
# Given signs which move

The signs over a cylinder are in normal form with respect to given signs for some of the limits.
The given signs may depend on a parameter as well, for example because they belong to a complex
structure which moves.

## Main results

* `FurtherProofs.InstantonKnot.Orients.orientsMoving_carried`: signs which moving isomorphisms
  carry along.
* `FurtherProofs.InstantonKnot.IsNormalLine.exists_orientsMoving_given`: **the normal form is
  continued**.
* `FurtherProofs.InstantonKnot.complexSigns_carried`: complex signs in other coordinates.
-/

open Filter Set Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {Z E F : Type*} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- The operators along which the classes move do not matter. -/
theorem OrientsMoving.of_isMoving {D D' : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
    {σ : Z → BorderFunction E F} (h : OrientsMoving D 𝒟 σ) (h' : IsMoving D' 𝒟) :
    OrientsMoving D' 𝒟 σ where
  toIsMoving := h'
  orients := h.orients
  eventually_eq {z p q S} hS i := by
    obtain ⟨V, hV, h1⟩ := h.exists_nhds z
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 i.eventually_nhds
    filter_upwards [hV, tendsto_moved h'.continuous z S (Metric.ball_mem_nhds S hr)] with z' hz' h2
    exact (h1 z (mem_of_mem_nhds hV) z' hz' hS (h'.corner_moved_mem hS z') fun R hR =>
      hb R ((convex_ball S r).segment_subset (Metric.mem_ball_self hr) h2 hR)).symm

omit [CompleteSpace F] in
/-- Signs which agree with signs that do not jump do not jump. -/
theorem OrientsMoving.congr {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
    {σ τ : Z → BorderFunction E F} (h : OrientsMoving D 𝒟 σ)
    (hτ : ∀ z, IsMultiple 1 (𝒟 z) (σ z) (τ z)) : OrientsMoving D 𝒟 τ where
  toIsMoving := h.toIsMoving
  orients z := (h.orients z).of_isMultiple (hτ z) (one_mul 1)
  eventually_eq {z p q S} hS i := by
    filter_upwards [(tendsto_moved h.continuous z S).eventually i.eventually_nhds,
      h.eventually_eq hS i] with z' i' e
    rw [hτ z' _ (h.corner_moved_mem hS z') i', hτ z S hS i, e]

/-- **Signs which are carried by isomorphisms** do not jump if the isomorphisms move. -/
theorem Orients.orientsMoving_carried {𝒟₀ : Set (E →L[ℝ] F)} {τ : BorderFunction E F}
    (hτ : Orients 𝒟₀ τ) (h₀ : IsOperatorClass 𝒟₀) {D : Z → E →L[ℝ] F}
    {𝒟 : Z → Set (E →L[ℝ] F)} (h : IsMoving D 𝒟)
    {A : Z → E ≃L[ℝ] E} {B : Z → F ≃L[ℝ] F} (hA : Continuous fun z => (A z : E →L[ℝ] E))
    (hB : Continuous fun z => ((B z).symm : F →L[ℝ] F))
    (hAB : ∀ z, ∀ T ∈ 𝒟 z, (B z).symm.toContinuousLinearMap ∘L T ∘L (A z).toContinuousLinearMap ∈
      𝒟₀) : OrientsMoving D 𝒟 fun z => τ.carried (A z) (B z) where
  toIsMoving := h
  orients z := ⟨fun hS hS' => (hτ.carried (a := A z) (b := B z) h₀).mul_eq_sign (hAB z _ hS)
    (hAB z _ hS')⟩
  eventually_eq {z p q S} hS i := by
    have h1 : Continuous fun z' =>
        InstantonKnot.carried (A z').symm (B z').symm (moved D z z' S) := by
      have h2 : Continuous fun z' => (A z' : E →L[ℝ] E).prodMap (.id ℝ (Fin p → ℝ)) :=
        hA.prod_mapL ℝ continuous_const
      have h3 : Continuous fun z' => ((B z').symm : F →L[ℝ] F).prodMap (.id ℝ (Fin q → ℝ)) :=
        hB.prod_mapL ℝ continuous_const
      exact h3.clm_comp ((continuous_moved h.continuous z S).clm_comp h2)
    have h2 (z' : Z) : corner (InstantonKnot.carried (A z').symm (B z').symm (moved D z z' S)) ∈
        𝒟₀ := by
      rw [corner_carried]
      exact hAB z' _ (h.corner_moved_mem hS z')
    have h3 : (InstantonKnot.carried (A z).symm (B z).symm (moved D z z S)).IsInvertible :=
      isInvertible_carried ((moved_self D z S).symm ▸ i)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h3.eventually_nhds
    filter_upwards [h1.continuousAt (Metric.ball_mem_nhds _ hr)] with z' h4
    have h5 := sign_eq_of_segment (fun R hR => hb R ((convex_ball _ r).segment_subset
      (Metric.mem_ball_self hr) (Metric.mem_ball_self hr) hR)) (fun R hR => hb R
        ((convex_ball _ r).segment_subset (Metric.mem_ball_self hr) h4 hR))
          (h₀.sub_mem (h2 z) (h2 z)) (h₀.sub_mem (h2 z) (h2 z'))
    refine (hτ.eq_mul_sign (h2 z) (h2 z') h3 (hb _ h4)).trans ?_
    rw [← h5, sign_self, mul_one, moved_self]
    rfl

variable {ι 𝓛 : Type*} {l : Filter ι} {Y : ι → ι → Pieces E F (E × E) (F × F)} {Γ : Type*}
  [Group Γ] [MulAction Γ 𝓛] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {C : Set 𝓛}
  {σ : 𝓛 → 𝓛 → BorderFunction E F} {𝒟 : Z → 𝓛 → 𝓛 → Set (E →L[ℝ] F)}

omit [CompleteSpace E] [CompleteSpace F] in
/-- The normal form for other names of some of the limits. -/
theorem IsNormalLine.comap {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {τ : 𝓛 → 𝓛 → BorderFunction E F}
    (h : IsNormalLine l Y 𝒟 a b C τ σ) {𝓛' : Type*} [MulAction Γ 𝓛'] {C' : Set 𝓛'} {m : 𝓛' → 𝓛}
    (hm : ∀ (g : Γ) s, m (g • s) = g • m s) (hC : MapsTo m C' C) :
    IsNormalLine l Y (fun s t => 𝒟 (m s) (m t)) a b C' (fun s t => τ (m s) (m t))
      fun s t => σ (m s) (m t) where
  orients _ _ := h.orients _ _
  multiplies _ _ _ := h.multiplies _ _ _
  isKept g s t := by
    simp only [hm]
    exact h.isKept g (m s) (m t)
  eq_given hs ht := h.eq_given (hC hs) (hC ht)

/-- **The normal form is continued** to all parameters of a simply connected space, also if the
given signs move. -/
theorem IsNormalLine.exists_orientsMoving_given [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] {z₀ : Z} {τ : Z → 𝓛 → 𝓛 → BorderFunction E F}
    (hσ : IsNormalLine l Y (𝒟 z₀) a b C (τ z₀) σ) (hΓ : ∀ z, IsLineAction l Y (𝒟 z) a b)
    (h : ∀ z r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 z r t) (𝒟 z r s) (𝒟 z s t))
    (hc : ∃ c, ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsBoundedBy c)
    (hD : ∀ s t, ∃ D, IsMoving D fun z => 𝒟 z s t)
    (hτ : ∀ s ∈ C, ∀ t ∈ C, ∃ D, OrientsMoving D (fun z => 𝒟 z s t) fun z => τ z s t) :
    ∃ ς : Z → 𝓛 → 𝓛 → BorderFunction E F, (∀ z, IsNormalLine l Y (𝒟 z) a b C (τ z) (ς z)) ∧
      (∀ s t, IsMultiple 1 (𝒟 z₀ s t) (σ s t) (ς z₀ s t)) ∧
      ∀ s t, ∃ D, OrientsMoving D (fun z => 𝒟 z s t) fun z => ς z s t := by
  have h0 : IsNormalLine l Y (𝒟 z₀) a b ∅ (τ z₀) σ := { hσ with eq_given := False.elim }
  obtain ⟨ς, hς, h1, h2⟩ := h0.exists_orientsMoving hΓ h hc hD fun _ _ hs => hs.elim
  refine ⟨ς, fun z => ⟨(hς z).orients, (hς z).multiplies, (hς z).isKept, fun {s t} hs ht => ?_⟩,
    h1, h2⟩
  obtain ⟨D, hD⟩ := h2 s t
  obtain ⟨D', hD'⟩ := hτ s hs t ht
  refine hD.isMultiple (hD'.of_isMoving hD.toIsMoving) (z₀ := z₀) (fun p q S hS i => ?_) z
  rw [hσ.eq_given hs ht S hS i, h1 s t S hS i, one_mul, one_mul]

/-- The signs for limits which do not move do not change. -/
theorem IsNormalLine.exists_isNormalLine_moving [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] {z₀ : Z} {τ : Z → 𝓛 → 𝓛 → BorderFunction E F}
    (hσ : IsNormalLine l Y (𝒟 z₀) a b C (τ z₀) σ) (hΓ : ∀ z, IsLineAction l Y (𝒟 z) a b)
    (h : ∀ z r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 z r t) (𝒟 z r s) (𝒟 z s t))
    (hc : ∃ c, ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsBoundedBy c)
    (hD : ∀ s t, ∃ D, IsMoving D fun z => 𝒟 z s t)
    (hτ : ∀ s ∈ C, ∀ t ∈ C, ∃ D, OrientsMoving D (fun z => 𝒟 z s t) fun z => τ z s t)
    (hC : ∀ z, ∀ s ∉ C, ∀ t ∉ C, 𝒟 z s t = 𝒟 z₀ s t) (z : Z) :
    ∃ ς : 𝓛 → 𝓛 → BorderFunction E F, IsNormalLine l Y (𝒟 z) a b C (τ z) ς ∧
      ∀ s ∉ C, ∀ t ∉ C, IsMultiple 1 (𝒟 z₀ s t) (σ s t) (ς s t) := by
  obtain ⟨ς, hς, h1, h2⟩ := hσ.exists_orientsMoving_given hΓ h hc hD hτ
  refine ⟨ς z, hς z, fun s hs t ht => ?_⟩
  obtain ⟨D, hD⟩ := h2 s t
  simp only [hC _ s hs t ht] at hD
  exact ((hσ.orients s t).orientsMoving hD.toIsMoving).isMultiple hD (h1 s t) z

/-- **The complex signs are carried** by isomorphisms. -/
theorem complexSigns_carried {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {J : E →L[ℝ] E}
    {J' : F →L[ℝ] F} (A : E ≃L[ℝ] G) (B : F ≃L[ℝ] H) (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) {𝒟 : Set (G →L[ℝ] H)} (h𝒟 : ∀ T ∈ 𝒟, PropertyP.IsAlmostComplex J J'
      ((B.symm : H →L[ℝ] F) ∘L T ∘L (A : E →L[ℝ] G))) :
    IsMultiple 1 𝒟 ((complexSigns J J').carried A B)
      (complexSigns (A.toContinuousLinearMap ∘L J ∘L A.symm.toContinuousLinearMap)
        (B.toContinuousLinearMap ∘L J' ∘L B.symm.toContinuousLinearMap)) := by
  intro p q S hS i
  have h1 : corner (carried A.symm B.symm S) = (B.symm : H →L[ℝ] F) ∘L corner S ∘L
      (A : E →L[ℝ] G) := corner_carried S
  have i1 : (carried A.symm B.symm S).IsInvertible := isInvertible_carried i
  have hA : IsComplexIso ((A.toContinuousLinearMap ∘L J ∘L A.symm.toContinuousLinearMap).prodMap
      Tail.I) (J.prodMap Tail.I) (A.symm.toContinuousLinearMap.prodMap (.id ℝ Tail)) :=
    .prodMap ⟨⟨A.symm, rfl⟩, by ext; simp⟩ (isComplexIso_id _)
  have hB : IsComplexIso (J'.prodMap Tail.I) ((B.toContinuousLinearMap ∘L J' ∘L
      B.symm.toContinuousLinearMap).prodMap Tail.I)
        (B.toContinuousLinearMap.prodMap (.id ℝ Tail)) :=
    .prodMap ⟨⟨B, rfl⟩, by ext; simp⟩ (isComplexIso_id _)
  have h2 := complexSign_comp (prodMap_comp_self hJ Tail.I_comp_I)
    (prodMap_comp_self hJ' Tail.I_comp_I) hB hA (isInvertible_padded i1)
      (isAlmostComplex_padded hJ hJ' i1 (h1 ▸ h𝒟 _ hS))
  rw [← padded_comp_prodMap] at h2
  have h3 : B.toContinuousLinearMap.prodMap (.id ℝ _) ∘L carried A.symm B.symm S ∘L
      A.symm.toContinuousLinearMap.prodMap (.id ℝ _) = S :=
    carried_symm_carried (a := A.symm) (b := B.symm) S
  rw [h3] at h2
  exact h2.trans (one_mul _).symm

end FurtherProofs.InstantonKnot

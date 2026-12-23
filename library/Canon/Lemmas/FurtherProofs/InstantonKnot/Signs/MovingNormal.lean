/-
Normal form of the signs over a cylinder whose limits move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns

/-!
# Normal form when the limits move

The limits of the operators over a cylinder may depend on a parameter, for example on a weight.
Signs in normal form for one parameter are continued to all parameters of a simply connected space,
and they stay in normal form.

## Main results

* `FurtherProofs.InstantonKnot.OrientsMoving.of_carried`: signs of classes which isomorphisms
  carry into moving classes.
* `FurtherProofs.InstantonKnot.IsNormalLine.exists_orientsMoving`: **the normal form is
  continued**.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

variable {Z E F : Type*} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- **Signs of classes which are carried** into moving classes. -/
theorem OrientsMoving.of_carried {D D' : Z → E →L[ℝ] F} {𝒟 𝒟' : Z → Set (E →L[ℝ] F)}
    {σ : Z → BorderFunction E F} (h : OrientsMoving D 𝒟 σ) (h' : IsMoving D' 𝒟') {a : E ≃L[ℝ] E}
    {b : F ≃L[ℝ] F} (hab : ∀ z, ∀ T ∈ 𝒟' z,
      b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟 z) :
    OrientsMoving D' 𝒟' fun z => (σ z).carried a.symm b.symm where
  toIsMoving := h'
  orients z := by
    have h1 := (h.orients z).carried (a := a.symm) (b := b.symm) (h.isOperatorClass z)
    exact ⟨fun hS hS' => h1.mul_eq_sign (hab z _ hS) (hab z _ hS')⟩
  eventually_eq {z p q S} hS i := by
    have h0 (z : Z) {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟' z) :
        corner (InstantonKnot.carried a b S) ∈ 𝒟 z := by
      rw [corner_carried]
      exact hab z _ hS
    obtain ⟨V, hV, h1⟩ := h.exists_nhds z
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 i.eventually_nhds
    filter_upwards [hV, tendsto_moved h'.continuous z S (Metric.ball_mem_nhds S hr)] with z' hz' h2
    refine (h1 z (mem_of_mem_nhds hV) z' hz' (h0 z hS) (h0 z' (h'.corner_moved_mem hS z')) ?_).symm
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    have h3 : s • InstantonKnot.carried a b S + t • InstantonKnot.carried a b (moved D' z z' S) =
        InstantonKnot.carried a b (s • S + t • moved D' z z' S) := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp [InstantonKnot.carried]
    rw [h3]
    exact isInvertible_carried (hb _ ((convex_ball S r) (Metric.mem_ball_self hr) h2 hs ht hst))

variable {ι 𝓛 : Type*} {l : Filter ι} {Y : ι → ι → Pieces E F (E × E) (F × F)} {Γ : Type*}
  [Group Γ] [MulAction Γ 𝓛] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction E F} {𝒟 : Z → 𝓛 → 𝓛 → Set (E →L[ℝ] F)}

/-- **The normal form is continued** to all parameters of a simply connected space. -/
theorem IsNormalLine.exists_orientsMoving [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    {z₀ : Z} (hσ : IsNormalLine l Y (𝒟 z₀) a b C τ σ) (hΓ : ∀ z, IsLineAction l Y (𝒟 z) a b)
    (h : ∀ z r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 z r t) (𝒟 z r s) (𝒟 z s t))
    (hc : ∃ c, ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsBoundedBy c)
    (hD : ∀ s t, ∃ D, IsMoving D fun z => 𝒟 z s t)
    (hC : ∀ z, ∀ s ∈ C, ∀ t ∈ C, 𝒟 z s t = 𝒟 z₀ s t) :
    ∃ ς : Z → 𝓛 → 𝓛 → BorderFunction E F, (∀ z, IsNormalLine l Y (𝒟 z) a b C τ (ς z)) ∧
      (∀ s t, IsMultiple 1 (𝒟 z₀ s t) (σ s t) (ς z₀ s t)) ∧
      ∀ s t, ∃ D, OrientsMoving D (fun z => 𝒟 z s t) fun z => ς z s t := by
  choose D hD using hD
  choose ς hς hς' using fun s t => (hD s t).exists_orientsMoving (hσ.orients s t)
  refine ⟨fun z s t => ς s t z, fun z => ⟨fun s t => (hς s t).orients z, fun r s t => ?_,
    fun g s t => ?_, fun {s t} hs ht => ?_⟩, hς', fun s t => ⟨D s t, hς s t⟩⟩
  · refine (hς r t).eventually_multiplies (hς r s) (hς s t) hc (fun z => h z r s t) (z₀ := z₀) ?_ z
    filter_upwards [h z₀ r s t, hσ.multiplies r s t] with i h1 h2
    have h3 := h1.multiplies_of_isMultiple h2 (hς' r t) (hς' r s) (hς' s t) (one_mul 1) (one_mul 1)
    rwa [one_mul, one_mul, one_mul] at h3
  · refine (hς s t).isMultiple ((hς (g • s) (g • t)).of_carried (hς s t).toIsMoving fun z T hT =>
      (hΓ z).mem g hT) (z₀ := z₀) (fun p q S hS i => ?_) z
    have h1 := hς' (g • s) (g • t) (carried (a g) (b g) S)
      (by rw [corner_carried]; exact (hΓ z₀).mem g hS) (isInvertible_carried i)
    exact h1.trans (congrArg (1 * ·) ((hσ.isKept g s t S hS i).trans
      ((one_mul _).trans ((hς' s t S hS i).trans (one_mul _)).symm)))
  · have h1 := hσ.eq_given hs ht
    have h2 := hς s t
    have h3 := hς' s t
    simp only [hC _ s hs t ht] at h2 ⊢
    refine h2.isMultiple (((hσ.orients s t).of_isMultiple h1 (one_mul 1)).orientsMoving
      h2.toIsMoving) (z₀ := z₀) (fun p q S hS i => ?_) z
    rw [h1 S hS i, h3 S hS i, one_mul, one_mul]

end FurtherProofs.InstantonKnot

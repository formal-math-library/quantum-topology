/-
The chain of levels of a Morse function on a five-manifold.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.Passage
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.SaddleChart
import Canon.Manifold.Morse

/-!
# The chain of levels

Two regular levels of a function on a five-manifold over a space with critical points of one index
between them are joined by a chain of exchanges of tubes.

## Main definitions

* `FurtherTheorems.StableTheory.HasMorseChart`: a Morse chart at a critical point.

## Main results

* `FurtherTheorems.StableTheory.IsLevel.exists_chain`: the chain.
-/

open Set Function Metric Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

/-- The function has the form of index `i` in a chart at `x`. -/
def HasMorseChart (m : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] (F : X → ℝ) (i : ℕ) (x : X) : Prop :=
  ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1))), x ∈ φ.source ∧ φ x = 0 ∧
    ContMDiffOn (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ φ φ.source ∧
    ContMDiffOn (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ φ.symm φ.target ∧
    ∀ y ∈ φ.source, F y = F x + indexForm i (φ y)

/-- The function is regular on its level. -/
theorem IsLevel.mfderiv_ne_zero [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {g : X → ℝ} {L : ClosedOrientedManifold m}
    {β : ℝ × L.carrier → X} {η : ℝ} (h : IsLevel o g L β η) {x : X} (hx : g x = 0)
    (hg : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g x) :
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g x ≠ 0 := by
  obtain ⟨z, rfl⟩ := h.range_incl.superset hx
  intro h0
  have h1 : |((0 : ℝ), z).1| < η := by simpa using h.pos
  have h2 := (h.isLocalDiffeomorphAt (0, z) h1).contMDiffAt.mdifferentiableAt (by simp)
  have h3 : g ∘ β =ᶠ[𝓝 (0, z)] Prod.fst := by
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds h1] with p hp
      using h.apply_eq p hp
  have h4 := mfderiv_comp (0, z) hg h2
  rw [h0, ContinuousLinearMap.zero_comp, h3.mfderiv_eq, mfderiv_fst] at h4
  have h5 := congrArg (fun A : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => A (1, 0)) h4
  exact (one_ne_zero : (1 : ℝ) ≠ 0) h5

variable {p q : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (4 + 1)) X] [IsManifold (𝓡∂ (4 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (4 + 1)) X} {F : X → ℝ} {K : Type*} [TopologicalSpace K]

/-- A regular value gives a level. -/
theorem exists_isLevel_of_mem_Ioo (hF : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ F) {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hint : ∀ x, F x ∈ Icc a b → (𝓡∂ (4 + 1)).IsInteriorPoint x)
    (hreg : ∀ x, F x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F x) :
    ∃ (C : ClosedOrientedManifold 4) (γ : ℝ × C.carrier → X) (η : ℝ),
      IsLevel o (fun x => F x - c) C γ η := by
  have hsm : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ fun x => F x - c := hF.sub contMDiff_const
  refine exists_isLevel o hsm (lt_min (sub_pos.2 hc.1) (sub_pos.2 hc.2))
    (isClosed_le hsm.continuous.abs continuous_const).isCompact (fun x hx => ?_) fun x hx => ?_
  · rw [abs_le] at hx
    have h1 := min_le_left (c - a) (b - c)
    have h2 := min_le_right (c - a) (b - c)
    exact hint x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hFd := hF.mdifferentiable (by simp) x
    rw [mfderiv_eq_of_eventually (c := -c) hFd (Eventually.of_forall fun y => sub_eq_add_neg _ _)]
    exact fun h2 => hreg x (sub_eq_zero.1 hx) ⟨hFd, h2⟩

/-- **The chain of levels.**  Two levels with critical points of index `p + 1` between them are
joined by equivalences and exchanges of tubes. -/
theorem IsLevel.exists_chain (hpq : 4 = p + 1 + q) (hF : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ F)
    (hfin : {x | Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F x}.Finite)
    (hinj : InjOn F {x | Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F x}) (G : C(X, K)) {b : ℝ}
    {B : ClosedOrientedManifold 4} {β : ℝ × B.carrier → X} {ηb : ℝ}
    (hB : IsLevel o (fun x => F x - b) B β ηb) {a : ℝ} (hab : a ≤ b)
    (hint : ∀ x, F x ∈ Icc a b → (𝓡∂ (4 + 1)).IsInteriorPoint x)
    (hcr : ∀ x, F x ∈ Icc a b → Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F x →
      HasMorseChart 4 F (p + 1) x)
    {A : ClosedOrientedManifold 4} {α : ℝ × A.carrier → X} {ηa : ℝ}
    (hA : IsLevel o (fun x => F x - a) A α ηa) :
    Relation.ReflTransGen (fun U V : FourOver K => U.Equiv V ∨ IsTubeStep p q U V)
      (FourOver.ofClosed A (G.comp hA.incl)) (FourOver.ofClosed B (G.comp hB.incl)) := by
  have hFd : ∀ x, MDifferentiableAt (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) F x := hF.mdifferentiable (by simp)
  have hreg : ∀ {c : ℝ} {C : ClosedOrientedManifold 4} {γ : ℝ × C.carrier → X} {η : ℝ},
      IsLevel o (fun x => F x - c) C γ η → ∀ x, F x = c →
        ¬ Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F x := fun {c C γ η} hC x hx h1 => by
    refine hC.mfderiv_ne_zero (sub_eq_zero.2 hx) ((hF.sub contMDiff_const).mdifferentiable
      (by simp) x) ?_
    rw [mfderiv_eq_of_eventually (c := -c) (hFd x)
      (Eventually.of_forall fun y => sub_eq_add_neg _ _)]
    exact h1.2
  obtain ⟨n, hn⟩ : ∃ n, {x | Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F x ∧ F x ∈ Icc a b}.ncard = n :=
    ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing a A α ηa with
  | h n ih =>
    set S := {x | Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F x ∧ F x ∈ Icc a b} with hS
    have hSf : S.Finite := hfin.subset fun x hx => hx.1
    rcases S.eq_empty_or_nonempty with h0 | h0
    · exact Relation.ReflTransGen.single (Or.inl (hA.equiv_of_regular hF hab hint
        (fun x hx h1 => h0.subset ⟨⟨hFd x, h1⟩, hx⟩) hB G))
    · obtain ⟨x₀, hx₀, hmin⟩ := hSf.exists_minimalFor F S h0
      have hax : a < F x₀ := hx₀.2.1.lt_of_ne fun h1 => hreg hA x₀ h1.symm hx₀.1
      have hxb : F x₀ < b := hx₀.2.2.lt_of_ne fun h1 => hreg hB x₀ h1 hx₀.1
      -- a level above the lowest critical point and below the others
      obtain ⟨c, ⟨hxc, hcb⟩, hcS⟩ : ∃ c, (F x₀ < c ∧ c < b) ∧ ∀ x ∈ S, x ≠ x₀ → c < F x := by
        have h1 : ∀ᶠ c in 𝓝[>] (F x₀), ∀ x ∈ S, x ≠ x₀ → c < F x :=
          hSf.eventually_all.2 fun x hx => by
            by_cases hne : x = x₀
            · exact Eventually.of_forall fun c h2 => absurd hne h2
            · have h2 : F x₀ < F x :=
                lt_of_le_of_ne (le_of_not_gt fun h2 => h2.not_ge (hmin hx h2.le))
                  fun h2 => hne (hinj hx.1 hx₀.1 h2.symm)
              filter_upwards [(eventually_lt_nhds h2).filter_mono nhdsWithin_le_nhds] with c hc _
                using hc
        exact ((eventually_mem_nhdsWithin.and
          ((eventually_lt_nhds hxb).filter_mono nhdsWithin_le_nhds)).and h1).exists
      have hcr' : ∀ x, F x ∈ Icc a c → x ≠ x₀ → ¬ Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F x :=
        fun x hx hne h1 => (hcS x ⟨h1, hx.1, hx.2.trans hcb.le⟩ hne).not_ge hx.2
      obtain ⟨C, γ, η, hC⟩ := exists_isLevel_of_mem_Ioo (o := o) hF ⟨hax.trans hxc, hcb⟩ hint
        fun x hx => hcr' x ⟨hx ▸ (hax.trans hxc).le, hx.le⟩ fun h3 => hxc.ne (h3 ▸ hx)
      obtain ⟨φ, hs, hφ0, hφ, hφ', hf⟩ := hcr x₀ hx₀.2 hx₀.1
      obtain ⟨ψ, R, hψ, hψs, hψ0, hψO⟩ := exists_isSaddle hpq hs hφ0 hφ hφ' hf
        (isOpen_Ioo.preimage hF.continuous) (show x₀ ∈ F ⁻¹' Ioo a c from ⟨hax, hxc⟩)
      obtain ⟨A', C', h1, h2, h3⟩ := hψ.exists_passage hF
        (fun x hx => hint x ⟨hx.1, hx.2.trans hcb.le⟩)
        (fun x hx hne h1 => hcr' x hx hne ⟨hFd x, h1⟩) ⟨hax, hxc⟩ hψs hψ0
        (hψO.trans (preimage_mono Ioo_subset_Icc_self)) hA hC G
      refine Relation.ReflTransGen.head (Or.inl h1) (Relation.ReflTransGen.head (Or.inr h2)
        (Relation.ReflTransGen.head (Or.inl h3) (ih _ ?_ hcb.le (fun x hx => hint x
          ⟨(hax.trans hxc).le.trans hx.1, hx.2⟩) (fun x hx => hcr x
          ⟨(hax.trans hxc).le.trans hx.1, hx.2⟩) hC rfl)))
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, (hax.trans hxc).le.trans hx.2.1, hx.2.2⟩,
        fun h4 => ?_⟩ hSf
      exact hxc.not_ge (h4 hx₀).2.1

end FurtherTheorems.StableTheory

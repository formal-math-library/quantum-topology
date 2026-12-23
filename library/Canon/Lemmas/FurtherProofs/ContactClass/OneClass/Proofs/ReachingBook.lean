/-
An open book reaches the dual loops of another one that run through the skeleton of its page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.TwoStars
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.ThinStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LegendrianBook
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.RestingLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SkeletonLoops
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.LoopChain

/-!
# Half twists with the skeleton at rest

Some of the dual loops of a second open book run through the skeleton of the page of a first one.
They stay where they are, and the others are threaded through the first book.  So half twists lead
from the first book, with its strips made narrow, to the loops of the second one.

## Main result

* `FurtherProofs.ContactClass.IsLegendrianBook.reachesLoops`: the half twists.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open FarFloer.Contact FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : M} {n d : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- The loops may be numbered in another way. -/
theorem HasLoopBook.of_equiv {κ κ' : Type*} {γ : κ' → ℝ → M} {f : M → ℝ} (e : κ ≃ κ')
    (h : HasLoopBook o T π δ F w (γ ∘ e) f) : HasLoopBook o T π δ F w γ f := by
  obtain ⟨ψ, n', d', L', T', π', δ', F', j, hψ, hψw, hB', hw', hwF', ht, hj, h⟩ := h
  refine ⟨ψ, n', d', L', T', π', δ', F', j ∘ e.symm, hψ, hψw, hB', hw', hwF', ht,
    hj.comp e.symm.injective, ?_⟩
  simpa only [e.symm.forall_congr_left, comp_apply, Equiv.symm_symm, e.symm_apply_apply] using h

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {n' d' : ℕ} {L' : Knot.Link (𝓡 3) M n'}
  {T₁ : Knot.Tube L} {T' : Knot.Tube L'} {π' : M → ℂ} {δ' : ℝ} {F' : Fin d' → ℝ × ℝ → M}
  {g : Fin d' → ℝ → M} {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [CompactSpace P] [Nonempty P] {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {H : ℝ → M → M}
  {j : P → M} {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  {φ : P → Y} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Half twists lead to the dual loops of a second book** some of which run through the loops `K`
of the skeleton of the page. -/
theorem IsLegendrianBook.reachesLoops (hB' : IsLegendrianBook o T' π' δ' F' w g α) (hd' : 0 < d')
    (h : IsBookPage o π T₁ H j B lam φ) (he : Injective e) {C : ℝ}
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T₁ i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₁ i) p ((1 : ℝ), (0 : ℂ))])
    (hrot : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T₁ i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₁ i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₁ i) p ((0 : ℝ), Complex.I * p.2)] = 0)
    (hW : B.IsSlabChart lam α C
      {x | x ∉ (T₁.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im}
      (fun x => seamAngle (-Complex.I) (π x)) (pageCoord π H j φ (-Complex.I)))
    (hskel : ∀ p, φ p ∈ B.skeleton → j p ∉ T₁.closedTube) (hwB : ∃ p, j p = w ∧ φ p = B.disc 0)
    -- the strips
    (hB : IsStripBook o T π δ F) (hL : ∀ x ∈ L.carrier, π x = 0) (hw : w ∈ openPage L π)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (hFB : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, j p = F i (s, 0) → φ p ∈ B.cocores)
    {K : Fin d → ℝ → M} (hK : IsDualLoops π L F w K)
    (hKB : ∀ i u, ∃ p, j p = K i u ∧ φ p = B.loop i (u - 1 / 2))
    -- the loops through the skeleton
    {i : Fin d → Fin d'} (hi : Injective i) {ρ : Fin d → ℝ → ℝ}
    (hρ : ∀ k, ContDiff ℝ ∞ (ρ k) ∧ (∀ u, 0 < deriv (ρ k) u) ∧ ρ k 0 = 0 ∧ ρ k 1 = 1)
    (hgK : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g (i k) u = K k (ρ k u)) :
    ReachesLoops o T π δ F w π' g := by
  have hρI : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ρ k u ∈ Icc (0 : ℝ) 1 := fun k u hu => by
    obtain ⟨-, h1, h2, h3⟩ := hρ k
    have h4 := (strictMono_of_deriv_pos h1).monotone
    exact ⟨h2 ▸ h4 hu.1, h3 ▸ h4 hu.2⟩
  have hρs : ∀ k, ∀ v ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, ρ k u = v := fun k v hv => by
    obtain ⟨h1, -, h2, h3⟩ := hρ k
    exact intermediate_value_Icc zero_le_one h1.continuous.continuousOn
      (show v ∈ Icc (ρ k 0) (ρ k 1) by rwa [h2, h3])
  obtain ⟨hB', hg, β, hβ, hβ', hαβ, hgβ, hβw⟩ := hB'
  obtain ⟨ψ, V, N, a, b, θ, Z, c, τ, hψ, hψw, hψS, hV, hthr, hN, hNS, hNf, hcoc⟩ :=
    IsBookPage.exists_isThreadedLoops_rest h hα hα' hpos hrot hW hskel hwB hB' hg hβ hβ' hαβ hgβ hβw
      (S := range i) (by
        rintro _ ⟨k, rfl⟩ u hu
        obtain ⟨p, hp, hpB⟩ := hKB k (ρ k u)
        exact ⟨p, hp.trans (hgK k u hu).symm, hpB ▸ B.loop_mem_skeleton k _⟩) (fun p hp => by
        obtain ⟨p₀, hp₀, hp₀B⟩ := hwB
        rcases (B.mem_skeleton_iff he).1 hp with h1 | ⟨k, t, ht, h1⟩
        · exact .inl (by rw [← hp₀, h.injective_coord (h1.trans hp₀B.symm)])
        have h2 := abs_le.1 ht
        obtain ⟨u, hu, h3⟩ := hρs k (t + 1 / 2) ⟨by linarith, by linarith⟩
        obtain ⟨q, hq, hqB⟩ := hKB k (t + 1 / 2)
        refine .inr ⟨i k, ⟨k, rfl⟩, u, hu, ?_⟩
        rw [hgK k u hu, h3, ← hq, h.injective_coord (hqB.trans (by rw [add_sub_cancel_right, h1]))])
  -- the threaded loops miss the middle lines of the strips
  obtain ⟨ε, hε, hdisj⟩ := hB.isStripSystem.exists_disjoint
    (E := ⋃ l : ↥(range i)ᶜ, ψ 1 ∘ g l '' Icc 0 1) (isClosed_iUnion_of_finite fun l =>
      (isCompact_Icc.image ((ψ 1).continuous.comp (hg.contMDiff l).continuous)).isClosed)
    fun k s hs hE => by
      obtain ⟨l, u, hu, he'⟩ := mem_iUnion.1 hE
      obtain ⟨p, hp⟩ := h.range_page.ge (hB.eq_neg_one_or_mem k (p := (s, 0))
        ⟨hs, by norm_num⟩).symm
      exact hcoc l l.2 u hu p (hp.trans he'.symm) (hFB k s hs p hp)
  classical
  let E : Fin d ⊕ ↥(range i)ᶜ ≃ Fin d' :=
    ((Equiv.ofInjective i hi).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (range i))
  have hE : (fun l => ψ 1 ∘ g l) ∘ E =
      Sum.elim (fun k => ψ 1 ∘ g (i k)) fun l : ↥(range i)ᶜ => ψ 1 ∘ g l := by
    ext (k | l) <;> rfl
  have : Nonempty (Fin d ⊕ ↥(range i)ᶜ) := ⟨E.symm ⟨0, hd'⟩⟩
  have hb := (hg.isBouquet.mapDiffeo (ψ 1)).comp_injective E.injective
  rw [hψw] at hb
  have hrest : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (g (i k) u) = K k (ρ k u) := fun k u hu =>
    (hψS (i k) ⟨k, rfl⟩ u hu).trans (hgK k u hu)
  have hU : ∀ x ∈ ⋃ k, Sum.elim (fun k => ψ 1 ∘ g (i k)) (fun l : ↥(range i)ᶜ => ψ 1 ∘ g l) k ''
      Icc 0 1, ∃ l, x ∈ ψ 1 ∘ g l '' Icc 0 1 := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [← hE] at hk
    exact ⟨E k, hk⟩
  refine ⟨ε, ψ, i, hε, hψ, hψw, .of_equiv E ?_, fun k => ?_⟩
  · rw [hE]
    refine hthr.hasLoopBook hV (hB.thin hε.1 hε.2) hL hw (fun k => ?_) (fun l k => ?_) (hE ▸ hb)
      (fun k u hu => ?_) (hK.crossesStrips_comp hε hρ hrest) hN (fun x hx => ?_) ?_ (fun x hx => ?_)
      fun x hx => ?_
    · rintro ⟨p, hp, hpw⟩
      exact hwF k ⟨(p.1, ε * p.2), ⟨hp.1, by
        constructor <;> nlinarith [hε.1, hε.2, hp.2.1, hp.2.2]⟩, hpw⟩
    · exact (hdisj k).mono_left (subset_iUnion_of_subset l Subset.rfl)
    · exact mem_of_eq_of_mem (hrest k u hu) (hK.mem_page k _)
    · obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
      have key : ∀ y, y = g (i k) u → 0 < (conj (π y) * dC π y (N y)).im := by
        rintro _ rfl
        exact hNS (i k) ⟨k, rfl⟩ u hu
      exact key _ (hψS (i k) ⟨k, rfl⟩ u hu)
    · refine Eventually.mono ((L'.isClosed_carrier.isOpen_compl.preimage
        (ψ 1).symm.continuous).mem_nhdsSet.2 fun x hx => ?_) fun x hx =>
          (Complex.imCLM.contDiff.neg.contMDiff (n := ∞)).contMDiffAt.comp x
            ((hB'.isOpenBook.1 _ hx).1.comp x (ψ 1).symm.contMDiff.contMDiffAt)
      obtain ⟨l, u, -, rfl⟩ := hU x hx
      exact mem_of_eq_of_mem (s := L'.carrierᶜ) ((ψ 1).symm_apply_apply (g l u))
        (hg.mem_page l u).2
    · obtain ⟨l, u, -, rfl⟩ := hU x hx
      rw [comp_apply, (ψ 1).symm_apply_apply, (hg.mem_page l u).1]
      simp
    · obtain ⟨l, hl⟩ := hU x hx
      exact hNf l x hl
  · obtain ⟨u, hu, h1⟩ := hρs k (1 / 2) (by norm_num)
    obtain ⟨c, -, h2⟩ := hK.exists_crossing k
    refine ⟨u, hu, ?_⟩
    have h3 := h2.self_of_nhds
    rw [add_zero, mul_zero] at h3
    rw [hrest k u hu, h1, h3]

end FurtherProofs.ContactClass

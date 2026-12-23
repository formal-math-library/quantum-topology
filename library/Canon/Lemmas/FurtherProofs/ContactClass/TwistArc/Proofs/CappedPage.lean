/-
The page of an open book cut along the core of an annulus and capped.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PositiveTwist
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.AnnulusBand
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.CappedSurface
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.PageHeight

/-!
# The page cut along the core of an annulus

The closed page of an open book, cut along the core of a twist annulus and capped by two discs, is
a compact oriented surface with boundary the binding.  Its components meet the binding, and each of
them contains one of the two discs.

## Main results

* `FurtherProofs.ContactClass.exists_cappedPage`: the capped page with its map to the manifold.
-/

open Set Function Filter Topology Metric FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **The page cut along the core of an annulus and capped by two discs.** -/
theorem exists_cappedPage {o : Manifold.Orientation (𝓡 3) M} (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {A : ℂ → M} (hA : IsTwistAnnulus o L π A) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Manifold.Orientation (𝓡∂ 2) K) (i i' : EuclideanSpace ℝ (Fin 2) → K) (ψ : K → M),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i ∧ Injective i ∧
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i' ∧ Injective i' ∧
      Disjoint (range i) (range i') ∧
      (∀ x : K, (connectedComponent x ∩ (𝓡∂ 2).boundary K).Nonempty) ∧
      (∀ x : K, i 0 ∈ connectedComponent x ∨ i' 0 ∈ connectedComponent x) ∧
      ContMDiffOn (𝓡∂ 2) (𝓡 3) ∞ ψ {i 0, i' 0}ᶜ ∧ InjOn ψ {i 0, i' 0}ᶜ ∧
      ψ '' {i 0, i' 0}ᶜ = ((⋃ i, range (L i)) ∪ {q | π q = -1}) \ A '' sphere 0 (3 / 2) ∧
      (∀ x, x ∈ (𝓡∂ 2).boundary K ↔ x ∉ ({i 0, i' 0} : Set K) ∧ ψ x ∈ ⋃ i, range (L i)) ∧
      (∀ v ≠ 0, ψ (i v) = A (capPolar 1 v)) ∧ (∀ v ≠ 0, ψ (i' v) = A (capPolar (-1) v)) ∧
      ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
        {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → K}
        {s : Set Z}, MapsTo g s {i 0, i' 0}ᶜ → ContMDiffOn J (𝓡 3) ∞ (ψ ∘ g) s →
          ContMDiffOn J (𝓡∂ 2) ∞ g s := by
  set B := ⋃ i, range (L i)
  obtain ⟨X, _, _, _, _, _, R, ι, h, hemb, hι, hrange, hhs, hreg, hnonneg, hzero, -, hlift⟩ :=
    exists_pageHeight o hsm hπ
  -- the annulus in the surface
  have hAι : ∀ z : ℂ, 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 → A z ∈ range ι := fun z hz =>
    hrange.ge (Or.inr (Or.inr (hA.mapsTo hz).1))
  have : Nonempty X := ⟨(hAι 1 (by norm_num)).choose⟩
  let a : ℂ → X := invFun ι ∘ A
  have ha : ∀ z : ℂ, 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 → ι (a z) = A z := fun z hz => invFun_eq (hAι z hz)
  have has : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ a {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} :=
    hlift (hA.contMDiffOn.congr ha)
  have hopen : IsOpen {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have he := isAnnularBand_annulus has (fun z hz w hw hzw => hA.injOn hz hw
    ((ha z hz).symm.trans ((congrArg ι hzw).trans (ha w hw)))) (fun z hz hz' => by
      have h1 : ι ∘ a =ᶠ[𝓝 z] A := by
        filter_upwards [hopen.mem_nhds ⟨hz, hz'⟩] with w hw using ha w hw
      have h2 := hA.injective_mfderiv z hz hz'
      rw [← h1.mfderiv_eq, mfderiv_comp z ((hι _).mdifferentiableAt (by simp))
        ((has.contMDiffAt (hopen.mem_nhds ⟨hz, hz'⟩)).mdifferentiableAt (by simp))] at h2
      exact Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 3) ι (a z)) h2)
  have hpos : ∀ q, 0 < h (a (annulusPoint q)) := fun q => by
    have hq := annulusPoint_mem q
    refine lt_of_le_of_ne ((hnonneg _).2 (Or.inr ?_)) fun h0 => ?_
    · rw [ha _ hq]
      exact (hA.mapsTo hq).1
    · exact (hA.mapsTo hq).2 (ha _ hq ▸ (hzero _).1 h0.symm)
  obtain ⟨K, _, _, _, _, _, oK, i, i', φ, σ, hi, hii, hi', hii', hd, hφs, hσc, hφm, hσm, hσφ, hφσ,
    hbd, hφi, hφi', hfac⟩ := exists_cappedSurface R hhs hreg he hpos
  -- the page less the core, and the map back from it
  set P := (B ∪ {q | π q = -1}) \ A '' sphere 0 (3 / 2)
  have hcore : ∀ y, y ∈ (range fun t : ℝ => a (annulusPoint (t, 0))) ↔
      ι y ∈ A '' sphere 0 (3 / 2) := fun y => by
    rw [← range_annulusPoint_zero]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, (ha _ (annulusPoint_mem _)).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      exact ⟨t, hemb.injective ((ha _ (annulusPoint_mem _)).trans ht)⟩
  have hQ : ∀ y, (y ∈ {x | 0 ≤ h x} \ range fun t : ℝ => a (annulusPoint (t, 0))) ↔ ι y ∈ P :=
    fun y => and_congr (hnonneg y) (not_congr (hcore y))
  have hPr : ∀ q ∈ P, ι (invFun ι q) = q := fun q hq => invFun_eq (hrange.ge
    (hq.1.elim Or.inl fun h => Or.inr (Or.inr h)))
  let τ : M → K := σ ∘ invFun ι
  have hPQ : ∀ q ∈ P, invFun ι q ∈ {x | 0 ≤ h x} \ range fun t : ℝ => a (annulusPoint (t, 0)) :=
    fun q hq => (hQ _).2 ((hPr q hq).symm ▸ hq)
  have hτc : ContinuousOn τ P := hσc.comp (hemb.isInducing.continuousOn_iff.2
    (continuousOn_id.congr hPr)) hPQ
  have hψτ : ∀ q ∈ P, ι (φ (τ q)) = q := fun q hq =>
    (congrArg ι (hφσ (hPQ q hq))).trans (hPr q hq)
  have hτψ : ∀ x ∉ ({i 0, i' 0} : Set K), τ (ι (φ x)) = x := fun x hx =>
    (congrArg σ (leftInverse_invFun hemb.injective (φ x))).trans (hσφ hx)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oK, i, i',
    ι ∘ φ, hi, hii, hi', hii', hd, ?_, ?_, hι.comp_contMDiffOn hφs, fun x hx y hy h => ?_, ?_,
    fun x => ?_, fun v hv => ?_, fun v hv => ?_, fun hgs hg => hfac hgs (hlift hg)⟩
  · -- otherwise a side of the core would stay away from the binding
    intro x
    by_contra hne
    obtain ⟨y, hyx, hy⟩ : ∃ y ∈ connectedComponent x, y ∉ ({i 0, i' 0} : Set K) := by
      by_cases hx : x ∈ ({i 0, i' 0} : Set K)
      · obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
        rcases hx with rfl | rfl
        · refine ⟨i v, (isPreconnected_range hi.contMDiff.continuous).subset_connectedComponent
            ⟨0, rfl⟩ ⟨v, rfl⟩, ?_⟩
          rintro (h | h)
          exacts [hv (hii h), disjoint_left.1 hd ⟨v, rfl⟩ ⟨0, h.symm⟩]
        · refine ⟨i' v, (isPreconnected_range hi'.contMDiff.continuous).subset_connectedComponent
            ⟨0, rfl⟩ ⟨v, rfl⟩, ?_⟩
          rintro (h | h)
          exacts [disjoint_left.1 hd ⟨0, h.symm⟩ ⟨v, rfl⟩, hv (hii' h)]
      · exact ⟨x, mem_connectedComponent, hx⟩
    have hq : ι (φ y) ∈ ({q | π q = -1} \ L.carrier) \ A '' sphere 0 (3 / 2) := by
      have h1 := (hQ _).1 (hφm hy)
      have h2 : ι (φ y) ∉ B := fun h => hne ⟨y, hyx, (hbd y).2 ⟨hy, (hzero _).2 h⟩⟩
      exact ⟨⟨h1.1.resolve_left h2, h2⟩, h1.2⟩
    obtain ⟨b, hb, hbB⟩ := hA.nonempty_closure_inter _ hq
    have hZ : connectedComponentIn (({q | π q = -1} \ L.carrier) \ A '' sphere 0 (3 / 2))
        (ι (φ y)) ⊆ P := fun q hq =>
      ⟨Or.inr (connectedComponentIn_subset _ _ hq).1.1, (connectedComponentIn_subset _ _ hq).2⟩
    have hbP : b ∈ P := ⟨Or.inl hbB, fun ⟨z, hz, hzb⟩ => (hA.mapsTo (x := z) (by
      rw [mem_sphere_zero_iff_norm] at hz
      constructor <;> norm_num [hz])).2 (hzb ▸ hbB)⟩
    have hC : connectedComponent y = connectedComponent x := connectedComponent_eq hyx ▸ rfl
    refine hne ⟨τ b, ?_, (hbd _).2 ⟨hσm (hPQ b hbP), (hzero _).2 ((hψτ b hbP).symm ▸ hbB)⟩⟩
    refine closure_minimal ?_ isClosed_connectedComponent
      (((hτc b hbP).mono hZ).mem_closure_image hb)
    rw [← hC]
    refine (isPreconnected_connectedComponentIn.image τ (hτc.mono hZ)).subset_connectedComponent
      ⟨_, mem_connectedComponentIn hq, hτψ y hy⟩
  · -- otherwise the page would not be connected
    intro x
    by_contra! hx
    have hCP : ∀ y ∈ connectedComponent x, y ∉ ({i 0, i' 0} : Set K) := by
      rintro y hy (rfl | rfl)
      exacts [hx.1 hy, hx.2 hy]
    have : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) K
    have hsphere : sphere (0 : ℂ) (3 / 2) ⊆ {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      constructor <;> norm_num [hz]
    have hAc : IsClosed (A '' sphere 0 (3 / 2)) :=
      ((isCompact_sphere _ _).image_of_continuousOn
        (hA.contMDiffOn.continuousOn.mono hsphere)).isClosed
    have hSc : IsClosed ((ι ∘ φ) '' connectedComponent x) :=
      (isClosed_connectedComponent.isCompact.image_of_continuousOn
        ((hι.continuous.comp_continuousOn hφs.continuousOn).mono hCP)).isClosed
    obtain ⟨u, hu, hue⟩ := continuousOn_iff'.1 hτc _ (isOpen_connectedComponent (x := x))
    obtain ⟨P', _, _, _, _, _, _, _, j, hj, -, -, hjr, -⟩ := exists_pageSurface o hn hsm hπ
    have hconn : IsPreconnected (B ∪ {q | π q = -1}) := hjr ▸ isPreconnected_range hj.continuous
    have hS : ∀ q ∈ B ∪ {q | π q = -1}, q ∈ u ∩ (A '' sphere 0 (3 / 2))ᶜ ↔
        q ∈ (ι ∘ φ) '' connectedComponent x := by
      intro q hq
      constructor
      · rintro ⟨hqu, hqA⟩
        have h1 : q ∈ τ ⁻¹' connectedComponent x ∩ P := hue.ge ⟨hqu, hq, hqA⟩
        exact ⟨τ q, h1.1, hψτ q h1.2⟩
      · rintro ⟨y, hy, rfl⟩
        have h1 : ι (φ y) ∈ P := (hQ _).1 (hφm (hCP y hy))
        have h2 : τ (ι (φ y)) ∈ connectedComponent x := by rwa [hτψ y (hCP y hy)]
        exact ⟨(hue.le ⟨h2, h1⟩).1, h1.2⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hconn _ _ (hu.inter hAc.isOpen_compl)
      hSc.isOpen_compl (fun q hq => (em _).imp (hS q hq).2 id)
      (eq_empty_of_forall_notMem fun q hq => hq.2.2 ((hS q hq.1).1 hq.2.1)) with h | h
    · have hz : (3 / 2 : ℂ) ∈ sphere (0 : ℂ) (3 / 2) := by simp
      exact (h (Or.inr (hA.mapsTo (hsphere hz)).1)).2 ⟨_, hz, rfl⟩
    · exact h ((hQ _).1 (hφm (hCP x mem_connectedComponent))).1 ⟨x, mem_connectedComponent, rfl⟩
  · rw [← hτψ x hx, ← hτψ y hy]
    exact congrArg τ h
  · exact Subset.antisymm (image_subset_iff.2 fun x hx => (hQ _).1 (hφm hx)) fun q hq =>
      ⟨τ q, hσm (hPQ q hq), hψτ q hq⟩
  · rw [hbd, hzero]
    rfl
  · rw [← Canon.turnPolar_arg v, capPolar_turnPolar (one_pow 2) (norm_pos_iff.2 hv), one_mul,
      ← ha _ (annulusPoint_mem _)]
    exact congrArg ι (hφi _ (norm_pos_iff.2 hv))
  · rw [← Canon.turnPolar_arg v, capPolar_turnPolar (by norm_num) (norm_pos_iff.2 hv),
      neg_one_mul, ← ha _ (annulusPoint_mem _)]
    exact congrArg ι (hφi' _ (norm_pos_iff.2 hv))

end FurtherProofs.ContactClass

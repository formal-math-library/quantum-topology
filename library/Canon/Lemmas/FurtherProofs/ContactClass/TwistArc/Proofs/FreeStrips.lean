/-
Strips off an annulus of a page that cut the page less the annulus into two pieces.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.PageParts
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.CappedPage
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.SeparatingStrips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.StraightStrips

/-!
# Strips off a twist annulus

The page of an open book cut along the core of a twist annulus and capped by two discs has strips
off the discs that cut it into two pieces, one about each disc.  They are strips of the page off
the annulus, and the two pieces lie on its two sides.

## Main results

* `FurtherProofs.ContactClass.exists_freeStrips`: the strips and the pieces.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact FarFloer.Contact.BandedDisc

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **Strips off a twist annulus** that cut the page less the annulus into its two sides. -/
theorem exists_freeStrips {o : Manifold.Orientation (𝓡 3) M} (hn : 0 < n)
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {A : ℂ → M} (hA : IsTwistAnnulus o L π A) {g : ℕ}
    (hg : Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | π q = -1}) g n 0) :
    ∃ (k : ℕ) (F : Fin k → ℝ × ℝ → M) (δ η : ℝ) (U V W W' : Set M) (j j' : Fin n) (t t' : ℝ),
      k + 2 = 2 * g + n ∧ IsStripSystem π T δ F ∧
      (∀ i, Disjoint (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})) ∧
      IsOpen W ∧ U = W ∩ openPage L π ∧ IsPreconnected U ∧
      IsOpen W' ∧ V = W' ∩ openPage L π ∧ IsPreconnected V ∧ Disjoint U V ∧
      U ∪ V = openPage L π \ (A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ {0})) ∧
      0 < η ∧ η < 1 / 2 ∧ A '' {z | 2 < ‖z‖ ∧ ‖z‖ < 2 + η} ⊆ U ∧
      A '' {z | 1 - η < ‖z‖ ∧ ‖z‖ < 1} ⊆ V ∧
      (∀ s r : ℝ, |s - t| < η → 0 < r → r < η → T j (s, ((-r : ℝ) : ℂ)) ∈ U) ∧
      ∀ s r : ℝ, |s - t'| < η → 0 < r → r < η → T j' (s, ((-r : ℝ) : ℂ)) ∈ V := by
  by_contra hG
  obtain ⟨P, _, _, _, _, _, _, oP, j, hj, hjs, hjd, hrange, hbd, -, hlift⟩ :=
    exists_pageSurface o hn hsm hπ
  obtain ⟨K, _, _, _, _, _, oK, i, i', ψ, hi, hinj, hi', hinj', hii, hKb, hKc, hψs, hψi, hψr, hψb,
    hψ1, hψ2, hψl⟩ := exists_cappedPage hn hsm hπ hA
  obtain ⟨k, S, G, U, V, hS, hχ, hSi, hSi', hUo, hVo, hUc, hVc, hUV, hUVe, hUi, hVi, hpU, hpV⟩ :=
    exists_crossStrips_separating oK hKb hi hinj hi' hinj' hii hKc
  -- the annulus in the surface of the page
  set Ω : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} with hΩ
  have hΩo : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  refine hG ?_
  set R : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} with hR
  have hRΩ : R ⊆ Ω := fun z hz => ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩
  let a : ℂ → P := fun z => invFun j (A z)
  have hja : ∀ z ∈ Ω, j (a z) = A z := fun z hz =>
    invFun_eq (hrange.ge (Or.inr (hA.mapsTo hz).1))
  have has : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ a Ω := hlift (hA.contMDiffOn.congr hja)
  have had : ∀ z ∈ Ω, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) a z) := fun z hz v w hvw => by
    have h1 := fun v => mfderiv_comp_apply z ((hjs (a z)).mdifferentiableAt (by simp))
      ((has.contMDiffAt (hΩo.mem_nhds hz)).mdifferentiableAt (by simp)) v
    have h2 : j ∘ a =ᶠ[𝓝 z] A := by filter_upwards [hΩo.mem_nhds hz] with w hw using hja w hw
    rw [h2.mfderiv_eq] at h1
    refine hA.injective_mfderiv z hz.1 hz.2 ?_
    exact (h1 v).trans ((congrArg _ hvw).trans (h1 w).symm)
  have haB : ∀ z ∈ Ω, a z ∈ (𝓡∂ 2).interior P := fun z hz => by
    rw [← ModelWithCorners.compl_boundary, hbd, mem_compl_iff, mem_preimage, hja z hz]
    exact (hA.mapsTo hz).2
  -- the two surfaces less the core and the centres
  set C₀ : Set M := A '' sphere 0 (3 / 2) with hC₀
  have hcΩ : sphere (0 : ℂ) (3 / 2) ⊆ Ω := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩
  set Kc : Set K := {i 0, i' 0}ᶜ with hKcd
  set Pc : Set P := (a '' sphere 0 (3 / 2))ᶜ with hPcd
  have hPc : ∀ y, y ∈ Pc ↔ j y ∉ C₀ := fun y => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hja z (hcΩ hz)).symm⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, hj.injective ((hja z (hcΩ hz)).trans h)⟩
  have hPo : IsOpen Pc := ((isCompact_sphere 0 _).image_of_continuousOn
    (has.continuousOn.mono hcΩ)).isClosed.isOpen_compl
  let φ : K → P := fun x => invFun j (ψ x)
  have hφ : ∀ x ∈ Kc, j (φ x) = ψ x := fun x hx =>
    invFun_eq (hrange.ge (hψr.le ⟨x, hx, rfl⟩).1)
  have hθ' : ∀ y ∈ Pc, ∃ x ∈ Kc, ψ x = j y := fun y hy =>
    hψr.ge ⟨hrange.le (mem_range_self y), (hPc y).1 hy⟩
  have : Nonempty K := ⟨i 0⟩
  let θ : P → K := fun y => invFunOn ψ Kc (j y)
  have hθ : ∀ y ∈ Pc, θ y ∈ Kc ∧ ψ (θ y) = j y := fun y hy => invFunOn_pos (hθ' y hy)
  have hst : ∀ x ∈ Kc, φ x ∈ Pc ∧ θ (φ x) = x := fun x hx => by
    have h1 : φ x ∈ Pc := (hPc _).2 (by rw [hφ x hx]; exact (hψr.le ⟨x, hx, rfl⟩).2)
    exact ⟨h1, hψi (hθ _ h1).1 hx ((hθ _ h1).2.trans (hφ x hx))⟩
  have hts : ∀ y ∈ Pc, θ y ∈ Kc ∧ φ (θ y) = y := fun y hy =>
    ⟨(hθ y hy).1, hj.injective ((hφ _ (hθ y hy).1).trans (hθ y hy).2)⟩
  have hφs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ Kc := hlift (hψs.congr hφ)
  have hθs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ θ Pc := hψl (fun y hy => (hθ y hy).1)
    (hjs.contMDiffOn.congr fun y hy => (hθ y hy).2)
  have hb : ∀ x ∈ Kc, φ x ∈ (𝓡∂ 2).boundary P ↔ x ∈ (𝓡∂ 2).boundary K := fun x hx => by
    rw [hbd, mem_preimage, hφ x hx, hψb]
    exact (and_iff_right hx).symm
  -- the number of strips
  have hcount : k + 2 = 2 * g + n := by
    have hP : Surface.IsOfType P g n 0 :=
      hg.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm
    have h1 := (hP.interior (𝓡∂ 2) finrank_euclideanSpace_fin).eulerCharacteristic_eq_of_punctured
    have hr : {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} ⊆ Ω := fun z hz =>
      ⟨lt_of_le_of_lt (by norm_num) hz.1, hz.2.trans_le (by norm_num)⟩
    rw [eulerCharacteristic_interior_capped hi hinj hi' hinj' hii hφs.continuousOn hθs.continuousOn
      hst hts hb (has.continuousOn.mono hRΩ) (fun z hz w hw h => hA.injOn (hRΩ hz) (hRΩ hw) (by
        rw [← hja z (hRΩ hz), ← hja w (hRΩ hw), h]))
      (isOpen_image_annulus ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)) (has.mono hr) fun z hz => had z (hr hz))
      (image_subset_iff.2 fun z hz => haB z (hr hz)), hχ] at h1
    push_cast at h1
    omega
  -- the discs and the strips
  have hin : ∀ {f : EuclideanSpace ℝ (Fin 2) → K},
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ f → ∀ v,
        f v ∈ (𝓡∂ 2).interior K := fun hf v => by
    rw [← mem_preimage, hf.preimage_interior (by simp), ModelWithCorners.interior_eq_univ]
    exact mem_univ v
  have hKcB : ∀ x, x ∉ i '' closedBall 0 1 ∪ i' '' closedBall 0 1 → x ∈ Kc := fun x hx h =>
    hx (h.imp (fun h => ⟨0, mem_closedBall_self zero_le_one, h.symm⟩)
      fun h => ⟨0, mem_closedBall_self zero_le_one, h.symm⟩)
  have hSK : ∀ l, ∀ p ∈ stripBox, S l p ∉ i '' closedBall 0 1 ∪ i' '' closedBall 0 1 :=
    fun l p hp h => h.elim (disjoint_left.1 (hSi l) ⟨p, hp, rfl⟩)
      (disjoint_left.1 (hSi' l) ⟨p, hp, rfl⟩)
  have hring : ∀ x ∈ Kc, ψ x ∈ A '' R ↔ x ∈ i '' closedBall 0 1 ∪ i' '' closedBall 0 1 :=
    fun x hx => mem_ring_iff hinj hinj' hii hψi hψ1 hψ2 hx (hψr.le ⟨x, hx, rfl⟩).2
  by_contra hG
  obtain ⟨F, δ, Φ, hF, hFS, hFm, hΦ, hΦb⟩ := (hS.comp hPo hφs hθs hst (fun y hy => (hts y hy).2) hb
    fun l => image_subset_iff.2 fun p hp => hKcB _ (hSK l p hp)).exists_isStripSystem hT hsm hπ hj
      hjs hjd hrange hbd fun hg => hlift hg
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ stripBox := fun p hp =>
    ⟨hp.1, lt_of_lt_of_le (by norm_num) hp.2.1, hp.2.2.trans_lt one_lt_two⟩
  have hline : Icc (0 : ℝ) 1 ×ˢ {0} ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; norm_num⟩
  -- the map of the capped surface to the page
  have hfix : ∀ y, j y ∈ A '' R → Φ y = y := fun y hy => hΦ y fun l ⟨p, hp, h⟩ => by
    have hp' := hSK l p (hbox hp)
    refine hp' ((hring _ (hKcB _ hp')).1 ?_)
    rw [← hφ _ (hKcB _ hp'), show φ (S l p) = y from h]
    exact hy
  let Ψ : K → M := fun x => j (Φ (φ x))
  have hΨc : ContinuousOn Ψ Kc :=
    (hj.continuous.comp Φ.continuous).comp_continuousOn hφs.continuousOn
  have hΨi : InjOn Ψ Kc := fun x hx y hy h => by
    rw [← (hst x hx).2, ← (hst y hy).2, Φ.injective (hj.injective h)]
  have hpage : ∀ y : P, j y ∈ openPage L π ↔ y ∉ (𝓡∂ 2).boundary P := fun y => by
    rw [hbd]
    exact ⟨fun h => h.2, fun h => ⟨(hrange.le (mem_range_self y)).resolve_left h, h⟩⟩
  have hpart : ∀ O ⊆ (𝓡∂ 2).interior K, O ⊆ Kc → IsOpen O →
      ∃ W, IsOpen W ∧ Ψ '' O = W ∩ openPage L π := fun O hO hOK hOo => by
    obtain ⟨W, hW, hWO⟩ := hj.isInducing.isOpen_iff.1 (Φ.isOpenMap _
      (isOpen_image_of_inverse hPo hθs.continuousOn hst (fun y hy => (hts y hy).2) hOo hOK))
    refine ⟨W, hW, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨hWO.ge ⟨_, ⟨x, hx, rfl⟩, rfl⟩, (hpage _).2 ?_⟩
      rw [hΦb, hb x (hOK hx), ← mem_compl_iff, ModelWithCorners.compl_boundary]
      exact hO hx
    · rintro x ⟨hxW, hx⟩
      obtain ⟨y, rfl⟩ := hrange.ge (Or.inr hx.1)
      obtain ⟨_, ⟨u, hu, rfl⟩, hy⟩ := hWO.le hxW
      exact ⟨u, hu, congrArg j hy⟩
  set E : Set M := A '' R ∪ ⋃ l, F l '' (Icc 0 1 ×ˢ {0}) with hE
  have hEc : IsClosed E := by
    refine IsClosed.union (IsCompact.isClosed ?_) (isClosed_iUnion_of_finite fun l => ?_)
    · refine ((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset ((isClosed_le continuous_const
        continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun z hz => mem_closedBall_zero_iff.2 hz.2).image_of_continuousOn
          (hA.contMDiffOn.continuousOn.mono hRΩ)
    · exact ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
        ((hF.continuousOn l).mono hline)).isClosed
  have hout : ∀ x, x ∉ i '' closedBall 0 1 ∪ i' '' closedBall 0 1 →
      (∀ l, x ∉ S l '' (Icc 0 1 ×ˢ {0})) → Ψ x ∉ E := fun x hx hxS h => by
    have hxK := hKcB x hx
    rcases h with h | h
    · have h1 : φ x = Φ (φ x) := Φ.injective (hfix _ h).symm
      refine hx ((hring x hxK).1 ?_)
      rw [← hφ x hxK, h1]
      exact h
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      rw [hFm] at hl
      obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, h1⟩, h2⟩ := hl
      have hp' := hKcB _ (hSK l p (hbox (hline hp)))
      exact hxS l ⟨p, hp, hΨi hp' hxK (h2 ▸ congrArg j h1)⟩
  -- the two pieces
  have hUVd : ∀ x ∈ U ∪ V, x ∈ (𝓡∂ 2).interior K ∧ x ∉ i '' closedBall 0 1 ∪ i' '' closedBall 0 1 ∧
      ∀ l, x ∉ S l '' (Icc 0 1 ×ˢ {0}) := fun x hx => by
    obtain ⟨h1, h2⟩ := hUVe.le hx
    exact ⟨h1, fun h => h2 (Or.inl h), fun l h => h2 (Or.inr (mem_iUnion.2 ⟨l, h⟩))⟩
  have hUVK : U ∪ V ⊆ Kc := fun x hx => hKcB x (hUVd x hx).2.1
  obtain ⟨W, hW, hWU⟩ := hpart U (fun x hx => (hUVd x (Or.inl hx)).1)
    (subset_union_left.trans hUVK) hUo
  obtain ⟨W', hW', hWV⟩ := hpart V (fun x hx => (hUVd x (Or.inr hx)).1)
    (subset_union_right.trans hUVK) hVo
  have hdis : Disjoint (Ψ '' U) (Ψ '' V) := disjoint_left.2 (by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    obtain rfl := hΨi (hUVK (Or.inr hy)) (hUVK (Or.inl hx)) h
    exact disjoint_left.1 hUV hx hy)
  have hcov : Ψ '' U ∪ Ψ '' V = openPage L π \ E := by
    rw [← image_union]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hUVd u hu
      refine ⟨?_, hout u h2 h3⟩
      rcases hu with hu | hu
      exacts [(hWU.le ⟨u, hu, rfl⟩).2, (hWV.le ⟨u, hu, rfl⟩).2]
    · rintro ⟨hx, hxE⟩
      obtain ⟨y', rfl⟩ := hrange.ge (Or.inr hx.1)
      obtain ⟨y, rfl⟩ := Φ.surjective y'
      have hyR : j y ∉ A '' R := fun h => hxE (Or.inl (by rwa [hfix y h]))
      have hyP : y ∈ Pc := (hPc y).2 fun ⟨z, hz, h⟩ => hyR ⟨z, by
        rw [mem_sphere_zero_iff_norm] at hz
        exact ⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩, h⟩
      obtain ⟨hu, huy⟩ := hts y hyP
      refine ⟨θ y, hUVe.ge ⟨?_, ?_⟩, by show j (Φ (φ (θ y))) = _; rw [huy]⟩
      · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← hb _ hu, huy, ← hΦb, ← hpage]
        exact hx
      · rintro (h | h)
        · exact hyR (by rw [← (hθ y hyP).2]; exact (hring _ hu).2 h)
        · obtain ⟨l, p, hp, h⟩ := mem_iUnion.1 h
          refine hxE (Or.inr (mem_iUnion.2 ⟨l, ?_⟩))
          rw [hFm]
          exact ⟨_, ⟨y, ⟨p, hp, by show φ (S l p) = y; rw [h, huy]⟩, rfl⟩, rfl⟩
  -- the collars of the ring
  have hcollar : ∀ {f f' : EuclideanSpace ℝ (Fin 2) → K} {O O' : Set K} {σ : ℝ}, σ * σ = 1 →
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ f → Injective f →
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ f' →
      Disjoint (range f) (range f') → (∀ l, Disjoint (S l '' stripBox) (f '' closedBall 0 1)) →
      (∀ v ≠ 0, ψ (f v) = A (capPolar σ v)) → IsOpen O → IsOpen O' → Disjoint O O' →
      O ∪ O' = (𝓡∂ 2).interior K \
        (f '' closedBall 0 1 ∪ f' '' closedBall 0 1 ∪ ⋃ l, S l '' (Icc 0 1 ×ˢ {0})) →
      O ⊆ Kc → (closure O ∩ f '' closedBall 0 1).Nonempty →
      ∃ η, 0 < η ∧ η < 1 / 2 ∧ ∀ z : ℂ, z ≠ 0 → 1 / 2 < σ * (‖z‖ - 3 / 2) →
        σ * (‖z‖ - 3 / 2) < 1 / 2 + η → A z ∈ Ψ '' O := by
    intro f f' O O' σ hσ hf hfi hf' hff hfS hfψ hO hO' hOO hOe hOK hcl
    have hsub : ∀ v, 1 < ‖v‖ → f v ∉ f' '' closedBall 0 1 ∪ ⋃ l, S l '' (Icc 0 1 ×ˢ Icc (-1) 1) →
        f v ∈ O ∪ O' := fun v hv hvC => hOe.ge ⟨hin hf v, by
      rintro ((⟨w, hw, h⟩ | h) | h)
      · rw [hfi h, mem_closedBall_zero_iff] at hw
        exact hw.not_gt hv
      · exact hvC (Or.inl h)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact hvC (Or.inr (mem_iUnion.2 ⟨l, image_mono hline hl⟩))⟩
    obtain ⟨ε, hε, hεO⟩ := exists_collar_subset
      (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hfi)
      (C := f' '' closedBall 0 1 ∪ ⋃ l, S l '' (Icc 0 1 ×ˢ Icc (-1) 1))
      ((((isCompact_closedBall 0 1).image hf'.contMDiff.continuous).union
        (isCompact_iUnion fun l => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          ((hS.contMDiffOn_strip l).continuousOn.mono hbox))).isClosed)
      (disjoint_union_left.2 ⟨(hff.mono (image_subset_range _ _) (image_subset_range _ _)).symm,
        disjoint_iUnion_left.2 fun l => (hfS l).mono_left (image_mono hbox)⟩) hO hO' hOO
      hsub (disjoint_left.2 fun x hx h => (hOe.le (Or.inl hx)).2 (Or.inl (Or.inl h))) hcl
    obtain ⟨η, hη, hη', h⟩ := exists_capPolar_eq_of_lt hε
    refine ⟨η, hη, hη', fun z hz h1 h2 => ?_⟩
    obtain ⟨v, hv, hv', rfl⟩ := h σ hσ z hz h1 h2
    obtain ⟨hvO, hvC⟩ := hεO v hv hv'
    refine ⟨f v, hvO, ?_⟩
    have hv0 : v ≠ 0 := norm_pos_iff.1 (zero_le_one.trans_lt hv)
    have h3 : Φ (φ (f v)) = φ (f v) := hΦ _ fun l ⟨p, hp, h4⟩ => by
      have hp' := hKcB _ (hSK l p (hbox hp))
      have h5 : S l p = f v := by
        rw [← (hst _ hp').2, ← (hst _ (hOK hvO)).2]
        exact congrArg θ h4
      exact hvC (Or.inr (mem_iUnion.2 ⟨l, p, hp, h5⟩))
    show j (Φ (φ (f v))) = _
    rw [h3, hφ _ (hOK hvO), hfψ v hv0]
  obtain ⟨η₁, hη₁, hη₁', hcol₁⟩ := hcollar (one_mul 1) hi hinj hi' hii hSi hψ1 hUo hVo hUV hUVe
    (subset_union_left.trans hUVK) hUi
  obtain ⟨η₂, hη₂, hη₂', hcol₂⟩ := hcollar (by norm_num : (-1 : ℝ) * -1 = 1) hi' hinj' hi hii.symm
    hSi' hψ2 hVo hUo hUV.symm (by rw [union_comm V, hUVe, union_comm (i '' _)])
    (subset_union_right.trans hUVK) hVi
  -- the points of the binding
  have hbind : ∀ {O : Set K} {p : K}, O ⊆ Kc → p ∈ closure O ∩ (𝓡∂ 2).boundary K →
      (∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0})) →
        Ψ p ∈ closure (Ψ '' O) ∧ Ψ p ∈ ⋃ i, range (L i) ∧ Ψ p ∉ E := fun {O p} hO hp hpS => by
    have hpB : p ∉ i '' closedBall 0 1 ∪ i' '' closedBall 0 1 := by
      have hp' : p ∉ (𝓡∂ 2).interior K := (𝓡∂ 2).compl_interior.ge hp.2
      rintro (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩)
      exacts [hp' (hin hi v), hp' (hin hi' v)]
    have hpK := hKcB p hpB
    refine ⟨((hΨc p hpK).mono hO).mem_closure_image hp.1, ?_, hout p hpB hpS⟩
    have : Φ (φ p) ∈ (𝓡∂ 2).boundary P := (hΦb _).2 ((hb p hpK).2 hp.2)
    rwa [hbd] at this
  obtain ⟨p, hp, hpS⟩ := hpU
  obtain ⟨p', hp', hpS'⟩ := hpV
  obtain ⟨h1, h2, h3⟩ := hbind (subset_union_left.trans hUVK) hp hpS
  obtain ⟨h1', h2', h3'⟩ := hbind (subset_union_right.trans hUVK) hp' hpS'
  obtain ⟨j₁, t₁, η₃, hη₃, hT₁⟩ := exists_mem_of_mem_closure hπ hEc hW hWU hW' hWV hdis hcov
    h1 h2 h3
  obtain ⟨j₂, t₂, η₄, hη₄, hT₂⟩ := exists_mem_of_mem_closure hπ hEc hW' hWV hW hWU hdis.symm
    (by rw [union_comm, hcov]) h1' h2' h3'
  set η := min (min η₁ η₂) (min η₃ η₄) with hη
  have e₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e₃ : η ≤ η₃ := (min_le_right _ _).trans (min_le_left _ _)
  have e₄ : η ≤ η₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine hG ⟨k, F, δ, η, Ψ '' U, Ψ '' V, W, W', j₁, j₂, t₁, t₂, hcount, hF, fun l => ?_, hW, hWU,
    hUc.image _ (hΨc.mono (subset_union_left.trans hUVK)), hW', hWV,
    hVc.image _ (hΨc.mono (subset_union_right.trans hUVK)), hdis, hcov,
    lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄), e₁.trans_lt hη₁', ?_, ?_,
    fun s r hs hr hr' => hT₁ s r (hs.trans_le e₃) hr (hr'.trans_le e₃),
    fun s r hs hr hr' => hT₂ s r (hs.trans_le e₄) hr (hr'.trans_le e₄)⟩
  · refine disjoint_left.2 fun x hx hxR => ?_
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hFS l hx
    have hp' := hSK l p hp
    exact hp' ((hring _ (hKcB _ hp')).1 (by rw [← hφ _ (hKcB _ hp')]; exact hxR))
  · rintro _ ⟨z, hz, rfl⟩
    exact hcol₁ z (norm_pos_iff.1 (zero_le_two.trans_lt hz.1)) (by linarith [hz.1])
        (by linarith [hz.2])
  · rintro _ ⟨z, hz, rfl⟩
    exact hcol₂ z (norm_pos_iff.1 (by linarith [hz.1])) (by linarith [hz.2]) (by linarith [hz.1])

end FurtherProofs.ContactClass

end

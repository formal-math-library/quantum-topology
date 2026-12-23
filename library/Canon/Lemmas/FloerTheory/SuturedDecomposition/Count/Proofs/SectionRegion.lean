/-
Two sections of the fourth power of the tangent lines over an open set with one direction on the
frontier of a part of it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Mathlib.Analysis.Complex.Tietze

/-!
# The zeros of two sections over a part of a closed surface

Let two sections of the fourth power of the tangent lines over an open set of a closed surface
have simple zeros, and let an open part with closure in the set have on its frontier no zero of
them and a continuous logarithm of their quotient.  The logarithm extends, and the quotient divided
by its exponential, put equal to one outside the part, is continuous off the zeros, so the two
sections have equally many zeros in the part, counted with signs.

## Main results

* `FarFloer.Sutured.sum_sgn_filter_eq`: equally many zeros in the part.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open scoped Manifold ContDiff

namespace FarFloer.Sutured

section Local

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {σ τ : S → ℂ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent σ φ) φ.source)
  (hτ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent τ φ) φ.source)

include hσ hτ in
/-- The quotient of two sections is continuous off the zeros of the second. -/
theorem continuousAt_section_div {x : S} (hx : σ x ≠ 0) :
    ContinuousAt (fun y => τ y / σ y) x := by
  set c := chartAt ℂ x
  have hs : c.source ∈ 𝓝 x := c.open_source.mem_nhds (mem_chart_source ℂ x)
  have hd : ∀ y ∈ c.source, deriv (c ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0 := fun y hy =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ y) hy
  refine ((((hτ c (IsManifold.chart_mem_maximalAtlas x)).continuousAt hs).div
    ((hσ c (IsManifold.chart_mem_maximalAtlas x)).continuousAt hs) ?_)).congr ?_
  · exact mul_ne_zero (pow_ne_zero _ (hd x (mem_chart_source ℂ x))) hx
  · filter_upwards [hs] with y hy
    exact mul_div_mul_left _ _ (pow_ne_zero _ (hd y hy))

end Local

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {U : TopologicalSpace.Opens S} {σ τ : U → ℂ} {Z Z' : Finset U} {sgn sgn' : U → ℤ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω U,
    ContinuousOn (IND.quarticComponent σ φ) φ.source)
  (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
  (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => IND.quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
  (hτ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω U,
    ContinuousOn (IND.quarticComponent τ φ) φ.source)
  (hzero' : ∀ p, τ p = 0 ↔ p ∈ Z')
  (hsgn' : ∀ q ∈ Z', (sgn' q = 1 ∨ sgn' q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => IND.quarticComponent τ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q) ∧ 0 < sgn' q * L.det)

include hσ hzero hsgn hτ hzero' hsgn' in
open scoped Classical in
/-- **Equally many zeros in a part.**  If the quotient of two sections has a continuous logarithm
on the frontier of an open part with closure in their open set, the part holds equally many zeros
of both, counted with signs. -/
theorem sum_sgn_filter_eq {R : Set S} (hR : IsOpen R) (hcl : closure R ⊆ U) {ℓ : S → ℂ}
    (hℓ : ContinuousOn ℓ (frontier R))
    (hfr : ∀ p : U, (p : S) ∈ frontier R → σ p ≠ 0 ∧ τ p = σ p * Complex.exp (ℓ p)) :
    ∑ q ∈ Z.filter (fun q : U => (q : S) ∈ R), sgn q =
      ∑ q ∈ Z'.filter (fun q : U => (q : S) ∈ R), sgn' q := by
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq isClosed_frontier
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hℓ⟩
  have hLℓ : ∀ p ∈ frontier R, L p = ℓ p := fun p hp =>
    congrFun (congrArg DFunLike.coe hL) ⟨p, hp⟩
  set G : U → ℂ := fun y => τ y / σ y * Complex.exp (-L y) with hG
  set h : S → ℂ := fun p => if p ∈ closure R then Function.extend Subtype.val G 1 p else 1 with hh
  have hval : ∀ y : U, Function.extend Subtype.val G 1 (y : S) = G y := fun y =>
    Subtype.val_injective.extend_apply _ _ _
  have hG1 : ∀ y : U, (y : S) ∈ frontier R → G y = 1 := fun y hy => by
    obtain ⟨h0, he⟩ := hfr y hy
    rw [hG]
    simp only
    rw [he, hLℓ _ hy, mul_div_cancel_left₀ _ h0, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]
  -- the zeros in the part
  set Pu : Finset U := (Z ∪ Z').filter fun q : U => (q : S) ∈ R
  set P : Finset S := Pu.map ⟨_, Subtype.val_injective⟩
  have hPR : ∀ q ∈ P, ∃ x ∈ Pu, (x : S) = q ∧ q ∈ R := fun q hq => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hq
    exact ⟨x, hx, rfl, (Finset.mem_filter.1 hx).2⟩
  have hne : ∀ y : U, (y : S) ∉ P → (y : S) ∈ closure R → σ y ≠ 0 ∧ τ y ≠ 0 := by
    intro y hyP hyc
    by_cases hyR : (y : S) ∈ R
    · have hy : y ∉ Z ∧ y ∉ Z' := by
        refine not_or.1 fun h => hyP (Finset.mem_map.2 ⟨y, Finset.mem_filter.2 ⟨?_, hyR⟩, rfl⟩)
        exact Finset.mem_union.2 h
      exact ⟨fun h => hy.1 ((hzero y).1 h), fun h => hy.2 ((hzero' y).1 h)⟩
    · have hyf : (y : S) ∈ frontier R := ⟨hyc, by rwa [hR.interior_eq]⟩
      obtain ⟨h0, he⟩ := hfr y hyf
      exact ⟨h0, he ▸ mul_ne_zero h0 (Complex.exp_ne_zero _)⟩
  have hGc : ∀ y : U, σ y ≠ 0 → ContinuousAt (Function.extend Subtype.val G 1) (y : S) := by
    intro y hy
    refine U.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff.1 ?_
    have hc : ContinuousAt G y := (continuousAt_section_div hσ hτ hy).mul (by fun_prop)
    exact hc.congr (Eventually.of_forall fun z => (hval z).symm)
  have hcont : ContinuousOn h (P : Set S)ᶜ := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hpc : p ∈ closure R
    swap
    · exact continuousAt_const.congr <| (isClosed_closure.isOpen_compl.eventually_mem hpc).mono
        fun q hq => (if_neg hq).symm
    obtain ⟨y, rfl⟩ : ∃ y : U, (y : S) = p := ⟨⟨p, hcl hpc⟩, rfl⟩
    have hcy := hGc y (hne y hp hpc).1
    by_cases hyR : (y : S) ∈ R
    · exact hcy.congr ((hR.eventually_mem hyR).mono fun q hq => (if_pos (subset_closure hq)).symm)
    have hy1 := hG1 y ⟨hpc, by rwa [hR.interior_eq]⟩
    rw [ContinuousAt, hh]
    simp only [hpc, if_true, hval, hy1]
    refine Tendsto.if' ?_ tendsto_const_nhds
    have := hcy.tendsto
    rwa [hval, hy1] at this
  have hnz : ∀ p ∉ P, h p ≠ 0 := fun p hp => by
    by_cases hpc : p ∈ closure R
    swap
    · rw [hh]; simp [hpc]
    obtain ⟨h1, h2⟩ := hne ⟨p, hcl hpc⟩ hp hpc
    rw [hh]
    simp only [hpc, if_true]
    rw [hval ⟨p, hcl hpc⟩]
    exact mul_ne_zero (div_ne_zero h2 h1) (Complex.exp_ne_zero _)
  -- small discs about the zeros
  obtain ⟨O, hO, hOdisj⟩ := P.finite_toSet.t2_separation
  have hrad : ∀ x : U, (x : S) ∈ R → ∃ r > 0, closedBall (chartAt ℂ x x) r ⊆
      (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (Subtype.val ⁻¹' (R ∩ O x)) := fun x hx =>
    nhds_basis_closedBall.mem_iff.1 (inter_mem ((chartAt ℂ x).open_target.mem_nhds
      (mem_chart_target ℂ x)) (((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
        ).preimage_mem_nhds (((hR.inter (hO x).2).preimage continuous_subtype_val).mem_nhds
          (by rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]; exact ⟨hx, (hO x).1⟩))))
  choose! r hr0 hr using hrad
  set r' : S → ℝ := Function.extend Subtype.val r 1
  have hr' : ∀ x : U, r' x = r x := fun x => Subtype.val_injective.extend_apply _ _ _
  have hchart : ∀ (x : U) (w : ℂ), w ∈ (chartAt ℂ x).target →
      w ∈ (chartAt ℂ (x : S)).target ∧
        (chartAt ℂ (x : S)).symm w = ((chartAt ℂ x).symm w : S) := fun x w hw => by
    have hs : (((chartAt ℂ x).symm w : U) : S) ∈ (chartAt ℂ (x : S)).source := by
      have := (chartAt ℂ x).map_target hw
      rw [show chartAt ℂ x = (chartAt ℂ (x : S)).subtypeRestr ⟨x⟩ from rfl,
        OpenPartialHomeomorph.subtypeRestr_source] at this
      exact this
    have he : (chartAt ℂ (x : S)) ((chartAt ℂ x).symm w : S) = w := (chartAt ℂ x).right_inv hw
    exact ⟨he ▸ (chartAt ℂ (x : S)).map_source hs,
      (congrArg (chartAt ℂ (x : S)).symm he).symm.trans ((chartAt ℂ (x : S)).left_inv hs)⟩
  have hball : ∀ x : U, (x : S) ∈ R →
      closedBall (chartAt ℂ (x : S) x) (r' x) ⊆ (chartAt ℂ (x : S)).target ∧
      (chartAt ℂ (x : S)).symm '' closedBall (chartAt ℂ (x : S) x) (r' x) ⊆ O x := fun x hx => by
    rw [hr']
    refine ⟨fun w hw => (hchart x w (hr x hx hw).1).1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [(hchart x w (hr x hx hw).1).2]
    exact (hr x hx hw).2.2
  set n : S → ℤ := Function.extend Subtype.val
    (fun x => (if x ∈ Z' then sgn' x else 0) - if x ∈ Z then sgn x else 0) 0
  have hwind : ∀ q ∈ P,
      HasWinding (fun z => h ((chartAt ℂ q).symm (chartAt ℂ q q + r' q * z))) (n q) := by
    intro q hq
    obtain ⟨x, -, rfl, hx⟩ := hPR q hq
    rw [hr']
    have hnx : n (x : S) = (if x ∈ Z' then sgn' x else 0) - if x ∈ Z then sgn x else 0 :=
      Subtype.val_injective.extend_apply _ _ _
    set c := chartAt ℂ x
    have hsub : closedBall (c x) (r x) ⊆ c.target := (hr x hx).trans inter_subset_left
    have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, c x + r x * z ∈ closedBall (c x) (r x) := fun z hz => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hr0 x hx)]
      exact mul_le_of_le_one_right (hr0 x hx).le (mem_closedBall_zero_iff.1 hz)
    have honly : ∀ p : U, p ∈ Z ∨ p ∈ Z' → p ∈ c.symm '' closedBall (c x) (r x) → p = x := by
      rintro p hp ⟨w, hw, rfl⟩
      obtain ⟨hwR, hwO⟩ := (hr x hx hw).2
      by_contra hne
      exact Set.disjoint_left.1 (hOdisj (Finset.mem_map.2 ⟨_, Finset.mem_filter.2
        ⟨Finset.mem_union.2 hp, hwR⟩, rfl⟩) hq fun he => hne (Subtype.ext he)) (hO _).1 hwO
    have hw := hasWinding_quarticComponent hσ hzero hsgn (hr0 x hx) hsub
      fun p hp => honly p (Or.inl hp)
    have hw' := hasWinding_quarticComponent hτ hzero' hsgn' (hr0 x hx) hsub
      fun p hp => honly p (Or.inr hp)
    have hsphere : ∀ z : ℂ, ‖z‖ = 1 →
        σ (c.symm (c x + r x * z)) ≠ 0 ∧ c x + r x * z ∈ c.target := fun z hz => by
      have hb := hmem z (mem_closedBall_zero_iff.2 hz.le)
      refine ⟨fun h0 => ?_, hsub hb⟩
      have := congrArg c (honly _ (Or.inl ((hzero _).1 h0)) ⟨_, hb, rfl⟩)
      rw [c.right_inv (hsub hb), add_eq_left, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 (hr0 x hx).ne')] at this
      simp [this] at hz
    have hexp : HasWinding (fun z => Complex.exp (-L (c.symm (c x + r x * z) : S))) 0 := by
      refine hasWinding_zero_of_forall_ne_zero ?_ fun z _ => Complex.exp_ne_zero _
      exact ((L.continuous.comp continuous_subtype_val).neg.cexp).comp_continuousOn
        ((c.continuousOn_symm.mono hsub).comp (by fun_prop) hmem)
    set g : ℂ → ℂ := fun z => τ (c.symm (c x + r x * z)) / σ (c.symm (c x + r x * z))
    obtain ⟨m, hm⟩ := exists_hasWinding (g := g)
      (fun z hz => by
        have hz' := mem_sphere_zero_iff_norm.1 hz
        have hl : ContinuousAt (fun z : ℂ => c x + r x * z) z := by fun_prop
        have hl' : ContinuousAt (fun z : ℂ => c.symm (c x + r x * z)) z :=
          (c.continuousAt_symm (hsphere z hz').2).comp_of_eq hl rfl
        exact (ContinuousAt.comp_of_eq (continuousAt_section_div hσ hτ (hsphere z hz').1) hl'
          rfl).continuousWithinAt)
      (fun z hz => by
        refine div_ne_zero (fun h0 => ?_) (hsphere z hz).1
        have hb := hmem z (mem_closedBall_zero_iff.2 hz.le)
        have := congrArg c (honly _ (Or.inr ((hzero' _).1 h0)) ⟨_, hb, rfl⟩)
        rw [c.right_inv (hsub hb), add_eq_left, mul_eq_zero,
          or_iff_right (Complex.ofReal_ne_zero.2 (hr0 x hx).ne')] at this
        simp [this] at hz)
    have he := ((hw.mul hm).congr fun z hz => ?_).unique hw'
    · rw [show n (x : S) = m + 0 by rw [hnx]; split_ifs at he ⊢ <;> omega]
      refine (hm.mul hexp).congr fun z hz => ?_
      have hb := hmem z (mem_closedBall_zero_iff.2 hz.le)
      rw [show chartAt ℂ (x : S) x = c x from rfl, (hchart x _ (hsub hb)).2, hh]
      simp only [subset_closure (hr x hx hb).2.1, if_true, hval]
      rfl
    · simp only [g, IND.quarticComponent]
      rw [mul_assoc, mul_div_cancel₀ _ (hsphere z hz).1]
  have hsum := sum_winding_eq_zero hcont hnz (r := r') (n := n)
    (fun q hq => by
      obtain ⟨x, -, rfl, hx⟩ := hPR q hq
      exact ⟨hr' x ▸ hr0 x hx, (hball x hx).1⟩)
    (fun p hp q hq hpq => by
      obtain ⟨x, -, rfl, hx⟩ := hPR p hp
      obtain ⟨y, -, rfl, hy⟩ := hPR q hq
      exact (hOdisj hp hq hpq).mono (hball x hx).2 (hball y hy).2) hwind
  have hn : ∀ x : U, n (x : S) = (if x ∈ Z' then sgn' x else 0) - if x ∈ Z then sgn x else 0 :=
    fun x => Subtype.val_injective.extend_apply _ _ _
  rw [Finset.sum_map] at hsum
  simp only [Embedding.coeFn_mk, hn, Finset.sum_sub_distrib, Finset.sum_ite_mem] at hsum
  rw [sub_eq_zero] at hsum
  have hfil : ∀ A : Finset U, A ⊆ Z ∪ Z' → Pu ∩ A = A.filter fun q : U => (q : S) ∈ R := fun A hA => by
    ext q
    simp only [Pu, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hA h.1, h.2⟩, h.1⟩⟩
  rw [hfil _ Finset.subset_union_right, hfil _ Finset.subset_union_left] at hsum
  exact hsum.symm

end FarFloer.Sutured

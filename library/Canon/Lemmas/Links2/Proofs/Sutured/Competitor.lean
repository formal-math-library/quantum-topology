import Canon.Lemmas.Links2.Proofs.Sutured.LevelSurface
import Canon.Lemmas.Links2.Sutured.LocalSides
import Canon.Lemmas.Links2.Sutured.SignedLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece
import Canon.Published2.SuturedManifold.PositiveClass

/-!
# Competitors and surfaces in the class of `R₊`

A competitor of a piece, in the proofs, is the zero set of a function with the signs of the suture
function on the edge. In an official sutured manifold that is a copy of the piece the competitors
are exactly the surfaces in the class of `R₊` that are smooth, meet the edge in the sutures and have
no sphere components. One way, the function that is one where the values are positive and zero
elsewhere is the chain between the two surfaces. The other way, the parity of the coefficients of
any such chain prescribes the signs of a function with the surface as its zeros.

So the official surfaces are more general in three respects: they need only be locally flat, their
boundary can lie anywhere in the annuli, and they can have sphere components.

## Main results

* `Published2.Links.Sutured.isHomologousToRPlus`
* `Published2.Links.Sutured.exists_isCompetitor_iff`
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Published2.Links.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {P : Canon.Sutured.Piece N}
  {g : N → ℝ} {e : M → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The zero set of a competitor is a level surface. -/
theorem isLevelOn_of_isCompetitor (hg : P.IsCompetitor g) :
    IsLevelOn P.height g univ (g ⁻¹' {0}) where
  contMDiff := hg.contMDiff
  isClosed := isClosed_singleton.preimage hg.contMDiff.continuous
  isOpen := isOpen_univ
  mem_iff y _ := by simp
  regular y hy h := hg.regular y h hy
  transverse y hy h := hg.transverse y h hy

/-- **A competitor represents the class of `R₊`** in every official sutured manifold that is a copy
of the piece. -/
theorem isHomologousToRPlus (hc : γ.IsSideCopy o₀ P.height P.sign e) (hg : P.IsCompetitor g) :
    Published2.SuturedManifold.IsHomologousToRPlus γ (e ⁻¹' (g ⁻¹' {0})) := by
  classical
  have hZ := isLevelOn_of_isCompetitor hg
  have hcont : Continuous (g ∘ e) := hg.contMDiff.continuous.comp hc.contMDiff.continuous
  obtain ⟨δ, hδ, -, hp, hm⟩ := hc.exists_width
  have hedge : ∀ x ∈ γ.surfaceR, P.height (e x) = 0 := fun x hx =>
    (mem_boundary_iff hc x).1 (γ.boundary_eq.superset (Or.inl (Or.inl hx)))
  have hpos : ∀ x ∈ γ.rPlus, 0 < g (e x) := fun x hx =>
    (hg.pos_iff _ (hedge x (Or.inl hx))).2 (hδ.1.trans_le (hp x hx))
  have hneg : ∀ x ∈ γ.rMinus, g (e x) < 0 := fun x hx => by
    have hs : P.sign (e x) < 0 := (hm x hx).trans_lt (neg_neg_of_pos hδ.1)
    have h0 := hedge x (Or.inr hx)
    exact lt_of_le_of_ne (not_lt.1 fun h => hs.not_gt ((hg.pos_iff _ h0).1 h))
      fun h => hs.ne ((hg.zero_iff _ h0).1 h)
  refine ⟨hZ.isProperSubmanifold hc P.isCompactSide, disjoint_left.2 fun x hx hR => ?_,
    fun x => if 0 < g (e x) then 1 else 0, fun x hx => ?_, fun x hx => if_pos (hpos x hx),
    fun x hx => if_neg (hneg x hx).not_gt, fun x hx => ⟨0, ?_, ?_, ?_⟩⟩
  · exact hR.elim (fun h => (hpos x h).ne' hx) fun h => (hneg x h).ne hx
  · obtain h | h := lt_or_gt_of_ne (show g (e x) ≠ 0 from hx)
    · filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h]
        with y (hy : g (e y) < 0)
      rw [if_neg hy.not_gt, if_neg h.not_gt]
    · filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt h]
        with y (hy : 0 < g (e y))
      rw [if_pos hy, if_pos h]
  · exact Eventually.of_forall fun y => by by_cases h : 0 < g (e y) <;> simp [h]
  · exact (hZ.frequently_sign hc P.isCompactSide hx).2.mono fun y hy => if_neg hy.not_gt
  · exact (hZ.frequently_sign hc P.isCompactSide hx).1.mono fun y hy => if_pos hy

/-- Near each of its points the set `Z` consists, in the side `0 ≤ h`, of the zeros of a smooth
function that are regular, also along the edge. -/
def IsLocallyLevel (h : N → ℝ) (Z : Set N) : Prop :=
  ∀ x ∈ Z, ∃ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ᶠ y in 𝓝 x, 0 ≤ h y →
    (y ∈ Z ↔ f y = 0) ∧ (f y = 0 → IsRegularAlong (𝓡 3) h f y)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The zeros of a competitor are regular along the edge. -/
theorem isRegularAlong_of_isCompetitor (hg : P.IsCompetitor g) {y : N} (hy : 0 ≤ P.height y)
    (h0 : g y = 0) : IsRegularAlong (𝓡 3) P.height g y := by
  by_cases hb : P.height y = 0
  · obtain ⟨v, hv, hgv⟩ := (surjective_mfderiv_pair_iff
      ((P.isCompactSide.contMDiff y).mdifferentiableAt (by simp))
      ((hg.contMDiff y).mdifferentiableAt (by simp)) (P.isCompactSide.regular y hb)).1
      (hg.transverse y hb h0)
    exact ⟨v, fun _ => hv, hgv⟩
  · obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y v ≠ 0 := by
      by_contra! h
      exact hg.regular y hy h0 (ContinuousLinearMap.ext h)
    exact ⟨v, fun h => absurd h hb, hv⟩

/-- A property of the points of the copy near `x` is one of the points of the side near `e x`. -/
theorem eventually_side_iff (hc : γ.IsSideCopy o₀ P.height P.sign e) {x : M} {p : N → Prop} :
    (∀ᶠ y in 𝓝 (e x), 0 ≤ P.height y → p y) ↔ ∀ᶠ q in 𝓝 x, p (e q) := by
  rw [hc.isEmbedding.nhds_eq_comap, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun y => ⟨?_, fun h hy => ?_⟩)
  · rintro h q rfl
    exact h (hc.range_eq.subset (mem_range_self q))
  · obtain ⟨q, rfl⟩ := hc.range_eq.superset hy
    exact h q rfl

/-- A function that is positive at points of the side near a zero is so, in the copy, off a surface
that consists of its zeros. -/
theorem frequently_of_side (hc : γ.IsSideCopy o₀ P.height P.sign e) {x : M} {S : Set M} {f : N → ℝ}
    (hf : ∃ᶠ y in 𝓝 (e x), 0 ≤ P.height y ∧ 0 < f y) (hS : ∀ᶠ q in 𝓝 x, q ∈ S → f (e q) = 0) :
    ∃ᶠ q in 𝓝[Sᶜ] x, 0 < f (e q) := by
  intro hev
  refine hf (((eventually_side_iff hc (p := fun y => ¬ 0 < f y)).2 ?_).mono
    fun y hy h => hy h.1 h.2)
  filter_upwards [hS, eventually_nhdsWithin_iff.1 hev] with q hq hq' h
  exact hq' (fun hqS => h.ne' (hq hqS)) h

/-- A labelling of the copy that is one on `R₊`, zero on `R₋` and locally constant off a surface
that meets the edge in the sutures has, on the edge, the value that belongs to the sign. -/
theorem label_eq_of_edge (hc : γ.IsSideCopy o₀ P.height P.sign e) {S : Set M} {n : M → ℤ}
    (hn : ∀ x ∉ S, ∀ᶠ y in 𝓝 x, n y = n x) (hp : ∀ x ∈ γ.rPlus, n x = 1)
    (hm : ∀ x ∈ γ.rMinus, n x = 0) (hS : ∀ x ∈ S, P.height (e x) = 0 → P.sign (e x) = 0) {x : M}
    (hx : P.height (e x) = 0) :
    (0 < P.sign (e x) → n x = 1) ∧ (P.sign (e x) < 0 → n x = 0) := by
  obtain ⟨δ, hδ, hcol, hδp, hδm⟩ := hc.exists_width
  obtain ((h | h) | h) | h := γ.boundary_eq.subset ((mem_boundary_iff hc x).2 hx)
  · exact ⟨fun _ => hp x h, fun h' => absurd h' (hδ.1.trans_le (hδp x h)).not_gt⟩
  · exact ⟨fun h' => absurd h' ((hδm x h).trans_lt (neg_neg_of_pos hδ.1)).not_gt, fun _ => hm x h⟩
  · exact absurd h (by simp [hc.tori_eq])
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
    have hconst : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 → (∀ s ∈ Icc a b, s ≠ 0) → ∀ s ∈ Icc a b,
        ∀ s' ∈ Icc a b, n (γ.collar i (z, s)) = n (γ.collar i (z, s')) := by
      intro a b ha hb h0 s hs s' hs'
      refine isPreconnected_Icc.constant (f := fun s => n (γ.collar i (z, s)))
        (fun r hr => ?_) hs hs'
      have hr' : γ.collar i (z, r) ∉ S := fun hrS => by
        have h1 := hS _ hrS ((mem_boundary_iff hc _).1 (γ.collar_subset i (mem_range_self _)))
        rw [hcol i z r ⟨ha.trans hr.1, hr.2.trans hb⟩] at h1
        exact (mul_ne_zero hδ.1.ne' (h0 r hr)) h1
      have h1 : ContinuousAt n (γ.collar i (z, r)) :=
        continuousAt_const.congr ((hn _ hr').mono fun _ h => h.symm)
      exact (ContinuousAt.comp (f := fun s => γ.collar i (z, s)) h1
        ((γ.collar i).contMDiff.continuous.comp (Continuous.prodMk_right z)).continuousAt
        ).continuousWithinAt
    rw [hcol i z t ⟨ht.1.le, ht.2.le⟩]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have ht0 : 0 < t := (pos_iff_pos_of_mul_pos h).1 hδ.1
      refine (hconst (a := t) (b := 1) ht.1.le le_rfl (fun s hs => (ht0.trans_le hs.1).ne') t
        ⟨le_rfl, ht.2.le⟩ 1 ⟨ht.2.le, le_rfl⟩).trans (hp _ ((γ.mem_rPlus_iff i _).2 le_rfl))
    · have ht0 : t < 0 := by
        by_contra! h0
        exact (mul_nonneg hδ.1.le h0).not_gt h
      refine (hconst (a := -1) (b := t) le_rfl ht.2.le (fun s hs => (hs.2.trans_lt ht0).ne) t
        ⟨ht.1.le, le_rfl⟩ (-1) ⟨le_rfl, ht.1.le⟩).trans (hm _ ((γ.mem_rMinus_iff i _).2 le_rfl))

/-- **The competitors are the smooth surfaces without spheres in the class of `R₊` whose boundary
is the sutures.** -/
theorem exists_isCompetitor_iff [T2Space N] (hc : γ.IsSideCopy o₀ P.height P.sign e) {Z : Set N}
    (hZ : Z ⊆ P.side) :
    (∃ g, P.IsCompetitor g ∧ P.side ∩ g ⁻¹' {0} = Z) ↔
      Published2.SuturedManifold.IsHomologousToRPlus γ (e ⁻¹' Z) ∧ IsLocallyLevel P.height Z ∧
        P.edge ∩ Z = P.sutures ∧ ∀ x ∈ Z, IsEmpty (connectedComponentIn Z x ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hhd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height y := fun y =>
    (P.isCompactSide.contMDiff y).mdifferentiableAt (by simp)
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨?_, fun x hx => ⟨g, hg.contMDiff, Eventually.of_forall fun y hy =>
      ⟨⟨fun h => h.2, fun h => ⟨hy, h⟩⟩, isRegularAlong_of_isCompetitor hg hy⟩⟩, ?_, hg.not_sphere⟩
    · convert isHomologousToRPlus hc hg using 1
      exact ext fun x => ⟨fun h => h.2, fun h => ⟨hc.range_eq.subset (mem_range_self x), h⟩⟩
    · ext y
      refine ⟨fun h => ⟨h.1, (hg.zero_iff y h.1).1 h.2.2⟩, fun h => ⟨h.1, ?_, ?_⟩⟩
      · exact (show P.height y = 0 from h.1).ge
      · exact (hg.zero_iff y h.1).2 h.2
  · rintro ⟨⟨hS, -, n, hn, hnp, hnm, hjump⟩, hloc, hedge, hsphere⟩
    classical
    let τ : M → ℝ := fun x => if Even (n x) then -1 else 1
    have hpos : ∀ x, ¬ Even (n x) → 0 < τ x := fun x h => zero_lt_one.trans_eq (if_neg h).symm
    have hneg : ∀ x, Even (n x) → τ x < 0 := fun x h => (if_pos h).trans_lt (by norm_num)
    have hτ : ∀ x ∉ e ⁻¹' Z, τ x ≠ 0 ∧ ∀ᶠ q in 𝓝 x, τ q = τ x := fun x hx =>
      ⟨(em (Even (n x))).elim (fun h => (hneg x h).ne) fun h => (hpos x h).ne',
        (hn x hx).mono fun q hq => by simp only [τ, hq]⟩
    let σ : N → ℝ := Function.extend e τ 0
    have hσ : ∀ x, σ (e x) = τ x := hc.isEmbedding.injective.extend_apply τ 0
    obtain ⟨g, hg, hgy⟩ := exists_signed (I := 𝓡 3) P.isCompactSide.contMDiff
        P.isCompactSide.regular P.isCompactSide.isCompact (Z := Z) (σ := σ) fun y hy => by
      obtain ⟨x, rfl⟩ := hc.range_eq.superset hy
      by_cases hx : e x ∈ Z
      · obtain ⟨f, hf, hfx⟩ := hloc _ hx
        have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e x) := (hf _).mdifferentiableAt (by simp)
        have hfx0 := hfx.self_of_nhds hy
        have h0 := hfx0.1.1 hx
        have hfS := (eventually_side_iff hc).1 hfx
        have hreg := P.isCompactSide.regular (e x)
        have hjump' : (∃ᶠ q in 𝓝[(e ⁻¹' Z)ᶜ] x, 0 < τ q) ∧ ∃ᶠ q in 𝓝[(e ⁻¹' Z)ᶜ] x, τ q < 0 := by
          obtain ⟨k, -, hk, hk'⟩ := hjump x hx
          by_cases hev : Even k
          · exact ⟨hk'.mono fun q hq => hpos q (by rw [hq, Int.even_add_one]; exact not_not.2 hev),
              hk.mono fun q hq => hneg q (hq ▸ hev)⟩
          · exact ⟨hk.mono fun q hq => hpos q (hq ▸ hev),
              hk'.mono fun q hq => hneg q (by rw [hq, Int.even_add_one]; exact hev)⟩
        have hp := frequently_of_side hc (S := e ⁻¹' Z)
          ((hfx0.2 h0).frequently_pos hfd (hhd _) hreg hy h0) (hfS.mono fun q hq => hq.1.1)
        have hm := frequently_of_side hc (S := e ⁻¹' Z)
          (((hfx0.2 h0).const_mul hfd (neg_ne_zero.2 one_ne_zero)).frequently_pos
            (hfd.const_smul (-1)) (hhd _) hreg hy (by simp [h0]))
          (hfS.mono fun q hq hqS => by simp [hq.1.1 hqS])
        obtain ⟨ε, hε⟩ := exists_sign_eq (m := 2) hS hx hτ
          (hf.continuous.comp hc.contMDiff.continuous) (hfS.mono fun q hq => hq.1.2) hjump'.1
          hjump'.2 hp (hm.mono fun q hq => by simpa using hq)
        have hε0 : ε ≠ 0 := by
          rintro rfl
          obtain ⟨q, -, hqS, hq⟩ := (hp.and_eventually
            (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds hε))).exists
          simpa using hq hqS
        have hεf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ε * f y :=
          (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := ε)).smul hf
        refine ⟨fun y => ε * f y, hεf, (eventually_side_iff hc).2 ?_⟩
        filter_upwards [hε, hfS] with q hq hqf
        refine ⟨fun h => by rw [hσ]; exact hq h, fun h => ⟨by rw [hqf.1.1 h, mul_zero], ?_⟩⟩
        exact (hqf.2 (hqf.1.1 h)).const_mul ((hf _).mdifferentiableAt (by simp)) hε0
      · refine ⟨fun _ => τ x, contMDiff_const, (eventually_side_iff hc).2 ?_⟩
        filter_upwards [(hτ x hx).2, hS.2.1.isOpen_compl.mem_nhds hx] with q hq hqS
        refine ⟨fun _ => ?_, fun h => absurd h hqS⟩
        rw [hσ, hq]
        exact mul_self_pos.2 (hτ x hx).1
    have hgd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y := fun y =>
      (hg y).mdifferentiableAt (by simp)
    have hzero : ∀ y, 0 ≤ P.height y → (g y = 0 ↔ y ∈ Z) := fun y hy =>
      ⟨fun h => by_contra fun hyZ => ((hgy y hy).1 hyZ).ne' (by rw [h, mul_zero]),
        fun h => ((hgy y hy).2 h).1⟩
    have hside : P.side ∩ g ⁻¹' {0} = Z :=
      ext fun y => ⟨fun h => (hzero y h.1).1 h.2, fun h => ⟨hZ h, (hzero y (hZ h)).2 h⟩⟩
    have hsut : ∀ y, P.height y = 0 → (y ∈ Z ↔ P.sign y = 0) := fun y hy =>
      ⟨fun h => (hedge.subset ⟨hy, h⟩).2, fun h => (hedge.superset ⟨hy, h⟩).2⟩
    refine ⟨g, ⟨hg, fun y hy h h' => ?_, fun y hy h => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩,
      hside⟩
    · obtain ⟨v, -, hv⟩ := ((hgy y hy).2 ((hzero y hy).1 h)).2
      exact hv (by rw [h']; rfl)
    · obtain ⟨v, hv, hgv⟩ := ((hgy y hy.ge).2 ((hzero y hy.ge).1 h)).2
      exact (surjective_mfderiv_pair_iff (hhd y) (hgd y) (P.isCompactSide.regular y hy)).2
        ⟨v, hv hy, hgv⟩
    · rw [hzero y hy.ge, hsut y hy]
    · obtain ⟨x, rfl⟩ := hc.range_eq.superset hy.ge
      obtain ⟨h1, h2⟩ := label_eq_of_edge hc hn hnp hnm (fun q hq hq0 => (hsut _ hq0).1 hq) hy
      obtain h | h | h := lt_trichotomy (P.sign (e x)) 0
      · have h3 := (hgy _ hy.ge).1 fun hZx => h.ne ((hsut _ hy).1 hZx)
        rw [hσ] at h3
        have h4 : τ x < 0 := hneg x (by simp [h2 h])
        exact iff_of_false (fun h5 => (mul_neg_of_neg_of_pos h4 h5).not_gt h3) h.not_gt
      · exact iff_of_false (((hzero _ hy.ge).2 ((hsut _ hy).2 h)).not_gt) h.not_gt
      · have h3 := (hgy _ hy.ge).1 fun hZx => h.ne' ((hsut _ hy).1 hZx)
        rw [hσ] at h3
        exact iff_of_true ((pos_iff_pos_of_mul_pos h3).1 (hpos x (by simp [h1 h]))) h
    · rwa [hside]

end Published2.Links.Sutured

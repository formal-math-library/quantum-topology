import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CurveFlat
import Canon.Lemmas.Surface.CrossOnce
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Complements of curves that have a dual curve

On a space with charts in the plane a simple closed curve has two sides near each of its points.
If a second curve crosses it once, missing a closed set `K` with connected complement, the second
curve joins the two sides outside both, so the union of `K` and the first curve does not separate
either.

## Main results

* `FurtherProofs.DInvariant.Surface.isPreconnected_compl_union_of_crossOnce`: the criterion.
* `FurtherProofs.DInvariant.Surface.isPreconnected_compl_of_crossOnce`: a curve with a dual curve
  does not separate. -/

open Topology Set

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- Near each point of a simple closed curve, inside a given neighbourhood, the complement of the
curve consists of two preconnected sides, and the curve lies in the closure of each. -/
theorem exists_two_sides (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source)
    {a : Set S} (ha : IsSimpleClosedCurve a) {c : S} (hc : c ∈ a) {V : Set S} (hV : V ∈ 𝓝 c) :
    ∃ U P N : Set S, IsOpen U ∧ c ∈ U ∧ U ⊆ V ∧ IsPreconnected P ∧ IsPreconnected N ∧
      U \ a = P ∪ N ∧ U ∩ a ⊆ closure P ∩ closure N := by
  obtain ⟨e, hce, he0, himg⟩ := ha.planarAt hS hc
  have hV' : e.symm ⁻¹' V ∈ 𝓝 (e c) :=
    (e.continuousAt_symm (e.map_source hce)).preimage_mem_nhds (by rwa [e.left_inv hce])
  have hb := Filter.inter_mem hV' (e.open_target.mem_nhds (e.map_source hce))
  rw [he0] at hb
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hb
  have htar : Metric.ball (0 : ℂ) ε ⊆ e.target := fun z hz => (hball hz).2
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) ε, e.symm z ∈ a ↔ z.im = 0 := by
    intro z hz
    constructor
    · intro h
      have : z ∈ e '' (a ∩ e.source) :=
        ⟨_, ⟨h, e.map_target (htar hz)⟩, e.right_inv (htar hz)⟩
      rw [himg] at this
      exact this.1
    · intro h
      have : z ∈ e '' (a ∩ e.source) := by
        rw [himg]
        exact ⟨h, htar hz⟩
      obtain ⟨x, ⟨hxa, hxs⟩, rfl⟩ := this
      rwa [e.left_inv hxs]
  refine ⟨e.symm '' Metric.ball 0 ε, e.symm '' (Metric.ball 0 ε ∩ {z | 0 < z.im}),
    e.symm '' (Metric.ball 0 ε ∩ {z | z.im < 0}),
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball htar,
    ⟨0, Metric.mem_ball_self hε, by rw [← he0, e.left_inv hce]⟩,
    image_subset_iff.2 fun z hz => (hball hz).1, ?_, ?_, ?_, ?_⟩
  · exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      (e.continuousOn_symm.mono fun z hz => htar hz.1)
  · exact ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected.image _
      (e.continuousOn_symm.mono fun z hz => htar hz.1)
  · ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
      · exact absurd ((hmem z hz).2 h) hx
      · exact Or.inl ⟨z, ⟨hz, h⟩, rfl⟩
    · rintro (⟨z, ⟨hz, h⟩, rfl⟩ | ⟨z, ⟨hz, h⟩, rfl⟩)
      · exact ⟨⟨z, hz, rfl⟩, fun hx => (ne_of_gt (show 0 < z.im from h)) ((hmem z hz).1 hx)⟩
      · exact ⟨⟨z, hz, rfl⟩, fun hx => (ne_of_lt (show z.im < 0 from h)) ((hmem z hz).1 hx)⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hxa⟩
    have him := (hmem z hz).1 hxa
    have hzc : ∀ σ : ℝ, σ ≠ 0 →
        z ∈ closure (Metric.ball (0 : ℂ) ε ∩ {w | 0 < σ * w.im}) := by
      intro σ hσ
      refine Metric.isOpen_ball.inter_closure ⟨hz, ?_⟩
      have hct : Continuous fun t : ℝ => z + ((t * σ : ℝ) : ℂ) * Complex.I := by fun_prop
      have h0 : z ∈ (fun t : ℝ => z + ((t * σ : ℝ) : ℂ) * Complex.I) '' closure (Ioi 0) :=
        ⟨0, by rw [closure_Ioi]; exact self_mem_Ici, by simp⟩
      refine closure_mono ?_ (image_closure_subset_closure_image hct h0)
      rintro _ ⟨t, ht, rfl⟩
      show 0 < σ * (z + ((t * σ : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, him, mul_one, zero_add, mul_zero, add_zero]
      rw [show σ * (t * σ) = t * σ ^ 2 by ring]
      exact mul_pos ht (by positivity)
    have hcl : ∀ s : Set ℂ, s ⊆ Metric.ball 0 ε → z ∈ closure s →
        e.symm z ∈ closure (e.symm '' s) := fun s hs h =>
      ((e.continuousAt_symm (htar hz)).continuousWithinAt).mem_closure_image h
    refine ⟨hcl _ inter_subset_left ?_, hcl _ inter_subset_left ?_⟩
    · simpa using hzc 1 one_ne_zero
    · simpa using hzc (-1) (by norm_num)

/-- If a curve crossing `a` once misses a closed set `K` with preconnected complement, disjoint
from `a`, then `K ∪ a` has preconnected complement. -/
theorem isPreconnected_compl_union_of_crossOnce
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) {K a d : Set S}
    (hK : IsClosed K) (hKc : IsPreconnected Kᶜ) (ha : IsSimpleClosedCurve a)
    (hd : IsSimpleClosedCurve d) (hKa : Disjoint K a) (hdK : Disjoint d K) (h : CrossOnce a d) :
    IsPreconnected (K ∪ a)ᶜ := by
  have hac : IsClosed a := by
    obtain ⟨γ, hγ, rfl⟩ := ha
    exact (isCompact_range hγ.continuous).isClosed
  have hCo : IsOpen (K ∪ a)ᶜ := (hK.union hac).isOpen_compl
  intro A₀ A₀' hA₀ hA₀' hsub hnA hnA'
  by_contra hcon
  set A := A₀ ∩ (K ∪ a)ᶜ with hAdef
  set A' := A₀' ∩ (K ∪ a)ᶜ with hA'def
  have hA : IsOpen A := hA₀.inter hCo
  have hA' : IsOpen A' := hA₀'.inter hCo
  have hdisj : Disjoint A A' :=
    disjoint_left.2 fun x hx hx' => hcon ⟨x, hx.2, hx.1, hx'.1⟩
  have hcov : (K ∪ a)ᶜ ⊆ A ∪ A' := fun x hx => (hsub hx).imp (⟨·, hx⟩) (⟨·, hx⟩)
  have hside : ∀ P : Set S, IsPreconnected P → P ⊆ (K ∪ a)ᶜ → P ⊆ A ∨ P ⊆ A' :=
    fun P hP hPC => hP.subset_or_subset hA hA' hdisj (hPC.trans hcov)
  set G : Set (Set S) := {U | IsOpen U ∧ U ⊆ Kᶜ ∧ (U \ a ⊆ A ∨ U \ a ⊆ A')} with hG
  have hGo : IsOpen (⋃₀ G) := isOpen_sUnion fun U hU => hU.1
  set B : Set (Set S) := {U | IsOpen U ∧ U ∩ a ∩ ⋃₀ G = ∅} with hB
  have hBo : IsOpen (⋃₀ B) := isOpen_sUnion fun U hU => hU.1
  -- every point of the curve is good or has only bad points near it
  have hcover : a ⊆ ⋃₀ G ∪ ⋃₀ B := by
    intro c hc
    by_cases hcG : c ∈ ⋃₀ G
    · exact Or.inl hcG
    obtain ⟨U, P, N, hU, hcU, hUK, hP, hN, hPN, hcl⟩ := exists_two_sides hS ha hc
      (hK.isOpen_compl.mem_nhds (disjoint_right.1 hKa hc))
    have hsubC : U \ a ⊆ (K ∪ a)ᶜ := fun x hx hxC => hxC.elim (hUK hx.1) hx.2
    refine Or.inr ⟨U, ⟨hU, eq_empty_iff_forall_notMem.2 ?_⟩, hcU⟩
    rintro x ⟨⟨hxU, hxa⟩, V, ⟨hV, -, hVs⟩, hxV⟩
    obtain ⟨p, hpV, hpP⟩ := mem_closure_iff.1 (hcl ⟨hxU, hxa⟩).1 V hV hxV
    obtain ⟨q, hqV, hqN⟩ := mem_closure_iff.1 (hcl ⟨hxU, hxa⟩).2 V hV hxV
    have hpa : p ∈ U \ a := hPN ▸ Or.inl hpP
    have hqa : q ∈ U \ a := hPN ▸ Or.inr hqN
    refine hcG ⟨U, ⟨hU, hUK, ?_⟩, hcU⟩
    rw [hPN]
    rcases hside P hP (fun y hy => hsubC (hPN ▸ Or.inl hy)) with hPA | hPA <;>
      rcases hside N hN (fun y hy => hsubC (hPN ▸ Or.inr hy)) with hNA | hNA
    · exact Or.inl (union_subset hPA hNA)
    · rcases hVs with hVA | hVA
      · exact absurd (hNA hqN) (disjoint_left.1 hdisj (hVA ⟨hqV, hqa.2⟩))
      · exact absurd (hVA ⟨hpV, hpa.2⟩) (disjoint_left.1 hdisj (hPA hpP))
    · rcases hVs with hVA | hVA
      · exact absurd (hPA hpP) (disjoint_left.1 hdisj (hVA ⟨hpV, hpa.2⟩))
      · exact absurd (hVA ⟨hqV, hqa.2⟩) (disjoint_left.1 hdisj (hNA hqN))
    · exact Or.inr (union_subset hPA hNA)
  -- the crossing point is good, the second curve joining its two sides
  obtain ⟨φ, hφ, had, hφa, hφd, hφK⟩ :=
    h.exists_chart_subset hK.isOpen_compl fun x hx => disjoint_left.1 hdK hx.2
  have hmemA : ∀ p, φ p ∈ a ↔ p.2 = 0 := fun p => Set.ext_iff.1 hφa p
  have hjoin : ∃ U ∈ G, φ (0, 0) ∈ U := by
    obtain ⟨γ, hγ, hγd⟩ := hd
    obtain ⟨w, hw⟩ : φ (0, 0) ∈ range γ :=
      hγd ▸ (had ▸ mem_singleton _ : φ (0, 0) ∈ a ∩ d).2
    have hJ : IsPreconnected (γ '' {w}ᶜ) :=
      (Circle.isPathConnected_compl_singleton w).isConnected.isPreconnected.image _
        hγ.continuous.continuousOn
    have hJC : γ '' {w}ᶜ ⊆ (K ∪ a)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ (hzK | hza)
      · exact disjoint_left.1 hdK (hγd ▸ mem_range_self z) hzK
      · have : γ z ∈ a ∩ d := ⟨hza, hγd ▸ mem_range_self z⟩
        rw [had, mem_singleton_iff, ← hw] at this
        exact hz (hγ.injective this)
    have hpt : ∀ t : ℝ, t ≠ 0 → φ (0, t) ∈ γ '' {w}ᶜ := by
      intro t ht
      obtain ⟨z, hz⟩ : φ (0, t) ∈ range γ := hγd ▸ (Set.ext_iff.1 hφd (0, t)).2 rfl
      refine ⟨z, fun e => ht ?_, hz⟩
      rw [mem_singleton_iff.1 e, hw] at hz
      exact (congrArg Prod.snd (hφ.injective hz)).symm
    refine ⟨range φ, ⟨hφ.isOpen_range, hφK, ?_⟩, mem_range_self _⟩
    have hhalf : ∀ s : Set ℝ, Convex ℝ s → (∀ t ∈ s, t ≠ 0) →
        IsPreconnected (φ '' (univ ×ˢ s)) ∧ φ '' (univ ×ˢ s) ⊆ (K ∪ a)ᶜ := fun s hs hs0 =>
      ⟨(convex_univ.prod hs).isPreconnected.image _ hφ.continuous.continuousOn, by
        rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ (hk | ha')
        exacts [hφK (mem_range_self _) hk, hs0 t ht ((hmemA _).1 ha')]⟩
    obtain ⟨hup, hupC⟩ := hhalf (Ioi 0) (convex_Ioi 0) fun t ht => ne_of_gt ht
    obtain ⟨hdn, hdnC⟩ := hhalf (Iio 0) (convex_Iio 0) fun t ht => ne_of_lt ht
    have hall : range φ \ a ⊆ φ '' (univ ×ˢ Ioi 0) ∪ φ '' (univ ×ˢ Iio 0) ∪ γ '' {w}ᶜ := by
      rintro _ ⟨⟨⟨x, t⟩, rfl⟩, hx⟩
      rcases lt_trichotomy t 0 with ht | ht | ht
      · exact Or.inl (Or.inr ⟨(x, t), ⟨mem_univ _, mem_Iio.2 ht⟩, rfl⟩)
      · exact absurd ((hmemA _).2 ht) hx
      · exact Or.inl (Or.inl ⟨(x, t), ⟨mem_univ _, mem_Ioi.2 ht⟩, rfl⟩)
    have hconn : IsPreconnected (φ '' (univ ×ˢ Ioi 0) ∪ γ '' {w}ᶜ ∪ φ '' (univ ×ˢ Iio 0)) :=
      IsPreconnected.union (φ (0, -1)) (Or.inr (hpt (-1) (by norm_num)))
        (show φ (0, -1) ∈ φ '' (univ ×ˢ Iio 0) from
          mem_image_of_mem φ ⟨mem_univ _, mem_Iio.2 neg_one_lt_zero⟩)
        (IsPreconnected.union (φ (0, 1))
          (show φ (0, 1) ∈ φ '' (univ ×ˢ Ioi 0) from
            mem_image_of_mem φ ⟨mem_univ _, mem_Ioi.2 one_pos⟩)
          (hpt 1 one_ne_zero) hup hJ) hdn
    refine (hside _ hconn (union_subset (union_subset hupC hJC) hdnC)).imp ?_ ?_ <;>
      exact fun hA x hx => hA (by rcases hall hx with (h | h) | h <;> simp [h])
  -- so all points of the curve are good
  have haG : a ⊆ ⋃₀ G := by
    obtain ⟨γ, hγ, hγa⟩ := ha
    have hapre : IsPreconnected a := hγa ▸ isPreconnected_range hγ.continuous
    intro x hx
    rcases hcover hx with hxG | hxB
    · exact hxG
    obtain ⟨U, hUG, hxU⟩ := hjoin
    obtain ⟨y, hya, hyG, V, hVB, hyV⟩ := hapre _ _ hGo hBo hcover
      ⟨φ (0, 0), (had ▸ mem_singleton _ : φ (0, 0) ∈ a ∩ d).1, U, hUG, hxU⟩ ⟨x, hx, hxB⟩
    exact absurd (show y ∈ V ∩ a ∩ ⋃₀ G from ⟨⟨hyV, hya⟩, hyG⟩) (hVB.2 ▸ notMem_empty y)
  -- the two parts extend to the complement of `K`
  set E := fun A : Set S => A ∪ ⋃₀ {U | IsOpen U ∧ U ⊆ Kᶜ ∧ U \ a ⊆ A} with hE
  have hEo : ∀ {A : Set S}, IsOpen A → IsOpen (E A) :=
    fun hA => hA.union (isOpen_sUnion fun U hU => hU.1)
  have hEsub : Kᶜ ⊆ E A ∪ E A' := by
    intro x hx
    by_cases hxa : x ∈ a
    · obtain ⟨U, ⟨hU, hUK, hUs⟩, hxU⟩ := haG hxa
      exact hUs.imp (fun h => Or.inr ⟨U, ⟨hU, hUK, h⟩, hxU⟩)
        fun h => Or.inr ⟨U, ⟨hU, hUK, h⟩, hxU⟩
    · exact (hcov fun hC => hC.elim hx hxa).imp Or.inl Or.inl
  obtain ⟨x₀, hx₀, hx₀A⟩ := hnA
  obtain ⟨x₁, hx₁, hx₁A⟩ := hnA'
  obtain ⟨x, hxK, hx, hx'⟩ := hKc _ _ (hEo hA) (hEo hA') hEsub
    ⟨x₀, fun hk => hx₀ (Or.inl hk), Or.inl ⟨hx₀A, hx₀⟩⟩
    ⟨x₁, fun hk => hx₁ (Or.inl hk), Or.inl ⟨hx₁A, hx₁⟩⟩
  have hA_a : ∀ y ∈ A, y ∉ a := fun y hy h => hy.2 (Or.inr h)
  have hA'_a : ∀ y ∈ A', y ∉ a := fun y hy h => hy.2 (Or.inr h)
  rcases hx with hxA | ⟨U, ⟨hU, -, hUA⟩, hxU⟩
  · rcases hx' with hxA' | ⟨U', ⟨-, -, hUA'⟩, hxU'⟩
    · exact disjoint_left.1 hdisj hxA hxA'
    · exact disjoint_left.1 hdisj hxA (hUA' ⟨hxU', hA_a x hxA⟩)
  · rcases hx' with hxA' | ⟨U', ⟨hU', hU'K, hUA'⟩, hxU'⟩
    · exact disjoint_left.1 hdisj (hUA ⟨hxU, hA'_a x hxA'⟩) hxA'
    · by_cases hxa : x ∈ a
      · obtain ⟨W, P, N, -, hxW, -, -, -, hPN, hcl⟩ := exists_two_sides hS ha hxa
          ((hU.inter hU').mem_nhds ⟨hxU, hxU'⟩)
        obtain ⟨p, hpU, hpP⟩ :=
          mem_closure_iff.1 (hcl ⟨hxW, hxa⟩).1 _ (hU.inter hU') ⟨hxU, hxU'⟩
        have hp : p ∈ W \ a := hPN ▸ Or.inl hpP
        exact disjoint_left.1 hdisj (hUA ⟨hpU.1, hp.2⟩) (hUA' ⟨hpU.2, hp.2⟩)
      · exact disjoint_left.1 hdisj (hUA ⟨hxU, hxa⟩) (hUA' ⟨hxU', hxa⟩)

/-- A simple closed curve that another one crosses once does not separate. -/
theorem isPreconnected_compl_of_crossOnce [PreconnectedSpace S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) {a d : Set S}
    (ha : IsSimpleClosedCurve a) (hd : IsSimpleClosedCurve d) (h : CrossOnce a d) :
    IsPreconnected aᶜ := by
  simpa using isPreconnected_compl_union_of_crossOnce hS isClosed_empty
    (by simpa using (isPreconnected_univ : IsPreconnected (univ : Set S))) ha hd
    (empty_disjoint a) (disjoint_empty d) h

end FurtherProofs.DInvariant.Surface

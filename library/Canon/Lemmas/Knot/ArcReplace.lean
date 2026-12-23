/-
Replacing an arc of a link inside a convex region.
-/
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.Framed

/-!
# Replacing an arc of a link inside a convex region

Two links in a real normed space that differ only along one arc are isotopic, provided the two
arcs lie in a convex set that the rest of the link avoids and some continuous linear functional
increases strictly along both arcs.  The isotopy is the straight-line one: the functional keeps
increasing along every convex combination of the two arcs, so each combination is an embedded
arc, and convexity keeps it away from the rest of the link.

This is the principle behind the removal of a kink from a link (the first Reidemeister move in
space): a kink along which the height increases is replaced by an arc with increasing height.

## Main results

* `Knot.Link.isOpen_setOf_forall_int_notMem_Icc`: the parameters none of whose translates by
  multiples of the period lie in a given compact interval form an open set.
* `Knot.Link.isotopic_of_arc`: the replacement of an arc, as described above.
* `Knot.FramedLink.exists_isotopic_of_arc`: the replacement of an arc of a framed link, when
  the field is in the kernel of the functional wherever the two arcs have different velocities.
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The set of real numbers none of whose translates by an integer multiple of `2π` lies in the
interval `[a, b]` is open. -/
theorem isOpen_setOf_forall_int_notMem_Icc (a b : ℝ) :
    IsOpen {t : ℝ | ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b} := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hK : IsClosed ((fun s : ℝ => (s : AddCircle (2 * Real.pi))) '' Set.Icc a b) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' _)).isClosed
  have hS : IsClosed ((fun s : ℝ => (s : AddCircle (2 * Real.pi))) ⁻¹'
      ((fun s : ℝ => (s : AddCircle (2 * Real.pi))) '' Set.Icc a b)) :=
    hK.preimage (AddCircle.continuous_mk' _)
  have heq : {t : ℝ | ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b} =
      ((fun s : ℝ => (s : AddCircle (2 * Real.pi))) ⁻¹'
        ((fun s : ℝ => (s : AddCircle (2 * Real.pi))) '' Set.Icc a b))ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_image, not_exists,
      not_and]
    constructor
    · intro h s hs hst
      rw [QuotientAddGroup.eq_iff_sub_mem] at hst
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hst
      apply h k
      have hk' : (k : ℝ) * (2 * Real.pi) = s - t := by
        rw [← hk]
        simp
      rw [hk']
      simpa using hs
    · intro h k hk
      apply h _ hk
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp⟩
  rw [heq]
  exact hS.isOpen_compl

/-- Two links that agree off an arc have the same velocity off the arc. -/
theorem deriv_eq_off_arc (L L' : Link 𝓘(ℝ, F) F n) (i₀ : Fin n) {a b : ℝ}
    (hagree : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) → L' i t = L i t)
    (i : Fin n) (t : ℝ) (h : i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) :
    deriv (L' i) t = deriv (L i) t := by
  by_cases hi : i = i₀
  · subst hi
    have hO := isOpen_setOf_forall_int_notMem_Icc a b
    have hev : L' i =ᶠ[𝓝 t] L i := by
      filter_upwards [hO.mem_nhds (h rfl)] with s hs
      exact hagree i s fun _ => hs
    exact hev.deriv_eq
  · have hfun : L' i = L i := funext fun s => hagree i s fun h' => absurd h' hi
    rw [hfun]

/-- If a continuous linear functional has positive derivative along two arcs of links over the
parameters in `[a, b]`, it is positive on every convex combination of the two velocities, at
every parameter that a multiple of the period translates into `[a, b]`. -/
theorem segment_deriv_pos_of_arc (L L' : Link 𝓘(ℝ, F) F n) (i₀ : Fin n) {a b : ℝ}
    (ℓ : F →L[ℝ] ℝ) (hℓ : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L i₀) t))
    (hℓ' : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L' i₀) t)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} {k : ℤ} (hk : t + k * (2 * Real.pi) ∈ Set.Icc a b) :
    0 < ℓ ((1 - u) • deriv (L i₀) t + u • deriv (L' i₀) t) := by
  have h1 : deriv (L i₀) (t + k * (2 * Real.pi)) = deriv (L i₀) t :=
    (deriv_periodic_of_periodic (L.periodic i₀)).int_mul k t
  have h2 : deriv (L' i₀) (t + k * (2 * Real.pi)) = deriv (L' i₀) t :=
    (deriv_periodic_of_periodic (L'.periodic i₀)).int_mul k t
  have h3 := hℓ _ hk
  have h4 := hℓ' _ hk
  rw [h1] at h3
  rw [h2] at h4
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases hu.1.lt_or_eq with h | h
  · have : 0 ≤ (1 - u) * ℓ (deriv (L i₀) t) := mul_nonneg (sub_nonneg.2 hu.2) h3.le
    have : 0 < u * ℓ (deriv (L' i₀) t) := mul_pos h h4
    linarith
  · rw [← h]
    simpa using h3

/-- In the situation of the replacement of an arc, the velocity of every convex combination of
the two links vanishes nowhere. -/
theorem segment_deriv_ne_zero_of_arc (L L' : Link 𝓘(ℝ, F) F n) (i₀ : Fin n) {a b : ℝ}
    (hagree : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) → L' i t = L i t)
    (ℓ : F →L[ℝ] ℝ) (hℓ : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L i₀) t))
    (hℓ' : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L' i₀) t)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (t : ℝ) : (1 - u) • deriv (L i) t + u • deriv (L' i) t ≠ 0 := by
  by_cases hio : i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b
  · rw [deriv_eq_off_arc L L' i₀ hagree i t hio, ← add_smul, sub_add_cancel, one_smul]
    exact L.deriv_ne_zero i t
  · push Not at hio
    obtain ⟨rfl, k, hk⟩ := hio
    intro h0
    have h3 := segment_deriv_pos_of_arc L L' i ℓ hℓ hℓ' hu hk
    rw [h0, map_zero] at h3
    exact lt_irrefl _ h3

/-- In the situation of the replacement of an arc, every convex combination of the two links
takes the same value at two parameters only if they are the same point of the same circle. -/
theorem segment_injective_of_arc (L L' : Link 𝓘(ℝ, F) F n) (i₀ : Fin n) {a b : ℝ}
    (hagree : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) → L' i t = L i t)
    {C : Set F} (hC : Convex ℝ C)
    (hin : ∀ t ∈ Set.Icc a b, L i₀ t ∈ C) (hin' : ∀ t ∈ Set.Icc a b, L' i₀ t ∈ C)
    (hout : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) → L i t ∉ C)
    (ℓ : F →L[ℝ] ℝ) (hℓ : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L i₀) t))
    (hℓ' : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L' i₀) t)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i j : Fin n) (s t : ℝ) (hst : (1 - u) • L i s + u • L' i s = (1 - u) • L j t + u • L' j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  -- values of the combination off the arc and on the arc
  have hval_out : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) →
      (1 - u) • L i t + u • L' i t = L i t := by
    intro i t h
    rw [hagree i t h, ← add_smul, sub_add_cancel, one_smul]
  have hval_in : ∀ t, ∀ k : ℤ, t + k * (2 * Real.pi) ∈ Set.Icc a b →
      (1 - u) • L i₀ t + u • L' i₀ t ∈ C := by
    intro t k hk
    have h1 : L i₀ (t + k * (2 * Real.pi)) = L i₀ t := (L.periodic i₀).int_mul k t
    have h2 : L' i₀ (t + k * (2 * Real.pi)) = L' i₀ t := (L'.periodic i₀).int_mul k t
    have h3 := hC (hin _ hk) (hin' _ hk) (sub_nonneg.2 hu.2 : (0 : ℝ) ≤ 1 - u) hu.1
      (sub_add_cancel _ _ : 1 - u + u = 1)
    rwa [h1, h2] at h3
  by_cases his : i = i₀ → ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Set.Icc a b
  · by_cases hjt : j = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b
    · rw [hval_out i s his, hval_out j t hjt] at hst
      exact L.injective hst
    · push Not at hjt
      obtain ⟨rfl, k, hk⟩ := hjt
      rw [hval_out i s his] at hst
      exact absurd (hst ▸ hval_in t k hk) (hout i s his)
  · push Not at his
    obtain ⟨rfl, k, hk⟩ := his
    by_cases hjt : j = i → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b
    · rw [hval_out j t hjt] at hst
      exact absurd (hst ▸ hval_in s k hk) (hout j t hjt)
    · push Not at hjt
      obtain ⟨rfl, m, hm⟩ := hjt
      refine ⟨rfl, m - k, ?_⟩
      -- both parameters lie on the arc, where `ℓ` is strictly increasing
      have hLd : ∀ τ, HasDerivAt (L j) (deriv (L j) τ) τ := fun τ =>
        ((L.contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
      have hL'd : ∀ τ, HasDerivAt (L' j) (deriv (L' j) τ) τ := fun τ =>
        ((L'.contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
      have hgd : ∀ τ, HasDerivAt (fun τ => (1 - u) * ℓ (L j τ) + u * ℓ (L' j τ))
          ((1 - u) * ℓ (deriv (L j) τ) + u * ℓ (deriv (L' j) τ)) τ := fun τ =>
        ((ℓ.hasFDerivAt.comp_hasDerivAt τ (hLd τ)).const_mul (1 - u)).add
          ((ℓ.hasFDerivAt.comp_hasDerivAt τ (hL'd τ)).const_mul u)
      have hmono : StrictMonoOn (fun τ => (1 - u) * ℓ (L j τ) + u * ℓ (L' j τ))
          (Set.Icc a b) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc a b)
          (fun τ _ => (hgd τ).continuousAt.continuousWithinAt) fun τ hτ => ?_
        rw [(hgd τ).deriv]
        have h0 : τ + ((0 : ℤ) : ℝ) * (2 * Real.pi) ∈ Set.Icc a b := by
          simpa using interior_subset hτ
        have h3 := segment_deriv_pos_of_arc L L' j ℓ hℓ hℓ' hu h0
        rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
      have h1 : L j (s + k * (2 * Real.pi)) = L j s := (L.periodic j).int_mul k s
      have h2 : L' j (s + k * (2 * Real.pi)) = L' j s := (L'.periodic j).int_mul k s
      have h3 : L j (t + m * (2 * Real.pi)) = L j t := (L.periodic j).int_mul m t
      have h4 : L' j (t + m * (2 * Real.pi)) = L' j t := (L'.periodic j).int_mul m t
      have h5 : (1 - u) * ℓ (L j (s + k * (2 * Real.pi))) + u * ℓ (L' j (s + k * (2 * Real.pi))) =
          (1 - u) * ℓ (L j (t + m * (2 * Real.pi))) + u * ℓ (L' j (t + m * (2 * Real.pi))) := by
        rw [h1, h2, h3, h4]
        have h6 := congrArg ℓ hst
        simpa only [map_add, map_smul, smul_eq_mul] using h6
      have h7 := hmono.injOn hk hm h5
      push_cast
      linarith

/-- **Replacement of an arc.**  Let `L` and `L'` be links in a real normed space that agree
except on the component `i₀` over the parameters in `[a, b]` (and their translates by the
period).  Assume that for parameters in `[a, b]` both arcs lie in a convex set `C`, that no other
point of `L` lies in `C`, and that a continuous linear functional `ℓ` has positive derivative
along both arcs.  Then `L` and `L'` are isotopic. -/
theorem isotopic_of_arc (L L' : Link 𝓘(ℝ, F) F n) (i₀ : Fin n) {a b : ℝ}
    (hagree : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) → L' i t = L i t)
    {C : Set F} (hC : Convex ℝ C)
    (hin : ∀ t ∈ Set.Icc a b, L i₀ t ∈ C) (hin' : ∀ t ∈ Set.Icc a b, L' i₀ t ∈ C)
    (hout : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) → L i t ∉ C)
    (ℓ : F →L[ℝ] ℝ) (hℓ : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L i₀) t))
    (hℓ' : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L' i₀) t)) :
    L.IsotopicB L' :=
  isotopic_of_segment L L'
    (fun _ hu i t => segment_deriv_ne_zero_of_arc L L' i₀ hagree ℓ hℓ hℓ' hu i t)
    (fun _ hu i j s t hst =>
      segment_injective_of_arc L L' i₀ hagree hC hin hin' hout ℓ hℓ hℓ' hu i j s t hst)

end Link

namespace FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- In the situation of the replacement of an arc, a field along the first link stays transverse
to every convex combination of the two links, provided that at every parameter of the arc either
the functional vanishes on the field or the two links have the same velocity. -/
theorem segment_not_tangent_of_arc (K : FramedLink F n) (L' : Link 𝓘(ℝ, F) F n) (i₀ : Fin n)
    {a b : ℝ}
    (hagree : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) →
      L' i t = K.toFun i t)
    (ℓ : F →L[ℝ] ℝ) (hℓ : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (K.toFun i₀) t))
    (hℓ' : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L' i₀) t))
    (hv : ∀ t ∈ Set.Icc a b, ℓ (K.framing i₀ t) = 0 ∨ deriv (L' i₀) t = deriv (K.toFun i₀) t)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (t c : ℝ) :
    K.framing i t ≠ c • ((1 - u) • deriv (K.toFun i) t + u • deriv (L' i) t) := by
  intro hc
  by_cases hio : i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b
  · rw [Link.deriv_eq_off_arc K.toLink L' i₀ hagree i t hio, ← add_smul, sub_add_cancel,
      one_smul] at hc
    exact K.not_tangent i t c hc
  · push Not at hio
    obtain ⟨rfl, k, hk⟩ := hio
    have hpos := Link.segment_deriv_pos_of_arc K.toLink L' i ℓ hℓ hℓ' hu hk
    have hf : K.framing i (t + k * (2 * Real.pi)) = K.framing i t :=
      (K.periodic_framing i).int_mul k t
    have h1 : deriv (K.toFun i) (t + k * (2 * Real.pi)) = deriv (K.toFun i) t :=
      (Link.deriv_periodic_of_periodic (K.toLink.periodic i)).int_mul k t
    have h2 : deriv (L' i) (t + k * (2 * Real.pi)) = deriv (L' i) t :=
      (Link.deriv_periodic_of_periodic (L'.periodic i)).int_mul k t
    rcases hv _ hk with h0 | h0
    · rw [hf] at h0
      have h3 := congrArg ℓ hc
      rw [h0, map_smul, smul_eq_mul] at h3
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 h3.symm with h | h
        · exact h
        · exact absurd h hpos.ne'
      rw [hc0, zero_smul] at hc
      exact K.framing_ne_zero i t hc
    · rw [h1, h2] at h0
      rw [h0, ← add_smul, sub_add_cancel, one_smul] at hc
      exact K.not_tangent i t c hc

/-- **Replacement of an arc of a framed link.**  Let `K` be a framed link and `L'` a link in the
situation of `Knot.Link.isotopic_of_arc`: the two links agree off the arc of the component `i₀`
over `[a, b]`, both arcs lie in a convex set that the rest of the link avoids, and a continuous
linear functional `ℓ` has positive derivative along both arcs.  If at every parameter of `[a, b]`
either `ℓ` vanishes on the field of `K` or the two links have the same velocity, then the field of
`K` is also a field along `L'`, and the two framed links are isotopic: the field stays transverse
to every convex combination of the two links. -/
theorem exists_isotopic_of_arc (K : FramedLink F n) (L' : Link 𝓘(ℝ, F) F n) (i₀ : Fin n)
    {a b : ℝ}
    (hagree : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) →
      L' i t = K.toFun i t)
    {C : Set F} (hC : Convex ℝ C)
    (hin : ∀ t ∈ Set.Icc a b, K.toFun i₀ t ∈ C) (hin' : ∀ t ∈ Set.Icc a b, L' i₀ t ∈ C)
    (hout : ∀ i t, (i = i₀ → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) → K.toFun i t ∉ C)
    (ℓ : F →L[ℝ] ℝ) (hℓ : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (K.toFun i₀) t))
    (hℓ' : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L' i₀) t))
    (hv : ∀ t ∈ Set.Icc a b,
      ℓ (K.framing i₀ t) = 0 ∨ deriv (L' i₀) t = deriv (K.toFun i₀) t) :
    ∃ K' : FramedLink F n, K'.toLink = L' ∧ (∀ i t, K'.framing i t = K.framing i t) ∧
      K.IsotopicB K' := by
  have hd : ∀ (u : ℝ) (i : Fin n) (t : ℝ),
      deriv (fun t => (1 - u) • K.toFun i t + u • L' i t) t =
        (1 - u) • deriv (K.toFun i) t + u • deriv (L' i) t := fun u i t =>
    Link.deriv_segment K.toLink L' u i t
  have hnt1 : ∀ i t (c : ℝ), K.framing i t ≠ c • deriv (L' i) t := by
    intro i t c
    have h := segment_not_tangent_of_arc K L' i₀ hagree ℓ hℓ hℓ' hv
      (u := 1) ⟨zero_le_one, le_rfl⟩ i t c
    simpa using h
  refine ⟨withFraming L' K.framing K.contDiff_framing K.periodic_framing hnt1, rfl,
    fun _ _ => rfl, ?_⟩
  refine isotopic_of_family K _ (fun u i t => (1 - u) • K.toFun i t + u • L' i t)
    (fun _ i t => K.framing i t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => K.toFun i p.2 :=
      (K.toLink.contDiff i).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L' i p.2 := (L'.contDiff i).comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).smul h1).add (contDiff_fst.smul h2)
  · intro i
    exact (K.contDiff_framing i).comp contDiff_snd
  · intro u _ i t
    show (1 - u) • K.toFun i (t + 2 * Real.pi) + u • L' i (t + 2 * Real.pi) = _
    rw [K.toLink.periodic i t, L'.periodic i t]
  · intro u hu i t
    rw [hd]
    exact Link.segment_deriv_ne_zero_of_arc K.toLink L' i₀ hagree ℓ hℓ hℓ' hu i t
  · intro u hu i j s t hst
    exact Link.segment_injective_of_arc K.toLink L' i₀ hagree hC hin hin' hout ℓ hℓ hℓ'
      hu i j s t hst
  · intro u _ i t
    exact K.periodic_framing i t
  · intro u hu i t c
    rw [hd]
    exact segment_not_tangent_of_arc K L' i₀ hagree ℓ hℓ hℓ' hv hu i t c
  · intro i t
    simp
  · intro i t
    rfl
  · intro i t
    simp
  · intro i t
    rfl

end FramedLink

end Knot

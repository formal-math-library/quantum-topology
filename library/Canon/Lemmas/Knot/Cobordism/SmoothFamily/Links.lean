/-
Cobordisms swept by homotopic families of links are isotopic.
-/
import Canon.Lemmas.Knot.Cobordism.SmoothFamily.Isotopy
import Canon.Lemmas.Knot.Cobordism.SweptIsotopy
import Canon.Lemmas.Knot.Cobordism.Trace

/-!
# Homotopic families of links

Two families of links with the same ends that are joined by a smooth family of such families,
all still near both ends, sweep out isotopic link cobordisms.  The ends may be numbered otherwise
than the links of the families.

## Main definitions

* `Knot.LinkCobordism.ofFamilyBetween`: the trace between links that renumber the ends.

## Main results

* `Knot.LinkCobordism.isotopicB_of_linkHomotopy`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Knot

/-- The space of the links. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- For links depending continuously on parameters, an open set of the circle parameters and the
parameters is mapped onto a relatively open set of the pairs (parameter, point of its link). -/
theorem Link.exists_isOpen_image_linkMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {P : Type*} [TopologicalSpace P] (Φ : P → Link 𝓘(ℝ, F) F n)
    (hΦ : ∀ i, Continuous fun p : P × ℝ => Φ p.1 i p.2) (i : Fin n) (s₀ : ℝ)
    {V : Set (P × ℝ)} (hV : IsOpen V)
    (hsub : V ⊆ univ ×ˢ Ioo (s₀ - Real.pi) (s₀ + Real.pi)) :
    ∃ U : Set (P × F), IsOpen U ∧
      (fun q : P × ℝ => (q.1, Φ q.1 i q.2)) '' V = {p | p.2 ∈ (Φ p.1).carrier} ∩ U := by
  classical
  let X : Type := Fin n × Icc (s₀ - Real.pi) (s₀ + Real.pi)
  let C : Set (X × (P × F)) :=
    {y | ¬ (y.1.1 = i ∧ (y.2.1, (y.1.2 : ℝ)) ∈ V) ∧ Φ y.2.1 y.1.1 y.1.2 = y.2.2}
  have hcont : Continuous fun y : X × (P × F) => Φ y.2.1 y.1.1 y.1.2 := by
    have h1 : Continuous fun z : Fin n × (P × ℝ) => Φ z.2.1 z.1 z.2.2 :=
      continuous_prod_of_discrete_left.2 fun j => hΦ j
    exact h1.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have hC : IsClosed C := by
    have h1 : IsOpen {y : X × (P × F) | y.1.1 = i} :=
      (isOpen_discrete {i}).preimage (continuous_fst.comp continuous_fst)
    have h2 : IsOpen {y : X × (P × F) | (y.2.1, (y.1.2 : ℝ)) ∈ V} :=
      hV.preimage ((continuous_fst.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    exact (h1.inter h2).isClosed_compl.inter
      (isClosed_eq hcont (continuous_snd.comp continuous_snd))
  refine ⟨(Prod.snd '' C)ᶜ, (isClosedMap_snd_of_compactSpace C hC).isOpen_compl, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨τ, s⟩, hq, rfl⟩
    refine ⟨mem_iUnion.2 ⟨i, s, rfl⟩, ?_⟩
    rintro ⟨y, ⟨hy1, hy2⟩, hy⟩
    apply hy1
    have hτ : y.2.1 = τ := congrArg Prod.fst hy
    have hx : y.2.2 = Φ τ i s := congrArg Prod.snd hy
    rw [hτ, hx] at hy2
    have hs := (hsub hq).2
    have hI := y.1.2.2
    have hlt : |(y.1.2 : ℝ) - s| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, hI.1, hI.2]
    obtain ⟨h1, h2⟩ := (Φ τ).eq_of_apply_eq_of_abs_sub_lt hy2 hlt
    refine ⟨h1, ?_⟩
    rw [hτ, h2]
    exact hq
  · rintro ⟨hp1, hp2⟩
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hp1
    obtain ⟨s', hs', hss'⟩ :=
      ((Φ p.1).periodic j).exists_mem_Ico Real.two_pi_pos s (s₀ - Real.pi)
    have hs'I : s' ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) := ⟨hs'.1, by linarith [hs'.2]⟩
    have hps' : Φ p.1 j s' = p.2 := by rw [← hss', hs]
    have hy : (((j, ⟨s', hs'I⟩), p) : X × (P × F)) ∉ C := fun hy => hp2 ⟨_, hy, rfl⟩
    have hy' : j = i ∧ (p.1, s') ∈ V := by
      by_contra hcon
      exact hy ⟨hcon, hps'⟩
    refine ⟨(p.1, s'), hy'.2, Prod.ext rfl ?_⟩
    show Φ p.1 i s' = p.2
    rw [← hy'.1, hps']

namespace LinkCobordism

variable {n n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}

/-- The trace of a family of links that is still near both ends, as a cobordism between links that
renumber its ends. -/
def ofFamilyBetween (Φ : ℝ → Link 𝓘(ℝ, E3) E3 n)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t < ε, Φ t = Φ 0) (h1 : ∀ t > 1 - ε, Φ t = Φ 1) (e₀ : Fin n ≃ Fin n₀)
    (e₁ : Fin n ≃ Fin n₁) (hL₀ : ∀ i θ, Φ 0 i θ = L₀ (e₀ i) θ)
    (hL₁ : ∀ i θ, Φ 1 i θ = L₁ (e₁ i) θ) : LinkCobordism L₀ L₁ where
  carrier := (ofFamily Φ hΦ hε h0 h1).carrier
  coframe := (ofFamily Φ hΦ hε h0 h1).coframe
  exists_chart' := (ofFamily Φ hΦ hε h0 h1).exists_chart'
  isCompact' := (ofFamily Φ hΦ hε h0 h1).isCompact'
  bottom' := by
    obtain ⟨δ, hδ, h⟩ := (ofFamily Φ hΦ hε h0 h1).bottom'
    refine ⟨δ, hδ, fun t ht => ⟨fun x => ((h t ht).1 x).trans ?_, fun i s => ?_⟩⟩
    · simp only [Link.carrier, mem_iUnion, mem_range]
      exact ⟨fun ⟨i, s, hs⟩ => ⟨e₀ i, s, by rw [← hL₀, hs]⟩,
        fun ⟨i, s, hs⟩ => ⟨e₀.symm i, s, by rw [hL₀, e₀.apply_symm_apply, hs]⟩⟩
    · have e : L₀ i = Φ 0 (e₀.symm i) := funext fun θ => by rw [hL₀, e₀.apply_symm_apply]
      rw [e]
      exact (h t ht).2 _ s
  top' := by
    obtain ⟨δ, hδ, h⟩ := (ofFamily Φ hΦ hε h0 h1).top'
    refine ⟨δ, hδ, fun t ht => ⟨fun x => ((h t ht).1 x).trans ?_, fun i s => ?_⟩⟩
    · simp only [Link.carrier, mem_iUnion, mem_range]
      exact ⟨fun ⟨i, s, hs⟩ => ⟨e₁ i, s, by rw [← hL₁, hs]⟩,
        fun ⟨i, s, hs⟩ => ⟨e₁.symm i, s, by rw [hL₁, e₁.apply_symm_apply, hs]⟩⟩
    · have e : L₁ i = Φ 1 (e₁.symm i) := funext fun θ => by rw [hL₁, e₁.apply_symm_apply]
      rw [e]
      exact (h t ht).2 _ s

theorem mem_ofFamilyBetween_iff (Φ : ℝ → Link 𝓘(ℝ, E3) E3 n)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t < ε, Φ t = Φ 0) (h1 : ∀ t > 1 - ε, Φ t = Φ 1) (e₀ : Fin n ≃ Fin n₀)
    (e₁ : Fin n ≃ Fin n₁) (hL₀ : ∀ i θ, Φ 0 i θ = L₀ (e₀ i) θ)
    (hL₁ : ∀ i θ, Φ 1 i θ = L₁ (e₁ i) θ) (x : E3) (t : ℝ) :
    (x, t) ∈ (ofFamilyBetween Φ hΦ hε h0 h1 e₀ e₁ hL₀ hL₁).carrier ↔ x ∈ (Φ t).carrier :=
  Iff.rfl

/-- Cobordisms with the same levels, swept by a family of links, are isotopic, whatever pairs of
forms orient them. -/
theorem isotopicB_of_carrier_eq (S S' : LinkCobordism L₀ L₁) (Φ : ℝ → Link 𝓘(ℝ, E3) E3 n)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    (hS' : S'.carrier = S.carrier) : S.IsotopicB S' := by
  refine S.isotopicB_of_image_eq S' (fun _ => Diffeomorph.refl _ _ _) contDiff_snd (fun _ => rfl)
    (fun _ _ _ => rfl) (by simp [hS']) ?_
  rintro ⟨x, t⟩ hp
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hS x t).1 hp)
  refine ⟨fun q => (Φ q.2 i q.1, q.2),
    ((hΦ i).comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd,
    fun q => (hS _ _).2 (mem_iUnion.2 ⟨i, q.1, rfl⟩), fun q => ?_, ⟨(s, t), rfl⟩, ⟨(s, -1), ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
    rw [e, map_add, map_smul, map_smul, Link.fderiv_traceMap_fst Φ (hΦ i),
      Link.fderiv_traceMap_snd Φ (hΦ i)] at hv
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (by simpa [Prod.ext_iff] using hv :
      (v.1 • deriv (Φ q.2 i) q.1 + v.2 • _, v.2) = (0 : E3 × ℝ))
    rw [h2, zero_smul, add_zero] at h1
    exact Prod.ext ((smul_eq_zero.1 h1).resolve_right ((Φ q.2).deriv_ne_zero i q.1)) h2
  · exact Or.inl (by norm_num)

/-- Isotopy rel boundary composes. -/
private theorem isotopicB_comp {S S' S'' : LinkCobordism L₀ L₁} (h : S.IsotopicB S')
    (h' : S'.IsotopicB S'') : S.IsotopicB S'' := by
  obtain ⟨ψ, hψ, h0, hfix, him, hch⟩ := h
  obtain ⟨χ, hχ, h0', hfix', him', hch'⟩ := h'
  refine ⟨fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ),
    fun p => (congrArg (χ 0) (h0 p)).trans (h0' p),
    fun u p hp => (congrArg (χ u) (hfix u p hp)).trans (hfix' u p hp), ?_,
    fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  rw [← him', ← him, Set.image_image]
  rfl

/-- **Homotopic families of links sweep out isotopic cobordisms.** -/
theorem isotopicB_of_linkHomotopy (Φ : ℝ → ℝ → Link 𝓘(ℝ, E3) E3 n)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => Φ p.1.1 p.1.2 i p.2) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ u, ∀ t < ε, Φ u t = Φ 0 0) (h1 : ∀ u, ∀ t > 1 - ε, Φ u t = Φ 0 1)
    (e₀ : Fin n ≃ Fin n₀) (e₁ : Fin n ≃ Fin n₁) (hL₀ : ∀ i θ, Φ 0 0 i θ = L₀ (e₀ i) θ)
    (hL₁ : ∀ i θ, Φ 0 1 i θ = L₁ (e₁ i) θ) (S S' : LinkCobordism L₀ L₁)
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ (Φ 0 t).carrier)
    (hS' : ∀ x t, (x, t) ∈ S'.carrier ↔ x ∈ (Φ 1 t).carrier) : S.IsotopicB S' := by
  have hu : ∀ u i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ u p.1 i p.2 := fun u i =>
    (hΦ i).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hb : ∀ u, ∀ t < ε, Φ u t = Φ u 0 := fun u t ht => by rw [h0 u t ht, h0 u 0 hε]
  have ht : ∀ u, ∀ t > 1 - ε, Φ u t = Φ u 1 := fun u t ht => by
    rw [h1 u t ht, h1 u 1 (by linarith)]
  let T : ℝ → LinkCobordism L₀ L₁ := fun u => ofFamilyBetween (Φ u) (hu u) hε (hb u) (ht u) e₀ e₁
    (fun i θ => by rw [h0 u 0 hε, hL₀]) (fun i θ => by rw [h1 u 1 (by linarith), hL₁])
  have hmem : ∀ u x t, (x, t) ∈ (T u).carrier ↔ x ∈ (Φ u t).carrier := fun _ _ _ => Iff.rfl
  have hT : IsSmoothFamily (L₀ := fun _ => L₀) (L₁ := fun _ => L₁) T := by
    refine ⟨fun u₀ p hp => ?_, fun a b => ?_, fun u₀ => ?_⟩
    · obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 hp
      refine ⟨univ, Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ univ,
        fun w => (Φ w.1 w.2.2 i w.2.1, w.2.2), ⟨isOpen_univ, isOpen_Ioo.prod isOpen_univ, ?_,
          fun u _ => ?_, fun O hO hOo => ?_⟩, (s₀, p.2),
          ⟨by constructor <;> linarith [Real.pi_pos], mem_univ _⟩, mem_univ _, Prod.ext hs₀ rfl⟩
      · exact (((hΦ i).comp ((contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).prodMk
          (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd)).contDiffOn
      · exact isPositiveChart_traceMap (Φ u) (hu u) i s₀
      · obtain ⟨U, hU, hUe⟩ := Link.exists_isOpen_image_linkMap (fun p : ℝ × ℝ => Φ p.1 p.2)
          (fun j => (hΦ j).continuous) i s₀
          (V := (fun q : (ℝ × ℝ) × ℝ => (q.1.1, (q.2, q.1.2))) ⁻¹' O)
          (hOo.preimage (by fun_prop)) fun q hq => ⟨mem_univ _, (hO hq).2.1⟩
        refine ⟨(fun z : ℝ × (E3 × ℝ) => ((z.1, z.2.2), z.2.1)) ⁻¹' U,
          hU.preimage (by fun_prop), ?_⟩
        ext ⟨u, x, t⟩
        constructor
        · rintro ⟨⟨u', s, t'⟩, hw, he⟩
          have := hUe.subset (mem_image_of_mem _ (x := ((u', t'), s)) hw)
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact ⟨this.1, this.2⟩
        · rintro ⟨hx, hxU⟩
          obtain ⟨⟨⟨u', t'⟩, s⟩, hw, he⟩ := hUe.symm.subset
            (show ((u, t), x) ∈ {p : (ℝ × ℝ) × E3 | p.2 ∈ (Φ p.1.1 p.1.2).carrier} ∩ U from
              ⟨hx, hxU⟩)
          simp only [Prod.mk.injEq] at he
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
          exact ⟨(u', (s, t')), hw, rfl⟩
    · have e : familyCarrier T ∩ Icc a b ×ˢ {p : E3 × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} =
          ⋃ i, (fun q : (ℝ × ℝ) × ℝ => (q.1.1, (Φ q.1.1 q.1.2 i q.2, q.1.2))) ''
            ((Icc a b ×ˢ Icc 0 1) ×ˢ Icc 0 (2 * Real.pi)) := by
        ext ⟨u, x, t⟩
        constructor
        · rintro ⟨hx, hu', ht0, ht1⟩
          obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hmem u x t).1 hx)
          obtain ⟨s', hs', he⟩ := ((Φ u t).periodic i).exists_mem_Ico Real.two_pi_pos s 0
          exact mem_iUnion.2 ⟨i, ((u, t), s'), ⟨⟨hu', ht0, ht1⟩, hs'.1, by linarith [hs'.2]⟩,
            by simp only [← he]⟩
        · intro h
          obtain ⟨i, ⟨⟨u', t'⟩, s⟩, ⟨⟨hu', ht'⟩, -⟩, he⟩ := mem_iUnion.1 h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact ⟨(hmem _ _ _).2 (mem_iUnion.2 ⟨i, s, rfl⟩), hu', ht'⟩
      rw [e]
      exact isCompact_iUnion fun i => ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image
        ((continuous_fst.comp continuous_fst).prodMk
          ((hΦ i).continuous.prodMk (continuous_snd.comp continuous_fst)))
    · refine ⟨ε, hε, Eventually.of_forall fun u t x => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [hmem, h0 u t h]
        simp only [Link.carrier, mem_iUnion, mem_range]
        exact ⟨fun ⟨i, s, hs⟩ => ⟨e₀ i, s, by rw [← hL₀, hs]⟩,
          fun ⟨i, s, hs⟩ => ⟨e₀.symm i, s, by rw [hL₀, e₀.apply_symm_apply, hs]⟩⟩
      · rw [hmem, h1 u t h]
        simp only [Link.carrier, mem_iUnion, mem_range]
        exact ⟨fun ⟨i, s, hs⟩ => ⟨e₁ i, s, by rw [← hL₁, hs]⟩,
          fun ⟨i, s, hs⟩ => ⟨e₁.symm i, s, by rw [hL₁, e₁.apply_symm_apply, hs]⟩⟩
  refine isotopicB_comp (isotopicB_comp
    (S.isotopicB_of_carrier_eq (T 0) (Φ 0) (hu 0) hS ?_) hT.isotopicB)
    ((T 1).isotopicB_of_carrier_eq S' (Φ 1) (hu 1) (hmem 1) ?_)
  · ext ⟨x, t⟩
    rw [hmem, hS]
  · ext ⟨x, t⟩
    rw [hmem, hS']

end LinkCobordism

end Knot

end

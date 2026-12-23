import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Extending a path of vectors from a subset

A path of unit vectors over a subset of an open set need not have a limit at the boundary of the
open set. If it ends with one vector, which it reaches continuously up to the boundary, positive
multiples of the vectors extend to continuous paths on the whole space. The multiples can be given
at the first time, if they vanish at the boundary.

## Main statement

* `Published2.Links.LevelTangle.exists_extension`: the extension.
-/

open Set Filter Topology unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace Published2.Links.LevelTangle

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Z U : Set Y} {u : Z → I → E} {e : E} {a : C(Y × I, E)}

/-- The times near the end at which a family of unit vectors is read off from a continuous family
of vectors on the whole space. -/
def nearEnd (u : Z → I → E) (e : E) (a : C(Y × I, E)) : Set (Y × I) :=
  {p | ∃ N ∈ 𝓝 p.1, ∃ t₀ < p.2, ∀ y ∈ N, ∀ t > t₀,
    (∀ h : y ∈ Z, a (y, t) = ⟪u ⟨y, h⟩ t, e⟫ • u ⟨y, h⟩ t) ∧ 0 < ⟪a (y, t), e⟫}

/-- These times form an open set. -/
theorem isOpen_nearEnd : IsOpen (nearEnd u e a) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨N, hN, t₀, ht₀, h⟩ => ?_
  filter_upwards [prod_mem_nhds (eventually_mem_nhds_iff.2 hN) (Ioi_mem_nhds ht₀)] with p' hp'
  exact ⟨N, hp'.1, t₀, hp'.2, h⟩

/-- Near the end the vectors are close to the last one. -/
theorem inner_pos_of_mem_nearEnd (hu : ∀ q, Continuous (u q)) (he : ‖e‖ = 1) (h1 : ∀ q, u q 1 = e)
    {q : Z} {t : I} (h : ((q : Y), t) ∈ nearEnd u e a) : 0 < ⟪u q t, e⟫ := by
  obtain ⟨N, hN, t₀, ht₀, h2⟩ := h
  have h3 : ∀ t' ∈ Icc t 1, ⟪u q t', e⟫ ≠ 0 := fun t' ht' h4 => by
    obtain ⟨h5, h6⟩ := h2 q (mem_of_mem_nhds hN) t' (ht₀.trans_le ht'.1)
    rw [h5 q.2, Subtype.coe_eta, h4, zero_smul, inner_zero_left] at h6
    exact h6.false
  by_contra h4
  obtain ⟨t', ht', h5⟩ := intermediate_value_Icc (le_one' : t ≤ 1)
    (((hu q).inner continuous_const).continuousOn (s := Icc t 1))
    (show (0 : ℝ) ∈ Icc ⟪u q t, e⟫ ⟪u q 1, e⟫ from
      ⟨not_lt.1 h4, by rw [h1, real_inner_self_eq_norm_sq, he]; norm_num⟩)
  exact h3 t' ht' h5

variable [FiniteDimensional ℝ E] [NormalSpace (Y × I)]

/-- **Extension of a path of vectors.** Let `u` be a path of unit vectors over a closed subset `Z`
of an open set, with constant end `e`, which near the end time is given by a continuous family on
the whole space. Then it has positive multiples that extend continuously to the whole space, with
given lengths at the beginning, which vanish outside the open set, and the vector `e` at the end. -/
theorem exists_extension (hU : IsOpen U) (hZU : Z ⊆ U) (hZ : ∀ y ∈ closure Z, y ∈ U → y ∈ Z)
    (hu : Continuous fun p : Z × I => u p.1 p.2) (hn : ∀ q t, ‖u q t‖ = 1) (he : ‖e‖ = 1)
    (h1 : ∀ q, u q 1 = e) {m : Y → ℝ} (hm : Continuous m) (hmZ : ∀ y ∈ Z, 0 < m y)
    (hmU : ∀ y ∉ U, m y = 0) (ha : ∀ y ∈ closure Z, ∀ᶠ p in 𝓝 (y, (1 : I)), ∀ h : p.1 ∈ Z,
      a p = ⟪u ⟨p.1, h⟩ p.2, e⟫ • u ⟨p.1, h⟩ p.2) :
    ∃ L : C(Y × I, E), ∀ q : Z, (∀ t, ∃ c : ℝ, 0 < c ∧ L (q, t) = c • u q t) ∧
      L (q, 0) = m q • u q 0 ∧ L (q, 1) = e := by
  have hnear : closure Z ×ˢ {1} ⊆ nearEnd u e a := by
    rintro ⟨y, t⟩ ⟨hy, rfl⟩
    have h2 : a (y, 1) = e := by
      have h3 : ∃ᶠ y' in 𝓝 y, a (y', 1) = e := by
        refine ((mem_closure_iff_frequently.1 hy).and_eventually ((Continuous.prodMk_left
          (1 : I)).continuousAt.eventually (ha y hy))).mono fun y' hy' => ?_
        rw [hy'.2 hy'.1, h1, real_inner_self_eq_norm_sq, he, one_pow, one_smul]
      exact (isClosed_eq (a.continuous.comp (Continuous.prodMk_left (1 : I)))
        continuous_const).mem_of_frequently_of_tendsto h3 tendsto_id
    have h3 : ∀ᶠ p in 𝓝 (y, (1 : I)), 0 < ⟪a p, e⟫ :=
      (a.continuous.inner continuous_const).continuousAt.eventually (lt_mem_nhds (by
        show 0 < ⟪a (y, 1), e⟫
        rw [h2, real_inner_self_eq_norm_sq, he]; norm_num))
    obtain ⟨N, hN, N', hN', h4⟩ := mem_nhds_prod_iff.1 ((ha y hy).and h3)
    obtain ⟨t₀, ht₀, h5⟩ := exists_Ioc_subset_of_mem_nhds hN' ⟨0, zero_lt_one⟩
    exact ⟨N, hN, t₀, ht₀, fun y' hy' t' ht' =>
      h4 (mk_mem_prod hy' (h5 ⟨ht', le_one'⟩))⟩
  have hd : Disjoint ((nearEnd u e a)ᶜ ∪ univ ×ˢ {0}) (closure Z ×ˢ {(1 : I)}) := by
    refine disjoint_union_left.2 ⟨disjoint_compl_left_iff_subset.2 hnear, ?_⟩
    refine disjoint_left.2 fun p hp hp' => zero_ne_one (α := I) ?_
    exact hp.2.symm.trans hp'.2
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_nearEnd.isClosed_compl.union (isClosed_univ.prod isClosed_singleton))
    (isClosed_closure.prod isClosed_singleton) hd
  classical
  let b : Y × I → E := fun p => if h : p.1 ∈ Z then m p.1 • u ⟨p.1, h⟩ p.2 else 0
  have hb : ContinuousOn b (closure Z ×ˢ univ) := by
    rintro ⟨y, t⟩ ⟨hy, -⟩
    by_cases hyZ : y ∈ Z
    · have h2 : ContinuousOn b (Z ×ˢ univ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((hm.comp (continuous_fst.comp continuous_subtype_val)).smul
          (hu.comp (f := fun x : Z ×ˢ (univ : Set I) => (⟨x.1.1, x.2.1⟩, x.1.2))
            (by fun_prop))).congr fun x => ?_
        exact (show b x.1 = m x.1.1 • u ⟨x.1.1, x.2.1⟩ x.1.2 from dif_pos x.2.1).symm
      refine (h2 (y, t) ⟨hyZ, trivial⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (prod_mem_nhds (hU.mem_nhds (hZU hyZ)) univ_mem)] with p hp hp'
      exact ⟨hZ _ hp.1 hp'.1, trivial⟩
    · have h2 : b (y, t) = 0 := dif_neg hyZ
      have h3 : Tendsto (fun p : Y × I => |m p.1|) (𝓝[closure Z ×ˢ univ] (y, t)) (𝓝 0) := by
        have h4 : Continuous fun p : Y × I => |m p.1| := (hm.comp continuous_fst).abs
        have h5 := h4.tendsto (y, t)
        rw [hmU y fun h => hyZ (hZ y hy h), abs_zero] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      rw [ContinuousWithinAt, h2]
      refine squeeze_zero_norm (fun p => ?_) h3
      by_cases hp : p.1 ∈ Z
      · simp [b, hp, norm_smul, hn]
      · simp [b, hp]
  let g : Y × I → E := fun p => χ p • a p + (1 - χ p) • b p
  have hg : ContinuousOn g (closure Z ×ˢ univ) :=
    ((χ.continuous.smul a.continuous).continuousOn).add
      ((continuous_const.sub χ.continuous).continuousOn.smul hb)
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq (isClosed_closure.prod isClosed_univ)
    (⟨_, hg.domRestrict⟩ : C(closure Z ×ˢ (univ : Set I), E))
  have hLg : ∀ (q : Z) t, L (q, t) = g (q, t) := fun q t =>
    DFunLike.congr_fun hL ⟨(q, t), subset_closure q.2, trivial⟩
  have hbZ : ∀ (q : Z) t, b (q, t) = m q • u q t := fun q t => dif_pos q.2
  have hnearZ : ∀ (q : Z) t, ((q : Y), t) ∈ nearEnd u e a → a (q, t) = ⟪u q t, e⟫ • u q t :=
    fun q t ⟨N, hN, t₀, ht₀, h⟩ => (h q (mem_of_mem_nhds hN) t ht₀).1 q.2
  refine ⟨L, fun q => ⟨fun t => ?_, ?_, ?_⟩⟩
  · by_cases h : ((q : Y), t) ∈ nearEnd u e a
    · refine ⟨χ (q, t) * ⟪u q t, e⟫ + (1 - χ (q, t)) * m q, ?_, ?_⟩
      · have h2 := inner_pos_of_mem_nearEnd (fun q => hu.comp (Continuous.prodMk_right q)) he h1 h
        obtain ⟨h3, h4⟩ := hχ (q, t)
        rcases h3.eq_or_lt with h5 | h5
        · rw [← h5]
          simpa using hmZ q q.2
        · exact add_pos_of_pos_of_nonneg (mul_pos h5 h2)
            (mul_nonneg (sub_nonneg.2 h4) (hmZ q q.2).le)
      · rw [hLg]
        simp only [g, hbZ, hnearZ q t h, smul_smul, add_smul]
    · refine ⟨m q, hmZ q q.2, ?_⟩
      rw [hLg]
      simp only [g, hbZ]
      rw [hχ0 (Or.inl h)]
      simp
  · rw [hLg]
    simp only [g, hbZ]
    rw [hχ0 (Or.inr ⟨trivial, mem_singleton _⟩)]
    simp
  · have h2 : ((q : Y), (1 : I)) ∈ closure Z ×ˢ {(1 : I)} := ⟨subset_closure q.2, mem_singleton _⟩
    rw [hLg]
    simp only [g, hbZ]
    rw [hχ1 h2, hnearZ q 1 (hnear h2), h1, real_inner_self_eq_norm_sq, he]
    simp

end Published2.Links.LevelTangle

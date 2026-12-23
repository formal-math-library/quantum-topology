/-
Crosscuts of a Jordan curve do not cross, and innermost return arcs exist.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Theta
import Mathlib.Data.Finset.Max

/-!
# Return arcs

Two disjoint crosscuts of a Jordan curve do not separate each other's ends on the curve.  So among
finitely many of them that return to one side of the curve, for instance to an edge of a triangle,
one cuts off a piece of that side free of all the other ends.

## Main results

* `Jordan.IsJordanCurve.right_mem_of_disjoint_crosscuts`: disjoint crosscuts do not cross.
* `Jordan.IsJordanCurve.exists_innermost_return`: an innermost return arc.
-/

open Set

namespace Jordan

variable {J : Set ℂ}

/-- **Disjoint crosscuts do not cross.**  If one end of a crosscut lies on an arc of the curve
between the ends of another crosscut disjoint from it, then so does the other end. -/
theorem IsJordanCurve.right_mem_of_disjoint_crosscuts (hJ : IsJordanCurve J) {A L M : Set ℂ}
    {p q r t : ℂ} (hA : IsArc A p q) (hAJ : A ⊆ J) (hL : IsArc L p q)
    (hLU : L ⊆ inside J ∪ {p, q}) (hM : IsArc M r t) (hMU : M ⊆ inside J ∪ {r, t})
    (hLM : Disjoint L M) (hr : r ∈ A) (htJ : t ∈ J) : t ∈ A := by
  obtain ⟨B, hB, hun, hint⟩ := hJ.exists_arc_compl hA hAJ
  obtain ⟨hJA, hJB, hdisj, hsplit⟩ := inside_eq_union_of_crosscut hJ hA hB hun hint hL hLU
  obtain ⟨γ, hγ, hγi, rfl, rfl, rfl⟩ := hM
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hJout : ∀ z ∈ J, z ∉ inside J := fun z hz hz' => by
    rw [inside] at hz'
    exact hz'.1 hz
  have hLJ : ∀ z ∈ L, z ∈ J → z ∈ ({p, q} : Set ℂ) := fun z hz hzJ =>
    (hLU hz).resolve_left (hJout z hzJ)
  have hnotpq : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ ({p, q} : Set ℂ) := by
    rintro u hu (h | h)
    · exact hLM.le_bot ⟨h ▸ hL.left_mem, mem_image_of_mem γ hu⟩
    · exact hLM.le_bot ⟨h ▸ hL.right_mem, mem_image_of_mem γ hu⟩
  have hin : γ '' Ioo 0 1 ⊆ inside (A ∪ L) ∪ inside (B ∪ L) := by
    rintro _ ⟨u, hu, rfl⟩
    have huJ : γ u ∈ inside J := by
      refine (hMU (mem_image_of_mem γ (Ioo_subset_Icc_self hu))).resolve_right ?_
      rintro (h | h)
      · exact hu.1.ne' (hγi (Ioo_subset_Icc_self hu) h0 h)
      · exact hu.2.ne (hγi (Ioo_subset_Icc_self hu) h1 h)
    rw [hsplit] at huJ
    refine huJ.resolve_right fun h => ?_
    exact hLM.le_bot ⟨h.1, mem_image_of_mem γ (Ioo_subset_Icc_self hu)⟩
  have hpc : IsPreconnected (γ '' Ioo 0 1) :=
    isPreconnected_Ioo.image γ (hγ.mono Ioo_subset_Icc_self)
  have hcl : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ closure (γ '' Ioo 0 1) := fun u hu => by
    rw [← closure_Ioo (zero_ne_one' ℝ)] at hγ hu
    exact hγ.image_closure (mem_image_of_mem γ hu)
  -- an end on the curve reached from one side lies on the arc of that side
  have hside : ∀ C : Set ℂ, IsJordanCurve (C ∪ L) → γ '' Ioo 0 1 ⊆ inside (C ∪ L) →
      inside (C ∪ L) ⊆ inside J → ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ J → γ u ∈ C := by
    intro C hC hsub hCJ u hu huJ
    have h := closure_mono hsub (hcl u hu)
    rw [hC.closure_inside] at h
    rcases h with h | h | h
    · exact absurd (hCJ h) (hJout _ huJ)
    · exact h
    · exact absurd (hLJ _ h huJ) (hnotpq u hu)
  rcases hpc.subset_or_subset hJA.isOpen_inside hJB.isOpen_inside hdisj hin with h | h
  · exact hside A hJA h (fun z hz => hsplit ▸ Or.inl (Or.inl hz)) 1 h1 htJ
  · have hrB := hside B hJB h (fun z hz => hsplit ▸ Or.inl (Or.inr hz)) 0 h0 (hAJ hr)
    exact absurd (hint ▸ ⟨hr, hrB⟩ : γ 0 ∈ ({p, q} : Set ℂ)) (hnotpq 0 h0)

/-- **An innermost return arc.**  Finitely many disjoint crosscuts of a Jordan curve are given,
and a side `c` of the curve.  If one of them has both ends on the side, then one of them has both
ends on it and cuts off a piece of it without any further end. -/
theorem IsJordanCurve.exists_innermost_return (hJ : IsJordanCurve J) {ι : Type*} [Finite ι]
    {p q : ι → ℂ} {L : ι → Set ℂ} (hL : ∀ i, IsArc (L i) (p i) (q i))
    (hLU : ∀ i, L i ⊆ inside J ∪ {p i, q i}) (hp : ∀ i, p i ∈ J) (hq : ∀ i, q i ∈ J)
    (hdisj : Pairwise fun i j => Disjoint (L i) (L j)) {c : ℝ → ℂ}
    (hc : ContinuousOn c (Icc 0 1)) (hci : InjOn c (Icc 0 1)) (hcJ : MapsTo c (Icc 0 1) J)
    (hex : ∃ i, p i ∈ c '' Icc 0 1 ∧ q i ∈ c '' Icc 0 1) :
    ∃ i a b, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ a < b ∧
      ({c a, c b} : Set ℂ) = {p i, q i} ∧ ∀ j, p j ∉ c '' Ioo a b ∧ q j ∉ c '' Ioo a b := by
  classical
  have := Fintype.ofFinite ι
  -- the return arcs, read on the parameters of the side
  have hret : ∀ i, p i ∈ c '' Icc 0 1 → q i ∈ c '' Icc 0 1 → ∃ a b, a ∈ Icc (0 : ℝ) 1 ∧
      b ∈ Icc (0 : ℝ) 1 ∧ a < b ∧ ({c a, c b} : Set ℂ) = {p i, q i} := by
    rintro i ⟨a, ha, hap⟩ ⟨b, hb, hbq⟩
    rcases lt_trichotomy a b with h | rfl | h
    · exact ⟨a, b, ha, hb, h, by rw [hap, hbq]⟩
    · exact absurd (hap.symm.trans hbq) (hL i).ne
    · exact ⟨b, a, hb, ha, h, by rw [hap, hbq, pair_comm]⟩
  choose! a b ha hb hab heq using hret
  let S := Finset.univ.filter fun i => p i ∈ c '' Icc 0 1 ∧ q i ∈ c '' Icc 0 1
  have hS : S.Nonempty := hex.imp fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => b i - a i) hS
  obtain ⟨hpi, hqi⟩ := (Finset.mem_filter.1 hi).2
  refine ⟨i, a i, b i, ha i hpi hqi, hb i hpi hqi, hab i hpi hqi, heq i hpi hqi, ?_⟩
  have hIcc : Icc (a i) (b i) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (ha i hpi hqi).1 (hb i hpi hqi).2
  have hA : IsArc (c '' Icc (a i) (b i)) (c (a i)) (c (b i)) :=
    IsArc.of_Icc (hab i hpi hqi) (hc.mono hIcc) (hci.mono hIcc)
  have hAJ : c '' Icc (a i) (b i) ⊆ J := (hcJ.mono_left hIcc).image_subset
  -- the arc in the orientation of the side
  have hLi : IsArc (L i) (c (a i)) (c (b i)) := by
    rcases pair_eq_pair_iff.1 (heq i hpi hqi) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
      exact hL i
    · rw [h, h']
      exact (hL i).symm
  have hLiU : L i ⊆ inside J ∪ {c (a i), c (b i)} := (heq i hpi hqi).symm ▸ hLU i
  intro j
  have key : ∀ r t : ℂ, IsArc (L j) r t → L j ⊆ inside J ∪ {r, t} → t ∈ J →
      ({r, t} : Set ℂ) = {p j, q j} → r ∉ c '' Ioo (a i) (b i) := by
    rintro r t hrt hU ht hpair ⟨u, hu, rfl⟩
    have hu01 : u ∈ Icc (0 : ℝ) 1 := hIcc (Ioo_subset_Icc_self hu)
    have hji : j ≠ i := by
      rintro rfl
      have hmem : c u ∈ ({c (a j), c (b j)} : Set ℂ) := by
        rw [heq j hpi hqi, ← hpair]
        exact Or.inl rfl
      rcases hmem with h | h
      · exact hu.1.ne' (hci hu01 (ha j hpi hqi) h)
      · exact hu.2.ne (hci hu01 (hb j hpi hqi) h)
    have htA := hJ.right_mem_of_disjoint_crosscuts hA hAJ hLi hLiU hrt hU (hdisj hji.symm)
      (mem_image_of_mem c (Ioo_subset_Icc_self hu)) ht
    obtain ⟨v, hv, rfl⟩ := htA
    have hv' : v ∈ Ioo (a i) (b i) := by
      have hne : ∀ w, c v = c w → c w ∈ L i → False := fun w he hw =>
        (hdisj hji.symm).le_bot ⟨hw, he ▸ hrt.right_mem⟩
      exact ⟨hv.1.lt_of_ne fun he => hne (a i) (by rw [he]) hLi.left_mem,
        hv.2.lt_of_ne fun he => hne (b i) (by rw [he]) hLi.right_mem⟩
    have hpm : p j ∈ c '' Icc 0 1 ∧ q j ∈ c '' Icc 0 1 := by
      have h1 : p j ∈ ({c u, c v} : Set ℂ) := hpair ▸ Or.inl rfl
      have h2 : q j ∈ ({c u, c v} : Set ℂ) := hpair ▸ Or.inr rfl
      have hs : ({c u, c v} : Set ℂ) ⊆ c '' Icc 0 1 := insert_subset (mem_image_of_mem c hu01)
        (singleton_subset_iff.2 (mem_image_of_mem c (hIcc hv)))
      exact ⟨hs h1, hs h2⟩
    have hm := hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hpm⟩)
    have hu2 : ({c (a j), c (b j)} : Set ℂ) = {c u, c v} := (heq j hpm.1 hpm.2).trans hpair.symm
    have hain := ha j hpm.1 hpm.2
    have hbin := hb j hpm.1 hpm.2
    have hv01 := hIcc hv
    rcases pair_eq_pair_iff.1 hu2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [hci hain hu01 h, hci hbin hv01 h'] at hm
      linarith [hu.1, hv'.2]
    · rw [hci hain hv01 h, hci hbin hu01 h'] at hm
      linarith [hv'.1, hu.2]
  exact ⟨key _ _ (hL j) (hLU j) (hq j) rfl,
    key _ _ (hL j).symm (pair_comm (p j) (q j) ▸ hLU j) (hp j) (pair_comm _ _)⟩

end Jordan

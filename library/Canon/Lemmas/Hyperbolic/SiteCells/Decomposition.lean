/-
The decomposition of the future cone by the nearest of a discrete system of sites.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Cone

/-!
# Cells of a system of sites

A system of sites is a discrete family of vectors of the closed future cone, with a bound on the
smallest value of their linear forms at the points of determinant one. The points of the open cone
are sorted by the set of sites at which the smallest value is attained. With a centre chosen in
each of these cells, the site itself for a cell of one site, each point of the open cone is in
exactly one way a positive combination of the centres of an increasing chain of cells. For sites
on the light cone this is the barycentric subdivision of the Ford domains of the cusps, coned to
the cusps; for sites in the open cone, of Dirichlet domains.

## Main results

* `Hyperbolic.SiteCells.Sites.eventually_minimisers_subset`: nearby points have fewer minimisers.
* `Hyperbolic.SiteCells.Sites.isCell_singleton`: each site has a cell of its own.
* `Hyperbolic.SiteCells.Sites.Centres.exists_isRep`, `IsRep.unique`: the decomposition.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Hyperbolic.SiteCells

/-- A system of sites: nonzero vectors of the closed future cone, no one as near to a second as to
itself, such that every point has a site within the bound and a compact set only finitely many
within any bound. -/
structure Sites (ι : Type*) where
  /-- The vector of a site. -/
  site : ι → Space
  site_mem : ∀ a, site a ∈ causal
  site_ne : ∀ a, site a ≠ 0
  polar_lt : ∀ ⦃a b⦄, a ≠ b → polar (site a) (site a) < polar (site a) (site b)
  /-- The bound on the smallest value at a point of determinant one. -/
  bound : ℝ
  exists_le : ∀ x ∈ future, ∃ a, polar (site a) x ≤ bound * √(quad x)
  finite_le : ∀ D, IsCompact D → D ⊆ future → ∀ r : ℝ,
    {a | ∃ x ∈ D, polar (site a) x ≤ r}.Finite

namespace Sites

variable {ι : Type*} (S : Sites ι)

/-- The value of the linear form of a site. -/
abbrev value (a : ι) : Space →ₗ[ℝ] ℝ := polar (S.site a)

/-- The site `a` minimises the values at `x`. -/
def IsMin (x : Space) (a : ι) : Prop := ∀ t, S.value a x ≤ S.value t x

/-- At a point of the open cone only finitely many values lie below any bound. -/
theorem finite_value_le {x : Space} (hx : x ∈ future) (r : ℝ) : {a | S.value a x ≤ r}.Finite :=
  (S.finite_le {x} isCompact_singleton (singleton_subset_iff.2 hx) r).subset
    fun _ ha => ⟨x, rfl, ha⟩

/-- The values at a point of the open cone have a minimum. -/
theorem exists_isMin {x : Space} (hx : x ∈ future) : ∃ a, S.IsMin x a := by
  obtain ⟨b, -⟩ := S.exists_le x hx
  obtain ⟨a, ha, hmin⟩ := (S.finite_value_le hx (S.value b x)).exists_minimalFor
    (fun a => S.value a x) _ ⟨b, le_refl (S.value b x)⟩
  refine ⟨a, fun t => ?_⟩
  rcases le_total (S.value t x) (S.value a x) with h | h
  · exact hmin (h.trans ha) h
  · exact h

/-- A minimum obeys the bound. -/
theorem IsMin.le_bound {S : Sites ι} {x : Space} {a : ι} (h : S.IsMin x a) (hx : x ∈ future) :
    S.value a x ≤ S.bound * √(quad x) := by
  obtain ⟨b, hb⟩ := S.exists_le x hx
  exact (h b).trans hb

/-- The minimising sites of a point of the open cone form a finite set. -/
theorem finite_isMin {x : Space} (hx : x ∈ future) : {a | S.IsMin x a}.Finite :=
  (S.finite_value_le hx _).subset fun _ ha => IsMin.le_bound ha hx

open Classical in
/-- The set of the minimising sites, empty where it would be infinite. -/
def minimisers (x : Space) : Finset ι :=
  if h : {a | S.IsMin x a}.Finite then h.toFinset else ∅

/-- Membership in the set of minimisers. -/
theorem mem_minimisers {x : Space} (hx : x ∈ future) {a : ι} :
    a ∈ S.minimisers x ↔ S.IsMin x a := by
  rw [minimisers, dif_pos (S.finite_isMin hx)]
  simp

/-- There is a minimiser at each point of the open cone. -/
theorem minimisers_nonempty {x : Space} (hx : x ∈ future) : (S.minimisers x).Nonempty :=
  let ⟨a, ha⟩ := S.exists_isMin hx
  ⟨a, (S.mem_minimisers hx).2 ha⟩

/-- Near a point of the open cone all minimisers are minimisers of the point. -/
theorem eventually_minimisers_subset {x : Space} (hx : x ∈ future) :
    ∀ᶠ y in 𝓝 x, S.minimisers y ⊆ S.minimisers x := by
  obtain ⟨D, hD, hxD, hDf⟩ := exists_compact_subset isOpen_future hx
  obtain ⟨b, hb⟩ := S.exists_isMin hx
  have hfin := S.finite_le D hD hDf (S.value b x + 1)
  have h₁ : ∀ᶠ y in 𝓝 x, S.value b y < S.value b x + 1 :=
    (continuous_polar _).continuousAt.eventually_lt_const (lt_add_one _)
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ t ∈ hfin.toFinset,
      ¬ S.IsMin x t → S.value b y < S.value t y := by
    refine (Finset.eventually_all _).2 fun t _ => ?_
    by_cases ht : S.IsMin x t
    · exact Eventually.of_forall fun _ h => absurd ht h
    · refine ((continuous_polar (S.site b)).continuousAt.eventually_lt
        (continuous_polar (S.site t)).continuousAt ?_).mono fun _ h _ => h
      refine lt_of_le_of_ne (hb t) fun he => ht fun u => ?_
      have he' : S.value b x = S.value t x := he
      exact he' ▸ hb u
  filter_upwards [h₁, h₂, mem_interior_iff_mem_nhds.1 hxD] with y hy₁ hy₂ hyD t ht
  have hty := (S.mem_minimisers (hDf hyD)).1 ht
  refine (S.mem_minimisers hx).2 (by_contra fun hcon => ?_)
  exact (hty b).not_gt (hy₂ t (hfin.mem_toFinset.2 ⟨y, hyD, (hty b).trans hy₁.le⟩) hcon)

/-- A finite set of sites is a cell: it is the set of minimisers at some point. -/
def IsCell (A : Finset ι) : Prop := ∃ x ∈ future, S.minimisers x = A

/-- The minimisers at a point form a cell. -/
theorem isCell_minimisers {x : Space} (hx : x ∈ future) : S.IsCell (S.minimisers x) :=
  ⟨x, hx, rfl⟩

/-- A cell is not empty. -/
theorem IsCell.nonempty {S : Sites ι} {A : Finset ι} (h : S.IsCell A) : A.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := h
  exact S.minimisers_nonempty hx

/-- The minimisers do not change under positive scalings. -/
theorem minimisers_smul {c : ℝ} (hc : 0 < c) {x : Space} (hx : x ∈ future) :
    S.minimisers (c • x) = S.minimisers x := by
  ext a
  simp [S.mem_minimisers hx, S.mem_minimisers (smul_mem_future hc hx), IsMin,
    mul_le_mul_iff_right₀ hc]

/-- Far out towards a site it alone minimises. -/
theorem eventually_minimisers_add_smul_site (a : ι) {x₀ : Space} (hx₀ : x₀ ∈ future) :
    ∀ᶠ μ : ℝ in atTop, S.minimisers (x₀ + μ • S.site a) = {a} := by
  have hfin := S.finite_value_le hx₀ (S.value a x₀)
  have hev : ∀ᶠ μ : ℝ in atTop, ∀ t ∈ hfin.toFinset,
      t ≠ a → S.value a x₀ + μ * S.value a (S.site a) <
        S.value t x₀ + μ * S.value t (S.site a) := by
    refine (Finset.eventually_all _).2 fun t _ => ?_
    by_cases ht : t = a
    · exact Eventually.of_forall fun _ h => absurd ht h
    · have hpos : 0 < S.value t (S.site a) - S.value a (S.site a) :=
        sub_pos.2 ((S.polar_lt (Ne.symm ht)).trans_eq (polar_comm _ _))
      filter_upwards [eventually_gt_atTop
        ((S.value a x₀ - S.value t x₀) / (S.value t (S.site a) - S.value a (S.site a)))]
        with μ hμ _
      rw [div_lt_iff₀ hpos] at hμ
      linarith
  filter_upwards [hev, eventually_ge_atTop 0] with μ hμ hμ0
  have hy : x₀ + μ • S.site a ∈ future :=
    add_mem_future hx₀ (smul_mem_causal hμ0 (S.site_mem a))
  have hlt : ∀ t, t ≠ a →
      S.value a (x₀ + μ • S.site a) < S.value t (x₀ + μ • S.site a) := by
    intro t ht
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases h : S.value t x₀ ≤ S.value a x₀
    · exact hμ t (hfin.mem_toFinset.2 h) ht
    · have := mul_le_mul_of_nonneg_left
        ((S.polar_lt (Ne.symm ht)).trans_eq (polar_comm _ _)).le hμ0
      show S.value a x₀ + μ * S.value a (S.site a) < S.value t x₀ + μ * S.value t (S.site a)
      simp only [value] at h ⊢
      linarith
  ext t
  rw [S.mem_minimisers hy, Finset.mem_singleton]
  refine ⟨fun h => by_contra fun ht => (h a).not_gt (hlt t ht), ?_⟩
  rintro rfl u
  rcases eq_or_ne u t with rfl | hu
  exacts [le_rfl, (hlt u hu).le]

/-- Every site has a cell of its own: it alone minimises far out towards the site. -/
theorem isCell_singleton (a : ι) : S.IsCell {a} := by
  have hx₀ : ((1, 1, 0) : Space) ∈ future := ⟨one_pos, by simp [quad]⟩
  obtain ⟨μ, hμ, hμ0⟩ :=
    ((S.eventually_minimisers_add_smul_site a hx₀).and (eventually_ge_atTop 0)).exists
  exact ⟨_, add_mem_future hx₀ (smul_mem_causal hμ0 (S.site_mem a)), hμ⟩

/-- Distinct sites have distinct vectors. -/
theorem site_injective : Function.Injective S.site := fun a b h =>
  by_contra fun hne => (S.polar_lt hne).ne (by rw [h])

/-- The subspace on which the values of the sites of a set agree. -/
def cellSpace (A : Finset ι) : Submodule ℝ Space :=
  ⨅ a ∈ A, ⨅ b ∈ A, LinearMap.ker (S.value a - S.value b)

/-- Membership in the subspace of agreement. -/
theorem mem_cellSpace {A : Finset ι} {x : Space} :
    x ∈ S.cellSpace A ↔ ∀ a ∈ A, ∀ b ∈ A, S.value a x = S.value b x := by
  simp [cellSpace, sub_eq_zero]

/-- A choice of centres of the cells, the site itself for the cell of one site. -/
structure Centres where
  /-- The centre of a cell. -/
  centre : Finset ι → Space
  centre_singleton : ∀ a, centre {a} = S.site a
  centre_spec : ∀ A, S.IsCell A → 1 < A.card → centre A ∈ future ∧ S.minimisers (centre A) = A

/-- Centres exist. -/
theorem nonempty_centres : Nonempty S.Centres := by
  classical
  refine ⟨⟨fun A => if h : ∃ a, A = {a} then S.site h.choose else
    if h' : S.IsCell A then h'.choose else 0, fun a => ?_, fun A hA h1 => ?_⟩⟩
  · have h : ∃ b, ({a} : Finset ι) = {b} := ⟨a, rfl⟩
    simp only [dif_pos h]
    exact congrArg S.site (Finset.singleton_inj.1 h.choose_spec).symm
  · have h : ¬ ∃ a, A = {a} := by
      rintro ⟨a, rfl⟩
      simp at h1
    simp only [dif_neg h, dif_pos hA]
    exact hA.choose_spec

namespace Centres

variable {S} (C : S.Centres)

/-- A cell has one site or its centre lies in the open cone. -/
theorem singleton_or_mem_future {A : Finset ι} (hA : S.IsCell A) :
    (∃ a, A = {a}) ∨ (C.centre A ∈ future ∧ S.minimisers (C.centre A) = A) := by
  rcases (Nat.one_le_iff_ne_zero.2 (Finset.card_pos.2 hA.nonempty).ne').eq_or_lt with h | h
  · exact Or.inl (Finset.card_eq_one.1 h.symm)
  · exact Or.inr (C.centre_spec A hA h)

/-- Centres lie in the closed cone and are not zero. -/
theorem centre_mem_causal {A : Finset ι} (hA : S.IsCell A) :
    C.centre A ∈ causal ∧ C.centre A ≠ 0 := by
  rcases C.singleton_or_mem_future hA with ⟨a, rfl⟩ | h
  · rw [C.centre_singleton]
    exact ⟨S.site_mem a, S.site_ne a⟩
  · exact ⟨future_subset_causal h.1, fun h0 => zero_notMem_future (h0 ▸ h.1)⟩

/-- At a centre the sites of the cell are the minimisers, strictly. -/
theorem value_centre_lt {A : Finset ι} (hA : S.IsCell A) {a t : ι} (ha : a ∈ A) (ht : t ∉ A) :
    S.value a (C.centre A) < S.value t (C.centre A) := by
  rcases C.singleton_or_mem_future hA with ⟨b, rfl⟩ | h
  · rw [Finset.mem_singleton] at ha ht
    subst ha
    rw [C.centre_singleton]
    exact (S.polar_lt (Ne.symm ht)).trans_eq (polar_comm _ _)
  · have hmin := (S.mem_minimisers h.1).1 (h.2.symm ▸ ha)
    exact lt_of_le_of_ne (hmin t) fun he => ht (h.2 ▸ (S.mem_minimisers h.1).2 fun u =>
      (he ▸ hmin u : polar (S.site t) (C.centre A) ≤ _))

/-- At a centre the values of the sites of the cell agree. -/
theorem centre_mem_cellSpace {A : Finset ι} (hA : S.IsCell A) :
    C.centre A ∈ S.cellSpace A := by
  refine S.mem_cellSpace.2 fun a ha b hb => ?_
  rcases C.singleton_or_mem_future hA with ⟨c, rfl⟩ | h
  · rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
  · exact le_antisymm ((S.mem_minimisers h.1).1 (h.2.symm ▸ ha) b)
      ((S.mem_minimisers h.1).1 (h.2.symm ▸ hb) a)

/-- At a centre the sites of the cell are minimisers. -/
theorem value_centre_le {A : Finset ι} (hA : S.IsCell A) {a : ι} (ha : a ∈ A) (t : ι) :
    S.value a (C.centre A) ≤ S.value t (C.centre A) := by
  by_cases ht : t ∈ A
  · exact (S.mem_cellSpace.1 (C.centre_mem_cellSpace hA) a ha t ht).le
  · exact (C.value_centre_lt hA ha ht).le

/-- The subspaces of agreement decrease strictly along inclusions of cells. -/
theorem cellSpace_lt (C : S.Centres) {A B : Finset ι} (hA : S.IsCell A) (hAB : A ⊂ B) :
    S.cellSpace B < S.cellSpace A := by
  refine lt_of_le_of_ne (fun x hx => S.mem_cellSpace.2 fun a ha b hb =>
    S.mem_cellSpace.1 hx a (hAB.subset ha) b (hAB.subset hb)) fun he => ?_
  obtain ⟨b, hbB, hbA⟩ := Finset.exists_of_ssubset hAB
  obtain ⟨a, ha⟩ := hA.nonempty
  exact (C.value_centre_lt hA ha hbA).ne
    (S.mem_cellSpace.1 (he ▸ C.centre_mem_cellSpace hA) a (hAB.subset ha) b hbB)

/-- The vector `y` is the combination with the positive weights `w` of the centres of the chain
of cells `σ`. -/
structure IsRep (σ : Finset (Finset ι)) (w : Finset ι → ℝ) (y : Space) : Prop where
  nonempty : σ.Nonempty
  isCell : ∀ A ∈ σ, S.IsCell A
  chain : ∀ A ∈ σ, ∀ B ∈ σ, A ⊆ B ∨ B ⊆ A
  pos : ∀ A ∈ σ, 0 < w A
  sum_eq : ∑ A ∈ σ, w A • C.centre A = y

variable {C}

/-- A chain of sets has a least member. -/
theorem exists_least {σ : Finset (Finset ι)} (hne : σ.Nonempty)
    (hch : ∀ A ∈ σ, ∀ B ∈ σ, A ⊆ B ∨ B ⊆ A) : ∃ A ∈ σ, ∀ B ∈ σ, A ⊆ B := by
  obtain ⟨A, hA, hmin⟩ := σ.exists_min_image Finset.card hne
  refine ⟨A, hA, fun B hB => ?_⟩
  rcases hch A hA B hB with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin B hB)).symm.subset

/-- A positive combination of centres of cells of several sites lies in the open cone. -/
theorem sum_mem_future {σ : Finset (Finset ι)} {w : Finset ι → ℝ} (hne : σ.Nonempty)
    (h : ∀ A ∈ σ, C.centre A ∈ future ∧ 0 < w A) : ∑ A ∈ σ, w A • C.centre A ∈ future := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton A =>
    obtain ⟨h₁, h₂⟩ := h A (by simp)
    simpa using smul_mem_future h₂ h₁
  | cons A t hA ht ih =>
    rw [Finset.sum_cons]
    obtain ⟨h₁, h₂⟩ := h A (Finset.mem_cons_self A t)
    exact add_mem_future (smul_mem_future h₂ h₁)
      (future_subset_causal (ih fun B hB => h B (Finset.mem_cons_of_mem hB)))

/-- A member above the least one of a chain has several sites, so its centre is in the open
cone. -/
theorem centre_mem_future_of_ssubset {A B : Finset ι} (hA : S.IsCell A) (hB : S.IsCell B)
    (h : A ⊂ B) : C.centre B ∈ future :=
  (C.centre_spec B hB
    ((Nat.one_le_iff_ne_zero.2 (Finset.card_pos.2 hA.nonempty).ne').trans_lt
      (Finset.card_lt_card h))).1

/-- The minimisers of a represented point are the least member of its chain. -/
theorem IsRep.minimisers_eq {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {y : Space}
    (h : C.IsRep σ w y) (hy : y ∈ future) {A : Finset ι} (hA : A ∈ σ)
    (hle : ∀ B ∈ σ, A ⊆ B) : S.minimisers y = A := by
  have hval : ∀ t, S.value t y = ∑ B ∈ σ, w B * S.value t (C.centre B) := fun t => by
    rw [← h.sum_eq, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hmin : ∀ a ∈ A, S.IsMin y a := fun a ha t => by
    rw [hval, hval]
    exact Finset.sum_le_sum fun B hB => mul_le_mul_of_nonneg_left
      (C.value_centre_le (h.isCell B hB) (hle B hB ha) t) (h.pos B hB).le
  obtain ⟨a, ha⟩ := (h.isCell A hA).nonempty
  ext t
  refine ⟨fun ht => by_contra fun htA => ?_, fun ht => (S.mem_minimisers hy).2 (hmin t ht)⟩
  have hlt : S.value a y < S.value t y := by
    rw [hval, hval]
    exact Finset.sum_lt_sum (fun B hB => mul_le_mul_of_nonneg_left
      (C.value_centre_le (h.isCell B hB) (hle B hB ha) t) (h.pos B hB).le)
      ⟨A, hA, mul_lt_mul_of_pos_left (C.value_centre_lt (h.isCell A hA) ha htA) (h.pos A hA)⟩
  exact ((S.mem_minimisers hy).1 ht a).not_gt hlt

/-- The rest of a represented point, the least member removed, is not a larger multiple of that
member's centre plus a combination of centres above it. -/
theorem weight_le_weight {σ σ' : Finset (Finset ι)} {w w' : Finset ι → ℝ} {y : Space}
    (h : C.IsRep σ w y) (h' : C.IsRep σ' w' y) {A : Finset ι} (hA : A ∈ σ) (hA' : A ∈ σ')
    (hle : ∀ B ∈ σ, A ⊆ B) (hle' : ∀ B ∈ σ', A ⊆ B) : w' A ≤ w A := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hc := C.centre_mem_causal (h.isCell A hA)
  have heq : ∑ B ∈ σ.erase A, w B • C.centre B =
      (w' A - w A) • C.centre A + ∑ B ∈ σ'.erase A, w' B • C.centre B := by
    have e := h.sum_eq.trans h'.sum_eq.symm
    rw [← Finset.add_sum_erase _ _ hA, ← Finset.add_sum_erase _ _ hA'] at e
    rw [sub_smul]
    linear_combination (norm := module) e
  rcases (σ.erase A).eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty] at heq
    have hrest : ∑ B ∈ σ'.erase A, w' B • C.centre B ∈ causal :=
      Finset.sum_induction _ (· ∈ causal) (fun _ _ => add_mem_causal) ⟨le_rfl, le_rfl,
        by simp [quad]⟩
        fun B hB => smul_mem_causal (h'.pos B (Finset.mem_of_mem_erase hB)).le
          (C.centre_mem_causal (h'.isCell B (Finset.mem_of_mem_erase hB))).1
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x : Space => x.2.1) heq
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at h1 h2
    have e1 := mul_nonneg (sub_pos.2 hlt).le hc.1.1
    have e2 := mul_nonneg (sub_pos.2 hlt).le hc.1.2.1
    have c1 : (C.centre A).1 = 0 := (mul_eq_zero.1
      (by linarith [hrest.1] : (w' A - w A) * (C.centre A).1 = 0)).resolve_left (sub_pos.2 hlt).ne'
    have c2 : (C.centre A).2.1 = 0 := (mul_eq_zero.1
      (by linarith [hrest.2.1] : (w' A - w A) * (C.centre A).2.1 = 0)).resolve_left
        (sub_pos.2 hlt).ne'
    have hq := hc.1.2.2
    rw [quad, c1, zero_mul, zero_sub, neg_nonneg] at hq
    exact hc.2 (Prod.ext c1 (Prod.ext c2
      (Complex.normSq_eq_zero.1 (le_antisymm hq (Complex.normSq_nonneg _)))))
  · obtain ⟨A₁, hA₁, hle₁⟩ := exists_least he fun B hB B' hB' =>
      h.chain B (Finset.mem_of_mem_erase hB) B' (Finset.mem_of_mem_erase hB')
    have hss : A ⊂ A₁ := (hle A₁ (Finset.mem_of_mem_erase hA₁)).ssubset_of_ne
      (Finset.ne_of_mem_erase hA₁).symm
    obtain ⟨b, hbA₁, hbA⟩ := Finset.exists_of_ssubset hss
    obtain ⟨a, ha⟩ := (h.isCell A hA).nonempty
    have hl : S.value a (∑ B ∈ σ.erase A, w B • C.centre B) =
        S.value b (∑ B ∈ σ.erase A, w B • C.centre B) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun B hB => congrArg (w B * ·) ?_
      exact S.mem_cellSpace.1 (C.centre_mem_cellSpace (h.isCell B (Finset.mem_of_mem_erase hB)))
        a (hle B (Finset.mem_of_mem_erase hB) ha) b (hle₁ B hB hbA₁)
    rw [heq] at hl
    simp only [map_add, map_smul, map_sum, smul_eq_mul] at hl
    have hs : ∑ B ∈ σ'.erase A, w' B * S.value a (C.centre B) ≤
        ∑ B ∈ σ'.erase A, w' B * S.value b (C.centre B) :=
      Finset.sum_le_sum fun B hB => mul_le_mul_of_nonneg_left
        (C.value_centre_le (h'.isCell B (Finset.mem_of_mem_erase hB))
          (hle' B (Finset.mem_of_mem_erase hB) ha) b) (h'.pos B (Finset.mem_of_mem_erase hB)).le
    have := mul_lt_mul_of_pos_left (C.value_centre_lt (h.isCell A hA) ha hbA) (sub_pos.2 hlt)
    simp only [value] at hl hs this
    linarith

/-- **Uniqueness**: a point of the open cone is a positive combination of the centres of a chain
of cells in at most one way. -/
theorem IsRep.unique {σ σ' : Finset (Finset ι)} {w w' : Finset ι → ℝ} {y : Space}
    (h : C.IsRep σ w y) (h' : C.IsRep σ' w' y) (hy : y ∈ future) :
    σ = σ' ∧ ∀ A ∈ σ, w A = w' A := by
  classical
  induction hn : σ.card using Nat.strong_induction_on generalizing σ σ' w w' y with
  | _ n ih =>
  obtain ⟨A, hA, hle⟩ := exists_least h.nonempty h.chain
  obtain ⟨A', hA', hle'⟩ := exists_least h'.nonempty h'.chain
  obtain rfl : A = A' :=
    (h.minimisers_eq hy hA hle).symm.trans (h'.minimisers_eq hy hA' hle')
  have hw : w A = w' A :=
    le_antisymm (weight_le_weight h' h hA' hA hle' hle) (weight_le_weight h h' hA hA' hle hle')
  set z := ∑ B ∈ σ.erase A, w B • C.centre B with hz
  have hz' : ∑ B ∈ σ'.erase A, w' B • C.centre B = z := by
    have e := h.sum_eq.trans h'.sum_eq.symm
    rw [← Finset.add_sum_erase _ _ hA, ← Finset.add_sum_erase _ _ hA', hw] at e
    exact (add_left_cancel e).symm
  have hfut : ∀ {τ : Finset (Finset ι)} {u : Finset ι → ℝ} {x : Space}, C.IsRep τ u x → A ∈ τ →
      (∀ B ∈ τ, A ⊆ B) → (τ.erase A).Nonempty →
      ∑ B ∈ τ.erase A, u B • C.centre B ∈ future ∧
        C.IsRep (τ.erase A) u (∑ B ∈ τ.erase A, u B • C.centre B) := by
    intro τ u x hr hm hl hne
    refine ⟨sum_mem_future hne fun B hB => ⟨?_, hr.pos B (Finset.mem_of_mem_erase hB)⟩, ⟨hne,
      fun B hB => hr.isCell B (Finset.mem_of_mem_erase hB),
      fun B hB B' hB' => hr.chain B (Finset.mem_of_mem_erase hB) B' (Finset.mem_of_mem_erase hB'),
      fun B hB => hr.pos B (Finset.mem_of_mem_erase hB), rfl⟩⟩
    exact centre_mem_future_of_ssubset (hr.isCell A hm) (hr.isCell B (Finset.mem_of_mem_erase hB))
      ((hl B (Finset.mem_of_mem_erase hB)).ssubset_of_ne (Finset.ne_of_mem_erase hB).symm)
  have hboth : σ.erase A = σ'.erase A ∧ ∀ B ∈ σ.erase A, w B = w' B := by
    rcases (σ.erase A).eq_empty_or_nonempty with he | he <;>
      rcases (σ'.erase A).eq_empty_or_nonempty with he' | he'
    · exact ⟨he.trans he'.symm, by simp [he]⟩
    · exact absurd (hz' ▸ (hfut h' hA' hle' he').1)
        (by simp [hz, he, zero_notMem_future])
    · exact absurd (hfut h hA hle he).1 (by rw [← hz, ← hz', he']; simp [zero_notMem_future])
    · obtain ⟨hzf, hr⟩ := hfut h hA hle he
      obtain ⟨-, hr'⟩ := hfut h' hA' hle' he'
      rw [hz'] at hr'
      exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hA) hr hr' hzf rfl
  refine ⟨?_, fun B hB => ?_⟩
  · rw [← Finset.insert_erase hA, ← Finset.insert_erase hA', hboth.1]
  · rcases eq_or_ne B A with rfl | hne
    exacts [hw, hboth.2 B (Finset.mem_erase.2 ⟨hne, hB⟩)]

variable (C)

/-- **Existence**: a point of the open cone is a positive combination of the centres of a chain
of cells. -/
theorem exists_isRep {y : Space} (hy : y ∈ future) : ∃ σ w, C.IsRep σ w y := by
  classical
  induction hn : Module.finrank ℝ (S.cellSpace (S.minimisers y)) using Nat.strong_induction_on
    generalizing y with
  | _ n ih =>
  set A := S.minimisers y with hAdef
  have hA : S.IsCell A := S.isCell_minimisers hy
  set c := C.centre A with hcdef
  obtain ⟨hc, hc0⟩ := C.centre_mem_causal hA
  set T : Set ℝ := {μ | 0 ≤ μ ∧ y - μ • c ∈ causal ∧
    ∀ a ∈ A, S.value a (y - μ • c) ≤ S.bound * √(quad (y - μ • c)) ∧
      ∀ t, S.value a (y - μ • c) ≤ S.value t (y - μ • c)} with hT
  have hT0 : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using future_subset_causal hy, fun a ha => by
    have := (S.mem_minimisers hy).1 ha
    simpa using ⟨this.le_bound hy, this⟩⟩
  have hcpos : 0 < c.1 + c.2.1 := by
    by_contra hle
    have h1 : c.1 = 0 := by linarith [hc.1, hc.2.1]
    have h2 : c.2.1 = 0 := by linarith [hc.1, hc.2.1]
    have hq := hc.2.2
    rw [quad, h1, zero_mul, zero_sub, neg_nonneg] at hq
    exact hc0 (Prod.ext h1 (Prod.ext h2
      (Complex.normSq_eq_zero.1 (le_antisymm hq (Complex.normSq_nonneg _)))))
  have hTb : BddAbove T := ⟨(y.1 + y.2.1) / (c.1 + c.2.1), fun μ hμ => by
    rw [le_div_iff₀ hcpos]
    have h1 := hμ.2.1.1
    have h2 := hμ.2.1.2.1
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      sub_nonneg] at h1 h2
    linarith⟩
  have hcont : Continuous fun μ : ℝ => y - μ • c := by fun_prop
  have hTc : IsClosed T := by
    simp only [hT, ofPred_and, ofPred_forall]
    refine (isClosed_le continuous_const continuous_id).inter
      ((isClosed_causal.preimage hcont).inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
        (isClosed_le ((continuous_polar _).comp hcont)
          (continuous_const.mul ((continuous_quad.comp hcont).sqrt))).inter
        (isClosed_iInter fun t => isClosed_le ((continuous_polar _).comp hcont)
          ((continuous_polar _).comp hcont))))
  obtain ⟨hμ0, hzc, hmin⟩ := hTc.csSup_mem ⟨0, hT0⟩ hTb
  set μ := sSup T with hμdef
  set z := y - μ • c with hz
  have hyz : y = μ • c + z := by rw [hz]; abel
  have hcA := C.centre_mem_cellSpace hA
  have hzA : z ∈ S.cellSpace A := S.mem_cellSpace.2 fun a ha b hb =>
    le_antisymm ((hmin a ha).2 b) ((hmin b hb).2 a)
  by_cases hz0 : z = 0
  · refine ⟨{A}, fun _ => μ, ⟨Finset.singleton_nonempty A, by simpa using hA, by simp, ?_, ?_⟩⟩
    · refine fun B _ => lt_of_le_of_ne hμ0 fun h => zero_notMem_future ?_
      rw [hyz, hz0, ← h] at hy
      simpa using hy
    · rw [Finset.sum_singleton, hyz, hz0, add_zero, hcdef]
  have hzf : z ∈ future := by
    by_contra hzn
    have hq : quad z = 0 := quad_eq_zero_of_mem_causal hzc hzn
    have hval : ∀ a ∈ A, S.value a z = 0 := fun a ha =>
      le_antisymm (by simpa [hq] using (hmin a ha).1) (polar_nonneg (S.site_mem a) hzc)
    obtain ⟨a, ha⟩ := hA.nonempty
    obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_polar_eq_zero hzc (S.site_mem a) (S.site_ne a) (hval a ha)
    have hρ0 : ρ ≠ 0 := by rintro rfl; exact hz0 (by simpa using hρ.symm)
    have hAs : A = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha,
      fun b hb => by_contra fun hba => by
      have h1 : ρ * S.value b (S.site a) = 0 := by
        have := hval b hb
        rwa [← hρ, map_smul, smul_eq_mul] at this
      have h2 : polar (S.site b) (S.site b) < polar (S.site b) (S.site a) := S.polar_lt hba
      rw [polar_self] at h2
      have := (mul_eq_zero.1 h1).resolve_left hρ0
      simp only [value] at this
      linarith [(S.site_mem b).2.2]⟩
    have hy' : y = (μ + ρ) • S.site a := by
      rw [add_smul, hρ, hyz, hcdef, hAs, C.centre_singleton]
    have hqa : quad (S.site a) = 0 := by
      rw [← hρ, quad_smul] at hq
      exact (mul_eq_zero.1 hq).resolve_left (pow_ne_zero 2 hρ0)
    exact hy.2.ne' (by rw [hy', quad_smul, hqa, mul_zero])
  have hsub : A ⊆ S.minimisers z := fun a ha => (S.mem_minimisers hzf).2 (hmin a ha).2
  have hssub : A ⊂ S.minimisers z := by
    refine hsub.ssubset_of_ne fun he => ?_
    have hev : ∀ᶠ ε : ℝ in 𝓝 0, z - ε • c ∈ future ∧ S.minimisers (z - ε • c) ⊆ A := by
      have ht : Tendsto (fun ε : ℝ => z - ε • c) (𝓝 0) (𝓝 z) := by
        have : Continuous fun ε : ℝ => z - ε • c := by fun_prop
        simpa using this.tendsto 0
      exact (ht.eventually (isOpen_future.mem_nhds hzf)).and
        (he ▸ ht.eventually (S.eventually_minimisers_subset hzf))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨hf, hs⟩ := hball (show dist (δ / 2) 0 < δ by
      rw [Real.dist_0_eq_abs, abs_of_pos (by linarith)]; linarith)
    have hmem : μ + δ / 2 ∈ T := by
      have e : y - (μ + δ / 2) • c = z - (δ / 2) • c := by rw [hz]; module
      refine ⟨by linarith, by rw [e]; exact future_subset_causal hf, fun a ha => ?_⟩
      rw [e]
      obtain ⟨b, hb⟩ := S.minimisers_nonempty hf
      have hbmin := (S.mem_minimisers hf).1 hb
      have hab : S.value a (z - (δ / 2) • c) = S.value b (z - (δ / 2) • c) :=
        S.mem_cellSpace.1 (Submodule.sub_mem _ hzA (Submodule.smul_mem _ _ hcA)) a ha b (hs hb)
      exact ⟨hab.le.trans (hbmin.le_bound hf), fun t => hab.le.trans (hbmin t)⟩
    linarith [le_csSup hTb hmem, hμdef]
  have hμpos : 0 < μ := lt_of_le_of_ne hμ0 fun h => hssub.ne (by rw [hz, ← h, zero_smul, sub_zero])
  obtain ⟨σ, w, hr⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt (C.cellSpace_lt hA hssub))
    hzf rfl
  obtain ⟨A₁, hA₁, hle₁⟩ := exists_least hr.nonempty hr.chain
  have habove : ∀ B ∈ σ, A ⊂ B := fun B hB =>
    hssub.trans_subset ((hr.minimisers_eq hzf hA₁ hle₁).symm ▸ hle₁ B hB)
  have hnot : A ∉ σ := fun h => (habove A h).ne rfl
  refine ⟨insert A σ, Function.update w A μ, ⟨Finset.insert_nonempty A σ, ?_, ?_, ?_, ?_⟩⟩
  · exact fun B hB => (Finset.mem_insert.1 hB).elim (fun h => h ▸ hA) (hr.isCell B)
  · intro B hB B' hB'
    rcases Finset.mem_insert.1 hB with rfl | hB <;> rcases Finset.mem_insert.1 hB' with rfl | hB'
    exacts [.inl subset_rfl, .inl (habove B' hB').subset, .inr (habove B hB).subset,
      hr.chain B hB B' hB']
  · intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (fun h => hnot (by rw [← h]; exact hB))]
      exact hr.pos B hB
  · rw [Finset.sum_insert hnot, Function.update_self, hyz, hcdef]
    refine congrArg _ ((Finset.sum_congr rfl fun B hB => ?_).trans hr.sum_eq)
    rw [Function.update_of_ne (fun h => hnot (by rw [← h]; exact hB))]

end Centres

end Sites

end Hyperbolic.SiteCells

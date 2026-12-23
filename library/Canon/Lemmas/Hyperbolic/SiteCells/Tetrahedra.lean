/-
The chains of four cells of a system of sites: local finiteness, covering, adjacency.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Decomposition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The tetrahedra of a system of sites

The chains of cells with four members span tetrahedral cones. These are locally finite in the
open cone and cover it, every chain is part of one of them, and every chain of three cells is part
of exactly two.

## Main results

* `Hyperbolic.SiteCells.Sites.Centres.linearIndependent_centre`, `card_le_four`
* `Hyperbolic.SiteCells.Sites.Centres.exists_finite_eventually_mem`: local finiteness.
* `Hyperbolic.SiteCells.Sites.Centres.exists_mem_coneOn`: the tetrahedral cones cover the cone.
* `Hyperbolic.SiteCells.Sites.Centres.IsChainOfCells.exists_superset`: every chain is part of a
  chain of four.
* `Hyperbolic.SiteCells.Sites.Centres.exists_two_completions`: exactly two tetrahedra at a face.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Hyperbolic.SiteCells

/-- A vector of the closed cone with positive determinant lies in the open cone. -/
theorem mem_future_of_quad_pos {x : Space} (hx : x ∈ causal) (h : 0 < quad x) : x ∈ future :=
  by_contra fun hn => h.ne' (quad_eq_zero_of_mem_causal hx hn)

/-- The points of the closed cone at which the form of a point of the open cone is bounded form a
compact set. -/
theorem isCompact_polar_le {P : Space} (hP : P ∈ future) (r : ℝ) :
    IsCompact {x | x ∈ causal ∧ polar P x ≤ r} := by
  obtain ⟨c, hc, hPc⟩ : ∃ c : ℝ, 0 < c ∧ P - c • ((1, 1, 0) : Space) ∈ future := by
    have h : Continuous fun c : ℝ => P - c • ((1, 1, 0) : Space) := by fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((isOpen_future.preimage h).mem_nhds
      (show (0 : ℝ) ∈ (fun c : ℝ => P - c • ((1, 1, 0) : Space)) ⁻¹' future by
        show P - (0 : ℝ) • ((1, 1, 0) : Space) ∈ future
        rwa [zero_smul, sub_zero]))
    exact ⟨ε / 2, by linarith, hball (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (by linarith)]; linarith)⟩
  refine (isCompact_le ((|r| / c) • ((1, 1, 0) : Space))).of_isClosed_subset
    (isClosed_causal.inter (isClosed_le (continuous_polar P) continuous_const)) ?_
  rintro x ⟨hx, hxr⟩
  refine ⟨hx, ?_⟩
  have h := polar_nonneg (future_subset_causal hPc) hx
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
  have hs : x.1 + x.2.1 ≤ |r| / c := by
    rw [le_div_iff₀ hc]
    simp [polar_apply] at h hxr
    nlinarith [le_abs_self r]
  have h1 := hx.1
  have h2 := hx.2.1
  refine ⟨?_, ?_, ?_⟩
  · simp; linarith
  · simp; linarith
  · have h3 := hx.2.2
    simp [quad] at h3 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hs) ((abs_nonneg r).trans_eq' rfl |> (div_nonneg · hc.le))]

namespace Sites

variable {ι : Type*} {S : Sites ι}

/-- Only finitely many cells contain a set of sites whose vectors sum to a point of the open
cone. -/
theorem finite_cells_of_sum_mem_future (S : Sites ι) {T : Finset ι}
    (hT : ∑ a ∈ T, S.site a ∈ future) : {B | S.IsCell B ∧ T ⊆ B}.Finite := by
  set D := {x | x ∈ causal ∧ polar (∑ a ∈ T, S.site a) x ≤ T.card * S.bound} ∩ {x | quad x = 1}
    with hD
  have hDc : IsCompact D :=
    (isCompact_polar_le hT _).inter_right (isClosed_eq continuous_quad continuous_const)
  have hDf : D ⊆ future := fun x hx => mem_future_of_quad_pos hx.1.1 (by rw [hx.2]; exact one_pos)
  have hF := S.finite_le D hDc hDf S.bound
  refine (hF.toFinset.powerset.finite_toSet).subset fun B hB => ?_
  obtain ⟨⟨x, hx, rfl⟩, hTB⟩ := hB
  have hs : (0 : ℝ) < (√(quad x))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hx.2)
  set x' := (√(quad x))⁻¹ • x
  have hx' : x' ∈ future := smul_mem_future hs hx
  have hq : quad x' = 1 := by
    rw [quad_smul, inv_pow, Real.sq_sqrt hx.2.le, inv_mul_cancel₀ hx.2.ne']
  have hle : ∀ a ∈ S.minimisers x, S.value a x' ≤ S.bound := fun a ha => by
    rw [← S.minimisers_smul hs hx] at ha
    simpa [hq] using ((S.mem_minimisers hx').1 ha).le_bound hx'
  have hxD : x' ∈ D := by
    refine ⟨⟨future_subset_causal hx', ?_⟩, hq⟩
    rw [map_sum, LinearMap.sum_apply]
    simpa using Finset.sum_le_card_nsmul T _ _ fun a ha => hle a (hTB ha)
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun a ha =>
    hF.mem_toFinset.2 ⟨x', hxD, hle a ha⟩)

namespace Centres

variable {C : S.Centres}

variable (S) in
/-- A nonempty finite set of cells, each two comparable. -/
structure IsChainOfCells (σ : Finset (Finset ι)) : Prop where
  nonempty : σ.Nonempty
  isCell : ∀ A ∈ σ, S.IsCell A
  chain : ∀ A ∈ σ, ∀ B ∈ σ, A ⊆ B ∨ B ⊆ A

/-- The chain of a representation. -/
theorem IsRep.isChainOfCells {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {y : Space}
    (h : C.IsRep σ w y) : IsChainOfCells S σ :=
  ⟨h.nonempty, h.isCell, h.chain⟩

/-- A nonempty part of a chain is a chain. -/
theorem IsChainOfCells.subset {σ τ : Finset (Finset ι)} (h : IsChainOfCells S σ) (hτ : τ ⊆ σ)
    (hne : τ.Nonempty) : IsChainOfCells S τ :=
  ⟨hne, fun A hA => h.isCell A (hτ hA), fun A hA B hB => h.chain A (hτ hA) B (hτ hB)⟩

/-- A positive combination of the centres of a chain of at least two cells is in the open cone. -/
theorem IsChainOfCells.sum_mem_future {σ : Finset (Finset ι)} (h : IsChainOfCells S σ)
    {w : Finset ι → ℝ} (hw : ∀ A ∈ σ, 0 < w A) (h2 : 1 < σ.card) :
    ∑ A ∈ σ, w A • C.centre A ∈ future := by
  classical
  obtain ⟨A, hA, hle⟩ := exists_least h.nonempty h.chain
  have hne : (σ.erase A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hA]; omega
  rw [← Finset.add_sum_erase _ _ hA, add_comm]
  exact add_mem_future (Centres.sum_mem_future hne fun B hB =>
    ⟨centre_mem_future_of_ssubset (h.isCell A hA) (h.isCell B (Finset.mem_of_mem_erase hB))
      ((hle B (Finset.mem_of_mem_erase hB)).ssubset_of_ne (Finset.ne_of_mem_erase hB).symm),
      hw B (Finset.mem_of_mem_erase hB)⟩)
    (smul_mem_causal (hw A hA).le (C.centre_mem_causal (h.isCell A hA)).1)

/-- The centres of a chain of cells are linearly independent. -/
theorem linearIndependent_centre (C : S.Centres) {σ : Finset (Finset ι)}
    (h : IsChainOfCells S σ) : LinearIndependent ℝ fun A : σ => C.centre A := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rcases (Nat.one_le_iff_ne_zero.2 (Finset.card_pos.2 h.nonempty).ne').eq_or_lt with h1 | h1
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 h1.symm
    intro i
    rw [Finset.univ_unique, Finset.sum_singleton, smul_eq_zero] at hg
    rw [Subsingleton.elim i default]
    exact hg.resolve_right (C.centre_mem_causal (h.isCell _ (by simp))).2
  · set K : ℝ := 1 + ∑ A, |g A|
    have hK : ∀ A, 0 < K + g A := fun A => by
      have := Finset.single_le_sum (f := fun A => |g A|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ A)
      linarith [neg_abs_le (g A)]
    have hK0 : 0 < K := add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun A _ => abs_nonneg (g A))
    let u : Finset ι → ℝ := fun A => if hA : A ∈ σ then K + g ⟨A, hA⟩ else 0
    have hu : ∀ A ∈ σ, 0 < u A := fun A hA => by simpa [u, hA] using hK ⟨A, hA⟩
    have he : ∑ A ∈ σ, u A • C.centre A = ∑ A ∈ σ, K • C.centre A := by
      rw [← Finset.sum_coe_sort σ, ← Finset.sum_coe_sort σ (fun A => K • C.centre A)]
      rw [Finset.sum_congr rfl fun (A : σ) _ => show u A • C.centre A =
          K • C.centre A + g A • C.centre A by simp only [u, dif_pos A.2, add_smul],
        Finset.sum_add_distrib, hg, add_zero]
    have huniq := (IsRep.unique ⟨h.nonempty, h.isCell, h.chain, hu, he⟩
      ⟨h.nonempty, h.isCell, h.chain, fun _ _ => hK0, rfl⟩
      (h.sum_mem_future (fun _ _ => hK0) h1)).2
    exact fun A => by simpa [u] using huniq A A.2

/-- A chain of cells has at most four members. -/
theorem card_le_four (C : S.Centres) {σ : Finset (Finset ι)} (h : IsChainOfCells S σ) :
    σ.card ≤ 4 := by
  have := (linearIndependent_centre C h).fintype_card_le_finrank
  simpa [Complex.finrank_real_complex] using this

/-- **Local finiteness**: near a point of the open cone only finitely many chains represent. -/
theorem exists_finite_eventually_mem (C : S.Centres) {y : Space} (hy : y ∈ future) :
    ∃ 𝒮 : Set (Finset (Finset ι)), 𝒮.Finite ∧
      ∀ᶠ x in 𝓝 y, ∀ σ w, C.IsRep σ w x → σ ∈ 𝒮 := by
  classical
  obtain ⟨D, hD, hyD, hDf⟩ := exists_compact_subset isOpen_future hy
  obtain ⟨q, hq⟩ := hD.exists_bound_of_continuousOn continuous_quad.continuousOn
  set b := |S.bound| * √(|q|) with hb
  have hF₀ := S.finite_le D hD hDf b
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ hF₀.toFinset, ∀ x ∈ D, δ ≤ S.value a x := by
    have h : ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, δ ≤ S.value a x := fun a => by
      obtain ⟨x₀, hx₀, hmin⟩ := hD.exists_isMinOn ⟨y, interior_subset hyD⟩
        (continuous_polar (S.site a)).continuousOn
      exact ⟨S.value a x₀,
        (polar_pos (hDf hx₀) (S.site_mem a) (S.site_ne a)).trans_eq (polar_comm _ _),
        fun x hx => hmin hx⟩
    choose δ hδ0 hδ using h
    by_cases hne : hF₀.toFinset.Nonempty
    · exact ⟨hF₀.toFinset.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun a _ => hδ0 a,
        fun a ha x hx => (Finset.inf'_le δ ha).trans (hδ a x hx)⟩
    · exact ⟨1, one_pos, fun a ha => absurd ⟨a, ha⟩ hne⟩
  obtain ⟨R, hR⟩ := hD.exists_bound_of_continuousOn (f := id) continuousOn_id
  set Y : Space := (2 * |R|) • ((1, 1, 0) : Space)
  set D₁ := {z | z ∈ causal ∧ Y - z ∈ causal} ∩ {z | δ ≤ |S.bound| * √(quad z)}
  have hD₁ : IsCompact D₁ := (isCompact_le Y).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_quad.sqrt))
  have hD₁f : D₁ ⊆ future := fun z hz => mem_future_of_quad_pos hz.1.1 (by
    by_contra hn
    have h2 : δ ≤ |S.bound| * √(quad z) := hz.2
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hn), mul_zero] at h2
    linarith)
  obtain ⟨R₁, hR₁⟩ := hD₁.exists_bound_of_continuousOn continuous_quad.continuousOn
  have hF₁ := S.finite_le D₁ hD₁ hD₁f (|S.bound| * √(|R₁|))
  set F := hF₀.toFinset ∪ hF₁.toFinset
  set good := F.powerset.filter fun T => ∑ a ∈ T, S.site a ∈ future
  set 𝓑 : Set (Finset ι) :=
    (fun a => ({a} : Finset ι)) '' (F : Set ι) ∪ ⋃ T ∈ good, {B | S.IsCell B ∧ T ⊆ B}
  have h𝓑 : 𝓑.Finite := (F.finite_toSet.image _).union
    (good.finite_toSet.biUnion fun T hT =>
      S.finite_cells_of_sum_mem_future (Finset.mem_filter.1 hT).2)
  refine ⟨{σ | (σ : Set (Finset ι)) ⊆ 𝓑},
    h𝓑.toFinset.powerset.finite_toSet.subset fun σ hσ =>
      Finset.mem_coe.2 (Finset.mem_powerset.2 fun B hB => h𝓑.mem_toFinset.2 (hσ hB)), ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hyD] with x hxD σ w hr B hB
  have hx := hDf hxD
  obtain ⟨A, hA, hle⟩ := exists_least hr.nonempty hr.chain
  have hmin : ∀ a ∈ A, S.IsMin x a := fun a ha =>
    (S.mem_minimisers hx).1 ((hr.minimisers_eq hx hA hle).symm ▸ ha)
  have hAF : ∀ a ∈ A, a ∈ hF₀.toFinset := fun a ha => hF₀.mem_toFinset.2 ⟨x, hxD,
    ((hmin a ha).le_bound hx).trans (mul_le_mul (le_abs_self _)
      (Real.sqrt_le_sqrt ((le_abs_self _).trans ((hq x hxD).trans (le_abs_self q))))
      (Real.sqrt_nonneg _) (abs_nonneg _))⟩
  have hmem : ∀ T : Finset ι, T ⊆ F → ∑ a ∈ T, S.site a ∈ future → T ⊆ B → B ∈ 𝓑 :=
    fun T hTF hTf hTB => Or.inr (mem_iUnion₂.2
      ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTF, hTf⟩, hr.isCell B hB, hTB⟩)
  have pair : ∀ a b, a ≠ b → S.site a + S.site b ∈ future := fun a b hab =>
    mem_future_of_quad_pos (add_mem_causal (S.site_mem a) (S.site_mem b)) (by
      have h := S.polar_lt hab
      rw [polar_self] at h
      rw [quad_add]
      linarith [(S.site_mem a).2.2, (S.site_mem b).2.2])
  obtain ⟨a, ha⟩ := (hr.isCell A hA).nonempty
  have haF : a ∈ F := Finset.mem_union_left _ (hAF a ha)
  by_cases hAs : ∃ b ∈ A, b ≠ a
  · obtain ⟨b, hbA, hba⟩ := hAs
    refine hmem {a, b} ?_ ?_ ?_
    · exact Finset.insert_subset haF
        (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ (hAF b hbA)))
    · simpa [Finset.sum_pair hba.symm] using pair a b hba.symm
    · simp [Finset.insert_subset_iff, hle B hB ha, hle B hB hbA]
  push Not at hAs
  have hAeq : A = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, hAs⟩
  rcases eq_or_ne B A with rfl | hBA
  · exact Or.inl ⟨a, haF, hAeq.symm⟩
  by_cases hqa : 0 < quad (S.site a)
  · refine hmem {a} (by simpa using haF) ?_ (by simpa using hle B hB ha)
    simpa using mem_future_of_quad_pos (S.site_mem a) hqa
  have hqa0 : quad (S.site a) = 0 := le_antisymm (not_lt.1 hqa) (S.site_mem a).2.2
  have he : (σ.erase A).Nonempty := ⟨B, Finset.mem_erase.2 ⟨hBA, hB⟩⟩
  set z := ∑ B' ∈ σ.erase A, w B' • C.centre B' with hz
  have hzf : z ∈ future := Centres.sum_mem_future he fun B' hB' =>
    ⟨centre_mem_future_of_ssubset (hr.isCell A hA) (hr.isCell B' (Finset.mem_of_mem_erase hB'))
      ((hle B' (Finset.mem_of_mem_erase hB')).ssubset_of_ne (Finset.ne_of_mem_erase hB').symm),
      hr.pos B' (Finset.mem_of_mem_erase hB')⟩
  obtain ⟨A₁, hA₁, hle₁⟩ := exists_least he fun B' hB' B'' hB'' =>
    hr.chain B' (Finset.mem_of_mem_erase hB') B'' (Finset.mem_of_mem_erase hB'')
  have hrz : C.IsRep (σ.erase A) w z :=
    ⟨he, fun B' hB' => hr.isCell B' (Finset.mem_of_mem_erase hB'),
    fun B' hB' B'' hB'' => hr.chain B' (Finset.mem_of_mem_erase hB') B''
      (Finset.mem_of_mem_erase hB''),
    fun B' hB' => hr.pos B' (Finset.mem_of_mem_erase hB'), rfl⟩
  have hminz := hrz.minimisers_eq hzf hA₁ hle₁
  have hxz : x = w A • S.site a + z := by
    rw [← hr.sum_eq, ← Finset.add_sum_erase _ _ hA, hz, hAeq, C.centre_singleton]
  have haz : S.value a z = S.value a x := by
    rw [hxz, map_add, map_smul]
    have h0 : S.value a (S.site a) = 0 := by
      show polar (S.site a) (S.site a) = 0
      rw [polar_self, hqa0, mul_zero]
    rw [h0, smul_zero, zero_add]
  have hzmin : ∀ t ∈ A₁, S.IsMin z t := fun t ht => (S.mem_minimisers hzf).1 (hminz.symm ▸ ht)
  have haA₁ : a ∈ A₁ := hle A₁ (Finset.mem_of_mem_erase hA₁) ha
  have hzD : z ∈ D₁ := by
    refine ⟨⟨future_subset_causal hzf, ?_⟩, ?_⟩
    · have e : Y - z = (Y - x) + w A • S.site a := by rw [hxz]; module
      rw [e]
      refine add_mem_causal ?_ (smul_mem_causal (hr.pos A hA).le (S.site_mem a))
      have hn : ‖x‖ ≤ |R| := (hR x hxD).trans (le_abs_self R)
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hn
      obtain ⟨hn1, hn2, hn3⟩ := hn
      refine ⟨?_, ?_, ?_⟩
      · simp [Y]; linarith [le_abs_self x.1, abs_nonneg R]
      · simp [Y]; linarith [le_abs_self x.2.1, abs_nonneg R]
      · have e' : quad (Y - x) = (2 * |R| - x.1) * (2 * |R| - x.2.1) - ‖x.2.2‖ ^ 2 := by
          simp [quad, Y, Complex.sq_norm]
        rw [e']
        nlinarith [mul_le_mul (show |R| ≤ 2 * |R| - x.1 by linarith [le_abs_self x.1])
            (show |R| ≤ 2 * |R| - x.2.1 by linarith [le_abs_self x.2.1]) (abs_nonneg R)
            (by linarith [le_abs_self x.1, abs_nonneg R]),
          mul_le_mul hn3 hn3 (norm_nonneg _) (abs_nonneg R)]
    · show δ ≤ |S.bound| * √(quad z)
      exact (hδ a (hAF a ha) x hxD).trans (haz.symm.le.trans (((hzmin a haA₁).le_bound hzf).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))))
  have hA₁F : ∀ t ∈ A₁, t ∈ F := fun t ht => Finset.mem_union_right _ (hF₁.mem_toFinset.2
    ⟨z, hzD, ((hzmin t ht).le_bound hzf).trans (mul_le_mul (le_abs_self _)
      (Real.sqrt_le_sqrt ((le_abs_self _).trans ((hR₁ z hzD).trans (le_abs_self R₁))))
      (Real.sqrt_nonneg _) (abs_nonneg _))⟩)
  obtain ⟨b, hbA₁, hbA⟩ := Finset.exists_of_ssubset
    ((hle A₁ (Finset.mem_of_mem_erase hA₁)).ssubset_of_ne (Finset.ne_of_mem_erase hA₁).symm)
  have hab : a ≠ b := fun h => hbA (h ▸ ha)
  have hA₁B : A₁ ⊆ B := hle₁ B (Finset.mem_erase.2 ⟨hBA, hB⟩)
  refine hmem {a, b} ?_ (by simpa [Finset.sum_pair hab] using pair a b hab) ?_
  · exact Finset.insert_subset haF (Finset.singleton_subset_iff.2 (hA₁F b hbA₁))
  · simp [Finset.insert_subset_iff, hA₁B haA₁, hA₁B hbA₁]

variable (C) in
/-- The cone on the centres of a chain. -/
def coneOn (σ : Finset (Finset ι)) : Set Space :=
  {x | ∃ w : Finset ι → ℝ, (∀ A ∈ σ, 0 ≤ w A) ∧ ∑ A ∈ σ, w A • C.centre A = x}

/-- A nonnegative combination of the centres of a chain that lies in the open cone is represented
by the members with positive weight. -/
theorem exists_subset_isRep {σ : Finset (Finset ι)} (h : IsChainOfCells S σ) {x : Space}
    (hx : x ∈ future) (hxσ : x ∈ C.coneOn σ) : ∃ τ w, τ ⊆ σ ∧ C.IsRep τ w x := by
  classical
  obtain ⟨w, hw, rfl⟩ := hxσ
  have he : ∑ A ∈ σ.filter (fun A => 0 < w A), w A • C.centre A = ∑ A ∈ σ, w A • C.centre A :=
    Finset.sum_filter_of_ne fun A hA hne => lt_of_le_of_ne (hw A hA) fun h0 =>
      hne (by rw [← h0, zero_smul])
  have hne : (σ.filter fun A => 0 < w A).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [← he, hn, Finset.sum_empty] at hx
    exact zero_notMem_future hx
  exact ⟨_, w, Finset.filter_subset _ _, hne, fun A hA => h.isCell A
    (Finset.mem_of_mem_filter A hA),
    fun A hA B hB => h.chain A (Finset.mem_of_mem_filter A hA) B (Finset.mem_of_mem_filter B hB),
    fun A hA => (Finset.mem_filter.1 hA).2, he⟩

/-- The cone on a chain is closed. -/
theorem isClosed_coneOn (C : S.Centres) {σ : Finset (Finset ι)} (h : IsChainOfCells S σ) :
    IsClosed (C.coneOn σ) := by
  classical
  let L : (σ → ℝ) →ₗ[ℝ] Space :=
    { toFun := fun w => ∑ A : σ, w A • C.centre A
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [smul_smul, Finset.smul_sum] }
  have hinj : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw =>
    funext (Fintype.linearIndependent_iff.1 (linearIndependent_centre C h) w hw)
  have himg : C.coneOn σ = L '' {w | ∀ A, 0 ≤ w A} := by
    ext x
    refine ⟨fun ⟨w, hw, e⟩ => ⟨fun A => w A, fun A => hw A A.2, ?_⟩, ?_⟩
    · exact (Finset.sum_coe_sort σ fun A => w A • C.centre A).trans e
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun A => if hA : A ∈ σ then w ⟨A, hA⟩ else 0, fun A hA => by
        simpa [hA] using hw ⟨A, hA⟩, ?_⟩
      rw [← Finset.sum_coe_sort σ]
      simp [L]
  rw [himg]
  refine (LinearMap.isClosedEmbedding_of_injective hinj).isClosedMap _ ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun A => isClosed_le continuous_const (continuous_apply A)

/-- A representation puts its point in the cone on its chain. -/
theorem IsRep.mem_coneOn {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {y : Space}
    (h : C.IsRep σ w y) : y ∈ C.coneOn σ :=
  ⟨w, fun A hA => (h.pos A hA).le, h.sum_eq⟩

/-- **Covering**: near a point of the open cone finitely many tetrahedral cones through the point
cover. -/
theorem eventually_exists_mem_coneOn (C : S.Centres) {y : Space} (hy : y ∈ future) :
    ∀ᶠ x in 𝓝 y, ∃ τ, IsChainOfCells S τ ∧ τ.card = 4 ∧ y ∈ C.coneOn τ ∧ x ∈ C.coneOn τ := by
  classical
  obtain ⟨𝒮, h𝒮, hev⟩ := exists_finite_eventually_mem C hy
  set bad := {σ ∈ 𝒮 | IsChainOfCells S σ ∧ (σ.card ≠ 4 ∨ y ∉ C.coneOn σ)}
  have hbad : bad.Finite := h𝒮.subset fun _ h => h.1
  set small := {σ ∈ 𝒮 | IsChainOfCells S σ ∧ σ.card ≠ 4}
  set far := ⋃ σ ∈ {σ ∈ 𝒮 | IsChainOfCells S σ ∧ y ∉ C.coneOn σ}, C.coneOn σ
  have hfar : IsClosed far :=
    (h𝒮.subset fun _ h => h.1).isClosed_biUnion fun σ hσ => isClosed_coneOn C hσ.2.1
  have hyfar : y ∉ far := by
    simp only [far, mem_iUnion]
    rintro ⟨σ, ⟨-, -, hn⟩, hm⟩
    exact hn hm
  obtain ⟨U, hU, hUo, hyU⟩ :=
    mem_nhds_iff.1
      (hev.and ((isOpen_future.mem_nhds hy) |>
        (Filter.inter_mem · (hfar.isOpen_compl.mem_nhds hyfar))))
  have key : ∀ x ∈ U, ∀ σ w, C.IsRep σ w x → σ.card = 4 → y ∈ C.coneOn σ := by
    intro x hx σ w hr _
    by_contra hn
    exact (hU hx).2.2 (mem_iUnion₂.2 ⟨σ, ⟨(hU hx).1 σ w hr, hr.isChainOfCells, hn⟩, hr.mem_coneOn⟩)
  have hsmall : (interior (⋃ σ ∈ small, C.coneOn σ)) = ∅ := by
    have hf : small.Finite := h𝒮.subset fun _ h => h.1
    have hsub : ∀ σ ∈ small, C.coneOn σ ⊆ (Submodule.span ℝ (C.centre '' σ) : Set Space) := by
      rintro σ - x ⟨w, -, rfl⟩
      exact Submodule.sum_mem _ fun A hA =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, hA, rfl⟩)
    refine Set.subset_eq_empty (interior_mono (iUnion₂_mono hsub)) ?_
    have hclosed : ∀ σ : Finset (Finset ι),
        IsClosed (Submodule.span ℝ (C.centre '' σ) : Set Space) := fun σ =>
      Submodule.closed_of_finiteDimensional _
    have hnone : ∀ σ ∈ small,
        interior (Submodule.span ℝ (C.centre '' σ) : Set Space) = ∅ := fun σ hσ => by
      by_contra hne
      have htop := Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.2 hne)
      have h4 : Module.finrank ℝ Space ≤ σ.card := by
        rw [← finrank_top, ← htop, ← Finset.coe_image]
        exact (finrank_span_finset_le_card _).trans Finset.card_image_le
      simp [Complex.finrank_real_complex] at h4
      exact hσ.2.2 (le_antisymm (card_le_four C hσ.2.1) h4)
    refine Set.Finite.induction_on_subset small hf (by simp) fun {σ T} hσ _ _ ih => ?_
    rw [biUnion_insert, interior_union_isClosed_of_interior_empty (hclosed σ) ?_]
    · exact hnone σ hσ
    · exact ih
  set V := ⋃ σ ∈ {σ ∈ 𝒮 | IsChainOfCells S σ ∧ σ.card = 4 ∧ y ∈ C.coneOn σ}, C.coneOn σ
  have hV : IsClosed V :=
    (h𝒮.subset fun _ h => h.1).isClosed_biUnion fun σ hσ => isClosed_coneOn C hσ.2.1
  have hUV : U ⊆ V := by
    intro x hx
    by_contra hxV
    have hopen : IsOpen (U ∩ Vᶜ) := hUo.inter hV.isOpen_compl
    have : U ∩ Vᶜ ⊆ ⋃ σ ∈ small, C.coneOn σ := by
      rintro z ⟨hzU, hzV⟩
      obtain ⟨σ, w, hr⟩ := C.exists_isRep (hU hzU).2.1
      have hs := (hU hzU).1 σ w hr
      by_cases h4 : σ.card = 4
      · exact absurd (mem_iUnion₂.2 ⟨σ, ⟨hs, hr.isChainOfCells, h4, key z hzU σ w hr h4⟩,
          hr.mem_coneOn⟩) hzV
      · exact mem_iUnion₂.2 ⟨σ, ⟨hs, hr.isChainOfCells, h4⟩, hr.mem_coneOn⟩
    have h := interior_maximal this hopen ⟨hx, hxV⟩
    rw [hsmall] at h
    exact h
  filter_upwards [hUo.mem_nhds hyU] with x hx
  obtain ⟨τ, ⟨-, h1, h2, h3⟩, h4⟩ := mem_iUnion₂.1 (hUV hx)
  exact ⟨τ, h1, h2, h3, h4⟩

/-- Every point of the open cone lies in a tetrahedral cone. -/
theorem exists_mem_coneOn (C : S.Centres) {y : Space} (hy : y ∈ future) :
    ∃ τ, IsChainOfCells S τ ∧ τ.card = 4 ∧ y ∈ C.coneOn τ :=
  let ⟨τ, h1, h2, h3, _⟩ := (eventually_exists_mem_coneOn C hy).self_of_nhds
  ⟨τ, h1, h2, h3⟩

/-- Every chain of cells is part of a chain of four. -/
theorem IsChainOfCells.exists_superset (C : S.Centres) {σ : Finset (Finset ι)}
    (h : IsChainOfCells S σ) : ∃ τ, IsChainOfCells S τ ∧ τ.card = 4 ∧ σ ⊆ τ := by
  classical
  suffices ∃ ρ w y, σ ⊆ ρ ∧ y ∈ future ∧ C.IsRep ρ w y by
    obtain ⟨ρ, w, y, hσρ, hy, hr⟩ := this
    obtain ⟨τ, h1, h2, h3⟩ := exists_mem_coneOn C hy
    obtain ⟨τ', w', hτ', hr'⟩ := exists_subset_isRep h1 hy h3
    obtain ⟨rfl, -⟩ := hr.unique hr' hy
    exact ⟨τ, h1, h2, hσρ.trans hτ'⟩
  rcases (Nat.one_le_iff_ne_zero.2 (Finset.card_pos.2 h.nonempty).ne').eq_or_lt with h1 | h1
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 h1.symm
    obtain ⟨y, hy, hyA⟩ := h.isCell A (Finset.mem_singleton_self A)
    obtain ⟨ρ, w, hr⟩ := C.exists_isRep hy
    obtain ⟨A', hA', hle⟩ := exists_least hr.nonempty hr.chain
    rw [hr.minimisers_eq hy hA' hle] at hyA
    exact ⟨ρ, w, y, by simp [← hyA, hA'], hy, hr⟩
  · exact ⟨σ, fun _ => 1, _, subset_rfl, h.sum_mem_future (fun _ _ => one_pos) h1,
      h.nonempty, h.isCell, h.chain, fun _ _ => one_pos, rfl⟩

/-- **Adjacency**: a chain of three cells is part of exactly two chains of four. -/
theorem exists_two_completions (C : S.Centres) [DecidableEq ι] {σ : Finset (Finset ι)}
    (h : IsChainOfCells S σ) (h3 : σ.card = 3) :
    ∃ e₁ e₂, e₁ ≠ e₂ ∧ e₁ ∉ σ ∧ e₂ ∉ σ ∧ IsChainOfCells S (insert e₁ σ) ∧
      IsChainOfCells S (insert e₂ σ) ∧
      ∀ e, e ∉ σ → IsChainOfCells S (insert e σ) → e = e₁ ∨ e = e₂ := by
  classical
  set y := ∑ A ∈ σ, C.centre A with hy'
  have hy : y ∈ future := by
    simpa using h.sum_mem_future (C := C) (w := fun _ => 1) (fun _ _ => one_pos) (by omega)
  have hyrep : C.IsRep σ (fun _ => 1) y :=
    ⟨h.nonempty, h.isCell, h.chain, fun _ _ => one_pos, by simp [hy']⟩
  set P := Submodule.span ℝ (C.centre '' σ) with hP
  have hPne : P ≠ ⊤ := fun htop => by
    have h4 : Module.finrank ℝ Space ≤ σ.card := by
      rw [← finrank_top, ← htop, hP, ← Finset.coe_image]
      exact (finrank_span_finset_le_card _).trans Finset.card_image_le
    simp [Complex.finrank_real_complex, h3] at h4
  obtain ⟨φ, hφ0, hφ⟩ := P.exists_le_ker_of_lt_top hPne.lt_top
  have hφσ : ∀ A ∈ σ, φ (C.centre A) = 0 := fun A hA =>
    LinearMap.mem_ker.1 (hφ (Submodule.subset_span ⟨A, hA, rfl⟩))
  have hφy : φ y = 0 := by rw [hy', map_sum]; exact Finset.sum_eq_zero hφσ
  have hne : ∀ e, e ∉ σ → IsChainOfCells S (insert e σ) → φ (C.centre e) ≠ 0 := by
    intro e he hc hz
    have hli := linearIndependent_centre C hc
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun A : (insert e σ : Finset _) => C.centre A) :=
      (hli.span_eq_top_of_card_eq_finrank' (by
        simp [Finset.card_insert_of_notMem he, h3, Complex.finrank_real_complex])).ge
    refine hφ0 (LinearMap.ker_eq_top.1 (top_le_iff.1 (hspan.trans (Submodule.span_le.2 ?_))))
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    rcases Finset.mem_insert.1 hA with rfl | hA
    exacts [LinearMap.mem_ker.2 hz, LinearMap.mem_ker.2 (hφσ A hA)]
  have hsign : ∀ u : Space, φ u ≠ 0 → ∃ e, e ∉ σ ∧ IsChainOfCells S (insert e σ) ∧
      0 < φ (C.centre e) * φ u := by
    intro u hu
    have ht : Tendsto (fun ε : ℝ => y + ε • u) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun ε : ℝ => y + ε • u := by fun_prop
      exact (by simpa using this.tendsto 0 : Tendsto _ (𝓝 (0 : ℝ)) (𝓝 y)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨ε, ⟨τ, hτ, hτ4, hyτ, hxτ⟩, hε⟩ := ((ht.eventually
      (eventually_exists_mem_coneOn C hy)).and (eventually_mem_nhdsWithin)).exists
    obtain ⟨τ', w', hτ', hr'⟩ := exists_subset_isRep hτ hy hyτ
    obtain ⟨rfl, -⟩ := hyrep.unique hr' hy
    obtain ⟨e, heq⟩ : ∃ e, τ \ σ = {e} :=
      Finset.card_eq_one.1 (by rw [Finset.card_sdiff_of_subset hτ', hτ4, h3])
    have he : e ∈ τ ∧ e ∉ σ := Finset.mem_sdiff.1 (heq.symm ▸ Finset.mem_singleton_self e)
    have hins : insert e σ = τ := by
      rw [Finset.insert_eq, ← heq, Finset.sdiff_union_of_subset hτ']
    refine ⟨e, he.2, hins.symm ▸ hτ, ?_⟩
    obtain ⟨w, hw, hwx⟩ := hxτ
    have h1 : φ (y + ε • u) = w e * φ (C.centre e) := by
      rw [← hwx, ← hins, Finset.sum_insert he.2, map_add, map_smul, map_sum, smul_eq_mul,
        Finset.sum_eq_zero fun A hA => by rw [map_smul, hφσ A hA, smul_zero], add_zero]
    rw [map_add, hφy, zero_add, map_smul, smul_eq_mul] at h1
    have hw0 : 0 < w e := lt_of_le_of_ne (hw e he.1) fun h0 => by
      rw [← h0, zero_mul] at h1
      exact mul_ne_zero (ne_of_gt hε) hu h1
    have hne' := hne e he.2 (hins.symm ▸ hτ)
    have hε0 : (0 : ℝ) < ε := hε
    have : φ (C.centre e) * φ u = w e / ε * φ (C.centre e) ^ 2 := by
      rw [show φ u = w e * φ (C.centre e) / ε by rw [eq_div_iff hε0.ne', ← h1, mul_comm]]
      ring
    rw [this]
    exact mul_pos (div_pos hw0 hε0) (by positivity)
  have hsame : ∀ e e', e ∉ σ → e' ∉ σ → IsChainOfCells S (insert e σ) →
      IsChainOfCells S (insert e' σ) → 0 < φ (C.centre e) * φ (C.centre e') → e = e' := by
    intro e e' he he' hc hc' hpos
    have hne' := hne e he hc
    set α := φ (C.centre e') / φ (C.centre e) with hα
    have hα0 : 0 < α := by
      rw [hα, show φ (C.centre e') / φ (C.centre e) =
        φ (C.centre e) * φ (C.centre e') / φ (C.centre e) ^ 2 by field_simp]
      exact div_pos hpos (by positivity)
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun A : (insert e σ : Finset _) => C.centre A) :=
      ((linearIndependent_centre C hc).span_eq_top_of_card_eq_finrank' (by
        simp [Finset.card_insert_of_notMem he, h3, Complex.finrank_real_complex])).ge
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hspan (Submodule.mem_top (x := C.centre e')))
    let G : Finset ι → ℝ := fun A => if hA : A ∈ insert e σ then g ⟨A, hA⟩ else 0
    have hG : G e • C.centre e + ∑ A ∈ σ, G A • C.centre A = C.centre e' := by
      refine (Finset.sum_insert (f := fun A => G A • C.centre A) he).symm.trans ?_
      rw [← hg, ← Finset.sum_coe_sort (insert e σ)]
      exact Finset.sum_congr rfl fun A _ => by simp only [G, dif_pos A.2]
    have hGe : G e = α := by
      have := congrArg φ hG
      rw [map_add, map_smul, map_sum, Finset.sum_eq_zero fun A hA => by
        rw [map_smul, hφσ A hA, smul_zero], add_zero, smul_eq_mul] at this
      rw [hα, eq_div_iff hne', this]
    set ε : ℝ := (1 + ∑ A ∈ σ, |G A|)⁻¹ with hε
    have hpos' : (0 : ℝ) < 1 + ∑ A ∈ σ, |G A| :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun A _ => abs_nonneg (G A))
    have hε0 : 0 < ε := inv_pos.2 hpos'
    have hsmall : ∀ A ∈ σ, 0 < 1 + ε * G A := fun A hA => by
      have h1 := Finset.single_le_sum (f := fun A => |G A|) (fun _ _ => abs_nonneg _) hA
      have h2 : ε * |G A| < 1 := by
        rw [hε, inv_mul_lt_iff₀ hpos']
        linarith
      nlinarith [neg_abs_le (G A), mul_le_mul_of_nonneg_left (neg_abs_le (G A)) hε0.le]
    let w₁ : Finset ι → ℝ := fun A => if A = e' then ε else 1
    let w₂ : Finset ι → ℝ := fun A => if A = e then ε * α else 1 + ε * G A
    have hr₁ : C.IsRep (insert e' σ) w₁ (y + ε • C.centre e') := by
      refine ⟨hc'.nonempty, hc'.isCell, hc'.chain, fun A hA => ?_, ?_⟩
      · simp only [w₁]; split_ifs <;> linarith
      · rw [Finset.sum_insert he', add_comm, hy']
        simp only [w₁, if_true]
        exact congrArg (· + ε • C.centre e') (Finset.sum_congr rfl fun A hA => by
          rw [if_neg (fun (hAe : A = e') => he' (hAe ▸ hA)), one_smul])
    have hr₂ : C.IsRep (insert e σ) w₂ (y + ε • C.centre e') := by
      refine ⟨hc.nonempty, hc.isCell, hc.chain, fun A hA => ?_, ?_⟩
      · simp only [w₂]
        split_ifs with hAe
        · exact mul_pos hε0 hα0
        · exact hsmall A ((Finset.mem_insert.1 hA).resolve_left hAe)
      · rw [Finset.sum_insert he, ← hG, hGe, hy']
        simp only [w₂, if_true]
        rw [Finset.sum_congr rfl fun A (hA : A ∈ σ) => by
          rw [if_neg (fun (hAe : A = e) => he (hAe ▸ hA)), add_smul, one_smul, mul_smul]]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, mul_smul]
        abel
    have hmem : y + ε • C.centre e' ∈ future :=
      add_mem_future hy (smul_mem_causal hε0.le
        (C.centre_mem_causal (hc'.isCell e' (Finset.mem_insert_self e' σ))).1)
    exact (Finset.mem_insert.1 ((hr₂.unique hr₁ hmem).1 ▸ Finset.mem_insert_self e σ)).resolve_right
      he
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ0 (LinearMap.ext hall)
  obtain ⟨e₁, he₁, hc₁, hp₁⟩ := hsign u hu
  obtain ⟨e₂, he₂, hc₂, hp₂⟩ := hsign (-u) (by simpa using hu)
  rw [map_neg, mul_neg, neg_pos] at hp₂
  refine ⟨e₁, e₂, fun heq => by subst heq; linarith, he₁, he₂, hc₁, hc₂, fun e he hc => ?_⟩
  have h0 := hne e he hc
  have hu2 : 0 < φ u ^ 2 := by positivity
  rcases lt_or_gt_of_ne (mul_ne_zero h0 hu) with hlt | hgt
  · exact Or.inr (hsame e e₂ he he₂ hc hc₂ (pos_of_mul_pos_left
      (by nlinarith [mul_pos (neg_pos.2 hlt) (neg_pos.2 hp₂)]) hu2.le))
  · exact Or.inl (hsame e e₁ he he₁ hc hc₁ (pos_of_mul_pos_left
      (by nlinarith [mul_pos hgt hp₁]) hu2.le))

end Centres

end Sites

end Hyperbolic.SiteCells

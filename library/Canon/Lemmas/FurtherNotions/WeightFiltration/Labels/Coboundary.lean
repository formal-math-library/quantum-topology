/-
The weights of a complex variety from cycles of labelled simplices.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Cells

/-!
# Weights and cycles of labelled simplices

By linear algebra over the rational numbers, a class comes from the canonical truncations of the
complexes of a hypercovering if and only if it vanishes on the cycles of labelled simplices whose
degrees the truncations leave out.

## Main results

* `FurtherNotions.mem_weightFiltration_iff`
-/

open AlgebraicTopology CategoryTheory Finsupp Module Simplicial Topology

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

namespace FurtherNotions

namespace CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M}

variable {i : ℕ} (H : CompactifiedHypercovering X (i + 1)) (k : ℕ)

/-- The chain `w` is **above the weight `k`** for the neighbourhoods `N`. -/
def IsAbove (N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points) (w : H.Chain) : Prop :=
  ∀ p b q, w p b q ≠ 0 → (p + b + q = i ∧ k + p < i + q) ∧
    ∀ u ∈ (w p b q).support, ∀ t j, (SingularSimplex.toMap u.2 t).1.1 ∈ N p (u.1 j)

variable {H k}

/-- A chain of the open parts as a combination of labelled simplices of the levels. -/
def toLevels (w : H.Chain) (p : Fin (i + 2)) (b q : ℕ) :
    LabelledSimplex (H.levels.obj p).points b q →₀ ℤ :=
  sgn q • lmapDomain ℤ ℤ (H.cellMap p b q) (w p b q)

theorem exists_of_mem_support_toLevels {w : H.Chain} {p : Fin (i + 2)} {b q : ℕ}
    {u : LabelledSimplex (H.levels.obj p).points b q} (hu : u ∈ (toLevels w p b q).support) :
    ∃ u' ∈ (w p b q).support, H.cellMap p b q u' = u := by
  classical
  exact Finset.mem_image.1 (mapDomain_support (support_smul hu))

theorem toLevels_equation {w : H.Chain} (hw : H.boundary w = 0) (p : ℕ) (hp : p + 1 < i + 2)
    (b q : ℕ) :
    alternatingSum (fun j => Prod.map id ((TopCat.toSSet.obj (TopCat.of _)).δ j))
        (toLevels w ⟨p, Nat.lt_of_succ_lt hp⟩ b (q + 1)) =
      alternatingSum (fun j : Fin (b + 2) => Prod.map (· ∘ j.succAbove) id)
        (toLevels w ⟨p, Nat.lt_of_succ_lt hp⟩ (b + 1) q) +
      (-1 : ℤ) ^ b • alternatingSum (fun j => Prod.map (H.levels.face p hp j ∘ ·)
        ((TopCat.toSSet.map (TopCat.ofHom ⟨_, H.levels.continuous_face p hp j⟩)).app (.op ⦋q⦌)))
        (toLevels w ⟨p + 1, hp⟩ b q) := by
  have h2 := congrFun (congrFun (congrFun hw ⟨p, Nat.lt_of_succ_lt hp⟩) b) q
  rw [boundary_apply, dif_pos hp] at h2
  replace h2 := congrArg (lmapDomain ℤ ℤ (H.cellMap ⟨p, Nat.lt_of_succ_lt hp⟩ b q)) h2
  rw [map_add, map_add, map_smul, map_smul, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
    map_zero] at h2
  refine ((map_smul _ _ _).trans
    (congrArg _ (H.alternatingSum_lmapDomain_cellMap _))).trans (Eq.trans ?_
    (congrArg₂ (· + ·) ((map_smul _ _ _).trans
      (congrArg _ (H.alternatingSum_lmapDomain_cellMap_label _)))
      (congrArg _ ((map_smul _ _ _).trans
        (congrArg _ (H.alternatingSum_lmapDomain_cellMap_level hp _))))).symm)
  exact sgn_succ_smul_eq_iff.2 h2

theorem IsAbove.isCycleAbove {N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points}
    {w : H.Chain} (h : IsAbove H k N w) (hw : H.boundary w = 0) :
    H.IsCycleAbove k N (toLevels w) := by
  have h0 {p b q} (hpq : toLevels w p b q ≠ 0) : w p b q ≠ 0 := fun h' =>
    hpq (by simp only [toLevels, h', map_zero, smul_zero])
  refine ⟨fun p b q hpq => (h p b q (h0 hpq)).1, fun p b q u hu t => ?_, toLevels_equation hw⟩
  obtain ⟨u', hu', rfl⟩ := exists_of_mem_support_toLevels hu
  exact ⟨(SingularSimplex.toMap u'.2 t).2.trans_ne (OnePoint.coe_ne_infty _),
    (h p b q (support_nonempty_iff.1 ⟨u', hu'⟩)).2 u' hu' t⟩

/-- The chains above a weight are a submodule. -/
theorem exists_submodule_isAbove (k : ℕ)
    (N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points) :
    ∃ C : Submodule ℤ H.Chain, ∀ w, w ∈ C ↔ IsAbove H k N w := by
  let S (p : Fin (i + 1 + 1)) (b q : ℕ) : Submodule ℤ (H.Cell p b q →₀ ℤ) :=
    if p + b + q = i ∧ k + p < i + q then
      supported ℤ ℤ {u | ∀ t j, (SingularSimplex.toMap u.2 t).1.1 ∈ N p (u.1 j)} else ⊥
  refine ⟨Submodule.pi Set.univ fun p => Submodule.pi Set.univ fun b =>
    Submodule.pi Set.univ fun q => S p b q, fun w => ?_⟩
  simp only [Submodule.mem_pi, Set.mem_univ, true_imp_iff]
  refine forall₃_congr fun p b q => ?_
  by_cases h : p + b + q = i ∧ k + p < i + q
  · simp only [S, if_pos h]
    refine ⟨fun hc _ => ⟨h, hc⟩, fun hc u hu => (hc (support_nonempty_iff.1 ⟨u, hu⟩)).2 u hu⟩
  · simp only [S, if_neg h, Submodule.mem_bot]
    exact ⟨fun hc h0 => (h0 hc).elim, fun hc => by_contra fun h0 => h (hc h0).1⟩

theorem isAbove_ofCells {N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points}
    {p : Fin (i + 1 + 1)} {b q : ℕ} (hi : p + b + q = i) (hk : k + p < i + q) {u : H.Cell p b q}
    (hu : ∀ t j, (SingularSimplex.toMap u.2 t).1.1 ∈ N p (u.1 j)) :
    IsAbove H k N (H.ofCells p b q (single u 1)) := by
  intro p' b' q' h0
  by_cases h : p' = p ∧ b' = b ∧ q' = q
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [ofCells_same] at *
    refine ⟨⟨hi, hk⟩, fun u' hu' => ?_⟩
    rwa [Finset.mem_singleton.1 (support_single_subset hu')]
  · exact (h0 (H.ofCells_ne h _)).elim

/-- The value of the pull-back of a cochain on a chain is that on the image. -/
theorem linearCombination_pullback {a : singularCochain M ℚ i} {w : H.Chain}
    {g : LabelledSimplex (H.levels.obj 0).points 0 i → (TopCat.toSSet.obj (TopCat.of M)) _⦋i⦌}
    (hg : ∀ u ∈ (toLevels w 0 0 i).support, ∀ t, (SingularSimplex.toMap (g u) t : OnePoint M) =
      H.toBase 0 (SingularSimplex.toMap u.2 t)) :
    linearCombination ℤ (a ∘ g) (toLevels w 0 0 i) =
      sgn i • linearCombination ℤ (fun u => H.pullback i a 0 0 i u.1 u.2) (w 0 0 i) := by
  rw [toLevels, map_smul, lmapDomain_apply, linearCombination_mapDomain]
  refine congrArg _ (Finset.sum_congr rfl fun u hu => ?_)
  refine congrArg _ ((congrArg a (SingularSimplex.ext_toMap fun t => ?_)).trans
    (H.pullback_apply a u).symm)
  refine OnePoint.coe_injective ((hg (H.cellMap 0 0 i u) ?_ t).trans
    (SingularSimplex.toMap u.2 t).2)
  rw [toLevels, Finsupp.mem_support_iff, Finsupp.smul_apply, lmapDomain_apply,
    mapDomain_apply (H.cellMap_injective 0 0 i)]
  exact smul_ne_zero (sgn_ne_zero i) (Finsupp.mem_support_iff.1 hu)

variable {a : singularCochain M ℚ i}
    {N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points}

theorem VanishesAbove.linearCombination_eq_zero (h : H.VanishesAbove k N a) {w : H.Chain}
    (hw : IsAbove H k N w) (hw0 : H.boundary w = 0) :
    linearCombination ℤ (fun u => H.pullback i a 0 0 i u.1 u.2) (w 0 0 i) = 0 := by
  rcases isEmpty_or_nonempty ((TopCat.toSSet.obj (TopCat.of M)) _⦋i⦌) with hM | ⟨⟨σ₀⟩⟩
  · have : IsEmpty (H.Cell 0 0 i) :=
      ⟨fun u => hM.elim (singularSimplexMap i (H.openPartMap) u.2)⟩
    rw [Subsingleton.elim (w 0 0 i) 0, map_zero]
  let g : LabelledSimplex (H.levels.obj 0).points 0 i → (TopCat.toSSet.obj (TopCat.of M)) _⦋i⦌ :=
    Function.extend (H.cellMap 0 0 i) (fun u => singularSimplexMap i (H.openPartMap) u.2)
      fun _ => σ₀
  have hg : ∀ u ∈ (toLevels w 0 0 i).support, ∀ t, (SingularSimplex.toMap (g u) t : OnePoint M) =
      H.toBase 0 (SingularSimplex.toMap u.2 t) := fun u hu t => by
    obtain ⟨u', -, rfl⟩ := exists_of_mem_support_toLevels hu
    have hg : g (H.cellMap 0 0 i u') = singularSimplexMap i (H.openPartMap) u'.2 :=
      (H.cellMap_injective 0 0 i).extend_apply _ _ _
    rw [hg]
    exact (SingularSimplex.toMap u'.2 t).2.symm
  exact (smul_eq_zero.1 ((linearCombination_pullback hg).symm.trans
    (h _ (hw.isCycleAbove hw0) g hg))).resolve_left (sgn_ne_zero i)

/-- The value of the pull-back of a cochain on a chain. -/
def evalPullback (a : singularCochain M ℚ i) : H.Chain →ₗ[ℤ] ℚ :=
  linearCombination ℤ (fun u => H.pullback i a 0 0 i u.1 u.2) ∘ₗ
    LinearMap.proj i ∘ₗ LinearMap.proj 0 ∘ₗ LinearMap.proj 0

theorem evalPullback_ofCells (a : singularCochain M ℚ i) {p : Fin (i + 1 + 1)} {b q : ℕ}
    (u : H.Cell p b q) :
    evalPullback a (H.ofCells p b q (single u 1)) = H.pullback i a p b q u.1 u.2 := by
  by_cases h : p = 0 ∧ b = 0 ∧ q = i
  · obtain ⟨rfl, rfl, rfl⟩ := h
    change linearCombination ℤ _ (H.ofCells 0 0 q (single u 1) 0 0 q) = _
    rw [ofCells_same, linearCombination_single, one_smul]
  · change linearCombination ℤ _ (H.ofCells p b q (single u 1) 0 0 i) = _
    rw [ofCells_ne _ fun h' => h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩, map_zero, H.pullback_ne a h]
    rfl

/-- The coboundary of a cochain of one total degree. -/
theorem coboundary_eq_zero_of_ne {v : H.Cochain}
    (hv : ∀ (p : Fin (i + 1 + 1)) (b q : ℕ), p + b + q + 1 ≠ i → v p b q = 0) {p : Fin (i + 1 + 1)}
    {b q : ℕ} (hi : p + b + q ≠ i) (u : H.Cell p b q) : H.coboundary v p b q u.1 u.2 = 0 :=
  (H.coboundary_apply_eq (Φ := 0) (fun p' b' q' c h => by
    rw [hv p' b' q' (by omega)]
    exact (LinearMap.congr_fun (linearCombination_zero _ _ _) c).symm) u)

/-- Near the labels a cochain that vanishes on the cycles above a weight is a coboundary in the
degrees above the truncations. -/
theorem VanishesAbove.exists_coboundary_eq (h : H.VanishesAbove k N a) :
    ∃ v : H.Cochain, ∀ (p : Fin (i + 1 + 1)) (b q : ℕ) (u : H.Cell p b q), k + p < i + q →
      (∀ t j, (SingularSimplex.toMap u.2 t).1.1 ∈ N p (u.1 j)) →
        H.coboundary v p b q u.1 u.2 = H.pullback i a p b q u.1 u.2 := by
  obtain ⟨C, hC⟩ := exists_submodule_isAbove (H := H) k N
  obtain ⟨Φ, hΦ⟩ := WeightFiltration.exists_comp_eq_of_ker_le (H.boundary ∘ₗ C.subtype)
    (x := evalPullback a ∘ₗ C.subtype) fun w hw => h.linearCombination_eq_zero ((hC w).1 w.2) hw
  let v : H.Cochain := fun p b q y σ =>
    if p + b + q + 1 = i then Φ (H.ofCells p b q (single (y, σ) 1)) else 0
  have hv (p : Fin (i + 1 + 1)) (b q : ℕ) (hi : p + b + q + 1 = i) (c) :
      Φ (H.ofCells p b q c) = linearCombination ℤ (fun u => v p b q u.1 u.2) c := by
    have hv : (fun u : H.Cell p b q => v p b q u.1 u.2) =
        fun u => Φ (H.ofCells p b q (single u 1)) := funext fun u => if_pos hi
    rw [hv]
    exact LinearMap.congr_fun (Finsupp.lhom_ext' fun u => LinearMap.ext_ring (by simp) :
      Φ ∘ₗ H.ofCells p b q = linearCombination ℤ _) c
  refine ⟨v, fun p b q u hk hu => ?_⟩
  by_cases hi : p + b + q = i
  · rw [← evalPullback_ofCells, H.coboundary_apply_eq fun p b q c h => hv p b q (by omega) c]
    exact hΦ ⟨_, (hC _).2 (isAbove_ofCells hi hk hu)⟩
  · refine (coboundary_eq_zero_of_ne (fun p b q h => funext₂ fun y σ => if_neg h) hi u).trans ?_
    rw [H.pullback_ne a (by rintro ⟨rfl, rfl, rfl⟩; simp at hi)]
    rfl

/-- A cocycle that is zero near the labels in the degrees above the truncations has values in the
truncations. -/
theorem mem_truncation_of_eq_zero (hN : ∀ p x, N p x ∈ 𝓝 x)
    (hface : ∀ (p : ℕ) (hp : p + 1 < i + 1 + 1) (j x), Set.MapsTo (H.levels.face p hp j)
      (N ⟨p + 1, hp⟩ x) (N ⟨p, Nat.lt_of_succ_lt hp⟩ (H.levels.face p hp j x)))
    {w : H.Cochain} (hw0 : H.coboundary w = 0)
    (hw : ∀ (p : Fin (i + 1 + 1)) (b q : ℕ) (u : H.Cell p b q), k + p < i + q →
      (∀ t j, (SingularSimplex.toMap u.2 t).1.1 ∈ N p (u.1 j)) → w p b q u.1 u.2 = 0) :
    w ∈ H.truncation (k - i) := by
  refine ⟨N, hN, fun p b q x => ?_⟩
  rcases lt_trichotomy (q : ℤ) (k - i + p) with hq | hq | hq
  · exact mem_truncatedCochains_of_lt hq
  · rw [← hq]
    refine mem_truncatedCochains_self_iff.2 fun σ hσ => ?_
    have h2 : singularCoboundary ℚ _ ℚ q (w p b q x) σ +
        (-1 : ℚ) ^ (q + 1) * H.cechCoboundary w p b (q + 1) x σ +
        (-1 : ℚ) ^ (q + 1 + b) * H.faceCoboundary w p b (q + 1) x σ = 0 :=
      congrFun (congrFun (congrFun (congrFun (congrFun hw0 p) b) (q + 1)) x) σ
    have h3 : H.cechCoboundary w p b (q + 1) x σ = 0 := by
      cases b with
      | zero => rfl
      | succ b =>
        refine (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
        exact (congrArg _ (hw p b (q + 1) (_, σ) (by omega) fun t i => hσ t _)).trans (mul_zero _)
    have h4 : H.faceCoboundary w p b (q + 1) x σ = 0 := by
      obtain ⟨_ | p, hp⟩ := p
      · rfl
      · refine (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
        refine (congrArg _ (hw ⟨p, _⟩ b (q + 1) (_, _) (by simp at hq ⊢; omega)
          fun t i => ?_)).trans (mul_zero _)
        exact hface p hp j (x i) (hσ t i)
    rwa [h3, h4, mul_zero, mul_zero, add_zero, add_zero] at h2
  · exact (mem_truncatedCochains_of_gt_iff hq).2 fun σ hσ => hw p b q (x, σ) (by omega) hσ

/-- A cocycle that vanishes on the cycles above a weight is cohomologous to a cochain with values in
the truncations. -/
theorem VanishesAbove.pullback_mem (ha : singularCoboundary ℚ M ℚ i a = 0)
    (hN : ∀ p x, N p x ∈ 𝓝 x)
    (hface : ∀ (p : ℕ) (hp : p + 1 < i + 1 + 1) (j x), Set.MapsTo (H.levels.face p hp j)
      (N ⟨p + 1, hp⟩ x) (N ⟨p, Nat.lt_of_succ_lt hp⟩ (H.levels.face p hp j x)))
    (h : H.VanishesAbove k N a) :
    H.pullback i a ∈ H.truncation (k - i) ⊔ LinearMap.range H.coboundary := by
  obtain ⟨v, hv⟩ := h.exists_coboundary_eq
  have h1 : H.pullback i a - H.coboundary v ∈ H.truncation (k - i) :=
    mem_truncation_of_eq_zero hN hface (H.coboundary_pullback_sub_eq_zero ha v)
      fun p b q u hk hu => by
        rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hv p b q u hk hu,
          sub_self]
  rw [← sub_add_cancel (H.pullback i a) (H.coboundary v)]
  exact Submodule.add_mem_sup h1 ⟨v, rfl⟩

theorem sum_ofCells {w : H.Chain} (hw : ∀ p b q, w p b q ≠ 0 → b ≤ i ∧ q ≤ i) :
    ∑ t ∈ (Finset.univ : Finset (Fin (i + 1 + 1))) ×ˢ Finset.range (i + 1) ×ˢ Finset.range (i + 1),
      H.ofCells t.1 t.2.1 t.2.2 (w t.1 t.2.1 t.2.2) = w := by
  funext p b q
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single (p, b, q) (fun t _ ht => H.ofCells_ne (fun h => ht ?_) _) fun h => ?_]
  · exact H.ofCells_same p b q _
  · obtain ⟨p', b', q'⟩ := t
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · rw [ofCells_same]
    by_contra h0
    exact h (by simpa using hw p b q h0)

/-- The value of a cochain on chains of low degrees. -/
def evalCochain (v : H.Cochain) : H.Chain →ₗ[ℤ] ℚ :=
  ∑ t ∈ (Finset.univ : Finset (Fin (i + 1 + 1))) ×ˢ Finset.range (i + 1) ×ˢ Finset.range (i + 1),
    linearCombination ℤ (fun u => v t.1 t.2.1 t.2.2 u.1 u.2) ∘ₗ LinearMap.proj t.2.2 ∘ₗ
      LinearMap.proj t.2.1 ∘ₗ LinearMap.proj t.1

theorem evalCochain_ofCells (v : H.Cochain) {p : Fin (i + 1 + 1)} {b q : ℕ} (hb : b ≤ i)
    (hq : q ≤ i) (c : H.Cell p b q →₀ ℤ) :
    evalCochain v (H.ofCells p b q c) = linearCombination ℤ (fun u => v p b q u.1 u.2) c := by
  rw [evalCochain, LinearMap.sum_apply,
    Finset.sum_eq_single (p, b, q) (fun t _ ht => ?_) fun h => ?_]
  · exact congrArg (linearCombination ℤ fun u => v p b q u.1 u.2) (H.ofCells_same p b q c)
  · refine (congrArg (linearCombination ℤ fun u => v t.1 t.2.1 t.2.2 u.1 u.2)
      (H.ofCells_ne (fun h => ht ?_) c)).trans (map_zero _)
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · exact (h (by simpa using And.intro hb hq)).elim

theorem evalPullback_eq_zero {v : H.Cochain}
    (h : ∀ (p : Fin (i + 1 + 1)) (b q : ℕ) (u : H.Cell p b q), p + b + q = i → k + p < i + q →
      (∀ t j, (SingularSimplex.toMap u.2 t).1.1 ∈ N p (u.1 j)) →
        H.pullback i a p b q u.1 u.2 = H.coboundary v p b q u.1 u.2) {w : H.Chain}
    (hw : IsAbove H k N w) (hw0 : H.boundary w = 0) : evalPullback a w = 0 := by
  have key (p : Fin (i + 1 + 1)) (b q : ℕ) : evalPullback a (H.ofCells p b q (w p b q)) =
      evalCochain v (H.boundary (H.ofCells p b q (w p b q))) := by
    rw [← Finsupp.sum_single (w p b q), Finsupp.sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨⟨hi, hk⟩, hN⟩ := hw p b q (support_nonempty_iff.1 ⟨u, hu⟩)
    rw [← smul_single_one]
    simp only [map_smul]
    rw [evalPullback_ofCells, h p b q u hi hk (hN u hu), H.coboundary_apply_eq fun p' b' q' c h' =>
      evalCochain_ofCells v (by omega) (by omega) c]
  have h1 := sum_ofCells fun p b q h0 => by have := (hw p b q h0).1; omega
  rw [← h1, map_sum, Finset.sum_congr rfl fun t _ => key t.1 t.2.1 t.2.2, ← map_sum, ← map_sum, h1,
    hw0, map_zero]

/-- A combination of labelled simplices of the levels in the open parts. -/
def ofLevels (z : ∀ (p : Fin (i + 2)) (b q : ℕ), LabelledSimplex (H.levels.obj p).points b q →₀ ℤ) :
    H.Chain := fun p b q =>
  sgn q • comapDomain (H.cellMap p b q) (z p b q) (H.cellMap_injective p b q).injOn

variable {z : ∀ (p : Fin (i + 2)) (b q : ℕ), LabelledSimplex (H.levels.obj p).points b q →₀ ℤ}

theorem toLevels_ofLevels (hz : H.IsCycleAbove k N z) (p : Fin (i + 2)) (b q : ℕ) :
    toLevels (ofLevels z) p b q = z p b q := by
  rw [toLevels, ofLevels, map_smul, smul_smul, sgn_mul_sgn, one_smul]
  refine mapDomain_comapDomain _ (H.cellMap_injective p b q) _ fun u hu => ?_
  exact H.exists_cellMap_eq fun t => (hz.2.1 p b q u hu t).1

theorem isAbove_ofLevels (hz : H.IsCycleAbove k N z) : IsAbove H k N (ofLevels z) := by
  intro p b q h0
  refine ⟨hz.1 p b q fun h => h0 ?_, fun u hu t j => ?_⟩
  · simp only [ofLevels, h]
    ext
    simp
  · have hu' : H.cellMap p b q u ∈ (z p b q).support := by
      have := support_smul hu
      rwa [comapDomain_support, Finset.mem_preimage] at this
    exact (hz.2.1 p b q _ hu' t).2 j

theorem boundary_ofLevels (hz : H.IsCycleAbove k N z) : H.boundary (ofLevels z) = 0 := by
  funext p b q
  rw [boundary_apply]
  by_cases hp : p.1 + 1 < i + 1 + 1
  · rw [dif_pos hp]
    refine mapDomain_injective (H.cellMap_injective p b q) ?_
    have h2 := hz.2.2 p.1 hp b q
    rw [← toLevels_ofLevels hz, ← toLevels_ofLevels hz, ← toLevels_ofLevels hz] at h2
    replace h2 := ((map_smul _ _ _).trans
      (congrArg _ (H.alternatingSum_lmapDomain_cellMap _))).symm.trans (h2.trans
      (congrArg₂ (· + ·) ((map_smul _ _ _).trans
        (congrArg _ (H.alternatingSum_lmapDomain_cellMap_label _)))
        (congrArg _ ((map_smul _ _ _).trans
          (congrArg _ (H.alternatingSum_lmapDomain_cellMap_level hp _))))))
    replace h2 := sgn_succ_smul_eq_iff.1 h2
    refine Eq.trans (b := 0) ?_ (map_zero (lmapDomain ℤ ℤ (H.cellMap p b q))).symm
    change lmapDomain ℤ ℤ (H.cellMap p b q) _ = 0
    rw [map_add, map_add, map_smul, map_smul]
    exact h2
  · have h0 (b q : ℕ) : ofLevels z p b q = 0 := by
      by_contra h
      have := (isAbove_ofLevels hz p b q h).1
      omega
    rw [dif_neg hp, h0, h0, map_zero, map_zero]
    simp

/-- A cochain that is cohomologous to one with values in the truncations vanishes on the cycles
above the weight. -/
theorem exists_vanishesAbove
    (h : H.pullback i a ∈ H.truncation (k - i) ⊔ LinearMap.range H.coboundary) :
    ∃ N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points,
      (∀ p x, N p x ∈ 𝓝 x) ∧ H.VanishesAbove k N a := by
  obtain ⟨w, ⟨N, hN, hw⟩, _, ⟨v, rfl⟩, hv⟩ := Submodule.mem_sup.1 h
  refine ⟨N, hN, fun z hz g hg => ?_⟩
  rw [← toLevels_ofLevels hz] at hg ⊢
  rw [linearCombination_pullback hg]
  refine (congrArg _ (evalPullback_eq_zero (v := v) (fun p b q u hi hk hu => ?_)
    (isAbove_ofLevels hz) (boundary_ofLevels hz))).trans (smul_zero _)
  rw [← hv]
  exact (congrArg (· + H.coboundary v p b q u.1 u.2) ((mem_truncatedCochains_of_gt_iff
    (by omega)).1 (hw p b q u.1) u.2 hu)).trans (zero_add _)

end CompactifiedHypercovering

open CompactifiedHypercovering

/-- A class has weight at most `k` exactly when on every hypercovering it vanishes on the cycles of
labelled simplices above `k`. -/
theorem mem_weightFiltration_iff {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {i k : ℕ}
    {c : singularCohomologyB ℚ M ℚ i} : c ∈ Grassmannian.weightFiltration M X i k ↔
      ∀ H : CompactifiedHypercovering X (i + 1), H.IsWeightLE k c := by
  refine (Submodule.mem_iInf _).trans (forall_congr' fun H => ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨N, hN, h⟩ := exists_vanishesAbove ha
    exact ⟨a, N, rfl, hN, h⟩
  · rintro ⟨a, N, rfl, hN, h⟩
    obtain ⟨N', hN', hNN, hface⟩ := H.exists_neighbourhoods_face hN
    exact ⟨a, VanishesAbove.pullback_mem (LinearMap.mem_ker.1 a.2) hN' hface fun z hz => h z ⟨hz.1,
      fun p b q u hu t => ⟨(hz.2.1 p b q u hu t).1, fun j => hNN _ _ ((hz.2.1 p b q u hu t).2 j)⟩,
      hz.2.2⟩, rfl⟩

end FurtherNotions

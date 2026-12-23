/-
The chains of the open parts of a compactified hypercovering.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Compact
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Cochain
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Duality

/-!
# Chains of the open parts of a hypercovering

The cochains of a hypercovering are the functions on the simplices of its open parts, each with
points of the level as labels.  The coboundary is dual to a boundary of combinations of these.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.boundary H`: this boundary.

## Main results

* `FurtherNotions.CompactifiedHypercovering.coboundary_apply_eq`: the duality.
-/

open AlgebraicTopology CategoryTheory Finsupp Module Simplicial Topology

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

namespace FurtherNotions.CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}

/-! ### Chains -/

/-- The simplices of the open part of a level with labels. -/
abbrev Cell (H : CompactifiedHypercovering X r) (p : Fin (r + 1)) (b q : ℕ) : Type :=
  (Fin (b + 1) → (H.levels.obj p).points) × (TopCat.toSSet.obj (TopCat.of (H.openPart p))) _⦋q⦌

variable (H : CompactifiedHypercovering X r)

/-- The boundary of the simplices. -/
abbrev cellSum (p : Fin (r + 1)) (b q : ℕ) : (H.Cell p b (q + 1) →₀ ℤ) →ₗ[ℤ] H.Cell p b q →₀ ℤ :=
  alternatingSum fun j => Prod.map id ((TopCat.toSSet.obj (TopCat.of (H.openPart p))).δ j)

/-- The boundary of the labels. -/
abbrev labelSum (p : Fin (r + 1)) (b q : ℕ) : (H.Cell p (b + 1) q →₀ ℤ) →ₗ[ℤ] H.Cell p b q →₀ ℤ :=
  alternatingSum fun j : Fin (b + 2) => Prod.map (· ∘ j.succAbove) id

/-- The boundary from the faces of the levels. -/
abbrev levelSum (p : ℕ) (hp : p + 1 < r + 1) (b q : ℕ) :
    (H.Cell ⟨p + 1, hp⟩ b q →₀ ℤ) →ₗ[ℤ] H.Cell ⟨p, Nat.lt_of_succ_lt hp⟩ b q →₀ ℤ :=
  alternatingSum fun j => Prod.map (H.levels.face p hp j ∘ ·)
    (singularSimplexMap q (H.openPartFace p hp j))

/-- The chains of the triple complex. -/
abbrev Chain : Type := ∀ (p : Fin (r + 1)) (b q : ℕ), H.Cell p b q →₀ ℤ

/-- The boundary of the total complex. -/
def boundary : H.Chain →ₗ[ℤ] H.Chain :=
  LinearMap.pi fun p => LinearMap.pi fun b => LinearMap.pi fun q =>
    H.cellSum p b q ∘ₗ LinearMap.proj (q + 1) ∘ₗ LinearMap.proj b ∘ₗ LinearMap.proj p +
    (-1 : ℤ) ^ q • H.labelSum p b q ∘ₗ LinearMap.proj q ∘ₗ LinearMap.proj (b + 1) ∘ₗ
      LinearMap.proj p +
    (-1 : ℤ) ^ (q + b) • if hp : p.1 + 1 < r + 1 then
      H.levelSum p.1 hp b q ∘ₗ LinearMap.proj q ∘ₗ LinearMap.proj b ∘ₗ LinearMap.proj ⟨p.1 + 1, hp⟩
      else 0

/-- The chains of one degree. -/
def ofCells (p : Fin (r + 1)) (b q : ℕ) : (H.Cell p b q →₀ ℤ) →ₗ[ℤ] H.Chain :=
  LinearMap.single ℤ (fun p => ∀ b q, H.Cell p b q →₀ ℤ) p ∘ₗ
    LinearMap.single ℤ (fun b => ∀ q, H.Cell p b q →₀ ℤ) b ∘ₗ
      LinearMap.single ℤ (fun q => H.Cell p b q →₀ ℤ) q

theorem ofCells_same (p : Fin (r + 1)) (b q : ℕ) (c : H.Cell p b q →₀ ℤ) :
    H.ofCells p b q c p b q = c := by
  simp [ofCells]

theorem ofCells_ne {p p' : Fin (r + 1)} {b b' q q' : ℕ} (h : ¬(p' = p ∧ b' = b ∧ q' = q))
    (c : H.Cell p b q →₀ ℤ) : H.ofCells p b q c p' b' q' = 0 := by
  change Pi.single (M := fun p => ∀ b q, H.Cell p b q →₀ ℤ) p (Pi.single b (Pi.single q c))
    p' b' q' = 0
  by_cases hp : p' = p
  · subst hp
    rw [Pi.single_eq_same]
    by_cases hb : b' = b
    · subst hb
      rw [Pi.single_eq_same, Pi.single_eq_of_ne fun hq => h ⟨rfl, rfl, hq⟩]
    · rw [Pi.single_eq_of_ne hb, Pi.zero_apply]
  · rw [Pi.single_eq_of_ne hp, Pi.zero_apply, Pi.zero_apply]

theorem cellSum_ofCells_zero {p : Fin (r + 1)} {b : ℕ} (c : H.Cell p b 0 →₀ ℤ) (p' : Fin (r + 1))
    (b' q' : ℕ) : H.cellSum p' b' q' (H.ofCells p b 0 c p' b' (q' + 1)) = 0 := by
  rw [ofCells_ne _ (by simp), map_zero]

theorem cellSum_ofCells_succ {p : Fin (r + 1)} {b q : ℕ} (c : H.Cell p b (q + 1) →₀ ℤ)
    (p' : Fin (r + 1)) (b' q' : ℕ) : H.cellSum p' b' q' (H.ofCells p b (q + 1) c p' b' (q' + 1)) =
      H.ofCells p b q (H.cellSum p b q c) p' b' q' := by
  by_cases h : p' = p ∧ b' = b ∧ q' = q
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [ofCells_same, ofCells_same]
  · rw [ofCells_ne _ (by simpa using h), ofCells_ne _ h, map_zero]

theorem labelSum_ofCells_zero {p : Fin (r + 1)} {q : ℕ} (c : H.Cell p 0 q →₀ ℤ) (p' : Fin (r + 1))
    (b' q' : ℕ) : H.labelSum p' b' q' (H.ofCells p 0 q c p' (b' + 1) q') = 0 := by
  rw [ofCells_ne _ (by simp), map_zero]

theorem labelSum_ofCells_succ {p : Fin (r + 1)} {b q : ℕ} (c : H.Cell p (b + 1) q →₀ ℤ)
    (p' : Fin (r + 1)) (b' q' : ℕ) : H.labelSum p' b' q' (H.ofCells p (b + 1) q c p' (b' + 1) q') =
      H.ofCells p b q (H.labelSum p b q c) p' b' q' := by
  by_cases h : p' = p ∧ b' = b ∧ q' = q
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [ofCells_same, ofCells_same]
  · rw [ofCells_ne _ (by simpa using h), ofCells_ne _ h, map_zero]

theorem levelSum_ofCells_zero {b q : ℕ} (c : H.Cell 0 b q →₀ ℤ) (p' : ℕ) (hp' : p' + 1 < r + 1)
    (b' q' : ℕ) : H.levelSum p' hp' b' q' (H.ofCells 0 b q c ⟨p' + 1, hp'⟩ b' q') = 0 := by
  rw [ofCells_ne _ (by simp [Fin.ext_iff]), map_zero]

theorem levelSum_ofCells_succ {p : ℕ} (hp : p + 1 < r + 1) {b q : ℕ}
    (c : H.Cell ⟨p + 1, hp⟩ b q →₀ ℤ) (p' : ℕ) (hp' : p' + 1 < r + 1) (b' q' : ℕ) :
    H.levelSum p' hp' b' q' (H.ofCells ⟨p + 1, hp⟩ b q c ⟨p' + 1, hp'⟩ b' q') =
      H.ofCells ⟨p, Nat.lt_of_succ_lt hp⟩ b q (H.levelSum p hp b q c)
        ⟨p', Nat.lt_of_succ_lt hp'⟩ b' q' := by
  by_cases h : p' = p ∧ b' = b ∧ q' = q
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [ofCells_same, ofCells_same]
  · rw [ofCells_ne _ (by simpa [Fin.ext_iff] using h),
      ofCells_ne _ (by simpa [Fin.ext_iff] using h), map_zero]

theorem boundary_apply (w : H.Chain) (p : Fin (r + 1)) (b q : ℕ) : H.boundary w p b q =
    H.cellSum p b q (w p b (q + 1)) + (-1 : ℤ) ^ q • H.labelSum p b q (w p (b + 1) q) +
      (-1 : ℤ) ^ (q + b) • if hp : p.1 + 1 < r + 1 then H.levelSum p.1 hp b q (w ⟨p.1 + 1, hp⟩ b q)
        else 0 := by
  simp only [boundary, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.smul_apply]
  split_ifs <;> rfl

/-- The boundary of the chains of one degree. -/
theorem boundary_ofCells (p : Fin (r + 1)) (b q : ℕ) (c : H.Cell p b q →₀ ℤ) :
    H.boundary (H.ofCells p b q c) =
      (match q, c with
        | 0, _ => 0
        | q + 1, c => H.ofCells p b q (H.cellSum p b q c)) +
      (-1 : ℤ) ^ q • (match b, c with
        | 0, _ => 0
        | b + 1, c => H.ofCells p b q (H.labelSum p b q c)) +
      (-1 : ℤ) ^ (q + b) • (match p, c with
        | ⟨0, _⟩, _ => 0
        | ⟨p + 1, hp⟩, c => H.ofCells ⟨p, Nat.lt_of_succ_lt hp⟩ b q (H.levelSum p hp b q c)) := by
  funext p' b' q'
  rw [boundary_apply]
  simp only [Pi.add_apply, Pi.smul_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · cases q with
    | zero => exact H.cellSum_ofCells_zero c p' b' q'
    | succ q => exact H.cellSum_ofCells_succ c p' b' q'
  · cases b with
    | zero => simp [H.labelSum_ofCells_zero]
    | succ b =>
      dsimp only
      rw [H.labelSum_ofCells_succ]
      by_cases h : q' = q
      · rw [h]
      · rw [ofCells_ne _ fun h' => h h'.2.2, smul_zero, smul_zero]
  · obtain ⟨_ | p, hp⟩ := p
    · split_ifs with h
      · exact (congrArg _ (H.levelSum_ofCells_zero c _ h _ _)).trans (by simp)
      · simp
    · dsimp only
      split_ifs with h
      · refine (congrArg _ (H.levelSum_ofCells_succ hp c _ h _ _)).trans ?_
        by_cases h : b' = b ∧ q' = q
        · rw [h.1, h.2]
        · rw [ofCells_ne _ fun h' => h h'.2, smul_zero, smul_zero]
      · rw [ofCells_ne _ fun h' => h (by rw [h'.1]; exact hp), smul_zero, smul_zero]

theorem linearCombination_alternatingSum_single {α β : Type} {n : ℕ} (f : Fin n → α → β) (y : β → ℚ)
    (x : α) : linearCombination ℤ y (alternatingSum f (single x 1)) =
      ∑ j : Fin n, (-1 : ℚ) ^ (j : ℕ) * y (f j x) := by
  rw [WeightFiltration.linearCombination_alternatingSum, linearCombination_single, one_smul]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- The total coboundary is dual to the boundary. -/
theorem coboundary_apply_eq {Φ : H.Chain →ₗ[ℤ] ℚ} {v : H.Cochain} {p : Fin (r + 1)} {b q : ℕ}
    (h : ∀ (p' : Fin (r + 1)) b' q' c, p' + b' + q' + 1 = p + b + q →
      Φ (H.ofCells p' b' q' c) = linearCombination ℤ (fun u => v p' b' q' u.1 u.2) c)
    (u : H.Cell p b q) :
    H.coboundary v p b q u.1 u.2 = Φ (H.boundary (H.ofCells p b q (single u 1))) := by
  have e (n : ℕ) : (-1 : ℚ) ^ n = ((-1 : ℤ) ^ n : ℤ) := by push_cast; rfl
  rw [boundary_ofCells, map_add, map_add, map_smul, map_smul, zsmul_eq_mul, zsmul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) (e _) ?_))
    (congrArg₂ (· * ·) (e _) ?_)
  · cases q with
    | zero => exact (map_zero Φ).symm
    | succ q =>
      refine Eq.trans ?_ ((h p b q _ (by omega)).trans
        (linearCombination_alternatingSum_single _ _ u)).symm
      change ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) • v p b q u.1 _ = _
      simp only [zsmul_eq_mul, ← e]
      rfl
  · cases b with
    | zero => exact (map_zero Φ).symm
    | succ b =>
      refine Eq.trans ?_ ((h p b q _ (by omega)).trans
        (linearCombination_alternatingSum_single _ _ u)).symm
      exact Finset.sum_apply _ _ _
  · obtain ⟨_ | p, hp⟩ := p
    · exact (map_zero Φ).symm
    · refine Eq.trans ?_ ((h ⟨p, _⟩ b q _ (by simp; omega)).trans
        (linearCombination_alternatingSum_single _ _ u)).symm
      exact Finset.sum_apply _ _ _

/-- The map of a labelled simplex of the open part to the level. -/
def cellMap (p : Fin (r + 1)) (b q : ℕ) (u : H.Cell p b q) :
    LabelledSimplex (H.levels.obj p).points b q :=
  (u.1, singularSimplexMap q ⟨fun y => y.1.1, by fun_prop⟩ u.2)

theorem cellMap_injective (p : Fin (r + 1)) (b q : ℕ) : Function.Injective (H.cellMap p b q) :=
  fun _ _ h => Prod.ext (congrArg Prod.fst h :)
    (singularSimplexMap_injective q (fun y y' h => Subtype.ext (Prod.ext h
      (OnePoint.coe_injective (y.2.symm.trans ((congrArg (H.toBase p) h).trans y'.2)))))
      (congrArg Prod.snd h :))

theorem exists_cellMap_eq {p : Fin (r + 1)} {b q : ℕ}
    {u : LabelledSimplex (H.levels.obj p).points b q}
    (hu : ∀ t, H.toBase p (SingularSimplex.toMap u.2 t) ≠ OnePoint.infty) :
    ∃ u', H.cellMap p b q u' = u := by
  choose m hm using fun t => OnePoint.ne_infty_iff_exists.1 (hu t)
  have hc : Continuous m := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2
    (((H.continuous_toBase p).comp (SingularSimplex.toMap u.2).continuous).congr fun t =>
      (hm t).symm)
  let f : C(stdSimplex ℝ (Fin (q + 1)), H.openPart p) :=
    ⟨fun t => ⟨(SingularSimplex.toMap u.2 t, m t), (hm t).symm⟩,
      ((SingularSimplex.toMap u.2).continuous.prodMk hc).subtype_mk _⟩
  refine ⟨(u.1, SingularSimplex.ofMap f), Prod.ext rfl (SingularSimplex.ext_toMap fun t => ?_)⟩
  exact congrArg (fun y : H.openPart p => y.1.1)
    (DFunLike.congr_fun (SingularSimplex.toMap_ofMap f) t)

theorem alternatingSum_lmapDomain_cellMap {p : Fin (r + 1)} {b q : ℕ}
    (c : H.Cell p b (q + 1) →₀ ℤ) :
    alternatingSum (fun j => Prod.map id ((TopCat.toSSet.obj (TopCat.of _)).δ j))
      (lmapDomain ℤ ℤ (H.cellMap p b (q + 1)) c) =
      lmapDomain ℤ ℤ (H.cellMap p b q) (H.cellSum p b q c) := by
  refine (lmapDomain_alternatingSum (g := H.cellMap p b q) (g' := H.cellMap p b (q + 1))
    (f := fun j => Prod.map id ((TopCat.toSSet.obj (TopCat.of (H.openPart p))).δ j))
    (f' := fun j => Prod.map id ((TopCat.toSSet.obj (TopCat.of (H.levels.obj p).points)).δ j))
    (fun j x => ?_) c).symm
  exact Prod.ext rfl (δ_singularSimplexMap _ _ _ _).symm

theorem alternatingSum_lmapDomain_cellMap_label {p : Fin (r + 1)} {b q : ℕ}
    (c : H.Cell p (b + 1) q →₀ ℤ) :
    alternatingSum (fun j : Fin (b + 2) => Prod.map (· ∘ j.succAbove) id)
      (lmapDomain ℤ ℤ (H.cellMap p (b + 1) q) c) =
      lmapDomain ℤ ℤ (H.cellMap p b q) (H.labelSum p b q c) := by
  refine (lmapDomain_alternatingSum (g := H.cellMap p b q) (g' := H.cellMap p (b + 1) q)
    (f := fun j : Fin (b + 2) => Prod.map (· ∘ j.succAbove) id)
    (f' := fun j : Fin (b + 2) => Prod.map (· ∘ j.succAbove) id)
    (fun j x => ?_) c).symm
  rfl

theorem alternatingSum_lmapDomain_cellMap_level {p : ℕ} (hp : p + 1 < r + 1) {b q : ℕ}
    (c : H.Cell ⟨p + 1, hp⟩ b q →₀ ℤ) :
    alternatingSum (fun j => Prod.map (H.levels.face p hp j ∘ ·)
        ((TopCat.toSSet.map (TopCat.ofHom ⟨_, H.levels.continuous_face p hp j⟩)).app (.op ⦋q⦌)))
      (lmapDomain ℤ ℤ (H.cellMap ⟨p + 1, hp⟩ b q) c) =
      lmapDomain ℤ ℤ (H.cellMap ⟨p, Nat.lt_of_succ_lt hp⟩ b q) (H.levelSum p hp b q c) := by
  refine (lmapDomain_alternatingSum (g := H.cellMap ⟨p, Nat.lt_of_succ_lt hp⟩ b q)
    (g' := H.cellMap ⟨p + 1, hp⟩ b q)
    (f := fun j => Prod.map (H.levels.face p hp j ∘ ·)
      (singularSimplexMap q (H.openPartFace p hp j)))
    (f' := fun j => Prod.map (H.levels.face p hp j ∘ ·)
        ((TopCat.toSSet.map (TopCat.ofHom ⟨_, H.levels.continuous_face p hp j⟩)).app (.op ⦋q⦌)))
    (fun j x => ?_) c).symm
  rfl

/-- The signs between the two conventions for cycles. -/
def sgn (q : ℕ) : ℤ := ∏ m ∈ Finset.range q, (-1) ^ (m + 1)

theorem sgn_mul_sgn (q : ℕ) : sgn q * sgn q = 1 := by
  rw [sgn, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun m _ => by rw [← mul_pow]; norm_num

theorem sgn_ne_zero (q : ℕ) : sgn q ≠ 0 := left_ne_zero_of_mul_eq_one (sgn_mul_sgn q)

theorem sgn_succ_smul_eq_iff {A : Type*} [AddCommGroup A] {q b : ℕ} {x y z : A} :
    sgn (q + 1) • x = sgn q • y + (-1 : ℤ) ^ b • sgn q • z ↔
      x + (-1 : ℤ) ^ q • y + (-1 : ℤ) ^ (q + b) • z = 0 := by
  have h : sgn (q + 1) = -((-1) ^ q * sgn q) := by
    rw [sgn, Finset.prod_range_succ, ← sgn]
    ring
  have h1 : sgn (q + 1) • x - (sgn q • y + (-1 : ℤ) ^ b • sgn q • z) =
      -(((-1) ^ q * sgn q) • (x + (-1 : ℤ) ^ q • y + (-1 : ℤ) ^ (q + b) • z)) := by
    rw [h]
    rcases neg_one_pow_eq_or ℤ q with hq | hq <;> rw [pow_add, hq] <;> module
  have h2 : ((-1) ^ q * sgn q) * ((-1) ^ q * sgn q) = 1 := by
    rw [mul_mul_mul_comm, sgn_mul_sgn, ← mul_pow]
    norm_num
  rw [← sub_eq_zero, h1, neg_eq_zero]
  refine ⟨fun h3 => ?_, fun h3 => by rw [h3, smul_zero]⟩
  have h4 := congrArg (((-1 : ℤ) ^ q * sgn q) • ·) h3
  rwa [smul_zero, smul_smul, h2, one_smul] at h4

theorem pullback_apply {i : ℕ} (a : singularCochain M ℚ i) (u : H.Cell 0 0 i) :
    H.pullback i a 0 0 i u.1 u.2 = a (singularSimplexMap i H.openPartMap u.2) :=
  congrFun (H.pullback_same a u.1) u.2

end FurtherNotions.CompactifiedHypercovering

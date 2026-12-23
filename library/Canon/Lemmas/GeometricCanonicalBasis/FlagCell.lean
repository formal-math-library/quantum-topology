import Canon.Lemmas.GeometricCanonicalBasis.BlockUnipotent
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Find

/-!
# Schubert cells in the charts of a flag variety

Over a field every flag in `K^κ` has an adapted basis in reduced echelon form. The places of the
leading coordinates sort the flags into cells; a cell is the part of a chart where some of the
coordinates vanish. If a flag in the cell of `p` lies in the chart of `q`, then `p` comes before `q`
in a total order, so the flags in the first charts of a list are those in the first cells.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

section Echelon

variable {κ K : Type*} [LinearOrder κ] [Finite κ] [Field K]

/-- The places where a non-zero vector of the subspace `F` can have its first non-zero
coordinate. -/
def leadingPlaces (F : Submodule K (κ → K)) : Set κ :=
  {a | ∃ v ∈ F, v a ≠ 0 ∧ ∀ b < a, v b = 0}

/-- A vector of a subspace that vanishes at the leading places is zero. -/
theorem eq_zero_of_forall_leadingPlaces {F : Submodule K (κ → K)} {v : κ → K} (hv : v ∈ F)
    (h : ∀ a ∈ leadingPlaces F, v a = 0) : v = 0 := by
  by_contra hne
  obtain ⟨a, ha, hmin⟩ := (Set.toFinite {a | v a ≠ 0}).exists_minimal (Function.ne_iff.1 hne)
  refine ha (h a ⟨v, hv, ha, fun b hb => ?_⟩)
  by_contra hb0
  exact (hmin hb0 hb.le).not_gt hb

/-- The reduced echelon basis of a subspace. -/
theorem exists_echelon (F : Submodule K (κ → K)) {a : κ} (ha : a ∈ leadingPlaces F) :
    ∃ w ∈ F, w a = 1 ∧ (∀ b < a, w b = 0) ∧ ∀ b ∈ leadingPlaces F, b ≠ a → w b = 0 := by
  classical
  have := Fintype.ofFinite κ
  induction a using WellFoundedGT.induction with
  | ind a ih =>
    obtain ⟨v, hv, hva, hlt⟩ := ha
    choose! w hw using ih
    let s : Finset κ := {b | a < b ∧ b ∈ leadingPlaces F}
    have hs {b : κ} : b ∈ s ↔ a < b ∧ b ∈ leadingPlaces F := by simp [s]
    refine ⟨(v a)⁻¹ • (v - ∑ b ∈ s, v b • w b), F.smul_mem _ (F.sub_mem hv
      (F.sum_mem fun b hb => F.smul_mem _ (hw b (hs.1 hb).1 (hs.1 hb).2).1)), ?_, ?_, ?_⟩
    · have h0 : ∑ b ∈ s, v b * w b a = 0 := Finset.sum_eq_zero fun b hb => by
        rw [(hw b (hs.1 hb).1 (hs.1 hb).2).2.2.1 a (hs.1 hb).1, mul_zero]
      simp [h0, hva]
    · intro c hc
      have h0 : ∑ b ∈ s, v b * w b c = 0 := Finset.sum_eq_zero fun b hb => by
        rw [(hw b (hs.1 hb).1 (hs.1 hb).2).2.2.1 c (hc.trans (hs.1 hb).1), mul_zero]
      simp [h0, hlt c hc]
    · intro c hc hca
      rcases hca.lt_or_gt with hlt' | hgt
      · have h0 : ∑ b ∈ s, v b * w b c = 0 := Finset.sum_eq_zero fun b hb => by
          rw [(hw b (hs.1 hb).1 (hs.1 hb).2).2.2.1 c (hlt'.trans (hs.1 hb).1), mul_zero]
        simp [h0, hlt c hlt']
      · have h0 : ∑ b ∈ s, v b * w b c = v c := by
          rw [Finset.sum_eq_single c]
          · rw [(hw c hgt hc).2.1, mul_one]
          · intro b hb hbc
            rw [(hw b (hs.1 hb).1 (hs.1 hb).2).2.2.2 c hc hbc.symm, mul_zero]
          · exact fun h => absurd (hs.2 ⟨hgt, hc⟩) h
        simp [h0]

/-- A subspace has as many leading places as its dimension. -/
theorem card_leadingPlaces (F : Submodule K (κ → K)) :
    Nat.card (leadingPlaces F) = Module.finrank K F := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite (leadingPlaces F)
  let f : F →ₗ[K] (leadingPlaces F → K) :=
    (LinearMap.funLeft K K Subtype.val).comp F.subtype
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun v hv => Subtype.ext ?_, fun c => ?_⟩
    · exact eq_zero_of_forall_leadingPlaces v.2 fun a ha => congrFun hv ⟨a, ha⟩
    · choose w hw using fun a : leadingPlaces F => exists_echelon F a.2
      refine ⟨⟨∑ a, c a • w a, F.sum_mem fun a _ => F.smul_mem _ (hw a).1⟩, funext fun a => ?_⟩
      change (∑ b, c b • w b) (a : κ) = c a
      rw [Finset.sum_apply, Finset.sum_eq_single a]
      · simp [(hw a).2.1]
      · intro b _ hba
        simp [(hw b).2.2.2 a a.2 fun h => hba (Subtype.ext h.symm)]
      · simp
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end Echelon

/-- The numbers of values from `r` on and from `r + 1` on differ by the number of values `r`. -/
theorem card_le_eq_add {α : Type*} [Finite α] (f : α → ℕ) (r : ℕ) :
    Nat.card {x // r ≤ f x} = Nat.card {x // f x = r} + Nat.card {x // r + 1 ≤ f x} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter_univ, Finset.mem_union]
    omega
  · refine Finset.disjoint_filter.2 fun x _ h => ?_
    omega

/-- Two functions to the natural numbers with equally many values from each number on agree up to a
bijection. -/
theorem exists_equiv_of_card_le_eq {J κ : Type*} [Finite J] [Finite κ] {ρ : J → ℕ} {p : κ → ℕ}
    (h : ∀ r, Nat.card {j // r ≤ ρ j} = Nat.card {a // r ≤ p a}) :
    ∃ σ : J ≃ κ, ∀ j, p (σ j) = ρ j := by
  have key (r : ℕ) : Nat.card {j // ρ j = r} = Nat.card {a // p a = r} := by
    have h1 := h r
    rw [card_le_eq_add, card_le_eq_add p, h (r + 1)] at h1
    omega
  exact ⟨Equiv.ofFiberEquiv fun r => Classical.choice (Finite.card_eq.1 (key r)),
    fun j => Equiv.ofFiberEquiv_map _ j⟩

/-- The ways to distribute the places `κ` to the blocks of `J`: the functions that give to each
place the number of its block. -/
def BlockPlacement {J : Type*} (ρ : J → ℕ) (κ : Type*) : Type _ :=
  Set.range fun σ : J ≃ κ => ρ ∘ σ.symm

namespace BlockPlacement

variable {J κ : Type*} {ρ : J → ℕ}

instance [Finite J] [Finite κ] : Finite (BlockPlacement ρ κ) :=
  inferInstanceAs (Finite (Set.range fun σ : J ≃ κ => ρ ∘ σ.symm))

/-- A bijection that gives the distribution `p`. -/
noncomputable def equiv (p : BlockPlacement ρ κ) : J ≃ κ := p.2.choose

/-- The bijection of a distribution puts each element of a block into a place of this block. -/
theorem apply_equiv (p : BlockPlacement ρ κ) (j : J) : p.1 (p.equiv j) = ρ j :=
  (congrFun p.2.choose_spec (p.equiv j)).symm.trans (congrArg ρ (p.equiv.symm_apply_apply j))

end BlockPlacement

section Cell

variable {J κ K : Type*} [Fintype J] [DecidableEq J] [LinearOrder κ] [Finite κ] [Field K]

omit [DecidableEq J] in
/-- For each flag there is a bijection that takes the blocks from `r` on to the leading places of
the `r`-th step. -/
theorem exists_equiv_leadingPlaces (ρ : J → ℕ) (b : Module.Basis J K (κ → K)) :
    ∃ σ : J ≃ κ, ∀ r j, σ j ∈ leadingPlaces (flagStep ρ b r) ↔ r ≤ ρ j := by
  classical
  obtain ⟨R, hR⟩ := (Set.finite_range ρ).bddAbove
  have hdim (r : ℕ) : Nat.card (leadingPlaces (flagStep ρ b r)) = Nat.card {j // r ≤ ρ j} := by
    rw [card_leadingPlaces, flagStep, Set.image_eq_range]
    exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans
      (Nat.card_eq_fintype_card).symm
  have hanti {r s : ℕ} (h : r ≤ s) {a : κ} (ha : a ∈ leadingPlaces (flagStep ρ b s)) :
      a ∈ leadingPlaces (flagStep ρ b r) := by
    obtain ⟨v, hv, h1⟩ := ha
    exact ⟨v, flagStep_antitone ρ b h hv, h1⟩
  have hzero (a : κ) : a ∈ leadingPlaces (flagStep ρ b 0) := by
    refine ⟨Pi.single a 1, ?_, by simp, fun c hc => Pi.single_eq_of_ne hc.ne 1⟩
    simp [flagStep]
  have hlarge {r : ℕ} (a : κ) (ha : a ∈ leadingPlaces (flagStep ρ b r)) : r ≤ R := by
    obtain ⟨v, hv, hva, -⟩ := ha
    by_contra hr
    have hempty : {j | r ≤ ρ j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun j hj => hr (le_trans hj (hR ⟨j, rfl⟩))
    rw [flagStep, hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hv
    exact hva (by rw [hv, Pi.zero_apply])
  let p (a : κ) : ℕ := Nat.findGreatest (fun r => a ∈ leadingPlaces (flagStep ρ b r)) R
  have hp (r : ℕ) (a : κ) : r ≤ p a ↔ a ∈ leadingPlaces (flagStep ρ b r) :=
    ⟨fun h => hanti h (Nat.findGreatest_spec (P := fun r => a ∈ leadingPlaces (flagStep ρ b r))
      R.zero_le (hzero a)), fun h => Nat.le_findGreatest (hlarge a h) h⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_of_card_le_eq (ρ := ρ) (p := p) fun r => by
    rw [← hdim]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => (hp r a).symm)
  exact ⟨σ, fun r j => by rw [← hp, hσ]⟩

omit [Finite κ] in
/-- A square matrix lies in the cell of the bijection `σ` when its entry in place `(i, j)` is that
of the identity matrix unless `ρ i < ρ j` and `σ j < σ i`. -/
def IsCellMatrix {R : Type*} [Zero R] [One R] (ρ : J → ℕ) (σ : J ≃ κ) (u : Matrix J J R) : Prop :=
  ∀ i j, ¬ (ρ i < ρ j ∧ σ j < σ i) → u i j = (1 : Matrix J J R) i j

omit [Fintype J] [Finite κ] in
/-- The matrices of a cell are block unipotent. -/
theorem IsCellMatrix.isBlockUnipotent {R : Type*} [CommRing R] {ρ : J → ℕ} {σ : J ≃ κ}
    {u : Matrix J J R} (hu : IsCellMatrix ρ σ u) : IsBlockUnipotent ρ u :=
  fun i j h => hu i j fun h' => h h'.1

omit [Fintype J] [Finite κ] in
/-- A ring homomorphism takes the matrices of a cell to matrices of the same cell. -/
theorem IsCellMatrix.map {R S : Type*} [CommRing R] [CommRing S] {ρ : J → ℕ} {σ : J ≃ κ}
    {u : Matrix J J R} (hu : IsCellMatrix ρ σ u) (φ : R →+* S) : IsCellMatrix ρ σ (u.map φ) := by
  intro i j hij
  rw [Matrix.map_apply, hu i j hij, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- A bijection that takes the blocks from `r` on to the leading places of the `r`-th step, for all
`r`, gives a cell that contains the flag. -/
theorem exists_isCellMatrix (ρ : J → ℕ) (b : Module.Basis J K (κ → K)) {σ : J ≃ κ}
    (hσ : ∀ r j, σ j ∈ leadingPlaces (flagStep ρ b r) ↔ r ≤ ρ j) :
    ∃ u : Matrix J J K, IsCellMatrix ρ σ u ∧
      ∀ r, flagStep ρ b r = flagStep ρ (chartVector σ u) r := by
  choose w hw hw1 hlt hne using fun j => exists_echelon _ ((hσ (ρ j) j).2 le_rfl)
  have hcell : IsCellMatrix ρ σ (Matrix.of fun i j => w j (σ i)) := by
    intro i j hij
    rw [Matrix.of_apply, Matrix.one_apply]
    split_ifs with h
    · rw [h, hw1]
    · rcases lt_or_ge (ρ i) (ρ j) with h1 | h1
      · exact hlt j _ ((not_lt.1 fun h2 => hij ⟨h1, h2⟩).lt_of_ne (σ.injective.ne h))
      · exact hne j _ ((hσ _ _).2 h1) (σ.injective.ne h)
  have hu : IsBlockUnipotent ρ (Matrix.of fun i j => w j (σ i)) :=
    fun i j hij => hcell i j fun h => hij h.1
  have hchart (j : J) : chartVector σ (Matrix.of fun i j => w j (σ i)) j = w j := by
    ext a
    simp [chartVector]
  refine ⟨_, hcell, fun r => (isUnit_minor_of_flagStep_le (Submodule.span_le.2 ?_)
    (hu.isUnit_minor σ r)).2⟩
  rintro _ ⟨j, hj, rfl⟩
  rw [hchart]
  exact flagStep_antitone ρ b hj (hw j)

omit [Finite κ] in
/-- If a flag in the cell of `σ` lies in the chart of `τ`, there is for each step a permutation of
the blocks from there on under which `τ` is not below `σ`. -/
theorem exists_perm_le {ρ : J → ℕ} {σ τ : J ≃ κ} {u v : Matrix J J K} (hu : IsCellMatrix ρ σ u)
    (hv : IsBlockUnipotent ρ v) {r : ℕ}
    (h : flagStep ρ (chartVector σ u) r = flagStep ρ (chartVector τ v) r) :
    ∃ π : Equiv.Perm {j // r ≤ ρ j}, ∀ j : {j // r ≤ ρ j}, σ j ≤ τ (π j) := by
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).1
    (isUnit_minor_of_flagStep_le h.ge (hv.isUnit_minor τ r)).1).ne_zero
  rw [Matrix.det_apply] at hdet
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨π, fun j => ?_⟩
  have hj := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul hπ) j (Finset.mem_univ j)
  by_contra hlt
  refine hj ?_
  rw [Matrix.of_apply, chartVector, hu _ _ fun h => hlt (by simpa using h.2.le),
    Matrix.one_apply_ne fun h => hlt (σ.symm_apply_eq.1 h).ge]

/-- Every flag lies in the cell of some distribution of the places. -/
theorem exists_blockPlacement (ρ : J → ℕ) (b : Module.Basis J K (κ → K)) :
    ∃ (p : BlockPlacement ρ κ) (u : Matrix J J K), IsCellMatrix ρ p.equiv u ∧
      ∀ r, flagStep ρ b r = flagStep ρ (chartVector p.equiv u) r := by
  obtain ⟨σ, hσ⟩ := exists_equiv_leadingPlaces ρ b
  let p : BlockPlacement ρ κ := ⟨_, σ, rfl⟩
  refine ⟨p, exists_isCellMatrix ρ b fun r j => ?_⟩
  rw [← σ.apply_symm_apply (p.equiv j), hσ, ← p.apply_equiv j]
  rfl

end Cell

section Level

variable {J K : Type*} [Fintype J] {n : ℕ}

/-- The level of the cell of a bijection: cells of lower level are larger. -/
def cellLevel (ρ : J → ℕ) (σ : J ≃ Fin n) : ℕ := ∑ j, (ρ j + 1) * σ j

/-- The level as a sum over the steps of the flag. -/
theorem cellLevel_eq_sum {ρ : J → ℕ} (σ : J ≃ Fin n) {R : ℕ} (hR : ∀ j, ρ j ≤ R) :
    cellLevel ρ σ = ∑ r ∈ Finset.range (R + 1), ∑ j : {j // r ≤ ρ j}, (σ j : ℕ) := by
  have (r : ℕ) : ∑ j : {j // r ≤ ρ j}, (σ j : ℕ) = ∑ j, if r ≤ ρ j then (σ j : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun j => r ≤ ρ j) (fun j => by simp)
      fun j => (σ j : ℕ)).symm
  simp_rw [this]
  rw [Finset.sum_comm, cellLevel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [show (Finset.range (R + 1)).filter (fun r => r ≤ ρ j) = Finset.range (ρ j + 1) from ?_,
    Finset.card_range]
  ext r
  have := hR j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable [DecidableEq J] [Field K]

/-- If a flag in the cell of `σ` lies in the chart of `τ`, then the level of `σ` is at most that of
`τ`, and if they are equal then `σ` and `τ` distribute the places in the same way. -/
theorem cellLevel_le {ρ : J → ℕ} {σ τ : J ≃ Fin n} {u v : Matrix J J K} (hu : IsCellMatrix ρ σ u)
    (hv : IsBlockUnipotent ρ v)
    (h : ∀ r, flagStep ρ (chartVector σ u) r = flagStep ρ (chartVector τ v) r) :
    cellLevel ρ σ ≤ cellLevel ρ τ ∧
      (cellLevel ρ σ = cellLevel ρ τ → ∀ j, ρ (σ.symm (τ j)) = ρ j) := by
  obtain ⟨R, hR⟩ := (Set.finite_range ρ).bddAbove
  have hR' (j : J) : ρ j ≤ R := hR ⟨j, rfl⟩
  choose π hπ using fun r => exists_perm_le hu hv (h r)
  have hcomp (r : ℕ) : ∑ j : {j // r ≤ ρ j}, (τ (π r j) : ℕ) = ∑ j : {j // r ≤ ρ j}, (τ j : ℕ) :=
    Equiv.sum_comp (π r) fun j : {j // r ≤ ρ j} => (τ j : ℕ)
  have hle (r : ℕ) : ∑ j : {j // r ≤ ρ j}, (σ j : ℕ) ≤ ∑ j : {j // r ≤ ρ j}, (τ j : ℕ) :=
    hcomp r ▸ Finset.sum_le_sum fun j _ => Fin.le_def.1 (hπ r j)
  rw [cellLevel_eq_sum σ hR', cellLevel_eq_sum τ hR']
  refine ⟨Finset.sum_le_sum fun r _ => hle r, fun heq => ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le fun r _ => hle r] at heq
  have key (r : ℕ) (j : {j // r ≤ ρ j}) : σ j = τ (π r j) := by
    have hr := heq r (Finset.mem_range.2 (Nat.lt_succ_of_le (j.2.trans (hR' j))))
    rw [← hcomp, Finset.sum_eq_sum_iff_of_le fun j _ => Fin.le_def.1 (hπ r j)] at hr
    exact Fin.ext (hr j (Finset.mem_univ j))
  intro j
  refine le_antisymm ?_ ?_
  · have h1 := key _ ⟨σ.symm (τ j), le_rfl⟩
    have h2 := (π _ ⟨σ.symm (τ j), le_rfl⟩).2
    rw [σ.apply_symm_apply, τ.apply_eq_iff_eq] at h1
    rwa [← h1] at h2
  · have := key _ ((π (ρ j)).symm ⟨j, le_rfl⟩)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, σ.symm_apply_apply]
    exact ((π (ρ j)).symm ⟨j, le_rfl⟩).2

/-- If a flag in the cell of `p` lies in the chart of `q`, then the level of `p` is less than that
of `q`, or `p` and `q` are equal. -/
theorem lt_or_eq_of_blockPlacement {ρ : J → ℕ} {p q : BlockPlacement ρ (Fin n)} {u v : Matrix J J K}
    (hu : IsCellMatrix ρ p.equiv u) (hv : IsBlockUnipotent ρ v)
    (h : ∀ r, flagStep ρ (chartVector p.equiv u) r = flagStep ρ (chartVector q.equiv v) r) :
    cellLevel ρ p.equiv < cellLevel ρ q.equiv ∨ p = q := by
  obtain ⟨h₁, h₂⟩ := cellLevel_le hu hv h
  refine h₁.lt_or_eq.imp_right fun heq => Subtype.ext (funext fun a => ?_)
  obtain ⟨j, rfl⟩ := q.equiv.surjective a
  rw [q.apply_equiv, ← h₂ heq, ← p.apply_equiv, Equiv.apply_symm_apply]

end Level

end ComparisonTheorems.GeometricCanonicalBasis

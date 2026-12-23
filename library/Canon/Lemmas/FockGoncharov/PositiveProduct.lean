/-
Products of positive triangular matrices stay away from the identity and from crossings.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.FockGoncharov.PositiveFrame
import Mathlib.Topology.Instances.Matrix

/-!
# Products of positive triangular matrices

A step is an invertible triangular matrix whose entries in the triangle are all positive.  A product
of non-negative matrices that ends in a step from a finite family lies in a closed set of
`PGL_m(ℝ)` that contains neither the identity nor an antidiagonal matrix of alternating signs:
some ratio of an entry next to the diagonal to a diagonal one is bounded below.

## Main statements

* `FockGoncharov.IsCrossing.isPositiveStep_mul`: a turn followed by a crossing is a step.
* `FockGoncharov.isClosed_coneImage`, `FockGoncharov.one_notMem_coneImage`,
  `FockGoncharov.crossing_notMem_coneImage`: the closed set.
* `FockGoncharov.complexify_injective`: `PGL_m(ℝ)` is a subgroup of `PGL_m(ℂ)`.
-/

open Matrix Topology
open scoped MatrixGroups

namespace FockGoncharov

variable {m : ℕ}

/-- A triangular real matrix, positive in its triangle, upper or lower. -/
def IsPositiveStep (N : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, if i ≤ j then 0 < N i j else N i j = 0) ∨
    (∀ i j, if j ≤ i then 0 < N i j else N i j = 0)

theorem IsPositiveStep.nonneg {N : Matrix (Fin m) (Fin m) ℝ} (h : IsPositiveStep N)
    (i j : Fin m) : 0 ≤ N i j := by
  rcases h with h | h <;> have h1 := h i j <;> split_ifs at h1 <;> linarith

/-- The product of a crossing and a matrix picks the reversed rows. -/
theorem IsCrossing.mul_apply {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsCrossing S)
    (N : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : (S * N) i j = S i i.rev * N i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · intro k _ hk
    have h := hS i k
    rw [if_neg hk] at h
    rw [h, zero_mul]
  · simp

/-- A turn followed by a crossing is a step, up to a sign. -/
theorem IsCrossing.isPositiveStep_mul {S N : Matrix (Fin m) (Fin m) ℝ} (hS : IsCrossing S)
    (hN : IsLowerTurn N ∨ IsUpperTurn N) :
    IsPositiveStep ((-1 : ℝ) ^ (m - 1) • (S * N)) := by
  have hsign : ∀ i : Fin m, ((-1 : ℝ) ^ (m - 1)) = (-1) ^ (i : ℕ) * (-1) ^ (i.rev : ℕ) := by
    intro i
    rw [← pow_add]
    congr 1
    simp [Fin.val_rev]
    omega
  have hrow : ∀ i j, ((-1 : ℝ) ^ (m - 1) • (S * N)) i j =
      (-1) ^ (i : ℕ) * S i i.rev * ((-1) ^ (i.rev : ℕ) * N i.rev j) := fun i j => by
    rw [Matrix.smul_apply, hS.mul_apply, hsign i, smul_eq_mul]
    ring
  have hS' : ∀ i : Fin m, 0 < (-1) ^ (i : ℕ) * S i i.rev := fun i => by
    have h := hS i i.rev
    rwa [if_pos rfl] at h
  rcases hN with hN | hN
  · refine Or.inr fun i j => ?_
    have h := hN i.rev j
    rw [Fin.rev_rev] at h
    rw [hrow]
    split_ifs at h ⊢
    · exact mul_pos (hS' i) h
    · simp [h]
  · refine Or.inl fun i j => ?_
    have h := hN i.rev j
    rw [Fin.rev_rev] at h
    rw [hrow]
    split_ifs at h ⊢
    · exact mul_pos (hS' i) h
    · simp [h]

/-- The inverse of a crossing is a multiple of a crossing. -/
theorem IsCrossing.exists_inverse {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsCrossing S) :
    ∃ S', IsCrossing S' ∧ S * S' = (-1 : ℝ) ^ (m - 1) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hne : ∀ i : Fin m, S i i.rev ≠ 0 := fun i h0 => by
    have h := hS i i.rev
    rw [if_pos rfl, h0, mul_zero] at h
    exact lt_irrefl _ h
  have hsign : ∀ i : Fin m, ((-1 : ℝ) ^ (m - 1)) = (-1) ^ (i : ℕ) * (-1) ^ (i.rev : ℕ) := by
    intro i
    rw [← pow_add]
    congr 1
    simp [Fin.val_rev]
    omega
  refine ⟨Matrix.of fun i j => if j = i.rev then (-1 : ℝ) ^ (m - 1) / S i.rev i else 0,
    fun i j => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs
    · have h := hS i.rev i
      rw [if_pos (Fin.rev_rev i).symm] at h
      have e : (-1 : ℝ) ^ (i : ℕ) * ((-1) ^ (m - 1) / S i.rev i) =
          ((-1) ^ (i : ℕ)) ^ 2 * (((-1) ^ (i.rev : ℕ)) ^ 2 / ((-1) ^ (i.rev : ℕ) * S i.rev i)) := by
        rw [hsign i]
        field_simp
      rw [e]
      have : ∀ n : ℕ, (0 : ℝ) < ((-1 : ℝ) ^ n) ^ 2 := fun n => by positivity
      exact mul_pos (this _) (div_pos (this _) h)
    · rfl
  · ext i j
    rw [hS.mul_apply]
    simp only [Matrix.of_apply, Fin.rev_rev, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h
      simp [mul_div_cancel₀ _ (hne i)]
    · simp [h, Ne.symm h]

/-! ### The closed set -/

variable (hm : 2 ≤ m)

/-- The matrices whose two antidiagonal entries of the first rows have no opposite signs and one
of whose two ratios of a next-to-diagonal entry to a diagonal one is at least `c`. -/
def productCone (c : ℝ) : Set (GL (Fin m) ℝ) :=
  {g | 0 ≤ g.1 ⟨0, by omega⟩ ⟨m - 1, by omega⟩ * g.1 ⟨1, by omega⟩ ⟨m - 2, by omega⟩ ∧
    (c * |g.1 ⟨0, by omega⟩ ⟨0, by omega⟩| ≤ |g.1 ⟨0, by omega⟩ ⟨1, by omega⟩| ∨
      c * |g.1 ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩| ≤
        |g.1 ⟨m - 1, by omega⟩ ⟨m - 2, by omega⟩|)}

/-- The image of the cone in `PGL_m(ℝ)`. -/
def coneImage (c : ℝ) : Set (RealPGL m) :=
  QuotientGroup.mk '' productCone hm c

theorem exists_scalar_of_mk_eq {g g' : GL (Fin m) ℝ}
    (h : (g : RealPGL m) = (g' : RealPGL m)) :
    ∃ u : ℝ, u ≠ 0 ∧ ∀ i j, g'.1 i j = u * g.1 i j := by
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 (show ProjGenLinGroup.mk g =
    ProjGenLinGroup.mk g' from h)
  refine ⟨u, u.ne_zero, fun i j => ?_⟩
  rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar]
  simp [Matrix.mul_apply, Matrix.diagonal, mul_comm]

theorem preimage_coneImage (c : ℝ) :
    QuotientGroup.mk ⁻¹' coneImage hm c = productCone hm c := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro g ⟨g', ⟨h1, h2⟩, hgg'⟩
  obtain ⟨u, hu, hu'⟩ := exists_scalar_of_mk_eq hgg'
  refine ⟨?_, h2.imp (fun h => ?_) (fun h => ?_)⟩
  · simp only [hu']
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg u) h1
  · simp only [hu', abs_mul, ← mul_assoc, mul_comm c |u|]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg u)
  · simp only [hu', abs_mul, ← mul_assoc, mul_comm c |u|]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg u)

theorem isClosed_coneImage (c : ℝ) : IsClosed (coneImage hm c) := by
  refine (QuotientGroup.isQuotientMap_mk _).isClosed_preimage.1 ?_
  rw [preimage_coneImage]
  have e : ∀ i j : Fin m, Continuous fun g : GL (Fin m) ℝ => g.1 i j := fun i j =>
    Units.continuous_val.matrix_elem i j
  refine (isClosed_le continuous_const ((e _ _).mul (e _ _))).inter
    ((isClosed_le (continuous_const.mul ((e _ _).abs)) (e _ _).abs).union
      (isClosed_le (continuous_const.mul ((e _ _).abs)) (e _ _).abs))

theorem one_notMem_coneImage {c : ℝ} (hc : 0 < c) : (1 : RealPGL m) ∉ coneImage hm c := by
  intro h
  have h' : (1 : GL (Fin m) ℝ) ∈ QuotientGroup.mk ⁻¹' coneImage hm c := h
  rw [preimage_coneImage] at h'
  obtain ⟨-, h1 | h1⟩ := h'
  · simp at h1
    linarith
  · have : ¬m - 1 = m - 2 := by omega
    simp [this] at h1
    linarith

theorem crossing_notMem_coneImage {c : ℝ} {g : GL (Fin m) ℝ}
    (hg : IsCrossing (g : Matrix (Fin m) (Fin m) ℝ)) : (g : RealPGL m) ∉ coneImage hm c := by
  intro h
  have h' : g ∈ QuotientGroup.mk ⁻¹' coneImage hm c := h
  rw [preimage_coneImage] at h'
  have e0 := hg ⟨0, by omega⟩ ⟨m - 1, by omega⟩
  have e1 := hg ⟨1, by omega⟩ ⟨m - 2, by omega⟩
  rw [if_pos (Fin.ext (by simp [Fin.val_rev]))] at e0 e1
  simp only [pow_zero, one_mul, pow_one, neg_mul] at e0 e1
  have := h'.1
  nlinarith

/-- A non-negative matrix times a step whose ratios are at least `c` lies in the cone. -/
theorem mul_mem_productCone {c : ℝ} {Q L : GL (Fin m) ℝ}
    (hQ : ∀ i j, 0 ≤ (Q : Matrix (Fin m) (Fin m) ℝ) i j)
    (hL : IsPositiveStep (L : Matrix (Fin m) (Fin m) ℝ))
    (h0 : (∀ i j, if i ≤ j then 0 < L.1 i j else L.1 i j = 0) →
      c * L.1 ⟨0, by omega⟩ ⟨0, by omega⟩ ≤ L.1 ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h1 : (∀ i j, if j ≤ i then 0 < L.1 i j else L.1 i j = 0) →
      c * L.1 ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ ≤ L.1 ⟨m - 1, by omega⟩ ⟨m - 2, by omega⟩) :
    Q * L ∈ productCone hm c := by
  have hnn : ∀ i j, 0 ≤ (Q * L).1 i j := fun i j => by
    rw [Units.val_mul, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hQ i k) (hL.nonneg k j)
  refine ⟨mul_nonneg (hnn _ _) (hnn _ _), ?_⟩
  have hterm : ∀ i k j, Q.1 i k * L.1 k j ≤ (Q * L).1 i j := fun i k j => by
    rw [Units.val_mul, Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun k => Q.1 i k * L.1 k j)
      (fun k _ => mul_nonneg (hQ i k) (hL.nonneg k j)) (Finset.mem_univ k)
  rcases hL with hU | hU
  · refine Or.inl ?_
    set i₀ : Fin m := ⟨0, by omega⟩
    have e : (Q * L).1 i₀ i₀ = Q.1 i₀ i₀ * L.1 i₀ i₀ := by
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i₀]
      · intro k _ hk
        have h := hU k i₀
        rw [if_neg (fun hle => hk (le_antisymm hle (Nat.zero_le _)))] at h
        rw [h, mul_zero]
      · simp
    rw [abs_of_nonneg (hnn _ _), abs_of_nonneg (hnn _ _), e]
    refine le_trans ?_ (hterm i₀ i₀ _)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h0 hU) (hQ _ _)
  · refine Or.inr ?_
    set l : Fin m := ⟨m - 1, by omega⟩
    have e : (Q * L).1 l l = Q.1 l l * L.1 l l := by
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single l]
      · intro k _ hk
        have h := hU k l
        rw [if_neg (fun hle => hk (le_antisymm (Fin.le_def.2 (by simp [l]; omega)) hle))] at h
        rw [h, mul_zero]
      · simp
    rw [abs_of_nonneg (hnn _ _), abs_of_nonneg (hnn _ _), e]
    refine le_trans ?_ (hterm l l _)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1 hU) (hQ _ _)

/-- A finite family of steps has a common positive bound for the ratios. -/
theorem exists_ratio_bound {ι : Type*} [Finite ι] (L : ι → GL (Fin m) ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i,
      ((∀ a b, if a ≤ b then 0 < (L i).1 a b else (L i).1 a b = 0) →
        c * (L i).1 ⟨0, by omega⟩ ⟨0, by omega⟩ ≤ (L i).1 ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
      ((∀ a b, if b ≤ a then 0 < (L i).1 a b else (L i).1 a b = 0) →
        c * (L i).1 ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ ≤
          (L i).1 ⟨m - 1, by omega⟩ ⟨m - 2, by omega⟩) := by
  set i₀ : Fin m := ⟨0, by omega⟩
  set i₁ : Fin m := ⟨1, by omega⟩
  set l : Fin m := ⟨m - 1, by omega⟩
  set l' : Fin m := ⟨m - 2, by omega⟩
  let up : ι → ℝ := fun i => if 0 < (L i).1 i₀ i₁ ∧ 0 < (L i).1 i₀ i₀ then
    (L i).1 i₀ i₁ / (L i).1 i₀ i₀ else 1
  let low : ι → ℝ := fun i => if 0 < (L i).1 l l' ∧ 0 < (L i).1 l l then
    (L i).1 l l' / (L i).1 l l else 1
  have hpos : ∀ z : ι ⊕ ι ⊕ Unit, 0 < Sum.elim up (Sum.elim low fun _ => 1) z := by
    rintro (i | i | -)
    · simp only [Sum.elim_inl, up]
      split_ifs with h
      · exact div_pos h.1 h.2
      · exact one_pos
    · simp only [Sum.elim_inr, Sum.elim_inl, low]
      split_ifs with h
      · exact div_pos h.1 h.2
      · exact one_pos
    · exact one_pos
  obtain ⟨z, hz⟩ := Finite.exists_min (Sum.elim up (Sum.elim low fun _ : Unit => (1 : ℝ)))
  refine ⟨_, hpos z, fun i => ⟨fun hU => ?_, fun hU => ?_⟩⟩
  · have h00 := hU i₀ i₀
    have h01 := hU i₀ i₁
    rw [if_pos le_rfl] at h00
    rw [if_pos (Fin.le_def.2 (Nat.zero_le _))] at h01
    have h := hz (.inl i)
    simp only [Sum.elim_inl, up, if_pos (And.intro h01 h00)] at h
    exact (le_div_iff₀ h00).1 h
  · have h00 := hU l l
    have h01 := hU l l'
    rw [if_pos le_rfl] at h00
    rw [if_pos (Fin.le_def.2 (show m - 2 ≤ m - 1 by omega))] at h01
    have h := hz (.inr (.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, low, if_pos (And.intro h01 h00)] at h
    exact (le_div_iff₀ h00).1 h

/-! ### Real points -/

/-- The inclusion of `PGL_m(ℝ)` in `PGL_m(ℂ)`. -/
noncomputable def complexify : RealPGL m →* PGL(m, ℂ) :=
  (ProjGenLinGroup.map Complex.ofRealHom : PGL(m, ℝ) →* PGL(m, ℂ))

theorem complexify_injective : Function.Injective (complexify (m := m)) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  induction z using QuotientGroup.induction_on with
  | H g =>
    rw [QuotientGroup.eq_one_iff]
    obtain ⟨u, hu⟩ := (GeneralLinearGroup.center_eq_range_scalar (n := Fin m) (R := ℂ) ▸
      ProjGenLinGroup.mk_eq_one.1 hz : GeneralLinearGroup.map Complex.ofRealHom g ∈
        (GeneralLinearGroup.scalar (Fin m)).range)
    rw [Subgroup.mem_center_iff]
    intro h
    have key : GeneralLinearGroup.map Complex.ofRealHom (h * g) =
        GeneralLinearGroup.map Complex.ofRealHom (g * h) := by
      rw [map_mul, map_mul, ← hu]
      exact (Subgroup.mem_center_iff.1
        (GeneralLinearGroup.center_eq_range_scalar (n := Fin m) (R := ℂ) ▸ ⟨u, rfl⟩) _)
    exact Units.ext (Matrix.map_injective Complex.ofReal_injective (congrArg Units.val key))

/-- A subgroup that meets a neighbourhood of the identity only there is discrete. -/
theorem discreteTopology_of_subset_closed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : Subgroup G) {K : Set G} (hK : IsClosed K) (h1 : (1 : G) ∉ K)
    (h : ∀ z ∈ R, z ≠ 1 → z ∈ K) : DiscreteTopology R := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  refine ⟨Kᶜ, hK.isOpen_compl, ?_⟩
  ext ⟨z, hz⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Subgroup.mk_eq_one]
  exact ⟨fun hzK => by_contra fun hz1 => hzK (h z hz hz1), fun e => e ▸ h1⟩

end FockGoncharov

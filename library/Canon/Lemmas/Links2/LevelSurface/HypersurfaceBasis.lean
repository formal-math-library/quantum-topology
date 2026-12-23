/-
Bases of the tangent spaces along an immersed hypersurface.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# Bases along a hypersurface

Let `L : E → V` be an injective linear map onto a hyperplane.  A basis of `E`, mapped to `V`, is
completed to a basis of `V` by every vector off the hyperplane, put in front.  Two vectors on the
same side of the hyperplane give the same orientation, and opposite vectors opposite ones.

## Main statements

* `Published2.exists_basis_cons`: the basis exists.
* `Published2.orientation_cons_eq`: the vector in front matters only through its side.
* `Published2.orientation_cons_neg`: opposite vectors give opposite orientations.
* `Published2.eq_zero_of_forall_basis`: if all vectors with positive value under a functional give
  the same orientation, the functional vanishes on the hyperplane.
-/

open Function Module

namespace Published2

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}

/-- A linearly independent family and a vector off its span form a basis of a space whose dimension
is larger by one than the number of vectors of the family. -/
theorem exists_basis_cons (h : n + 1 = finrank ℝ V) {w : Fin n → V}
    (hw : LinearIndependent ℝ w) {ν : V} (hν : ν ∉ Submodule.span ℝ (Set.range w)) :
    ∃ c : Basis (Fin (finrank ℝ V)) ℝ V, c (Fin.cast h 0) = ν ∧
      ∀ i : Fin n, c (Fin.cast h i.succ) = w i := by
  have hli : LinearIndependent ℝ (Fin.cons ν w : Fin (n + 1) → V) :=
    linearIndependent_finCons.2 ⟨hw, hν⟩
  have : Nonempty (Fin (finrank ℝ V)) := ⟨Fin.cast h 0⟩
  let c := basisOfLinearIndependentOfCardEqFinrank
    (hli.comp (Fin.cast h.symm) (Fin.cast_injective _)) (Fintype.card_fin _)
  have hc (k) : c k = (Fin.cons ν w : Fin (n + 1) → V) (Fin.cast h.symm k) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k
  exact ⟨c, hc _, fun i => hc _⟩

/-- Every index of a basis is the first one or a successor. -/
theorem exists_eq_cast_succ (h : n + 1 = m) {k : Fin m} (hk : k ≠ Fin.cast h 0) :
    ∃ i : Fin n, k = Fin.cast h i.succ := by
  subst h
  exact (Fin.exists_succ_eq.2 hk).imp fun _ => Eq.symm

/-- Two bases of `V` with the same vectors except for the first one have the same orientation when a
functional that vanishes on the common vectors is positive on both first vectors. -/
theorem orientation_cons_eq (h : n + 1 = m) {c c' : Basis (Fin m) ℝ V}
    (hcc : ∀ i : Fin n, c (Fin.cast h i.succ) = c' (Fin.cast h i.succ)) (φ : V →ₗ[ℝ] ℝ)
    (hφ : ∀ i : Fin n, φ (c' (Fin.cast h i.succ)) = 0) (h0 : 0 < φ (c (Fin.cast h 0)))
    (h0' : 0 < φ (c' (Fin.cast h 0))) : c.orientation = c'.orientation := by
  refine c.orientation_eq_of_forall_ne c' (Fin.cast h 0) (fun k hk => ?_) (-φ) (fun k hk => ?_)
    (neg_neg_of_pos h0) (neg_neg_of_pos h0')
  · obtain ⟨i, rfl⟩ := exists_eq_cast_succ h hk
    exact hcc i
  · obtain ⟨i, rfl⟩ := exists_eq_cast_succ h hk
    exact neg_eq_zero.2 (hφ i)

/-- Two bases of `V` with the same vectors except for the first one have opposite orientations when
the two first vectors add up to a combination of the common ones. -/
theorem orientation_cons_neg (h : n + 1 = m) {c c' : Basis (Fin m) ℝ V}
    (hcc : ∀ i : Fin n, c (Fin.cast h i.succ) = c' (Fin.cast h i.succ))
    (h0 : c (Fin.cast h 0) + c' (Fin.cast h 0) ∈
      Submodule.span ℝ (Set.range fun i : Fin n => c (Fin.cast h i.succ))) :
    c'.orientation = -c.orientation := by
  let e := c.unitsSMul (update 1 (Fin.cast h 0) (-1))
  rw [← c.orientation_neg_single (Fin.cast h 0)]
  have hne (i : Fin n) : Fin.cast h i.succ ≠ Fin.cast h 0 := fun h' =>
    Fin.succ_ne_zero i (Fin.cast_injective h h')
  have he (i : Fin n) : e (Fin.cast h i.succ) = c (Fin.cast h i.succ) := by
    rw [Basis.unitsSMul_apply, update_of_ne (hne i), Pi.one_apply, one_smul]
  have hφ : Submodule.span ℝ (Set.range fun i : Fin n => c (Fin.cast h i.succ)) ≤
      LinearMap.ker (c.coord (Fin.cast h 0)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    simp [Finsupp.single_eq_of_ne (hne i).symm]
  have h1 : c.coord (Fin.cast h 0) (c (Fin.cast h 0)) = 1 := by simp
  have h2 : c.coord (Fin.cast h 0) (c' (Fin.cast h 0)) = -1 := by
    have := LinearMap.mem_ker.1 (hφ h0)
    rw [map_add, h1] at this
    linarith
  refine orientation_cons_eq h (fun i => ?_) (-c.coord (Fin.cast h 0)) (fun i => ?_) ?_ ?_
  · exact (hcc i).symm.trans (he i).symm
  · change -(c.coord _ (e _)) = 0
    rw [he]
    simp [Finsupp.single_eq_of_ne (hne i).symm]
  · change 0 < -(c.coord _ (c' _))
    rw [h2]
    norm_num
  · change 0 < -(c.coord _ (e _))
    simp [e, Basis.unitsSMul_apply, Units.smul_def]

/-- Of two opposite orientations of a basis exactly one is a given orientation. -/
theorem not_orientation_eq_iff_neg_eq {c : Basis (Fin m) ℝ V} {o : Orientation ℝ V (Fin m)} :
    ¬ (c.orientation = o ↔ -c.orientation = o) := by
  intro h
  rcases c.orientation_eq_or_eq_neg o with rfl | rfl
  · exact Module.Ray.ne_neg_self _ (h.1 rfl).symm
  · exact Module.Ray.ne_neg_self _ (h.2 rfl)

/-- A linearly independent family in the kernel of a functional, with one vector less than the
dimension, is completed to a basis by a vector on the positive side, put in front. -/
theorem exists_basis_cons_pos (h : n + 1 = finrank ℝ V) {w : Fin n → V}
    (hw : LinearIndependent ℝ w) {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (hφw : ∀ i, φ (w i) = 0) :
    ∃ c : Basis (Fin (finrank ℝ V)) ℝ V, 0 < φ (c (Fin.cast h 0)) ∧
      ∀ i : Fin n, c (Fin.cast h i.succ) = w i := by
  obtain ⟨ν, hν⟩ : ∃ ν, 0 < φ ν := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hφ
    rcases lt_or_gt_of_ne hv with hv | hv
    · exact ⟨-v, by simpa using hv⟩
    · exact ⟨v, hv⟩
  have hle : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hφw)
  obtain ⟨c, hc0, hc⟩ := exists_basis_cons h hw fun hmem => hν.ne' (hle hmem)
  exact ⟨c, hc0 ▸ hν, hc⟩

/-- A family that is completed to a basis by vectors on the positive side of a functional, always
with the same orientation, lies in the kernel of the functional. -/
theorem eq_zero_of_forall_basis (h : n + 1 = finrank ℝ V) {w : Fin n → V}
    (hw : LinearIndependent ℝ w) {φ : V →ₗ[ℝ] ℝ} {o : Orientation ℝ V (Fin (finrank ℝ V))}
    {P : Prop} (hP : ∀ c : Basis (Fin (finrank ℝ V)) ℝ V, 0 < φ (c (Fin.cast h 0)) →
      (∀ i : Fin n, c (Fin.cast h i.succ) = w i) → (P ↔ c.orientation = o))
    (i : Fin n) : φ (w i) = 0 := by
  by_contra hi
  have hfin : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  obtain ⟨ν, hν⟩ : ∃ ν, ν ∉ Submodule.span ℝ (Set.range w) := by
    by_contra! hall
    have h1 := finrank_range_le_card (R := ℝ) w
    rw [Set.finrank, Submodule.eq_top_iff'.2 hall, finrank_top, Fintype.card_fin] at h1
    omega
  let t := (|φ ν| + 1) / φ (w i)
  have ht : φ (t • w i) = |φ ν| + 1 := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi]
  have hmem : t • w i ∈ Submodule.span ℝ (Set.range w) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc0, hc⟩ := exists_basis_cons h hw (ν := ν + t • w i) fun hm =>
    hν ((Submodule.add_mem_iff_left _ hmem).1 hm)
  obtain ⟨c', hc0', hc'⟩ := exists_basis_cons h hw (ν := -ν + t • w i) fun hm =>
    hν (neg_mem_iff.1 ((Submodule.add_mem_iff_left _ hmem).1 hm))
  have h1 := hP c (by rw [hc0, map_add, ht]; linarith [neg_abs_le (φ ν)]) hc
  have h2 := hP c' (by rw [hc0', map_add, ht, map_neg]; linarith [le_abs_self (φ ν)]) hc'
  have h3 : c'.orientation = -c.orientation := by
    refine orientation_cons_neg h (fun j => (hc j).trans (hc' j).symm) ?_
    rw [hc0, hc0', funext hc, show ν + t • w i + (-ν + t • w i) = (2 : ℝ) • t • w i by module]
    exact Submodule.smul_mem _ _ hmem
  exact not_orientation_eq_iff_neg_eq (h1.symm.trans (h3 ▸ h2))

end Published2

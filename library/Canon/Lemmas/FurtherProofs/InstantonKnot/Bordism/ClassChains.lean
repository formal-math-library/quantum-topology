/-
Cycles and cocycles for classes and linear forms on instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Evaluation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Retraction

/-!
# Chains of classes

The instanton homology of a closed three-manifold is a retract of its chains up to homotopy.  So
each class has a cycle and each linear form has a cocycle, which depend on them linearly and have
the same degrees.

Operators on the chains which commute with the differential act on the classes and linear forms by
the same matrices, up to boundaries.

## Main definitions

* `FurtherProofs.InstantonKnot.FloerSlice.Retraction`: the retraction.
* `FurtherProofs.InstantonKnot.FloerSlice.Retraction.chain`: the cycle of a class.
* `FurtherProofs.InstantonKnot.FloerSlice.Retraction.cochain`: the cocycle of a linear form.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.nonempty_retraction`: retractions exist.
* `FurtherProofs.InstantonKnot.FloerSlice.Retraction.exists_chain_inducedMap`,
  `FurtherProofs.InstantonKnot.FloerSlice.Retraction.exists_cochain_inducedMap`: operators.
* `FurtherProofs.InstantonKnot.FloerSlice.Retraction.matrix_lift_comp_proj`: the projection to the
  cycles of classes in a basis.
-/

open Module Function Finset Matrix InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.FloerSlice

variable (N : FloerSlice)

theorem vecMul_matrix (T : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ) (a : N.Generator →₀ ℂ) :
    ⇑a ᵥ* N.matrix T = ⇑(T a) := by
  ext t
  conv_rhs => rw [← Finsupp.univ_sum_single a, map_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_one (a s), ← smul_eq_mul (a s), ← Finsupp.smul_single, map_smul]
  simp [matrix]

theorem vecMul_transpose_matrix (T : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ)
    (f : (N.Generator →₀ ℂ) →ₗ[ℂ] ℂ) :
    (fun t => f (.single t 1)) ᵥ* (N.matrix T)ᵀ = fun s => f (T (.single s 1)) := by
  ext s
  conv_rhs => rw [← Finsupp.univ_sum_single (T (.single s 1)), map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_one (T (.single s 1) t), ← smul_eq_mul (T (.single s 1) t), ← Finsupp.smul_single,
    map_smul, smul_eq_mul, mul_comm]
  simp [matrix]

theorem matrix_mul_matrix (T U : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ) :
    N.matrix T * N.matrix U = N.matrix (U ∘ₗ T) := by
  ext s t
  exact congrFun (N.vecMul_matrix U (T (.single s 1))) t

theorem matrix_injective : Injective N.matrix := fun _ _ h =>
  Finsupp.lhom_ext' fun s => LinearMap.ext_ring (Finsupp.ext fun t => congrFun (congrFun h s) t)

/-- A homotopy equivalence of the chains with the homology which keeps the degrees. -/
structure Retraction where
  /-- Cycles for the classes. -/
  lift : N.homology →ₗ[ℂ] N.Generator →₀ ℂ
  /-- Classes for the chains. -/
  proj : (N.Generator →₀ ℂ) →ₗ[ℂ] N.homology
  /-- The homotopy. -/
  homotopy : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ
  differential_differential (a : N.Generator →₀ ℂ) :
    N.orientation.differential ℂ (N.orientation.differential ℂ a) = 0
  differential_lift (x : N.homology) : N.orientation.differential ℂ (lift x) = 0
  proj_lift (x : N.homology) : proj (lift x) = x
  proj_apply (z : LinearMap.ker N.orientation.differential) :
    proj z = (boundariesIn N.orientation.differential).mkQ z
  sub_lift_proj (a : N.Generator →₀ ℂ) : a - lift (proj a) =
    N.orientation.differential ℂ (homotopy a) + homotopy (N.orientation.differential ℂ a)
  parity_of_homotopy_ne_zero {s t : N.Generator} :
    homotopy (.single s 1) t ≠ 0 → N.parity s = N.parity t + 1
  parity_of_lift_ne_zero {p : ZMod 2} {x : N.homology} {s : N.Generator} : x ∈ N.part p →
    lift x s ≠ 0 → N.parity s = p
  proj_mem (s : N.Generator) : proj (.single s 1) ∈ N.part (N.parity s)

variable {N}

namespace Retraction

variable (ρ : N.Retraction)

theorem proj_differential (a : N.Generator →₀ ℂ) : ρ.proj (N.orientation.differential ℂ a) = 0 := by
  refine (ρ.proj_apply ⟨_, ρ.differential_differential a⟩).trans ?_
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩

/-- The chain of a class. -/
def chain : N.homology →ₗ[ℂ] N.Generator → ℂ := Finsupp.lcoeFun ∘ₗ ρ.lift

/-- The cochain of a linear form. -/
def cochain : Dual ℂ N.homology →ₗ[ℂ] N.Generator → ℂ :=
  LinearMap.pi fun s => LinearMap.applyₗ (ρ.proj (.single s 1))

theorem chain_vecMul (x : N.homology) : ρ.chain x ᵥ* N.differential = 0 :=
  (N.vecMul_matrix _ _).trans (congrArg _ (ρ.differential_lift x))

theorem cochain_vecMul (ξ : Dual ℂ N.homology) : ρ.cochain ξ ᵥ* N.differentialᵀ = 0 :=
  (N.vecMul_transpose_matrix _ (ξ ∘ₗ ρ.proj)).trans <| funext fun _ =>
    (congrArg ξ (ρ.proj_differential _)).trans (map_zero ξ)

theorem sum_cochain_mul_chain (ξ : Dual ℂ N.homology) (x : N.homology) :
    ∑ s, ρ.chain x s * ρ.cochain ξ s = ξ x := by
  conv_rhs => rw [← ρ.proj_lift x, ← Finsupp.univ_sum_single (ρ.lift x), map_sum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_one (ρ.lift x s), ← smul_eq_mul (ρ.lift x s), ← Finsupp.smul_single, map_smul,
    map_smul]
  rfl

section Operator

variable {T : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ}
  (hT : Commute N.differential (N.matrix T))

include hT

theorem apply_differential (a : N.Generator →₀ ℂ) :
    T (N.orientation.differential ℂ a) = N.orientation.differential ℂ (T a) :=
  LinearMap.congr_fun (N.matrix_injective ((N.matrix_mul_matrix _ _).symm.trans
    (hT.eq.trans (N.matrix_mul_matrix _ _)))) a

theorem inducedMap_eq (x : N.homology) : N.orientation.inducedMap T x = ρ.proj (T (ρ.lift x)) := by
  have h1 := apply_differential hT
  have h2 : ∀ z ∈ LinearMap.ker N.orientation.differential,
      T z ∈ LinearMap.ker N.orientation.differential := fun z hz => by
    rw [LinearMap.mem_ker, ← h1, LinearMap.mem_ker.1 hz, map_zero]
  have h3 : boundariesIn N.orientation.differential ≤
      (boundariesIn N.orientation.differential).comap (T.restrict h2) := by
    rintro z ⟨b, hb⟩
    exact ⟨T b, by rw [← h1, hb]; rfl⟩
  conv_lhs => rw [← ρ.proj_lift x, ρ.proj_apply ⟨_, ρ.differential_lift x⟩]
  rw [OrientationData.inducedMap, inducedEndomorphism, dif_pos ⟨h2, h3⟩]
  exact (ρ.proj_apply ⟨T (ρ.lift x), h2 _ (ρ.differential_lift x)⟩).symm

/-- The operator on classes, up to boundaries. -/
theorem exists_chain_inducedMap (x : N.homology) : ∃ b : N.Generator → ℂ,
    ρ.chain (N.orientation.inducedMap T x) = ρ.chain x ᵥ* N.matrix T + b ᵥ* N.differential := by
  have h1 := ρ.sub_lift_proj (T (ρ.lift x))
  rw [← apply_differential hT, ρ.differential_lift, map_zero, map_zero, add_zero] at h1
  refine ⟨-⇑(ρ.homotopy (T (ρ.lift x))), ?_⟩
  rw [ρ.inducedMap_eq hT, neg_vecMul, ← sub_eq_add_neg]
  change ⇑(ρ.lift _) = ⇑(ρ.lift x) ᵥ* N.matrix T - _ ᵥ* N.matrix _
  rw [vecMul_matrix, vecMul_matrix, ← h1]
  ext s
  simp

/-- The operator on linear forms, up to coboundaries. -/
theorem exists_cochain_inducedMap (ξ : Dual ℂ N.homology) : ∃ b : N.Generator → ℂ,
    ρ.cochain (ξ ∘ₗ N.orientation.inducedMap T) =
      ρ.cochain ξ ᵥ* (N.matrix T)ᵀ + b ᵥ* N.differentialᵀ := by
  refine ⟨fun s => (-(ξ ∘ₗ ρ.proj ∘ₗ T ∘ₗ ρ.homotopy)) (.single s 1), ?_⟩
  rw [differential, vecMul_transpose_matrix]
  refine Eq.trans ?_ (congrArg (· + _) (N.vecMul_transpose_matrix T (ξ ∘ₗ ρ.proj)).symm)
  ext s
  change ξ (N.orientation.inducedMap T (ρ.proj (.single s 1))) = ξ (ρ.proj (T (.single s 1))) +
    -ξ (ρ.proj (T (ρ.homotopy (N.orientation.differential ℂ (.single s 1)))))
  have h1 : ρ.lift (ρ.proj (.single s 1)) = .single s 1 -
      ρ.homotopy (N.orientation.differential ℂ (.single s 1)) -
        N.orientation.differential ℂ (ρ.homotopy (.single s 1)) := by
    rw [sub_sub, add_comm, ← ρ.sub_lift_proj, sub_sub_cancel]
  rw [ρ.inducedMap_eq hT, ← sub_eq_add_neg, ← map_sub, ← map_sub, ← map_sub, h1,
    map_sub T _ (N.orientation.differential ℂ _), apply_differential hT, map_sub ρ.proj,
    ρ.proj_differential, sub_zero]

end Operator

section Degrees

theorem isInDegree_chain {x : N.homology} {p : ZMod 2} (hx : x ∈ N.part p) :
    IsInDegree N.parity p (ρ.chain x) := fun _ hs => ρ.parity_of_lift_ne_zero hx hs

theorem isInDegree_cochain {ξ : Dual ℂ N.homology} {q : ZMod 2}
    (hξ : ∀ v ∈ N.part (q + 1), ξ v = 0) : IsInDegree N.parity q (ρ.cochain ξ) := fun s hs => by
  by_contra h
  have h1 : ∀ u v : ZMod 2, u ≠ v → u = v + 1 := by decide
  exact hs (hξ _ (h1 _ _ h ▸ ρ.proj_mem s))

include ρ in
theorem eq_zero_of_mem_part {x : N.homology} {p q : ZMod 2} (hx : x ∈ N.part p)
    (hx' : x ∈ N.part q) (hpq : p ≠ q) : x = 0 := by
  have h1 : ρ.lift x = 0 := by
    ext s
    by_contra hs
    exact hpq ((ρ.parity_of_lift_ne_zero hx hs).symm.trans (ρ.parity_of_lift_ne_zero hx' hs))
  rw [← ρ.proj_lift x, h1, map_zero]

variable {β : Type*} [Fintype β] (b : Basis β ℂ N.homology) {d : β → ZMod 2}

include ρ in
/-- The coordinates of a basis with degrees have these degrees. -/
theorem coord_eq_zero (hb : ∀ i, b i ∈ N.part (d i)) (i : β) {v : N.homology}
    (hv : v ∈ N.part (d i + 1)) : b.coord i v = 0 := by
  classical
  have h1 : ∀ u v : ZMod 2, u ≠ v → u = v + 1 := by decide
  have h2 := b.sum_repr v
  rw [← sum_filter_add_sum_filter_not univ fun j => d j = d i] at h2
  have h3 : ∑ j with d j = d i, b.repr v j • b j = 0 := by
    refine ρ.eq_zero_of_mem_part (p := d i) (q := d i + 1)
      (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_) ?_ (by revert i; simp)
    · exact (mem_filter.1 hj).2 ▸ hb j
    · rw [eq_sub_of_add_eq h2]
      refine Submodule.sub_mem _ hv (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
      exact h1 _ _ (mem_filter.1 hj).2 ▸ hb j
  exact linearIndependent_iff'.1 b.linearIndependent _ _ h3 i (by simp)

theorem matrix_lift_comp_proj (s t : N.Generator) : N.matrix (ρ.lift ∘ₗ ρ.proj) s t =
    ∑ i, ρ.cochain (b.coord i) s * ρ.chain (b i) t := by
  change ρ.lift (ρ.proj (.single s 1)) t = _
  conv_lhs => rw [← b.sum_repr (ρ.proj (.single s 1)), map_sum, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul]; rfl

theorem one_sub_matrix : 1 - N.matrix (ρ.lift ∘ₗ ρ.proj) =
    N.differential * N.matrix ρ.homotopy + N.matrix ρ.homotopy * N.differential := by
  rw [differential, N.matrix_mul_matrix, N.matrix_mul_matrix, add_comm]
  ext s t
  have h1 := DFunLike.congr_fun (ρ.sub_lift_proj (.single s 1)) t
  rw [Finsupp.sub_apply, Finsupp.single_apply] at h1
  exact (congrArg (· - _) (one_apply.trans (if_congr Iff.rfl rfl rfl))).trans h1

end Degrees

end Retraction

/-- The chains and the homology are homotopy equivalent. -/
theorem nonempty_retraction (h : N.differential * N.differential = 0)
    (hd : ∀ s t, N.differential s t ≠ 0 → N.parity t = N.parity s + 1) :
    Nonempty N.Retraction := by
  have h1 : N.orientation.differential ∘ₗ N.orientation.differential = 0 :=
    N.matrix_injective ((N.matrix_mul_matrix _ _).symm.trans h)
  obtain ⟨i, p, η, h2, h3, h4, h5, h6, h7, h8⟩ := exists_retraction N.parity h1 hd
  exact ⟨i, p, η, LinearMap.congr_fun h1, h2, LinearMap.congr_fun h3, h4, LinearMap.congr_fun h5,
    @h6, fun {p x s} hx hs => by
      by_contra h
      exact hs ((Finsupp.mem_supported' _ _).1 (h7 p x hx) s h), fun s =>
    h8 _ _ (Finsupp.single_mem_supported ℂ 1 rfl)⟩

end FurtherProofs.InstantonKnot.FloerSlice

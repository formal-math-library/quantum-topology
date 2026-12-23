/-
The outer tensor product of two projective graded modules with local endomorphism rings has a
local endomorphism ring.
-/
import Canon.Lemmas.GradedModule.BoundedBelow
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.LocalEnd
import Canon.Lemmas.GradedModule.OuterProjective
import Canon.Lemmas.GradedModule.Top
import Canon.Lemmas.RingTheory.GradedLocal
import Canon.Lemmas.RingTheory.LocalRingNilpotent

/-!
# Endomorphisms of an outer tensor product

Let `A` and `B` be graded algebras over a field `k` whose gradings are bounded below with
finite-dimensional pieces, and let `P` and `Q` be finitely generated projective graded modules
over `A` and `B` with local rings of degree-preserving endomorphisms. If `A` and `B` are split,
the ring of degree-preserving endomorphisms of the outer tensor product `P ⊠ Q` over `A ⊗ B` is
local.

The endomorphisms of `P ⊠ Q` are the sums of the maps `x ⊗ y` with `x` an endomorphism of `P`
raising the degree by some `c` and `y` an endomorphism of `Q` lowering it by `c`; these span
additive subgroups `G c` with `G c * G d ⊆ G (c + d)`, zero for `|c|` large, and `G 0` is
spanned by the `f ⊗ g` with `f`, `g` degree-preserving. The non-units of the endomorphism rings
of `P` and `Q` are nilpotent ideals with quotient `k`, so `G 0` is the sum of `k` and of the
span `N` of the `f ⊗ g` with `f` or `g` a non-unit, and the criterion
`IsLocalRing.of_bounded_family` applies.

## Main results

* `GradedModuleCatB.exists_dual_basis`: homogeneous dual bases of a finitely generated
  projective graded module.
* `GradedModuleCatB.outerEnd`: the endomorphism `x ⊗ y` of `P ⊠ Q`.
* `GradedModuleCatB.isLocalRing_end_outer`: the endomorphism ring of `P ⊠ Q` is local.
-/

universe u v w

open CategoryTheory

open scoped TensorProduct

namespace GradedModuleCatB

namespace OuterLocal

section DualBasis

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A finitely generated projective graded module has a dual basis made of homogeneous elements
`g i` of degrees `d i` and of linear forms `φ i` that lower the degree by `d i`. -/
theorem exists_dual_basis {P : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P) :
    ∃ (n : ℕ) (d : Fin n → ℤ) (g : Fin n → P) (φ : Fin n → P →ₗ[A] A),
      (∀ i, g i ∈ P.deg (d i)) ∧ (∀ i m, ∀ x ∈ P.deg m, φ i x ∈ 𝒜 (m - d i)) ∧
      ∀ x : P, ∑ i, φ i x • g i = x := by
  classical
  obtain ⟨hfin, hproj⟩ := hP
  let _ : DirectSum.Decomposition P.deg := P.isInternal.chooseDecomposition
  have : SetLike.GradedSMul 𝒜 P.deg := ⟨fun _ _ _ _ ha hm => P.smul_mem ha hm⟩
  obtain ⟨n, d, p, hp, hh, e, he⟩ := IdemModule.exists_linearEquiv_carrier 𝒜 P.deg
  refine ⟨n, d, fun i => e.symm (IdemModule.row hp i),
    fun i => (LinearMap.proj i).comp ((IdemModule.carrier p).subtype.comp e.toLinearMap),
    fun i => (he _ _).2 (by simpa using IdemModule.row_mem_piece 𝒜 hp hh i),
    fun i m x hx => (IdemModule.mem_piece 𝒜).1 ((he m x).1 hx) i, fun x => ?_⟩
  have h2 := congrArg e.symm (IdemModule.sum_smul_row hp (e x))
  rw [map_sum, LinearEquiv.symm_apply_apply] at h2
  simpa [map_smul] using h2

/-- Over a grading that is bounded below, a linear endomorphism of a finitely generated
projective graded module that lowers the degree by a large amount vanishes. -/
theorem exists_forall_eq_zero_of_deg (hbdd : ∃ m₀ : ℤ, ∀ m < m₀, ∀ a ∈ 𝒜 m, a = 0)
    {P : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P) :
    ∃ w : ℤ, ∀ c < w, ∀ x : P →ₗ[A] P, (∀ n, ∀ p ∈ P.deg n, x p ∈ P.deg (n + c)) → x = 0 := by
  obtain ⟨n, d, g, φ, hg, -, hsum⟩ := exists_dual_basis hP
  have := hP.1
  obtain ⟨m₀, hm₀⟩ := exists_deg_eq_bot_of_forall_eq_zero hbdd P
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  refine ⟨m₀ - D, fun c hc x hx => LinearMap.ext fun p => ?_⟩
  rw [← hsum p, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := hx _ _ (hg i)
  have hd : d i ≤ D := hD ⟨i, rfl⟩
  rw [hm₀ (d i + c) (by linarith)] at h1
  rw [map_smul, (AddSubgroup.mem_bot).1 h1, smul_zero]

end DualBasis

section Outer

variable {k : Type v} [Field k] {A : Type u} {B : Type u} [Ring A] [Ring B] [Algebra k A]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜]
  [GradedAlgebra ℬ] {P : GradedModuleCatB 𝒜} {Q : GradedModuleCatB ℬ}

/-- A linear map of graded modules over a graded `k`-algebra, as a `k`-linear map. -/
def baseMap {M M' : GradedModuleCatB 𝒜} (x : M →ₗ[A] M') : Base M →ₗ[k] Base M' where
  toFun := x
  map_add' := map_add x
  map_smul' r m := map_smul x (algebraMap k A r) m

/-- The linear map `x ⊗ y` of `P ⊠ Q`, for linear endomorphisms `x` of `P` and `y` of `Q`. -/
noncomputable def outerEndLinear (x : P →ₗ[A] P) (y : Q →ₗ[B] Q) :
    outer P Q →ₗ[A ⊗[k] B] outer P Q where
  toFun := TensorProduct.map (baseMap x) (baseMap y)
  map_add' := map_add _
  map_smul' := fun t z => TensorProduct.map_outerAction (baseMap x)
    (baseMap y) (map_smul x) (map_smul y) t z

/-- The endomorphism `x ⊗ y` of `P ⊠ Q`, for a linear endomorphism `x` of `P` that raises the
degree by `c` and a linear endomorphism `y` of `Q` that lowers it by `c`. -/
noncomputable def outerEnd (c : ℤ) (x : P →ₗ[A] P) (y : Q →ₗ[B] Q)
    (hx : ∀ n, ∀ p ∈ P.deg n, x p ∈ P.deg (n + c))
    (hy : ∀ n, ∀ q ∈ Q.deg n, y q ∈ Q.deg (n - c)) : End (outer P Q) :=
  ofLinearMap (outerEndLinear x y) fun d _ hz => outer_deg_induction
    (motive := fun z => outerEndLinear x y z ∈ (outer P Q).deg d)
    (by rw [map_zero]; exact zero_mem _)
    (fun i j m n hij hm hn => by
      have h := outerMk_mem_deg (hx i m hm) (hy j n hn)
      have hd : i + c + (j - c) = d := by omega
      rw [hd] at h
      exact h)
    (fun z z' hz hz' => by rw [map_add]; exact add_mem hz hz') hz

/-- The endomorphism `x ⊗ y` sends `m ⊗ n` to `x m ⊗ y n`. -/
theorem outerEnd_outerMk (c : ℤ) (x : P →ₗ[A] P) (y : Q →ₗ[B] Q)
    (hx : ∀ n, ∀ p ∈ P.deg n, x p ∈ P.deg (n + c))
    (hy : ∀ n, ∀ q ∈ Q.deg n, y q ∈ Q.deg (n - c)) (m : P) (n : Q) :
    (outerEnd c x y hx hy).1 (outerMk P Q m n) = outerMk P Q (x m) (y n) :=
  rfl

variable (P Q) in
/-- The additive subgroup of the endomorphisms of `P ⊠ Q` spanned by the maps `x ⊗ y` with `x`
raising the degree by `c` and `y` lowering it by `c`. -/
noncomputable def outerEndSpan (c : ℤ) : AddSubgroup (End (outer P Q)) :=
  AddSubgroup.closure {f | ∃ (x : P →ₗ[A] P) (y : Q →ₗ[B] Q)
    (hx : ∀ n, ∀ p ∈ P.deg n, x p ∈ P.deg (n + c))
    (hy : ∀ n, ∀ q ∈ Q.deg n, y q ∈ Q.deg (n - c)), f = outerEnd c x y hx hy}

/-- The outer tensor product of two endomorphisms, as an endomorphism of `P ⊠ Q`. -/
noncomputable def outerMapEnd (f : End P) (g : End Q) : End (outer P Q) :=
  outerMap f g

theorem outerMap_mem_outerEndSpan (f : End P) (g : End Q) :
    outerMapEnd f g ∈ outerEndSpan P Q 0 :=
  AddSubgroup.subset_closure ⟨f.1, g.1,
    fun n p hp => by rw [add_zero]; exact f.2 n p hp,
    fun n q hq => by rw [sub_zero]; exact g.2 n q hq, outer_hom_ext fun _ _ => rfl⟩

theorem one_mem_outerEndSpan : (1 : End (outer P Q)) ∈ outerEndSpan P Q 0 := by
  have h := outerMap_mem_outerEndSpan (P := P) (Q := Q) (𝟙 P) (𝟙 Q)
  rwa [outerMapEnd, outerMap_id] at h

theorem mul_mem_outerEndSpan {c d : ℤ} {f g : End (outer P Q)} (hf : f ∈ outerEndSpan P Q c)
    (hg : g ∈ outerEndSpan P Q d) : f * g ∈ outerEndSpan P Q (c + d) := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨x, y, hx, hy, rfl⟩ := hf
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨x', y', hx', hy', rfl⟩ := hg
      refine AddSubgroup.subset_closure ⟨x.comp x', y.comp y', fun n p hp => ?_,
        fun n q hq => ?_, outer_hom_ext fun _ _ => rfl⟩
      · have h := hx _ _ (hx' n p hp)
        have hd : n + d + c = n + (c + d) := by omega
        rw [hd] at h
        exact h
      · have h := hy _ _ (hy' n q hq)
        have hd : n - d - c = n - (c + d) := by omega
        rw [hd] at h
        exact h
    | zero => rw [mul_zero]; exact zero_mem _
    | add g g' _ _ hg hg' => rw [mul_add]; exact add_mem hg hg'
    | neg g _ hg => rw [mul_neg]; exact neg_mem hg
  | zero => rw [zero_mul]; exact zero_mem _
  | add f f' _ _ hf hf' => rw [add_mul]; exact add_mem hf hf'
  | neg f _ hf => rw [neg_mul]; exact neg_mem hf

/-- The subgroup of degree `0` is spanned by the outer tensor products of endomorphisms. -/
theorem outerEndSpan_zero :
    outerEndSpan P Q 0 = AddSubgroup.closure
      {h : End (outer P Q) | ∃ (f : End P) (g : End Q), h = outerMapEnd f g} := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_)
  · rintro h ⟨x, y, hx, hy, rfl⟩
    exact AddSubgroup.subset_closure
      ⟨ofLinearMap x fun n p hp => by have h := hx n p hp; rwa [add_zero] at h,
        ofLinearMap y fun n q hq => by have h := hy n q hq; rwa [sub_zero] at h,
        outer_hom_ext fun _ _ => rfl⟩
  · rintro h ⟨f, g, rfl⟩
    exact outerMap_mem_outerEndSpan f g

/-- The subgroups vanish in large degrees. -/
theorem exists_outerEndSpan_eq_bot (hbddA : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥)
    (hbddB : ∃ m₀ : ℤ, ∀ m < m₀, ℬ m = ⊥) (hP : isFGProjective 𝒜 P)
    (hQ : isFGProjective ℬ Q) :
    ∃ W : ℕ, ∀ c : ℤ, (W : ℤ) < |c| → outerEndSpan P Q c = ⊥ := by
  obtain ⟨a₀, ha₀⟩ := hbddA
  obtain ⟨b₀, hb₀⟩ := hbddB
  obtain ⟨w, hw⟩ := exists_forall_eq_zero_of_deg
    ⟨a₀, fun m hm a ha => by rwa [ha₀ m hm, Submodule.mem_bot] at ha⟩ hP
  obtain ⟨w', hw'⟩ := exists_forall_eq_zero_of_deg
    ⟨b₀, fun m hm a ha => by rwa [hb₀ m hm, Submodule.mem_bot] at ha⟩ hQ
  refine ⟨max w.natAbs w'.natAbs, fun c hc => ?_⟩
  rw [outerEndSpan, AddSubgroup.closure_eq_bot_iff]
  rintro f ⟨x, y, hx, hy, rfl⟩
  have h1 : (w.natAbs : ℤ) ≤ max w.natAbs w'.natAbs := by exact_mod_cast le_max_left _ _
  have h2 : (w'.natAbs : ℤ) ≤ max w.natAbs w'.natAbs := by exact_mod_cast le_max_right _ _
  have h3 : (w.natAbs : ℤ) = |w| := Int.natCast_natAbs w
  have h4 : (w'.natAbs : ℤ) = |w'| := Int.natCast_natAbs w'
  rcases lt_or_ge c 0 with hneg | hpos
  · have hcw : c < w := by
      rw [abs_of_neg hneg] at hc
      have := neg_abs_le w
      push_cast at hc
      omega
    have hx0 : x = 0 := hw c hcw x hx
    subst hx0
    refine outer_hom_ext fun m n => ?_
    rw [outerEnd_outerMk, LinearMap.zero_apply, map_zero]
    rfl
  · have hcw : -c < w' := by
      rw [abs_of_nonneg hpos] at hc
      have := neg_abs_le w'
      push_cast at hc
      omega
    have hy0 : y = 0 := hw' (-c) hcw y fun n q hq => by
      have h := hy n q hq
      rwa [sub_eq_add_neg] at h
    subst hy0
    refine outer_hom_ext fun m n => ?_
    rw [outerEnd_outerMk, LinearMap.zero_apply, map_zero]
    rfl

/-- Evaluation at an element, as an additive map on the morphisms. -/
noncomputable def evalHom {X Y : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)}
    (x : X) : (X ⟶ Y) →+ Y where
  toFun f := f.1 x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_val_apply {X Y : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)} {ι : Type*}
    (s : Finset ι) (F : ι → (X ⟶ Y)) (x : X) : (∑ i ∈ s, F i).1 x = ∑ i ∈ s, (F i).1 x :=
  map_sum (evalHom x) F s

/-- Every endomorphism of `P ⊠ Q` is a sum of maps `x ⊗ y`. -/
theorem mem_iSup_outerEndSpan (hP : isFGProjective 𝒜 P) (hQ : isFGProjective ℬ Q)
    (f : End (outer P Q)) : f ∈ ⨆ c, outerEndSpan P Q c := by
  obtain ⟨n, d, g, φ, hg, hφ, hsum⟩ := exists_dual_basis hP
  obtain ⟨n', d', g', ψ, hg', hψ, hsum'⟩ := exists_dual_basis hQ
  have key : ∀ (i : Fin n) (j : Fin n') (z : outer P Q), z ∈ (outer P Q).deg (d i + d' j) →
      ∃ h ∈ ⨆ c, outerEndSpan P Q c, ∀ (m : P) (q : Q),
        h.1 (outerMk P Q m q) = (φ i m ⊗ₜ[k] ψ j q) • z := by
    intro i j z hz
    refine outer_deg_induction (motive := fun z => ∃ h ∈ ⨆ c, outerEndSpan P Q c,
      ∀ (m : P) (q : Q), h.1 (outerMk P Q m q) = (φ i m ⊗ₜ[k] ψ j q) • z) ?_ ?_ ?_ hz
    · exact ⟨0, zero_mem _, fun m q => by rw [smul_zero]; rfl⟩
    · intro s t u v hst hu hv
      have hx : ∀ a, ∀ p ∈ P.deg a,
          ((LinearMap.toSpanSingleton A P u).comp (φ i)) p ∈ P.deg (a + (s - d i)) := by
        intro a p hp
        have h := P.smul_mem (hφ i a p hp) hu
        have hd : a - d i + s = a + (s - d i) := by omega
        rw [hd] at h
        exact h
      have hy : ∀ a, ∀ q ∈ Q.deg a,
          ((LinearMap.toSpanSingleton B Q v).comp (ψ j)) q ∈ Q.deg (a - (s - d i)) := by
        intro a q hq
        have h := Q.smul_mem (hψ j a q hq) hv
        have hd : a - d' j + t = a - (s - d i) := by omega
        rw [hd] at h
        exact h
      exact ⟨outerEnd (s - d i) _ _ hx hy, AddSubgroup.mem_iSup_of_mem (s - d i)
        (AddSubgroup.subset_closure ⟨_, _, hx, hy, rfl⟩), fun m q => rfl⟩
    · rintro z z' ⟨h, hh, hhz⟩ ⟨h', hh', hhz'⟩
      exact ⟨h + h', add_mem hh hh', fun m q => by rw [smul_add, ← hhz, ← hhz']; rfl⟩
  choose H hH hHz using fun i j => key i j (f.1 (outerMk P Q (g i) (g' j)))
    (f.2 _ _ (outerMk_mem_deg (hg i) (hg' j)))
  have hf : f = ∑ i, ∑ j, H i j := by
    refine outer_hom_ext fun m q => ?_
    calc f.1 (outerMk P Q m q)
        = f.1 (outerMk P Q (∑ i, φ i m • g i) (∑ j, ψ j q • g' j)) := by rw [hsum, hsum']
      _ = f.1 (∑ i, ∑ j, (φ i m ⊗ₜ[k] ψ j q) • outerMk P Q (g i) (g' j)) := by
          congr 1
          rw [map_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, AddMonoidHom.finsetSum_apply]
          exact Finset.sum_congr rfl fun i _ => rfl
      _ = ∑ i, ∑ j, (φ i m ⊗ₜ[k] ψ j q) • f.1 (outerMk P Q (g i) (g' j)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      _ = ∑ i, ∑ j, (H i j).1 (outerMk P Q m q) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hHz i j m q).symm
      _ = (∑ i, ∑ j, H i j).1 (outerMk P Q m q) := by
          rw [sum_val_apply]
          exact Finset.sum_congr rfl fun i _ => (sum_val_apply _ _ _).symm
  rw [hf]
  exact sum_mem fun i _ => sum_mem fun j _ => hH i j

/-! ### Scalars and products of outer tensor products of morphisms -/

theorem outerMap_smul_left {M M' : GradedModuleCatB 𝒜} {N N' : GradedModuleCatB ℬ} (r : k)
    (f : M ⟶ M') (g : N ⟶ N') : outerMap (r • f) g = r • outerMap f g :=
  outer_hom_ext fun m n => by
    rw [smul_val_apply, Algebra.TensorProduct.algebraMap_apply, outerMap_outerMk,
      outerMap_outerMk, outerMk_smul, one_smul, smul_val_apply]

theorem outerMap_smul_right {M M' : GradedModuleCatB 𝒜} {N N' : GradedModuleCatB ℬ} (r : k)
    (f : M ⟶ M') (g : N ⟶ N') : outerMap f (r • g) = r • outerMap f g :=
  outer_hom_ext fun m n => by
    rw [smul_val_apply, Algebra.TensorProduct.algebraMap_apply, outerMap_outerMk,
      outerMap_outerMk, outerMk_smul, one_smul, smul_val_apply, outerMk_algebraMap_smul]

theorem outerMap_sub_left {M M' : GradedModuleCatB 𝒜} {N N' : GradedModuleCatB ℬ}
    (f f' : M ⟶ M') (g : N ⟶ N') : outerMap (f - f') g = outerMap f g - outerMap f' g := by
  rw [eq_sub_iff_add_eq, ← outerMap_add_left, sub_add_cancel]

theorem outerMap_sub_right {M M' : GradedModuleCatB 𝒜} {N N' : GradedModuleCatB ℬ}
    (f : M ⟶ M') (g g' : N ⟶ N') : outerMap f (g - g') = outerMap f g - outerMap f g' := by
  rw [eq_sub_iff_add_eq, ← outerMap_add_right, sub_add_cancel]

theorem outerMapEnd_mul (f f' : End P) (g g' : End Q) :
    outerMapEnd f g * outerMapEnd f' g' = outerMapEnd (f * f') (g * g') :=
  (outerMap_comp f' f g' g).symm

theorem outerMapEnd_one : outerMapEnd (1 : End P) (1 : End Q) = 1 :=
  outerMap_id P Q

theorem outerMapEnd_zero_left (g : End Q) : outerMapEnd (0 : End P) g = 0 :=
  outerMap_zero_left g

theorem outerMapEnd_zero_right (f : End P) : outerMapEnd f (0 : End Q) = 0 :=
  outerMap_zero_right f

theorem outerMapEnd_sub_left (f f' : End P) (g : End Q) :
    outerMapEnd (f - f') g = outerMapEnd f g - outerMapEnd f' g :=
  outerMap_sub_left f f' g

theorem outerMapEnd_sub_right (f : End P) (g g' : End Q) :
    outerMapEnd f (g - g') = outerMapEnd f g - outerMapEnd f g' :=
  outerMap_sub_right f g g'

theorem outerMapEnd_smul_left (r : k) (f : End P) (g : End Q) :
    outerMapEnd (r • f) g = r • outerMapEnd f g :=
  outerMap_smul_left r f g

theorem outerMapEnd_smul_right (r : k) (f : End P) (g : End Q) :
    outerMapEnd f (r • g) = r • outerMapEnd f g :=
  outerMap_smul_right r f g

variable (P Q) in
/-- The additive subgroup of the endomorphisms of `P ⊠ Q` spanned by the `f ⊗ g` with `f` or
`g` a non-unit. -/
noncomputable def outerEndRad : AddSubgroup (End (outer P Q)) :=
  AddSubgroup.closure {h | ∃ (f : End P) (g : End Q), (¬ IsUnit f ∨ ¬ IsUnit g) ∧
    h = outerMapEnd f g}

theorem outerEndRad_le : outerEndRad P Q ≤ outerEndSpan P Q 0 :=
  (AddSubgroup.closure_le _).2 fun _ ⟨f, g, _, hh⟩ => hh ▸ outerMap_mem_outerEndSpan f g

theorem smul_mem_outerEndSpan_zero (r : k) {h : End (outer P Q)} (hh : h ∈ outerEndSpan P Q 0) :
    r • h ∈ outerEndSpan P Q 0 := by
  rw [outerEndSpan_zero] at hh ⊢
  induction hh using AddSubgroup.closure_induction with
  | mem h hh =>
    obtain ⟨f, g, rfl⟩ := hh
    exact AddSubgroup.subset_closure ⟨r • f, g, (outerMapEnd_smul_left r f g).symm⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add h h' _ _ hh hh' => rw [smul_add]; exact add_mem hh hh'
  | neg h _ hh => rw [smul_neg]; exact neg_mem hh

theorem smul_mem_outerEndRad (r : k) {h : End (outer P Q)} (hh : h ∈ outerEndRad P Q) :
    r • h ∈ outerEndRad P Q := by
  induction hh using AddSubgroup.closure_induction with
  | mem h hh =>
    obtain ⟨f, g, hfg, rfl⟩ := hh
    rcases hfg with hf | hg
    · exact AddSubgroup.subset_closure
        ⟨f, r • g, Or.inl hf, (outerMapEnd_smul_right r f g).symm⟩
    · exact AddSubgroup.subset_closure
        ⟨r • f, g, Or.inr hg, (outerMapEnd_smul_left r f g).symm⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add h h' _ _ hh hh' => rw [smul_add]; exact add_mem hh hh'
  | neg h _ hh => rw [smul_neg]; exact neg_mem hh

theorem mul_mem_outerEndRad [IsArtinianRing (End P)] [IsArtinianRing (End Q)]
    {n h : End (outer P Q)} (hn : n ∈ outerEndRad P Q) (hh : h ∈ outerEndSpan P Q 0) :
    n * h ∈ outerEndRad P Q := by
  rw [outerEndSpan_zero] at hh
  induction hn using AddSubgroup.closure_induction with
  | mem n hn =>
    obtain ⟨f, g, hfg, rfl⟩ := hn
    induction hh using AddSubgroup.closure_induction with
    | mem h hh =>
      obtain ⟨f', g', rfl⟩ := hh
      rw [outerMapEnd_mul]
      exact AddSubgroup.subset_closure ⟨f * f', g * g',
        hfg.imp (fun hf hu => hf (isUnit_of_mul_isUnit_left hu))
          (fun hg hu => hg (isUnit_of_mul_isUnit_left hu)), rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add h h' _ _ hh hh' => rw [mul_add]; exact add_mem hh hh'
    | neg h _ hh => rw [mul_neg]; exact neg_mem hh
  | zero => rw [zero_mul]; exact zero_mem _
  | add n n' _ _ hn hn' => rw [add_mul]; exact add_mem hn hn'
  | neg n _ hn => rw [neg_mul]; exact neg_mem hn

open Classical in
theorem length_le_countP_add_countP (L : List (End P × End Q))
    (hL : ∀ p ∈ L, ¬ IsUnit p.1 ∨ ¬ IsUnit p.2) :
    L.length ≤ L.countP (fun p => decide (¬ IsUnit p.1)) +
      L.countP (fun p => decide (¬ IsUnit p.2)) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have h1 := ih fun p hp => hL p (List.mem_cons_of_mem _ hp)
    rw [List.length_cons, List.countP_cons, List.countP_cons]
    rcases hL a List.mem_cons_self with h | h
    · rw [if_pos (by simpa using h)]
      omega
    · rw [if_pos (by simpa using h : decide (¬ IsUnit a.2) = true)]
      omega

/-- Long products of elements of the radical vanish. -/
theorem exists_list_prod_eq_zero [IsLocalRing (End P)] [IsLocalRing (End Q)]
    [IsArtinianRing (End P)] [IsArtinianRing (End Q)] :
    ∃ ν : ℕ, ∀ l : List (End (outer P Q)), l.length = ν → (∀ x ∈ l, x ∈ outerEndRad P Q) →
      l.prod = 0 := by
  classical
  obtain ⟨νP, hνP⟩ := IsLocalRing.exists_list_prod_eq_zero (End P)
  obtain ⟨νQ, hνQ⟩ := IsLocalRing.exists_list_prod_eq_zero (End Q)
  refine ⟨νP + νQ, AddSubgroup.list_prod_eq_zero_of_closure fun l hl hmem => ?_⟩
  have hex : ∀ l : List (End (outer P Q)),
      (∀ x ∈ l, ∃ (f : End P) (g : End Q), (¬ IsUnit f ∨ ¬ IsUnit g) ∧ x = outerMapEnd f g) →
      ∃ L : List (End P × End Q), (∀ p ∈ L, ¬ IsUnit p.1 ∨ ¬ IsUnit p.2) ∧
        L.length = l.length ∧
        l.prod = outerMapEnd (L.map Prod.fst).prod (L.map Prod.snd).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], by simp, rfl, outerMapEnd_one.symm⟩
    | cons a t ih =>
      intro h
      obtain ⟨f, g, hfg, rfl⟩ := h a List.mem_cons_self
      obtain ⟨L, hL, hlen, hprod⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨(f, g) :: L, ?_, by simp [hlen], ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hfg
        · exact hL p hp
      · rw [List.prod_cons, hprod, outerMapEnd_mul]
        simp
  obtain ⟨L, hL, hlen, hprod⟩ := hex l hmem
  have hcount := length_le_countP_add_countP L hL
  rw [hprod]
  by_cases h1 : νP ≤ L.countP (fun p => decide (¬ IsUnit p.1))
  · rw [hνP (L.map Prod.fst) (by rw [List.countP_map]; exact h1), outerMapEnd_zero_left]
  · have h2 : νQ ≤ L.countP (fun p => decide (¬ IsUnit p.2)) := by omega
    rw [hνQ (L.map Prod.snd) (by rw [List.countP_map]; exact h2), outerMapEnd_zero_right]

/-- Modulo the radical, every element of the subgroup of degree `0` is a scalar. -/
theorem exists_sub_smul_mem_outerEndRad
    (hPk : ∀ f : End P, ∃ c : k, ¬ IsUnit (f - c • (1 : End P)))
    (hQk : ∀ g : End Q, ∃ c : k, ¬ IsUnit (g - c • (1 : End Q)))
    {h : End (outer P Q)} (hh : h ∈ outerEndSpan P Q 0) :
    ∃ c : k, h - c • (1 : End (outer P Q)) ∈ outerEndRad P Q := by
  rw [outerEndSpan_zero] at hh
  induction hh using AddSubgroup.closure_induction with
  | mem h hh =>
    obtain ⟨f, g, rfl⟩ := hh
    obtain ⟨a, ha⟩ := hPk f
    obtain ⟨b, hb⟩ := hQk g
    refine ⟨a * b, ?_⟩
    have h1 : outerMapEnd f g - (a * b) • (1 : End (outer P Q)) =
        outerMapEnd (f - a • (1 : End P)) g +
          outerMapEnd (a • (1 : End P)) (g - b • (1 : End Q)) := by
      rw [outerMapEnd_sub_left, outerMapEnd_sub_right, sub_add_sub_cancel,
        outerMapEnd_smul_left, outerMapEnd_smul_right, outerMapEnd_one, smul_smul]
    rw [h1]
    exact add_mem (AddSubgroup.subset_closure ⟨_, _, Or.inl ha, rfl⟩)
      (AddSubgroup.subset_closure ⟨_, _, Or.inr hb, rfl⟩)
  | zero => exact ⟨0, by rw [zero_smul, sub_zero]; exact zero_mem _⟩
  | add h h' _ _ hh hh' =>
    obtain ⟨c, hc⟩ := hh
    obtain ⟨c', hc'⟩ := hh'
    refine ⟨c + c', ?_⟩
    have h1 : h + h' - (c + c') • (1 : End (outer P Q)) =
        (h - c • (1 : End (outer P Q))) + (h' - c' • (1 : End (outer P Q))) := by
      rw [add_smul]; abel
    rw [h1]
    exact add_mem hc hc'
  | neg h _ hh =>
    obtain ⟨c, hc⟩ := hh
    refine ⟨-c, ?_⟩
    have h1 : -h - (-c) • (1 : End (outer P Q)) = -(h - c • (1 : End (outer P Q))) := by
      rw [neg_smul]; abel
    rw [h1]
    exact neg_mem hc

theorem pow_mem_outerEndSpan_zero {h : End (outer P Q)} (hh : h ∈ outerEndSpan P Q 0) (j : ℕ) :
    h ^ j ∈ outerEndSpan P Q 0 := by
  induction j with
  | zero => rw [pow_zero]; exact one_mem_outerEndSpan
  | succ j ih =>
    have h1 := mul_mem_outerEndSpan ih hh
    rw [add_zero] at h1
    rw [pow_succ]
    exact h1

/-- An element of the subgroup of degree `0` lies in the radical or is invertible there. -/
theorem mem_outerEndRad_or_exists_inv
    (hPk : ∀ f : End P, ∃ c : k, ¬ IsUnit (f - c • (1 : End P)))
    (hQk : ∀ g : End Q, ∃ c : k, ¬ IsUnit (g - c • (1 : End Q)))
    {ν : ℕ} (hnil : ∀ l : List (End (outer P Q)), l.length = ν →
      (∀ x ∈ l, x ∈ outerEndRad P Q) → l.prod = 0)
    {h : End (outer P Q)} (hh : h ∈ outerEndSpan P Q 0) :
    h ∈ outerEndRad P Q ∨ ∃ y ∈ outerEndSpan P Q 0, h * y = 1 ∧ y * h = 1 := by
  obtain ⟨c, hc⟩ := exists_sub_smul_mem_outerEndRad hPk hQk hh
  rcases eq_or_ne c 0 with rfl | hc0
  · left
    rwa [zero_smul, sub_zero] at hc
  right
  -- `h = c • (1 - t)` with `t` in the radical
  set t : End (outer P Q) := -(c⁻¹ • (h - c • (1 : End (outer P Q)))) with ht
  have htmem : t ∈ outerEndRad P Q := neg_mem (smul_mem_outerEndRad _ hc)
  have hht : h = c • (1 - t) := by
    rw [ht, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    abel
  have htν : t ^ ν = 0 := by
    rw [← List.prod_replicate]
    exact hnil _ (List.length_replicate) fun x hx => by
      rw [List.eq_of_mem_replicate hx]; exact htmem
  have htG : t ∈ outerEndSpan P Q 0 := outerEndRad_le htmem
  refine ⟨c⁻¹ • ∑ j ∈ Finset.range ν, t ^ j, smul_mem_outerEndSpan_zero _
    (sum_mem fun j _ => pow_mem_outerEndSpan_zero htG j), ?_, ?_⟩
  · rw [hht, smul_mul_smul_comm, mul_inv_cancel₀ hc0, one_smul, mul_neg_geom_sum, htν, sub_zero]
  · rw [hht, smul_mul_smul_comm, inv_mul_cancel₀ hc0, one_smul, geom_sum_mul_neg, htν, sub_zero]

/-- The residue field of the endomorphism ring of a projective graded module with local
endomorphism ring over a split algebra is the ground field. -/
theorem exists_not_isUnit_sub_smul (hA : IsSplit k 𝒜) (hP : isFGProjective 𝒜 P)
    (hloc : IsLocalRing (End P)) (f : End P) : ∃ c : k, ¬ IsUnit (f - c • (1 : End P)) := by
  have hsimple : P.top.IsSimple := isSimple_top hP
  have hπ : topπ P ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hsimple.1
    obtain ⟨p, rfl⟩ := topπ_surjective P x
    rw [h0] at hx
    exact hx rfl
  obtain ⟨c, hc⟩ := exists_smul_eq_of_isSplit hA hP hloc hsimple (topπ P) (f ≫ topπ P) hπ
  refine ⟨c, fun hu => hπ ?_⟩
  obtain ⟨v, hv, -⟩ := isUnit_iff_exists.1 hu
  have h0 : (f - c • (1 : End P)) ≫ topπ P = 0 := by
    rw [Preadditive.sub_comp, Linear.smul_comp, hc, sub_eq_zero]
    congr 1
  have h1 : ((f - c • (1 : End P)) * v) ≫ topπ P = topπ P := by
    rw [hv]; exact Category.id_comp _
  rw [End.mul_def, Category.assoc, h0, Limits.comp_zero] at h1
  exact h1.symm

end Outer

end OuterLocal

section Main

variable {k : Type v} [Field k] {A : Type u} {B : Type u} [Ring A] [Ring B] [Algebra k A]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜]
  [GradedAlgebra ℬ]

open OuterLocal in
/-- **The outer product of two projectives with local endomorphism rings has a local
endomorphism ring**, over split Laurentian algebras. -/
theorem isLocalRing_end_outer (hA : IsSplit k 𝒜) (hB : IsSplit k ℬ)
    (hbddA : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥) (hfinA : ∀ m, Module.Finite k (𝒜 m))
    (hbddB : ∃ m₀ : ℤ, ∀ m < m₀, ℬ m = ⊥) (hfinB : ∀ m, Module.Finite k (ℬ m))
    {P : GradedModuleCatB 𝒜} {Q : GradedModuleCatB ℬ} (hP : isFGProjective 𝒜 P)
    (hQ : isFGProjective ℬ Q) (hlocP : IsLocalRing (End P)) (hlocQ : IsLocalRing (End Q)) :
    IsLocalRing (End (outer P Q)) := by
  have := hP.1
  have := hQ.1
  have : Module.Finite k (End P) := finite_hom hfinA P P
  have : Module.Finite k (End Q) := finite_hom hfinB Q Q
  have : IsArtinianRing (End P) := IsArtinianRing.of_finite k (End P)
  have : IsArtinianRing (End Q) := IsArtinianRing.of_finite k (End Q)
  have hnt : Nontrivial (End (outer P Q)) := by
    obtain ⟨p, hp⟩ := exists_ne_zero_of_nontrivial_end (P := P)
    obtain ⟨q, hq⟩ := exists_ne_zero_of_nontrivial_end (P := Q)
    have : Nontrivial (Base P) := nontrivial_of_ne (show Base P from p) 0 hp
    have hinj : Function.Injective
        (LinearMap.toSpanSingleton k (Base Q) (show Base Q from q)) := fun a b hab =>
      smul_left_injective k (show (show Base Q from q) ≠ 0 from hq) hab
    have hnt' : Nontrivial (Base P ⊗[k] Base Q) :=
      TensorProduct.nontrivial_of_linearMap_injective_of_flat_left k (Base P) (Base Q) _ hinj
    obtain ⟨z, hz⟩ := exists_ne (0 : Base P ⊗[k] Base Q)
    refine ⟨⟨1, 0, fun h => hz ?_⟩⟩
    exact congrArg (fun f : End (outer P Q) => f.1 z) h
  obtain ⟨W, hW⟩ := exists_outerEndSpan_eq_bot hbddA hbddB hP hQ
  obtain ⟨ν, hν⟩ := exists_list_prod_eq_zero (P := P) (Q := Q)
  exact IsLocalRing.of_bounded_family (outerEndSpan P Q) one_mem_outerEndSpan
    (fun c d x hx y hy => mul_mem_outerEndSpan hx hy) (mem_iSup_outerEndSpan hP hQ) W hW
    (outerEndRad P Q) outerEndRad_le (fun n hn x hx => mul_mem_outerEndRad hn hx) ν hν
    (fun x hx => mem_outerEndRad_or_exists_inv (exists_not_isUnit_sub_smul hA hP hlocP)
      (exists_not_isUnit_sub_smul hB hQ hlocQ) hν hx)

end Main

end GradedModuleCatB

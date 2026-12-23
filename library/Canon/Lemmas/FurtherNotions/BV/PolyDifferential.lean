/-
Polydifferential operators: sums, multiples, permuted and fixed arguments, and derivatives in one
argument on Euclidean space.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.PolyOperator
import Canon.Lemmas.FurtherTheory.BV.DiagonalTranspose

/-!
# The calculus of polydifferential operators

Sums of polydifferential operators, their multiples by smooth functions and the operators with
permuted arguments are polydifferential, and with all but one argument fixed such an operator is a
differential operator.  On Euclidean space the derivative in one argument has order one.

## Main results

* `FurtherNotions.PolyDifferential.add`, `FurtherNotions.PolyDifferential.fun_smul`
* `FurtherNotions.PolyDifferential.comp_reindex`
* `FurtherNotions.PolyDifferential.exists_isDiffOpOfOrder_argument`
* `FurtherNotions.PolyDifferential.isDiffOpOfOrder_slotDeriv`
* `FurtherNotions.PolyDifferential.slotDeriv_prod`
* `FurtherNotions.PolyDifferential.exists_order`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace FurtherNotions.PolyDifferential

open BVTheory

section

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ} {A A' : (X → V) → X → W}

/-- Only the values on smooth maps count. -/
theorem isDiffOpOfOrder_congr (hA : IsDiffOpOfOrder IX r A)
    (h : ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → A' u = A u) : IsDiffOpOfOrder IX r A' where
  contMDiff_apply u hu := h u hu ▸ hA.contMDiff_apply u hu
  map_add u v hu hv := by rw [h _ (hu.add hv), h u hu, h v hv, hA.map_add u v hu hv]
  map_smul c u hu := by
    rw [h u hu, ← hA.map_smul c u hu]
    exact h _ ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hu)
  iteratedCommutator_eq_zero fs hlen hfs u hu := by
    rw [iteratedCommutator_congr h fs hfs u hu, hA.iteratedCommutator_eq_zero fs hlen hfs u hu]

end

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {B C : MultiOp E k}

/-- A sum of operators of finite order is one. -/
theorem _root_.BVTheory.HasFiniteOrder.add (hB : HasFiniteOrder B) (hC : HasFiniteOrder C) :
    HasFiniteOrder fun s => B s + C s := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB
  obtain ⟨D', ⟨r', hD'⟩, hCD⟩ := hC
  exact ⟨fun s => D s + D' s, ⟨max r r', hD.add hD'⟩, fun s hs x => by
    simp only [Pi.add_apply, hBD s hs, hCD s hs]⟩

/-- A finite sum of operators of finite order is one. -/
theorem _root_.BVTheory.HasFiniteOrder.sum {ι : Type*} (t : Finset ι) {B : ι → MultiOp E k}
    (hB : ∀ i ∈ t, HasFiniteOrder (B i)) : HasFiniteOrder fun s => ∑ i ∈ t, B i s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, ⟨0, fun _ _ => contMDiff_const, fun _ _ _ _ => (add_zero _).symm,
      fun c _ _ => (smul_zero c).symm,
      fun fs _ _ u _ => congrFun (iteratedCommutator_zero_op fs) u⟩, fun s _ x => by simp⟩
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hB a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

/-- A multiple of an operator of finite order by a smooth function is one. -/
theorem _root_.BVTheory.HasFiniteOrder.fun_smul {B : MultiOp E (k + 1)} (hB : HasFiniteOrder B)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) : HasFiniteOrder fun s => f • B s := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB
  let Q : ((Fin (k + 1) → M) → Fin E.size → ℝ) →ₗ[ℝ] (Fin (k + 1) → M) → Fin E.size → ℝ :=
    { toFun := fun w y => f (y 0) • w y
      map_add' := fun _ _ => funext fun _ => smul_add _ _ _
      map_smul' := fun c w => funext fun y => smul_comm (f (y 0)) c (w y) }
  refine ⟨fun s => Q (D s), ⟨r, hD.pullback LinearMap.id Q id (fun _ hg => hg)
    (fun w hw => (hf.comp (contMDiff_pow_apply 0)).smul hw) (fun _ hg => hg) (fun _ _ => rfl)
    fun g w => funext fun y => smul_comm (f (y 0)) (g y) (w y)⟩, fun s hs x => ?_⟩
  show f x • B s x = f x • D s _
  rw [hBD s hs]

/-- An operator of finite order with its arguments permuted is one. -/
theorem _root_.BVTheory.HasFiniteOrder.comp_reindex (hB : HasFiniteOrder B)
    (π : Equiv.Perm (Fin k)) : HasFiniteOrder fun s => B (reindex π s) := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB
  let R : Kernel E k →ₗ[ℝ] Kernel E k :=
    { toFun := reindex π
      map_add' := fun v w => funext fun y => funext fun α => by simp [reindex, mul_add]
      map_smul' := fun c w => funext fun y => funext fun α => by simp [reindex, mul_left_comm] }
  let Q : ((Fin k → M) → Fin E.size → ℝ) →ₗ[ℝ] (Fin k → M) → Fin E.size → ℝ :=
    { toFun := fun w y => w (y ∘ π.symm)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨fun s => Q (D (R s)), ⟨r, hD.pullback R Q (fun f y => f (y ∘ π))
    (fun g hg => IsSmoothKernel.reindex hg π) (fun w hw => hw.comp (contMDiff_pow_comp _))
    (fun f hf => hf.comp (contMDiff_pow_comp _)) (fun f g => ?_) fun f w => ?_⟩, fun s hs x => ?_⟩
  · funext y α
    simp [R, reindex, mul_left_comm]
  · funext y
    simp [Q, Function.comp_assoc]
  · exact hBD _ (hs.reindex π) x

/-- A sum of polydifferential operators is one. -/
theorem add (hB : IsPolyDifferentialOperator B) (hC : IsPolyDifferentialOperator C) :
    IsPolyDifferentialOperator fun s => B s + C s := by
  refine isPolyDifferentialOperator_iff_exists_hasFiniteOrder.2 fun x => ?_
  obtain ⟨B', hB', h⟩ := isPolyDifferentialOperator_iff_exists_hasFiniteOrder.1 hB x
  obtain ⟨C', hC', h'⟩ := isPolyDifferentialOperator_iff_exists_hasFiniteOrder.1 hC x
  refine ⟨_, hB'.add hC', ?_⟩
  filter_upwards [h, h'] with z hz hz' s hs
  exact congrArg₂ (· + ·) (hz s hs) (hz' s hs)

/-- A finite sum of polydifferential operators is one. -/
theorem sum {ι : Type*} (t : Finset ι) {B : ι → MultiOp E k}
    (hB : ∀ i ∈ t, IsPolyDifferentialOperator (B i)) :
    IsPolyDifferentialOperator fun s => ∑ i ∈ t, B i s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (HasFiniteOrder.sum (B := B) ∅ (by simp)).isPolyDifferentialOperator
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (hB a (Finset.mem_insert_self a t))
      (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

/-- A multiple of a polydifferential operator by a smooth function is one. -/
theorem fun_smul {B : MultiOp E (k + 1)} (hB : IsPolyDifferentialOperator B) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) : IsPolyDifferentialOperator fun s => f • B s := by
  refine isPolyDifferentialOperator_iff_exists_hasFiniteOrder.2 fun x => ?_
  obtain ⟨B', hB', h⟩ := isPolyDifferentialOperator_iff_exists_hasFiniteOrder.1 hB x
  exact ⟨_, hB'.fun_smul hf, h.mono fun z hz s hs => congrArg (f z • ·) (hz s hs)⟩

/-- A polydifferential operator with its arguments permuted is one. -/
theorem comp_reindex (hB : IsPolyDifferentialOperator B) (π : Equiv.Perm (Fin k)) :
    IsPolyDifferentialOperator fun s => B (reindex π s) := by
  refine isPolyDifferentialOperator_iff_exists_hasFiniteOrder.2 fun x => ?_
  obtain ⟨B', hB', h⟩ := isPolyDifferentialOperator_iff_exists_hasFiniteOrder.1 hB x
  exact ⟨_, hB'.comp_reindex π, h.mono fun z hz s hs => hz _ (hs.reindex π)⟩

/-- **Locality**: the value at a point depends only on the array near the point repeated. -/
theorem apply_congr_nhds [T2Space M] [IsManifold (𝓡 n) ∞ M] (hB : IsPolyDifferentialOperator B)
    {s t : Kernel E k} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) {x : M}
    (he : s =ᶠ[𝓝 fun _ => x] t) : B s x = B t x := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB x
  have := boundaryless_powModel n k
  rw [hBD.self_of_nhds s hs, hBD.self_of_nhds t ht]
  exact hD.apply_congr_nhds hs ht he

/-- **Finite order** along the diagonal: for some `r` the value at a point vanishes on the arrays
that are products with `r + 1` functions that vanish at the point repeated. -/
theorem exists_order (hB : HasFiniteOrder B) :
    ∃ r : ℕ, ∀ (fs : List ((Fin k → M) → ℝ)) (s : Kernel E k) (x : M), fs.length = r + 1 →
      (∀ f ∈ fs, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ f ∧ f (fun _ => x) = 0) → IsSmoothKernel s →
        B (fs.prod • s) x = 0 := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB
  refine ⟨r, fun fs s x hl hf hs => ?_⟩
  rw [hBD _ ((contMDiff_list_prod fun f h => (hf f h).1).smul hs)]
  exact hD.apply_prod_smul_eq_zero hl (fun f h => (hf f h).1) (fun f h => (hf f h).2) hs

/-- **In each argument an operator of finite order is a differential operator**: the others are
fixed fields. -/
theorem exists_isDiffOpOfOrder_argument (hB : HasFiniteOrder B)
    {e : Fin k → M → Fin E.size → ℝ}
    (he : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) (i : Fin k) :
    ∃ r, IsDiffOpOfOrder (𝓡 n) r fun (u : M → Fin E.size → ℝ) x =>
      B (fun y α => ∏ j, Function.update e i u j (y j) (α j)) x := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB
  have hprod : ∀ (u : M → Fin E.size → ℝ) (y : Fin k → M) (α : Fin k → Fin E.size),
      ∏ j, Function.update e i u j (y j) (α j) =
        u (y i) (α i) * ∏ j ∈ Finset.univ.erase i, e j (y j) (α j) := fun u y α => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  let R : (M → Fin E.size → ℝ) →ₗ[ℝ] Kernel E k :=
    { toFun := fun u y α => ∏ j, Function.update e i u j (y j) (α j)
      map_add' := fun u v => funext fun y => funext fun α => by
        simp only [hprod, Pi.add_apply, add_mul]
      map_smul' := fun c u => funext fun y => funext fun α => by
        simp only [hprod, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply] }
  let Q : ((Fin k → M) → Fin E.size → ℝ) →ₗ[ℝ] M → Fin E.size → ℝ :=
    { toFun := fun w x => w fun _ => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → IsSmoothKernel (R u) := fun u hu => by
    have h : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (Function.update e i u j) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact he j
    exact contMDiff_pi_space.2 fun α => contMDiff_finsetProd (t := Finset.univ)
      (f := fun j (y : Fin k → M) => Function.update e i u j (y j) (α j)) fun j _ =>
        (contMDiff_pi_space.1 (h j) (α j)).comp (contMDiff_pow_apply j)
  refine ⟨r, isDiffOpOfOrder_congr (hD.pullback R Q (fun f y => f (y i)) hR
    (fun w hw => hw.comp (contMDiff_pow_iff.2 fun _ => contMDiff_id))
    (fun f hf => hf.comp (contMDiff_pow_apply i)) (fun f u => ?_) fun f w => rfl)
    fun u hu => funext fun x => hBD _ (hR u hu) x⟩
  funext y α
  show ∏ j, Function.update e i (f • u) j (y j) (α j) =
    f (y i) * ∏ j, Function.update e i u j (y j) (α j)
  rw [hprod, hprod, ← mul_assoc]
  rfl

/-- A differential operator on arrays and a linear map of the components give a polydifferential
operator of finite order. -/
theorem hasFiniteOrder_of_linear {r : ℕ} {D : Kernel E k → Kernel E k}
    (hD : IsDiffOpOfOrder (powModel n k) r D)
    (L : ((Fin k → Fin E.size) → ℝ) →ₗ[ℝ] Fin E.size → ℝ) :
    HasFiniteOrder fun s x => L (D s fun _ => x) := by
  let Q : Kernel E k →ₗ[ℝ] (Fin k → M) → Fin E.size → ℝ :=
    { toFun := fun w y => L (w y)
      map_add' := fun v w => funext fun y => map_add L (v y) (w y)
      map_smul' := fun c w => funext fun y => map_smul L c (w y) }
  exact ⟨fun s => Q (D s), ⟨r, hD.pullback LinearMap.id Q id (fun _ hg => hg)
    (fun w hw => L.toContinuousLinearMap.contMDiff.comp hw) (fun _ hg => hg) (fun _ _ => rfl)
    fun f w => funext fun y => map_smul L (f y) (w y)⟩, fun _ _ _ => rfl⟩

/-- A differential operator on arrays and a linear map of the components give a polydifferential
operator. -/
theorem isPolyDifferentialOperator_of_linear {r : ℕ} {D : Kernel E k → Kernel E k}
    (hD : IsDiffOpOfOrder (powModel n k) r D)
    (L : ((Fin k → Fin E.size) → ℝ) →ₗ[ℝ] Fin E.size → ℝ) :
    IsPolyDifferentialOperator fun s x => L (D s fun _ => x) :=
  (hasFiniteOrder_of_linear hD L).isPolyDifferentialOperator

section Euclidean

variable {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The derivative of an array in the direction `v` of its `i`-th point. -/
def slotDeriv (i : Fin k) (v : EuclideanSpace ℝ (Fin n)) (s : Kernel E k) : Kernel E k :=
  fun y => fderiv ℝ s y (Pi.single i v)

/-- The derivative in one point has order one. -/
theorem isDiffOpOfOrder_slotDeriv (i : Fin k) (v : EuclideanSpace ℝ (Fin n)) :
    IsDiffOpOfOrder (powModel n k) 1 (slotDeriv i v : Kernel E k → Kernel E k) := by
  have hc : ∀ {f : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ} {u : Kernel E k}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ u → BVTheory.commutator f (slotDeriv i v) u =
        (fun y => fderiv ℝ f y (Pi.single i v)) • u := fun {f u} hf hu => by
    funext y
    simp [BVTheory.commutator, slotDeriv,
      fderiv_smul (hf.differentiable (by simp) y) (hu.differentiable (by simp) y)]
  refine ⟨fun u hu => ?_, fun u w hu hw => ?_, fun c u hu => ?_, fun fs hl hfs u hu => ?_⟩
  · rw [contMDiff_pow_iff_contDiff] at hu ⊢
    exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · rw [contMDiff_pow_iff_contDiff] at hu hw
    funext y
    simp [slotDeriv, fderiv_add (hu.differentiable (by simp) y) (hw.differentiable (by simp) y)]
  · rw [contMDiff_pow_iff_contDiff] at hu
    funext y
    simp [slotDeriv, fderiv_const_smul (hu.differentiable (by simp) y)]
  · obtain ⟨f, g, rfl⟩ := List.length_eq_two.mp hl
    have hf := contMDiff_pow_iff_contDiff.1 (hfs f (by simp))
    have hg := contMDiff_pow_iff_contDiff.1 (hfs g (by simp))
    have hu' := contMDiff_pow_iff_contDiff.1 hu
    show BVTheory.commutator g (slotDeriv i v) (f • u) -
      f • BVTheory.commutator g (slotDeriv i v) u = 0
    rw [hc hg (hf.smul hu'), hc hg hu', smul_comm, sub_self]

/-- The derivative in one point of a product of fields is taken in its factor. -/
theorem slotDeriv_prod {e : Fin k → EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ}
    (he : ∀ j, ContDiff ℝ ∞ (e j)) (i : Fin k) (v : EuclideanSpace ℝ (Fin n)) :
    slotDeriv (E := E) i v (fun y α => ∏ j, e j (y j) (α j)) =
      fun y α => ∏ j, Function.update e i (fun x => fderiv ℝ (e i) x v) j (y j) (α j) := by
  funext y α
  let w : Fin k → EuclideanSpace ℝ (Fin n) := Pi.single i v
  have hs : ContDiff ℝ ∞ fun (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) =>
      ∏ j, e j (y j) (α j) := contDiff_pi.2 fun α => contDiff_prod fun j _ =>
    (contDiff_pi.1 (he j) (α j)).comp (contDiff_apply ℝ _ j)
  have hline : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have h1 : HasDerivAt (fun t : ℝ => ∏ j, e j ((y + t • w) j) (α j))
      (slotDeriv (E := E) i v (fun y α => ∏ j, e j (y j) (α j)) y α) 0 := by
    have h := (hs.differentiable (by simp) (y + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hline
    rw [zero_smul, add_zero] at h
    exact hasDerivAt_pi.1 h α
  have hi : HasDerivAt (fun t : ℝ => e i (y i + t • v) (α i)) (fderiv ℝ (e i) (y i) v (α i)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => y i + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (y i)
    have h := ((he i).differentiable (by simp) (y i + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hl
    rw [zero_smul, add_zero] at h
    exact hasDerivAt_pi.1 h (α i)
  refine h1.unique ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    Finset.prod_congr (g := fun j => e j (y j) (α j)) rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  refine (hi.mul_const _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show ∏ j, e j ((y + t • w) j) (α j) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine congrArg₂ (· * ·) (by simp [w]) (Finset.prod_congr rfl fun j hj => ?_)
  simp [w, Finset.ne_of_mem_erase hj]

end Euclidean

end FurtherNotions.PolyDifferential

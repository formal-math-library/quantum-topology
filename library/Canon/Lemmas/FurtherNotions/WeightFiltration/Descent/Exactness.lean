/-
Exactness of the chains of an object from cones and fillings.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Bisimplicial

/-!
# Chains that are exact by cones and fillings

Let `D` be semi-simplicial in two directions.  If the maps from an object `X` to `D` have cones in
the second direction, over representatives of classes, and the semi-simplicial set of the classes
has fillings below `N`, then the chains of `X` are exact in the degrees below `N`.

## Main definition

* `FurtherNotions.WeightFiltration.BiObject.Cones`

## Main result

* `FurtherNotions.WeightFiltration.BiObject.Cones.exists_operator_eq`
-/

open CategoryTheory Finsupp

namespace FurtherNotions.WeightFiltration.BiObject

open Models

universe u v w

variable {C : Type u} [Category.{v} C]

/-- **Cones** for the maps from `X` in the second direction: classes of the maps to the objects
`(p, 0)`, with representatives, and over each map the cone with the representative of its class as
vertex. -/
structure Cones (D : BiObject C) (X : C) where
  /-- The classes. -/
  Q : ℕ → Type w
  /-- The faces of the classes. -/
  face : ∀ p, Fin (p + 1) → Q (p + 1) → Q p
  /-- The class of a map. -/
  cls : ∀ p, (X ⟶ D.obj p 0) → Q p
  /-- The representative of a class. -/
  rep : ∀ p, Q p → (X ⟶ D.obj p 0)
  /-- The cone over a map. -/
  cone : ∀ p q, (X ⟶ D.obj p q) → (X ⟶ D.obj p (q + 1))
  cls_rep : ∀ p x, cls p (rep p x) = x
  cls_hface : ∀ p i b, cls p (b ≫ D.hface p 0 i) = face p i (cls (p + 1) b)
  cls_vface : ∀ p b, cls p (b ≫ D.vface p 0 0) = cls p (b ≫ D.vface p 0 1)
  cone_vface_zero : ∀ p q b, cone p q b ≫ D.vface p q 0 = b
  cone_vface_one : ∀ p b, cone p 0 b ≫ D.vface p 0 1 = rep p (cls p b)
  cone_vface_succ : ∀ p q b j,
    cone p (q + 1) b ≫ D.vface p (q + 1) j.succ = cone p q (b ≫ D.vface p q j)

namespace Cones

variable {D : BiObject C} {X : C} (K : Cones.{u, v, w} D X)

/-- The cones over a chain, with a sign. -/
noncomputable def coneChain : Chain D.model X →ₗ[ℤ] Chain D.model X :=
  linearCombination ℤ fun x => single ⟨(x.1.1, x.1.2 + 1), K.cone _ _ x.2⟩ ((-1) ^ x.1.1)

/-- The part of a chain at `(n, 0)`, as a chain of classes. -/
noncomputable def classes (n : ℕ) : Chain D.model X →ₗ[ℤ] (K.Q n →₀ ℤ) :=
  linearCombination ℤ fun x => match x with
    | ⟨(p, 0), b⟩ => if h : p = n then single (h ▸ K.cls p b) 1 else 0
    | ⟨(_, _ + 1), _⟩ => 0

/-- The chain at `(n, 0)` of the representatives of classes. -/
noncomputable def representatives (n : ℕ) : (K.Q n →₀ ℤ) →ₗ[ℤ] Chain D.model X :=
  lmapDomain ℤ ℤ fun x => ⟨(n, 0), K.rep n x⟩

variable {K}

/-- The cone over a single map. -/
theorem coneChain_single (p q : ℕ) (b : X ⟶ D.obj p q) (a : ℤ) :
    K.coneChain (single ⟨(p, q), b⟩ a) = single ⟨(p, q + 1), K.cone p q b⟩ (a * (-1) ^ p) := by
  simp [coneChain]

/-- The class of a single map to the object `(n, 0)`. -/
theorem classes_single (n : ℕ) (b : X ⟶ D.obj n 0) (a : ℤ) :
    K.classes n (single ⟨(n, 0), b⟩ a) = single (K.cls n b) a := by
  simp [classes]

/-- Maps to the object `(p, 0)` do not count for the classes at `n ≠ p`. -/
theorem classes_single_of_ne {n p : ℕ} (h : p ≠ n) (b : X ⟶ D.obj p 0) (a : ℤ) :
    K.classes n (single ⟨(p, 0), b⟩ a) = 0 := by
  simp [classes, h]

/-- Maps to the objects off the row `0` have no classes. -/
theorem classes_single_succ (n p q : ℕ) (b : X ⟶ D.obj p (q + 1)) (a : ℤ) :
    K.classes n (single ⟨(p, q + 1), b⟩ a) = 0 := by
  simp [classes]

/-- The representative of a single class. -/
theorem representatives_single (n : ℕ) (x : K.Q n) (a : ℤ) :
    K.representatives n (single x a) = single ⟨(n, 0), K.rep n x⟩ a := by
  simp [representatives]

/-- The classes of the representatives. -/
theorem classes_representatives (n : ℕ) (c : K.Q n →₀ ℤ) :
    K.classes n (K.representatives n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single x a => rw [representatives_single, classes_single, K.cls_rep]

/-- The classes of a boundary. -/
theorem classes_operator (n : ℕ) (a : Chain D.model X) :
    K.classes n (operator D.boundary X a) = Filling.boundary K.face n (K.classes (n + 1) a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single x a =>
    obtain ⟨⟨p, q⟩, b⟩ := x
    rw [operator_boundary, map_add]
    rcases q with _ | _ | q
    · rw [operator_vboundary_zero, map_zero, add_zero]
      rcases p with _ | p
      · rw [operator_hboundary_zero, classes_single_of_ne (Nat.succ_ne_zero n).symm, map_zero,
          map_zero]
      · rw [operator_hboundary_succ, map_sum]
        by_cases h : p = n
        · subst h
          rw [classes_single, ← mul_one a, ← smul_eq_mul, ← smul_single, map_smul,
            Filling.boundary_single, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [classes_single, K.cls_hface, smul_single, smul_eq_mul, smul_eq_mul, mul_one]
        · rw [classes_single_of_ne (by omega), map_zero]
          exact Finset.sum_eq_zero fun i _ => classes_single_of_ne h _ _
    · rw [classes_single_succ, map_zero, operator_vboundary_succ, map_sum, Fin.sum_univ_two]
      have h1 : K.classes n (operator D.hboundary X (single ⟨(p, 0 + 1), b⟩ a)) = 0 := by
        rcases p with _ | p
        · rw [operator_hboundary_zero, map_zero]
        · rw [operator_hboundary_succ, map_sum]
          exact Finset.sum_eq_zero fun i _ => classes_single_succ _ _ _ _ _
      rw [h1, zero_add]
      by_cases h : p = n
      · subst h
        rw [classes_single, classes_single, K.cls_vface, ← single_add, single_eq_zero]
        simp
      · rw [classes_single_of_ne h, classes_single_of_ne h, add_zero]
    · rw [classes_single_succ, map_zero, operator_vboundary_succ, map_sum]
      have h1 : K.classes n (operator D.hboundary X (single ⟨(p, q + 1 + 1), b⟩ a)) = 0 := by
        rcases p with _ | p
        · rw [operator_hboundary_zero, map_zero]
        · rw [operator_hboundary_succ, map_sum]
          exact Finset.sum_eq_zero fun i _ => classes_single_succ _ _ _ _ _
      rw [h1, zero_add]
      exact Finset.sum_eq_zero fun i _ => classes_single_succ _ _ _ _ _

/-- The homotopy formula of the cones. -/
theorem vboundary_coneChain {n : ℕ} {a : Chain D.model X} (ha : a ∈ degree deg D.model n X) :
    operator D.vboundary X (K.coneChain a) + K.coneChain (operator D.vboundary X a) =
      a - K.representatives n (K.classes n a) := by
  rw [degree, supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, add_sub_add_comm, ← ha, ← hb]; abel
  | smul c a _ ha => simp only [map_smul, ← smul_add, ← smul_sub, ha]
  | mem a ha =>
    obtain ⟨⟨⟨p, q⟩, b⟩, hx, rfl⟩ := ha
    have hsq : ((-1 : ℤ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    rw [coneChain_single, operator_vboundary_succ]
    rcases q with _ | q
    · obtain rfl : p = n := hx
      rw [operator_vboundary_zero, map_zero, add_zero, classes_single, representatives_single,
        Fin.sum_univ_two, K.cone_vface_zero, K.cone_vface_one, sub_eq_add_neg, ← single_neg]
      congr 2
      · simp [hsq]
      · simp [hsq]
    · rw [Fin.sum_univ_succ, K.cone_vface_zero, classes_single_succ, map_zero, sub_zero,
        operator_vboundary_succ, map_sum, add_assoc, ← Finset.sum_add_distrib]
      have h : ∀ j : Fin (q + 2),
          single (⟨(p, q + 1), K.cone p (q + 1) b ≫ D.vface p (q + 1) j.succ⟩ : Σ s, X ⟶ D.model s)
              (1 * (-1) ^ p * ((-1) ^ p * (-1) ^ (j.succ : ℕ))) +
            K.coneChain (single ⟨(p, q), b ≫ D.vface p q j⟩
              (1 * ((-1) ^ p * (-1) ^ (j : ℕ)))) = 0 := by
        intro j
        rw [coneChain_single, K.cone_vface_succ, ← single_add, single_eq_zero, Fin.val_succ]
        ring
      rw [Finset.sum_eq_zero fun j _ => h j, add_zero]
      congr 1
      simp [hsq]

omit K in
/-- A linear map sends chains with a given support to a submodule if it does so on the generators.
-/
theorem map_mem_of_forall_single {α : Type*} {N : Type*} [AddCommGroup N] {f : (α →₀ ℤ) →ₗ[ℤ] N}
    {A : Set α} {P : Submodule ℤ N} (h : ∀ x ∈ A, f (single x 1) ∈ P) {z : α →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ A) : f z ∈ P := by
  rw [supported_eq_span_single] at hz
  refine (Submodule.span_le (p := P.comap f)).2 ?_ hz
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- The operator of cones raises the degree. -/
theorem coneChain_mem_degree {n : ℕ} {z : Chain D.model X} (hz : z ∈ degree deg D.model n X) :
    K.coneChain z ∈ degree deg D.model (n + 1) X := by
  refine map_mem_of_forall_single (fun x hx => ?_) hz
  obtain ⟨⟨p, q⟩, b⟩ := x
  have h : p + q = n := hx
  rw [coneChain_single]
  exact single_mem_degree (deg := deg) (M := D.model) (s := (p, q + 1))
    (by simp only [deg]; omega) _ _

/-- A cycle of degree `n` with the class zero at `(n, 0)` is a boundary. -/
theorem exists_operator_eq_of_classes_eq_zero {n : ℕ} (k : ℕ) : ∀ z : Chain D.model X,
    z ∈ supported ℤ ℤ {x : Σ s, X ⟶ D.model s | deg x.1 = n ∧ x.1.1 < k} →
      operator D.boundary X z = 0 → K.classes n z = 0 →
        ∃ w ∈ degree deg D.model (n + 1) X, operator D.boundary X w = z := by
  induction k with
  | zero =>
    intro z hz _ _
    rw [show {x : Σ s, X ⟶ D.model s | deg x.1 = n ∧ x.1.1 < 0} = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ hx.2, supported_empty] at hz
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero, (Submodule.mem_bot ℤ).1 hz]⟩
  | succ k ih =>
    intro z hz hDz hcz
    have hzn : z ∈ degree deg D.model n X := supported_mono (fun x hx => hx.1) hz
    -- the remaining chain
    set z' := z - operator D.boundary X (K.coneChain z) with hz'
    have hv := vboundary_coneChain (K := K) hzn
    have hD := hDz
    rw [hcz, map_zero, sub_zero] at hv
    rw [operator_boundary, ← eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm,
      ← eq_neg_iff_add_eq_zero] at hD
    rw [hD, map_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hv
    have hz'' : z' = -K.coneChain (operator D.hboundary X z) -
        operator D.hboundary X (K.coneChain z) := by
      rw [hz', operator_boundary, hv]
      abel
    -- it lives in the columns below `k` and above the row `0`
    have hmem : z' ∈ supported ℤ ℤ
        {x : Σ s, X ⟶ D.model s | (deg x.1 = n ∧ x.1.1 < k) ∧ 0 < x.1.2} := by
      rw [hz'']
      refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
      · refine map_mem_of_forall_single (f := K.coneChain ∘ₗ operator D.hboundary X)
          (fun x hx => ?_) hz
        obtain ⟨⟨_ | p, q⟩, b⟩ := x
        · rw [LinearMap.comp_apply, operator_hboundary_zero, map_zero]
          exact Submodule.zero_mem _
        · rw [LinearMap.comp_apply, operator_hboundary_succ, map_sum]
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [coneChain_single]
          refine single_mem_supported _ _ ⟨⟨?_, Nat.lt_of_succ_lt_succ hx.2⟩, Nat.succ_pos q⟩
          have := hx.1
          simp only [deg] at this ⊢
          omega
      · refine map_mem_of_forall_single (f := operator D.hboundary X ∘ₗ K.coneChain)
          (fun x hx => ?_) hz
        obtain ⟨⟨_ | p, q⟩, b⟩ := x
        · rw [LinearMap.comp_apply, coneChain_single, operator_hboundary_zero]
          exact Submodule.zero_mem _
        · rw [LinearMap.comp_apply, coneChain_single, operator_hboundary_succ]
          refine Submodule.sum_mem _ fun i _ => ?_
          refine single_mem_supported _ _ ⟨⟨?_, Nat.lt_of_succ_lt_succ hx.2⟩, Nat.succ_pos q⟩
          have := hx.1
          simp only [deg] at this ⊢
          omega
    obtain ⟨w, hw, hDw⟩ := ih z' (supported_mono (fun x hx => hx.1) hmem)
      (by rw [hz', map_sub, hDz, boundary_boundary, sub_zero]) (by
        rw [← Submodule.mem_bot ℤ]
        refine map_mem_of_forall_single (fun x hx => ?_) hmem
        obtain ⟨⟨p, _ | q⟩, b⟩ := x
        · exact absurd hx.2 (lt_irrefl 0)
        · rw [classes_single_succ]
          exact Submodule.zero_mem _)
    refine ⟨w + K.coneChain z, Submodule.add_mem _ hw (coneChain_mem_degree hzn), ?_⟩
    rw [map_add, hDw, hz', sub_add_cancel]

variable (K) in
/-- **Exactness.**  If the classes of the maps from `X` have fillings below `N`, then the chains of
`X` are exact in the degrees below `N`. -/
theorem exists_operator_eq {N : ℕ}
    (hfill : ∀ p < N, ∀ y, Filling.IsMatching K.face p y → ∃ t, ∀ i, K.face p i t = y i)
    {n : ℕ} (hn : n < N) {z : Chain D.model X} (hz : z ∈ degree deg D.model n X)
    (hDz : operator D.boundary X z = 0) :
    ∃ w ∈ degree deg D.model (n + 1) X, operator D.boundary X w = z := by
  have hface : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      K.face p i (K.face (p + 1) j.succ x) = K.face p j (K.face (p + 1) i.castSucc x) := by
    intro p i j hij x
    rw [← K.cls_rep _ x, ← K.cls_hface, ← K.cls_hface, ← K.cls_hface, ← K.cls_hface, Category.assoc,
      Category.assoc, D.hface_hface p 0 i j hij]
  obtain ⟨c, hc⟩ := Filling.exists_boundary_eq hface hfill hn (c := K.classes n z) (by
    cases n with
    | zero => trivial
    | succ n => exact (classes_operator n z).symm.trans (by rw [hDz, map_zero]))
  have hr : K.representatives (n + 1) c ∈ degree deg D.model (n + 1) X := by
    refine map_mem_of_forall_single (A := Set.univ) (fun x _ => ?_) (by simp)
    rw [representatives_single]
    exact single_mem_degree rfl _ _
  have hDr : operator D.boundary X (K.representatives (n + 1) c) ∈ degree deg D.model n X :=
    operator_mem_degree (fun s hs => D.isBoundary.succ n s hs) hr
  have hsub : degree deg D.model n X ≤
      supported ℤ ℤ {x : Σ s, X ⟶ D.model s | deg x.1 = n ∧ x.1.1 < n + 1} :=
    supported_mono fun x (hx : x.1.1 + x.1.2 = n) => ⟨hx, by omega⟩
  obtain ⟨w, hw, hDw⟩ := exists_operator_eq_of_classes_eq_zero (K := K) (n := n) (n + 1)
    (z - operator D.boundary X (K.representatives (n + 1) c)) (hsub (Submodule.sub_mem _ hz hDr))
    (by rw [map_sub, hDz, boundary_boundary, sub_zero])
    (by rw [map_sub, classes_operator, classes_representatives, hc, sub_self])
  exact ⟨w + K.representatives (n + 1) c, Submodule.add_mem _ hw hr, by
    rw [map_add, hDw, sub_add_cancel]⟩

end Cones

end FurtherNotions.WeightFiltration.BiObject

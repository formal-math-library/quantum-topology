/-
The operators of a braiding datum on functions of words, and their transforms.
-/
import Canon.Lemmas.Hopf.FRT.VectorQuotient
import Canon.Lemmas.BMW.HeckeContent
import Canon.Lemmas.BMW.SiteMatrix

/-!
# Operators of a braiding datum on functions of words

The braiding, the contraction with the cup and the insertion of the cap act on the functions of
words at every position. The transform `BMW.Datum.formValue` by a matrix that they intertwine
commutes with them, so they keep the functions that such a matrix fixes. On functions that all
contractions with the cup kill, the braidings satisfy the relations of the Hecke algebra.

## Main definitions

* `BMW.Datum.siteOp`, `BMW.Datum.cupContract`, `BMW.Datum.capInsert`.
* `BMW.Datum.downChain`, `BMW.Datum.upChain`: products of consecutive braidings.
* `BMW.Datum.IsFixedForm`: the functions fixed by a matrix.

## Main results

* `BMW.Datum.formValue_siteOp`, `formValue_cupContract`, `formValue_capInsert`.
* `BMW.Datum.siteOp_quad`, `siteOp_braid`, `siteOp_far`.
* `BMW.Datum.jucysMurphy_eq`: a Jucys–Murphy element is the product of two chains.
* `BMW.Datum.killsRelations_of_forall`.
-/

open Finset Matrix Bialgebra.FRT

universe u v

namespace BMW.Datum

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum k k ι)

section Operators

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- The braiding applied to the letters at the positions `i`, `i + 1`. -/
def siteOp : ℕ → (List ι → M) →ₗ[k] (List ι → M)
  | 0 => LinearMap.pi fun
    | u :: v :: w => ∑ a, ∑ b, d.X a b u v • LinearMap.proj (a :: b :: w)
    | w => LinearMap.proj w
  | i + 1 => LinearMap.pi fun
    | u :: w => (LinearMap.proj w).comp
        ((siteOp i).comp (LinearMap.pi fun z => LinearMap.proj (u :: z)))
    | [] => LinearMap.proj []

/-- The contraction of the letters at the positions `i`, `i + 1` with the cup. -/
def cupContract : ℕ → (List ι → M) →ₗ[k] (List ι → M)
  | 0 => LinearMap.pi fun w => ∑ a, ∑ b, d.C a b • LinearMap.proj (a :: b :: w)
  | i + 1 => LinearMap.pi fun
    | u :: w => (LinearMap.proj w).comp
        ((cupContract i).comp (LinearMap.pi fun z => LinearMap.proj (u :: z)))
    | [] => 0

/-- The insertion of the cap at the positions `i`, `i + 1`. -/
def capInsert : ℕ → (List ι → M) →ₗ[k] (List ι → M)
  | 0 => LinearMap.pi fun
    | u :: v :: w => d.D u v • LinearMap.proj w
    | _ => 0
  | i + 1 => LinearMap.pi fun
    | u :: w => (LinearMap.proj w).comp
        ((capInsert i).comp (LinearMap.pi fun z => LinearMap.proj (u :: z)))
    | [] => 0

/-- The braiding at the first position. -/
@[simp] theorem siteOp_zero_cons (g : List ι → M) (u v : ι) (w : List ι) :
    d.siteOp 0 g (u :: v :: w) = ∑ a, ∑ b, d.X a b u v • g (a :: b :: w) := by
  simp [siteOp]

/-- The braiding at a later position passes the first letter. -/
@[simp] theorem siteOp_succ_cons (i : ℕ) (g : List ι → M) (u : ι) (w : List ι) :
    d.siteOp (i + 1) g (u :: w) = d.siteOp i (fun z => g (u :: z)) w := by
  rfl

/-- The contraction at the first position. -/
@[simp] theorem cupContract_zero (g : List ι → M) (w : List ι) :
    d.cupContract 0 g w = ∑ a, ∑ b, d.C a b • g (a :: b :: w) := by
  simp [cupContract]

/-- The contraction at a later position passes the first letter. -/
@[simp] theorem cupContract_succ_cons (i : ℕ) (g : List ι → M) (u : ι) (w : List ι) :
    d.cupContract (i + 1) g (u :: w) = d.cupContract i (fun z => g (u :: z)) w := by
  rfl

/-- The insertion at the first position. -/
@[simp] theorem capInsert_zero_cons (g : List ι → M) (u v : ι) (w : List ι) :
    d.capInsert 0 g (u :: v :: w) = d.D u v • g w := by
  simp [capInsert]

/-- The insertion at a later position passes the first letter. -/
@[simp] theorem capInsert_succ_cons (i : ℕ) (g : List ι → M) (u : ι) (w : List ι) :
    d.capInsert (i + 1) g (u :: w) = d.capInsert i (fun z => g (u :: z)) w := by
  rfl

/-- The braidings at one place satisfy the quadratic relation up to cap and cup. -/
theorem siteOp_quad : ∀ (i : ℕ) (g : List ι → M) (w : List ι), i + 2 ≤ w.length →
    d.siteOp i (d.siteOp i g) w = (d.q - d.q⁻¹) • d.siteOp i g w + g w -
      ((d.q - d.q⁻¹) * d.a⁻¹) • d.capInsert i (d.cupContract i g) w
  | 0, g, u :: v :: w, _ => by
    simp only [siteOp_zero_cons, capInsert_zero_cons, cupContract_zero, Finset.smul_sum,
      smul_smul, ← Fintype.sum_prod_type']
    have e : ∀ a b, ∑ p, ∑ r, d.X a b p r * d.X p r u v = (if a = u ∧ b = v then (1 : k) else 0) +
        (d.q - d.q⁻¹) * d.X a b u v - (d.q - d.q⁻¹) * d.a⁻¹ * (d.C a b * d.D u v) := fun a b => by
      simpa only [smul_eq_mul] using d.quad a b u v
    calc ∑ x : ι × ι × ι × ι, (d.X x.1 x.2.1 u v * d.X x.2.2.1 x.2.2.2 x.1 x.2.1) •
          g (x.2.2.1 :: x.2.2.2 :: w)
        = ∑ a, ∑ b, (∑ p, ∑ r, d.X a b p r * d.X p r u v) • g (a :: b :: w) := by
          simp only [Finset.sum_smul, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1),
            fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
            fun x => by simp only [Equiv.coe_fn_mk]; rw [mul_comm]
      _ = _ := by
          simp only [e, add_smul, sub_smul, ite_smul, one_smul, zero_smul, ite_and,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
            Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
            ← Fintype.sum_prod_type']
          rw [add_comm (g (u :: v :: w))]
          simp only [mul_assoc, mul_comm (d.C _ _) (d.D u v)]
  | 0, g, [], h => by simp at h
  | 0, g, [u], h => by simp at h
  | i + 1, g, [], h => by simp at h
  | i + 1, g, u :: w, h => by
    simpa using siteOp_quad i (fun z => g (u :: z)) w (by simpa using h)

/-- The braidings at neighbouring places satisfy the braid relation. -/
theorem siteOp_braid : ∀ (i : ℕ) (g : List ι → M) (w : List ι), i + 3 ≤ w.length →
    d.siteOp i (d.siteOp (i + 1) (d.siteOp i g)) w =
      d.siteOp (i + 1) (d.siteOp i (d.siteOp (i + 1) g)) w
  | 0, g, x :: y :: z :: w, _ => by
    simp only [siteOp_zero_cons, zero_add, siteOp_succ_cons, Finset.smul_sum, smul_smul]
    have e : ∀ a b c, ∑ p, ∑ r, ∑ s, d.X a b p r * d.X r c s z * d.X p s x y =
        ∑ p, ∑ r, ∑ s, d.X b c r s * d.X a r x p * d.X p s y z := fun a b c => d.ybe a b c x y z
    calc _ = ∑ a, ∑ b, ∑ c, (∑ p, ∑ r, ∑ s, d.X a b p r * d.X r c s z * d.X p s x y) •
          g (a :: b :: c :: w) := by
          simp only [Finset.sum_smul, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv
            ⟨fun t => (t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1, t.1, t.2.2.1, t.2.1),
              fun t => (t.2.2.2.1, t.2.2.2.2.2, t.2.2.2.2.1, t.2.2.1, t.1, t.2.1),
              fun _ => rfl, fun _ => rfl⟩ _ _ fun t => by
            simp only [Equiv.coe_fn_mk]; ring_nf
      _ = _ := by
          simp only [e]
          simp only [Finset.sum_smul, ← Fintype.sum_prod_type']
          symm
          exact Fintype.sum_equiv
            ⟨fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, t.1, t.2.2.2.1, t.2.1),
              fun t => (t.2.2.2.1, t.2.2.2.2.2, t.1, t.2.2.2.2.1, t.2.1, t.2.2.1),
              fun _ => rfl, fun _ => rfl⟩ _ _ fun t => by
            simp only [Equiv.coe_fn_mk]; ring_nf
  | 0, g, [], h => by simp at h
  | 0, g, [x], h => by simp at h
  | 0, g, [x, y], h => by simp at h
  | i + 1, g, [], h => by simp at h
  | i + 1, g, u :: w, h => by
    simpa using siteOp_braid i (fun z => g (u :: z)) w (by simpa using h)

/-- The braidings at distant places commute. -/
theorem siteOp_far : ∀ (i l : ℕ) (g : List ι → M) (w : List ι), i + 2 ≤ l → l + 2 ≤ w.length →
    d.siteOp i (d.siteOp l g) w = d.siteOp l (d.siteOp i g) w
  | 0, l + 2, g, u :: v :: w, _, _ => by
    simp only [siteOp_zero_cons, siteOp_succ_cons]
    have e : (fun z => d.siteOp 0 g (u :: v :: z)) =
        ∑ a, ∑ b, d.X a b u v • fun z => g (a :: b :: z) := by
      funext z
      simp
    simp only [show (fun z => ∑ a, ∑ b, d.X a b u v • g (a :: b :: z)) =
      ∑ a, ∑ b, d.X a b u v • fun z => g (a :: b :: z) from by funext z; simp, map_sum,
      map_smul, Finset.sum_apply, Pi.smul_apply]
  | i + 1, l + 1, g, u :: w, h, h' => by
    simpa using siteOp_far i l (fun z => g (u :: z)) w (by omega) (by simpa using h')
  | 0, 0, _, _, h, _ => by omega
  | 0, 1, _, _, h, _ => by omega
  | i + 1, 0, _, _, h, _ => by omega
  | 0, l + 2, _, [], _, h => by simp at h
  | 0, l + 2, _, [u], _, h => by simp at h
  | i + 1, l + 1, _, [], _, h => by simp at h

/-- A linear map commutes with the braidings. -/
theorem siteOp_map {M' : Type*} [AddCommGroup M'] [Module k M'] (φ : M →ₗ[k] M') :
    ∀ (i : ℕ) (g : List ι → M) (w : List ι),
      d.siteOp i (fun z => φ (g z)) w = φ (d.siteOp i g w)
  | 0, g, u :: v :: w => by simp [map_sum]
  | 0, g, [] => rfl
  | 0, g, [u] => rfl
  | i + 1, g, [] => rfl
  | i + 1, g, u :: w => by simpa using siteOp_map φ i (fun z => g (u :: z)) w

/-- A linear map commutes with the contractions. -/
theorem cupContract_map {M' : Type*} [AddCommGroup M'] [Module k M'] (φ : M →ₗ[k] M') :
    ∀ (i : ℕ) (g : List ι → M) (w : List ι),
      d.cupContract i (fun z => φ (g z)) w = φ (d.cupContract i g w)
  | 0, g, w => by simp [map_sum]
  | i + 1, g, [] => by simp [cupContract]
  | i + 1, g, u :: w => by simpa using cupContract_map φ i (fun z => g (u :: z)) w

/-- A linear map commutes with the insertions. -/
theorem capInsert_map {M' : Type*} [AddCommGroup M'] [Module k M'] (φ : M →ₗ[k] M') :
    ∀ (i : ℕ) (g : List ι → M) (w : List ι),
      d.capInsert i (fun z => φ (g z)) w = φ (d.capInsert i g w)
  | 0, g, u :: v :: w => by simp
  | 0, g, [] => by simp [capInsert]
  | 0, g, [u] => by simp [capInsert]
  | i + 1, g, [] => by simp [capInsert]
  | i + 1, g, u :: w => by simpa using capInsert_map φ i (fun z => g (u :: z)) w

/-- The value of a braiding at a word depends only on the values at the words of its length. -/
theorem siteOp_congr {g g' : List ι → M} : ∀ (i : ℕ) (w : List ι),
    (∀ z, z.length = w.length → g z = g' z) → d.siteOp i g w = d.siteOp i g' w
  | 0, u :: v :: w, h => by
    simp only [siteOp_zero_cons]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [h _ (by simp)]
  | 0, [], h => h [] rfl
  | 0, [u], h => h [u] rfl
  | i + 1, [], h => h [] rfl
  | i + 1, u :: w, h => by
    simpa using siteOp_congr i w fun z hz => h (u :: z) (by simp [hz])

/-- The value of a contraction at a word depends only on the values at the words two longer. -/
theorem cupContract_congr {g g' : List ι → M} : ∀ (i : ℕ) (w : List ι),
    (∀ z, z.length = w.length + 2 → g z = g' z) → d.cupContract i g w = d.cupContract i g' w
  | 0, w, h => by
    simp only [cupContract_zero]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [h _ (by simp)]
  | i + 1, [], h => by simp [cupContract]
  | i + 1, u :: w, h => by
    simpa using cupContract_congr i w fun z hz => h (u :: z) (by simp [hz])

/-- The value of an insertion at a word depends only on the values at the words two shorter. -/
theorem capInsert_congr {g g' : List ι → M} : ∀ (i : ℕ) (w : List ι),
    (∀ z, z.length + 2 = w.length → g z = g' z) → d.capInsert i g w = d.capInsert i g' w
  | 0, u :: v :: w, h => by simp [h w (by simp)]
  | 0, [], _ => by simp [capInsert]
  | 0, [u], _ => by simp [capInsert]
  | i + 1, [], _ => by simp [capInsert]
  | i + 1, u :: w, h => by
    simpa using capInsert_congr i w fun z hz => h (u :: z) (by simp [← hz])

/-- A braiding at a prefixed word, in terms of the shifted function. -/
theorem siteOp_append : ∀ (x : List ι) (i : ℕ) (g : List ι → M) (w : List ι),
    d.siteOp (x.length + i) g (x ++ w) = d.siteOp i (fun z => g (x ++ z)) w
  | [], i, g, w => by simp
  | u :: x, i, g, w => by
    rw [List.length_cons, show x.length + 1 + i = x.length + i + 1 by omega, List.cons_append,
      siteOp_succ_cons, siteOp_append x i]
    rfl

/-- The braidings `i = p - 1, …, 0`, the last one first. -/
def downChain : ℕ → (List ι → M) →ₗ[k] (List ι → M)
  | 0 => LinearMap.id
  | p + 1 => (downChain p).comp (d.siteOp p)

/-- The braidings `i = 0, …, p - 1`, the first one first. -/
def upChain : ℕ → (List ι → M) →ₗ[k] (List ι → M)
  | 0 => LinearMap.id
  | p + 1 => (d.siteOp p).comp (upChain p)

/-- A Jucys–Murphy element of the braidings is the product of two chains. -/
theorem jucysMurphy_eq (p : ℕ) :
    jucysMurphy (fun i => (d.siteOp i : Module.End k (List ι → M))) p =
      (d.upChain p).comp (d.downChain p) := by
  induction p with
  | zero => rfl
  | succ p ih => simp [jucysMurphy, upChain, downChain, ih, Module.End.mul_eq_comp,
      LinearMap.comp_assoc]

/-- A downward chain, by its first letter. -/
theorem downChain_succ : ∀ (p : ℕ) (g : List ι → M) (u v : ι) (w : List ι),
    d.downChain (p + 1) g (u :: v :: w) =
      ∑ a, ∑ b, d.X a b u v • d.downChain p (fun z => g (a :: z)) (b :: w) := by
  intro p
  induction p with
  | zero => intro g u v w; simp [downChain]
  | succ p ih =>
    intro g u v w
    rw [downChain, LinearMap.comp_apply, ih]
    simp [downChain]

/-- An upward chain, by its first letter. -/
theorem upChain_succ : ∀ (p : ℕ) (g : List ι → M) (u : ι) (w : List ι),
    d.upChain (p + 1) g (u :: w) = d.upChain p (fun z => d.siteOp 0 g (u :: z)) w := by
  intro p
  induction p with
  | zero => intro g u w; simp [upChain]
  | succ p ih =>
    intro g u w
    rw [upChain, LinearMap.comp_apply, siteOp_succ_cons]
    simp only [ih]
    simp [upChain]

end Operators

section Transform

variable {H : Type v} [Ring H] [Algebra k H] {T : Matrix ι ι H}

/-- The transform commutes with the braidings. -/
theorem formValue_siteOp (hX : Intertwines T d.braidWord) :
    ∀ (i : ℕ) (g : List ι → k) (w : List ι), i + 2 ≤ w.length →
      formValue T (d.siteOp i g) w = d.siteOp i (formValue T g) w
  | 0, g, u :: v :: w, _ => by
    have e : ∀ a b, (fun z => d.siteOp 0 g (a :: b :: z)) =
        fun z => ∑ x : ι × ι, d.X x.1 x.2 a b * g (x.1 :: x.2 :: z) := fun a b => by
      funext z; simp [Fintype.sum_prod_type]
    calc formValue T (d.siteOp 0 g) (u :: v :: w)
        = ∑ c, ∑ e, (∑ a, ∑ b, d.X c e a b • (T a u * T b v)) *
            formValue T (fun z => g (c :: e :: z)) w := by
          simp only [formValue, e, formValue_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
            smul_mul_assoc, mul_assoc, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1),
            fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
      _ = d.siteOp 0 (formValue T g) (u :: v :: w) := by
          simp only [siteOp_zero_cons, formValue, ← (d.intertwines_braidWord_iff).1 hX,
            Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_assoc,
            ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1),
            fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  | 0, g, [], h => by simp at h
  | 0, g, [u], h => by simp at h
  | i + 1, g, [], h => by simp at h
  | i + 1, g, u :: w, h => by
    simp only [formValue, siteOp_succ_cons,
      formValue_siteOp hX i _ w (by simpa using h)]
    rw [show (fun z => ∑ j, T j u * formValue T (fun z' => g (j :: z')) z) =
      ∑ j, fun z => T j u * formValue T (fun z' => g (j :: z')) z by funext z; simp, map_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (d.siteOp_map (LinearMap.mulLeft k (T j u)) i _ w).symm

/-- The transform commutes with the contraction with a cup that it intertwines. -/
theorem formValue_cupContract (hC : Intertwines T d.cupWord) :
    ∀ (i : ℕ) (g : List ι → k) (w : List ι), i ≤ w.length →
      formValue T (d.cupContract i g) w = d.cupContract i (formValue T g) w
  | 0, g, w, _ => by
    have e : ∀ a b, ∑ i, ∑ j, d.C i j • (T a i * T b j) = algebraMap k H (d.C a b) := fun a b => by
      have h := congrFun (congrFun ((d.intertwines_cupWord_iff).1 hC) a) b
      simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.map_apply, Matrix.of_apply,
        Matrix.transpose_apply] at h
      rw [← h, Finset.sum_comm]
      simp [Algebra.smul_def, mul_assoc, ← Algebra.commutes]
    have hg : d.cupContract 0 g = fun z => ∑ x : ι × ι, d.C x.1 x.2 * g (x.1 :: x.2 :: z) := by
      funext z; simp [Fintype.sum_prod_type]
    calc formValue T (d.cupContract 0 g) w
        = ∑ a, ∑ b, algebraMap k H (d.C a b) * formValue T (fun z => g (a :: b :: z)) w := by
          rw [hg, formValue_sum, Fintype.sum_prod_type]
          simp [Algebra.smul_def]
      _ = ∑ i, ∑ j, d.C i j • formValue T g (i :: j :: w) := by
          simp only [← e, formValue, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
            smul_mul_assoc, mul_assoc, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1),
            fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
      _ = d.cupContract 0 (formValue T g) w := (d.cupContract_zero _ w).symm
  | i + 1, g, [], h => by simp at h
  | i + 1, g, u :: w, h => by
    simp only [formValue, cupContract_succ_cons,
      formValue_cupContract hC i _ w (by simpa using h)]
    rw [show (fun z => ∑ j, T j u * formValue T (fun z' => g (j :: z')) z) =
      ∑ j, fun z => T j u * formValue T (fun z' => g (j :: z')) z by funext z; simp, map_sum,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ =>
      (d.cupContract_map (LinearMap.mulLeft k (T j u)) i _ w).symm

/-- The transform commutes with the insertion of a cap that it intertwines. -/
theorem formValue_capInsert (hD : Intertwines T d.capWord) :
    ∀ (i : ℕ) (g : List ι → k) (w : List ι), i + 2 ≤ w.length →
      formValue T (d.capInsert i g) w = d.capInsert i (formValue T g) w
  | 0, g, u :: v :: w, _ => by
    have e : ∑ a, ∑ b, d.D a b • (T a u * T b v) = algebraMap k H (d.D u v) := by
      have h := congrFun (congrFun ((d.intertwines_capWord_iff).1 hD) u) v
      simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.map_apply, Matrix.of_apply,
        Matrix.transpose_apply] at h
      rw [← h, Finset.sum_comm]
      simp [Algebra.smul_def, mul_assoc, ← Algebra.commutes]
    have hg : ∀ a b, (fun z => d.capInsert 0 g (a :: b :: z)) = fun z => d.D a b * g z :=
      fun a b => by funext z; simp
    have hs : ∀ c, formValue T (fun z => c * g z) w = c • formValue T g w := fun c => by
      simpa using formValue_sum (T := T) {()} (fun _ => c) (fun _ => g) w
    calc formValue T (d.capInsert 0 g) (u :: v :: w)
        = (∑ a, ∑ b, d.D a b • (T a u * T b v)) * formValue T g w := by
          simp only [formValue, hg, hs, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
            smul_mul_assoc, mul_assoc]
      _ = d.capInsert 0 (formValue T g) (u :: v :: w) := by
          rw [e, ← Algebra.smul_def, capInsert_zero_cons]
  | 0, g, [], h => by simp at h
  | 0, g, [u], h => by simp at h
  | i + 1, g, [], h => by simp at h
  | i + 1, g, u :: w, h => by
    simp only [formValue, capInsert_succ_cons,
      formValue_capInsert hD i _ w (by simpa using h)]
    rw [show (fun z => ∑ j, T j u * formValue T (fun z' => g (j :: z')) z) =
      ∑ j, fun z => T j u * formValue T (fun z' => g (j :: z')) z by funext z; simp, map_sum,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ =>
      (d.capInsert_map (LinearMap.mulLeft k (T j u)) i _ w).symm

/-- The function `g` is fixed by the matrix `T` on the words of length `m`. -/
def IsFixedForm (T : Matrix ι ι H) (m : ℕ) (g : List ι → k) : Prop :=
  ∀ w : List ι, w.length = m → formValue T g w = algebraMap k H (g w)

/-- The braidings keep the fixed functions. -/
theorem IsFixedForm.siteOp (hX : Intertwines T d.braidWord) {m : ℕ} {g : List ι → k}
    (hg : IsFixedForm T m g) {i : ℕ} (hi : i + 2 ≤ m) :
    IsFixedForm T m (d.siteOp i g) := fun w hw => by
  rw [d.formValue_siteOp hX i g w (by omega),
    d.siteOp_congr i w fun z hz => hg z (hz.trans hw)]
  exact d.siteOp_map (Algebra.linearMap k H) i g w

/-- The contractions keep the fixed functions. -/
theorem IsFixedForm.cupContract (hC : Intertwines T d.cupWord) {m : ℕ} {g : List ι → k}
    (hg : IsFixedForm T (m + 2) g) {i : ℕ} (hi : i ≤ m) :
    IsFixedForm T m (d.cupContract i g) := fun w hw => by
  rw [d.formValue_cupContract hC i g w (by omega),
    d.cupContract_congr i w fun z hz => hg z (by omega)]
  exact d.cupContract_map (Algebra.linearMap k H) i g w

/-- The insertions keep the fixed functions. -/
theorem IsFixedForm.capInsert (hD : Intertwines T d.capWord) {m : ℕ} {g : List ι → k}
    (hg : IsFixedForm T m g) {i : ℕ} (hi : i ≤ m) :
    IsFixedForm T (m + 2) (d.capInsert i g) := fun w hw => by
  rw [d.formValue_capInsert hD i g w (by omega), ← Algebra.linearMap_apply,
    ← d.capInsert_map (Algebra.linearMap k H) i g w]
  exact d.capInsert_congr i w fun z hz => hg z (by omega)

end Transform

/-- A function on which all braidings are `-q⁻¹` kills the relations. -/
theorem killsRelations_of_forall {m : ℕ} {g : List ι → k}
    (h : ∀ i w, i + 2 ≤ m → w.length = m → d.siteOp i g w = -d.q⁻¹ * g w) :
    d.KillsRelations m g := by
  intro x y hxy u v
  have e := h x.length (x ++ u :: v :: y) (by omega) (by simp; omega)
  rw [show x.length = x.length + 0 from rfl, d.siteOp_append, siteOp_zero_cons] at e
  simp only [relCoeff, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [smul_eq_mul] at e
  rw [e]
  ring

end BMW.Datum

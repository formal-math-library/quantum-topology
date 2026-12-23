/-
The integrals of Chern characters of the Hodge bundle and their recursion.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.AnyInsertion
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.StringEquation
import Canon.Lemmas.FurtherTheory.DeligneMumford.StringDilaton
import Canon.Lemmas.GromovWitten.Mumford.Class
import Canon.Lemmas.GromovWitten.Mumford.EvenRing
import Canon.Lemmas.GromovWitten.Mumford.SplitSum
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Shift
import Canon.Lemmas.TopologicalRecursion.Local.LoopSum

/-!
# Mumford's recursion for integrals over the moduli spaces

Let `y j` be even classes on the moduli spaces of curves that are pulled back like the Chern
characters of the Hodge bundle.  Where `y p` is a multiple of Mumford's class `T_{2p+1}`, the
integral of a product of such classes and of cotangent line classes is found by the projection
formula from integrals with fewer of them.  This is the recursion by which `hodgeCharNumber` is
defined.

## Main definitions

* `GromovWitten.IsHodgeCharacter M y`: the laws of the Chern characters.
* `GromovWitten.insertedIntegral M y g c k`: the integral of the `y j`, `j ∈ c`, and of the
  `ψ_i^{k i}`.

## Main results

* `GromovWitten.integral_mumfordClass_mul_insertedClass`: one of Mumford's classes inserted.
* `GromovWitten.insertedIntegral_eq`: the integrals are the numbers `hodgeCharNumber`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset Function

noncomputable section

namespace GromovWitten

variable (M : ModuliIntersectionData.{1})

/-- The cotangent line class as an even class. -/
def evenPsi {g n : ℕ} (i : Fin n) : evenRing (M.space g n) :=
  ⟨M.psiClass i, isEvenClass_of_isPureDegree even_two ⟨_, rfl⟩⟩

/-- The class of `evenPsi`. -/
theorem coe_evenPsi {g n : ℕ} (i : Fin n) :
    ((evenPsi M i : evenRing (M.space g n)) : ComplexCohomology (M.space g n)) = M.psiClass i :=
  rfl

/-- The product of powers of the cotangent line classes. -/
theorem coe_prod_evenPsi_pow {g n : ℕ} (k : Fin n → ℕ) :
    ((∏ i, evenPsi M i ^ k i : evenRing (M.space g n)) : ComplexCohomology (M.space g n)) =
      psiProduct M k := by
  rw [← List.prod_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
  rfl

/-- Even classes on the moduli spaces **behave like a Chern character of the Hodge bundle**: they
are pulled back to the sum at a separating node and to themselves by the other maps. -/
structure IsHodgeCharacter (y : ∀ g n, evenRing (M.space g n)) : Prop where
  /-- Forgetting a point. -/
  forget : ∀ g n (h : 2 < 2 * g + n), evenPullback (M.forget h) (y g n) = y g (n + 1)
  /-- A separating node. -/
  labelGlue : ∀ g n g₁ n₁ g₂ n₂ (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
      evenPullback (StableMappingClass.Recon.labelGlue M hg e) (y g n) =
        evenFst (y g₁ (n₁ + 1)) + evenSnd (y g₂ (n₂ + 1))
  /-- A non-separating node. -/
  glueNonsep : ∀ g n g' (h : g' + 1 = g), 2 < 2 * g' + (n + 2) →
    evenPullback (M.glueNonsep (n := n) h).hom (y g n) = y g' (n + 2)

variable (y : ℕ → ∀ g n, evenRing (M.space g n))

/-- The product of the classes `y j` over the insertions `j` and of powers of the cotangent line
classes. -/
def insertedClass (g : ℕ) (c : Multiset ℕ) {n : ℕ} (k : Fin n → ℕ) : evenRing (M.space g n) :=
  (∏ i, evenPsi M i ^ k i) * (c.map fun j => y j g n).prod

/-- The integral of such a product. -/
def insertedIntegral (g : ℕ) (c : Multiset ℕ) {n : ℕ} (k : Fin n → ℕ) : ℂ :=
  M.integral g n (insertedClass M y g c k)

variable {M y} {g n : ℕ}

/-- The class with a factor `ψ_i^l` more. -/
theorem evenPsi_pow_mul_insertedClass (c : Multiset ℕ) (k : Fin n → ℕ) (i : Fin n) (l : ℕ) :
    evenPsi M i ^ l * insertedClass M y g c k =
      insertedClass M y g c (update k i (k i + l)) := by
  rw [insertedClass, insertedClass, ← mul_assoc, ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ _ (mem_univ i), ← mul_assoc, ← pow_add, update_self, add_comm l]
  congr 2
  refine prod_congr rfl fun a ha => ?_
  rw [update_of_ne (ne_of_mem_erase ha)]

/-- The heights of the points with one of them changed. -/
theorem map_update_eq (k : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    univ.val.map (update k i x) = x ::ₘ (univ.val.map k).erase (k i) := by
  rw [← insert_erase (mem_univ i), insert_val_of_notMem (notMem_erase i univ), Multiset.map_cons,
    Multiset.map_cons, Multiset.erase_cons_head, update_self]
  exact congrArg _ (Multiset.map_congr rfl fun a ha =>
    update_of_ne (ne_of_mem_erase (mem_def.2 ha)) _ _)

/-- The heights of the points with one more. -/
theorem map_snoc_eq (k : Fin n → ℕ) (x : ℕ) :
    univ.val.map (Fin.snoc k x : Fin (n + 1) → ℕ) = x ::ₘ univ.val.map k := by
  rw [Fin.univ_castSuccEmb, cons_val, Multiset.map_cons, Fin.snoc_last, map_val, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => Fin.snoc_castSucc _ _ _)

/-- A pullback of a product of classes `y j`. -/
theorem evenPullback_prod_map {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (c : Multiset ℕ) (z : ℕ → evenRing Y) :
    evenPullback f (c.map z).prod = (c.map fun j => evenPullback f (z j)).prod := by
  rw [map_multiset_prod, Multiset.map_map]
  rfl

/-- A product of powers with two more factors. -/
theorem mul_prod_pow_snoc {X : Type 1} [TopologicalSpace X] (ψ : Fin (n + 2) → evenRing X)
    (k : Fin n → ℕ) (a b : ℕ) (z : evenRing X) :
    ψ (Fin.last n).castSucc ^ a * ψ (Fin.last (n + 1)) ^ b *
      ((∏ i : Fin n, ψ i.castSucc.castSucc ^ k i) * z) =
        (∏ i, ψ i ^ (Fin.snoc (Fin.snoc k a : Fin (n + 1) → ℕ) b : Fin (n + 2) → ℕ) i) * z := by
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← mul_assoc]
  exact congrArg (· * z) (by rw [mul_comm, mul_assoc])

variable (hM : M.IsDeligneMumford) (hy : ∀ j, IsHodgeCharacter M (y j))
include hM hy

/-- The class `κ_j` inserted: one more point with exponent `j + 1`. -/
theorem integral_kappaClass_mul_insertedClass (h : 2 < 2 * g + n) (c : Multiset ℕ) (k : Fin n → ℕ)
    (j : ℕ) : M.integral g n (kappaClass M j g n * insertedClass M y g c k) =
      insertedIntegral M y g c (Fin.snoc k (j + 1) : Fin (n + 1) → ℕ) := by
  have := FurtherTheory.isPushforward_psiProduct_snoc_succ hM h k j
    ((c.map fun j => y j g n).prod : evenRing (M.space g n))
  rw [insertedIntegral, insertedClass, insertedClass, MulMemClass.coe_mul, MulMemClass.coe_mul,
    coe_prod_evenPsi_pow, coe_prod_evenPsi_pow, ← mul_assoc, this, ← coe_evenPullback,
    evenPullback_prod_map]
  simp only [(hy _).forget]

/-- A separating node with powers of the classes at its branches. -/
theorem integral_labelPush_mul_insertedClass {g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (c : Multiset ℕ) (k : Fin n → ℕ) (a b : ℕ) :
    M.integral g n (labelPush M hg e
        (pullFst (M.psiClass (Fin.last n₁)) ^ a * pullSnd (M.psiClass (Fin.last n₂)) ^ b) *
          insertedClass M y g c k) =
      (c.antidiagonal.map fun u =>
        insertedIntegral M y g₁ u.1 (Fin.snoc (fun i => k (e (.inl i))) a : Fin (n₁ + 1) → ℕ) *
          insertedIntegral M y g₂ u.2
            (Fin.snoc (fun i => k (e (.inr i))) b : Fin (n₂ + 1) → ℕ)).sum := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have hl : ∀ i, evenPullback (labelGlue M hg e) (evenPsi M (e (.inl i))) =
      evenFst (evenPsi M i.castSucc) := fun i =>
    Subtype.ext (C.pullback_labelGlue_psiClass_inl hg e h₁ h₂ i)
  have hr : ∀ i, evenPullback (labelGlue M hg e) (evenPsi M (e (.inr i))) =
      evenSnd (evenPsi M i.castSucc) := fun i =>
    Subtype.ext (C.pullback_labelGlue_psiClass_inr hg e h₁ h₂ i)
  have key : evenFst (evenPsi M (Fin.last n₁)) ^ a *
      evenSnd (evenPsi M (Fin.last n₂)) ^ b *
        evenPullback (labelGlue M hg e) (insertedClass M y g c k) =
      (c.antidiagonal.map fun u =>
        evenFst (insertedClass M y g₁ u.1
          (Fin.snoc (fun i => k (e (.inl i))) a : Fin (n₁ + 1) → ℕ)) *
        evenSnd (insertedClass M y g₂ u.2
          (Fin.snoc (fun i => k (e (.inr i))) b : Fin (n₂ + 1) → ℕ))).sum := by
    rw [insertedClass, map_mul, map_prod, evenPullback_prod_map, ← e.prod_comp,
      Fintype.prod_sum_type]
    simp only [map_pow, hl, hr, (hy _).labelGlue g n g₁ n₁ g₂ n₂ hg e h₁ h₂, Multiset.prod_map_add,
      insertedClass, map_mul, map_prod, evenPullback_prod_map, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun u _ => ?_)
    ring
  rw [C.isPushforward_labelPush hg e h₁ h₂]
  refine (congrArg ((pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1)).comp (evenRing _).val.toLinearMap)
    key).trans ?_
  rw [map_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun u _ => ?_)
  rw [comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
    MulMemClass.coe_mul, coe_evenPullback, coe_evenPullback]
  exact pairIntegral_cross hM _ _ _ _ _ _

omit hy in
/-- The pullback of a cotangent line class to a non-separating node. -/
theorem evenPullback_glueNonsep_evenPsi {g' : ℕ} (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2))
    (i : Fin n) : evenPullback (M.glueNonsep (n := n) h).hom (evenPsi M i) =
      evenPsi M (n := n + 2) i.castSucc.castSucc :=
  Subtype.ext ((gluingCalculus_of_isDeligneMumford hM).glueNonsep g g' n h hs i)

/-- The pullback of the product to a non-separating node. -/
theorem evenPullback_glueNonsep_insertedClass {g' : ℕ} (h : g' + 1 = g)
    (hs : 2 < 2 * g' + (n + 2)) (c : Multiset ℕ) (k : Fin n → ℕ) :
    evenPullback (M.glueNonsep (n := n) h).hom (insertedClass M y g c k) =
      (∏ i : Fin n, evenPsi M (n := n + 2) i.castSucc.castSucc ^ k i) *
        (c.map fun j => y j g' (n + 2)).prod := by
  rw [insertedClass, map_mul, map_prod, evenPullback_prod_map]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => by
      rw [map_pow, evenPullback_glueNonsep_evenPsi hM h hs])
    (congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => (hy j).glueNonsep g n g' h hs))

/-- The same with powers of the classes at the branches. -/
theorem mul_evenPullback_glueNonsep_insertedClass {g' : ℕ} (h : g' + 1 = g)
    (hs : 2 < 2 * g' + (n + 2)) (c : Multiset ℕ) (k : Fin n → ℕ) (a b : ℕ) :
    evenPsi M (n := n + 2) (Fin.last n).castSucc ^ a *
      evenPsi M (n := n + 2) (Fin.last (n + 1)) ^ b *
      evenPullback (M.glueNonsep (n := n) h).hom (insertedClass M y g c k) =
      insertedClass M y g' (n := n + 2) c (Fin.snoc (Fin.snoc k a : Fin (n + 1) → ℕ) b) := by
  rw [evenPullback_glueNonsep_insertedClass hM hy h hs]
  exact mul_prod_pow_snoc (evenPsi M) k a b _

/-- A non-separating node with powers of the classes at its branches. -/
theorem integral_loopPush_mul_insertedClass {g' : ℕ} (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2))
    (c : Multiset ℕ) (k : Fin n → ℕ) (a b : ℕ) :
    M.integral g n (loopPush M (n := n) h
        (M.psiClass (Fin.last n).castSucc ^ a * M.psiClass (Fin.last (n + 1)) ^ b) *
          insertedClass M y g c k) =
      insertedIntegral M y g' c
        (Fin.snoc (Fin.snoc k a : Fin (n + 1) → ℕ) b : Fin (n + 2) → ℕ) := by
  refine Eq.trans ?_ (rfl : insertedIntegral M y g' (n := n + 2) c
    (Fin.snoc (Fin.snoc k a : Fin (n + 1) → ℕ) b) = _)
  rw [(gluingCalculus_of_isDeligneMumford hM).isPushforward_loopPush h hs, insertedIntegral,
    ← mul_evenPullback_glueNonsep_insertedClass hM hy h hs, coe_mul_evenRing, coe_mul_evenRing,
    coe_pow_evenRing, coe_pow_evenRing, coe_evenPullback, coe_evenPsi, coe_evenPsi]

omit hM hy in
/-- The sum over the powers of the classes at the branches, with its signs as scalars. -/
theorem branchSum_eq_sum_smul {A : Type*} [Ring A] [Algebra ℂ A] (p : ℕ) (x z : A) :
    branchSum (2 * p + 1) x z =
      ∑ a ∈ range (2 * p + 1), (-1 : ℂ) ^ a • (x ^ a * z ^ (2 * p - a)) := by
  refine sum_congr rfl fun a _ => ?_
  rw [← neg_one_smul ℂ x, smul_pow, smul_mul_assoc, Nat.add_sub_cancel]

omit hM hy in
/-- A sum over the genus of a curve with one handle less. -/
theorem sum_genus_eq {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ x : {g' : Fin g // (g' : ℕ) + 1 = g}, f (x.1 : ℕ) = if 0 < g then f (g - 1) else 0 := by
  obtain _ | m := g
  · rw [univ_eq_empty_iff.2 ⟨fun x => x.1.elim0⟩, sum_empty, if_neg (lt_irrefl 0)]
  · rw [if_pos m.succ_pos]
    exact Fintype.sum_eq_single (⟨Fin.last m, rfl⟩ : {g' : Fin (m + 1) // (g' : ℕ) + 1 = m + 1})
      fun x hx => (hx (Subtype.ext (Fin.ext (Nat.succ_injective x.2)))).elim

/-- **Mumford's class inserted.** -/
theorem integral_mumfordClass_mul_insertedClass {b : ℕ → ℂ}
    {Ψ : ℕ → Multiset ℕ → Multiset ℕ → ℂ} (h : 2 < 2 * g + n) (p : ℕ) (c : Multiset ℕ)
    (k : Fin n → ℕ) (h0 : ∀ g c d, ¬2 < 2 * g + Multiset.card d → Ψ g c d = 0)
    (hΨ : ∀ e ≤ c, ∀ g n, 1 ≤ n → 2 < 2 * g + n → ∀ k : Fin n → ℕ,
      insertedIntegral M y g e k = Ψ g e (univ.val.map k)) :
    b p * M.integral g n (mumfordClass M (2 * p + 1) g n * insertedClass M y g c k) =
      TopologicalRecursion.Local.insertNumber b Ψ g p c (univ.val.map k) := by
  have hκ : M.integral g n (kappaClass M (2 * p + 1) g n * insertedClass M y g c k) =
      Ψ g c ((2 * p + 2) ::ₘ univ.val.map k) := by
    rw [integral_kappaClass_mul_insertedClass hM hy h, hΨ c le_rfl g (n + 1) (by omega) (by omega),
      map_snoc_eq]
  have hψ : M.integral g n ((∑ i : Fin n, M.psiClass (g := g) i ^ (2 * p + 1)) *
        insertedClass M y g c k) =
      ((univ.val.map k).map fun j =>
        Ψ g c ((j + (2 * p + 1)) ::ₘ (univ.val.map k).erase j)).sum := by
    rw [sum_mul, map_sum, Multiset.map_map, Finset.sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
    have := congrArg (fun x : evenRing (M.space g n) => M.integral g n x)
      (evenPsi_pow_mul_insertedClass (y := y) c k i (2 * p + 1))
    refine this.trans ?_
    rw [comp_apply, ← map_update_eq, ← hΨ c le_rfl g n (by have := i.2; omega) h]
    rfl
  have hs : ∀ s : Split g n, M.integral g n (splitPush M s
      (sepBranchSum M (2 * p + 1) s.genusFst s.legs.card s.genusSnd s.legsᶜ.card) *
        insertedClass M y g c k) = ∑ a ∈ range (2 * p + 1), (-1 : ℂ) ^ a *
          (c.antidiagonal.map fun u => Ψ s.genusFst u.1 (a ::ₘ s.legs.val.map k) *
            Ψ s.genusSnd u.2 ((2 * p - a) ::ₘ s.legsᶜ.val.map k)).sum := by
    intro s
    rw [sepBranchSum, branchSum_eq_sum_smul, map_sum, sum_mul, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, splitPush_eq_labelPush,
      integral_labelPush_mul_insertedClass hM hy s.genus_eq _ s.stable_fst s.stable_snd]
    refine congrArg _ (congrArg Multiset.sum (Multiset.map_congr rfl fun u hu => ?_))
    have hu' := Multiset.mem_antidiagonal.1 hu
    rw [hΨ _ (hu' ▸ Multiset.le_add_right _ _) _ _ (by omega) s.stable_fst,
      hΨ _ (hu' ▸ Multiset.le_add_left _ _) _ _ (by omega) s.stable_snd, map_snoc_eq, map_snoc_eq]
    exact congrArg₂ (fun q r => Ψ s.genusFst u.1 (a ::ₘ q) * Ψ s.genusSnd u.2 ((2 * p - a) ::ₘ r))
      (TopologicalRecursion.Local.labels_comp_orderEmbOfFin k s.legs)
      (TopologicalRecursion.Local.labels_comp_orderEmbOfFin k s.legsᶜ)
  have hl : ∀ x : {g' : Fin g // (g' : ℕ) + 1 = g}, M.integral g n (loopPush M (n := n) x.2
      (loopBranchSum M (2 * p + 1) x.1 n) * insertedClass M y g c k) =
        ∑ a ∈ range (2 * p + 1), (-1 : ℂ) ^ a *
          Ψ x.1 c (a ::ₘ (2 * p - a) ::ₘ univ.val.map k) := by
    intro x
    have hx := x.2
    rw [loopBranchSum, branchSum_eq_sum_smul, map_sum, sum_mul, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul,
      integral_loopPush_mul_insertedClass hM hy x.2 (by omega),
      hΨ c le_rfl _ _ (by omega) (by omega), map_snoc_eq, map_snoc_eq, Multiset.cons_swap]
  rw [mumfordClass, add_mul, sub_mul, map_add, map_sub, hκ, hψ, mumfordNode, boundaryPush,
    smul_mul_assoc, map_smul, add_mul, sum_mul, sum_mul, map_add, map_sum, map_sum,
    sum_congr rfl fun s _ => hs s, sum_congr rfl fun x _ => hl x, sum_comm, sum_comm (s := univ),
    ← sum_add_distrib, smul_eq_mul]
  refine congrArg (b p * ·) (congrArg₂ (· + ·) rfl (congrArg _ (sum_congr rfl fun a _ => ?_)))
  rw [← mul_sum, ← mul_sum, ← mul_add, add_comm]
  refine congrArg _ (congrArg₂ (· + ·)
    (sum_genus_eq fun g' => Ψ g' c (a ::ₘ (2 * p - a) ::ₘ univ.val.map k)) ?_)
  · rw [sum_split_eq k fun g₁ g₂ q r => (c.antidiagonal.map fun u =>
      Ψ g₁ u.1 (a ::ₘ q) * Ψ g₂ u.2 ((2 * p - a) ::ₘ r)).sum]
    · exact sum_congr rfl fun g' _ => Multiset.sum_map_sum_map _ _
    · intro g₁ g₂ q r hqr
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hx
      by_cases h1 : 2 < 2 * g₁ + (q.card + 1)
      · rw [h0 g₂ _ _ fun h2 => hqr ⟨h1, by rwa [Multiset.card_cons] at h2⟩, mul_zero]
      · rw [h0 g₁ _ _ fun h2 => h1 (by rwa [Multiset.card_cons] at h2), zero_mul]

/-- **The dilaton equation** with classes inserted. -/
theorem insertedIntegral_snoc_one (h : 2 < 2 * g + n) (c : Multiset ℕ) (k : Fin n → ℕ) :
    insertedIntegral M y g c (Fin.snoc k 1 : Fin (n + 1) → ℕ) =
      (2 * (g : ℂ) - 2 + n) * insertedIntegral M y g c k := by
  rw [← integral_kappaClass_mul_insertedClass hM hy h c k 0,
    kappaClass_zero_eq hM (psiGluingFacts_of_isDeligneMumford hM)
      (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM) h,
    smul_one_mul, map_smul, smul_eq_mul]
  rfl

variable (hψ : ∀ g n, 1 ≤ n → 2 < 2 * g + n → ∀ k : Fin n → ℕ,
    M.integral g n (psiProduct M k) = psiNumber g (univ.val.map k))
include hψ

/-- The integrals with classes inserted over the curves with marked points. -/
theorem insertedIntegral_eq_of_pos (c : Multiset ℕ)
    (hT : ∀ j ∈ c, ∀ g n, 1 ≤ n → 2 < 2 * g + n → (y j g n : ComplexCohomology (M.space g n)) =
      bernoulliFactor j • mumfordClass M (2 * j + 1) g n) : ∀ g n, 1 ≤ n → 2 < 2 * g + n →
    ∀ k : Fin n → ℕ, insertedIntegral M y g c k = chNumber g c (univ.val.map k) := by
  induction c using Multiset.strongInductionOn with
  | _ c ih =>
  intro g n hn h k
  rcases c.empty_or_exists_mem with rfl | ⟨p, hp⟩
  · rw [insertedIntegral, insertedClass, Multiset.map_zero, Multiset.prod_zero, mul_one,
      coe_prod_evenPsi_pow, hψ g n hn h, chNumber, hodgeCharNumber_zero]
  obtain ⟨c, rfl⟩ := Multiset.exists_cons_of_mem hp
  have := integral_mumfordClass_mul_insertedClass (b := bernoulliFactor) (Ψ := chNumber) hM hy h p
    c k (fun g c d hd => by
      rw [chNumber, hodgeCharNumber_eq_zero_of_unstable g c d hd, Rat.cast_zero])
    fun e he => ih e (lt_of_le_of_lt he (Multiset.lt_cons_self c p)) fun j hj =>
      hT j (Multiset.mem_cons_of_mem (Multiset.mem_of_le he hj))
  rw [chNumber, hodgeCharNumber_cons_eq, ← insertNumber_chNumber, ← this, ← smul_eq_mul,
    ← map_smul, ← smul_mul_assoc, ← hT p hp g n hn h, insertedIntegral, insertedClass,
    insertedClass, Multiset.map_cons, Multiset.prod_cons, mul_left_comm, MulMemClass.coe_mul]

/-- **The integrals of Chern characters of the Hodge bundle** against cotangent line classes are the
numbers of Mumford's recursion, as soon as the integrals of the cotangent line classes are those of
Witten and Kontsevich and the characters are multiples of Mumford's classes. -/
theorem insertedIntegral_eq (h : 2 < 2 * g + n) (c : Multiset ℕ)
    (hT : ∀ j ∈ c, ∀ g n, 1 ≤ n → 2 < 2 * g + n → (y j g n : ComplexCohomology (M.space g n)) =
      bernoulliFactor j • mumfordClass M (2 * j + 1) g n) (k : Fin n → ℕ) :
    insertedIntegral M y g c k = hodgeCharNumber g c (univ.val.map k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := insertedIntegral_snoc_one hM hy h c k
    rw [insertedIntegral_eq_of_pos hM hy hψ c hT g 1 le_rfl (by omega), map_snoc_eq, chNumber,
      hodgeCharNumber_one_cons, dilatonDefect, if_neg (by omega), add_zero] at h1
    have hg : (2 * (g : ℂ) - 2 + (0 : ℕ)) ≠ 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ g by omega)
      rw [show (2 * ((2 + m : ℕ) : ℂ) - 2 + (0 : ℕ)) = ((2 * m + 2 : ℕ) : ℂ) by push_cast; ring]
      exact Nat.cast_ne_zero.2 (by omega)
    refine (mul_left_cancel₀ hg ?_).symm
    rw [← h1]
    push_cast
    simp
  · exact insertedIntegral_eq_of_pos hM hy hψ c hT g n hn h k

end GromovWitten

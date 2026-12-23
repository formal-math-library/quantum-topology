/-
The cup product of a cocycle modulo 2 with its translate under a free involution.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.Support
import Mathlib.Tactic.ReduceModChar

/-!
# Free involutions and cup products modulo 2

Let `f` be an involution without fixed points of a space `X` and `a` a cocycle of degree 2 modulo 2.
The cup product `a ∪ f^* a` is the pull-back of a class of the orbit space, so it vanishes on the
chains of degree 4 that are pulled back from the orbit space.  This is the reason why a class of
degree 2 of a 4-manifold meets its translate under a free involution in an even number of points.

On cochains the product is the sum of a coboundary and of a cochain with its translate.  The
coboundary is made of the cup-one product of `a` and `f^* a`, and of a set that contains one
point of every orbit.

## Main results

* `Supplements.linearCombination_cup_involution`
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

namespace Supplements

/-- A set that contains exactly one point of every orbit of a free involution, as a function with
values modulo 2. -/
theorem exists_indicator {α : Type*} {f : α → α} (hf : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    ∃ s : α → ZMod 2, ∀ x, s (f x) = 1 + s x := by
  classical
  refine ⟨fun x => if WellOrderingRel x (f x) then 1 else 0, fun x => ?_⟩
  beta_reduce
  rw [hf]
  rcases trichotomous_of WellOrderingRel x (f x) with h | h | h
  · rw [if_pos h, if_neg (asymm_of WellOrderingRel h)]
    rfl
  · exact absurd h.symm (hne x)
  · rw [if_pos h, if_neg (asymm_of WellOrderingRel h), add_zero]

/-- The identity behind the cup product with the translate: `a` and `b` are cocycles on a 4-simplex
and `s` is a function on its vertices. -/
private theorem cup_identity {s0 s1 s2 a012 a013 a014 a023 a024 a034 a123 a124 a134 a234
    b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : ZMod 2}
    (ha1 : a123 = a023 + a013 + a012) (ha2 : a124 = a024 + a014 + a012)
    (ha3 : a134 = a034 + a014 + a013) (ha4 : a234 = a034 + a024 + a023)
    (hb1 : b123 = b023 + b013 + b012) (hb2 : b124 = b024 + b014 + b012)
    (hb3 : b134 = b034 + b014 + b013) (hb4 : b234 = b034 + b024 + b023) :
    a012 * b234 =
      (s1 * (a124 * b234 + a134 * b123) + s1 * (s1 + s2) * (a234 * b234)) +
      (s0 * (a024 * b234 + a034 * b023) + s0 * (s0 + s2) * (a234 * b234)) +
      (s0 * (a014 * b134 + a034 * b013) + s0 * (s0 + s1) * (a134 * b134)) +
      (s0 * (a014 * b124 + a024 * b012) + s0 * (s0 + s1) * (a124 * b124)) +
      (s0 * (a013 * b123 + a023 * b012) + s0 * (s0 + s1) * (a123 * b123)) +
      (s0 * (b012 * a234) + (s0 + s1) * s0 * (b124 * a234 + b134 * a123) +
        s0 * ((s0 + s1) * (s1 + s2) * (a234 * b234))) +
      ((1 + s0) * (a012 * b234) + (s0 + s1) * (1 + s0) * (a124 * b234 + a134 * b123) +
        (1 + s0) * ((s0 + s1) * (s1 + s2) * (b234 * a234))) := by
  subst ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
  have hs : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases hs s0 with rfl | rfl <;> rcases hs s1 with rfl | rfl <;> rcases hs s2 with rfl | rfl <;>
    ring_nf <;> reduce_mod_char

/-- The identity on the faces of a 4-simplex of a simplicial set. -/
private theorem cup_eq {S : SSet.{0}} {a b : S _⦋2⦌ → ZMod 2}
    (ha : ∀ ρ : S _⦋3⦌, a (S.δ 0 ρ) = a (S.δ 1 ρ) + a (S.δ 2 ρ) + a (S.δ 3 ρ))
    (hb : ∀ ρ : S _⦋3⦌, b (S.δ 0 ρ) = b (S.δ 1 ρ) + b (S.δ 2 ρ) + b (S.δ 3 ρ))
    (c : S _⦋3⦌ → ZMod 2)
    (hc : ∀ ρ, c ρ = a (S.δ 2 ρ) * b (S.δ 0 ρ) + a (S.δ 1 ρ) * b (S.δ 3 ρ))
    (p : S _⦋2⦌ → ZMod 2) (hp : ∀ t, p t = a t * b t) (s0 s1 s2 : ZMod 2) (σ : S _⦋4⦌) :
    a (S.map (frontFace 2 4).op σ) * b (S.map (backFace 2 4).op σ) =
      (s1 * c (S.δ 0 σ) + s1 * (s1 + s2) * p (S.δ 0 (S.δ 0 σ))) +
      (s0 * c (S.δ 1 σ) + s0 * (s0 + s2) * p (S.δ 0 (S.δ 1 σ))) +
      (s0 * c (S.δ 2 σ) + s0 * (s0 + s1) * p (S.δ 0 (S.δ 2 σ))) +
      (s0 * c (S.δ 3 σ) + s0 * (s0 + s1) * p (S.δ 0 (S.δ 3 σ))) +
      (s0 * c (S.δ 4 σ) + s0 * (s0 + s1) * p (S.δ 0 (S.δ 4 σ))) +
      (s0 * (b (S.δ 3 (S.δ 4 σ)) * a (S.δ 0 (S.δ 1 σ))) + (s0 + s1) * s0 *
        (b (S.δ 0 (S.δ 3 σ)) * a (S.δ 0 (S.δ 1 σ)) + b (S.δ 0 (S.δ 2 σ)) * a (S.δ 0 (S.δ 4 σ))) +
        s0 * ((s0 + s1) * (s1 + s2) * (a (S.δ 0 (S.δ 1 σ)) * b (S.δ 0 (S.δ 1 σ))))) +
      ((1 + s0) * (a (S.δ 3 (S.δ 4 σ)) * b (S.δ 0 (S.δ 1 σ))) + (s0 + s1) * (1 + s0) *
        (a (S.δ 0 (S.δ 3 σ)) * b (S.δ 0 (S.δ 1 σ)) + a (S.δ 0 (S.δ 2 σ)) * b (S.δ 0 (S.δ 4 σ))) +
        (1 + s0) * ((s0 + s1) * (s1 + s2) * (b (S.δ 0 (S.δ 1 σ)) * a (S.δ 0 (S.δ 1 σ))))) := by
  have e (i j : Fin 4) (h : i ≤ j) : S.δ j (S.δ i.castSucc σ) = S.δ i (S.δ j.succ σ) :=
    (SSet.δ_comp_δ_apply h σ).symm
  have hm {f : ⦋2⦌ ⟶ ⦋4⦌} (i : Fin 4) (j : Fin 5)
      (h : f = SimplexCategory.δ i ≫ SimplexCategory.δ j) : S.map f.op σ = S.δ i (S.δ j σ) := by
    rw [h, op_comp, S.map_comp]
    rfl
  have hF : S.map (frontFace 2 4).op σ = S.δ 3 (S.δ 4 σ) := hm 3 4 (by decide)
  have hB : S.map (backFace 2 4).op σ = S.δ 0 (S.δ 1 σ) := hm 0 1 (by decide)
  have e00 : S.δ 0 (S.δ 0 σ) = S.δ 0 (S.δ 1 σ) := e 0 0 le_rfl
  have e10 : S.δ 1 (S.δ 0 σ) = S.δ 0 (S.δ 2 σ) := e 0 1 (by decide)
  have e20 : S.δ 2 (S.δ 0 σ) = S.δ 0 (S.δ 3 σ) := e 0 2 (by decide)
  have e30 : S.δ 3 (S.δ 0 σ) = S.δ 0 (S.δ 4 σ) := e 0 3 (by decide)
  have e11 : S.δ 1 (S.δ 1 σ) = S.δ 1 (S.δ 2 σ) := e 1 1 le_rfl
  have e21 : S.δ 2 (S.δ 1 σ) = S.δ 1 (S.δ 3 σ) := e 1 2 (by decide)
  have e31 : S.δ 3 (S.δ 1 σ) = S.δ 1 (S.δ 4 σ) := e 1 3 (by decide)
  have e22 : S.δ 2 (S.δ 2 σ) = S.δ 2 (S.δ 3 σ) := e 2 2 le_rfl
  have e32 : S.δ 3 (S.δ 2 σ) = S.δ 2 (S.δ 4 σ) := e 2 3 (by decide)
  have e33 : S.δ 3 (S.δ 3 σ) = S.δ 3 (S.δ 4 σ) := e 3 3 le_rfl
  have ha1 := ha (S.δ 1 σ)
  have ha2 := ha (S.δ 2 σ)
  have ha3 := ha (S.δ 3 σ)
  have hb1 := hb (S.δ 1 σ)
  have hb2 := hb (S.δ 2 σ)
  have hb3 := hb (S.δ 3 σ)
  simp only [hc, hp, e00, e10, e20, e30, e11, e21, e31, e22, e32, e33] at ha1 ha2 ha3 hb1 hb2 hb3 ⊢
  rw [hF, hB]
  exact cup_identity (ha (S.δ 4 σ)) ha3 ha2 ha1 (hb (S.δ 4 σ)) hb3 hb2 hb1

variable {X : Type} [TopologicalSpace X]

/-- The value of a cocycle modulo 2 on the face opposite to the first vertex. -/
private theorem cocycle_apply {a : singularCochain X (ZMod 2) 2}
    (ha : singularCoboundary (ZMod 2) X (ZMod 2) 2 a = 0)
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) :
    a ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ρ) =
      a ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ρ) + a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ρ) +
        a ((TopCat.toSSet.obj (TopCat.of X)).δ 3 ρ) := by
  have h := congrFun ha ρ
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_four] at h
  have h2 : ∀ x y z w : ZMod 2, ((-1) ^ 0 : ℤ) • x + ((-1) ^ 1 : ℤ) • y + ((-1) ^ 2 : ℤ) • z +
      ((-1) ^ 3 : ℤ) • w = 0 → x = y + z + w := by decide
  exact h2 _ _ _ _ h

/-- **Free involutions.**  The cup product of a cocycle modulo 2 with its translate under a free
involution vanishes on the chains of degree 4 that the involution preserves and whose boundary
misses the support of the cocycle. -/
theorem linearCombination_cup_involution {f : C(X, X)} (hf : ∀ x, f (f x) = x)
    (hne : ∀ x, f x ≠ x) {K : Set X} {a : singularCochain X (ZMod 2) 2}
    (ha : singularCoboundary (ZMod 2) X (ZMod 2) 2 a = 0) (haK : IsVanishingOn a Kᶜ)
    {ν : singularChain X 4} (hν : singularChainPush 4 f ν = ν)
    (hνK : singularChainBoundary X 4 ν ∈ singularChainsIn X Kᶜ 3) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 a
      (singularCochainMap (ZMod 2) (ZMod 2) 2 f a)) ν = 0 := by
  obtain ⟨s, hs⟩ := exists_indicator hf hne
  let b : singularCochain X (ZMod 2) 2 := singularCochainMap (ZMod 2) (ZMod 2) 2 f a
  let v {n : ℕ} (i : Fin (n + 1)) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : ZMod 2 :=
    s (SingularSimplex.toMap σ (stdSimplex.vertex i))
  let d {n : ℕ} (i : Fin (n + 2)) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :=
    (TopCat.toSSet.obj (TopCat.of X)).δ i σ
  let c (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) : ZMod 2 :=
    a (d 2 ρ) * b (d 0 ρ) + a (d 1 ρ) * b (d 3 ρ)
  let p (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) : ZMod 2 := a ρ * b ρ
  let B : singularCochain X (ZMod 2) 3 := fun ρ =>
    v 0 ρ * c ρ + v 0 ρ * (v 0 ρ + v 1 ρ) * p (d 0 ρ)
  let A : singularCochain X (ZMod 2) 4 := fun σ =>
    v 0 σ * (b (d 3 (d 4 σ)) * a (d 0 (d 1 σ))) + (v 0 σ + v 1 σ) * v 0 σ *
      (b (d 0 (d 3 σ)) * a (d 0 (d 1 σ)) + b (d 0 (d 2 σ)) * a (d 0 (d 4 σ))) +
      v 0 σ * ((v 0 σ + v 1 σ) * (v 1 σ + v 2 σ) * (a (d 0 (d 1 σ)) * b (d 0 (d 1 σ))))
  have hb : singularCoboundary (ZMod 2) X (ZMod 2) 2 b = 0 := by
    rw [← singularCochainMap_singularCoboundary, ha, map_zero]
  have key : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 a b =
      singularCoboundary (ZMod 2) X (ZMod 2) 3 B + A +
        singularCochainMap (ZMod 2) (ZMod 2) 4 f A := by
    funext σ
    have hv (i : Fin 5) (j : Fin 4) : v j (d i σ) = v (i.succAbove j) σ :=
      congrArg s (by rw [SingularSimplex.toMap_δ_apply, stdSimplex.map_vertex])
    have hfv (i : Fin 5) : v i (singularSimplexMap 4 f σ) = 1 + v i σ := hs _
    have hfa (i : Fin 4) (j : Fin 5) : a (d i (d j (singularSimplexMap 4 f σ))) = b (d i (d j σ)) :=
      rfl
    have hfb (i : Fin 4) (j : Fin 5) : b (d i (d j (singularSimplexMap 4 f σ))) = a (d i (d j σ)) :=
      congrArg a (SingularSimplex.ext_toMap fun t => hf _)
    have h1 : singularCoboundary (ZMod 2) X (ZMod 2) 3 B σ =
        B (d 0 σ) + B (d 1 σ) + B (d 2 σ) + B (d 3 σ) + B (d 4 σ) := by
      have h (x y z u w : ZMod 2) : ((-1) ^ 0 : ℤ) • x + ((-1) ^ 1 : ℤ) • y + ((-1) ^ 2 : ℤ) • z +
          ((-1) ^ 3 : ℤ) • u + ((-1) ^ 4 : ℤ) • w = x + y + z + u + w := by
        revert x y z u w
        decide
      rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_five]
      exact h _ _ _ _ _
    have h2 : A (singularSimplexMap 4 f σ) = (1 + v 0 σ) * (a (d 3 (d 4 σ)) * b (d 0 (d 1 σ))) +
        (v 0 σ + v 1 σ) * (1 + v 0 σ) *
          (a (d 0 (d 3 σ)) * b (d 0 (d 1 σ)) + a (d 0 (d 2 σ)) * b (d 0 (d 4 σ))) +
        (1 + v 0 σ) *
          ((v 0 σ + v 1 σ) * (v 1 σ + v 2 σ) * (b (d 0 (d 1 σ)) * a (d 0 (d 1 σ)))) := by
      have h (x y : ZMod 2) : 1 + x + (1 + y) = x + y := by
        revert x y
        decide
      simp only [A, hfv, hfa, hfb, h]
    refine (cup_eq (cocycle_apply ha) (cocycle_apply hb) c (fun _ => rfl) p (fun _ => rfl) (v 0 σ)
      (v 1 σ) (v 2 σ) σ).trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun x y => x + A σ + y) h1 h2).symm
    simp only [B, hv]
    rfl
  have hBK : IsVanishingOn B Kᶜ := fun ρ hρ => by
    have h : ∀ i, a (d i ρ) = 0 := fun i => haK _ (forall_toMap_δ_mem ρ i hρ)
    simp [B, c, p, h]
  change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 a b) ν = 0
  rw [key, linearCombination_add_cochain, linearCombination_add_cochain,
    linearCombination_singularCochainMap_eq, hν, linearCombination_singularCoboundary_eq,
    hBK.linearCombination_eq_zero hνK, zero_add, CharTwo.add_self_eq_zero]

end Supplements

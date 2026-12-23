/-
The spaces of a subfactor planar algebra and the walks on its principal graph.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphEmbedding
import Mathlib.Data.Matrix.Mul

/-!
# Walks on the principal graph

The boxes of a subfactor planar algebra with `2 n` boundary points have a basis indexed by the
walks of length `2 n` on the principal graph which begin and end at the distinguished vertex.

## Main results

* `FurtherNotions.PrincipalGraphWalks.card_walksTo`: the walks of a given length are counted by the
  powers of the adjacency matrix.
* `FurtherNotions.PrincipalGraphWalks.finrank_eq`: the dimension of `P (+, n)` is the number of walks.
-/

noncomputable section

namespace FurtherNotions.PrincipalGraphWalks

open ShadedPlanar ShadedPlanar.Operations PlanarEmbedding DartWalk Module

universe u

/-- The walks of length `n` between two vertices are counted by the entries of the `n`-th power of
the adjacency matrix. -/
theorem card_walksTo {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {src tgt : D → V} {A : Matrix V V ℕ}
    (hA : ∀ v w, A v w = (Finset.univ.filter fun d => src d = v ∧ tgt d = w).card) (v w : V)
    (n : ℕ) : (walksTo src tgt v w n).card = (A ^ n) v w := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply, walksTo, Finset.card_filter, sum_walks_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, walksTo, Finset.card_filter, sum_walks_succ]
    calc ∑ d with src d = v, ∑ l ∈ walks src tgt (tgt d) n,
          (if endV tgt v (d :: l) = w then 1 else 0)
        = ∑ d with src d = v, (A ^ n) (tgt d) w := Finset.sum_congr rfl fun d _ => by
          rw [← ih, walksTo, Finset.card_filter]; rfl
      _ = ∑ u, ∑ d with src d = v ∧ tgt d = u, (A ^ n) u w := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := tgt) (t := Finset.univ)
            fun _ _ => Finset.mem_univ _]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.filter_filter]
          exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2.2]
      _ = ∑ u, A v u * (A ^ n) u w := Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_const, hA, smul_eq_mul]

/-- With a root, the boxes of the loops at the root are a basis of the boxes. -/
theorem finrank_gr {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    {K : SubfactorCalculus W} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (F : EdgeFrame K V E) {r : V} (hd : F.dep r = 0) (hp : F.proj r = K.unit false) (n : ℕ) :
    finrank ℂ (K.gr false (n + n)) = (walksTo F.src F.tgt r r (2 * n)).card := by
  have hmem (l : walksTo F.src F.tgt r r (2 * n)) : F.pathVec r l.1 ∈ K.gr false (n + n) := by
    obtain ⟨hl, hw, he⟩ := mem_walksTo.1 l.2
    exact K.mem_of_eq (F.pathVec_mem hw) (by rw [he, hd, hl]; omega)
  let Φ : K.gr false (n + n) →ₗ[ℂ] (walksTo F.src F.tgt r r (2 * n) → ℂ) :=
    LinearMap.pi fun l => F.pair r l.1 ∘ₗ Submodule.subtype _
  have hsum (X : K.gr false (n + n)) :
      X.1 = ∑ l ∈ walksTo F.src F.tgt r r (2 * n), F.pair r l X.1 • F.pathVec r l := by
    refine F.eq_sum_pair (by rw [hd]; exact ⟨n, by omega⟩)
      ⟨K.mem_of_eq X.2 (by rw [hd]; omega), ?_, ?_⟩
    · rw [hd, hp]
      exact K.idn_act (n := 0) (K.mem_of_eq X.2 (Nat.zero_add _).symm)
    · rw [hd, hp]
      exact K.idn_act (n := 0) (K.mem_of_eq (K.adj_mem X.2) (Nat.zero_add _).symm)
  have hbij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun X hX => Subtype.ext ?_, fun f => ?_⟩
    · rw [hsum X]
      exact Finset.sum_eq_zero fun l hl => by
        rw [show F.pair r l X.1 = 0 from congrFun hX ⟨l, hl⟩, zero_smul]
    · refine ⟨∑ l, f l • ⟨_, hmem l⟩, funext fun l => ?_⟩
      obtain ⟨hl, hw, -⟩ := mem_walksTo.1 l.2
      show F.pair r l.1
        (∑ l', f l' • (⟨_, hmem l'⟩ : K.gr false (n + n)) : K.gr false (n + n)).1 = _
      rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single l]
      · rw [Submodule.coe_smul, map_smul, F.pair_pathVec hw hw rfl, if_pos rfl, smul_eq_mul,
          mul_one]
      · intro l' _ hne
        obtain ⟨hl', hw', -⟩ := mem_walksTo.1 l'.2
        rw [Submodule.coe_smul, map_smul, F.pair_pathVec hw hw' (hl.trans hl'.symm),
          if_neg fun e => hne (Subtype.ext e.symm), smul_zero]
      · exact fun hne => absurd (Finset.mem_univ _) hne
  rw [(LinearEquiv.ofBijective Φ hbij).finrank_eq, finrank_pi, Fintype.card_coe]

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

/-- **The walks on the principal graph**: the dimension of `P (+, n)` is the number of walks of
length `2 n` on the principal graph from the distinguished vertex to itself. -/
theorem finrank_eq (h : IsSubfactor O δ) [Fintype O.GraphVertex] [DecidableEq O.GraphVertex]
    (n : ℕ) : finrank ℂ (P (false, n)) =
      (Matrix.of (O.principalGraph h).1.adj ^ (2 * n)) (O.principalGraph h).2
        (O.principalGraph h).2 := by
  classical
  obtain ⟨r, hd, hp⟩ := exists_root_graphFrame h
  obtain rfl : r = (O.principalGraph h).2 := by
    obtain ⟨m, a⟩ := r
    obtain rfl : m = 0 := hd
    exact congrArg (Sigma.mk 0) ((graphVertexSystem h).root_eq _ _)
  rw [(boxEquiv h n).finrank_eq, show finrank ℂ ((subfactorCalculus h).EndBox n) = _ from
    finrank_gr (graphFrame h) hd hp n]
  refine card_walksTo (fun v w => ?_) _ _ _
  have e : {d : (O.depthGraph).Dart // d.src = v ∧ d.dst = w} ≃ Fin ((O.depthGraph).adj v w) :=
    { toFun := fun d => d.1.index.cast (by rw [d.2.1, d.2.2])
      invFun := fun i => ⟨⟨v, w, i⟩, rfl, rfl⟩
      left_inv := by rintro ⟨⟨_, _, i⟩, rfl, rfl⟩; rfl
      right_inv := fun i => rfl }
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).symm.trans (Fintype.card_subtype _))

end FurtherNotions.PrincipalGraphWalks

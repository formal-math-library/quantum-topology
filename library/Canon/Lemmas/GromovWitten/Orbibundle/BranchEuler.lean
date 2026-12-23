/-
The Euler class of an equivariant map and the branch divisors of its zeros.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum
import Canon.Lemmas.GromovWitten.Orbibundle.Extension
import Canon.Lemmas.GromovWitten.Orbibundle.MapEuler
import Canon.Lemmas.GromovWitten.Orbibundle.Product
import Canon.Lemmas.GromovWitten.Orbibundle.SmallCopy

/-!
# Branch divisors on the zeros of an equivariant map

Let `s` be an equivariant map of orbibundles over the same compact space, and let every zero of `s`
have a branch divisor, finitely many points of the plane.  The power sums of these points are
homogeneous functions on the zeros.  They extend to all vectors, and with `s` they give an
equivariant map to the sum of the second orbibundle and a trivial one.  If only the zero vectors
have all their branch points at `0`, then this map has an Euler class, which does not depend on the
extension.

## Main definitions

* `GromovWitten.Orbibundle.addTrivial`: the sum with a trivial orbibundle.
* `GromovWitten.Orbibundle.IsBranchDivisor`: the branch divisors of the zeros.
* `GromovWitten.Orbibundle.IsBranchEuler`: the Euler class.

## Main results

* `GromovWitten.Orbibundle.IsBranchDivisor.existsUnique_isBranchEuler`: there is exactly one.
* `GromovWitten.Orbibundle.IsBranchDivisor.mul_eulerOfRank`: its product with the Euler class of the
  first orbibundle.
* `GromovWitten.Orbibundle.IsBranchDivisor.pi`: several maps together.
-/

open AlgebraicTopology Polynomial Set StableMappingClass.Moduli StableMappingClass.Recon Topology

noncomputable section

namespace GromovWitten.Orbibundle

variable {B : Type} [TopologicalSpace B] {D D' v f r : ℕ} {chart : B → OrbifoldChart D B}
  {chart' : B → OrbifoldChart D' B} {w : Fin v → ℕ} {w' : Fin f → ℕ}

/-! ### The sum with a trivial orbibundle -/

/-- **The sum with a trivial orbibundle**, which has the weights `k` on its coordinates. -/
def addTrivial (F : Orbibundle chart' w') (k : Fin r → ℕ) (hk : ∀ i, 0 < k i) :
    Orbibundle (fun y => ((chart' y).prod pointChart).mapHomeomorph (.prodPUnit B))
      (Fin.append w' k) :=
  (F.prod (pointBundle k hk)).mapHomeomorph (.prodPUnit B) (.refl _)

section

variable [CompactSpace B] [Nonempty B] [T2Space B]

/-- The Euler class of the vectors with weights, over a point. -/
theorem eulerOfRank_pointBundle : ∀ {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i),
    (pointBundle k hk).eulerOfRank = C ((∏ i, (k i : ℂ)) • 1) * X ^ r
  | 0, _, _ => by simp [eulerOfRank]
  | _ + 1, _, hk => (pointBundle _ hk).eulerPolynomial_of_coordinates (.id _) (fun _ _ => rfl)
      fun _ h => ⟨(), h.symm⟩

/-- **The Euler class of the sum with a trivial orbibundle.** -/
theorem eulerOfRank_addTrivial (F : Orbibundle chart' w') (k : Fin r → ℕ) (hk : ∀ i, 0 < k i) :
    (F.addTrivial k hk).eulerOfRank = F.eulerOfRank * (C ((∏ i, (k i : ℂ)) • 1) * X ^ r) := by
  refine (eulerOfRank_mul (F.addTrivial k hk) F (pointBundle k hk) (f₁ := .id B)
    (f₂ := .const _ ()) (φ₁ := .fst) (φ₂ := .snd) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun x h h' => ?_) rfl ?_).symm.trans ?_
  · exact ⟨F.proj x.1, Prod.ext (zero_proj_of_mem h) (zero_proj_of_mem h')⟩
  · simp [Fin.prod_univ_add]
  · rw [eulerOfRank_pointBundle, show (ComplexCohomology.pullback (.id B)).toRingHom = .id _ from
      congrArg AlgHom.toRingHom (singularCohomologyRingMap_id ..), Polynomial.map_id]
    simp

end

/-! ### Branch divisors -/

variable {E : Orbibundle chart w} {F : Orbibundle chart' w'} {s : C(E.Total, F.Total)} {m : ℕ}
  {br : E.Total → Multiset ℂ}

/-- The points `br x` are the **branch divisor** of a zero `x` of the equivariant map `s`, and there
are `r` of them.  The scalar `t` multiplies them by `t ^ m`.  Only for the zero vectors they all lie
at `0`. -/
structure IsBranchDivisor (s : C(E.Total, F.Total)) (m r : ℕ) (br : E.Total → Multiset ℂ) :
    Prop where
  proj_apply : ∀ x, F.proj (s x) = E.proj x
  apply_scale : ∀ t x, s (E.scale t x) = F.scale t (s x)
  card : ∀ x, s x ∈ range F.zero → (br x).card = r
  continuousOn : ∀ l, ContinuousOn (fun x => powerSum l (br x)) {x | s x ∈ range F.zero}
  branch_scale : ∀ x, s x ∈ range F.zero → ∀ t : ℂ, br (E.scale t x) = (br x).map (t ^ m * ·)
  mem_range : ∀ x, s x ∈ range F.zero → br x = .replicate r 0 → x ∈ range E.zero

/-- The weights of the power sums of `r` branch points. -/
def branchWeight (m r : ℕ) (l : Fin r) : ℕ := m * (l + 1)

theorem branchWeight_pos (hm : 0 < m) (l : Fin r) : 0 < branchWeight m r l :=
  Nat.mul_pos hm l.1.succ_pos

/-- The polynomial `a` is the **Euler class** of the equivariant map `s` and of the branch divisors
`br` of its zeros: it is the Euler class of `s` and any homogeneous functions `q` which on the zeros
are the power sums of the branch points. -/
def IsBranchEuler [CompactSpace B] [Nonempty B] (s : C(E.Total, F.Total)) (hm : 0 < m) (r : ℕ)
    (br : E.Total → Multiset ℂ) (a : (ComplexCohomology B)[X]) : Prop :=
  ∀ q : C(E.Total, Fin r → ℂ), (∀ x, s x ∈ range F.zero → ∀ l, q x l = powerSum (l + 1) (br x)) →
    (∀ t x, q (E.scale t x) = weightScale (branchWeight m r) t (q x)) →
      IsMapEuler E (F.addTrivial (branchWeight m r) (branchWeight_pos hm)) (s.prodMk q) a

namespace IsBranchDivisor

section

variable [CompactSpace B] [T2Space B] (h : IsBranchDivisor s m r br) (hm : 0 < m)
include h hm

/-- The power sums of the branch points extend to all vectors. -/
theorem exists_extension : ∃ q : C(E.Total, Fin r → ℂ),
    (∀ x, s x ∈ range F.zero → ∀ l, q x l = powerSum (l + 1) (br x)) ∧
      ∀ t x, q (E.scale t x) = weightScale (branchWeight m r) t (q x) := by
  obtain ⟨q, hq, hqs⟩ := E.exists_extension (F.isClosed_range_zero.preimage s.continuous)
    (fun x hx t => show s (E.scale t x) ∈ range F.zero by
      rwa [h.apply_scale, F.scale_eq_self hx]) (branchWeight_pos hm (r := r))
    (continuousOn_pi.2 fun l => h.continuousOn (l + 1)) fun x hx t => funext fun l => by
      simp [h.branch_scale x hx, powerSum_apply, mul_pow, Multiset.sum_map_mul_left, weightScale,
        branchWeight, pow_mul]
  exact ⟨q, fun x hx => congrFun (hq hx), hqs⟩

omit [CompactSpace B] [T2Space B] in
/-- With the power sums of the branch points the map is zero on the zero section alone. -/
theorem mem_range_zero {q : C(E.Total, Fin r → ℂ)}
    (hq : ∀ x, s x ∈ range F.zero → ∀ l, q x l = powerSum (l + 1) (br x)) {x : E.Total}
    (hx : s.prodMk q x ∈ range (F.addTrivial _ (branchWeight_pos hm)).zero) :
    x ∈ range E.zero := by
  obtain ⟨b, hb⟩ := hx
  have h1 : s x ∈ range F.zero := ⟨b, congrArg Prod.fst hb⟩
  refine h.mem_range x h1 (eq_of_powerSum_eq ?_ fun l h2 hl => ?_)
  · rw [h.card x h1, Multiset.card_replicate]
  · rw [h.card x h1] at hl
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [powerSum_replicate, zero_pow l.succ_ne_zero, mul_zero, ← hq x h1 ⟨l, hl⟩]
    exact congrFun (congrArg Prod.snd hb).symm ⟨l, hl⟩

variable [Nonempty B]

/-- **The product formula** for the Euler class of a map and the branch divisors. -/
theorem mul_eulerOfRank {a : (ComplexCohomology B)[X]} (ha : IsBranchEuler s hm r br a) :
    a * E.eulerOfRank =
      F.eulerOfRank * (C ((∏ i, (branchWeight m r i : ℂ)) • 1) * X ^ r) := by
  obtain ⟨q, hq, hqs⟩ := h.exists_extension hm
  rw [← eulerOfRank_addTrivial F _ (branchWeight_pos hm)]
  exact (ha q hq hqs).mul_eulerOfRank h.proj_apply

/-- The coefficients of the Euler class are homogeneous. -/
theorem isPureDegree_coeff {a : (ComplexCohomology B)[X]} (ha : IsBranchEuler s hm r br a)
    (j : ℕ) : IsPureDegree (2 * (f + r - v - j)) (a.coeff j) := by
  obtain ⟨q, hq, hqs⟩ := h.exists_extension hm
  exact (ha q hq hqs).isPureDegree_coeff j

/-- **There is exactly one Euler class** of the map and the branch divisors. -/
theorem existsUnique_isBranchEuler (hv : v ≤ f + r) : ∃! a, IsBranchEuler s hm r br a := by
  have key (q : C(E.Total, Fin r → ℂ))
      (hq : ∀ x, s x ∈ range F.zero → ∀ l, q x l = powerSum (l + 1) (br x))
      (hqs : ∀ t x, q (E.scale t x) = weightScale (branchWeight m r) t (q x)) :
      ∃! a, IsMapEuler E (F.addTrivial _ (branchWeight_pos hm)) (s.prodMk q) a := by
    exact existsUnique_isMapEuler hv h.proj_apply
      (fun t x => Prod.ext (h.apply_scale t x) (hqs t x)) fun x => h.mem_range_zero hm hq
  obtain ⟨q, hq, hqs⟩ := h.exists_extension hm
  obtain ⟨a, ha, hau⟩ := key q hq hqs
  refine ⟨a, fun q' hq' hqs' => ?_, fun b hb => hau b (hb q hq hqs)⟩
  obtain ⟨a', ha', -⟩ := key q' hq' hqs'
  rwa [E.eq_of_mul_eulerOfRank ((ha.mul_eulerOfRank h.proj_apply).trans
    (ha'.mul_eulerOfRank h.proj_apply).symm)]

end

/-- The zero vectors of an external sum. -/
theorem mem_range_zero_pi {N : ℕ} {B : Fin N → Type} [∀ i, TopologicalSpace (B i)]
    {D v : Fin N → ℕ} {chart : ∀ i, B i → OrbifoldChart (D i) (B i)} {w : ∀ i, Fin (v i) → ℕ}
    {E : ∀ i, Orbibundle (chart i) (w i)} {x : (Orbibundle.pi E).Total} :
    x ∈ range (Orbibundle.pi E).zero ↔ ∀ i, x i ∈ range (E i).zero :=
  ⟨fun ⟨b, hb⟩ i => ⟨b i, congrFun hb i⟩, fun h => ⟨fun i => (h i).choose,
    funext fun i => (h i).choose_spec⟩⟩

/-- **Several maps together**: their branch divisors are added. -/
theorem pi {N : ℕ} {B : Fin N → Type} [∀ i, TopologicalSpace (B i)] {D D' v f r : Fin N → ℕ}
    {chart : ∀ i, B i → OrbifoldChart (D i) (B i)} {chart' : ∀ i, B i → OrbifoldChart (D' i) (B i)}
    {w : ∀ i, Fin (v i) → ℕ} {w' : ∀ i, Fin (f i) → ℕ} {E : ∀ i, Orbibundle (chart i) (w i)}
    {F : ∀ i, Orbibundle (chart' i) (w' i)} {s : ∀ i, C((E i).Total, (F i).Total)} {m : ℕ}
    {br : ∀ i, (E i).Total → Multiset ℂ} (h : ∀ i, IsBranchDivisor (s i) m (r i) (br i)) :
    IsBranchDivisor (E := .pi E) (F := .pi F) ⟨fun x i => s i (x i), by fun_prop⟩ m (∑ i, r i)
      fun x => ∑ i, br i (x i) where
  proj_apply x := funext fun i => (h i).proj_apply (x i)
  apply_scale t x := funext fun i => (h i).apply_scale t (x i)
  card x hx := by
    rw [Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).card _ (mem_range_zero_pi.1 hx i)
  continuousOn l := by
    simp only [map_sum]
    exact continuousOn_finsetSum _ fun i _ => ((h i).continuousOn l).comp
      (continuous_apply i).continuousOn fun x hx => mem_range_zero_pi.1 hx i
  branch_scale x hx t := by
    refine (Finset.sum_congr rfl fun i _ => (h i).branch_scale _ (mem_range_zero_pi.1 hx i)
      t).trans ?_
    exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
  mem_range x hx hx0 := mem_range_zero_pi.2 fun i => (h i).mem_range _ (mem_range_zero_pi.1 hx i)
    (Multiset.eq_replicate.2 ⟨(h i).card _ (mem_range_zero_pi.1 hx i), fun b hb =>
      (Multiset.eq_replicate.1 hx0).2 b (Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hb⟩)⟩)

end IsBranchDivisor

end GromovWitten.Orbibundle

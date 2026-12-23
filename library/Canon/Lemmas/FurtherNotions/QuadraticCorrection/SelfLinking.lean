/-
The product of two relative classes of degree two and the linking number of their boundaries.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.RelativeCohomology.TriadCup
import Mathlib.Analysis.Complex.Basic

/-!
# Products and linking numbers

A complex cocycle `x` of degree two, relative to the image of `j : Y → X`, that is the coboundary of
a cochain `b` modulo `aℤ` is `δb̃ + a k` for a complex lift `b̃` of `b` and an integral cochain `k`.
So its product with another such cocycle `x'` is `-(δv ⌣ v')` on the boundary, up to multiples of
`a²`, for the restrictions `v` and `v'` of the lifts to `Y`.

## Main result

* `FurtherNotions.QuadraticCorrection.exists_linearCombination_cochainCup_eq`
-/

open AlgebraicTopology

namespace FurtherNotions.QuadraticCorrection

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {a : ℂ} {S : Set X} {j : C(Y, X)}
  {x : relativeCocycles ℂ X ℂ S 2} {b : singularCochain X (ℂ ⧸ AddSubgroup.zmultiples a) 1}
  {v : singularCochain Y ℂ 1} {z : singularChain X (2 + 2)} {μ : singularChain Y 3}

/-- A relative cocycle that is a coboundary modulo `aℤ` is the sum of a complex coboundary and of a
cochain with values in `aℤ`. -/
theorem exists_eq_singularCoboundary_add (hj : Function.Injective j)
    (hb : ∀ s, singularCoboundary ℤ X _ 1 b s = ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a))
    {f : singularCochain Y (ℂ ⧸ AddSubgroup.zmultiples a) 0}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) =
      singularCochainMap ℤ _ 1 j b s + singularCoboundary ℤ Y _ 0 f s) :
    ∃ (b' : singularCochain X ℂ 1) (k : singularCochain X ℤ 2), singularCochainMap ℂ ℂ 1 j b' = v ∧
      x.1 = singularCoboundary ℂ X ℂ 1 b' + fun s => k s * a := by
  obtain ⟨F, rfl⟩ := LinearMap.funLeft_surjective_of_injective ℤ _ _
    (singularSimplexMap_injective 0 hj) f
  let c := b + singularCoboundary ℤ X _ 0 F
  have hc : ∀ s, singularCoboundary ℤ X _ 1 c s =
      ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) := by
    rw [map_add, singularCoboundary_singularCoboundary, add_zero]
    exact hb
  have hvc : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = singularCochainMap ℤ _ 1 j c s :=
    fun s => by
      rw [hv, map_add, singularCochainMap_singularCoboundary]
      rfl
  have hJ := singularSimplexMap_injective 1 hj
  let b' : singularCochain X ℂ 1 := Function.extend (singularSimplexMap 1 j) v fun s => (c s).out
  have hb' : ∀ s, ((b' s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = c s := fun s => by
    by_cases h : ∃ t, singularSimplexMap 1 j t = s
    · obtain ⟨t, rfl⟩ := h
      exact (congrArg _ (hJ.extend_apply _ _ _)).trans (hvc t)
    · exact (congrArg _ (Function.extend_apply' _ _ _ h)).trans (c s).out_eq'
  have hk : ∀ s, ∃ k : ℤ, x.1 s - singularCoboundary ℂ X ℂ 1 b' s = k * a := fun s => by
    have h : ((singularCoboundary ℂ X ℂ 1 b' s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) =
        ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) := by
      rw [← hc, singularCoboundary_apply_eq_sum, singularCoboundary_apply_eq_sum]
      refine (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples a)) _ _).trans
        (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_zsmul, ← hb']
      rfl
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    exact ⟨k, by rw [← zsmul_eq_mul, hk, neg_add_eq_sub]⟩
  choose k hk using hk
  exact ⟨b', k, funext fun t => hJ.extend_apply v (fun s => (c s).out) t,
    funext fun s => sub_eq_iff_eq_add'.1 (hk s)⟩

/-- **Products and linking numbers.** -/
theorem exists_linearCombination_cochainCup_eq (hj : Function.Injective j) (hS : ∀ y, j y ∈ S)
    (hb : ∀ s, singularCoboundary ℤ X _ 1 b s = ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a))
    {f : singularCochain Y (ℂ ⧸ AddSubgroup.zmultiples a) 0}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) =
      singularCochainMap ℤ _ 1 j b s + singularCoboundary ℤ Y _ 0 f s)
    {x' : relativeCocycles ℂ X ℂ S 2} {b' : singularCochain X (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    (hb' : ∀ s, singularCoboundary ℤ X _ 1 b' s = ((x'.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a))
    {v' : singularCochain Y ℂ 1} {f' : singularCochain Y (ℂ ⧸ AddSubgroup.zmultiples a) 0}
    (hv' : ∀ s, ((v' s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) =
      singularCochainMap ℤ _ 1 j b' s + singularCoboundary ℤ Y _ 0 f' s)
    (hz : singularChainBoundary X (2 + 2) z = singularChainPush 3 j μ) :
    ∃ n : ℤ, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 x'.1) z =
      n * a ^ 2 - Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ Y ℂ 1 v) v') μ := by
  obtain ⟨B, k, hbv, hx⟩ := exists_eq_singularCoboundary_add hj hb hv
  obtain ⟨B', k', hbv', hx'⟩ := exists_eq_singularCoboundary_add hj hb' hv'
  let c : singularCochain X ℂ 2 := fun s => k s * a
  let c' : singularCochain X ℂ 2 := fun s => k' s * a
  have hc : singularCoboundary ℂ X ℂ 2 c = 0 := by
    have h := mem_singularCocycles.1 x.2.2
    rwa [hx, map_add, singularCoboundary_singularCoboundary, zero_add] at h
  have hj0 : ∀ y : relativeCocycles ℂ X ℂ S 2, singularCochainMap ℂ ℂ 2 j y.1 = 0 := fun y =>
    funext fun s =>
      congrFun (LinearMap.mem_ker.1 (show y.1 ∈ relativeCochains ℂ X ℂ S 2 from y.2.1))
        (singularSimplexMap 2 (⟨fun y => ⟨j y, hS y⟩, j.continuous.subtype_mk hS⟩ : C(Y, S)) s)
  have hcj : singularCochainMap ℂ ℂ 2 j c = -singularCoboundary ℂ Y ℂ 1 v := by
    have h := hj0 x
    rw [hx, map_add, singularCochainMap_singularCoboundary, hbv] at h
    exact eq_neg_of_add_eq_zero_right h
  -- the value of a coboundary on `z` is a value on `μ`
  have key : ∀ {g : singularCochain X ℂ 4} {g' : singularCochain X ℂ 3},
      singularCoboundary ℂ X ℂ 3 g' = g → Finsupp.linearCombination ℤ g z =
        Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ 3 j g') μ := by
    rintro _ g' rfl
    exact (linearCombination_singularCoboundary_eq 3 g' z).trans
      ((congrArg _ hz).trans (linearCombination_singularChainPush 3 j g' μ))
  have h1 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 2 (singularCoboundary ℂ X ℂ 1 B) x'.1) z = 0 := by
    have h := singularCoboundary_cochainCupAux (LinearMap.mul ℂ ℂ) 1 2 B x'.1
    rw [mem_singularCocycles.1 x'.2.2, map_zero, smul_zero, add_zero] at h
    refine (key h).trans ?_
    refine (congrArg (Finsupp.linearCombination ℤ · μ)
      (singularCochainMap_cochainCup j (LinearMap.mul ℂ ℂ) 1 2 B x'.1)).trans ?_
    rw [hj0, map_zero, Finsupp.linearCombination_zero, LinearMap.zero_apply]
  have h2 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 2 c (singularCoboundary ℂ X ℂ 1 B')) z =
        -Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ Y ℂ 1 v) v') μ := by
    have h := singularCoboundary_cochainCupAux (LinearMap.mul ℂ ℂ) 2 1 c B'
    rw [hc, map_zero, LinearMap.zero_apply, zero_add, even_two.neg_one_pow, one_smul] at h
    refine (key h).trans ?_
    refine (congrArg (Finsupp.linearCombination ℤ · μ)
      (singularCochainMap_cochainCup j (LinearMap.mul ℂ ℂ) 2 1 c B')).trans ?_
    rw [hcj, hbv', map_neg, LinearMap.neg_apply]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have h3 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 c c') z =
      (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 k k') z : ℤ) * a ^ 2 := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [cochainCup_apply, LinearMap.mul_apply', zsmul_eq_mul, smul_eq_mul, c, c']
    push_cast
    ring
  have hadd : ∀ f g : singularCochain X ℂ 4, Finsupp.linearCombination ℤ (f + g) z =
      Finsupp.linearCombination ℤ f z + Finsupp.linearCombination ℤ g z := fun f g => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  have h4 : cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 x'.1 =
      cochainCup (LinearMap.mul ℂ ℂ) 2 2 (singularCoboundary ℂ X ℂ 1 B) x'.1 +
        (cochainCup (LinearMap.mul ℂ ℂ) 2 2 c (singularCoboundary ℂ X ℂ 1 B') +
          cochainCup (LinearMap.mul ℂ ℂ) 2 2 c c') := by
    rw [← map_add, ← hx', ← LinearMap.add_apply, ← map_add, ← hx]
  exact ⟨_, by rw [h4, hadd, hadd, h1, h2, h3, zero_add, neg_add_eq_sub]⟩

end FurtherNotions.QuadraticCorrection

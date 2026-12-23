/-
A free summand of countable rank from functions Υ that bend near zero.
-/
import Canon.Knot.ConcordanceGroup
import Canon.Lemmas.Algebra.SubgroupOfFree
import Canon.Lemmas.Analysis.PiecewiseLinearLattice
import Canon.TopManifold.SliceKnot
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# A free summand from bends near zero

Let a homomorphism to the piecewise linear functions on `[0, 2]` have, up to a fixed factor, its
values in the countable free group of the lines with kinks, and let some of the values on a
subgroup `T` bend arbitrarily close to `0`.  Then the image of `T` is free of countably infinite
rank, and `T` splits off a copy of it.

## Main results

* `PiecewiseLinearLattice.exists_split_of_bends`: the statement for an abelian group.
* `KnotFloer.exists_split_of_bending_sliceKnots`: for the topologically slice knots.
-/

open scoped Manifold
open Metric PiecewiseLinearLattice

namespace PiecewiseLinearLattice

/-- Values in a lattice of lines with kinks that bend near `0` split off a free group of countably
infinite rank. -/
theorem exists_split_of_bends {G : Type*} [AddCommGroup G]
    (Φ : G →+ piecewiseLinearFunctions 0 2) (T : AddSubgroup G) {N : ℤ} (hN : N ≠ 0)
    (hlat : ∀ g ∈ T, N • (Φ g : Set.Icc (0 : ℝ) 2 → ℝ) ∈ kinkSum.range)
    (hbend : ∀ ε > 0, ∃ g ∈ T,
      ¬ ∃ m c : ℝ, ∀ t : Set.Icc (0 : ℝ) 2, (t : ℝ) ≤ ε →
        (Φ g : Set.Icc (0 : ℝ) 2 → ℝ) t = m * t + c) :
    ∃ (x : ℕ → G) (hx : ∀ n, x n ∈ T) (ψ : T.map Φ →+ (ℕ →₀ ℤ)),
      (∀ n, ψ ⟨Φ (x n), AddSubgroup.mem_map_of_mem Φ (hx n)⟩ = Finsupp.single n 1) ∧
      let A : AddSubgroup T := AddSubgroup.closure (Set.range fun n => ⟨x n, hx n⟩)
      let φ : T →+ (ℕ →₀ ℤ) := ψ.comp (Φ.addSubgroupMap T)
      IsCompl A φ.ker ∧ Function.Bijective (φ.comp A.subtype) := by
  classical
  set H := T.map Φ
  set Hf : AddSubgroup (Set.Icc (0 : ℝ) 2 → ℝ) := H.map (piecewiseLinearFunctions 0 2).subtype
  have hne : ¬ AddGroup.FG H := fun hfg => by
    refine not_fg_of_forall_exists_not_affine (H := Hf)
      (by rintro _ ⟨f, -, rfl⟩; exact f.2) (fun ε hε => ?_)
      (by
        obtain ⟨S, hS⟩ := (AddGroup.fg_iff_addSubgroup_fg H).1 hfg
        exact ⟨S.image (piecewiseLinearFunctions 0 2).subtype, by
          rw [Finset.coe_image, ← AddMonoidHom.map_closure, hS]⟩)
    obtain ⟨g, hg, hb⟩ := hbend ε hε
    exact ⟨_, ⟨Φ g, ⟨g, hg, rfl⟩, rfl⟩, hb⟩
  have hmem : ∀ f : H, N • ((f : piecewiseLinearFunctions 0 2) : Set.Icc (0 : ℝ) 2 → ℝ) ∈
      kinkSum.range := fun f => by
    obtain ⟨g, hg, hgf⟩ := f.2
    rw [← hgf]
    exact hlat g hg
  set j₁ : H →+ kinkSum.range :=
    AddMonoidHom.codRestrict (N • ((piecewiseLinearFunctions 0 2).subtype.comp H.subtype)) _ hmem
  have hj₁ : Function.Injective j₁ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : N • ((f : piecewiseLinearFunctions 0 2) : Set.Icc (0 : ℝ) 2 → ℝ) = 0 :=
      congrArg Subtype.val hf
    refine Subtype.ext (Subtype.ext (funext fun t => ?_))
    have := congrFun h0 t
    rw [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    simpa [hN] using this
  set j₂ : (ℤ × ℤ) × (Kink →₀ ℤ) →+ (Unit ⊕ Unit ⊕ Kink →₀ ℤ) :=
    { toFun := fun x => Finsupp.single (Sum.inl ()) x.1.1 +
        (Finsupp.single (Sum.inr (Sum.inl ())) x.1.2 +
          Finsupp.mapDomain (fun q => Sum.inr (Sum.inr q)) x.2)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Finsupp.single_add, Finsupp.mapDomain_add]
        abel }
  have hj₂ : Function.Injective j₂ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, c⟩ h
    have hi : ∀ i, j₂ ((a, b), c) i = 0 := fun i => by rw [h]; rfl
    simp only [j₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.add_apply] at hi
    have hinj : Function.Injective fun q : Kink => (Sum.inr (Sum.inr q) : Unit ⊕ Unit ⊕ Kink) :=
      Sum.inr_injective.comp Sum.inr_injective
    refine Prod.ext (Prod.ext ?_ ?_) (Finsupp.ext fun q => ?_)
    · simpa [Finsupp.single_apply, Finsupp.mapDomain_of_notMem_range] using hi (Sum.inl ())
    · simpa [Finsupp.single_apply, Finsupp.mapDomain_of_notMem_range] using hi (Sum.inr (Sum.inl ()))
    · simpa [Finsupp.single_apply, Finsupp.mapDomain_apply hinj] using hi (Sum.inr (Sum.inr q))
  set e := AddMonoidHom.ofInjective kinkSum_injective
  obtain ⟨E⟩ := AddMonoidHom.nonempty_addEquiv_natFinsupp
    ((j₂.comp e.symm.toAddMonoidHom).comp j₁) ((hj₂.comp e.symm.injective).comp hj₁) hne
  have hlift : ∀ n, ∃ g ∈ T, Φ g = ((E.symm (Finsupp.single n 1) : H) : _) :=
    fun n => (E.symm (Finsupp.single n 1)).2
  choose x hx hxE using hlift
  have hψ : ∀ n, E.toAddMonoidHom ⟨Φ (x n), AddSubgroup.mem_map_of_mem Φ (hx n)⟩ =
      Finsupp.single n 1 := fun n => by
    rw [show (⟨Φ (x n), AddSubgroup.mem_map_of_mem Φ (hx n)⟩ : H) = E.symm (Finsupp.single n 1)
      from Subtype.ext (hxE n)]
    exact E.apply_symm_apply _
  exact ⟨x, hx, E.toAddMonoidHom, hψ,
    AddMonoidHom.isCompl_closure_ker _ _ fun n => hψ n⟩

end PiecewiseLinearLattice

namespace KnotFloer

/-- If the invariant of topologically slice knots, given by a homomorphism `Φ` of the concordance
group with values in the lattice of lines with kinks, bends arbitrarily close to `0`, then some
topologically slice knots form the basis of a summand split off through `Φ`. -/
theorem exists_split_of_bending_sliceKnots {G : Type*} [AddCommGroup G]
    (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G)
    (Φ : G →+ piecewiseLinearFunctions 0 2) (T : AddSubgroup G)
    (hT : (T : Set G) = c '' {K | TopManifold.IsTopologicallySliceKnot K.carrier})
    {N : ℤ} (hN : N ≠ 0)
    (hlat : ∀ K, N • (Φ (c K) : Set.Icc (0 : ℝ) 2 → ℝ) ∈ kinkSum.range)
    (hbend : ∀ ε > 0, ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      TopManifold.IsTopologicallySliceKnot K.carrier ∧
        ¬ ∃ m b : ℝ, ∀ t : Set.Icc (0 : ℝ) 2, (t : ℝ) ≤ ε →
          (Φ (c K) : Set.Icc (0 : ℝ) 2 → ℝ) t = m * t + b) :
    ∃ (K : ℕ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (hK : ∀ n, c (K n) ∈ T) (ψ : T.map Φ →+ (ℕ →₀ ℤ)),
      (∀ n, TopManifold.IsTopologicallySliceKnot (K n).carrier) ∧
      (∀ n, ψ ⟨Φ (c (K n)), AddSubgroup.mem_map_of_mem Φ (hK n)⟩ = Finsupp.single n 1) ∧
      let A : AddSubgroup T := AddSubgroup.closure (Set.range fun n => ⟨c (K n), hK n⟩)
      let φ : T →+ (ℕ →₀ ℤ) := ψ.comp (Φ.addSubgroupMap T)
      IsCompl A φ.ker ∧ Function.Bijective (φ.comp A.subtype) := by
  have hmemT : ∀ g, g ∈ T ↔ ∃ K, TopManifold.IsTopologicallySliceKnot K.carrier ∧ c K = g :=
    fun g => by rw [← SetLike.mem_coe, hT]; rfl
  obtain ⟨x, hx, ψ, hψ, hsplit⟩ := exists_split_of_bends Φ T hN
    (fun g hg => by obtain ⟨K, -, rfl⟩ := (hmemT g).1 hg; exact hlat K)
    (fun ε hε => by
      obtain ⟨K, hK, hb⟩ := hbend ε hε
      exact ⟨c K, (hmemT _).2 ⟨K, hK, rfl⟩, hb⟩)
  choose K hKs hKx using fun n => (hmemT _).1 (hx n)
  obtain rfl : x = fun n => c (K n) := funext fun n => (hKx n).symm
  exact ⟨K, hx, ψ, hKs, hψ, hsplit⟩

end KnotFloer

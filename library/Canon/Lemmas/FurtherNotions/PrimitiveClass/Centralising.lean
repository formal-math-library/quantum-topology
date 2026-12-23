import Canon.Lemmas.FurtherNotions.PrimitiveClass.GradedDual
import Canon.Lemmas.SatakeTheory.PinningPart2.LowestAgreement

/-!
# Algebras that contain every functional commuting with the principal nilpotent

Let a graded algebra of finite type consist of functionals of their degree whose slices commute with
the principal nilpotent.  If it contains the vectors of the centraliser of the principal nilpotent,
and its values on finitely many lowest vectors of different classes modulo the root lattice are
independent, then it contains every such functional: on each class the functional is an element of
the algebra of the centraliser, so it has the values of an element on any finitely many of the
vectors, and by finite dimension on all of them.

## Main results

* `FurtherNotions.PrimitiveClass.exists_lof_eq_of_split`: the functional is in the algebra.
-/

noncomputable section

open CategoryTheory HopfAlgebra RootPairing WithConv SatakeTheory
open scoped DirectSum

universe u v w

namespace FurtherNotions.PrimitiveClass

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {O : Type u} [CommRing O]
  [HopfAlgebra k O] [ConnectedSpace (PrimeSpectrum O)] [Algebra.FiniteType k O] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ι : Type u} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
  {P : Pinning k O X} {b : R.Base} (hO : IsReductive k O) (hR : P.HasBasedRootDatum R b)
  {A : ℕ → Type w} [∀ a, AddCommGroup (A a)] [∀ a, Module k (A a)] [DirectSum.GRing A]
  [DirectSum.GAlgebra k A] {φ : (⨁ a, A a) →ₐ[k] WithConv (O →ₗ[k] k)}
  (hφ : ∀ a x, IsCentralising P b (a : ℕ) (φ (DirectSum.lof k ℕ A a x)))

omit [ConnectedSpace (PrimeSpectrum O)] [Algebra.FiniteType k O] in
include hφ in
/-- A homogeneous functional in the range comes from its degree. -/
theorem exists_lof_eq {a : ℕ} {f : WithConv (O →ₗ[k] k)} (hf : f ∈ φ.range)
    (hdeg : rhoConv P b * f - f * rhoConv P b = (a : k) • f) :
    ∃ x, φ (DirectSum.lof k ℕ A a x) = f := by
  classical
  obtain ⟨y, rfl⟩ := (AlgHom.mem_range φ).1 hf
  let D : Module.End k (WithConv (O →ₗ[k] k)) :=
    LinearMap.mulLeft k (rhoConv P b) - LinearMap.mulRight k (rhoConv P b)
  have hE (c : ℕ) : φ (DirectSum.lof k ℕ A c (y c)) ∈ D.eigenspace (c : k) :=
    Module.End.mem_eigenspace_iff.2 ((hφ c (y c)).degree.trans
      (congrArg (· • _) (Int.cast_natCast c)))
  have hsum : φ y - φ (DirectSum.lof k ℕ A a (y a)) =
      ∑ c ∈ (insert a (DFinsupp.support y)).erase a, φ (DirectSum.lof k ℕ A c (y c)) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_insert_self a _), ← map_sum]
    refine congrArg (φ · - _) ((DirectSum.sum_support_of y).symm.trans ?_)
    refine Finset.sum_subset (Finset.subset_insert _ _) fun c _ hc => ?_
    rw [DFinsupp.notMem_support_iff.1 hc, map_zero]
  refine ⟨y a, (sub_eq_zero.1 (Submodule.disjoint_def.1
    (((Module.End.eigenspaces_iSupIndep D).comp (f := fun c : ℕ => (c : k)) Nat.cast_injective) a)
    _ (sub_mem (Module.End.mem_eigenspace_iff.2 hdeg) (hE a)) ?_)).symm⟩
  rw [hsum]
  exact sum_mem fun c hc => Submodule.mem_iSup_of_mem c
    (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hc) (hE c))

include hO hR in
/-- A functional acts on each class of irreducible representations by the centraliser. -/
theorem IsCentralising.exists_act_eq {a : ℕ} {f : WithConv (O →ₗ[k] k)}
    (hf : IsCentralising P b a f) (x₀ : X) :
    ∃ u ∈ centralizerAlgebra P, rhoConv P b * u - u * rhoConv P b = (a : k) • u ∧
      ∀ (V : FDComod k O) [Simple V] (χ : X), FDComod.weightSpace P.torus V χ ≠ ⊥ →
        χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) →
          FDComod.act f.ofConv V = FDComod.act u.ofConv V := by
  obtain ⟨u, hu, hdeg, -, h⟩ := exists_centralizerAlgebra_forall_act_eq hO hR a f.ofConv
    (hf.degree.trans (congrArg (· • f) (Int.cast_natCast a)))
    ((forall_commute_slice_iff _ _).1 hf.commute) x₀
  exact ⟨u, hu, hdeg, h⟩

include hO hR hφ in
/-- **Every centralising functional is in the range.** -/
theorem exists_lof_eq_of_split [∀ a, Module.Finite k (A a)]
    (hrange : centralizerAlgebra P ≤ φ.range)
    (T₀ : TopFamily.{u, v} P b) (hsimple : ∀ q n, Simple (T₀.obj q n))
    {a : ℕ} (hsplit : ∀ (Q : Finset T₀.Idx) (n : ℕ) (y : T₀.Idx → A a), ∃ z : A a, ∀ q ∈ Q,
      FDComod.act (φ (DirectSum.lof k ℕ A a z)).ofConv (T₀.obj q n) (T₀.vec q n) =
        FDComod.act (φ (DirectSum.lof k ℕ A a (y q))).ofConv (T₀.obj q n) (T₀.vec q n))
    {f : WithConv (O →ₗ[k] k)} (hf : IsCentralising P b a f) :
    ∃ x, φ (DirectSum.lof k ℕ A a x) = f := by
  classical
  let val (q n) : WithConv (O →ₗ[k] k) →ₗ[k] T₀.obj q n :=
    LinearMap.applyₗ (T₀.vec q n) ∘ₗ (T₀.obj q n).toRightComodule.convAction.toLinearMap
  have hact {g : WithConv (O →ₗ[k] k)} (hg : IsCentralising P b a g) (x₀ : X) :
      ∃ u ∈ centralizerAlgebra P, ∀ (V : FDComod k O) [Simple V] (χ : X),
        FDComod.weightSpace P.torus V χ ≠ ⊥ →
          χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) →
            FDComod.act g.ofConv V = FDComod.act u.ofConv V := by
    obtain ⟨u, hu, -, h⟩ := hg.exists_act_eq hO hR x₀
    exact ⟨u, hu, h⟩
  have hdown {g g' : WithConv (O →ₗ[k] k)} (hg : IsCentralising P b a g)
      (hg' : IsCentralising P b a g') {q M N} (h : val q M g = val q M g') (hN : N ≤ M) :
      val q N g = val q N g' := by
    refine sub_eq_zero.1 ((map_sub (val q N) g g').symm.trans ?_)
    exact T₀.apply_eq_zero_of_le hO hR (T := fun V => FDComod.act (g - g').ofConv V)
      (FDComod.act_comm (g - g').ofConv) (hact (hg.sub hg'))
      ((map_sub (val q M) g g').trans (sub_eq_zero.2 h)) hN
  -- a class with the values of `f` on finitely many vectors
  have hlift (Q : Finset T₀.Idx) (n : ℕ) : ∃ z : A a, ∀ q ∈ Q,
      val q n (φ (DirectSum.lof k ℕ A a z)) = val q n f := by
    choose u hu hdeg hfu using fun q => hf.exists_act_eq hO hR (T₀.base q)
    choose y hy using fun q => exists_lof_eq hφ (hrange (hu q)) (hdeg q)
    obtain ⟨z, hz⟩ := hsplit Q n y
    refine ⟨z, fun q hq => (hz q hq).trans ?_⟩
    have := hsimple q n
    rw [hy]
    by_cases h0 : T₀.vec q n = 0
    · have h (g : WithConv (O →ₗ[k] k)) : FDComod.act g.ofConv (T₀.obj q n) (T₀.vec q n) = 0 := by
        rw [h0, map_zero]
      exact (h _).trans (h _).symm
    · exact LinearMap.congr_fun (hfu q (T₀.obj q n) (T₀.base q + n • T₀.ν)
        ((Submodule.ne_bot_iff _).2 ⟨_, T₀.vec_mem q n, h0⟩) (by
          rw [add_sub_cancel_left]
          exact nsmul_mem T₀.mem_closure n)).symm _
  let L := DirectSum.lof k ℕ A a
  let K (p : Finset T₀.Idx × ℕ) : Submodule k (A a) :=
    ⨅ q ∈ p.1, LinearMap.ker (val q p.2 ∘ₗ φ.toLinearMap ∘ₗ L)
  have hK {p : Finset T₀.Idx × ℕ} {x y : A a} :
      x - y ∈ K p ↔ ∀ q ∈ p.1, val q p.2 (φ (L x)) = val q p.2 (φ (L y)) := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, sub_eq_zero]
    rfl
  obtain ⟨_, ⟨⟨Q, n⟩, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range K) (Set.range_nonempty K)
  obtain ⟨x, hx⟩ := hlift Q n
  have hxf (q m) : val q m (φ (L x)) = val q m f := by
    obtain ⟨z, hz⟩ := hlift (insert q Q) (max m n)
    have hle : K (insert q Q, max m n) ≤ K (Q, n) := fun y hy => by
      rw [← sub_zero y, hK] at hy ⊢
      exact fun q' hq' => hdown (hφ a y) (hφ a 0) (hy q' (Finset.mem_insert_of_mem hq'))
        (le_max_right _ _)
    have hxz : x - z ∈ K (insert q Q, max m n) := by
      rw [eq_of_le_of_not_lt hle (hmin _ ⟨_, rfl⟩), hK]
      exact fun q' hq' => (hx q' hq').trans
        (hdown (hφ a z) hf (hz q' (Finset.mem_insert_of_mem hq')) (le_max_right _ _)).symm
    exact hdown (hφ a x) hf ((hK.1 hxz q (Finset.mem_insert_self _ _)).trans
      (hz q (Finset.mem_insert_self _ _))) (le_max_left _ _)
  refine ⟨x, sub_eq_zero.1 (ofConv_injective (FDComod.act_injective fun V => ?_))⟩
  refine (T₀.eq_zero_of_forall_apply_eq_zero hO hR
    (T := fun V => FDComod.act (φ (L x) - f).ofConv V) (FDComod.act_comm _)
    (hact ((hφ a x).sub hf)) (fun q n => (map_sub (val q n) _ _).trans (sub_eq_zero.2 (hxf q n)))
    V).trans ?_
  exact (map_zero V.toRightComodule.convAction).symm

end FurtherNotions.PrimitiveClass

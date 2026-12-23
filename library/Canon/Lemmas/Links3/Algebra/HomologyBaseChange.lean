import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.SingularHomology.CoefficientChange
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Base change of the homology of integral chain complexes

Let `C` be a complex of abelian groups, `C'` a complex of modules over a commutative ring `K`, and
`θ : C → C'` additive maps which commute with the differentials and exhibit every term of `C'` as
the base change of the term of `C` to `K`. If the differential which leaves degree `n` is a split
map, the induced map `H_n(C) → H_n(C')` exhibits `H_n(C')` as the base change of `H_n(C)`. For
complexes of free abelian groups the differential `C_{n+1} → C_n` is split when `H_n(C)` is free.

## Main results

* `Published3.Links.homologyIntMap`: the map induced on homology.
* `Published3.Links.isBaseChange_homologyIntMap`: it is a base change for split differentials.
* `Published3.Links.exists_splitting_d`, `Published3.Links.exists_splitting_d_next`: differentials
  of free complexes which are split.
* `Published3.Links.free_of_exact_of_retraction`: quotients of free modules which are free.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Published3.Links

variable {K : Type} [CommRing K] {C : ChainComplex (ModuleCat.{0} ℤ) ℕ}
  {C' : ChainComplex (ModuleCat.{0} K) ℕ} (θ : ∀ n, C.X n →ₗ[ℤ] C'.X n)
  (hθ : ∀ (n : ℕ) (x : C.X (n + 1)),
    θ n ((C.d (n + 1) n).hom x) = (C'.d (n + 1) n).hom (θ (n + 1) x))

/-- The map `H_n(C) → H_n(C')` induced by additive maps `θ` which commute with the differentials,
from a complex of abelian groups to a complex of modules over a ring: the class of a cycle `x` goes
to the class of `θ x`. -/
def homologyIntMap (n : ℕ) : C.homology n →ₗ[ℤ] C'.homology n where
  __ := homologyAddMap (fun n => (θ n).toAddMonoidHom) hθ n
  map_smul' c x := map_intCast_smul (homologyAddMap (fun n => (θ n).toAddMonoidHom) hθ n) ℤ ℤ c x

/-- The induced map on homology sends the class of a cycle to the class of its image. -/
theorem homologyIntMap_cycleClass (n : ℕ) (x : C.X n) (hx : IsCycle ℤ C n x) :
    homologyIntMap θ hθ n (cycleClass ℤ C n x) = cycleClass K C' n (θ n x) :=
  homologyAddMap_cycleClass (fun n => (θ n).toAddMonoidHom) hθ n x hx

include hθ in
/-- The maps `θ` commute with the differentials between any two degrees. -/
theorem map_d_eq_d_map (i j : ℕ) (x : C.X i) :
    θ j ((C.d i j).hom x) = (C'.d i j).hom (θ i x) := by
  by_cases h : j + 1 = i
  · subst h
    exact hθ j x
  · rw [C.shape i j h, C'.shape i j h]
    exact map_zero (θ j)

/-- **Homology and base change.** If `θ` exhibits the terms of `C'` as base changes of the terms of
`C`, and the differential which leaves degree `n` of `C` is split, then `H_n(C')` is the base
change of `H_n(C)`. -/
theorem isBaseChange_homologyIntMap (hb : ∀ n, IsBaseChange K (θ n)) (n m : ℕ)
    (hm : (ComplexShape.down ℕ).next n = m) (s : C.X m →ₗ[ℤ] C.X n)
    (hs : ∀ x, (C.d n m).hom (s ((C.d n m).hom x)) = (C.d n m).hom x) :
    IsBaseChange K (homologyIntMap θ hθ n) := by
  have hZ (x : C.X n) : IsCycle ℤ C n x ↔ (C.d n m).hom x = 0 := by subst hm; rfl
  have hZ' (x : C'.X n) : IsCycle K C' n x ↔ (C'.d n m).hom x = 0 := by subst hm; rfl
  let e : C.X n →ₗ[ℤ] C.X n := LinearMap.id - s ∘ₗ (C.d n m).hom
  have e_apply (x : C.X n) : e x = x - s ((C.d n m).hom x) := rfl
  have he (x : C.X n) : IsCycle ℤ C n (e x) := by
    rw [hZ, e_apply, map_sub, hs, sub_self]
  have he' (x : C.X n) (hx : IsCycle ℤ C n x) : e x = x := by
    rw [e_apply, (hZ x).1 hx, map_zero, sub_zero]
  -- the cycles of `C'` are combinations of the images of cycles of `C`
  have key (x' : C'.X n) (hx' : IsCycle K C' n x') : (hb n).lift (θ n ∘ₗ e) x' = x' := by
    have h1 : (hb n).lift (θ n ∘ₗ e) = LinearMap.id -
        (hb m).lift (θ n ∘ₗ s) ∘ₗ (C'.d n m).hom := by
      refine (hb n).algHom_ext _ _ fun x => ?_
      rw [(hb n).lift_eq, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        ← map_d_eq_d_map θ hθ, (hb m).lift_eq]
      exact map_sub (θ n) x (s ((C.d n m).hom x))
    rw [h1, LinearMap.sub_apply, LinearMap.comp_apply, (hZ' x').1 hx', map_zero, sub_zero]
    rfl
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g => ?_
  let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup K
  let G : C.X n →ₗ[ℤ] Q := g ∘ₗ cycleClassHom ℤ C n ∘ₗ
    (e.codRestrict (LinearMap.ker (C.sc n).g.hom) he)
  have hG (x : C.X n) (hx : IsCycle ℤ C n x) : G x = g (cycleClass ℤ C n x) := by
    rw [cycleClass_eq_cycleClassHom ℤ n x hx]
    exact congrArg (fun y => g (cycleClassHom ℤ C n y)) (Subtype.ext (he' x hx))
  let G' : C'.X n ⟶ ModuleCat.of K Q := ModuleCat.ofHom ((hb n).lift G)
  have hG' : C'.d (n + 1) n ≫ G' = 0 := by
    refine ModuleCat.hom_ext ((hb (n + 1)).algHom_ext _ _ fun y => ?_)
    change (hb n).lift G ((C'.d (n + 1) n).hom (θ (n + 1) y)) = 0
    rw [← hθ, (hb n).lift_eq, hG _ (isCycle_d ℤ n y), cycleClass_d, map_zero]
  have hcycle (x : C.X n) (hx : IsCycle ℤ C n x) : IsCycle K C' n (θ n x) :=
    hx.map_addMonoidHom (fun n => (θ n).toAddMonoidHom) hθ
  refine ⟨(homologyDesc K n G' hG').hom, LinearMap.ext fun z => ?_, fun g' hg' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ n z
    change (homologyDesc K n G' hG').hom (homologyIntMap θ hθ n (cycleClass ℤ C n x)) = _
    rw [homologyIntMap_cycleClass θ hθ n x hx, homologyDesc_cycleClass K n G' hG' _ (hcycle x hx)]
    exact ((hb n).lift_eq G x).trans (hG x hx)
  · let E : C'.X n →ₗ[K] C'.X n := (hb n).lift (θ n ∘ₗ e)
    have hE (y : C'.X n) : IsCycle K C' n (E y) := by
      have h2 : (C'.d n m).hom ∘ₗ E = 0 := by
        refine (hb n).algHom_ext _ _ fun x => ?_
        rw [LinearMap.comp_apply, (hb n).lift_eq]
        exact (hZ' _).1 (hcycle _ (he x))
      exact (hZ' _).2 (LinearMap.congr_fun h2 y)
    let P : C'.X n →ₗ[K] C'.homology n := cycleClassHom K C' n ∘ₗ
      E.codRestrict (LinearMap.ker (C'.sc n).g.hom) hE
    have hP (y : C'.X n) : P y = cycleClass K C' n (E y) :=
      (cycleClass_eq_cycleClassHom K n _ (hE y)).symm
    have h3 : g' ∘ₗ P = (hb n).lift G := by
      refine (hb n).algHom_ext _ _ fun x => ?_
      have h4 := LinearMap.congr_fun hg' (cycleClass ℤ C n (e x))
      change g' (homologyIntMap θ hθ n (cycleClass ℤ C n (e x))) = _ at h4
      rw [homologyIntMap_cycleClass θ hθ n _ (he x), ← hG _ (he x)] at h4
      rw [(hb n).lift_eq, LinearMap.comp_apply, hP, (hb n).lift_eq]
      refine h4.trans ?_
      rw [hG _ (he x), cycleClass_eq_cycleClassHom ℤ n _ (he x)]
      rfl
    refine LinearMap.ext fun z => ?_
    obtain ⟨x', hx', rfl⟩ := exists_cycleClass K n z
    rw [homologyDesc_cycleClass K n G' hG' x' hx']
    refine Eq.trans ?_ (LinearMap.congr_fun h3 x')
    rw [LinearMap.comp_apply, hP, key x' hx']

/-- **Split differentials.** In a complex of free modules over a principal ideal domain the
differential that enters degree `n` is split when the homology in degree `n` is free. -/
theorem exists_splitting_d {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {C : ChainComplex (ModuleCat.{0} R) ℕ} (hfree : ∀ i, Module.Free R (C.X i)) (n : ℕ)
    (hH : Module.Free R (C.homology n)) :
    ∃ s : C.X n →ₗ[R] C.X (n + 1), ∀ x : C.X (n + 1),
      (C.d (n + 1) n).hom (s ((C.d (n + 1) n).hom x)) = (C.d (n + 1) n).hom x := by
  have := hfree n
  have : Module.Free R (C.sc n).X₃ := hfree _
  have := Submodule.free_of_free_of_isPrincipalIdealRing (LinearMap.range (C.d (n + 1) n).hom)
  -- a section `t` of the differential over the boundaries, and `j` of the classes of cycles
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (C.d (n + 1) n).hom.rangeRestrict
    LinearMap.id (C.d (n + 1) n).hom.surjective_rangeRestrict
  obtain ⟨j, hj⟩ := Module.projective_lifting_property (cycleClassHom R C n) LinearMap.id
    fun z => by
      obtain ⟨x, hx, rfl⟩ := exists_cycleClass R n z
      exact ⟨⟨x, hx⟩, (cycleClass_eq_cycleClassHom R n x hx).symm⟩
  let i : LinearMap.ker (C.sc n).g.hom →ₗ[R] C.X n := (LinearMap.ker (C.sc n).g.hom).subtype
  have hB (z : LinearMap.ker (C.sc n).g.hom) :
      (i ∘ₗ (LinearMap.id - j ∘ₗ cycleClassHom R C n)) z ∈
        LinearMap.range (C.d (n + 1) n).hom := by
    have h0 : cycleClassHom R C n (z - j (cycleClassHom R C n z)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hj _).symm
    exact exists_d_eq_of_cycleClass_eq_zero R n _ (z - j (cycleClassHom R C n z)).2
      ((cycleClass_eq_cycleClassHom R n _ _).trans h0)
  let q : LinearMap.ker (C.sc n).g.hom →ₗ[R] LinearMap.range (C.d (n + 1) n).hom :=
    (i ∘ₗ (LinearMap.id - j ∘ₗ cycleClassHom R C n)).codRestrict _ hB
  obtain ⟨s, hs⟩ := LinearMap.exists_comp_subtype_eq_of_free (C.sc n).g.hom (t ∘ₗ q)
  refine ⟨s, fun x => ?_⟩
  have h1 := LinearMap.congr_fun hs ⟨(C.d (n + 1) n).hom x, isCycle_d R n x⟩
  have h2 : cycleClassHom R C n ⟨(C.d (n + 1) n).hom x, isCycle_d R n x⟩ = 0 :=
    (cycleClass_eq_cycleClassHom R n _ _).symm.trans (cycleClass_d R n x)
  have h3 : (q ⟨(C.d (n + 1) n).hom x, isCycle_d R n x⟩ : C.X n) = (C.d (n + 1) n).hom x := by
    change i (_ - j (cycleClassHom R C n _)) = _
    rw [h2, map_zero, sub_zero]
    rfl
  refine (congrArg (C.d (n + 1) n).hom h1).trans (Eq.trans ?_ h3)
  exact congrArg Subtype.val (LinearMap.congr_fun ht (q _))

/-- In a complex of free abelian groups whose homology in the degree below `n` is free, the
differential that leaves degree `n` is split. -/
theorem exists_splitting_d_next (hfree : ∀ i, Module.Free ℤ (C.X i)) (n : ℕ)
    (h : ∀ m, m + 1 = n → Module.Free ℤ (C.homology m)) :
    ∃ (m : ℕ) (_ : (ComplexShape.down ℕ).next n = m) (s : C.X m →ₗ[ℤ] C.X n),
      ∀ x, (C.d n m).hom (s ((C.d n m).hom x)) = (C.d n m).hom x := by
  cases n with
  | zero =>
    refine ⟨0, by simp, 0, fun x => ?_⟩
    rw [C.shape 0 0 (by simp)]
    rfl
  | succ m => exact ⟨m, by simp, exists_splitting_d hfree m (h m rfl)⟩

/-- The quotient of a free module over a principal ideal domain by a submodule onto which it
retracts is free. -/
theorem free_of_exact_of_retraction {R M N P : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M]
    [Module R N] [Module R P] [Module.Free R N] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (r : N →ₗ[R] M)
    (hr : ∀ x, r (f x) = x) : Module.Free R P := by
  have := Submodule.free_of_free_of_isPrincipalIdealRing (LinearMap.ker r)
  refine Module.Free.of_equiv (LinearEquiv.ofBijective (g.domRestrict (LinearMap.ker r))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_, fun y => ?_⟩)
  · obtain ⟨y, hy⟩ := (hfg x.1).1 hx
    have h1 : r x.1 = 0 := x.2
    rw [← hy, hr] at h1
    rw [← hy, h1, map_zero]
    rfl
  · obtain ⟨x, rfl⟩ := hg y
    refine ⟨⟨x - f (r x), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hr, sub_self]
    · change g (x - f (r x)) = g x
      rw [map_sub, (hfg _).2 ⟨_, rfl⟩, sub_zero]

end Published3.Links

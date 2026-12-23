import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.DFinsupp
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Multilinear maps on quotients of free modules

A function of several generators extends to a multilinear map on quotients of the free modules, if
in each variable it respects the relations.

## Main results

* `MultilinearMap.exists_of_relations`: this extension.
* `MultilinearMap.ext_of_generators`: it is unique.
-/

open Function

namespace MultilinearMap

variable {R A P : Type*} [CommRing R] [Finite A] [AddCommGroup P] [Module R P]

/-- A multilinear map that vanishes on submodules in each variable is one on the quotients. -/
theorem exists_quotient {M : A → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
    (N : ∀ a, Submodule R (M a)) (f : MultilinearMap R M P)
    (h : ∀ v a, v a ∈ N a → f v = 0) :
    ∃ g : MultilinearMap R (fun a => M a ⧸ N a) P, ∀ v, g (fun a => (N a).mkQ (v a)) = f v := by
  classical
  cases nonempty_fintype A
  have key : ∀ v w : ∀ a, M a, (∀ a, (N a).mkQ (v a) = (N a).mkQ (w a)) → f v = f w := by
    intro v w hvw
    suffices hs : ∀ s : Finset A, f v = f (s.piecewise w v) by simpa using hs Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h0 := h (update (s.piecewise w v) a (v a - w a)) a (by
        rw [update_self]
        exact (Submodule.Quotient.eq _).1 (hvw a))
      rw [f.map_update_sub, sub_eq_zero] at h0
      rw [ih, Finset.piecewise_insert, ← h0, update_eq_self_iff.2]
      simp [ha]
  have hout : ∀ (a : A) (x : M a ⧸ N a), (N a).mkQ x.out = x := fun a x => Quotient.out_eq' x
  have hupd : ∀ [DecidableEq A] (m : ∀ a, M a ⧸ N a) (a : A) (x : M a),
      (f fun b => (update m a ((N a).mkQ x) b).out) = f (update (fun b => (m b).out) a x) :=
    fun m a x => key _ _ fun b => by
      rw [hout]
      rcases eq_or_ne b a with rfl | hb
      · simp
      · simp [hb, hout]
  refine ⟨⟨fun m => f fun a => (m a).out, fun m a x y => ?_, fun m a c x => ?_⟩, fun v =>
    key _ _ fun a => hout _ _⟩
  · obtain ⟨x, rfl⟩ := (N a).mkQ_surjective x
    obtain ⟨y, rfl⟩ := (N a).mkQ_surjective y
    rw [← map_add, hupd, hupd, hupd, f.map_update_add]
  · obtain ⟨x, rfl⟩ := (N a).mkQ_surjective x
    rw [← map_smul, hupd, hupd, f.map_update_smul]

/-- **Multilinear maps on modules with generators and relations**: a function of several generators
extends if in each variable it respects the relations. -/
theorem exists_of_relations {X : A → Type*} (N : ∀ a, Submodule R (X a →₀ R)) (f : (∀ a, X a) → P)
    (h : ∀ [DecidableEq A] (F : ∀ a, X a) (a : A), ∀ r ∈ N a,
      Finsupp.linearCombination R (fun x => f (update F a x)) r = 0) :
    ∃ g : MultilinearMap R (fun a => (X a →₀ R) ⧸ N a) P,
      ∀ F, (g fun a => (N a).mkQ (Finsupp.single (F a) 1)) = f F := by
  classical
  cases nonempty_fintype A
  let e : MultilinearMap R (fun a => X a →₀ R) P :=
    (fromDFinsuppEquiv X R fun F => MultilinearMap.mkPiRing R A (f F)).compLinearMap
      fun a => (finsuppLequivDFinsupp R).toLinearMap
  have he : ∀ F : ∀ a, X a, (e fun a => Finsupp.single (F a) 1) = f F := fun F => by
    simp [e, finsuppLequivDFinsupp_apply_apply]
  have key : ∀ (F : ∀ a, X a) (a : A) (r : X a →₀ R),
      e (update (fun b => Finsupp.single (F b) 1) a r) =
        Finsupp.linearCombination R (fun x => f (update F a x)) r := fun F a r => by
    refine LinearMap.congr_fun (f := e.toLinearMap (fun b => Finsupp.single (F b) 1) a)
      (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_) r
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, toLinearMap_apply,
      Finsupp.linearCombination_single, one_smul]
    rw [← he]
    refine congrArg e (funext fun b => ?_)
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [hb]
  obtain ⟨g, hg⟩ := exists_quotient N e fun v a hv => by
    by_cases h0 : v a = 0
    · exact e.map_coord_zero a h0
    obtain ⟨x, -⟩ := Finsupp.ne_iff.1 h0
    have hz : e.domDomRestrict (· ≠ a) (fun b => v b) = 0 :=
      Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun F' => by
        let F : ∀ b, X b := fun b => if hb : b ≠ a then F' ⟨b, hb⟩ else (not_not.1 hb) ▸ x
        refine (congrArg e (funext fun b => ?_)).trans ((key F a (v a)).trans (h F a _ hv))
        rcases eq_or_ne b a with rfl | hb
        · simp
        · simp [hb, F]
    simpa using DFunLike.congr_fun hz fun b : {b // b ≠ a} => v b
  exact ⟨g, fun F => (hg _).trans (he F)⟩

/-- Multilinear maps on modules with generators and relations are equal if they are equal on the
generators. -/
theorem ext_of_generators {X : A → Type*} {N : ∀ a, Submodule R (X a →₀ R)}
    {g g' : MultilinearMap R (fun a => (X a →₀ R) ⧸ N a) P}
    (h : ∀ F : ∀ a, X a, (g fun a => (N a).mkQ (Finsupp.single (F a) 1)) =
      g' fun a => (N a).mkQ (Finsupp.single (F a) 1)) : g = g' := by
  have key : g.compLinearMap (fun a => (N a).mkQ) = g'.compLinearMap fun a => (N a).mkQ :=
    Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun F => by simpa using h F
  ext v
  choose w hw using fun a => (N a).mkQ_surjective (v a)
  obtain rfl : (fun a => (N a).mkQ (w a)) = v := funext hw
  exact DFunLike.congr_fun key w

end MultilinearMap

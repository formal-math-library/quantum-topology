/-
The annuli with too few dots are no consequence of the other relations of cabled homology.
-/
import Canon.Lemmas.Lasagna.CablingSystem.Colimit

/-!
# Necessity of the relators of annuli with fewer dots

Let a cabling system have its operators: dotted annuli `U`, bare annuli `B` and the sums `D` of
the dots on the copies directed like a component, with `D U = U D` and `D B = B D + U`.  After `D`
the classes of the cabled homology still respect the braids and the dotted annuli.  So if these
relations alone killed the bare annuli they would kill `U v` for every class `v`, that is `v`
itself.  So wherever the cabled homology is not zero, its quotient without the relators of fewer
dots is strictly larger.

## Main results

* `FloerLinks.CabledHomology.not_lowDotRelators_subset_span`: the relators are not redundant.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace FloerLinks.CabledHomology

attribute [local instance] optionOrder

universe v w

variable {R : Type w} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{v} R N} {T : Knot.Tube L} {α : Fin m → ℤ}

/-- The homology of one cable in the sum over the cables of its class. -/
def cableInclusion (A : Theory.{v} R N) (T : Knot.Tube L) (k : Multiplicity α) :
    (⨁ d, A.space (cable T k.1) d) →ₗ[R] CableSum A T α :=
  DirectSum.toModule R (ℤ × ℤ) _ fun d => DirectSum.lof R (Multiplicity α × (ℤ × ℤ))
    (fun q => A.space (cable T q.1.1) q.2) (k, d)

/-- The inclusion on a homogeneous class. -/
theorem cableInclusion_of (k : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T k.1) d) :
    cableInclusion A T k (DirectSum.of (fun d => A.space (cable T k.1) d) d v) =
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, d) v := by
  rw [cableInclusion, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, DirectSum.lof_eq_of R]

/-- The class in the cabled homology of a symmetrised class of a cable. -/
def symClass (A : Theory.{v} R N) (T : Knot.Tube L) (k : Multiplicity α) :
    SymmetrizedCable A T k.1 →ₗ[R] CabledHomology A T α :=
  Submodule.liftQ _
    ((show CableSum A T α →ₗ[R] CabledHomology A T α from
        Submodule.mkQ (Submodule.span R (cabledRelators A T α))).comp (cableInclusion A T k))
    (by
      rw [Submodule.span_le]
      rintro r ⟨b, E, d, v, hE, rfl⟩
      refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
      rw [map_sub, cableInclusion_of, cableInclusion_of]
      exact Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hE, rfl⟩))

/-- The class of the symmetrised class of a homogeneous class. -/
theorem symClass_mk_of (k : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T k.1) d) :
    symClass A T k (SymmetrizedCable.mk A T k.1 (DirectSum.of _ d v)) =
      Lasagna.CabledHomology.mk k.1 k.2 d v :=
  congrArg (Submodule.mkQ (Submodule.span R (cabledRelators A T α))) (cableInclusion_of k d v)

/-- Maps of a symmetrised cable that agree on homogeneous classes are equal. -/
theorem symmetrized_ext {k : (Fin m → ℕ) × (Fin m → ℕ)} {M : Type*} [AddCommGroup M] [Module R M]
    {f f' : SymmetrizedCable A T k →ₗ[R] M}
    (h : ∀ d v, f (SymmetrizedCable.mk A T k (DirectSum.of _ d v)) =
      f' (SymmetrizedCable.mk A T k (DirectSum.of _ d v))) : f = f' :=
  LinearMap.ext fun z => symmetrizedCable_induction (P := fun z => f z = f' z)
    ((map_zero f).trans (map_zero f').symm) (fun a b ha hb => by rw [map_add, map_add, ha, hb]) h z

variable (O : CablingOperators A T)

/-- A dotted annulus keeps a class. -/
theorem symClass_born (k : Multiplicity α) (i : Fin m) :
    (symClass A T (k.addPair i)).comp (O.born i k.1) = symClass A T k := by
  obtain ⟨E, x, hx, hE, hf⟩ := O.isAnnulusMap_born i k.1
  refine symmetrized_ext fun d v => ?_
  refine (congrArg (symClass A T (k.addPair i)) (hf d v)).trans
    ((symClass_mk_of (k.addPair i) _ _).trans ?_)
  exact ((Submodule.Quotient.eq (Submodule.span R (cabledRelators A T α))).2
    (Submodule.subset_span (Or.inr (Or.inl ⟨k, i, E, x, d, v, hx, hE, rfl⟩)))).symm.trans
      (symClass_mk_of k d v).symm

/-- The sum of dots moves through a bare annulus at the cost of the dotted one. -/
theorem dot_bare_apply (i : Fin m) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (z : SymmetrizedCable A T k) :
    O.dot i (addPair k i) (O.bare i k z) = O.bare i k (O.dot i k z) + O.born i k z := by
  have h := LinearMap.congr_fun (O.dot_bare i i) (DirectSum.of _ k z)
  simp only [if_pos, LinearMap.add_apply, Module.End.mul_apply, raiseMap_of, levelMap_of,
    ← map_add] at h
  exact DirectSum.of_injective (β := fun l => SymmetrizedCable A T l) _ h

/-- **The relators of annuli with fewer dots are not redundant.**  In a cabling system with
operators whose bare annuli along the `i`-th component are annuli with fewer dots, they lie in
the span of the relators of the braids and of the dotted annuli only if the cabled homology is
zero. -/
theorem not_lowDotRelators_subset_span (i : Fin m)
    (hbare : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (d : ℤ × ℤ) (v : A.space (cable T k) d),
      ∃ (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
          (cable T (addPair k i))) (j : ℤ) (y : A.space roundUnknot (0, j)),
        j < (N : ℤ) - 1 ∧ E.IsDottedAnnulus T i ∧
          O.bare i k (SymmetrizedCable.mk A T k (DirectSum.of _ d v)) =
            SymmetrizedCable.mk A T (addPair k i)
              (DirectSum.of (fun p => A.space (cable T (addPair k i)) p)
                (E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
                (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d) fun b =>
                  match b with
                  | none => y
                  | some () => v)))
    [Nontrivial (Lasagna.CabledHomology A T α)] :
    ¬ lowDotRelators A T α ⊆
      Submodule.span R (braidRelators A T α ∪ annulusRelators A T α) := by
  intro hsub
  let g : CableSum A T α →ₗ[R] Lasagna.CabledHomology A T α :=
    DirectSum.toModule R _ _ fun q => (symClass A T q.1).comp ((O.dot i q.1.1).comp
      ((SymmetrizedCable.mk A T q.1.1).comp
        (DirectSum.lof R (ℤ × ℤ) (fun d => A.space (cable T q.1.1) d) q.2)))
  have hg : ∀ (k : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
      g (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, d) v) =
        symClass A T k (O.dot i k.1 (SymmetrizedCable.mk A T k.1 (DirectSum.of _ d v))) := by
    intro k d v
    simp only [g, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply]
  have hdot : ∀ (l : Fin m) (k : Multiplicity α) (z : SymmetrizedCable A T k.1),
      symClass A T (k.addPair l) (O.dot i (k.addPair l).1 (O.born l k.1 z)) =
        symClass A T k (O.dot i k.1 z) := by
    intro l k z
    have h := LinearMap.congr_fun (O.dot_born i l).eq (DirectSum.of _ k.1 z)
    simp only [Module.End.mul_apply, raiseMap_of, levelMap_of] at h
    exact (congrArg (symClass A T (k.addPair l))
      (DirectSum.of_injective (β := fun n => SymmetrizedCable A T n) _ h)).trans
      (LinearMap.congr_fun (symClass_born O k l) _)
  have hker : Submodule.span R (braidRelators A T α ∪ annulusRelators A T α) ≤
      LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro r (⟨k, b, E, d, v, hE, rfl⟩ | ⟨k, l, E, x, d, v, hx, hE, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hg, hg, sub_eq_zero]
      refine congrArg (fun z => symClass A T k (O.dot i k.1 z)) ?_
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, E, d, v, hE, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hg, sub_eq_zero, ← hdot l k,
        ← O.eq_born l k.1 E x hx hE d v]
      exact (hg (k.addPair l) _ _).symm
  have hlow : ∀ k : Multiplicity α,
      (symClass A T (k.addPair i)).comp (O.bare i k.1) = 0 ∧
        ((symClass A T (k.addPair i)).comp (O.dot i (k.addPair i).1)).comp (O.bare i k.1) = 0 := by
    intro k
    constructor <;> refine symmetrized_ext fun d v => ?_ <;>
      obtain ⟨E, j, y, hj, hE, he⟩ := hbare k.1 d v
    · exact (congrArg (symClass A T (k.addPair i)) he).trans ((symClass_mk_of (k.addPair i) _ _).trans
        ((Submodule.Quotient.mk_eq_zero _).2
          (Submodule.subset_span (Or.inr (Or.inr ⟨k, i, E, j, y, d, v, hj, hE, rfl⟩)))))
    · exact (congrArg ((symClass A T (k.addPair i)).comp (O.dot i (k.addPair i).1)) he).trans
        ((hg (k.addPair i) _ _).symm.trans
          (LinearMap.mem_ker.1 (hker (hsub ⟨k, i, E, j, y, d, v, hj, hE, rfl⟩))))
  have hzero : ∀ (k : Multiplicity α) (z : SymmetrizedCable A T k.1), symClass A T k z = 0 := by
    intro k z
    have h1 := (congrArg (symClass A T (k.addPair i)) (dot_bare_apply O i k.1 z)).symm.trans
      (LinearMap.congr_fun (hlow k).2 z)
    have h2 := (map_add (symClass A T (k.addPair i)) (O.bare i k.1 (O.dot i k.1 z))
      (O.born i k.1 z)).symm.trans h1
    refine (LinearMap.congr_fun (symClass_born O k i) z).symm.trans ?_
    refine ((zero_add _).symm.trans ?_).trans h2
    exact congrArg (· + symClass A T (k.addPair i) (O.born i k.1 z))
      (LinearMap.congr_fun (hlow k).1 (O.dot i k.1 z)).symm
  refine not_subsingleton (Lasagna.CabledHomology A T α) (subsingleton_of_forall_eq 0 fun x => ?_)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using DirectSum.induction_on with
  | zero => exact Submodule.Quotient.mk_zero _
  | of q v =>
    obtain ⟨k, d⟩ := q
    exact (symClass_mk_of k d v).symm.trans (hzero k _)
  | add a b ha hb =>
    exact (Submodule.Quotient.mk_add _).trans
      ((congrArg₂ (· + ·) ha hb).trans (add_zero _))

end FloerLinks.CabledHomology

end

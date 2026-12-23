/-
The irreducible tilting modules of nonzero quantum dimension.
-/
import Canon.Lemmas.Tilting.Character.Alcove
import Canon.Lemmas.Tilting.Spine.Criterion
import Canon.ReshetikhinTuraev.Tilting.Proofs.LevelQuotient

/-!
# The irreducible modules of nonzero quantum dimension

At `q = exp (πi / (m (k + h)))` the simple objects of the truncated category of a quantum group are
the irreducible tilting modules of nonzero quantum dimension.  They are the indecomposable tilting
modules whose highest weights lie in the alcove of level `k`.

## Main results

* `FurtherProofs.AlekseevSchomerus.irreducible_dim_ne_zero_iff`: this description.
-/

open QuantumGroup CategoryTheory MonoidalCategory Tilting

namespace FurtherProofs.AlekseevSchomerus

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- An indecomposable tilting module whose highest weight lies in the alcove is irreducible. -/
theorem eq_bot_or_eq_top_of_isIndecomposableTilting (hC : C.IsSimple) (s : ℂˣ) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) (W : Submodule ℂ T.V)
    (hW : ∀ a, ∀ v ∈ W, T.ρ a v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hxd : C.IsDominant x := C.isDominant_of_mem_alcove hx
  have hsimple := eq_bot_or_eq_top_of_mem_alcove C s hC hx
  have ht := isTilting_weylModule_of_isSimple C (s ^ C.index) hC.1 hxd hsimple
  obtain ⟨i⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hC.1
    (isIndecomposableTilting_weylObj_of_isSimple C s hC.1 hxd ht hsimple) hT
  let E : WeylModule C ℂ (s ^ C.index) x ≃ₗ[ℂ] T.V :=
    (weylObjEquiv C s hC.1 hxd).trans (Hopf.FDRep.linearEquivOfIso i)
  have hE : ∀ a v, E (WeylModule.action C ℂ (s ^ C.index) x a v) = T.ρ a (E v) := fun a v => by
    have h := (Hopf.FDRep.isRepHom_linearEquivOfIso i).comp (isRepHom_weylObjEquiv C s hC.1 hxd)
    exact h.apply a v
  let N : Submodule (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))
      (WeylModule C ℂ (s ^ C.index) x) :=
    { carrier := {v | E v ∈ W}
      add_mem' := fun {a b} (ha : E a ∈ W) (hb : E b ∈ W) =>
        show E (a + b) ∈ W by rw [map_add]; exact W.add_mem ha hb
      zero_mem' := show E 0 ∈ W by rw [map_zero]; exact W.zero_mem
      smul_mem' := fun a v (hv : E v ∈ W) =>
        show E (WeylModule.action C ℂ (s ^ C.index) x a v) ∈ W by rw [hE]; exact hW a _ hv }
  refine (hsimple N).imp (fun h => (Submodule.eq_bot_iff _).2 fun v hv => ?_)
    fun h => Submodule.eq_top_iff'.2 fun v => ?_
  · have h1 : E.symm v ∈ N := show E (E.symm v) ∈ W by rwa [E.apply_symm_apply]
    rw [h, Submodule.mem_bot] at h1
    exact E.symm.map_eq_zero_iff.1 h1
  · have h1 : E (E.symm v) ∈ W := show E.symm v ∈ N from h ▸ Submodule.mem_top
    rwa [E.apply_symm_apply] at h1

/-- An irreducible tilting module is the indecomposable tilting module of a dominant weight. -/
theorem exists_isIndecomposableTilting (hC : C.IsFiniteType) (s : ℂˣ)
    {T : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))}
    (hT : isTilting C (s ^ C.index) T) (hn : Nontrivial T.V)
    (hirr : ∀ W : Submodule ℂ T.V, (∀ a, ∀ v ∈ W, T.ρ a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ x, C.IsDominant x ∧ IsIndecomposableTilting C (s ^ C.index) x T := by
  obtain ⟨x, hx, hmax⟩ := exists_maximal_weight_of_isFiniteType C (s ^ C.index) hC hT.1
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hx
  obtain ⟨hxd, f, hf, hfv⟩ :=
    isDominant_and_exists_isRepHom_weylModule_of_maximal C (s ^ C.index) hC hv hmax hv0
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    refine (hirr (LinearMap.range f) ?_).resolve_left fun h => hv0 ?_
    · rintro a _ ⟨w, rfl⟩
      exact ⟨_, hf.apply a w⟩
    · have h1 : v ∈ LinearMap.range f := ⟨_, hfv⟩
      rwa [h, Submodule.mem_bot] at h1
  refine ⟨x, hxd, hT, ⟨hn, fun e he => ?_⟩, hx, fun y hy =>
    WeylModule.sub_mem_closure_of_weightSpace_ne_bot C (s ^ C.index)
      (RestrictedUq.weightSpace_ne_bot_of_surjective hf hsurj
        (WeylModule.isTypeOne C ℂ (s ^ C.index) x) hy)⟩
  have hee : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  rcases hirr (LinearMap.ker e.1) (fun a v (hv : e.1 v = 0) => by
      rw [LinearMap.mem_ker, e.2.apply, hv, map_zero]) with h | h
  · refine Or.inr (Hopf.FDRep.hom_ext (LinearMap.ext fun w => ?_))
    exact LinearMap.ker_eq_bot.1 h (hee w)
  · refine Or.inl (Hopf.FDRep.hom_ext (LinearMap.ext fun w => ?_))
    exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)

/-- **The simple objects at a level.**  A tilting module is irreducible of nonzero quantum dimension
exactly if it is the indecomposable tilting module of a weight of the level. -/
theorem irreducible_dim_ne_zero_iff (hC : C.IsSimple) (k : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
    [(isTilting C (s ^ C.index)).IsMonoidal] (T : (isTilting C (s ^ C.index)).FullSubcategory) :
    (Nontrivial T.obj.V ∧ (∀ W : Submodule ℂ T.obj.V, (∀ a, ∀ v ∈ W, T.obj.ρ a v ∈ W) →
        W = ⊥ ∨ W = ⊤) ∧ PivotalCategoryB.dim T ≠ 0) ↔
      ∃ x ∈ C.levelWeights k, IsIndecomposableTilting C (s ^ C.index) x T.obj := by
  have hκ : C.dualCoxeterNumber ≤ k + C.dualCoxeterNumber := Nat.le_add_left _ _
  have hord := (Tilting.orderOf_of_eq_exp C hC hκ (s := s) (by rw [hs, Nat.cast_add])).2
  have hal := Tilting.alcove_lacingNumber_mul_eq_levelWeights C hC k
  rw [← hord] at hal
  have h0 : (0 : I → ℤ) ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)) := by
    rw [hord]
    exact hC.zero_mem_alcove (fun h => absurd (dvd_mul_right _ _) h)
      fun _ => by rw [Nat.mul_div_cancel_left _ hC.lacingNumber_pos]; exact hκ
  rw [← hal]
  constructor
  · rintro ⟨hn, hirr, hdim⟩
    obtain ⟨x, hxd, hx⟩ := exists_isIndecomposableTilting C hC.1 s T.property hn hirr
    exact ⟨x, (dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC _ h0 hxd T hx).1.1 hdim, hx⟩
  · rintro ⟨x, hx, hT⟩
    exact ⟨hT.2.1.1, eq_bot_or_eq_top_of_isIndecomposableTilting C hC s hx hT,
      dim_ne_zero_of_mem_alcove C s hC hx hT⟩

end FurtherProofs.AlekseevSchomerus

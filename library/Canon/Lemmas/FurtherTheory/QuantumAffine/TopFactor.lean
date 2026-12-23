/-
The composition factor of a tensor product of simple modules at its highest vector.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.FactorMonomial

/-!
# The composition factor at the highest vector

A highest vector `w` of a tensor product `W` of simple modules has a nonzero image in a quotient of
`W` in which it generates a simple submodule.  This composition factor has the highest weight and
the highest monomial of `W`.

## Main statement

* `FurtherTheory.exists_simple_highest`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace FurtherTheory

/-- In a Noetherian module every nonzero vector has a nonzero image in some quotient in which it
generates a simple submodule. -/
theorem exists_quotient_isSimpleModule_span {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] {w : M} (hw : w ≠ 0) :
    ∃ N : Submodule R M, w ∉ N ∧ IsSimpleModule R (Submodule.span R {N.mkQ w}) := by
  obtain ⟨N, hN, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := Submodule R M))
    {N | w ∉ N} ⟨⊥, by simpa using hw⟩
  refine ⟨N, hN, isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨?_, fun x hx u => ?_⟩⟩
  · exact ⟨⟨⟨N.mkQ w, Submodule.mem_span_singleton_self _⟩, 0, fun e => hN
      ((Submodule.Quotient.mk_eq_zero N).1 (congrArg Subtype.val e))⟩⟩
  · obtain ⟨v, hv⟩ := N.mkQ_surjective x
    have hwP : w ∈ (Submodule.span R {(x : M ⧸ N)}).comap N.mkQ := by
      by_contra hP
      refine hmax _ hP (lt_of_le_not_ge (fun n hn => ?_) fun hle => hx (Subtype.ext ?_))
      · simp [(Submodule.Quotient.mk_eq_zero N).2 hn]
      · rw [← hv]
        exact (Submodule.Quotient.mk_eq_zero N).2
          (hle (by simp [hv, Submodule.mem_span_singleton_self]))
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_comap.1 hwP)
    obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 u.2
    refine ⟨r' * r, Subtype.ext ?_⟩
    show (r' * r) • (x : M ⧸ N) = u
    rw [mul_smul, hr, hr']

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The simple composition factor at a highest vector of a tensor product of simple modules has the
same highest weight and highest monomial. -/
theorem exists_simple_highest (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (h : IsHighestMonomial C q W ω top) {w : W} (hw0 : w ≠ 0)
    (hw : w ∈ weightSpace C q W ω) :
    ∃ (W' S : TypeOneModule C q) (f : W →ₗ[QuantumAffine C q] W') (g : S →ₗ[QuantumAffine C q] W')
      (s : S), IsSimpleModule (QuantumAffine C q) S ∧ Function.Injective g ∧ s ≠ 0 ∧ g s = f w ∧
        s ∈ weightSpace C q S ω ∧ IsHighestMonomial C q S ω top := by
  have : IsNoetherian (QuantumAffine C q) W := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨N, hN, hS⟩ := exists_quotient_isSimpleModule_span (R := QuantumAffine C q) hw0
  obtain ⟨β, ω', hβ, hd⟩ :=
    GarsideBaxter.Transfer.exists_isHighestMonomial_factor hC hind hq hW h N _ hS
  set R := Submodule.span (QuantumAffine C q) {N.mkQ w}
  set S := (W.ofQuotient N).ofSubmodule hq R
  let s : S := (⟨N.mkQ w, Submodule.mem_span_singleton_self _⟩ : R)
  have hs0 : s ≠ 0 := fun e => hN ((Submodule.Quotient.mk_eq_zero N).1 (congrArg Subtype.val e))
  have hs : s ∈ weightSpace C q S ω := fun i => Subtype.ext <| by
    show k C q 1 i • N.mkQ w = ((qPow C q i ^ ω i : ℂˣ) : ℂ) • N.mkQ w
    rw [← map_smul, hw i, LinearMap.map_smul_of_tower]
  obtain ⟨ht, h1⟩ := hβ.2.1 ω ((Submodule.ne_bot_iff _).2 ⟨s, hs, hs0⟩)
  obtain ⟨h0, rfl⟩ := GarsideBaxter.Transfer.height_eq_zero hC hd h1
  have hβ0 : β.mapDomain Prod.fst = 0 := Finsupp.ext fun i => congrFun h0 i
  obtain rfl : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by
    rw [← Finsupp.degree_mapDomain Prod.fst, hβ0, map_zero])
  exact ⟨W.ofQuotient N, S, N.mkQ, R.subtype, s, hS, R.subtype_injective, hs0, rfl, hs, by
    simpa [aProduct] using hβ⟩

end FurtherTheory

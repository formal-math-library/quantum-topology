import Canon.Lemmas.KLR.K0.TailInduce
import Canon.Lemmas.KLR.Spanning
import Canon.Lemmas.KLR.Split
import Canon.Lemmas.KLR.TailCoefficient
import Canon.Lemmas.KLR.TailSimple
import Canon.Lemmas.KLR.TailUnique
import Canon.Lemmas.KTheory.ProjectiveCovers

/-!
# One step of the spanning theorem for the classes of the divided power sequences

Let `L b` be the graded simple modules of the Khovanov–Lauda–Rouquier algebra `R(ν' + n j)` up to
isomorphism and shift and `[P b]` the basis of `K₀(R(ν' + n j))` of their projective covers. For
a simple module `L b` in which some sequence ends in `j^n` and none in `j^(n+1)`, the tail of
`L b` is a shift of a graded simple module `L'` of `R(ν')`, and the module induced along
`a ↦ ι(a ⊗ ψ(e_{j,n}))` from the projective cover of `L'` has a class with coordinate a power of
`T` at `[P b]`, whose other nonzero coordinates are at simple modules in which some sequence ends
in `j^(n+1)`: by Frobenius reciprocity the coordinates count the morphisms from the projective
cover of `L'` to the shifts of the tails, and a graded simple module in which no sequence ends in
`j^(n+1)` is determined by its tail.

* `KLRAlgebra.K0.exists_mem_span_repr_eq`: the statement above, when the classes of the divided
  power sequences span `K₀(R(ν'))`; the class is then in their span.
-/

universe u v w

open scoped TensorProduct DirectSum
open CategoryTheory LaurentPolynomial

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [DecidableEq I] [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- **One step.** Let `L b` be a graded simple module over `R(ν' + n j)` in which some sequence
ends in `j^n` and none in `j^(n+1)`. There is a class `X` in the span of the classes of the
divided power sequences whose coordinate at `[P b]` is a power of `T`, and whose other nonzero
coordinates are at simple modules in which some sequence ends in `j^(n+1)`. -/
theorem K0.exists_mem_span_repr_eq (ν' : Multiset I) (j : I) (n : ℕ)
    (ih : ∀ y : K₀ c Q ν', DirectSum.of (K₀ c Q) ν' y ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)))
    {B : Type w} (L : B → GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I))))
    (β : Module.Basis B ℤ[T;T⁻¹] (K₀ c Q (ν' + n • ({j} : Multiset I))))
    (hL : ∀ b, (L b).IsSimple)
    (huniq : ∀ (b b' : B) (s : ℤ), Nonempty (L b ≅ (L b').shift s) → b = b' ∧ s = 0)
    (hrepr : ∀ (X : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I))))
      (hX : GradedModuleCatB.isFGProjective _ X) (b : B) (s : ℤ),
      (β.repr (KTheory.GradedK0.of X hX) b).coeff s =
        (Module.finrank k (X ⟶ (L b).shift s) : ℤ))
    (b : B) (hne : ∃ x : L b, splitIdem Q ν' (n • ({j} : Multiset I)) • x ≠ 0)
    (hmax : ∀ x : L b, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0) :
    ∃ (X : K₀ c Q (ν' + n • ({j} : Multiset I))) (a : ℤ),
      DirectSum.of (K₀ c Q) _ X ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) ∧
      β.repr X b = T a ∧
      ∀ b₁, b₁ ≠ b → β.repr X b₁ ≠ 0 →
        ∃ x : L b₁, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x ≠ 0 := by
  classical
  have hpos : ∀ i, 0 < c i i := fun i => by rw [hd.out i]; norm_num
  -- projective covers of the graded simple modules of `R(ν')`
  obtain ⟨m₀, hbdd, hfin⟩ :=
    exists_grading_eq_bot_and_finite (c := c) (Q := Q) (ν := ν') (fun i _ => hpos i)
  obtain ⟨B', P', L', hP', β', -, hL', -, hex', huniq', hβ', hrepr'⟩ :=
    GradedModuleCatB.exists_basis_projective_covers ⟨m₀, hbdd⟩ hfin (isSplit c Q hc.out hpos ν')
  -- the tail of `L b` is a shift of some `L' b'`
  have hN := isSimple_tailObj c Q hc.out hpos ν' j n (L b) (hL b) hne hmax
  obtain ⟨b', s', ⟨e⟩⟩ := hex' _ hN
  -- morphisms from `P' b'` to the shifts of the simple modules
  have hcoef : ∀ (b'' : B') (t : ℤ), (Module.finrank k (P' b' ⟶ (L' b'').shift t) : ℤ) =
      if b'' = b' ∧ t = 0 then 1 else 0 := by
    intro b'' t
    rw [← hrepr' (P' b') (hP' b') b'' t, ← hβ', β'.repr_self, Finsupp.single_apply]
    by_cases hb : b' = b''
    · rw [if_pos hb, ← T_zero, T_apply]
      by_cases ht : (0 : ℤ) = t
      · rw [if_pos ht, if_pos ⟨hb.symm, ht.symm⟩]
      · rw [if_neg ht, if_neg fun h => ht h.2.symm]
    · rw [if_neg hb, if_neg fun h => hb h.1.symm]
      rfl
  refine ⟨KTheory.GradedK0.of _ (GradedModuleCatB.isFGProjective_induce _ _ (hP' b')), -s',
    K0.of_induce_tailHom_mem_span c Q ν' j n (P' b') (hP' b') (ih _), ?_, ?_⟩
  · -- the coordinate at `b`
    ext s
    rw [hrepr, finrank_induce_tailHom_hom_of_iso c Q hc.out ν' j n (P' b') (L' b') (L b) s' e s,
      hcoef, T_apply]
    by_cases hs : -s' = s
    · rw [if_pos hs, if_pos ⟨rfl, by omega⟩]
    · rw [if_neg hs, if_neg fun h => hs (by omega)]
  · -- the other coordinates
    intro b₁ hb₁ hrep
    by_contra hmax₁
    push Not at hmax₁
    apply hrep
    ext s
    rw [hrepr]
    by_cases hne₁ : ∃ x : L b₁, splitIdem Q ν' (n • ({j} : Multiset I)) • x ≠ 0
    · have hN₁ := isSimple_tailObj c Q hc.out hpos ν' j n (L b₁) (hL b₁) hne₁ hmax₁
      obtain ⟨b'', s'', ⟨e₁⟩⟩ := hex' _ hN₁
      rw [finrank_induce_tailHom_hom_of_iso c Q hc.out ν' j n (P' b') (L' b'') (L b₁) s'' e₁ s,
        hcoef, if_neg]
      · rfl
      rintro ⟨rfl, -⟩
      -- the tails of `L b₁` and of a shift of `L b` are isomorphic
      have e₂ : tailObj Q c hc.out ν' j n (L b₁) ≅
          tailObj Q c hc.out ν' j n ((L b).shift (s'' - s')) :=
        e₁ ≪≫ eqToIso (congrArg (fun t => (L' b'').shift t) (by ring : s'' = s' + (s'' - s'))) ≪≫
          GradedModuleCatB.shiftAddIso (L' b'') s' (s'' - s') ≪≫
          ((GradedModuleCatB.shiftFunctor _ (s'' - s')).mapIso e).symm
      obtain ⟨e₃⟩ := nonempty_iso_of_tailObj_iso c Q hc.out hpos ν' j n (L b₁)
        ((L b).shift (s'' - s')) (hL b₁) ((hL b).shift _) hne₁ hmax₁ hmax e₂
      exact hb₁ (huniq b₁ b _ ⟨e₃⟩).1
    · push Not at hne₁
      rw [finrank_induce_tailHom_hom_eq_zero c Q hc.out ν' j n (P' b') (L b₁) hne₁ s]
      rfl

end KLRAlgebra

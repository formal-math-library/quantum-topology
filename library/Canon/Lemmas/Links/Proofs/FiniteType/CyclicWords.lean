import Canon.Algebra.Lie.TangentialDerivation
import Canon.Other.Proofs.Lemmas.FiniteType.CyclicWords
import Canon.Other.Proofs.Lemmas.FiniteType.Series.TangentialDerivation
import Mathlib.Algebra.Polynomial.Monic

/-!
# Cyclic words and series of cyclic words

`AlekseevTorossian.CyclicWords R n` consists of the finite sums of cyclic words in `n` letters, and
`Canon.CyclicWords R (Fin n)` of the series of such words: the second space is the completion of
the first by the length of words. The first is the direct sum, over `k`, of its subspaces
`homogeneousPart R n k` spanned by the cyclic words of length `k + 1`, and the second is their
product.

## Main results

* `Published.Links.CyclicWords.isInternal_homogeneousPart`: the finite sums of cyclic words are the
  direct sum of the homogeneous parts.
* `Published.Links.CyclicWords.completionEquiv`: the series of cyclic words are the product of the
  homogeneous parts.
* `Published.Links.CyclicWords.toSeries`: the embedding of the finite sums into the series, which
  respects these decompositions (`completionEquiv_toSeries_coe`).
* `Published.Links.CyclicWords.surjective_toSeries_iff`: the two spaces differ as soon as there is a
  letter.
-/

noncomputable section

open FreeAlgebra (ι augmentationIdeal algebraMapInv)
open Canon.GradedCompletion

namespace Published.Links.CyclicWords

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The polynomials in `n` non-commuting letters without constant term. -/
abbrev positivePart : Submodule R (FreeAlgebra R (Fin n)) :=
  (augmentationIdeal R (Fin n)).restrictScalars R

variable {R n}

/-- A commutator is a combination of differences between a nonempty word and the word with its
first letter moved to the end. -/
theorem mul_sub_mul_mem_span (a b : FreeAlgebra R (Fin n)) :
    a * b - b * a ∈ Submodule.span R {z : FreeAlgebra R (Fin n) | ∃ (i : Fin n) (l : List (Fin n)),
      z = ((i :: l).map (ι R)).prod - ((l ++ [i]).map (ι R)).prod} := by
  induction a using FreeAlgebra.induction generalizing b with
  | grade0 r => simp [Algebra.commutes r b]
  | grade1 i =>
    have hb : b ∈ Submodule.span R (Set.range (Canon.FreeSeries.wordProd :
        List (Fin n) → FreeAlgebra R (Fin n))) := by
      rw [Canon.CyclicWords.freeAlgebra_span_wordProd]
      trivial
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, l, by simp [Canon.FreeSeries.wordProd]⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r hx
  | mul a₁ a₂ h₁ h₂ =>
    have h : a₁ * a₂ * b - b * (a₁ * a₂) =
        (a₁ * (a₂ * b) - a₂ * b * a₁) + (a₂ * (b * a₁) - b * a₁ * a₂) := by
      simp only [mul_assoc, sub_add_sub_cancel]
    rw [h]
    exact add_mem (h₁ _) (h₂ _)
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul, mul_add, add_sub_add_comm]
    exact add_mem (h₁ _) (h₂ _)

/-- The relations between cyclic words are the combinations of commutators. -/
theorem cyclicTrace_eq_zero_iff (z : positivePart R n) :
    AlekseevTorossian.cyclicTrace R n z = 0 ↔ (z : FreeAlgebra R (Fin n)) ∈
      Canon.commutatorSpan R (Fin n) := by
  rw [AlekseevTorossian.cyclicTrace_apply, Submodule.Quotient.mk_eq_zero]
  have hrot : ∀ (i : Fin n) (l : List (Fin n)),
      ((i :: l).map (ι R)).prod - ((l ++ [i]).map (ι R)).prod =
        ι R i * (l.map (ι R)).prod - (l.map (ι R)).prod * ι R i := fun i l => by simp
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, l, hx⟩ := hx
      rw [hx, hrot]
      exact Submodule.subset_span ⟨(_, _), rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ r hx
  · intro h
    have hle : Canon.commutatorSpan R (Fin n) ≤ (Submodule.span R {z : ↥(positivePart R n) |
        ∃ (i : Fin n) (l : List (Fin n)), (z : FreeAlgebra R (Fin n)) =
          ((i :: l).map (ι R)).prod - ((l ++ [i]).map (ι R)).prod}).map
            (positivePart R n).subtype := by
      rw [Canon.commutatorSpan, Submodule.span_le, Submodule.map_span]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      refine Submodule.span_mono ?_ (mul_sub_mul_mem_span a b)
      rintro _ ⟨i, l, rfl⟩
      refine ⟨⟨_, ?_⟩, ⟨i, l, rfl⟩, rfl⟩
      rw [hrot]
      exact AlekseevTorossian.mul_sub_mul_mem_augmentationIdeal R n _ _
    obtain ⟨z', hz', e⟩ := hle h
    exact Subtype.ext e ▸ hz'

/-- Homogeneous polynomials of positive degree have no constant term. -/
theorem freeGrading_succ_le (k : ℕ) :
    Canon.freeGrading R (Fin n) (k + 1) ≤ positivePart R n := by
  rw [Canon.FreeSeries.freeGrading_eq_span, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨i, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
  simp [Canon.FreeSeries.wordProd, augmentationIdeal, RingHom.mem_ker, algebraMapInv]

variable (R n) in
/-- The combinations of cyclic words of length `k + 1`. -/
def homogeneousPart (k : ℕ) : Submodule R (AlekseevTorossian.CyclicWords R n) :=
  ((Canon.freeGrading R (Fin n) (k + 1)).comap (positivePart R n).subtype).map
    (AlekseevTorossian.cyclicTrace R n)

/-- The class of the component of degree `k + 1` of a series, as a combination of cyclic words of
length `k + 1`. -/
def componentClass (k : ℕ) : Canon.FreeSeries R (Fin n) →ₗ[R] homogeneousPart R n k :=
  ((AlekseevTorossian.cyclicTrace R n).comp ((component (k + 1)).codRestrict (positivePart R n)
    fun a => freeGrading_succ_le k (component_mem (k + 1) a))).codRestrict (homogeneousPart R n k)
      fun a => ⟨_, component_mem (k + 1) a, rfl⟩

/-- The classes of all components of positive degree of a series. -/
def classes : Canon.FreeSeries R (Fin n) →ₗ[R] ∀ k, homogeneousPart R n k :=
  LinearMap.pi componentClass

/-- The classes of all components of a series vanish exactly when the series is a relation between
series of cyclic words. -/
theorem ker_classes : LinearMap.ker (classes (R := R) (n := n)) =
    Canon.cyclicRelations R (Fin n) := by
  ext a
  simp only [Canon.cyclicRelations, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker,
    funext_iff]
  refine forall_congr' fun k => ?_
  rw [← cyclicTrace_eq_zero_iff ⟨component (k + 1) a,
    freeGrading_succ_le k (component_mem (k + 1) a)⟩]
  exact Subtype.ext_iff

/-- Every family of combinations of cyclic words of each length comes from a series. -/
theorem surjective_classes : Function.Surjective (classes (R := R) (n := n)) := by
  intro f
  choose z hz hzf using fun k => (f k).2
  refine ⟨mk (fun k => k.casesOn 0 fun k => z k) fun k => ?_, ?_⟩
  · cases k
    · exact zero_mem _
    · exact hz _
  · funext k
    refine Subtype.ext ((congrArg (AlekseevTorossian.cyclicTrace R n) (Subtype.ext ?_)).trans
      (hzf k))
    exact component_mk _ _ (k + 1)

/-- The families of cyclic words of each length given by a series of cyclic words. -/
def ofSeries : Canon.CyclicWords R (Fin n) →ₗ[R] ∀ k, homogeneousPart R n k :=
  (Canon.cyclicRelations R (Fin n)).liftQ classes ker_classes.ge

/-- A series of cyclic words is determined by its parts of each length, which are arbitrary. -/
theorem bijective_ofSeries : Function.Bijective (ofSeries (R := R) (n := n)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ ker_classes.le
  · intro f
    obtain ⟨a, rfl⟩ := surjective_classes f
    exact ⟨Canon.CyclicWords.tr R (Fin n) a, Submodule.liftQ_apply ..⟩

variable (R n) in
/-- **`Canon.CyclicWords` is the completion of `AlekseevTorossian.CyclicWords`.** A series of cyclic
words in `n` letters is a family of combinations of cyclic words, one for each length. -/
def completionEquiv : Canon.CyclicWords R (Fin n) ≃ₗ[R] ∀ k, homogeneousPart R n k :=
  LinearEquiv.ofBijective ofSeries bijective_ofSeries

/-- The combination of cyclic words of length `k + 1` in the class of a series is the class of its
component of degree `k + 1`. -/
theorem completionEquiv_tr (a : Canon.FreeSeries R (Fin n)) (k : ℕ) :
    (completionEquiv R n (Canon.CyclicWords.tr R (Fin n) a) k : AlekseevTorossian.CyclicWords R n) =
      AlekseevTorossian.cyclicTrace R n
        ⟨component (k + 1) a, freeGrading_succ_le k (component_mem (k + 1) a)⟩ :=
  rfl

variable (R n) in
/-- A combination of cyclic words, which is a finite sum, as a series of cyclic words. -/
def toSeries : AlekseevTorossian.CyclicWords R n →ₗ[R] Canon.CyclicWords R (Fin n) :=
  Submodule.liftQ _ (Canon.CyclicWords.tr R (Fin n) ∘ₗ
    (FreeAlgebra.lift R (Canon.FreeSeries.var : Fin n → Canon.FreeSeries R (Fin n))).toLinearMap ∘ₗ
      (positivePart R n).subtype) <| by
    rw [Submodule.span_le]
    rintro z ⟨i, l, hz⟩
    have h : (z : FreeAlgebra R (Fin n)) =
        ι R i * (l.map (ι R)).prod - (l.map (ι R)).prod * ι R i := by simp [hz]
    simp [h, Canon.CyclicWords.tr_mul_comm]

/-- The series of a polynomial without constant term. -/
theorem toSeries_cyclicTrace (z : positivePart R n) :
    toSeries R n (AlekseevTorossian.cyclicTrace R n z) =
      Canon.CyclicWords.tr R (Fin n) (FreeAlgebra.lift R Canon.FreeSeries.var z) :=
  rfl

/-- A combination of cyclic words of length `l + 1` has, as a series of cyclic words, one component
at most. -/
theorem completionEquiv_toSeries_of_mem {l : ℕ} (x : homogeneousPart R n l) (k : ℕ) :
    (completionEquiv R n (toSeries R n x) k : AlekseevTorossian.CyclicWords R n) =
      if k = l then x else 0 := by
  obtain ⟨_, z, hz, rfl⟩ := x
  rw [toSeries_cyclicTrace, completionEquiv_tr]
  have hz' : (z : FreeAlgebra R (Fin n)) ∈ Canon.freeGrading R (Fin n) (l + 1) := hz
  simp only [Canon.FreeSeries.component_lift_var hz', add_left_inj]
  split_ifs with h
  · rfl
  · exact map_zero (AlekseevTorossian.cyclicTrace R n)

/-- The components of a finite sum of homogeneous combinations of cyclic words are its terms. -/
theorem completionEquiv_toSeries_coe (f : DirectSum ℕ fun k => homogeneousPart R n k) (k : ℕ) :
    completionEquiv R n (toSeries R n (DirectSum.coeLinearMap (homogeneousPart R n) f)) k =
      f k := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of l x =>
    refine Subtype.ext ?_
    rw [DirectSum.coeLinearMap_of, completionEquiv_toSeries_of_mem]
    split_ifs with h
    · subst h
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      rfl
  | add f g hf hg =>
    rw [map_add, map_add, map_add, Pi.add_apply, hf, hg, DirectSum.add_apply]

/-- The combinations of cyclic words of the lengths `1, 2, …` span all combinations of cyclic
words. -/
theorem iSup_homogeneousPart : ⨆ k, homogeneousPart R n k = ⊤ := by
  let T : Submodule R (FreeAlgebra R (Fin n)) :=
    ((⨆ k, homogeneousPart R n k).comap (AlekseevTorossian.cyclicTrace R n)).map
      (positivePart R n).subtype
  have hT : ∀ u : FreeAlgebra R (Fin n), u - algebraMap R _ (algebraMapInv u) ∈ T := fun u => by
    have hu : u ∈ Submodule.span R (Set.range (Canon.FreeSeries.wordProd :
        List (Fin n) → FreeAlgebra R (Fin n))) := by
      rw [Canon.CyclicWords.freeAlgebra_span_wordProd]
      trivial
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_ | ⟨i, l⟩, rfl⟩ := hx
      · simp [Canon.FreeSeries.wordProd]
      · have h := Canon.FreeSeries.wordProd_mem (R := R) (i :: l)
        have h0 := freeGrading_succ_le (R := R) l.length h
        rw [show algebraMapInv (Canon.FreeSeries.wordProd (i :: l) : FreeAlgebra R (Fin n)) = 0
          from h0, map_zero, sub_zero]
        exact ⟨⟨_, h0⟩, Submodule.mem_iSup_of_mem l.length ⟨⟨_, h0⟩, h, rfl⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul, Algebra.smul_def, smul_eq_mul, map_mul, ← mul_sub, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hx
  refine top_unique fun x _ => ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨z', hz', e⟩ := hT z
  rw [show algebraMapInv (z : FreeAlgebra R (Fin n)) = 0 from z.2, map_zero, sub_zero] at e
  exact Subtype.ext e ▸ hz'

/-- Every element of `AlekseevTorossian.CyclicWords` is, in exactly one way, a finite sum of
combinations of cyclic words of the lengths `1, 2, …`. -/
theorem isInternal_homogeneousPart : DirectSum.IsInternal (homogeneousPart R n) := by
  constructor
  · intro f g h
    refine DFinsupp.ext fun k => ?_
    rw [← completionEquiv_toSeries_coe f k, ← completionEquiv_toSeries_coe g k]
    exact congrArg (fun x => completionEquiv R n (toSeries R n x) k) h
  · exact LinearMap.range_eq_top.1 (DirectSum.range_coeLinearMap.trans iSup_homogeneousPart)

/-- The finite sums of cyclic words embed into the series of cyclic words. -/
theorem injective_toSeries : Function.Injective (toSeries R n) := by
  intro x y h
  obtain ⟨f, rfl⟩ := isInternal_homogeneousPart.2 x
  obtain ⟨g, rfl⟩ := isInternal_homogeneousPart.2 y
  refine congrArg _ (DFinsupp.ext fun k => ?_)
  rw [← completionEquiv_toSeries_coe f k, ← completionEquiv_toSeries_coe g k]
  exact congrArg (fun x => completionEquiv R n x k) h

/-- The finite sums of cyclic words are the series of cyclic words with finitely many components
that are not zero. -/
theorem mem_range_toSeries_iff (c : Canon.CyclicWords R (Fin n)) :
    c ∈ LinearMap.range (toSeries R n) ↔ {k | completionEquiv R n c k ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, rfl⟩ := isInternal_homogeneousPart.2 x
    refine (DFinsupp.support f).finite_toSet.subset fun k hk => ?_
    rw [SetLike.mem_coe, DFinsupp.mem_support_iff]
    exact fun h => hk ((completionEquiv_toSeries_coe f k).trans h)
  · intro h
    let f : DirectSum ℕ fun k => homogeneousPart R n k :=
      DirectSum.mk _ h.toFinset fun k => completionEquiv R n c k
    refine ⟨DirectSum.coeLinearMap _ f, (completionEquiv R n).injective (funext fun k => ?_)⟩
    rw [completionEquiv_toSeries_coe]
    by_cases hk : completionEquiv R n c k = 0
    · rw [hk]
      exact DirectSum.mk_apply_of_notMem (by simp [hk])
    · exact DirectSum.mk_apply_of_mem (by simp [hk])

/-- A power of a letter is not a combination of commutators. -/
theorem pow_notMem_commutatorSpan [Nontrivial R] (i : Fin n) (k : ℕ) :
    ι R i ^ k ∉ Canon.commutatorSpan R (Fin n) := by
  intro h
  let φ : FreeAlgebra R (Fin n) →ₐ[R] Polynomial R := FreeAlgebra.lift R fun _ => Polynomial.X
  have hφ : Canon.commutatorSpan R (Fin n) ≤ LinearMap.ker φ.toLinearMap := by
    rw [Canon.commutatorSpan, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    simp [mul_comm (φ p.1)]
  have h0 : φ (ι R i ^ k) = 0 := hφ h
  rw [map_pow, FreeAlgebra.lift_ι_apply] at h0
  exact (Polynomial.monic_X_pow k).ne_zero h0

/-- **The two spaces differ as soon as there is a letter.** Every series of cyclic words is a finite
sum only if there are no letters or all scalars are zero. -/
theorem surjective_toSeries_iff :
    Function.Surjective (toSeries R n) ↔ n = 0 ∨ Subsingleton R := by
  constructor
  · intro h
    by_contra hne
    rw [not_or, not_subsingleton_iff_nontrivial] at hne
    obtain ⟨hn, hR⟩ := hne
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hi : ∀ k : ℕ, ι R i ^ (k + 1) ∈ Canon.freeGrading R (Fin n) (k + 1) := fun k =>
      Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self i)) _
    let x : ∀ k, homogeneousPart R n k := fun k =>
      ⟨AlekseevTorossian.cyclicTrace R n ⟨_, freeGrading_succ_le k (hi k)⟩, _, hi k, rfl⟩
    have hx : ∀ k, x k ≠ 0 := fun k hk => pow_notMem_commutatorSpan i (k + 1)
      ((cyclicTrace_eq_zero_iff _).1 (congrArg Subtype.val hk))
    have hfin := (mem_range_toSeries_iff ((completionEquiv R n).symm x)).1 (h _)
    simp only [LinearEquiv.apply_symm_apply, ne_eq, hx, not_false_eq_true, Set.ofPred_true] at hfin
    exact Set.infinite_univ hfin
  · rintro (rfl | hR) c
    · refine (mem_range_toSeries_iff c).2 ?_
      convert Set.finite_empty
      refine Set.eq_empty_of_forall_notMem fun k hk => hk ?_
      obtain ⟨z, hz, e⟩ := (completionEquiv R 0 c k).2
      refine Subtype.ext (e.symm.trans ?_)
      have hz' : (z : FreeAlgebra R (Fin 0)) ∈ Canon.freeGrading R (Fin 0) (k + 1) := hz
      rw [Canon.FreeSeries.freeGrading_eq_span, show {w : List (Fin 0) | w.length = k + 1} = ∅ from
        Set.eq_empty_of_forall_notMem fun w hw => by
          obtain ⟨i, -, -⟩ := List.exists_cons_of_length_eq_add_one hw
          exact i.elim0, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hz'
      rw [show z = 0 from Subtype.ext hz', map_zero]
      rfl
    · have := Module.subsingleton R (Canon.CyclicWords R (Fin n))
      exact ⟨0, Subsingleton.elim _ _⟩

end Published.Links.CyclicWords

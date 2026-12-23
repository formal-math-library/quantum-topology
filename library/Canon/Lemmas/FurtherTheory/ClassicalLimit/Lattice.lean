/-
Bases of the negative part by words that are also bases of its form over the local ring.
-/
import Canon.Lemmas.Algebra.Subalgebra.ValuationBasis
import Canon.Lemmas.QuantumGroup.GradedDegree
import Canon.Lemmas.QuantumGroup.IntegralFree.Free
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalTriangular
import Mathlib.Data.Multiset.Fintype

/-!
# Word bases and integrality of coefficients

The `A`-span of the products `F_J` along the rearrangements of one word is finitely generated,
and `A` is a valuation ring of `ℂ(q)`, so it has a basis among these products.  The resulting set
`W` of words gives a basis of `U⁻`, the products are independent over `U⁺U⁰`, and the
coefficients on them of an element of `U_A` lie in `U_A`.

## Main results

* `FurtherTheory.ClassicalLimit.Uq.exists_integralWordBasis`
* `FurtherTheory.ClassicalLimit.Uq.eq_zero_of_sum_mul_negWord_eq_zero`: independence over `U⁺U⁰`.
-/

namespace FurtherTheory.ClassicalLimit.Uq

open QuantumGroup QuantumGroup.Uq

open Finsupp

open RootDatum (rootLattice)

section Borel

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- `U⁺U⁰` is spanned by the `E_L K_μ` with `L` in a set of words along which the `F_L` span
`U⁻`. -/
theorem borelPart_le_span {W : Set (List I)}
    (hW : ∀ J, negWord k q C J ∈ Submodule.span k (negWord k q C '' W)) :
    Subalgebra.toSubmodule (borelPart k q C) ≤ Submodule.span k
      ((fun p : List I × (I →₀ ℤ) =>
        (p.1.map (E k q (rootLattice C))).prod * K k q (rootLattice C) p.2) '' W ×ˢ Set.univ) := by
  obtain ⟨P, hP⟩ : ∃ P : Submodule k (Uq k q (rootLattice C)), P = Submodule.span k
      (Set.range fun p : List I × (I →₀ ℤ) =>
        (p.1.map (E k q (rootLattice C))).prod * K k q (rootLattice C) p.2) := ⟨_, rfl⟩
  -- `P` is stable under left multiplication by the generators
  have hgen : ∀ g ∈ Set.range (E k q (rootLattice C)) ∪ Set.range (K k q (rootLattice C)),
      ∀ x ∈ P, g * x ∈ P := by
    intro g hg x hx
    rw [hP] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨L, μ⟩, rfl⟩ := hx
      rcases hg with ⟨i, rfl⟩ | ⟨ν, rfl⟩
      · exact Submodule.subset_span ⟨(i :: L, μ), by simp [mul_assoc]⟩
      · obtain ⟨c, hc⟩ := exists_K_mul_posWord (k := k) (q := q) (C := C) ν L
        rw [← mul_assoc, hc, smul_mul_assoc, mul_assoc, K_mul_K]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(L, ν + μ), rfl⟩)
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  have h1 : (1 : Uq k q (rootLattice C)) ∈ P := by
    rw [hP]
    exact Submodule.subset_span ⟨([], 0), by simp [K_zero]⟩
  have hmul : ∀ y ∈ borelPart k q C, ∀ x ∈ P, y * x ∈ P := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem g hg => exact hgen g hg
    | algebraMap r => exact fun x hx => by rw [← Algebra.smul_def]; exact P.smul_mem r hx
    | add a b _ _ ha hb => exact fun x hx => by rw [add_mul]; exact add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb => exact fun x hx => by rw [mul_assoc]; exact ha _ (hb x hx)
  intro y hy
  have hy' : y ∈ P := by simpa using hmul y hy 1 h1
  rw [hP] at hy'
  refine Submodule.span_le.mpr ?_ hy'
  rintro _ ⟨⟨L, μ⟩, rfl⟩
  have hL := Submodule.mem_map_of_mem (f := (chevalleyHom k q (rootLattice C)).toLinearMap) (hW L)
  rw [Submodule.map_span, AlgHom.toLinearMap_apply, chevalleyHom_negWord] at hL
  have h2 := Submodule.mem_map_of_mem (f := LinearMap.mulRight k (K k q (rootLattice C) μ)) hL
  rw [Submodule.map_span] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨_, ⟨L', hL', rfl⟩, rfl⟩, rfl⟩
  exact ⟨(L', μ), ⟨hL', Set.mem_univ _⟩, by
    rw [LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, chevalleyHom_negWord]⟩

/-- The products `E_L K_μ F_J` along words for which the `F_J` are independent are independent. -/
theorem linearIndependent_posWord_mul_K_mul_negWord {W : Set (List I)}
    (hli : LinearIndepOn k (negWord k q C) W) :
    LinearIndependent k fun p : (W × (I →₀ ℤ)) × W =>
      ((p.1.1 : List I).map (E k q (rootLattice C))).prod * K k q (rootLattice C) p.1.2 *
        negWord k q C (p.2 : List I) := by
  have hωinj : Function.Injective (chevalleyHom k q (rootLattice C)).toLinearMap :=
    chevalleyHom_injective
  have hωE : ∀ L : List I, chevalleyHom k q (rootLattice C)
      (L.map (E k q (rootLattice C))).prod = negWord k q C L := fun L => by
    rw [← chevalleyHom_negWord]
    exact DFunLike.congr_fun chevalleyHom_comp_self _
  have hmem : ∀ (s : I → Uq k q (rootLattice C)) (L : List I),
      (L.map s).prod ∈ Algebra.adjoin k (Set.range s) := fun s L => list_prod_mem fun y hy => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
    exact Algebra.subset_adjoin ⟨l, rfl⟩
  have hE : LinearIndependent k fun L : W =>
      ((L : List I).map (E k q (rootLattice C))).prod := by
    have h := hli.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hωinj)
    rw [show (chevalleyHom k q (rootLattice C)).toLinearMap ∘ (fun L : W => negWord k q C L) =
      fun L : W => ((L : List I).map (E k q (rootLattice C))).prod from
        funext fun L => chevalleyHom_negWord _] at h
    exact h
  have hK : LinearIndependent k fun μ : I →₀ ℤ => K k q (rootLattice C) (-μ) :=
    (linearIndependent_K k q (rootLattice C)).comp _ neg_injective
  have h := linearIndependent_mul_mul q (rootLattice C) (x := fun L : W => negWord k q C L)
    (h := fun μ : I →₀ ℤ => K k q (rootLattice C) (-μ))
    (y := fun J : W => ((J : List I).map (E k q (rootLattice C))).prod)
    hli.linearIndependent hK hE (fun L => hmem _ _) (fun μ => Algebra.subset_adjoin ⟨_, rfl⟩)
    fun J => hmem _ _
  refine LinearIndependent.of_comp (chevalleyHom k q (rootLattice C)).toLinearMap ?_
  convert h using 1
  funext p
  rw [Function.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_mul, hωE, chevalleyHom_K,
    chevalleyHom_negWord]

/-- **Independence over `U⁺U⁰`.**  Along words for which the `F_J` are independent and span `U⁻`,
a vanishing combination `∑ a_J F_J` with coefficients in `U⁺U⁰` is trivial. -/
theorem eq_zero_of_sum_mul_negWord_eq_zero {W : Set (List I)}
    (hli : LinearIndepOn k (negWord k q C) W)
    (hW : ∀ J, negWord k q C J ∈ Submodule.span k (negWord k q C '' W))
    {a : List I →₀ Uq k q (rootLattice C)} (ha : (a.support : Set (List I)) ⊆ W)
    (hab : ∀ J, a J ∈ borelPart k q C) (h0 : (a.sum fun J x => x * negWord k q C J) = 0) :
    a = 0 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : W × (I →₀ ℤ) → Uq k q (rootLattice C), ∀ p, v p =
      ((p.1 : List I).map (E k q (rootLattice C))).prod * K k q (rootLattice C) p.2 :=
    ⟨_, fun _ => rfl⟩
  have hspan : ∀ J, ∃ c : W × (I →₀ ℤ) →₀ k, linearCombination k v c = a J := fun J => by
    have h : a J ∈ Submodule.span k (Set.range v) := by
      refine Submodule.span_mono ?_ (borelPart_le_span hW (hab J))
      rintro _ ⟨⟨L, μ⟩, ⟨hL, -⟩, rfl⟩
      exact ⟨(⟨L, hL⟩, μ), hv _⟩
    rw [← Finsupp.range_linearCombination] at h
    exact h
  choose c hc using hspan
  obtain ⟨s, hs⟩ : ∃ s : Finset W, s = a.support.attach.map
      (⟨fun J => ⟨J.1, ha J.2⟩, fun J J' h => Subtype.ext (congrArg Subtype.val h :)⟩ :
        {x // x ∈ a.support} ↪ W) := ⟨_, rfl⟩
  have hli' := linearIndependent_posWord_mul_K_mul_negWord hli
  obtain ⟨C', hC'⟩ : ∃ C' : (W × (I →₀ ℤ)) × W →₀ k,
      C' = ∑ J ∈ s, Finsupp.mapDomain (fun p => (p, J)) (c J) := ⟨_, rfl⟩
  have hzero : C' = 0 := by
    refine linearIndependent_iff.mp hli' C' ?_
    rw [hC', map_sum]
    have hterm : ∀ J : W, linearCombination k
        (fun p : (W × (I →₀ ℤ)) × W => ((p.1.1 : List I).map (E k q (rootLattice C))).prod *
          K k q (rootLattice C) p.1.2 * negWord k q C (p.2 : List I))
        (Finsupp.mapDomain (fun p => (p, J)) (c J)) = a J * negWord k q C J := fun J => by
      rw [linearCombination_mapDomain, ← hc, linearCombination_apply, linearCombination_apply,
        Finsupp.sum_mul]
      exact Finsupp.sum_congr fun p _ => by simp [hv]
    simp only [hterm]
    rw [hs, Finset.sum_map]
    exact (Finset.sum_attach a.support fun J => a J * negWord k q C J).trans h0
  ext J
  by_cases hJ : J ∈ a.support
  · have hcJ : c J = 0 := by
      ext p
      have h := DFunLike.congr_fun hzero (p, (⟨J, ha hJ⟩ : W))
      rw [hC', Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single ⟨J, ha hJ⟩] at h
      · rwa [Finsupp.mapDomain_apply fun p p' hp => (Prod.ext_iff.mp hp).1] at h
      · intro J' _ hne
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨p', hp⟩
        exact hne (Prod.ext_iff.mp hp).2
      · intro hnot
        refine absurd ?_ hnot
        rw [hs, Finset.mem_map]
        exact ⟨⟨J, hJ⟩, Finset.mem_attach _ _, rfl⟩
    rw [← hc J, hcJ, map_zero]
    rfl
  · exact Finsupp.notMem_support_iff.mp hJ

end Borel

section Integral

variable {I : Type*} {C : CartanDatum I}

/-- There is a set of words `W` along which the `F_J` are independent and span, over the local
ring, all the `F_J` of the same letters. -/
theorem exists_integralWords :
    ∃ W : Set (List I), LinearIndepOn (RatFunc ℂ) (negWord _ (genericParameter ℂ) C) W ∧
      ∀ J, negWord _ (genericParameter ℂ) C J ∈ Submodule.span classicalRing
        (negWord _ (genericParameter ℂ) C '' {J' ∈ W | J'.Perm J}) := by
  classical
  choose t ht htli hts using fun m : Multiset I =>
    classicalRing.exists_linearIndepOn_span_eq mem_classicalRing_or_inv_mem
      (negWord (RatFunc ℂ) (genericParameter ℂ) C) m.lists.toFinset
  refine ⟨{J | J ∈ t ↑J}, ?_, fun J => ?_⟩
  · rw [linearIndepOn_iff]
    intro l hl h0
    ext J₀
    by_contra hJ₀
    have hsup := (Finsupp.mem_supported _ _).mp hl
    have hJ₀' : J₀ ∈ l.support := Finsupp.mem_support_iff.mpr hJ₀
    have hperm : ∀ J, wordRootSum J = wordRootSum J₀ → (J : Multiset I) = (J₀ : Multiset I) :=
      fun J h => Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr fun i => by
        have := DFunLike.congr_fun h i
        rw [wordRootSum_apply, wordRootSum_apply] at this
        exact_mod_cast this)
    have h1 := congrArg (degreeProj (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)
      (-wordRootSum J₀)) h0
    rw [linearCombination_apply, Finsupp.sum, map_sum, map_zero] at h1
    simp only [map_smul, degreeProj_of_mem _ _ _ (negWord_mem_gradedPart _), neg_inj] at h1
    rw [Finset.sum_congr rfl fun J (_ : J ∈ l.support) => smul_ite _ _ _ _] at h1
    simp only [smul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero] at h1
    refine hJ₀ (linearIndepOn_finset_iff.mp (htli ↑J₀) (fun J =>
      if J ∈ l.support ∧ wordRootSum J = wordRootSum J₀ then l J else 0) ?_ J₀
      (hsup hJ₀') |>.symm.trans ?_ |>.symm)
    · rw [← h1]
      simp only [ite_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext J
      simp only [Finset.mem_filter]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have := hsup h.1
      rw [Set.mem_ofPred_eq, hperm J h.2] at this
      exact this
    · rw [if_pos ⟨hJ₀', rfl⟩]
  · have hJ : negWord _ (genericParameter ℂ) C J ∈ Submodule.span classicalRing
        (negWord _ (genericParameter ℂ) C '' ((t ↑J : Finset (List I)) : Set (List I))) := by
      rw [hts]
      exact Submodule.subset_span
        ⟨J, Multiset.mem_toFinset.mpr ((Multiset.mem_lists_iff _ _).mpr rfl), rfl⟩
    refine Submodule.span_mono (Set.image_mono fun J' hJ' => ?_) hJ
    have hp : (J : Multiset I) = (J' : Multiset I) :=
      (Multiset.mem_lists_iff _ _).mp (Multiset.mem_toFinset.mp (ht _ hJ'))
    exact ⟨by rw [Set.mem_ofPred_eq, ← hp]; exact hJ', (Multiset.coe_eq_coe.mp hp).symm⟩

/-- The torus part of `U_A` lies in `U⁺U⁰`. -/
theorem mem_borelPart_of_mem_classicalTorus
    {u : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)} (hu : u ∈ classicalTorus C) :
    u ∈ borelPart (RatFunc ℂ) (genericParameter ℂ) C := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl | rfl | rfl⟩ := hx
    · exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
    · exact (borelPart _ _ C).smul_mem
        (sub_mem (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)) (one_mem _)) _
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply classicalRing (RatFunc ℂ)]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- **A word basis of `U⁻` with integral coefficients.**  There is a set `W` of words such that
the `F_J` are spanned by those of the same letters in `W`, those along `W` are independent over
`U⁺U⁰`, and the coefficients on them of an element of `U_A` lie in `U_A`. -/
theorem exists_integralWordBasis :
    ∃ W : Set (List I),
      (∀ J, negWord _ (genericParameter ℂ) C J ∈ Submodule.span (RatFunc ℂ)
        (negWord _ (genericParameter ℂ) C '' {J' ∈ W | J'.Perm J})) ∧
      (∀ a : List I →₀ Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C),
        (a.support : Set (List I)) ⊆ W →
        (∀ J, a J ∈ borelPart _ (genericParameter ℂ) C) →
        (a.sum fun J x => x * negWord _ (genericParameter ℂ) C J) = 0 → a = 0) ∧
      ∀ a : List I →₀ Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C),
        (a.support : Set (List I)) ⊆ W →
        (∀ J, a J ∈ borelPart _ (genericParameter ℂ) C) →
        (a.sum fun J x => x * negWord _ (genericParameter ℂ) C J) ∈ classicalForm C →
        ∀ J, a J ∈ classicalForm C := by
  classical
  obtain ⟨W, hli, hW⟩ := exists_integralWords (C := C)
  have hWk : ∀ J, negWord _ (genericParameter ℂ) C J ∈ Submodule.span (RatFunc ℂ)
      (negWord _ (genericParameter ℂ) C '' {J' ∈ W | J'.Perm J}) := fun J =>
    Submodule.span_le_restrictScalars classicalRing (RatFunc ℂ) _ (hW J)
  have hWall : ∀ J, negWord _ (genericParameter ℂ) C J ∈ Submodule.span (RatFunc ℂ)
      (negWord _ (genericParameter ℂ) C '' W) := fun J =>
    Submodule.span_mono (Set.image_mono fun _ h => h.1) (hWk J)
  refine ⟨W, hWk, fun a ha hab h0 => eq_zero_of_sum_mul_negWord_eq_zero hli hWall ha hab h0,
    fun a ha hab hmem => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)),
      S = {x | x ∈ classicalForm C ∧ x ∈ borelPart _ (genericParameter ℂ) C} := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Submodule classicalRing
      (Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)), M = Submodule.span _
        {x | ∃ p ∈ S, ∃ J ∈ W, x = p * negWord _ (genericParameter ℂ) C J} := ⟨_, rfl⟩
  have hxM : (a.sum fun J x => x * negWord _ (genericParameter ℂ) C J) ∈ M := by
    refine Submodule.span_le.mpr ?_ (classicalForm_le_span hmem)
    rintro _ ⟨L, u, hu, J, rfl⟩
    have hE : (L.map (E _ (genericParameter ℂ) (rootLattice C))).prod * u ∈ S := by
      rw [hS]
      refine ⟨mul_mem (list_prod_mem fun y hy => ?_) (classicalTorus_le_classicalForm hu),
        mul_mem (list_prod_mem fun y hy => ?_) (mem_borelPart_of_mem_classicalTorus hu)⟩
      · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
        exact E_mem_classicalForm l
      · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
        exact Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)
    have h := Submodule.mem_map_of_mem (f := LinearMap.mulLeft classicalRing
      ((L.map (E _ (genericParameter ℂ) (rootLattice C))).prod * u)) (hW J)
    rw [Submodule.map_span, LinearMap.mulLeft_apply] at h
    rw [hM]
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨J', hJ', rfl⟩, rfl⟩
    exact ⟨_, hE, J', hJ'.1, rfl⟩
  -- an element of `M` has coefficients in `U_A` and in `U⁺U⁰`
  have key : ∀ x ∈ M, ∃ b : List I →₀ Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C),
      (b.support : Set (List I)) ⊆ W ∧ (∀ J, b J ∈ S) ∧
        (b.sum fun J x => x * negWord _ (genericParameter ℂ) C J) = x := by
    have hsupp : ∀ {b b' : List I →₀ Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)},
        (b.support : Set (List I)) ⊆ W → (b'.support : Set (List I)) ⊆ W →
        ((b + b').support : Set (List I)) ⊆ W := fun hb hb' J hJ => by
      rcases Finset.mem_union.mp (Finsupp.support_add hJ) with h | h
      exacts [hb h, hb' h]
    have h0S : (0 : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C)) ∈ S := by
      rw [hS]; exact ⟨zero_mem _, zero_mem _⟩
    intro x hx
    rw [hM] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, J, hJ, rfl⟩ := hx
      refine ⟨single J p, (Finset.coe_subset.mpr support_single_subset).trans (by simpa using hJ),
        fun J' => ?_, sum_single_index (zero_mul _)⟩
      rw [single_apply]
      split_ifs
      exacts [hp, h0S]
    | zero => exact ⟨0, by simp, fun _ => h0S, sum_zero_index⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, hbS, hbx⟩ := hx
      obtain ⟨b', hb', hbS', hbx'⟩ := hy
      refine ⟨b + b', hsupp hb hb', fun J => ?_, ?_⟩
      · rw [hS] at hbS hbS' ⊢
        exact ⟨add_mem (hbS J).1 (hbS' J).1, add_mem (hbS J).2 (hbS' J).2⟩
      · rw [sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), hbx, hbx']
    | smul r x _ hx =>
      obtain ⟨b, hb, hbS, hbx⟩ := hx
      refine ⟨r • b, fun J hJ => hb (support_smul hJ), fun J => ?_, ?_⟩
      · rw [hS] at hbS ⊢
        exact ⟨Subalgebra.smul_mem _ (hbS J).1 r,
          (borelPart _ _ C).smul_mem (hbS J).2 (r : RatFunc ℂ)⟩
      · rw [sum_smul_index' (fun _ => zero_mul _), ← hbx, Finsupp.smul_sum]
        exact Finsupp.sum_congr fun J _ => smul_mul_assoc _ _ _
  obtain ⟨b, hb, hbS, hbx⟩ := key _ hxM
  rw [hS] at hbS
  have hab0 : a - b = 0 := by
    refine eq_zero_of_sum_mul_negWord_eq_zero hli hWall (fun J hJ => ?_)
      (fun J => sub_mem (hab J) (hbS J).2) ?_
    · rcases Finset.mem_union.mp (Finsupp.support_sub hJ) with h | h
      exacts [ha h, hb h]
    · rw [sum_sub_index fun _ _ _ => sub_mul _ _ _, hbx, sub_self]
  intro J
  rw [sub_eq_zero.mp hab0]
  exact (hbS J).1

end Integral

end FurtherTheory.ClassicalLimit.Uq

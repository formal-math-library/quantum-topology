/-
Homogeneous bases of the foams between two ladders when the parameter is zero.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.TrivialLadderBasis
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.ParameterZero
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Bases of foams

With vanishing parameter the foams from one ladder to another are often free on finitely many
homogeneous ones.  Then the foams of each degree are free on those of that degree.  From an
identity web to itself the products of dots on different uprights labelled `1` are such a basis,
and a product of `k` dots has degree `2k`.

* `FurtherTheory.FreeFoam.IsFoamBasis`: the notion.
* `FurtherTheory.FreeFoam.IsFoamBasis.nonempty_deg_equiv`: the foams of one degree.
* `FurtherTheory.FreeFoam.isFoamBasis_dotProd`: the basis of products of dots.
-/

open CategoryTheory PresentedBicategory FoamCat FoamCat.Sl2 Polynomial

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)} {ι : Type} [Fintype ι]
  {r : ι → ℤ} {b : ι → Cell m}

/-- When the parameter vanishes every foam from the ladder `u` to the ladder `v` is, in one way
only, a combination of the foams `b i`, which have the degrees `r i`. -/
structure IsFoamBasis (x : Option (Labels m)) (u v : List (Rung m)) (r : ι → ℤ)
    (b : ι → Cell m) : Prop where
  /-- Their ends and degrees. -/
  mem : ∀ i, b i ∈ cellsDeg x u v (r i)
  /-- Every foam is a combination of them. -/
  exists_sum : ∀ c ∈ foamCells x u v, ∃ k : ι → ℤ, c - ∑ i, k i • b i ∈ zeroIdeal x u v
  /-- Only the trivial combination vanishes. -/
  eq_zero : ∀ k : ι → ℤ, ∑ i, k i • b i ∈ zeroIdeal x u v → k = 0

/-- **The foams of one degree** are free on the basis elements of that degree. -/
theorem IsFoamBasis.nonempty_deg_equiv {a a' : FoamZeroDiagrams m} {f g : a ⟶ a'}
    (h : IsFoamBasis a.as f.1 g.1 r b) (n : ℤ) :
    Nonempty (Bicategory.Grading.deg f g n ≃+ ({i // r i = n} → ℤ)) := by
  classical
  have hb : ∀ k : {i // r i = n} → ℤ, ∑ i, k i • b i.1 ∈ cellsDeg a.as f.1 g.1 n := fun k =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (cellsDeg_of_eq (h.mem i.1) i.2)
  have hR := fun x u v ρ (h : ρ ∈ relationsZero (m := m) x u v) (_ : ρ ∈ foamCells x u v) =>
    relationsZero_homogeneous x u v ρ h
  have hsum : ∀ k : ι → ℤ, (∀ i, r i ≠ n → k i = 0) →
      ∑ i, k i • b i = ∑ i : {i // r i = n}, k i.1 • b i.1 := fun k hk => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => r i = n) (by simp) fun i => k i • b i]
    exact (Finset.sum_filter_of_ne fun i _ hi => by
      by_contra hn
      exact hi (by rw [hk i hn, zero_smul])).symm
  let F : ({i // r i = n} → ℤ) →+ Bicategory.Grading.deg f g n :=
    { toFun := fun k => ⟨cell f g _ (hb k).1, mk_mem_grading_deg Gen.degree hR _ (hb k).2⟩
      map_zero' := Subtype.ext (cell_eq_zero_iff.2 (by simp))
      map_add' := fun k k' => Subtype.ext (Eq.trans (cell_eq_cell_iff
        (hn := add_mem (hb k).1 (hb k').1).2 (by simp [add_smul, Finset.sum_add_distrib]))
          (cell_add (hb k).1 (hb k').1)) }
  refine ⟨(AddEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 fun k hk => ?_,
    fun η => ?_⟩).symm⟩
  · have h0 : ∑ i, k i • b i.1 ∈ zeroIdeal a.as f.1 g.1 :=
      cell_eq_zero_iff.1 (congrArg Subtype.val hk)
    let k' : ι → ℤ := fun i => if h : r i = n then k ⟨i, h⟩ else 0
    have e : ∀ i : {i // r i = n}, k' i.1 = k i := fun i => dif_pos i.2
    have hk' := h.eq_zero k' (by
      rw [hsum k' fun i hi => dif_neg hi]
      simpa only [e] using h0)
    funext i
    rw [← e, hk']
    rfl
  · obtain ⟨η, hη⟩ := η
    obtain ⟨c, hc, hd, rfl⟩ := (mem_grading_deg_iff Gen.degree hR).1 hη
    obtain ⟨k, hk⟩ := h.exists_sum c hc
    let k' : ι → ℤ := fun i => if n = r i then k i else 0
    refine ⟨fun i => k' i.1, Subtype.ext (cell_eq_cell_iff.2 ?_)⟩
    have h' := proj_mem_ideal Gen.degree hR hk n
    rw [map_sub, proj_of_mem hd, if_pos rfl, map_sum] at h'
    have e : ∀ i, PresentedBicategory.proj ℤ Gen.degree n (k i • b i) = k' i • b i := fun i => by
      rw [map_zsmul, proj_of_mem (h.mem i).2]
      simp only [k']
      split_ifs <;> simp
    simp only [e] at h'
    rw [hsum k' fun i hi => if_neg (Ne.symm hi)] at h'
    rw [← neg_sub]
    exact neg_mem h'

/-- **All foams** between the two ladders are free on the basis. -/
theorem IsFoamBasis.nonempty_equiv {a a' : FoamZeroDiagrams m} {f g : a ⟶ a'}
    (h : IsFoamBasis a.as f.1 g.1 r b) : Nonempty ((f ⟶ g) ≃+ (ι → ℤ)) := by
  have hb : ∀ k : ι → ℤ, ∑ i, k i • b i ∈ foamCells a.as f.1 g.1 := fun k =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.mem i).1
  let F : (ι → ℤ) →+ (f ⟶ g) :=
    { toFun := fun k => cell f g _ (hb k)
      map_zero' := cell_eq_zero_iff.2 (by simp)
      map_add' := fun k k' => (cell_eq_cell_iff (hn := add_mem (hb k) (hb k')).2
        (by simp [add_smul, Finset.sum_add_distrib])).trans (cell_add (hb k) (hb k')) }
  refine ⟨(AddEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 fun k hk =>
    h.eq_zero k (cell_eq_zero_iff.1 hk), fun η => ?_⟩).symm⟩
  obtain ⟨c, hc, rfl⟩ := exists_cell η
  obtain ⟨k, hk⟩ := h.exists_sum c hc
  exact ⟨k, cell_eq_cell_iff.2 (by rw [← neg_sub]; exact neg_mem hk)⟩

variable {ℓ : Labels m} {c : Cell m}

/-- A product of dots has twice the degree of the number of its dots. -/
theorem dotProd_mem_degreePart (S : Finset (Fin m)) :
    dotProd x (List.finRange m) S ∈ degreePart (2 * (S.card : ℤ)) := by
  have h : ∀ L : List (Fin m), ((L.map fun j => foamCell x [] (.dot j) []).prod : Cell m) ∈
      degreePart (2 * (L.length : ℤ)) := fun L => by
    induction L with
    | nil => exact one_mem_homogeneousPart
    | cons j L ih =>
      rw [List.map_cons, List.prod_cons]
      refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart dot_mem ih) ?_
      rw [List.length_cons]
      push_cast
      ring
  have e : ((List.finRange m).filter (· ∈ S)).length = S.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1
    ext j
    simp
  rw [← e]
  exact h _

/-- Polynomials in the parameter as coefficients are their constant terms when it vanishes. -/
theorem sum_aeval_sub_mem_zeroIdeal (f : Finset (Fin m) → ℤ[X]) :
    ∑ S, aeval (foamCell (some ℓ) [] .param []) (f S) * dotProd (some ℓ) (List.finRange m) S -
      ∑ S, (f S).coeff 0 • dotProd (some ℓ) (List.finRange m) S ∈ zeroIdeal (some ℓ) [] [] := by
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun S _ => ?_
  have h := mul_mem_ideal_of_mem_cells (aeval_param_sub_mem_zeroIdeal (ℓ := ℓ) (f S))
    (dotProd_mem_cells (L := List.finRange m) S)
  rwa [sub_mul, smul_mul_assoc, one_mul] at h

/-- **The products of dots are a basis**: when the parameter vanishes the foams from an identity
web to itself are free on the products of dots on different uprights labelled `1`. -/
theorem isFoamBasis_dotProd (ℓ : Labels m) :
    IsFoamBasis (some ℓ) [] [] (fun S : {S : Finset (Fin m) // ∀ j ∈ S, ℓ j = 1} =>
      2 * (S.1.card : ℤ)) fun S => dotProd (some ℓ) (List.finRange m) S.1 := by
  classical
  have hsum : ∀ {M : Type} [AddCommGroup M] (F : Finset (Fin m) → M),
      (∀ S, (¬∀ j ∈ S, ℓ j = 1) → F S = 0) →
        ∑ S, F S = ∑ S : {S : Finset (Fin m) // ∀ j ∈ S, ℓ j = 1}, F S.1 := fun F hF => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin m) => ∀ j ∈ S, ℓ j = 1)
      (by simp) F]
    exact (Finset.sum_filter_of_ne fun S _ h => not_not.1 fun hS => h (hF S hS)).symm
  refine ⟨fun S => ⟨dotProd_mem_cells S.1, dotProd_mem_degreePart S.1⟩, fun c hc => ?_,
    fun k hk => ?_⟩
  · obtain ⟨f, ⟨hf, hcf⟩, -⟩ := existsUnique_sum_dotProd hc
    refine ⟨fun S => (f S.1).coeff 0, ?_⟩
    have h := add_mem (foamIdeal_le_zeroIdeal hcf) (sum_aeval_sub_mem_zeroIdeal f)
    rw [sub_add_sub_cancel, hsum _ fun S hS => ?_] at h
    · exact h
    · rw [not_not.1 fun h => hS (hf S h), coeff_zero, zero_smul]
  · obtain ⟨_, ⟨γ, hγ, rfl⟩, i, hi, e⟩ := Submodule.mem_sup.1 (mem_paramMultiples_of_mem_ideal hk)
    rw [LinearMap.mulLeft_apply, paramAt, whisk_nil] at e
    obtain ⟨g, ⟨hg, hγg⟩, -⟩ := existsUnique_sum_dotProd hγ
    obtain ⟨r, -, hr⟩ := existsUnique_sum_dotProd (c := ∑ S : {S : Finset (Fin m) //
      ∀ j ∈ S, ℓ j = 1}, k S • dotProd (some ℓ) (List.finRange m) S.1)
      (Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (dotProd_mem_cells S.1))
    let k' : Finset (Fin m) → ℤ := fun S => if h : ∀ j ∈ S, ℓ j = 1 then k ⟨S, h⟩ else 0
    have e' : ∀ S : {S : Finset (Fin m) // ∀ j ∈ S, ℓ j = 1}, k' S.1 = k S := fun S => dif_pos S.2
    have hC : ∀ S, aeval (foamCell (some ℓ) [] .param []) (C (k' S)) *
        dotProd (some ℓ) (List.finRange m) S = k' S • dotProd (some ℓ) (List.finRange m) S :=
      fun S => by
        rw [aeval_C, ← Algebra.smul_def]
        exact (Int.cast_smul_eq_zsmul ℤ _ _).symm.trans (by simp)
    have h₁ := hr (fun S => C (k' S)) ⟨fun S hS => by
      by_contra hS'
      exact hS (by simp [k', hS']), by
        simp only [hC]
        rw [hsum _ fun S hS => by rw [show k' S = 0 from dif_neg hS, zero_smul]]
        simp [e']⟩
    have h₂ := hr (fun S => Polynomial.X * g S) ⟨fun S hS => hg S fun h => hS (by simp [h]), by
      have h := add_mem hi (mul_mem_ideal_of_mem_cells' (foamCell_mem_of_eq (x := some ℓ)
        (u := []) (p := (.param : Piece m _ _)) (v := []) rfl rfl) hγg)
      rw [← e]
      convert h using 1
      simp only [map_mul, aeval_X, mul_sub, Finset.mul_sum, mul_assoc]
      abel⟩
    funext S
    have := congrArg (fun p : ℤ[X] => p.coeff 0) (congrFun (h₁.trans h₂.symm) S.1)
    simpa [e'] using this

end FurtherTheory.FreeFoam

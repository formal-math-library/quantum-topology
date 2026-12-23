/-
The dimensions of the 2-morphisms between words of letters `F`, modulo bubbles.
-/
import Canon.Lemmas.Crystal.Global.Star
import Canon.Lemmas.KacMoody.Canonical.Form.HomDimension
import Canon.Lemmas.KacMoody.Canonical.Gamma.WordDimension
import Canon.Lemmas.KacMoody.Canonical.Span.Basic
import Canon.Lemmas.KacMoody.HalfKLRGraded
import Canon.Lemmas.QuantumGroup.LusztigShuffle

/-!
# Words of letters `F` modulo bubbles

When the arrows of Rouquier's category `B`, bent to 2-morphisms between words of letters `F`,
stay independent modulo the bubbles of positive degree, they are a basis of these 2-morphisms
modulo the bubbles. For an orientation of a graph of finite type their numbers are the
coefficients of Lusztig's form at the words.

## Main results

* `KacMoody.U.finrank_hBar_eq_finrank_halfDegree`: the dimensions in any degree.
* `KacMoody.finrank_halfDegree_eq_coeff_form`: the dimensions of the arrows of `B`.
* `KacMoody.U.finrank_hBar_eq_coeff_form`: both together.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory
open scoped RatFunc

namespace KacMoody

namespace U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- If no bent arrow of `B` of degree `n` but zero is divisible by bubbles, the 2-morphisms of
degree `n` between two words of letters `F` modulo bubbles have the dimension of these arrows. -/
theorem finrank_hBar_eq_finrank_halfDegree
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    {a b : U k α h Q c} (f g : a ⟶ b) {u v : List I} (hf : f.1 = Spanning.Fword u)
    (hg : g.1 = Spanning.Fword v) (n : ℤ)
    (hinj : letI := grading k α h Q c C hα hQ0 hQ
      ∀ t ∈ halfDegree Q C.pairing v.reverse u.reverse n,
        downLift hQ0 hQs f g hf hg t ∈ Grading.divisible f g 1 n → t = 0) :
    letI := grading k α h Q c C hα hQ0 hQ
    Module.finrank k (Grading.HBar (k := k) (smul_mem_grading_deg C hα hQ0 hQ) f g n) =
      Module.finrank k (halfDegree Q C.pairing v.reverse u.reverse n) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  let L : halfDegree Q C.pairing v.reverse u.reverse n →ₗ[k]
      Grading.HBar (k := k) (smul_mem_grading_deg C hα hQ0 hQ) f g n :=
    (Submodule.mkQ _).comp (LinearMap.codRestrict
      (Grading.degSubspace (k := k) (smul_mem_grading_deg C hα hQ0 hQ) f g n)
      ((downLift hQ0 hQs f g hf hg).comp (Submodule.subtype _))
      fun t => downLift_mem_deg C hα hQ0 hQ hQs f g hf hg t.2)
  refine (LinearEquiv.ofBijective L ⟨LinearMap.ker_eq_bot.1 ?_, fun z => ?_⟩).finrank_eq.symm
  · refine LinearMap.ker_eq_bot'.2 fun t ht' => Subtype.ext (hinj t.1 t.2 ?_)
    exact (Grading.hBarMk_eq_zero_iff (k := k) (smul_mem_grading_deg C hα hQ0 hQ) _
      (downLift_mem_deg C hα hQ0 hQ hQs f g hf hg t.2)).1 ht'
  · induction z using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨t, htd, hdiv⟩ :=
        exists_sub_downLift_mem_divisible C hα hQ0 hQ hQs ht f g hf hg n x.1 x.2
      refine ⟨⟨t, htd⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
      exact hdiv

end U

section Oriented

/-- Words with different letters are orthogonal for Lusztig's form. -/
theorem form_word_eq_zero_of_coe_ne {I : Type u} (C : QuantumGroup.CartanDatum I) {x y : List I}
    (h : (x : Multiset I) ≠ y) :
    QuantumGroup.LusztigFree.form C (QuantumGroup.LusztigFree.word x)
      (QuantumGroup.LusztigFree.word y) = 0 := by
  classical
  by_cases hlen : x.length = y.length
  · obtain ⟨m, f, rfl⟩ : ∃ (m : ℕ) (f : Fin m → I), x = List.ofFn f :=
      ⟨_, x.get, (List.ofFn_get x).symm⟩
    rw [List.length_ofFn] at hlen
    obtain ⟨g, rfl⟩ : ∃ g : Fin m → I, y = List.ofFn g :=
      ⟨y.get ∘ Fin.cast hlen, by
        conv_lhs => rw [← List.ofFn_get y, List.ofFn_congr hlen.symm]
        rfl⟩
    rw [QuantumGroup.LusztigFree.form_word_ofFn]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => if_neg fun hσ => h ?_)
    rw [show f = g ∘ σ from funext fun a => (hσ a).symm]
    exact Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm σ g)
  · exact QuantumGroup.LusztigFree.form_word_eq_zero_of_length_ne C x y hlen

variable {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
  [Fact (D.toSimpleGraphStrict = ⊥)]
  (hfin : (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType)
  (k : Type w) [Field k]

omit [Fintype I] [DecidableEq I] in
/-- The form of the Cartan datum of a graph is the form of the graph. -/
theorem pairing_graphCartanDatum (G : SimpleGraph I) :
    (KLRAlgebra.graphCartanDatum G).pairing = KLRAlgebra.graphForm G := by
  funext i j
  simp [QuantumGroup.CartanDatum.pairing, KLRAlgebra.graphCartanDatum]

include hfin in
/-- The arrows of `B` of degree `n` from the reverse of `v` to the reverse of `u` are counted by
Lusztig's form at the words `u` and `v`. -/
theorem finrank_halfDegree_eq_coeff_form (u v : List I) (n : ℤ) :
    (Module.finrank k (halfDegree
        (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩)
        (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing
        v.reverse u.reverse n) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (QuantumGroup.LusztigFree.form (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive)
          (QuantumGroup.LusztigFree.word u) (QuantumGroup.LusztigFree.word v))).coeff n := by
  rw [pairing_graphCartanDatum]
  by_cases huv : (v : Multiset I) = u
  · have hx : ((v.reverse : List I) : Multiset I) = (u.reverse : List I) := by
      rw [Multiset.coe_reverse, Multiset.coe_reverse, huv]
    rw [← QuantumGroup.LusztigFree.form_star _ (QuantumGroup.LusztigFree.word u),
      QuantumGroup.LusztigFree.star_word, QuantumGroup.LusztigFree.star_word]
    have key := KLRAlgebra.finrank_grading_eq_coeff_form_word D hfin k
      (KLRAlgebra.Seq.ofWord (ν := ((u.reverse : List I) : Multiset I)) u.reverse rfl)
      (KLRAlgebra.Seq.ofWord v.reverse hx) n
    rw [← wordIdem_of_eq, ← wordIdem_of_eq, ← map_homKLR_halfDegree _
      (fun s t => by
        rw [← pairing_graphCartanDatum]
        exact (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).symm s t) hx rfl n] at key
    rw [(Submodule.equivMapOfInjective _ (homKLR_injective hx rfl) _).finrank_eq]
    simp only [show ∀ (ν : Multiset I) (w : List I) (h : (w : Multiset I) = ν),
      List.ofFn (KLRAlgebra.Seq.ofWord w h).1 = w from fun ν w h =>
        List.ext_getElem (by rw [List.length_ofFn, KLRAlgebra.card_of_word h]) fun j h₁ h₂ => by
          rw [List.getElem_ofFn]; rfl] at key
    exact_mod_cast key
  · have h0 : halfDegree (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩)
        (KLRAlgebra.graphForm D.toSimpleGraphInclusive) v.reverse u.reverse n = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun η _ => halfHom_eq_zero_of_ne
        (by rw [Multiset.coe_reverse, Multiset.coe_reverse]; exact Ne.symm huv) η
    rw [h0, finrank_bot, form_word_eq_zero_of_coe_ne _ (Ne.symm huv)]
    simp

end Oriented

namespace U

variable {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
  [Fact (D.toSimpleGraphStrict = ⊥)] {X : Type v} [AddCommGroup X] {k : Type w} [Field k]
  {α : I → X} {h : I → X →+ ℤ} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h
    (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c)]

/-- For an orientation of a graph of finite type the 2-morphisms between two words of letters `F`
modulo bubbles are counted by Lusztig's form, if no bent arrow of `B` but zero is divisible by
bubbles. -/
theorem finrank_hBar_eq_coeff_form
    (hfin : (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType)
    (hα : ∀ i j, h i (α j) = (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).cartan i j)
    (hQ0 : ∀ i, KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![(KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing i i,
        (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing j j]
      (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j)
      (-(2 * (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing i j)))
    (hQs : ∀ s t, KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ t s =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ s t))
    (ht : ∀ i j, i ≠ j →
      IsUnit ((KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j).coeff
        (Finsupp.single 0
          (-(KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).cartan i j).toNat)))
    {a b : U k α h (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c}
    (f g : a ⟶ b) {u v : List I} (hf : f.1 = Spanning.Fword u) (hg : g.1 = Spanning.Fword v)
    (n : ℤ)
    (hinj :
      letI := grading k α h _ c (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive) hα hQ0 hQ
      ∀ t ∈ halfDegree (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩)
          (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing v.reverse u.reverse n,
        downLift hQ0 hQs f g hf hg t ∈ Grading.divisible f g 1 n → t = 0) :
    letI := grading k α h _ c (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive) hα hQ0 hQ
    (Module.finrank k (Grading.HBar (k := k) (smul_mem_grading_deg
        (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive) hα hQ0 hQ) f g n) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (QuantumGroup.LusztigFree.form (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive)
          (QuantumGroup.LusztigFree.word u) (QuantumGroup.LusztigFree.word v))).coeff n := by
  rw [finrank_hBar_eq_finrank_halfDegree _ hα hQ0 hQ hQs ht f g hf hg n hinj]
  exact finrank_halfDegree_eq_coeff_form D hfin k u v n

end U

end KacMoody

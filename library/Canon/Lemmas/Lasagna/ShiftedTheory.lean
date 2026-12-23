/-
A lasagna algebra that is not zero and shifts the quantum degree, for every `N`.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.Decomposition.Euler
import Canon.Lemmas.SingularHomology.EulerUnion
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The shifted product algebra

For every `N` the module of every link can be taken free of rank one in every bidegree, with every
diagram multiplying the labels into the bidegree moved by `(0, (1 - N) χ)`, except that two labels
of odd homological degree multiply to zero, as odd elements of a graded commutative algebra with
vanishing odd products do.  This is a lasagna algebra because the Euler characteristic is `0` on
radial surfaces and adds up under insertion, and because a renumbering has no sign where at most
one label is odd.

## Main definitions and results

* `Lasagna.ShiftedTheory.shiftedTheory R N`: the lasagna algebra.
* `Lasagna.ShiftedTheory.eulerCharacteristic_of_isRadial`: radial surfaces have `χ = 0`.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna.ShiftedTheory

variable {ι ι₁ ι₂ : Type}

/-- The points of a link of the sphere form a compact set. -/
theorem isCompact_carrier (K : SphereLink) : IsCompact K.carrier := by
  obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
  exact isCompact_iff_compactSpace.2 e.compactSpace

/-- The surface of a radial diagram has Euler characteristic `0`. -/
theorem eulerCharacteristic_of_isRadial {K : SphereLink} {D : Diagram (fun _ : Unit => K) K}
    (hD : D.IsRadial) : eulerCharacteristic D.surface.carrier = 0 := by
  obtain ⟨r, hr0, hr1, -, hc, -⟩ := hD
  have := isCompact_iff_compactSpace.1 (isCompact_carrier K)
  have : ContractibleSpace (Set.Icc r 1) :=
    (convex_Icc r 1).contractibleSpace (Set.nonempty_Icc.2 hr1.le)
  let f : K.carrier × Set.Icc r 1 → EuclideanSpace ℝ (Fin 4) := fun q =>
    (q.2 : ℝ) • ((q.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
  have hf : Continuous f := by fun_prop
  have hinj : Function.Injective f := fun a b h => by
    have ht : ∀ q : K.carrier × Set.Icc r 1, ‖f q‖ = q.2 := fun q => by
      simp [f, norm_smul, abs_of_pos (hr0.trans_le q.2.2.1)]
    have e : a.2 = b.2 := Subtype.ext ((ht a).symm.trans ((congrArg norm h).trans (ht b)))
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) e
    refine smul_right_injective _ (hr0.trans_le b.2.2.1).ne' ?_
    have h' : (a.2 : ℝ) • _ = (b.2 : ℝ) • _ := h
    rwa [e] at h'
  have hr : Set.range f = D.surface.carrier := by
    rw [hc]
    ext x
    exact ⟨fun ⟨q, hq⟩ => ⟨q.1, q.1.2, q.2, q.2.2, hq.symm⟩,
      fun ⟨p, hp, t, ht, hx⟩ => ⟨(⟨p, hp⟩, ⟨t, ht⟩), hx.symm⟩⟩
  obtain ⟨N, -, hK⟩ := K.exists_isHomologyFinite_carrier
  rw [← eulerCharacteristic_eq_of_homeomorph
      (((hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)),
    eulerCharacteristic_eq_of_homotopyEquiv
        ((((ContinuousMap.HomotopyEquiv.refl K.carrier).prodCongr
      (ContractibleSpace.hequiv_unit (Set.Icc r 1)).some)).trans
        (Homeomorph.prodPUnit K.carrier).toHomotopyEquiv)]
  exact hK

/-- The surface of an insertion has the sum of the two Euler characteristics. -/
theorem eulerCharacteristic_insertion [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink}
    {L₂ : ι₂ → SphereLink} {K T : SphereLink} (D₁ : Diagram L₁ K)
    (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (D : Diagram (Sum.elim L₁ L₂) T)
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) :
    eulerCharacteristic D.surface.carrier =
      eulerCharacteristic D₂.surface.carrier + eulerCharacteristic D₁.surface.carrier := by
  refine eulerCharacteristic_of_isUnionAlong D₁
    ((isCompact_carrier T).image continuous_subtype_val).isClosed ?_ D₂.disjoint'
    (D₂.inter_image' none) D₂.boundary_eq' h.2.2
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, -, rfl⟩ hp
  have := D₂.image_subset' none hp
  rw [mem_ball_zero_iff] at this
  simp at this

/-- At most one of the bidegrees has an odd homological degree. -/
def AtMostOneOdd (d : ι → ℤ × ℤ) : Prop := ∀ i j, Odd (d i).1 → Odd (d j).1 → i = j

/-- Where at most one label is odd a sum is odd exactly if one of its terms is. -/
theorem odd_sum_iff [Fintype ι] {d : ι → ℤ × ℤ} (h : AtMostOneOdd d) :
    Odd (∑ i, d i).1 ↔ ∃ i, Odd (d i).1 := by
  classical
  rw [Prod.fst_sum]
  refine ⟨fun ho => ?_, fun ⟨i, hi⟩ => ?_⟩
  · by_contra hn
    rw [not_exists] at hn
    exact Int.not_odd_iff_even.2 (Finset.even_sum _ fun i _ => Int.not_odd_iff_even.1 (hn i)) ho
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hi.add_even (Finset.even_sum _ fun j hj => Int.not_odd_iff_even.1 fun hj' =>
      (Finset.ne_of_mem_erase hj) (h j i hj' hi))

/-- Inserting labels with at most one odd degree as their sum keeps the number of odd labels at
most one. -/
theorem atMostOneOdd_elim_iff [Fintype ι₁] {d₁ : ι₁ → ℤ × ℤ} {d₂ : ι₂ → ℤ × ℤ} {q : ℤ × ℤ}
    (h : AtMostOneOdd d₁) (hq : Odd q.1 ↔ Odd (∑ i, d₁ i).1) :
    AtMostOneOdd (Sum.elim d₁ d₂) ↔ AtMostOneOdd fun i : Option ι₂ => i.elim q d₂ := by
  rw [odd_sum_iff h] at hq
  refine ⟨fun hs => ?_, fun ho => ?_⟩
  · rintro (_ | a) (_ | b) ha hb
    · rfl
    · obtain ⟨j, hj⟩ := hq.1 ha
      exact absurd (hs (.inl j) (.inr b) hj hb) Sum.inl_ne_inr
    · obtain ⟨j, hj⟩ := hq.1 hb
      exact absurd (hs (.inl j) (.inr a) hj ha) Sum.inl_ne_inr
    · exact congrArg some (Sum.inr.inj (hs (.inr a) (.inr b) ha hb))
  · rintro (a | a) (b | b) ha hb
    · exact congrArg Sum.inl (h a b ha hb)
    · exact absurd (ho none (some b) (hq.2 ⟨a, ha⟩) hb) (Option.some_ne_none b).symm
    · exact absurd (ho (some a) none ha (hq.2 ⟨b, hb⟩)) (Option.some_ne_none a)
    · exact congrArg Sum.inr (Option.some.inj (ho (some a) (some b) ha hb))

variable (R : Type) [CommRing R]

open Classical in
/-- The product of the labels if at most one of them is odd, and zero otherwise. -/
def oddFreeProduct [Fintype ι] (d : ι → ℤ × ℤ) : MultilinearMap R (fun _ : ι => R) R :=
  if AtMostOneOdd d then MultilinearMap.mkPiAlgebra R ι R else 0

open Classical in
/-- The value of the product. -/
theorem oddFreeProduct_apply [Fintype ι] (d : ι → ℤ × ℤ) (v : ι → R) :
    oddFreeProduct R d v = if AtMostOneOdd d then ∏ i, v i else 0 := by
  unfold oddFreeProduct
  split_ifs <;> simp

/-- Equal elements of the sum with a non-zero value have the same bidegree and value. -/
theorem eq_of_of_eq {a b : ℤ × ℤ} {x y : R}
    (h : DirectSum.of (fun _ : ℤ × ℤ => R) a x = DirectSum.of (fun _ : ℤ × ℤ => R) b y) :
    x = y ∧ (y ≠ 0 → a = b) := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨DirectSum.of_injective _ h, fun _ => rfl⟩
  · have ha := congrArg (fun z : ⨁ _ : ℤ × ℤ, R => z a) h
    have hb := congrArg (fun z : ⨁ _ : ℤ × ℤ, R => z b) h
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hab,
      DirectSum.of_eq_of_ne _ _ _ hab.symm] at ha hb
    exact ⟨ha.trans hb, fun hy => absurd hb.symm hy⟩

/-- Rank one in every bidegree on every link, every diagram multiplying the labels into the
bidegree moved by `(0, (1 - N) χ)`, two odd labels to zero. -/
def shiftedTheory (N : ℕ) : Theory.{0} R N where
  space _ _ := ModuleCat.of R R
  transport _ _ _ _ _ _ := LinearEquiv.refl R _
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate _ d := oddFreeProduct R d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    obtain ⟨-, F, -, -, -, -, hcar, -⟩ := h
    have e : eulerCharacteristic D.surface.carrier = eulerCharacteristic D'.surface.carrier :=
      eulerCharacteristic_eq_of_homeomorph
        (((F 1).toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hcar))
    simp only [Surface.degree, e]
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG _ _ _ hg₀ hT d d' v v' h
    classical
    have hv : ∀ i, v' (e i) = v i ∧ (v i ≠ 0 → d' (e i) = d i) := fun i => eq_of_of_eq R (h i)
    have hprod : ∏ i, (show R from v' i) = ∏ i, (show R from v i) :=
      (e.prod_comp fun i => (show R from v' i)).symm.trans (Finset.prod_congr rfl fun i _ =>
          (hv i).1)
    change DirectSum.of (fun _ : ℤ × ℤ => R) _ (oddFreeProduct R d' fun i => v' i) =
      _ • DirectSum.of (fun _ : ℤ × ℤ => R) _ (oddFreeProduct R d fun i => v i)
    rw [oddFreeProduct_apply, oddFreeProduct_apply, hprod]
    rcases eq_or_ne (∏ i, (show R from v i)) 0 with h0 | h0
    · simp [h0]
    · have hdeg : ∀ i, d' (e i) = d i := fun i => (hv i).2 fun hi =>
        h0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hiff : AtMostOneOdd d' ↔ AtMostOneOdd d := by
        refine ⟨fun hd a b ha hb => e.injective (hd _ _ (by rwa [hdeg]) (by rwa [hdeg])),
          fun hd a b ha hb => e.symm.injective (hd _ _ ?_ ?_)⟩ <;>
          simpa [← hdeg] using by assumption
      by_cases hd : AtMostOneOdd d
      · have hs : ∑ i, d' i = ∑ i, d i := (e.sum_comp d').symm.trans
          (Finset.sum_congr rfl fun i _ => hdeg i)
        have he : eulerCharacteristic D.surface.carrier = eulerCharacteristic D'.surface.carrier :=
          eulerCharacteristic_eq_of_homeomorph
            ((f.toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hG.1))
        rw [koszulSign_eq_one fun i j hij _ => ?_, Units.val_one, one_smul, if_pos hd,
          if_pos (hiff.2 hd)]
        · simp only [Surface.degree, hs, he]
        · by_contra hodd
          obtain ⟨hi, hj⟩ := Int.odd_mul.1 (Int.not_even_iff_odd.1 hodd)
          exact hij.ne (hd i j hi hj)
      · rw [if_neg hd, if_neg fun hd' => hd (hiff.1 hd'), map_zero, map_zero, smul_zero]
  evaluate_radial' := by
    intro K D hD p x
    simp only [Surface.degree, eulerCharacteristic_of_isRadial hD]
    simp [Prod.mk_zero_zero, oddFreeProduct, AtMostOneOdd]
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D h d₁ d₂ v₁ v₂
    classical
    have hdeg : D.surface.degree N (Sum.elim d₁ d₂) =
        D₂.surface.degree N fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂ := by
      simp only [Surface.degree, eulerCharacteristic_insertion D₁ D₂ D h, Fintype.sum_sum_type,
        Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
        mul_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> ring
    rw [hdeg]
    congr 1
    simp only [oddFreeProduct_apply, Fintype.prod_sum_type, Fintype.prod_option]
    by_cases h₁ : AtMostOneOdd d₁
    · have hq : Odd (D₁.surface.degree N d₁).1 ↔ Odd (∑ i, d₁ i).1 := by simp [Surface.degree]
      simp only [atMostOneOdd_elim_iff h₁ hq, if_pos h₁]
    · rw [if_neg h₁, if_neg fun hs => h₁ fun a b ha hb => Sum.inl.inj (hs (.inl a) (.inl b) ha hb),
        zero_mul, ite_self]

end Lasagna.ShiftedTheory

end

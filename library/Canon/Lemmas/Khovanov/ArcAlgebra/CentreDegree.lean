import Canon.Lemmas.Khovanov.ArcAlgebra.CentreTransfer
import Canon.Lemmas.SingularCohomology.SphereTorus

/-!
# Degrees on the corners

A matching of `2 n` points has `n` arcs, so a labelling of a corner with `t` labels `X` has degree
`2 t`.  The map to the cohomology of a power of a sphere of dimension `d` puts the tensor of such
a labelling in degree `d t`.
-/

open scoped TensorProduct Classical

noncomputable section

namespace AlgebraicTopology.IsSphereClass

open DirectSum

variable {S : Type} [TopologicalSpace S] {d : ℕ} {x : singularCohomologyB ℤ S ℤ d} {e : S}
  {Q : Type} [Fintype Q] (hx : IsSphereClass ℤ d x e) (heven : Even d) (hd : d ≠ 0)

/-- The tensor of a labelling is the product of the classes of the labelled factors. -/
theorem pure_eq_prod (ℓ : Q → Bool) :
    LabelTensor.pure ℓ = ∏ q ∈ Finset.univ.filter fun q => ℓ q = true,
      PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Q => DualNumber ℤ) q DualNumber.eps := by
  simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, LabelTensor.pure]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext q
  rw [Finset.prod_apply, Finset.prod_filter, Finset.prod_eq_single q]
  · simp [LabelTensor.vec]
  · intro p _ hp
    simp [Pi.mulSingle_eq_of_ne (Ne.symm hp)]
  · simp

/-- A product of classes of factors is homogeneous. -/
theorem exists_torusHom_prod_eq (T : Finset Q) :
    ∃ c, hx.torusHom heven hd Q (∏ q ∈ T,
        PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Q => DualNumber ℤ) q DualNumber.eps) =
      DirectSum.of (fun n => singularCohomologyB ℤ (Q → S) ℤ n) (d * T.card) c := by
  induction T using Finset.induction with
  | empty =>
    rw [Finset.card_empty, mul_zero]
    exact ⟨_, by rw [Finset.prod_empty, map_one]; rfl⟩
  | insert q T hq ih =>
    obtain ⟨c, hc⟩ := ih
    have hcard : d * (insert q T).card = d + d * T.card := by
      rw [Finset.card_insert_of_notMem hq, mul_add, mul_one, add_comm]
    rw [hcard, Finset.prod_insert hq, map_mul, hc, hx.torusHom_single,
      singularCohomologyRingMap_of, DirectSum.of_mul_of]
    exact ⟨_, rfl⟩

/-- The tensor of a labelling goes to degree `d` times the number of its labels `X`. -/
theorem torusHom_pure_apply_eq_zero (ℓ : Q → Bool) {i : ℕ}
    (hi : d * (Finset.univ.filter fun q => ℓ q = true).card ≠ i) :
    hx.torusHom heven hd Q (LabelTensor.pure ℓ) i = 0 := by
  rw [pure_eq_prod]
  obtain ⟨c, hc⟩ := exists_torusHom_prod_eq hx heven hd (Finset.univ.filter fun q => ℓ q = true)
  rw [hc]
  exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)

/-- The image is homogeneous exactly when the labellings that occur have that degree. -/
theorem torusHom_isHomogeneous_iff (k : ℤ) (t : ⨂[ℤ] _ : Q, DualNumber ℤ) :
    (∀ i : ℕ, (i : ℤ) ≠ k → hx.torusHom heven hd Q t i = 0) ↔
      ∀ ℓ : Q → Bool, LabelTensor.evalAt ℓ t ≠ 0 →
        ((d * (Finset.univ.filter fun q => ℓ q = true).card : ℕ) : ℤ) = k := by
  constructor
  · intro h ℓ hℓ
    by_contra hne
    refine hℓ ?_
    set p : (Q → Bool) → Prop := fun ℓ =>
      ((d * (Finset.univ.filter fun q => ℓ q = true).card : ℕ) : ℤ) = k
    set t' := ∑ ℓ' with p ℓ', LabelTensor.evalAt ℓ' t • LabelTensor.pure ℓ' with ht'
    have ht : t = t' := by
      refine (hx.torusHom_bijective heven hd Q).1 (DFinsupp.ext fun i => ?_)
      by_cases hik : (i : ℤ) = k
      · conv_lhs => rw [← LabelTensor.sum_evalAt_smul_pure t,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ p]
        rw [map_add, DirectSum.add_apply, ← ht', add_eq_left, map_sum,
          DFinsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun ℓ' hℓ' => ?_
        rw [map_smul, DirectSum.smul_apply, torusHom_pure_apply_eq_zero, smul_zero]
        exact fun e => (Finset.mem_filter.1 hℓ').2 (by simp only [p]; omega)
      · rw [h i hik, ht', map_sum, DFinsupp.finsetSum_apply]
        refine (Finset.sum_eq_zero fun ℓ' hℓ' => ?_).symm
        rw [map_smul, DirectSum.smul_apply, torusHom_pure_apply_eq_zero, smul_zero]
        intro e
        have := (Finset.mem_filter.1 hℓ').2
        simp only [p] at this
        omega
    rw [ht, ht', map_sum]
    refine Finset.sum_eq_zero fun ℓ' hℓ' => ?_
    rw [map_smul, LabelTensor.evalAt_pure, if_neg, smul_zero]
    rintro rfl
    exact hne (Finset.mem_filter.1 hℓ').2
  · intro h i hi
    rw [← LabelTensor.sum_evalAt_smul_pure t, map_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [map_smul, DirectSum.smul_apply]
    by_cases hc : LabelTensor.evalAt ℓ t = 0
    · rw [hc]
      exact zero_smul ℤ _
    · rw [torusHom_pure_apply_eq_zero, smul_zero]
      have := h ℓ hc
      omega

end AlgebraicTopology.IsSphereClass

namespace CrossinglessMatching

/-- A matching of `2 n` points has `n` arcs. -/
theorem card_circles_self {n : ℕ} (a : CrossinglessMatching n) :
    Fintype.card (Quotient (a.circles a)) = n := by
  have h : ∀ q : Quotient (a.circles a),
      (Finset.univ.filter fun i : Fin (2 * n) => Quotient.mk _ i = q).card = 2 := by
    refine Quotient.ind fun i => Finset.card_eq_two.2 ⟨i, a.pair i, (a.pair_ne i).symm, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro e
      rcases (circles_self a).1 (Quotient.exact e) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [← h, a.involutive])
    · rintro (rfl | rfl)
      · rfl
      · exact (Quotient.sound (circles_pair_left a a i)).symm
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * n))))
    (t := Finset.univ) (f := fun i => Quotient.mk (a.circles a) i) fun _ _ => Finset.mem_univ _
  simp only [h, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at this
  omega

end CrossinglessMatching

namespace KhovanovArc

variable {n : ℕ}

attribute [local implicit_reducible] Generator

/-- The labels `X` of a corner, counted on the arcs. -/
theorem card_labels (a c : Matching n) (ℓ : Circle (vertical n) (verticalState n) a c → Bool) :
    (Finset.univ.filter fun q => (ℓ ∘ (circleEquiv a c).symm) q = true).card =
      (Finset.univ.filter fun C => ℓ C = true).card :=
  Finset.card_equiv (circleEquiv a c).symm fun q => by simp

/-- The degree of a labelling of a corner is twice its number of labels `X`. -/
theorem degree_corner (a : Matching n) (ℓ : Circle (vertical n) (verticalState n) a a → Bool) :
    Generator.degree (⟨(a, a), ℓ⟩ : Generator (vertical n) (verticalState n)) =
      ((2 * (Finset.univ.filter fun C => ℓ C = true).card : ℕ) : ℤ) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun C => ℓ C = true
  have hc : Fintype.card (Circle (vertical n) (verticalState n) a a) = n :=
    (Fintype.card_congr (circleEquiv a a)).trans (CrossinglessMatching.card_circles_self _)
  simp only [Generator.degree, Bool.not_eq_true, Finset.card_univ, hc] at h ⊢
  omega

/-- An element on the corners is homogeneous when its components are. -/
theorem isHomogeneous_iff {z : Generator (vertical n) (verticalState n) → ℤ}
    [Fintype (CrossinglessMatching n)]
    {u : (a : CrossinglessMatching n) → _root_.ArcAlgebra.Summand ℤ (DualNumber ℤ) a a}
    (h : _root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u = toArc z) (k : ℤ) :
    (∀ g, z g ≠ 0 → Generator.degree g = k) ↔
      ∀ a, ∀ ℓ : Quotient (a.circles a) → Bool, LabelTensor.evalAt ℓ (u a) ≠ 0 →
        ((2 * (Finset.univ.filter fun q => ℓ q = true).card : ℕ) : ℤ) = k := by
  have hz : z = ofArc (_root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u) := by
    rw [h, ← toArc_symm_apply, toArc.symm_apply_apply]
  constructor
  · intro hk A ℓ hℓ
    let a := Matching.ofCrossingless A
    let ℓ' : Circle (vertical n) (verticalState n) a a → Bool := ℓ ∘ circleEquiv a a
    have hℓ' : ℓ' ∘ (circleEquiv a a).symm = ℓ := funext fun q => congrArg ℓ ((circleEquiv a a).apply_symm_apply q)
    have hg : z ⟨(a, a), ℓ'⟩ ≠ 0 := by
      rw [hz, ofArc_apply]
      exact fun e => hℓ (by rw [← e, hℓ', _root_.ArcAlgebra.component_diagonal]; rfl)
    have := hk _ hg
    rwa [degree_corner, ← card_labels a a ℓ', hℓ'] at this
  · intro hk g hg
    by_cases hac : g.1.1 = g.1.2
    · obtain ⟨⟨a, c⟩, ℓ⟩ := g
      obtain rfl : a = c := hac
      rw [degree_corner, ← card_labels a a ℓ]
      refine hk a.toCrossingless _ fun e => hg ?_
      rw [hz, ofArc_apply, _root_.ArcAlgebra.component_diagonal]
      exact e
    · exact absurd (eq_zero_of_toArc_eq_diagonal h g hac) hg

end KhovanovArc

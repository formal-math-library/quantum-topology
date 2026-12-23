import Canon.Lemmas.Khovanov.ArcAlgebra.Centre
import Canon.Lemmas.Khovanov.ArcAlgebra.CentreCircles
import Canon.Lemmas.Khovanov.ArcAlgebra.LabelTensor

/-!
# The centre of the arc algebra in coordinates

The labellings of the circles of two matchings are a basis of the arc algebra `⊕ A^{⊗ circles}`.
A contraction against a corner `_c H_c` has no handles and one outgoing circle in each component,
so it merges tensor factors.  Hence the elements that commute with all contractions are the
compatible families on the corners.
-/

open scoped TensorProduct Classical
open TangleB

noncomputable section

namespace KhovanovArc

open LabelTensor

section Surface

variable {C C' C₁ C₂ K : Type*}

/-- A coefficient of a product of labels is the value of a disc with these labels. -/
theorem coeff_prod_vec (b : Bool) (s : Finset C) (ℓ : C → Bool) :
    coeff b (∏ x ∈ s, vec (ℓ x)) =
      pieceValue 0 ((s.filter fun x => ℓ x = true).card + if b = false then 1 else 0) := by
  have h : ∏ x ∈ s, vec (ℓ x) = DualNumber.eps ^ (s.filter fun x => ℓ x = true).card := by
    simp only [vec]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [h]
  generalize (s.filter fun x => ℓ x = true).card = t
  rcases t with _ | _ | t
  · cases b <;> simp [coeff, pieceValue]
  · cases b <;> simp [coeff, pieceValue]
  · rw [pow_succ, pow_succ, mul_assoc, DualNumber.eps_mul_eps, mul_zero]
    cases b <;> simp [pieceValue]

variable [Fintype C] [Fintype C'] [Fintype C₁] [Fintype C₂] [DecidableEq C] [DecidableEq C']
  [DecidableEq C₁] [DecidableEq C₂] [Fintype K] [DecidableEq K]

omit [DecidableEq C] [DecidableEq C'] [Fintype K] in
/-- A component with enough incoming circles for its saddles has no handle. -/
theorem genusOfSaddles_eq_zero {ι : C → K} {ο : C' → K} (hο : Function.Surjective ο)
    (s : K → ℕ) {k : K} (h : s k ≤ (Finset.univ.filter fun x => ι x = k).card) :
    genusOfSaddles ι ο s k = 0 := by
  obtain ⟨y, hy⟩ := hο k
  have h' : 1 ≤ (Finset.univ.filter fun y => ο y = k).card :=
    Finset.card_pos.2 ⟨y, by simp [hy]⟩
  unfold genusOfSaddles
  omega

omit [DecidableEq C] in
/-- Without handles and with one outgoing circle in each component a surface merges. -/
theorem surfaceCoeff_of_bijective {ι : C → K} {ο : C' → K} {g : K → ℕ} (hg : ∀ k, g k = 0)
    (hο : Function.Bijective ο) {f : C → C'} (hf : ∀ x, ο (f x) = ι x) (ℓ : C → Bool)
    (ℓ' : C' → Bool) :
    surfaceCoeff ι ο g ℓ ℓ' = ∏ y, coeff (ℓ' y) (∏ x with f x = y, vec (ℓ x)) := by
  rw [surfaceCoeff, ← (Equiv.ofBijective ο hο).prod_comp]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [coeff_prod_vec, hg, Finset.filter_filter]
  congr 2
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [← hf x]
    exact and_congr_left fun _ => hο.1.eq_iff
  · split_ifs with h
    · refine Finset.card_eq_one.2 ⟨y, Finset.ext fun z => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun e => hο.1 e.1, fun e => ⟨congrArg ο e, e ▸ h⟩⟩
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z _ e => h ?_)
      exact hο.1 e.1 ▸ e.2

variable {Q Q₁ Q₂ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
  [DecidableEq Q₂]

omit [DecidableEq C₁] [DecidableEq C₂] [DecidableEq Q₁] [DecidableEq Q₂] in
/-- Such a surface with two families of incoming circles multiplies two merges. -/
theorem sum_surfaceCoeff_smul_pure {ι : C₁ ⊕ C₂ → K} {ο : C' → K} {g : K → ℕ}
    (hg : ∀ k, g k = 0) (hο : Function.Bijective ο) (e : C' ≃ Q) (e₁ : C₁ ≃ Q₁) (e₂ : C₂ ≃ Q₂)
    {F₁ : Q₁ → Q} {F₂ : Q₂ → Q} (hF₁ : ∀ x, ο (e.symm (F₁ (e₁ x))) = ι (.inl x))
    (hF₂ : ∀ x, ο (e.symm (F₂ (e₂ x))) = ι (.inr x)) (ℓ₁ : C₁ → Bool) (ℓ₂ : C₂ → Bool) :
    ∑ ℓ' : C' → Bool, surfaceCoeff ι ο g (Sum.elim ℓ₁ ℓ₂) ℓ' • pure (ℓ' ∘ e.symm) =
      _root_.ArcAlgebra.mergeAlong ℤ (DualNumber ℤ) F₁ (pure (ℓ₁ ∘ e₁.symm)) *
        _root_.ArcAlgebra.mergeAlong ℤ (DualNumber ℤ) F₂ (pure (ℓ₂ ∘ e₂.symm)) := by
  refine ext_evalAt fun ℓ => ?_
  have hmerge₁ : ∀ x, _root_.ArcAlgebra.mergeAlong ℤ (DualNumber ℤ) F₁ x =
      EdgeProduct.push ℤ (DualNumber ℤ) F₁ x := fun x => rfl
  have hmerge₂ : ∀ x, _root_.ArcAlgebra.mergeAlong ℤ (DualNumber ℤ) F₂ x =
      EdgeProduct.push ℤ (DualNumber ℤ) F₂ x := fun x => rfl
  have hiff : ∀ ℓ' : C' → Bool, ℓ = ℓ' ∘ e.symm ↔ ℓ' = ℓ ∘ e := fun ℓ' =>
    ⟨fun h => funext fun y => by simp [h], fun h => funext fun o => by simp [h]⟩
  simp only [map_sum, map_smul, smul_eq_mul, evalAt_pure, hiff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [surfaceCoeff_of_bijective hg hο
    (f := fun x => e.symm (Sum.elim (F₁ ∘ e₁) (F₂ ∘ e₂) x))
    (Sum.rec hF₁ hF₂)]
  simp only [hmerge₁, hmerge₂, LabelTensor.pure, push_tprod_eq, PiTensorProduct.tprod_mul_tprod, evalAt_tprod,
    Pi.mul_apply]
  rw [← e.prod_comp fun o => coeff (ℓ o)
    ((∏ x with F₁ x = o, vec ((ℓ₁ ∘ e₁.symm) x)) * ∏ x with F₂ x = o, vec ((ℓ₂ ∘ e₂.symm) x))]
  refine Finset.prod_congr rfl fun y _ => ?_
  simp only [Function.comp_apply]
  congr 1
  simp only [Finset.prod_filter, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, Equiv.symm_apply_eq]
  rw [← e₁.prod_comp fun x => if F₁ x = e y then vec (ℓ₁ (e₁.symm x)) else 1,
    ← e₂.prod_comp fun x => if F₂ x = e y then vec (ℓ₂ (e₂.symm x)) else 1]
  simp only [Equiv.symm_apply_apply]
  congr!

end Surface

variable {n : ℕ}

open CrossinglessMatching

attribute [local implicit_reducible] Generator

/-- A matching is determined by its crossingless matching. -/
theorem toCrossingless_injective : Function.Injective (Matching.toCrossingless (n := n)) :=
  Matching.equivCrossingless.injective

/-! ### The basis of labellings -/

/-- The tensor of a labelling, in its block. -/
def blockVec (g : Generator (vertical n) (verticalState n)) :
    _root_.ArcAlgebra ℤ (DualNumber ℤ) n :=
  _root_.ArcAlgebra.single ℤ (DualNumber ℤ) g.1.2.toCrossingless g.1.1.toCrossingless
    (pure (g.2 ∘ (circleEquiv g.1.1 g.1.2).symm))

/-- The coefficients of the labellings. -/
def ofArc :
    _root_.ArcAlgebra ℤ (DualNumber ℤ) n →ₗ[ℤ] (Generator (vertical n) (verticalState n) → ℤ) :=
  LinearMap.pi fun g => (evalAt (g.2 ∘ (circleEquiv g.1.1 g.1.2).symm)).comp
    (_root_.ArcAlgebra.component g.1.2.toCrossingless g.1.1.toCrossingless)

/-- The coordinate of an element at a generator is its component there, evaluated at the labels. -/
theorem ofArc_apply (z : _root_.ArcAlgebra ℤ (DualNumber ℤ) n)
    (g : Generator (vertical n) (verticalState n)) :
    ofArc z g = evalAt (g.2 ∘ (circleEquiv g.1.1 g.1.2).symm)
      (_root_.ArcAlgebra.component g.1.2.toCrossingless g.1.1.toCrossingless z) := rfl

/-- The block vectors go to the standard basis. -/
theorem ofArc_blockVec (g : Generator (vertical n) (verticalState n)) :
    ofArc (blockVec g) = Pi.single g 1 := by
  funext g'
  obtain ⟨⟨a, c⟩, ℓ⟩ := g
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := g'
  rw [ofArc_apply, blockVec]
  by_cases h : c = c' ∧ a = a'
  · obtain ⟨rfl, rfl⟩ := h
    rw [_root_.ArcAlgebra.component_single_self, evalAt_pure, Pi.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · congr 1
      funext y
      simpa using congrFun e (circleEquiv a c y)
    · rw [eq_of_heq (Sigma.mk.inj e).2]
  · rw [_root_.ArcAlgebra.component_single_of_ne _ fun e =>
      h ⟨toCrossingless_injective e.1, toCrossingless_injective e.2⟩, map_zero, Pi.single_apply,
      if_neg]
    exact fun e => h ⟨(congrArg (fun v => v.1.2) e).symm, (congrArg (fun v => v.1.1) e).symm⟩

/-- An element is determined by its coordinates. -/
theorem ofArc_injective : Function.Injective (ofArc (n := n)) := fun z z' h => by
  refine _root_.ArcAlgebra.ext_component fun B A => ext_evalAt fun ℓ => ?_
  have h' := congrFun h ⟨(Matching.ofCrossingless A, Matching.ofCrossingless B),
    fun q => ℓ (circleEquiv _ _ q)⟩
  have hℓ : (fun q => ℓ (circleEquiv (Matching.ofCrossingless A) (Matching.ofCrossingless B) q)) ∘
      (circleEquiv (Matching.ofCrossingless A) (Matching.ofCrossingless B)).symm = ℓ :=
    funext fun q => by simp
  simp only [ofArc_apply, hℓ] at h'
  exact h'

/-- The coordinates of a combination of block vectors are its coefficients. -/
theorem ofArc_linearCombination (x : Generator (vertical n) (verticalState n) → ℤ) :
    ofArc (Fintype.linearCombination ℤ blockVec x) = x := by
  funext g
  simp [Fintype.linearCombination_apply, map_sum, ofArc_blockVec, Pi.single_apply,
    Finset.sum_apply]

/-- The functions on the labellings are the arc algebra. -/
def toArc :
    (Generator (vertical n) (verticalState n) → ℤ) ≃ₗ[ℤ] _root_.ArcAlgebra ℤ (DualNumber ℤ) n where
  __ := Fintype.linearCombination ℤ blockVec
  invFun := ofArc
  left_inv := ofArc_linearCombination
  right_inv z := ofArc_injective (ofArc_linearCombination (ofArc z))

/-- The element with given coordinates is their combination of block vectors. -/
theorem toArc_apply (x : Generator (vertical n) (verticalState n) → ℤ) :
    toArc x = ∑ g, x g • blockVec g :=
  Fintype.linearCombination_apply ℤ blockVec x

/-- The inverse of the coordinate equivalence takes coordinates. -/
theorem toArc_symm_apply (z : _root_.ArcAlgebra ℤ (DualNumber ℤ) n) : toArc.symm z = ofArc z :=
  rfl

/-! ### Contractions against a corner -/

/-- Every point of the vertical code shares its piece with the bottom point of its index. -/
theorem mk_bottomPoint_index (f g : (vertical n).Dart → (vertical n).Dart)
    (p : Point (vertical n)) :
    Quotient.mk (pieceSetoid (vertical n) f g) (bottomPoint (index p)) = Quotient.mk _ p :=
  Quotient.sound (Relation.EqvGen.mono (fun _ _ => Or.inr) _ _ (circleSetoid_index g p))

/-- The top point of an index shares its piece with the bottom point. -/
theorem mk_toTop (f g : (vertical n).Dart → (vertical n).Dart) (p : Point (vertical n)) :
    Quotient.mk (pieceSetoid (vertical n) f g) (toTop (vertical n) p) =
      Quotient.mk _ (bottomPoint (index p)) := by
  rcases p with (x | i | i) | l
  · exact x.1.elim0
  · exact (mk_bottomPoint_index f g (toTop (vertical n) (Sum.inl (Sum.inr (Sum.inl i))))).symm
  · exact (mk_bottomPoint_index f g (toTop (vertical n) (Sum.inl (Sum.inr (Sum.inr i))))).symm
  · exact l.elim0

/-- The saddles of a component are at most as many as its circles of a corner. -/
theorem topSaddles_le {C : Type*} [Fintype C] [DecidableEq C]
    {f g : (vertical n).Dart → (vertical n).Dart} {ι : C → Piece (vertical n) f g}
    (c : Matching n) (φ : Fin (2 * n) → C)
    (hι : ∀ j, ι (φ j) = Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr j))))
    (hφ : ∀ i j, φ i = φ j → (c.toCrossingless.circles c.toCrossingless) i j)
    (k : Piece (vertical n) f g) :
    topSaddles (vertical n) f g k ≤ (Finset.univ.filter fun x => ι x = k).card := by
  unfold topSaddles
  set J := Finset.univ.filter fun j : Fin (2 * n) =>
    Quotient.mk (pieceSetoid (vertical n) f g) (Sum.inl (Sum.inr (Sum.inr j))) = k with hJ
  have h1 : J.card ≤ 2 * (J.image φ).card := by
    refine Finset.card_le_mul_card_image J 2 fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    refine (Finset.card_le_card (t := {i, c.partner i}) fun j hj => ?_).trans Finset.card_le_two
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (circles_self c.toCrossingless).1 (hφ i j (Finset.mem_filter.1 hj).2.symm) with e | e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have h2 : (J.image φ).card ≤ (Finset.univ.filter fun x => ι x = k).card := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [hJ, Finset.mem_filter] at hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hι i).trans hi.2⟩
  omega

/-- Bottom points on one circle of a matching closed by itself are joined in the circles of the
matching. -/
theorem circles_of_mk_eq (c : Matching n) {i j : Fin (2 * n)}
    (h : (Quotient.mk _ (bottomPoint i) : Circle (vertical n) (verticalState n) c c) =
      Quotient.mk _ (bottomPoint j)) :
    (c.toCrossingless.circles c.toCrossingless) i j :=
  Quotient.exact (congrArg (circleEquiv c c) h)

/-- Contracting a corner from the left merges. -/
theorem sum_left_corner (a c : Matching n)
    (ℓ₁ : Circle (vertical n) (verticalState n) c c → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) a c → Bool) :
    ∑ ℓ', leftSurfaceCoeff (vertical n) (verticalState n) a c c ℓ₁ ℓ₂ ℓ' •
        pure (ℓ' ∘ (circleEquiv a c).symm) =
      _root_.ArcAlgebra.resRight ℤ (DualNumber ℤ) c.toCrossingless a.toCrossingless
          (pure (ℓ₁ ∘ (circleEquiv c c).symm)) * pure (ℓ₂ ∘ (circleEquiv a c).symm) := by
  have hο := pieceOfSecond_bijective (f := closing (vertical n) (verticalState n) a c)
    (g := closing (vertical n) (verticalState n) a c) fun p q h => Relation.EqvGen.rel p q h
  rw [← _root_.ArcAlgebra.mergeAlong_eq_self ℤ (DualNumber ℤ) (f := id) (fun _ => rfl)
      (pure (ℓ₂ ∘ (circleEquiv a c).symm))]
  simp only [leftSurfaceCoeff]
  refine sum_surfaceCoeff_smul_pure (fun k => genusOfSaddles_eq_zero hο.2 _ ?_) hο
    (circleEquiv a c) (circleEquiv c c) (circleEquiv a c) ?_ ?_ ℓ₁ ℓ₂
  · refine topSaddles_le c (fun j => .inl (Quotient.mk _ (bottomPoint j))) (fun j => ?_)
      (fun i j h => circles_of_mk_eq c (Sum.inl_injective h)) k
    rfl
  · refine Quotient.ind fun p => ?_
    exact (mk_toTop _ _ p).symm
  · refine Quotient.ind fun p => ?_
    exact mk_bottomPoint_index _ _ p

/-- Contracting a corner from the right merges. -/
theorem sum_right_corner (c d : Matching n)
    (ℓ₁ : Circle (vertical n) (verticalState n) c d → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) c c → Bool) :
    ∑ ℓ', leftSurfaceCoeff (vertical n) (verticalState n) c c d ℓ₁ ℓ₂ ℓ' •
        pure (ℓ' ∘ (circleEquiv c d).symm) =
      pure (ℓ₁ ∘ (circleEquiv c d).symm) *
        _root_.ArcAlgebra.resLeft ℤ (DualNumber ℤ) d.toCrossingless c.toCrossingless
          (pure (ℓ₂ ∘ (circleEquiv c c).symm)) := by
  have hο := pieceOfSecond_bijective (f := closing (vertical n) (verticalState n) c c)
    (g := closing (vertical n) (verticalState n) c d) fun p q h =>
      circleSetoid_of_linked_corner c d h
  rw [← _root_.ArcAlgebra.mergeAlong_eq_self ℤ (DualNumber ℤ) (f := id) (fun _ => rfl)
      (pure (ℓ₁ ∘ (circleEquiv c d).symm))]
  simp only [leftSurfaceCoeff]
  refine sum_surfaceCoeff_smul_pure (fun k => genusOfSaddles_eq_zero hο.2 _ ?_) hο
    (circleEquiv c d) (circleEquiv c d) (circleEquiv c c) ?_ ?_ ℓ₁ ℓ₂
  · refine topSaddles_le c (fun j => .inr (Quotient.mk _ (bottomPoint j))) (fun j => ?_)
      (fun i j h => circles_of_mk_eq c (Sum.inr_injective h)) k
    exact mk_bottomPoint_index _ _ (Sum.inl (Sum.inr (Sum.inr j)))
  · refine Quotient.ind fun p => ?_
    exact (mk_toTop _ _ p).symm
  · refine Quotient.ind fun p => ?_
    exact mk_bottomPoint_index _ _ p

/-- The product of two basis vectors has the contraction coefficients as coordinates. -/
theorem leftMul_single (h v w : Generator (vertical n) (verticalState n)) :
    leftMul (vertical n) (verticalState n) (Pi.single h 1) (Pi.single v 1) w =
      leftCoeff (vertical n) (verticalState n) h v w := by
  simp [leftMul, bilinearOfCoeff, Pi.single_apply]

/-- The product with a corner is the product of the arc algebra on block vectors. -/
theorem toArc_leftMul_single {h v : Generator (vertical n) (verticalState n)}
    (hcorner : h.1.1 = h.1.2 ∨ v.1.1 = v.1.2) :
    toArc (leftMul (vertical n) (verticalState n) (Pi.single h 1) (Pi.single v 1)) =
      _root_.ArcAlgebra.mul (R := ℤ) (A := DualNumber ℤ) 0 (blockVec h) (blockVec v) := by
  obtain ⟨⟨c, d⟩, ℓ₁⟩ := h
  obtain ⟨⟨a, c'⟩, ℓ₂⟩ := v
  rw [toArc_apply]
  simp only [leftMul_single]
  conv_rhs => rw [blockVec, blockVec]
  rw [_root_.ArcAlgebra.mul_single_single (R := ℤ) (A := DualNumber ℤ) 0 (d.toCrossingless, c.toCrossingless)
    (c'.toCrossingless, a.toCrossingless)]
  by_cases hc : c' = c
  · subst hc
    rw [if_pos rfl]
    rw [show (∑ w, leftCoeff (vertical n) (verticalState n) ⟨(c', d), ℓ₁⟩ ⟨(a, c'), ℓ₂⟩ w •
        blockVec w) = ∑ ℓ', leftSurfaceCoeff (vertical n) (verticalState n) a c' d ℓ₁ ℓ₂ ℓ' •
          blockVec ⟨(a, d), ℓ'⟩ from ?_]
    · simp only [blockVec, ← map_smul]
      refine (map_sum (_root_.ArcAlgebra.single ℤ (DualNumber ℤ) d.toCrossingless a.toCrossingless)
        _ _).symm.trans (congrArg _ ?_)
      rcases hcorner with e | e
      · change c' = d at e
        subst e
        rw [_root_.ArcAlgebra.mulSummand_corner_left]
        exact sum_left_corner a c' ℓ₁ ℓ₂
      · change a = c' at e
        subst e
        rw [_root_.ArcAlgebra.mulSummand_corner_right]
        exact sum_right_corner a d ℓ₁ ℓ₂
    · refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single (a, d) ?_ ?_).trans ?_)
      · rintro ⟨a', d'⟩ - hne
        refine Finset.sum_eq_zero fun ℓ' _ => ?_
        have h0 : leftCoeff (vertical n) (verticalState n) ⟨(c', d), ℓ₁⟩ ⟨(a, c'), ℓ₂⟩
            ⟨(a', d'), ℓ'⟩ = 0 := dif_neg fun e => hne (Prod.ext e.2.1 e.2.2)
        rw [h0, zero_smul]
      · simp
      · refine Finset.sum_congr rfl fun ℓ' _ => ?_
        simp [leftCoeff]
  · rw [if_neg fun e => hc (toCrossingless_injective e)]
    refine Finset.sum_eq_zero fun w _ => ?_
    obtain ⟨⟨a', d'⟩, ℓ'⟩ := w
    have h0 : leftCoeff (vertical n) (verticalState n) ⟨(c, d), ℓ₁⟩ ⟨(a, c'), ℓ₂⟩
        ⟨(a', d'), ℓ'⟩ = 0 := dif_neg fun e => hc e.1
    rw [h0, zero_smul]

/-- The product is the bilinear extension of the products of basis vectors. -/
theorem leftMul_eq_sum (x y : Generator (vertical n) (verticalState n) → ℤ) :
    leftMul (vertical n) (verticalState n) x y = ∑ g, ∑ g', (x g * y g') •
      leftMul (vertical n) (verticalState n) (Pi.single g 1) (Pi.single g' 1) := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, leftMul_single]
  rfl

/-- The bridge respects products with elements on the corners. -/
theorem toArc_leftMul {x y : Generator (vertical n) (verticalState n) → ℤ}
    (hcorner : (∀ g, g.1.1 ≠ g.1.2 → x g = 0) ∨ ∀ g, g.1.1 ≠ g.1.2 → y g = 0) :
    toArc (leftMul (vertical n) (verticalState n) x y) =
      _root_.ArcAlgebra.mul (R := ℤ) (A := DualNumber ℤ) 0 (toArc x) (toArc y) := by
  rw [leftMul_eq_sum, toArc_apply x, toArc_apply y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  rw [mul_comm (y g')]
  by_cases h : g.1.1 = g.1.2 ∨ g'.1.1 = g'.1.2
  · rw [toArc_leftMul_single h]
  · push Not at h
    rcases hcorner with hz | hz
    · simp [hz g h.1]
    · simp [hz g' h.2]

/-- An element is on the corners when its image is. -/
theorem eq_zero_of_toArc_eq_diagonal {x : Generator (vertical n) (verticalState n) → ℤ}
    [Fintype (CrossinglessMatching n)]
    {u : (a : CrossinglessMatching n) → _root_.ArcAlgebra.Summand ℤ (DualNumber ℤ) a a}
    (h : _root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u = toArc x)
    (g : Generator (vertical n) (verticalState n)) (hg : g.1.1 ≠ g.1.2) : x g = 0 := by
  rw [← toArc.symm_apply_apply x, ← h, toArc_symm_apply, ofArc_apply,
    _root_.ArcAlgebra.component_diagonal_of_ne _ fun e => hg (toCrossingless_injective e).symm,
    map_zero]

/-- An element of a diagonal summand has no coordinates off the diagonal. -/
theorem ofArc_single_eq_zero (b : CrossinglessMatching n)
    (u : _root_.ArcAlgebra.Summand ℤ (DualNumber ℤ) b b)
    (g : Generator (vertical n) (verticalState n)) (hg : g.1.1 ≠ g.1.2) :
    ofArc (_root_.ArcAlgebra.single ℤ (DualNumber ℤ) b b u) g = 0 := by
  rw [ofArc_apply, _root_.ArcAlgebra.component_single_of_ne _ fun e =>
    hg (toCrossingless_injective (e.2.symm.trans e.1)), map_zero]

/-- The elements that commute with all contractions are the compatible families on the corners. -/
theorem leftMul_comm_iff [Fintype (CrossinglessMatching n)]
    (z : Generator (vertical n) (verticalState n) → ℤ) :
    (∀ x, leftMul (vertical n) (verticalState n) z x =
        leftMul (vertical n) (verticalState n) x z) ↔
      ∃ u ∈ _root_.ArcAlgebra.compatibleFamilies ℤ (DualNumber ℤ) n,
        _root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u = toArc z := by
  constructor
  · intro hz
    have hd := _root_.ArcAlgebra.diagonal_component_of_commute (R := ℤ) (A := DualNumber ℤ) 0 (toArc z) fun a => by
      have hc := ofArc_single_eq_zero a (1 : _root_.ArcAlgebra.Summand ℤ (DualNumber ℤ) a a)
      have h := congrArg toArc (hz (ofArc (_root_.ArcAlgebra.single ℤ (DualNumber ℤ) a a 1)))
      rwa [toArc_leftMul (Or.inr hc), toArc_leftMul (Or.inl hc), ← toArc_symm_apply,
        toArc.apply_symm_apply] at h
    have hc := eq_zero_of_toArc_eq_diagonal hd
    refine (_root_.ArcAlgebra.commutes_iff (R := ℤ) (A := DualNumber ℤ) 0 _).1 fun x => ?_
    have h := congrArg toArc (hz (toArc.symm x))
    rwa [toArc_leftMul (Or.inl hc), toArc_leftMul (Or.inr hc), toArc.apply_symm_apply] at h
  · rintro ⟨u, hu, h⟩ x
    have hc := eq_zero_of_toArc_eq_diagonal h
    apply toArc.injective
    rw [toArc_leftMul (Or.inl hc), toArc_leftMul (Or.inr hc)]
    exact (_root_.ArcAlgebra.commutes_iff (R := ℤ) (A := DualNumber ℤ) 0 _).2 ⟨u, hu, h⟩ _

end KhovanovArc

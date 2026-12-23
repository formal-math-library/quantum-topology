/-
The bead sum of the Drinfeld double for a code with one underpassing and one overpassing arc in
every component is Kuperberg's contraction.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.DoubleIntegral
import Canon.Lemmas.Hennings.BracketPresentation
import Canon.Lemmas.Kuperberg.TwistInvariance

/-!
# The bead sum of the Drinfeld double as a contraction

Let `D(H)` be the Drinfeld double of a finite-dimensional Hopf algebra `H`, with the R-matrix
`∑ eᵢ ⊗ eⁱ` and a ribbon element. In the Hennings algorithm an underpass carries an element of `H`
and an overpass a linear form on `H`. So the word of a component which is passed under first and
over afterwards is a product `f h`, and the right integral `f h ↦ f(e_L) μ(h)` splits it. The sum
over all crossings is then Kuperberg's contraction for the Heegaard diagram which has a lower circle
through the overpasses and an upper circle through the underpasses of every component.

## Main results

* `FurtherProofs.KuperbergHennings.bracket_mul_eq_framedContraction`: the identity, with the
  powers of `q` written out.
* `FurtherProofs.KuperbergHennings.exists_bracket_eq_zpow_mul_framedContraction`: the identity up
  to a power of `β b`, for the balancing element `β b` and any way of writing the R-matrix.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

noncomputable section

namespace FurtherProofs.KuperbergHennings

open Hopf Hopf.DrinfeldDouble Kuperberg

section Antipode

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

omit [Module.Finite k A] in
/-- A power of the antipode after the antipode is the next power. -/
theorem antipodePow_antipode {G : Aˣ} (hG : IsPivotalElem k (G : A)) (h : ℤ) (x : A) :
    Hennings.antipodePow k G h (antipode k x) = Hennings.antipodePow k G (h + 1) x := by
  unfold Hennings.antipodePow
  rcases Int.even_or_odd' h with ⟨a, rfl | rfl⟩
  · have h1 : 2 * a / 2 = a := by omega
    have h2 : (2 * a + 1) / 2 = a := by omega
    have h3 : 2 * a % 2 = 0 := by omega
    have h4 : (2 * a + 1) % 2 ≠ 0 := by omega
    rw [h1, h2, if_pos h3, if_neg h4]
  · have h1 : (2 * a + 1) / 2 = a := by omega
    have h2 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
    have h3 : (2 * a + 1) % 2 ≠ 0 := by omega
    have h4 : (2 * a + 1 + 1) % 2 = 0 := by omega
    have h5 : antipode k (G : A) = ↑G⁻¹ := by
      rw [← mul_one (antipode k (G : A)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
        one_mul]
    rw [h1, h2, if_neg h3, if_pos h4, hG.antipode_antipode, h5, zpow_add_one, neg_add_rev,
      zpow_add, zpow_neg_one, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]

/-- The powers of the antipode, computed with a pivotal unit, are its powers as an automorphism. -/
theorem antipodePow_eq_zpow {G : Aˣ} (hG : IsPivotalElem k (G : A)) (h : ℤ) (x : A) :
    Hennings.antipodePow k G h x = (antipodeEquiv k A ^ h) x := by
  induction h using Int.induction_on generalizing x with
  | zero => simp [Hennings.antipodePow]
  | succ i ih =>
    rw [← antipodePow_antipode hG, ih, zpow_add_one]
    rfl
  | pred i ih =>
    obtain ⟨y, rfl⟩ := (antipode_bijective k A).2 x
    rw [antipodePow_antipode hG, sub_add_cancel, ih, ← antipodeEquiv_apply, ← LinearEquiv.mul_apply,
      ← zpow_add_one, sub_add_cancel]

end Antipode

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The powers of the antipode of the double restrict to those of `H`. -/
theorem antipodeEquiv_zpow_inr (h : ℤ) (y : H) :
    (antipodeEquiv k (DrinfeldDouble k H) ^ h) (inr k H y) =
      inr k H ((antipodeEquiv k H ^ h) y) := by
  have h1 : ∀ y : H, antipodeEquiv k (DrinfeldDouble k H) (inr k H y) =
      inr k H (antipodeEquiv k H y) := fun y => by
    rw [antipodeEquiv_apply, antipodeEquiv_apply, antipode_def, antipode_inr]
  induction h using Int.induction_on generalizing y with
  | zero => rfl
  | succ i ih =>
    rw [zpow_add_one, zpow_add_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, h1, ih]
  | pred i ih =>
    obtain ⟨z, rfl⟩ := (antipodeEquiv k H).surjective y
    rw [← h1, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← zpow_add_one, ← zpow_add_one,
      sub_add_cancel, ih]

/-- The powers of the antipode of the double act on the linear forms by composition with the
inverse powers of the antipode of `H`. -/
theorem antipodeEquiv_zpow_inl (h : ℤ) (f : H →ₗ[k] k) :
    (antipodeEquiv k (DrinfeldDouble k H) ^ h) (inl k H ((Dual.linearEquiv k H).symm f)) =
      inl k H ((Dual.linearEquiv k H).symm (f ∘ₗ (antipodeEquiv k H ^ (-h)).toLinearMap)) := by
  have h1 : ∀ f : H →ₗ[k] k,
      antipodeEquiv k (DrinfeldDouble k H) (inl k H ((Dual.linearEquiv k H).symm f)) =
        inl k H ((Dual.linearEquiv k H).symm (f ∘ₗ (antipodeEquiv k H)⁻¹.toLinearMap)) :=
      fun f => by
    rw [antipodeEquiv_apply, antipode_def, antipode_inl]
    rfl
  induction h using Int.induction_on generalizing f with
  | zero => rfl
  | succ i ih =>
    rw [zpow_add_one, LinearEquiv.mul_apply, h1, ih, neg_add_rev, zpow_add, zpow_neg_one]
    rfl
  | pred i ih =>
    have h2 : f = (f ∘ₗ (antipodeEquiv k H).toLinearMap) ∘ₗ (antipodeEquiv k H)⁻¹.toLinearMap := by
      rw [LinearMap.comp_assoc]
      ext x
      exact congrArg f ((antipodeEquiv k H).apply_symm_apply x).symm
    conv_lhs => rw [h2, ← h1, ← LinearEquiv.mul_apply, ← zpow_add_one, sub_add_cancel, ih]
    rw [neg_sub, sub_eq_add_neg, zpow_add, zpow_one]
    rfl

variable {m : ℕ} {ι : Type*} (b : Module.Basis ι k H) {G : (DrinfeldDouble k H)ˣ}

/-- The word of a component that is passed under first and over afterwards is the product of a
linear form and of an element of `H`. -/
theorem word_append (hG : IsPivotalElem k (G : DrinfeldDouble k H)) (pos : Fin m → Bool)
    (f : Fin m → ι) (hu ho : Fin m → ℤ) (U O : List (Fin m)) :
    Hennings.word k G (fun j => inr k H (b j))
        (fun j => inl k H ((Dual.linearEquiv k H).symm (b.coord j))) pos f
        ((U.map fun x => (x, false, hu x)) ++ O.map fun x => (x, true, ho x)) =
      inl k H (O.reverse.map fun x => (Dual.linearEquiv k H).symm
          (b.coord (f x) ∘ₗ (antipodeEquiv k H ^ (-ho x)).toLinearMap)).prod *
        inr k H (U.reverse.map fun x =>
          (antipodeEquiv k H ^ (hu x + if pos x then 1 else 0)) (b (f x))).prod := by
  have h1 := map_list_prod (inlAlgHom k H) (O.reverse.map fun x => (Dual.linearEquiv k H).symm
    (b.coord (f x) ∘ₗ (antipodeEquiv k H ^ (-ho x)).toLinearMap))
  have h2 := map_list_prod (inrAlgHom k H) (U.reverse.map fun x =>
    (antipodeEquiv k H ^ (hu x + if pos x then 1 else 0)) (b (f x)))
  rw [Hennings.word, List.reverse_append, List.map_append, List.prod_append]
  refine congrArg₂ (· * ·) (Eq.trans ?_ h1.symm) (Eq.trans ?_ h2.symm)
  · rw [← List.map_reverse, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    change Hennings.antipodePow k G (ho x)
      (inl k H ((Dual.linearEquiv k H).symm (b.coord (f x)))) = _
    rw [antipodePow_eq_zpow hG, antipodeEquiv_zpow_inl]
    rfl
  · rw [← List.map_reverse, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    change Hennings.antipodePow k G (hu x)
      (if pos x then antipode k (inr k H (b (f x))) else inr k H (b (f x))) = _
    split_ifs with h
    · rw [antipodePow_antipode hG, antipodePow_eq_zpow hG, antipodeEquiv_zpow_inr]
      exact congrArg (inr k H) (by beta_reduce; rw [if_pos h])
    · rw [antipodePow_eq_zpow hG, antipodeEquiv_zpow_inr]
      exact congrArg (inr k H) (by beta_reduce; rw [if_neg h, add_zero])

variable (P : IntegralPair k H)

/-- The automorphism `S ^ (2 c) ∘ T ^ s` of a Hopf algebra with antipode `S` and tilt `T`. -/
def evenShift (c s : ℤ) : H →ₗ[k] H :=
  (antipodeEquiv k H ^ (2 * c)).toLinearMap ∘ₗ tiltPow P s

/-- The value of the automorphism at an element. -/
theorem evenShift_apply (c s : ℤ) (x : H) :
    evenShift P c s x = (antipodeEquiv k H ^ (2 * c)) (tiltPow P s x) := rfl

/-- The twisted co-integrals are eigenvectors of the automorphism. -/
theorem evenShift_twistedCointegral (c s j : ℤ) :
    evenShift P c s (twistedCointegral P j) =
      dualPhase P (phaseElement P) ^ c • twistedCointegral P j := by
  rw [evenShift_apply, tiltPow_twistedCointegral, antipodeEquiv_zpow_two_mul_apply
    (dualPhase_phaseElement_ne_zero P) (antipode_antipode_twistedCointegral P j)]

/-- The twisted integrals are eigenvectors of the transposed automorphism. -/
theorem twistedIntegral_evenShift (c s j : ℤ) (x : H) :
    twistedIntegral P j (evenShift P c s x) =
      dualPhase P (phaseElement P) ^ c * twistedIntegral P j x := by
  rw [evenShift_apply, apply_antipodeEquiv_zpow_two_mul (dualPhase_phaseElement_ne_zero P)
    (twistedIntegral_comp_antipode_antipode P j)]
  exact congrArg _ (LinearMap.congr_fun (twistedIntegral_comp_tiltPow P j s) x)

/-- The automorphism is multiplicative. -/
theorem evenShift_mul (c s : ℤ) (x y : H) :
    evenShift P c s (x * y) = evenShift P c s x * evenShift P c s y := by
  rw [evenShift_apply, tiltPow_mul, antipodeEquiv_zpow_two_mul_mul]
  rfl

/-- The automorphism fixes `1`. -/
theorem evenShift_one (c s : ℤ) : evenShift P c s 1 = 1 := by
  rw [evenShift_apply, tiltPow_apply_one, antipodeEquiv_zpow_one]

/-- The automorphism respects the counit. -/
theorem counit_comp_evenShift (c s : ℤ) :
    (Coalgebra.counit : H →ₗ[k] k) ∘ₗ evenShift P c s = Coalgebra.counit := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, evenShift_apply, counit_antipodeEquiv_zpow]
  exact LinearMap.congr_fun (counit_comp_tiltPow P s) x

/-- The automorphism respects the convolution of linear forms. -/
theorem convMul_comp_evenShift (c s : ℤ) (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ evenShift P c s =
      (toConv (f ∘ₗ evenShift P c s) * toConv (g ∘ₗ evenShift P c s)).ofConv := by
  rw [evenShift, ← LinearMap.comp_assoc, convMul_comp_antipodeEquiv_zpow_two_mul,
    convMul_comp_tiltPow]
  rfl

section Contraction

variable {X : Type*} [DecidableEq X] {n : ℕ}

omit [DecidableEq X] in
/-- A power with an exponent which is a sum is a product of powers. -/
theorem zpow_sum {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (c : Fin n → ℤ) :
    q ^ (∑ i, c i) = ∏ i, q ^ c i := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hq, ih]

/-- In lists on which every element occurs once in all, the list of an element is unique. -/
theorem eq_of_mem_of_count_ofFn {L : Fin n → List X} {x : X}
    (hL : (List.ofFn L).flatten.count x = 1) {i j : Fin n} (hi : x ∈ L i) (hj : x ∈ L j) :
    i = j := by
  have h1 : ((List.ofFn fun i => (i, L i)).map Prod.snd).flatten.count x = 1 := by
    rw [List.map_ofFn]
    exact hL
  exact congrArg Prod.fst (eq_of_mem_of_count_flatten_eq_one h1
    (List.mem_ofFn.2 ⟨j, rfl⟩) (List.mem_ofFn.2 ⟨i, rfl⟩) hj hi)

/-- In lists on which every element occurs once in all, every element occurs. -/
theorem exists_mem_of_count_ofFn {L : Fin n → List X} {x : X}
    (hL : (List.ofFn L).flatten.count x = 1) : ∃ i, x ∈ L i := by
  have h1 : x ∈ (List.ofFn L).flatten := List.count_pos_iff.1 (by omega)
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 h1
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  exact ⟨i, hx⟩

variable [Fintype X] [Fintype ι]

/-- Kuperberg's contraction, written out with the maps of the crossings distributed on the two
sides. -/
theorem framedContraction_eq_sum (el mu : Fin n → ℤ) (L R : Fin n → List X)
    (hL : ∀ x, (List.ofFn L).flatten.count x = 1) (hR : ∀ x, (List.ofFn R).flatten.count x = 1)
    (A B : X → H →ₗ[k] H) (e t : X → ℤ) (c s c' s' : Fin n → ℤ)
    (h : ∀ i j x, x ∈ L i → x ∈ R j → crossingMap P (e x) (t x) =
      evenShift P (c' j) (s' j) ∘ₗ B x ∘ₗ A x ∘ₗ evenShift P (c i) (s i)) :
    framedContraction b P (List.ofFn fun i => (el i, L i)) (List.ofFn fun j => (mu j, R j)) e t =
      dualPhase P (phaseElement P) ^ (∑ i, (c i + c' i)) *
        ∑ f : X → ι, ∏ i, (((L i).map fun x =>
            (Dual.linearEquiv k H).symm (b.coord (f x) ∘ₗ A x)).prod (twistedCointegral P (el i)) *
          twistedIntegral P (mu i) ((R i).map fun x => B x (b (f x))).prod) := by
  classical
  choose il hil using fun x => exists_mem_of_count_ofFn (hL x)
  choose ir hir using fun x => exists_mem_of_count_ofFn (hR x)
  set T : X → H →ₗ[k] H := fun x => A x ∘ₗ evenShift P (c (il x)) (s (il x)) with hT
  set g : X → H →ₗ[k] H := fun x => evenShift P (c' (ir x)) (s' (ir x)) ∘ₗ B x with hg
  have h1 : (fun x => crossingMap P (e x) (t x)) = fun x => g x ∘ₗ T x := funext fun x => by
    rw [h (il x) (ir x) x (hil x) (hir x)]
    rfl
  have hl : ∀ x, (((List.ofFn fun i => (el i, L i)).map fun c =>
      (twistedCointegral P c.1, c.2)).map Prod.snd).flatten.count x = 1 := fun x => by
    rw [List.map_ofFn, List.map_ofFn]
    exact hL x
  have hu : ∀ x, (((List.ofFn fun j => (mu j, R j)).map fun c =>
      (twistedIntegral P c.1, c.2)).map Prod.snd).flatten.count x = 1 := fun x => by
    rw [List.map_ofFn, List.map_ofFn]
    exact hR x
  unfold framedContraction
  rw [h1, contraction_eq_basisContraction b _ _ _ hl hu]
  have h2 : ⇑(upperForm _ hu fun x => g x ∘ₗ T x) =
      fun v => upperForm _ hu g fun x => T x (v x) := rfl
  rw [h2, ← basisContraction_comp b (lowerForm _ hl) (upperForm _ hu g) T, basisContraction,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  have h3 : lowerForm _ hl (fun x => b.coord (f x) ∘ₗ T x) =
      ∏ i, (dualPhase P (phaseElement P) ^ c i * ((L i).map fun x =>
        (Dual.linearEquiv k H).symm (b.coord (f x) ∘ₗ A x)).prod (twistedCointegral P (el i))) := by
    rw [lowerForm, circleForm_apply, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h6 : ((L i).map fun x => toConv (b.coord (f x) ∘ₗ T x)) =
        (L i).map fun x => toConv ((b.coord (f x) ∘ₗ A x) ∘ₗ evenShift P (c i) (s i)) :=
      List.map_congr_left fun x hx => by
        rw [hT, eq_of_mem_of_count_ofFn (hL x) hx (hil x)]
        rfl
    change ((L i).map fun x => toConv (b.coord (f x) ∘ₗ T x)).prod.ofConv
      (twistedCointegral P (el i)) = _
    rw [h6, prod_map_toConv_comp (convMul_comp_evenShift P _ _) (counit_comp_evenShift P _ _),
      ofConv_toConv, LinearMap.comp_apply, evenShift_twistedCointegral, map_smul, smul_eq_mul]
    rfl
  have h4 : upperForm _ hu g (fun x => b (f x)) =
      ∏ i, (dualPhase P (phaseElement P) ^ c' i *
        twistedIntegral P (mu i) ((R i).map fun x => B x (b (f x))).prod) := by
    rw [upperForm, circleForm_apply, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h6 : ((R i).map fun x => g x (b (f x))) =
        (R i).map fun x => evenShift P (c' i) (s' i) (B x (b (f x))) :=
      List.map_congr_left fun x hx => by
        rw [hg, eq_of_mem_of_count_ofFn (hR x) hx (hir x)]
        rfl
    change twistedIntegral P (mu i) ((R i).map fun x => g x (b (f x))).prod = _
    rw [h6, prod_map_apply_of_mul (evenShift_mul P _ _) (evenShift_one P _ _),
      twistedIntegral_evenShift]
  have h5 : dualPhase P (phaseElement P) ^ (∑ i, (c i + c' i)) =
      (∏ i, dualPhase P (phaseElement P) ^ c i) * ∏ i, dualPhase P (phaseElement P) ^ c' i := by
    rw [zpow_sum (dualPhase_phaseElement_ne_zero P), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (dualPhase_phaseElement_ne_zero P) _ _
  rw [h3, h4, h5, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

omit [DecidableEq X] [Fintype X] in
/-- Reversing the lists does not change how often an element occurs. -/
theorem count_flatten_ofFn_reverse [DecidableEq X] {L : Fin n → List X} (x : X) :
    (List.ofFn fun i => (L i).reverse).flatten.count x = (List.ofFn L).flatten.count x := by
  rw [List.count_flatten, List.count_flatten, List.map_ofFn, List.map_ofFn]
  congr 2
  funext i
  exact List.count_reverse

/-- The map of a crossing, distributed on the two circles. -/
theorem crossingMap_eq (e t h₁ h₂ c s c' s' : ℤ) (he : e = h₁ - h₂ + 2 * (c + c'))
    (ht : t = s + s') :
    crossingMap P e t = evenShift P c' s' ∘ₗ (antipodeEquiv k H ^ h₁).toLinearMap ∘ₗ
      (antipodeEquiv k H ^ (-h₂)).toLinearMap ∘ₗ evenShift P c s := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, evenShift_apply]
  have h1 := apply_antipodeEquiv_zpow (tiltPow_antipode P s')
  rw [h1, h1, h1, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply,
    ← zpow_add, ← zpow_add, ← zpow_add]
  change (antipodeEquiv k H ^ e) (tiltPow P t x) = _
  have h2 : tiltPow P s' (tiltPow P s x) = tiltPow P t x := by
    rw [ht, add_comm, tiltPow_add]
    rfl
  rw [h2, he]
  congr 2
  ring

/-- **The bead sum of the Drinfeld double is Kuperberg's contraction**, for a code all of whose
components are passed under first and over afterwards. -/
theorem bracket_mul_eq_framedContraction {v : DrinfeldDouble k H}
    (hv : IsRibbonElement k (rMatrix k H) v)
    (hG : (G : DrinfeldDouble k H) = balancingElement k (rMatrix k H) v) (pos : Fin m → Bool)
    (a : Fin n → ℤ) (U O : Fin n → List (Fin m)) (hu ho : Fin m → ℤ)
    (hU : ∀ x, (List.ofFn U).flatten.count x = 1) (hO : ∀ x, (List.ofFn O).flatten.count x = 1)
    (e t : Fin m → ℤ) (c s c' s' : Fin n → ℤ)
    (he : ∀ i j x, x ∈ O i → x ∈ U j →
      e x = hu x + (if pos x then 1 else 0) - ho x + 2 * (c i + c' j))
    (ht : ∀ i j x, x ∈ O i → x ∈ U j → t x = s i + s' j) :
    dualPhase P (phaseElement P) ^ (∑ i, (c i + c' i)) *
        Hennings.bracket (doubleIntegral P) G (fun j => inr k H (b j))
          (fun j => inl k H ((Dual.linearEquiv k H).symm (b.coord j))) pos (fun i => 1 + 2 * a i)
          (fun i => ((U i).map fun x => (x, false, hu x)) ++ (O i).map fun x => (x, true, ho x)) =
      dualPhase P (phaseElement P) ^ (∑ i, a i) *
        framedContraction b P (List.ofFn fun i => (1 + a i, (O i).reverse))
          (List.ofFn fun i => (-a i, (U i).reverse)) e t := by
  have hp : IsPivotalElem k (G : DrinfeldDouble k H) := hG ▸ hv.isPivotalElem_balancingElement
  rw [framedContraction_eq_sum b P (fun i => 1 + a i) (fun i => -a i) (fun i => (O i).reverse)
    (fun i => (U i).reverse) (fun x => by rw [count_flatten_ofFn_reverse, hO])
    (fun x => by rw [count_flatten_ofFn_reverse, hU])
    (fun x => (antipodeEquiv k H ^ (-ho x)).toLinearMap)
    (fun x => (antipodeEquiv k H ^ (hu x + if pos x then 1 else 0)).toLinearMap) e t c s c' s'
    fun i j x hi hj => crossingMap_eq P _ _ _ _ _ _ _ _
      (he i j x (List.mem_reverse.1 hi) (List.mem_reverse.1 hj))
      (ht i j x (List.mem_reverse.1 hi) (List.mem_reverse.1 hj))]
  rw [mul_left_comm, Hennings.bracket, zpow_sum (dualPhase_phaseElement_ne_zero P) a]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [word_append b hp, show 1 - (1 + 2 * a i) = -(2 * a i) by ring,
    doubleIntegral_zpow_mul P hv hG]
  rfl

omit [DecidableEq X] [Fintype X] in
/-- The number of times an element occurs in a family of lists. -/
theorem count_flatten_ofFn [DecidableEq X] {L : Fin n → List X} (x : X) :
    (List.ofFn L).flatten.count x = ∑ i, (L i).count x := by
  rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

omit [DecidableEq X] [Fintype X] in
/-- In lists of marked elements in which every element occurs once in all, the mark is a function
of the element. -/
theorem exists_mark [DecidableEq X] (U : Fin n → List (X × ℤ))
    (hU : ∀ x, ∑ i, ((U i).map Prod.fst).count x = 1) :
    ∃ h : X → ℤ, ∀ i, U i = ((U i).map Prod.fst).map fun x => (x, h x) := by
  have h0 : ∀ x, ((List.ofFn U).flatten.map Prod.fst).count x = 1 := fun x => by
    rw [← hU x, List.map_flatten, List.map_ofFn, List.count_flatten, List.map_ofFn, List.sum_ofFn]
    rfl
  have h1 : ((List.ofFn U).flatten.map Prod.fst).Nodup :=
    List.nodup_iff_count_le_one.2 fun x => (h0 x).le
  have h2 : ∀ x, ∃ h, (x, h) ∈ (List.ofFn U).flatten := fun x => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.count_pos_iff.1 (by rw [h0 x]; exact one_pos))
    exact ⟨p.2, hp⟩
  choose h hh using h2
  refine ⟨h, fun i => ?_⟩
  rw [List.map_map]
  conv_lhs => rw [← List.map_id (U i)]
  refine List.map_congr_left fun p hp => ?_
  have hp' : p ∈ (List.ofFn U).flatten :=
    List.mem_flatten.2 ⟨U i, List.mem_ofFn.2 ⟨i, rfl⟩, hp⟩
  exact List.inj_on_of_nodup_map h1 hp' (hh p.1) rfl

/-- The bead sum of the Drinfeld double for a ribbon element with the balancing element `β ⊗ b` is
a power of `β b` times Kuperberg's contraction. -/
theorem exists_bracket_eq_zpow_mul_framedContraction {v : DrinfeldDouble k H}
    (hv : IsRibbonElement k (rMatrix k H) v)
    (hG : (G : DrinfeldDouble k H) = balancingElement k (rMatrix k H) v) {β : Dual k H} {d : H}
    (hβ : IsGroupLikeElem k β) (hd : IsGroupLikeElem k d)
    (hGβ : (G : DrinfeldDouble k H) = inl k H β * inr k H d) {κ : Type*} [Fintype κ]
    {s t : κ → DrinfeldDouble k H} (hst : rMatrix k H = ∑ j, s j ⊗ₜ[k] t j) (pos : Fin m → Bool)
    (W : Fin n → ℤ) (U O : Fin n → List (Fin m × ℤ))
    (hcount : ∀ (x : Fin m) (o : Bool), ∑ i, (((U i).map fun p => (p.1, false, p.2)) ++
      (O i).map fun p => (p.1, true, p.2)).countP (fun p => p.1 = x ∧ p.2.1 = o) = 1)
    (el mu : Fin n → ℤ)
    (hel : ∀ i, 2 * el i = W i + 1) (hmu : ∀ i, 2 * mu i = 1 - W i) (N T : Fin m → ℤ)
    (c s' c' t' : Fin n → ℤ)
    (hN : ∀ i j x ho hu, (x, ho) ∈ O i → (x, hu) ∈ U j →
      N x = hu - ho + (if pos x then 1 else 0) + 2 * (c i + c' j) ∧ T x = s' i + t' j) :
    ∃ r : ℤ,
      Hennings.bracket (doubleIntegral P) G s t pos W
          (fun i => ((U i).map fun p => (p.1, false, p.2)) ++ (O i).map fun p => (p.1, true, p.2)) =
        β d ^ r * framedContraction b P
          (List.ofFn fun i => (el i, ((O i).map Prod.fst).reverse))
          (List.ofFn fun i => (mu i, ((U i).map Prod.fst).reverse)) N T := by
  have hcount' : ∀ (l : List (Fin m × ℤ)) (x : Fin m),
      (l.map Prod.fst).count x = l.countP fun p => p.1 = x := fun l x => by
    rw [List.count, List.countP_map]
    exact List.countP_congr fun p _ => by simp
  have hU : ∀ x, ∑ i, ((U i).map Prod.fst).count x = 1 := fun x => by
    rw [← hcount x false]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcount', List.countP_append, List.countP_map, List.countP_map]
    simp [Function.comp_def]
  have hO : ∀ x, ∑ i, ((O i).map Prod.fst).count x = 1 := fun x => by
    rw [← hcount x true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcount', List.countP_append, List.countP_map, List.countP_map]
    simp [Function.comp_def]
  obtain ⟨hu, hhu⟩ := exists_mark U hU
  obtain ⟨ho, hho⟩ := exists_mark O hO
  have hq := (pow_four_mul_dualPhase_phaseElement P hv hβ hd (hG.symm.trans hGβ)).1
  have hβd : β d ≠ 0 := fun h => by simp [h] at hq
  have hq' : dualPhase P (phaseElement P) = β d ^ (-4 : ℤ) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right (by exact_mod_cast hq)
  have hW : W = fun i => 1 + 2 * (-mu i) := funext fun i => by linarith [hmu i]
  have hel' : el = fun i => 1 + -mu i := funext fun i => by
    have := hel i
    have := hmu i
    omega
  have hcode : (fun i => ((U i).map fun p => (p.1, false, p.2)) ++
      (O i).map fun p => (p.1, true, p.2)) =
        fun i => (((U i).map Prod.fst).map fun x => (x, false, hu x)) ++
          ((O i).map Prod.fst).map fun x => (x, true, ho x) := funext fun i => by
    conv_lhs => rw [hhu i, hho i]
    simp only [List.map_map]
    rfl
  have hst' : ∑ j, s j ⊗ₜ[k] t j = ∑ j, inr k H (b j) ⊗ₜ[k]
      inl k H ((Dual.linearEquiv k H).symm (b.coord j)) := by
    rw [← hst]
    exact rMatrix_eq_sum k H b
  have hmO : ∀ i x, x ∈ (O i).map Prod.fst → (x, ho x) ∈ O i := fun i x hx => by
    rw [hho i]
    exact List.mem_map_of_mem hx
  have hmU : ∀ i x, x ∈ (U i).map Prod.fst → (x, hu x) ∈ U i := fun i x hx => by
    rw [hhu i]
    exact List.mem_map_of_mem hx
  have key := bracket_mul_eq_framedContraction b P hv hG pos (fun i => -mu i)
    (fun i => (U i).map Prod.fst) (fun i => (O i).map Prod.fst) hu ho
    (fun x => by rw [count_flatten_ofFn, hU]) (fun x => by rw [count_flatten_ofFn, hO]) N T c s' c'
    t'
    (fun i j x hi hj => (hN i j x (ho x) (hu x) (hmO i x hi) (hmU j x hj)).1.trans (by ring))
    (fun i j x hi hj => (hN i j x (ho x) (hu x) (hmO i x hi) (hmU j x hj)).2)
  rw [← hcode, hq', ← zpow_mul, ← zpow_mul] at key
  refine ⟨-4 * (∑ i, -mu i) - -4 * ∑ i, (c i + c' i), ?_⟩
  rw [Hennings.bracket_eq_of_sum_tmul_eq _ _ hst' pos W _ hcount, hW, hel',
    zpow_sub₀ hβd, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ hβd), mul_comm, key]
  simp only [neg_neg]

end Contraction

end FurtherProofs.KuperbergHennings

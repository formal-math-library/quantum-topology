import Canon.Lemmas.FloerLinks.Webster.BoxVectors
import Canon.Lemmas.FloerLinks.Webster.DualLowVector
import Canon.Lemmas.FloerLinks.Webster.LoweringSpan
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.TopFunctional
import Canon.Lemmas.RootSystem.LongestWordWeights

/-!
# The lowest lines of the ends

The weights of the highest and of the lowest vector of the module of an end have lines as weight
spaces.  So the words with the black labels of a cap take the highest vector of an end to
multiples of its lowest vector, and the functional of that line is the one with which a cap
contracts.  The pivotal scalar of a dominant weight is the factor of the shift of a cup.

## Main definitions

* `FloerLinks.Webster.endLabel`, `FloerLinks.Webster.endLowVec`,
  `FloerLinks.Webster.endLow`, `FloerLinks.Webster.endTop`

## Main results

* `FloerLinks.Webster.pivotUnit_eq_cupFactor`
* `FloerLinks.Webster.applyF_eq_smul_endLowVec`
* `FloerLinks.Webster.isTopFunctional_endTop`
-/

universe u

open FoamCat.Webster KLR.CupCap QuantumGroup RibbonDiagramB Module

open scoped LaurentPolynomial

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I}

variable (C w) in
/-- The label of an end. -/
abbrev endLabel (a : (I → ℕ) × Bool) : I → ℕ :=
  if a.2 then a.1 else dualWeight C w a.1

section Pivot

variable (S : STData C hC hN w)
include S

/-- The pairing with `2ρ` of a dominant weight is the sum over the black labels of its cap. -/
theorem twoRhoCoweight_natCast (μ : I → ℕ) :
    (ReductiveDatum.simplyConnected C hC hN).twoRhoCoweight (fun i => (μ i : ℤ)) =
      (KLR.CupCap.twoRho C w μ : ℤ) := by
  classical
  set G := ReductiveDatum.simplyConnected C hC hN
  have hroot : ∑ i, G.cartan.twoRho i • G.root i = 2 • C.rho := by
    rw [← hC.toWeight_twoRho]
    funext a
    rw [CartanDatum.toWeight_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      show C.twoRho i * C.cartan a i = _
      ring
  have hform : ∀ x : I → ℤ, S.datum.form x (∑ i, G.cartan.twoRho i • G.root i) =
      S.datum.denom * G.twoRhoCoweight x := fun x => by
    rw [map_sum, G.twoRhoCoweight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, S.datum.form_root, smul_eq_mul, ReductiveDatum.rootPairing,
      AddMonoidHom.smul_apply, smul_eq_mul]
    ring
  have hanti : ∀ x : I → ℤ, G.twoRhoCoweight (C.weightWord w.reverse x) = -G.twoRhoCoweight x :=
    fun x => by
      refine mul_left_cancel₀ (show S.datum.denom ≠ 0 by
        rw [S.denom_eq]; exact (C.index_pos hC).ne') ?_
      rw [mul_neg, ← hform, ← hform, hroot, S.datum.form_symm, S.form_eq,
        CartanDatum.IsLongestWord.scaledWeightForm_rho_weightWord C
          (CartanDatum.IsLongestWord.reverse C S.longest) x, ← S.form_eq, S.datum.form_symm]
  have hsum := congrArg G.twoRhoCoweight (sum_extremalSequence C hC μ [] w S.longest.1)
  rw [map_list_sum, List.map_map, List.nil_append, List.reverse_nil, CartanDatum.weightWord_nil,
    map_sub, hanti] at hsum
  have hroots : ((extremalSequence C w fun j => (μ j : ℤ)).map
      (G.twoRhoCoweight ∘ fun p => (p.2 : ℤ) • C.simpleRoot p.1)).sum =
      2 * (KLR.CupCap.twoRho C w μ : ℤ) := by
    rw [KLR.CupCap.twoRho, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    rw [Function.comp_apply, map_zsmul, smul_eq_mul]
    refine (congrArg ((p.2 : ℤ) * ·) (G.twoRhoCoweight_root p.1)).trans ?_
    show (p.2 : ℤ) * (2 * (C.d p.1 : ℤ)) = 2 * ((C.d p.1 * p.2 : ℕ) : ℤ)
    push_cast
    ring
  rw [hroots] at hsum
  linarith

/-- **The pivotal scalar of a dominant weight** is the factor of the shift of a cup. -/
theorem pivotUnit_eq_cupFactor {D : ℕ} (hD : (D : ℤ) = C.index) (μ : I → ℕ) :
    (((ReductiveDatum.simplyConnected C hC hN).pivotUnit S.q S.datum.parity
      (fun i => (μ i : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = cupFactor C D w μ := by
  classical
  rw [cupFactor_eq (S := S) hD, ReductiveDatum.pivotUnit, twoRhoCoweight_natCast S,
    weightSign, S.parity_eq, ZMod.val_natCast, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]
  rw [Units.val_neg, Units.val_one, ← neg_one_pow_eq_pow_mod_two]

/-- The pivotal scalar of an opposite weight is the inverse one. -/
theorem pivotUnit_neg (x : I → ℤ) :
    (ReductiveDatum.simplyConnected C hC hN).pivotUnit S.q S.datum.parity (-x) =
      ((ReductiveDatum.simplyConnected C hC hN).pivotUnit S.q S.datum.parity x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← ReductiveDatum.pivotUnit_add, neg_add_cancel, ReductiveDatum.pivotUnit_zero]

omit S in
/-- A weight and its dual give cups with the same factor. -/
theorem cupFactor_dualWeight (hw : C.IsLongestWord w) (D : ℕ) (μ : I → ℕ) :
    cupFactor C D w (dualWeight C w μ) = cupFactor C D w μ := by
  simp only [cupFactor, twoRhoCheck_eq_card_content, twoRho_eq_sum_content, content_dualWeight hw]

end Pivot

section Lines

variable {q : ℤ[T;T⁻¹]ˣ}

omit [DecidableEq I] in
/-- The operators `F` of the letters of a divided-power sequence are those of the sequence times
the quantum factorials. -/
theorem applyF_letters (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q) :
    ∀ (L : List (I × ℕ)) (v : X.V), applyF X (letters L) v =
      (L.map fun p => qFactorial (q ^ C.d p.1) p.2).prod •
        L.foldl (fun x e => X.ρ (RestrictedUq.F
          (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q e.1 e.2) x) v
  | [], v => (one_smul _ v).symm
  | p :: L, v => by
    have hrep : ∀ (m : ℕ) (v : X.V), applyF X (List.replicate m p.1) v = X.ρ (RestrictedUq.F
        (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q p.1 1 ^ m) v := by
      intro m
      induction m with
      | zero => intro v; rw [pow_zero, map_one]; rfl
      | succ m ih =>
        intro v
        rw [pow_succ, map_mul, Module.End.mul_apply, List.replicate_succ]
        exact ih _
    rw [show letters (p :: L) = List.replicate p.2 p.1 ++ letters L from rfl, applyF_append, hrep,
      RestrictedUq.F_one_pow, applyF_letters X L, map_smul, LinearMap.smul_apply,
      List.map_cons, List.prod_cons, List.foldl_cons]
    have hlin : ∀ (L : List (I × ℕ)) (c : ℤ[T;T⁻¹]) (y : X.V),
        L.foldl (fun x e => X.ρ (RestrictedUq.F
          (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q e.1 e.2) x) (c • y) =
        c • L.foldl (fun x e => X.ρ (RestrictedUq.F
          (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q e.1 e.2) x) y := by
      intro L
      induction L with
      | nil => exact fun _ _ => rfl
      | cons e L ih => intro c y; rw [List.foldl_cons, List.foldl_cons, map_smul, ih]
    rw [hlin, smul_smul, mul_comm]
    rfl

end Lines

variable {S : STData C hC hN w} (col : Colouring C hC hN S.q w)

/-- A weight space through an extremal vector is its line. -/
theorem eq_single_of_extremal (μ : I → ℕ) {N : ℕ}
    (e : Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm C μ)) (deg : Fin N → I →₀ ℕ)
    (he : ∀ s, e s ∈ IntegrableModule.RootForm.weightSpace C μ (deg s)) {s : Fin N} {l : List I}
    (hl : C.IsReducedWord l) (hs : e s = IntegrableModule.RootForm.extremalVector C μ l)
    (f : Fin N → ℤ[T;T⁻¹])
    (hf : f ∈ coordDegree ℤ[T;T⁻¹]
      (basisWeight (ReductiveDatum.simplyConnected C hC hN) (fun i => (μ i : ℤ)) deg)
      (basisWeight (ReductiveDatum.simplyConnected C hC hN) (fun i => (μ i : ℤ)) deg s)) :
    f = Pi.single s (f s) := by
  funext t
  rcases eq_or_ne t s with rfl | ht
  · rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne ht]
  refine hf t fun h => ht ?_
  have hdeg := basisWeight_injective_deg h
  obtain ⟨c, hc⟩ := exists_eq_smul_extremalVector hC μ hl (hs ▸ he s) (hdeg ▸ he t)
  rw [← hs] at hc
  have h1 := congrArg (fun y => e.repr y t) hc
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne ht, smul_zero] at h1
  exact absurd h1 one_ne_zero

/-- The highest and the lowest weight space of a colour are lines. -/
theorem weight_lines (μ : I → ℕ) :
    (∀ z ∈ (col.obj μ).obj.weight (fun i => (μ i : ℤ)), ∃ c : ℤ[T;T⁻¹], z = c • col.vec μ) ∧
      ∀ z ∈ (col.obj μ).obj.weight (fun i => -(dualWeight C w μ i : ℤ)),
        z = col.dualVec μ z • lowVector w (col.obj μ).obj μ (col.vec μ) := by
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ := exists_weightBasis C μ hC S.longest
  obtain ⟨f, hfv, -, hfw, hflow, hdual⟩ :=
    exists_linearEquiv_colouring S col μ e deg he hspan htop hlow
  set G := ReductiveDatum.simplyConnected C hC hN
  have hwt : ∀ {s : Fin N} {x : I → ℤ} {v : (col.obj μ).obj.V},
      v ∈ (col.obj μ).obj.weight x → f v = Pi.single s 1 →
        basisWeight G (fun i => (μ i : ℤ)) deg s = x := fun {s x v} hv h => by
    by_contra hne
    exact one_ne_zero (((Pi.single_eq_same (M := fun _ : Fin N => ℤ[T;T⁻¹]) s 1).symm.trans
      (congrFun h s).symm).trans ((hfw x v).1 hv s hne))
  refine ⟨fun z hz => ⟨f z top, f.injective ?_⟩, fun z hz => f.injective ?_⟩
  · rw [← hwt (col.vec_mem μ) hfv] at hz
    rw [map_smul, hfv, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine eq_single_of_extremal μ e deg he (l := []) (CartanDatum.isReducedWord_nil C) ?_ _
      ((hfw _ z).1 hz)
    rw [htop]
    rfl
  · have hmem := (lowVector_mem_and_eq_zero_below S col μ).1
    rw [← hwt hmem hflow] at hz
    rw [map_smul, hflow, ← Pi.single_smul, smul_eq_mul, mul_one, hdual]
    exact eq_single_of_extremal μ e deg he (CartanDatum.IsLongestWord.reverse C S.longest).1 hlow _
      ((hfw _ z).1 hz)

/-- The lowest vector of an end. -/
abbrev endLowVec (a : (I → ℕ) × Bool) : (endObj col a).obj.V :=
  lowVector w (endObj col a).obj (endLabel C w a) (col.signedVec a)

/-- The functional of the lowest line of an end, with which a cap contracts. -/
def endLow (D : ℕ) : ∀ a, Dual ℤ[T;T⁻¹] (endObj col a).obj.V
  | (μ, true) => col.dualVec μ
  | (μ, false) =>
    cupFactor C D w μ • Dual.eval ℤ[T;T⁻¹] (col.obj μ).obj.V (col.vec μ)

/-- The coefficient of the highest weight vector of an end. -/
def endTop : ∀ a, Dual ℤ[T;T⁻¹] (endObj col a).obj.V
  | (μ, true) => (exists_topCoefficient S col μ).choose
  | (μ, false) => Dual.eval ℤ[T;T⁻¹] (col.obj μ).obj.V (lowVector w (col.obj μ).obj μ (col.vec μ))

/-- The coefficient is `1` on the highest weight vector and vanishes on the other weights. -/
theorem endTop_spec (a : (I → ℕ) × Bool) :
    endTop col a (col.signedVec a) = 1 ∧
      ∀ x, x ≠ endWeight a (C := C) (w := w) → ∀ z ∈ (endObj col a).obj.weight x,
        endTop col a z = 0 := by
  rcases a with ⟨μ, _ | _⟩
  · refine ⟨col.dualVec_lowVector μ, fun x hx z hz => hz _ (fun e => hx ?_) _
      (lowVector_mem_and_eq_zero_below S col μ).1⟩
    funext i
    exact (neg_eq_iff_eq_neg.1 (congrFun e i).symm).trans (neg_neg _)
  · exact (exists_topCoefficient S col μ).choose_spec

/-- The coefficients are functionals of the highest weight vectors. -/
theorem isTopFunctional_endTop (L : ℕ → I → ℤ) : IsTopFunctional col (endTop col) L := by
  obtain ⟨ε, hε, -⟩ := exists_isTopFunctional col L
  refine ⟨hε.mem, hε.raise, fun a => (endTop_spec col a).1, fun a b hb x hx => ?_⟩
  exact (endTop_spec col a).2 _
    (fun e => lettersWeight_map_inl_ne_zero hC L hb (add_eq_left.1 e)) x hx

variable {D : ℕ} (hD : (D : ℤ) = C.index)
include hD

/-- The functional is `1` on the lowest vector. -/
theorem endLow_endLowVec : ∀ a, endLow col D a (endLowVec col a) = 1
  | (μ, true) => col.dualVec_lowVector μ
  | (μ, false) => cupFactor_mul_dual_lowVector col hD μ

/-- The weight of the lowest vector of an end has a line as weight space. -/
theorem eq_endLow_smul_endLowVec (a : (I → ℕ) × Bool) {x : I → ℤ} {c : ℤ[T;T⁻¹]} (hc : c ≠ 0)
    (hx : c • endLowVec col a ∈ (endObj col a).obj.weight x) {v : (endObj col a).obj.V}
    (hv : v ∈ (endObj col a).obj.weight x) :
    v = endLow col D a v • endLowVec col a := by
  rcases a with ⟨μ, _ | _⟩
  · have key : ∀ f g : Dual ℤ[T;T⁻¹] (col.obj μ).obj.V,
        cupFactor C D w μ * f (col.vec μ) = 1 →
        (∀ y, y ≠ -x → ∀ z ∈ (col.obj μ).obj.weight y, c * f z = 0) →
        (∀ y, y ≠ -x → ∀ z ∈ (col.obj μ).obj.weight y, g z = 0) →
        g = (cupFactor C D w μ * g (col.vec μ)) • f := fun f g h1 hf hg => by
      have hμ : (fun i => (μ i : ℤ)) = -x := by
        by_contra h
        exact mul_ne_zero hc (fun h0 => one_ne_zero (h1.symm.trans (mul_eq_zero_of_right _ h0)))
          (hf _ h _ (col.vec_mem μ))
      refine (col.obj μ).obj.linearMap_ext fun y z hz => ?_
      rw [LinearMap.smul_apply, smul_eq_mul]
      by_cases hy : y = -x
      · subst hy
        rw [← hμ] at hz
        obtain ⟨r, rfl⟩ := (weight_lines col μ).1 z hz
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linear_combination (-(r * g (col.vec μ))) * h1
      · rw [hg y hy z hz, (mul_eq_zero.1 (hf y hy z hz)).resolve_left hc, mul_zero]
    exact key _ _ (cupFactor_mul_dual_lowVector col hD μ) hx hv
  · have key : ∀ f g : (col.obj μ).obj.V,
        f ∈ (col.obj μ).obj.weight (fun i => -(dualWeight C w μ i : ℤ)) → col.dualVec μ f = 1 →
        f = lowVector w (col.obj μ).obj μ (col.vec μ) →
        c • f ∈ (col.obj μ).obj.weight x → g ∈ (col.obj μ).obj.weight x →
        g = col.dualVec μ g • f := fun f g hfw h1 hf hcf hg => by
      have hμ : (fun i => -(dualWeight C w μ i : ℤ)) = x := by
        by_contra h
        have h0 := Submodule.disjoint_def.1 ((col.obj μ).obj.iSupIndep_weight.pairwiseDisjoint
          (Ne.symm h)) _ hcf (Submodule.smul_mem _ c hfw)
        refine hc ?_
        have h2 := congrArg (col.dualVec μ) h0
        rwa [map_zero, map_smul, smul_eq_mul, h1, mul_one] at h2
      subst hμ hf
      exact (weight_lines col μ).2 g hg
    exact key _ _ (lowVector_mem_and_eq_zero_below S col μ).1 (col.dualVec_lowVector μ) rfl hx hv

/-- **The words with the labels of the cap of an end** take its highest vector to multiples of the
lowest one. -/
theorem applyF_eq_smul_endLowVec (a : (I → ℕ) × Bool) {u : List I}
    (hu : (u : Multiset I) = content C w (endLabel C w a))
    (hκ : ((extremalSequence C w fun j => (endLabel C w a j : ℤ)).map fun p => qFactorial (S.q ^ C.d p.1) p.2).prod ≠ 0) :
    applyF (endObj col a).obj u (col.signedVec a) =
      endLow col D a (applyF (endObj col a).obj u (col.signedVec a)) • endLowVec col a := by
  set L := extremalSequence C w fun j => (endLabel C w a j : ℤ)
  have hperm : u.Perm (letters L) := by
    rw [← Multiset.coe_eq_coe, hu, content_eq_divContent, coe_letters]
  have hw₀ : lettersWeight C (fun _ _ => 0) (u.map Sum.inl) =
      lettersWeight C (fun _ _ => 0) ((letters L).map Sum.inl) :=
    ((hperm.map _).map _).sum_eq
  have hmem := (isTopFunctional_endTop col fun _ _ => 0).mem a
  refine eq_endLow_smul_endLowVec col hD a hκ (x := endWeight a (C := C) (w := w) +
    lettersWeight C (fun _ _ => 0) ((letters L).map Sum.inl)) ?_
    (hw₀ ▸ applyF_mem _ _ u hmem)
  have h := applyF_mem (endObj col a).obj (fun _ _ => 0) (letters L) hmem
  rw [applyF_letters] at h
  exact h

end FloerLinks.Webster

end

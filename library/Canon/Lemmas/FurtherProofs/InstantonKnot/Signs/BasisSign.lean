/-
The signs of isomorphisms between spaces of parameters or conditions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn
import Mathlib.GroupTheory.Perm.Fin

/-!
# Signs of isomorphisms

The sign of a linearised problem belongs to the chosen bases of the parameters and of the
conditions.  In other coordinates it changes by the signs of the determinants.

## Main definition

* `FurtherProofs.InstantonKnot.basisSign e`: the sign of an isomorphism in the chosen bases.

## Main results

* `FurtherProofs.InstantonKnot.basisSign_prodUnique`,
  `FurtherProofs.InstantonKnot.basisSign_uniqueProd`,
  `FurtherProofs.InstantonKnot.basisSign_prodComm`: isomorphisms of products.
* `FurtherProofs.InstantonKnot.Orientation.signOf_comp_equiv`: the sign in other coordinates.
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] {n m k : ℕ}

/-- The sign of an isomorphism in given bases. -/
private def signIn (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) (e : V ≃L[ℝ] W) (h : n = m) :
    ℤ :=
  SignType.sign (c.det ((b.map e.toLinearEquiv).reindex (finCongr h)))

private theorem signIn_trans (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W)
    (d : Basis (Fin k) ℝ X) (e : V ≃L[ℝ] W) (f : W ≃L[ℝ] X) (h : n = m) (h' : m = k) :
    signIn b d (e.trans f) (h.trans h') = signIn b c e h * signIn c d f h' := by
  subst h h'
  have h1 : d.det (b.map (e.trans f).toLinearEquiv) =
      c.det (b.map e.toLinearEquiv) * d.det (c.map f.toLinearEquiv) := by
    simp only [Basis.det_apply]
    rw [mul_comm, ← Matrix.det_mul]
    congr 1
    rw [← d.toMatrix_mul_toMatrix (c.map f.toLinearEquiv)]
    congr 1
    ext i j
    simp [Basis.toMatrix_apply]
  have h2 := congrArg (fun x : ℝ => (SignType.sign x : ℤ)) h1
  simpa [signIn, sign_mul] using h2

private theorem signIn_eq_one (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) (e : V ≃L[ℝ] W)
    (h : n = m) (he : ∀ i, e (b i) = c (Fin.cast h i)) : signIn b c e h = 1 := by
  subst h
  have h1 : (b.map e.toLinearEquiv).reindex (finCongr rfl) = c :=
    Basis.eq_of_apply_eq fun i => by simpa using he i
  rw [signIn, h1, c.det_self, sign_one, SignType.coe_one]

/-- The sign in the other direction. -/
private theorem signIn_symm (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) (e : V ≃L[ℝ] W)
    (h : n = m) : signIn c b e.symm h.symm = signIn b c e h := by
  have h1 := signIn_trans b c b e e.symm h h.symm
  rw [signIn_eq_one b b _ _ fun i => by simp] at h1
  have h2 (s : SignType) (t : SignType) (h : (1 : ℤ) = s * t) : (t : ℤ) = s := by
    decide +revert
  exact h2 _ _ h1

/-- The basis of a product: the bases of the factors one after the other. -/
private def joined (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) :
    Basis (Fin (n + m)) ℝ (V × W) :=
  (b.prod c).reindex finSumFinEquiv

/-- The last factor is put first. -/
private theorem signIn_prodComm (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) (hm : m = 1) :
    signIn (joined c b) (joined b c) (.prodComm ℝ W V) (add_comm m n) = (-1) ^ n := by
  subst hm
  let σ : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm
  have h1 : ⇑(((joined c b).map (ContinuousLinearEquiv.prodComm ℝ W V).toLinearEquiv).reindex
      (finCongr (add_comm 1 n))) = joined b c ∘ σ := by
    refine funext fun i => ?_
    obtain ⟨i, rfl⟩ := (finRotate (n + 1)).surjective i
    have h1 : (finCongr (add_comm 1 n)).symm (finRotate (n + 1) i) = finAddFlip i := rfl
    rw [Function.comp_apply, Equiv.symm_apply_apply, Basis.reindex_apply, h1]
    refine i.addCases (fun i => ?_) fun i => ?_ <;> simp [joined]
  have h2 : Equiv.Perm.sign σ = (-1) ^ n := (Equiv.Perm.sign_symm _).trans (sign_finRotate _)
  rw [signIn, h1, AlternatingMap.map_perm, Basis.det_self, h2]
  rcases n.even_or_odd with h | h <;> simp [h.neg_one_pow]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The sign of an isomorphism in the chosen bases. -/
def basisSign (e : V ≃L[ℝ] W) : ℤ := signIn (finBasis ℝ V) (finBasis ℝ W) e e.finrank_eq

private theorem productSign_eq_signIn : productSign V W =
    signIn (joined (finBasis ℝ V) (finBasis ℝ W)) (finBasis ℝ (V × W)) (.refl ℝ _)
      finrank_prod.symm := by
  unfold productSign signIn
  congr 3
  ext i <;> simp [joined]

theorem productSign_mul_self : productSign V W * productSign V W = 1 := by
  rw [productSign_eq_signIn]
  nth_rw 2 [← signIn_symm]
  rw [← signIn_trans]
  exact signIn_eq_one _ _ _ _ fun _ => rfl

/-- The sign of an isomorphism from a product. -/
private theorem basisSign_eq {e : (V × W) ≃L[ℝ] X} [FiniteDimensional ℝ X] : basisSign e =
    productSign V W * signIn (joined (finBasis ℝ V) (finBasis ℝ W)) (finBasis ℝ X) e
      (finrank_prod.symm.trans e.finrank_eq) := by
  rw [productSign_eq_signIn, ← signIn_symm, basisSign]
  exact signIn_trans _ _ (finBasis ℝ X) (.refl ℝ _) e _ _

/-- The sign of the projection of a product with the zero space. -/
theorem basisSign_prodUnique : basisSign (.prodUnique ℝ V Unit) = productSign V Unit := by
  rw [basisSign_eq, signIn_eq_one, mul_one]
  intro i
  refine i.addCases (fun i => ?_) fun i => ?_
  · simp [joined]
    rfl
  · exact (Fin.cast finrank_zero_of_subsingleton i).elim0

/-- The same with the zero space in the first place. -/
theorem basisSign_uniqueProd : basisSign (.uniqueProd ℝ V Unit) = productSign Unit V := by
  rw [basisSign_eq, signIn_eq_one, mul_one]
  intro i
  refine i.addCases (fun i => ?_) fun i => ?_
  · exact (Fin.cast finrank_zero_of_subsingleton i).elim0
  · have h0 : finrank ℝ Unit = 0 := finrank_zero_of_subsingleton
    refine Eq.trans ?_ (congrArg (finBasis ℝ V) (Fin.ext ?_ : i = _))
    · simp [joined]
    · exact ((congrArg (· + (i : ℕ)) h0).trans (zero_add _)).symm

theorem basisSign_refl : basisSign (.refl ℝ V) = 1 := signIn_eq_one _ _ _ _ fun _ => rfl

/-- The sign of an isomorphism is one or minus one. -/
theorem basisSign_mul_self (e : V ≃L[ℝ] W) : basisSign e * basisSign e = 1 := by
  have h1 (r : ℝ) (hr : r ≠ 0) : (SignType.sign r : ℤ) * SignType.sign r = 1 := by
    rcases hr.lt_or_gt with h | h <;> simp [h]
  exact h1 _ ((finBasis ℝ W).isUnit_det (((finBasis ℝ V).map e.toLinearEquiv).reindex
    (finCongr e.finrank_eq))).ne_zero

/-- **The sign of the exchange of two factors**, one of which is the line. -/
theorem basisSign_prodComm : basisSign (.prodComm ℝ V ℝ) =
    (-1) ^ finrank ℝ V * (productSign ℝ V * productSign V ℝ) := by
  refine (signIn_symm _ _ (.prodComm ℝ ℝ V) (LinearEquiv.finrank_eq (.prodComm ℝ ℝ V))).trans ?_
  change basisSign (.prodComm ℝ ℝ V) = _
  have h1 := signIn_trans (joined (finBasis ℝ ℝ) (finBasis ℝ V)) (joined (finBasis ℝ V)
    (finBasis ℝ ℝ)) (finBasis ℝ (V × ℝ)) (.prodComm ℝ ℝ V) (.refl ℝ _) (add_comm _ _)
      finrank_prod.symm
  rw [signIn_prodComm _ _ (finrank_self ℝ), ← productSign_eq_signIn] at h1
  rw [basisSign_eq, mul_left_comm]
  exact congrArg _ h1

section Operators

variable {E F Z Φ Φ' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem det_eq (b : Basis (Fin n) ℝ V) (c : Basis (Fin n) ℝ W) (e : V ≃L[ℝ] W) :
    LinearMap.det (b.equivFunL.symm.trans (e.trans c.equivFunL)).toLinearMap =
      c.det ((b.map e.toLinearEquiv).reindex (finCongr rfl)) := by
  rw [← LinearMap.det_toMatrix', Basis.det_apply]
  congr 1
  ext i j
  have h1 : b.equivFunL.symm (Pi.single j 1) = b j := (b.equivFun_symm_apply _).trans (by simp)
  simp [LinearMap.toMatrix'_apply, Basis.toMatrix_apply, h1]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem sign_coordinates {p p' q q' : ℕ} (b : Basis (Fin p) ℝ V) (b' : Basis (Fin p') ℝ W)
    (c : Basis (Fin q) ℝ Φ) (c' : Basis (Fin q') ℝ Φ') (e : W ≃L[ℝ] V) (f : Φ ≃L[ℝ] Φ')
    (hp : p' = p) (hq : q = q') {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S = D z)
    (hSi : S.IsInvertible) :
    o.sign z ((ContinuousLinearMap.id ℝ F).prodMap (c.equivFunL.symm.trans (f.trans c'.equivFunL) :
      (Fin q → ℝ) →L[ℝ] Fin q' → ℝ) ∘L S ∘L (ContinuousLinearMap.id ℝ E).prodMap
        (b'.equivFunL.symm.trans (e.trans b.equivFunL) : (Fin p' → ℝ) →L[ℝ] Fin p → ℝ)) =
      signIn b' b e hp * signIn c c' f hq * o.sign z S := by
  subst hp hq
  rw [signIn, signIn, ← det_eq, ← det_eq]
  exact o.sign_onSecond hS hSi _ _

/-- **The sign for other parameters and conditions.** -/
theorem Orientation.signOf_comp_equiv [FiniteDimensional ℝ Φ] [FiniteDimensional ℝ Φ']
    {L : V × E →L[ℝ] F × Φ} (hz : .fst ℝ F Φ ∘L L ∘L .inr ℝ V E = D z) (hL : L.IsInvertible)
    (e : W ≃L[ℝ] V) (f : Φ ≃L[ℝ] Φ') :
    o.signOf z ((ContinuousLinearMap.id ℝ F).prodMap (f : Φ →L[ℝ] Φ') ∘L L ∘L
      (e : W →L[ℝ] V).prodMap (.id ℝ E)) = basisSign e * basisSign f * o.signOf z L := by
  refine Eq.trans ?_ (sign_coordinates o (finBasis ℝ V) (finBasis ℝ W) (finBasis ℝ Φ)
    (finBasis ℝ Φ') e f e.finrank_eq f.finrank_eq ((corner_bordered L).trans hz)
    (isInvertible_bordered hL))
  refine congrArg (o.sign z) (ContinuousLinearMap.ext fun x => ?_)
  let v := (finBasis ℝ W).equivFunL.symm x.2
  change ((L (e v, x.1)).1, (finBasis ℝ Φ').equivFunL (f (L (e v, x.1)).2)) =
    ((L ((finBasis ℝ V).equivFunL.symm ((finBasis ℝ V).equivFunL (e v)), x.1)).1,
      (finBasis ℝ Φ').equivFunL (f ((finBasis ℝ Φ).equivFunL.symm ((finBasis ℝ Φ).equivFunL
        (L ((finBasis ℝ V).equivFunL.symm ((finBasis ℝ V).equivFunL (e v)), x.1)).2))))
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

end Operators

end FurtherProofs.InstantonKnot

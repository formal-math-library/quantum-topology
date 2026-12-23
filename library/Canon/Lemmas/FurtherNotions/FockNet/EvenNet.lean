import Canon.Lemmas.ConformalNet.SquareNet
import Canon.Lemmas.FurtherNotions.FockNet.Parity
import Canon.Lemmas.VonNeumann.StandardForm.FixedPoints

/-!
# The even part of the Fock net

The even operators on the Fock spaces of the square-integrable functions on intervals, those that
commute with the parity, form a net.  It is local, has the split property and is covariant, and an
interval and its mirror image act from both sides on a standard form.  Two overlapping intervals
generate the even operators of their union, but two intervals that only touch do not: the product of
an odd operator of the one with an odd operator of the other is missing.  So the net has every
property of a conformal net but strong additivity, in place of which it is additive.

## Main definitions

* `FurtherNotions.FockNet.evenNet`: the net.

## Main results

* `FurtherNotions.FockNet.exists_splitHom_even`, `FurtherNotions.FockNet.exists_unitary_even`,
  `FurtherNotions.FockNet.exists_extends_even`: the split property, inner covariance and the vacuum
  sector.
* `FurtherNotions.FockNet.isGeneratedBy_even`: **additivity**, for overlapping intervals.
* `FurtherNotions.FockNet.not_isGeneratedBy_even`: **strong additivity fails**.
-/

open ConformalNet Filter GroupVonNeumann Interval Topology VonNeumannAlgebra
open PairNet (orient)
open SmallNets (reverses)
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.FockNet

section Even

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The even operators on a Fock space: those that commute with the parity. -/
def evenOperators : VonNeumannAlgebra (Fock H) :=
  ofCommutant ({parity H} : Set (Fock H →L[ℂ] Fock H))

variable {H}

/-- The even operators are those that commute with the parity. -/
theorem mem_evenOperators {x : Fock H →L[ℂ] Fock H} :
    x ∈ evenOperators H ↔ parity H * x = x * parity H := by
  refine (mem_ofCommutant_of_star_mem fun g hg => ?_).trans
    ⟨fun h => h _ rfl, fun h g hg => ?_⟩
  · rw [Set.mem_singleton_iff.1 hg, star_parity]
    rfl
  · rw [Set.mem_singleton_iff.1 hg, h]

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

/-- Second quantisation takes even operators to even operators. -/
theorem quant_mem_evenOperators (V : H →ₗᵢ[ℝ] L) {x : Fock H →L[ℂ] Fock H}
    (hx : x ∈ evenOperators H) : quant V x ∈ evenOperators L := by
  rw [mem_evenOperators] at hx ⊢
  have h := congrArg (· * parity L) (parity_mul_quant_mul_parity V x)
  simp only [hx, mul_assoc, parity_mul_self, mul_one] at h
  exact h

/-- The transpose of an even operator is even. -/
theorem orient_mem_evenOperators (r : Bool) {x : Fock H →L[ℂ] Fock H}
    (hx : x ∈ evenOperators H) : orient r x ∈ evenOperators H := by
  cases r
  · exact hx
  · rw [mem_evenOperators] at hx ⊢
    have h := congrArg (transpose (EllTwo.conj _)) hx
    rw [transpose_mul EllTwo.conj_conj, transpose_mul EllTwo.conj_conj, transpose_parity] at h
    exact h.symm

end Even

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {I J K : Interval}

/-- The action of an embedding respects parity. -/
theorem op_mem_evenOperators (f : Emb I J) {x : Op I} (hx : x ∈ evenOperators (Square I)) :
    op f x ∈ evenOperators (Square J) :=
  quant_mem_evenOperators _ (orient_mem_evenOperators _ hx)

/-- The even operators of an interval. -/
def evenAlg (I : Interval) : VonNeumannAlgCat.{0} :=
  { space := Fock (Square I), alg := evenOperators (Square I) }

/-- The map of an embedding. -/
def evenMap (f : Emb I J) : (evenAlg I).Elements →ₗ[ℂ] (evenAlg J).Elements where
  toFun x := ⟨op f x.1, op_mem_evenOperators f x.2⟩
  map_add' x y := Subtype.ext
    ((congrArg (quant _) (map_add (orient (reverses f)) x.1 y.1)).trans (map_add (quant _) _ _))
  map_smul' c x := Subtype.ext
    ((congrArg (quant _) (map_smul (orient (reverses f)) c x.1)).trans (map_smul (quant _) _ _))

/-- The action of an embedding on even operators is normal. -/
theorem isNormalMap_evenOp (f : Emb I J) :
    IsNormalMap fun x : (evenOperators (Square I)).toStarSubalgebra => op f x.1 := by
  simp only [op_eq]
  have h := isNormalMap_quant (halfDensity f) (evenOperators (Square I))
  cases reverses f
  exacts [h, h.transpose EllTwo.conj_conj]

/-- **The even part of the Fock net.** -/
def evenNet : Net where
  alg := evenAlg
  map := evenMap
  map_one f := Subtype.ext (op_one f)
  map_star f x := Subtype.ext (op_star f x.1)
  map_mul _ hf x y := Subtype.ext (op_mul hf x.1 y.1)
  map_mul_rev _ hf x y := Subtype.ext (op_mul_rev hf x.1 y.1)
  map_normal := isNormalMap_evenOp
  map_injective f _ _ h := Subtype.ext (op_injective f (congrArg Subtype.val h))
  map_id _ x := Subtype.ext (op_id x.1)
  map_comp g f x := Subtype.ext (op_comp g f x.1)

/-! ### Locality, the split property and inner covariance -/

/-- Intervals with disjoint interiors have commuting even operators. -/
theorem evenMap_mul_comm (f : Emb I K) (g : Emb J K)
    (h : Disjoint (interior f.range) (interior g.range)) (x : (evenNet.alg I).Elements)
    (y : (evenNet.alg J).Elements) :
    evenNet.map f x * evenNet.map g y = evenNet.map g y * evenNet.map f x :=
  Subtype.ext (quant_commute _ _ (inner_halfDensity f g h) _ _)

/-- The split property. -/
theorem exists_splitHom_even (f : Emb I K) (g : Emb J K) (hf : f.IsPreserving)
    (hg : g.IsPreserving) (h : Disjoint f.range g.range) :
    ∃ Φ : NormalStarAlgHom (spatialTensor (evenNet.alg I).alg (evenNet.alg J).alg)
      (evenNet.alg K).alg,
      (∀ x, Φ (leftFactor _ x) = evenNet.map f x) ∧ ∀ y, Φ (rightFactor _ y) = evenNet.map g y := by
  have ho := inner_halfDensity f g (h.mono interior_subset interior_subset)
  let φ := (joinHom _ _ ho).comp
    (spatialTensor (evenNet.alg I).alg (evenNet.alg J).alg).toStarSubalgebra.subtype
  have hn : IsNormalMap fun z => φ z := isNormalMap_joinHom _ _ ho _
  have hl : ∀ x, φ (leftFactor _ x) = (evenNet.map f x).1 := fun x =>
    (joinHom_leftAmp _ _ ho x.1).trans (op_of_isPreserving hf x.1).symm
  have hr : ∀ y, φ (rightFactor _ y) = (evenNet.map g y).1 := fun y =>
    (joinHom_rightAmp _ _ ho y.1).trans (op_of_isPreserving hg y.1).symm
  refine ⟨NormalStarAlgHom.ofRep φ hn (hn.apply_mem_of_generators le_rfl φ _ ?_),
    fun x => Subtype.ext (hl x), fun y => Subtype.ext (hr y)⟩
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact ⟨leftFactor _ ⟨x, hx⟩, rfl, hl ⟨x, hx⟩ ▸ (evenNet.map f ⟨x, hx⟩).2⟩
  · exact ⟨rightFactor _ ⟨y, hy⟩, rfl, hr ⟨y, hy⟩ ▸ (evenNet.map g ⟨y, hy⟩).2⟩

/-- An isometry onto its target takes the parity to the parity. -/
theorem quant_parity {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (V : H →ₗᵢ[ℝ] L)
    (hV : Function.Surjective V) : quant V (parity H) = parity L := ext_exponential fun k k' => by
  obtain ⟨f, rfl⟩ := hV k
  obtain ⟨f', rfl⟩ := hV k'
  rw [inner_quant, coproj_apply, coproj_apply, V.inner_map_map, sub_self, Real.exp_zero,
    Complex.ofReal_one, mul_one, parity_exponential, parity_exponential, inner_exponential,
    inner_exponential, inner_neg_right, inner_neg_right, V.inner_map_map]

/-- Inner covariance. -/
theorem exists_unitary_even (f : Emb I I) (hr : f.range = I.carrier) (hf : f.IsPreserving) :
    ∃ u ∈ unitary (evenNet.alg I).Elements, ∀ x, evenNet.map f x = u * x * star u := by
  have hs := surjective_halfDensity f hr
  obtain ⟨U, h1, h2, h3⟩ := exists_unitary_quant_eq (halfDensity f) hs
  have hU : U ∈ evenOperators (Square I) := mem_evenOperators.2 <| by
    have h := congrArg (· * U) ((h3 (parity _)).symm.trans (quant_parity _ hs))
    simp only [mul_assoc, h1, mul_one] at h
    exact h.symm
  exact ⟨⟨U, hU⟩, Unitary.mem_iff.2 ⟨Subtype.ext h1, Subtype.ext h2⟩,
    fun x => Subtype.ext ((op_of_isPreserving hf x.1).trans (h3 x.1))⟩

/-! ### The vacuum sector -/

section Double

variable {H L M : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

variable (H L) in
/-- The parity of an orthogonal sum is the product of the parities of the summands. -/
theorem quant_parity_mul_quant_parity :
    quant (inl H L) (parity H) * quant (inr H L) (parity L) = parity (WithLp 2 (H × L)) := by
  refine ContinuousLinearMap.ext_on dense_span_exponential ?_
  rintro _ ⟨p, rfl⟩
  rw [quant_inl, quant_inr, ← map_mul, parity_exponential, exponential_sum p, exponential_sum (-p)]
  show sumFactor H L ((leftAmp (parity H) * rightAmp (parity L) : HilbertTensor _ _ →L[ℂ] _)
    ((sumFactor H L).symm (sumFactor H L _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, mul_apply_eq_comp, rightAmp_tensorVector,
    leftAmp_tensorVector, parity_exponential, parity_exponential]
  rfl

/-- The two halves of an orthogonal sum act on the two factors of a square, and the even operators
commute with the product of the two parities. -/
theorem exists_doubleHom_even (V : M →ₗᵢ[ℝ] H) (σ τ : M →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪σ f, τ g⟫_ℝ = 0)
    (hs : ∀ l, ∃ f g, σ f + τ g = l) :
    ∃ Φ : (Fock L →L[ℂ] Fock L) →⋆ₐ[ℂ]
        (GroupL2 (Index H × Index H) →L[ℂ] GroupL2 (Index H × Index H)),
      (∀ N : VonNeumannAlgebra (Fock L), IsNormalMap fun z : N.toStarSubalgebra => Φ z.1) ∧
        (∀ x, Φ (quant σ x) = EllTwo.amp (Equiv.refl _) (quant V x)) ∧
          (∀ y, Φ (quant τ y) = EllTwo.amp (Equiv.prodComm _ _) (quant V y)) ∧
            ∀ z ∈ evenOperators L, Commute (EllTwo.amp (Equiv.refl _) (parity H) *
              EllTwo.amp (Equiv.prodComm _ _) (parity H)) (Φ z) := by
  have hσ : (halves V σ τ h hs).comp σ = (inl H H).comp V := LinearIsometry.ext fun f => by
    simpa using halves_add V σ τ h hs f 0
  have hτ : (halves V σ τ h hs).comp τ = (inr H H).comp V := LinearIsometry.ext fun g => by
    simpa using halves_add V σ τ h hs 0 g
  let W : Fock (WithLp 2 (H × H)) ≃ₗᵢ[ℂ] GroupL2 (Index H × Index H) :=
    (sumFactor H H).symm.trans (EllTwo.splitting (Equiv.refl _))
  have hW : ∀ z, W.conjStarAlgEquiv ((sumFactor H H).conjStarAlgEquiv z) =
      (EllTwo.splitting (Equiv.refl _)).conjStarAlgEquiv z := conj_symm_trans _ _
  have hl : ∀ x, W.conjStarAlgEquiv (quant (inl H H) x) = EllTwo.amp (Equiv.refl _) x := fun x => by
    rw [quant_inl]
    exact hW _
  have hr : ∀ y, W.conjStarAlgEquiv (quant (inr H H) y) = EllTwo.amp (Equiv.prodComm _ _) y :=
    fun y => by
      rw [quant_inr]
      exact (hW _).trans (ConformalNet.PairNet.unsplit_rightAmp _)
  refine ⟨(W.conjStarAlgEquiv : _ →⋆ₐ[ℂ] _).comp (quant (halves V σ τ h hs)), fun N => ?_,
    fun x => ?_, fun y => ?_, fun z hz => ?_⟩
  · exact isNormalMap_conj_quant (halves V σ τ h hs) W N
  · rw [StarAlgHom.comp_apply, ← quant_comp, hσ, quant_comp]
    exact hl _
  · rw [StarAlgHom.comp_apply, ← quant_comp, hτ, quant_comp]
    exact hr _
  · rw [← hl, ← hr, ← map_mul, quant_parity_mul_quant_parity]
    have hz' := mem_evenOperators.1 (quant_mem_evenOperators (halves V σ τ h hs) hz)
    exact (show Commute _ _ from hz').map W.conjStarAlgEquiv

end Double

/-- An interval has a half-density of norm one. -/
theorem exists_norm_eq_one (I : Interval) : ∃ k : Square I, ‖k‖ = 1 := by
  obtain ⟨k, hk⟩ := SquareNet.exists_square_ne_zero I
  exact ⟨‖k‖⁻¹ • k, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hk)]⟩

/-- An interval that is cut in two halves by an embedding and a reversing one acts from both sides
on a standard form of the even operators. -/
theorem exists_extends_even {D : Interval} (j : Emb J I) (σ τ : Emb J D) (hj : j.IsPreserving)
    (hσ : σ.IsPreserving) (hτ : ¬ τ.IsPreserving)
    (hd : Disjoint (interior σ.range) (interior τ.range)) (hc : σ.range ∪ τ.range = D.carrier) :
    ∃ (S : StandardForm (evenNet.alg I).alg)
      (Φ : (evenNet.alg D).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)),
      IsNormalMap (fun z => Φ z) ∧ (∀ x, Φ (evenNet.map σ x) = S.rep (evenNet.map j x)) ∧
        ∀ x, Φ (evenNet.map τ x) = (S.right (evenNet.map j x)).unop := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_doubleHom_even (halfDensity j) (halfDensity σ)
    (halfDensity τ) (inner_halfDensity σ τ hd) fun l => by
      obtain ⟨g, hg⟩ := exists_halfDensity_eq σ τ hc (rest (halfDensity σ) l) fun ξ =>
        inner_apply_rest _ ξ _
      exact ⟨coproj (halfDensity σ) l, g, hg ▸ apply_coproj_add_rest _ l⟩
  obtain ⟨k, hk⟩ := exists_norm_eq_one I
  let S₀ := EllTwo.standard (Index (Square I))
  let p : (allOperators (Fock (Square I))).toStarSubalgebra := ⟨parity _, mem_allOperators _⟩
  let u : (allOperators (Fock (Square I))).toStarSubalgebra := ⟨odd k hk, mem_allOperators _⟩
  have hQ : S₀.conjugation p = EllTwo.amp (Equiv.refl _) (parity (Square I)) *
      EllTwo.amp (Equiv.prodComm _ _) (parity (Square I)) :=
    congrArg (fun T => EllTwo.amp (Equiv.refl _) (parity (Square I)) *
      EllTwo.amp (Equiv.prodComm _ _) T) transpose_parity
  have hN : ∀ x, x ∈ evenOperators (Square I) ↔ x ∈ allOperators (Fock (Square I)) ∧
      Commute x (p : Fock (Square I) →L[ℂ] Fock (Square I)) := fun x =>
    mem_evenOperators.trans ⟨fun h => ⟨mem_allOperators x, h.symm⟩, fun h => h.2.symm⟩
  let S : StandardForm (evenOperators (Square I)) := S₀.fixedPoints hN
    (Subtype.ext parity_mul_self) (u := u) (Subtype.ext (odd_mul_self k hk))
    (Subtype.ext (parity_mul_odd k hk)) (Subtype.ext star_parity)
  refine ⟨S, fixedRep (Q := S₀.conjugation p)
    (Φ.comp (evenNet.alg D).alg.toStarSubalgebra.subtype) (fun z => hQ ▸ h4 z.1 z.2),
    isNormalMap_compress_fixed _ (h1 _) _ fun _ _ => rfl, fun x => ?_, fun x => ?_⟩
  · have e1 := op_of_isPreserving hσ x.1
    have e2 := op_of_isPreserving hj x.1
    have e : Φ (op σ x.1) = EllTwo.amp (Equiv.refl _) (op j x.1) :=
      (congrArg Φ e1).trans ((h2 x.1).trans (congrArg _ e2.symm))
    exact ContinuousLinearMap.ext fun v => Subtype.ext (congrArg (fun T => T v.1) e)
  · have e1 := op_of_not_isPreserving hτ x.1
    have e2 := op_of_isPreserving hj x.1
    have e : Φ (op τ x.1) =
        EllTwo.amp (Equiv.prodComm _ _) (transpose (EllTwo.conj _) (op j x.1)) :=
      (congrArg Φ e1).trans ((h3 _).trans (congrArg _ ((quant_transpose _ _).trans
        (congrArg _ e2.symm))))
    exact ContinuousLinearMap.ext fun v => Subtype.ext (congrArg (fun T => T v.1) e)

/-! ### Additivity -/

section Additivity

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

/-- What commutes with the even operators of a subspace and with the odd involution of one of its
vectors commutes with all operators of the subspace. -/
theorem quant_mul_comm_of_even (V : H →ₗᵢ[ℝ] L) (a : H) (ha : ‖a‖ = 1) {S : Fock L →L[ℂ] Fock L}
    (h : ∀ x ∈ evenOperators H, quant V x * S = S * quant V x)
    (hu : odd (V a) ((V.norm_map a).trans ha) * S = S * odd (V a) ((V.norm_map a).trans ha))
    (x : Fock H →L[ℂ] Fock H) : quant V x * S = S * quant V x := by
  obtain ⟨y, z, hy, hz, hx⟩ := exists_eq_add_mul (M := allOperators (Fock H))
    (p := ⟨parity H, mem_allOperators _⟩) (u := ⟨odd a ha, mem_allOperators _⟩)
    (Subtype.ext parity_mul_self) (Subtype.ext (odd_mul_self a ha))
    (Subtype.ext (parity_mul_odd a ha)) ⟨x, mem_allOperators x⟩
  have hx' : x = y.1 + z.1 * odd a ha := congrArg Subtype.val hx
  have h1 := h _ (mem_evenOperators.2 (congrArg Subtype.val hy.eq).symm)
  have h2 := h _ (mem_evenOperators.2 (congrArg Subtype.val hz.eq).symm)
  rw [hx', map_add, map_mul, quant_odd, add_mul, mul_add, h1, mul_assoc, hu, ← mul_assoc, h2,
    mul_assoc]

/-- Conjugation by an odd involution keeps what commutes with the even operators of a subspace. -/
theorem quant_mul_comm_conj (V : H →ₗᵢ[ℝ] L) (a : H) (ha : ‖a‖ = 1) {T : Fock L →L[ℂ] Fock L}
    (h : ∀ x ∈ evenOperators H, quant V x * T = T * quant V x) {u : Fock L →L[ℂ] Fock L}
    (hu : odd (V a) ((V.norm_map a).trans ha) = u) {x : Fock H →L[ℂ] Fock H}
    (hx : x ∈ evenOperators H) : quant V x * (u * T * u) = u * T * u * quant V x := by
  have huu : u * u = 1 := hu ▸ odd_mul_self _ _
  have hx' : odd a ha * x * odd a ha ∈ evenOperators H := mem_evenOperators.2 <| by
    have h1 := parity_mul_odd a ha
    have h2 := mem_evenOperators.1 hx
    have h3 : odd a ha * parity H = -(parity H * odd a ha) := by rw [h1, neg_neg]
    calc parity H * (odd a ha * x * odd a ha) = -(odd a ha * (parity H * x) * odd a ha) := by
          rw [← mul_assoc, ← mul_assoc, h1, neg_mul, neg_mul, mul_assoc (odd a ha)]
      _ = odd a ha * x * odd a ha * parity H := by
          rw [h2, mul_assoc _ (odd a ha) (parity H), h3, mul_neg]
          simp only [mul_assoc]
  have e : quant V (odd a ha * x * odd a ha) = u * quant V x * u := by
    rw [map_mul, map_mul, quant_odd, hu]
  have h1 := h _ hx'
  rw [e] at h1
  have h2 := congrArg (fun z => u * z * u) h1
  simp only [mul_assoc, huu, mul_one] at h2
  simp only [← mul_assoc, huu, one_mul] at h2
  simpa only [mul_assoc] using h2

end Additivity

/-- Subintervals that share an interior point have a common half-density of norm one. -/
theorem exists_halfDensity_eq_halfDensity (f : Emb I K) (g : Emb J K)
    (h : (interior f.range ∩ interior g.range).Nonempty) :
    ∃ (a : Square I) (b : Square J), ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ halfDensity f a = halfDensity g b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_interior) x hx
  have hsub : Set.Icc x (x + r / 2) ⊆ f.range ∩ g.range := fun y hy => by
    have := hs (Metric.mem_ball.2 (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]
      linarith [hy.2]))
    exact ⟨interior_subset this.1, interior_subset this.2⟩
  have hlt : x < x + r / 2 := by linarith
  have h0 := range_subset f (hsub (Set.left_mem_Icc.2 hlt.le)).1
  have h1 := range_subset f (hsub (Set.right_mem_Icc.2 hlt.le)).1
  let M : Interval := ⟨x, x + r / 2, hlt⟩
  let i : Emb M K := Emb.incl h0.1 h1.2
  obtain ⟨ξ, hξ⟩ := exists_norm_eq_one M
  have hi : i.range = Set.Icc x (x + r / 2) := Subtype.range_coe
  have hz := ae_halfDensity_eq_zero i ξ
  have hn : ‖halfDensity i ξ‖ = 1 := (LinearIsometry.norm_map _ _).trans hξ
  have hf : ‖pull f (halfDensity i ξ)‖ = ‖halfDensity i ξ‖ := norm_pull_eq f <|
    hz.mono fun y hy hy' => hy ⟨hy'.1, fun hyi => hy'.2 (hsub (hi ▸ hyi)).1⟩
  have hg : ‖pull g (halfDensity i ξ)‖ = ‖halfDensity i ξ‖ := norm_pull_eq g <|
    hz.mono fun y hy hy' => hy ⟨hy'.1, fun hyi => hy'.2 (hsub (hi ▸ hyi)).2⟩
  exact ⟨pull f (halfDensity i ξ), pull g (halfDensity i ξ), hf.trans hn, hg.trans hn,
    (halfDensity_pull f hf).trans (halfDensity_pull g hg).symm⟩

/-- What commutes with the even operators of an interval commutes with their images under second
quantisation. -/
theorem quant_mul_comm_of_op (f : Emb I K) {T : Op K}
    (h : ∀ x ∈ evenOperators (Square I), op f x * T = T * op f x) :
    ∀ x ∈ evenOperators (Square I), quant (halfDensity f) x * T = T * quant (halfDensity f) x :=
  fun x hx => by
    have h' := h _ (orient_mem_evenOperators (reverses f) hx)
    rwa [op, orient_orient, Bool.xor_self] at h'

/-- What commutes with the even operators of two overlapping intervals that cover a third commutes
with the even operators of this one. -/
theorem mul_comm_of_overlap (f : Emb I K) (g : Emb J K) (hc : f.range ∪ g.range = K.carrier)
    (ho : (interior f.range ∩ interior g.range).Nonempty) {T : Op K}
    (hf : ∀ x ∈ evenOperators (Square I), op f x * T = T * op f x)
    (hg : ∀ y ∈ evenOperators (Square J), op g y * T = T * op g y) :
    ∀ z ∈ evenOperators (Square K), z * T = T * z := by
  replace hf := quant_mul_comm_of_op f hf
  replace hg := quant_mul_comm_of_op g hg
  obtain ⟨a, b, ha, hb, hab⟩ := exists_halfDensity_eq_halfDensity f g ho
  obtain ⟨u, hu⟩ : ∃ u, odd (halfDensity f a) ((LinearIsometry.norm_map _ a).trans ha) = u :=
    ⟨_, rfl⟩
  have hu' : odd (halfDensity g b) ((LinearIsometry.norm_map _ b).trans hb) = u := by
    rw [← hu]
    simp only [hab]
  have huu : u * u = 1 := hu ▸ odd_mul_self _ _
  have hpu : parity (Square K) * u = -(u * parity (Square K)) := hu ▸ parity_mul_odd _ _
  -- what commutes with `u` and with the even operators of the two intervals is a scalar
  have key : ∀ S : Op K, u * S = S * u →
      (∀ x ∈ evenOperators (Square I), quant (halfDensity f) x * S = S * quant (halfDensity f) x) →
      (∀ y ∈ evenOperators (Square J), quant (halfDensity g) y * S = S * quant (halfDensity g) y) →
      ∃ c : ℂ, S = c • 1 := fun S hS h1 h2 => exists_eq_smul_one_of_cover f g hc S
    (fun x => quant_mul_comm_of_even _ a ha h1 (hu.symm ▸ hS) _)
    fun y => quant_mul_comm_of_even _ b hb h2 (hu'.symm ▸ hS) _
  have cf := fun x hx => quant_mul_comm_conj (halfDensity f) a ha hf hu (x := x) hx
  have cg := fun y hy => quant_mul_comm_conj (halfDensity g) b hb hg hu' (x := y) hy
  obtain ⟨c, hc'⟩ := key (T + u * T * u)
    (by rw [mul_add, add_mul, mul_assoc (u * T), huu, mul_one, ← mul_assoc, ← mul_assoc, huu,
      one_mul, add_comm])
    (fun x hx => by rw [mul_add, add_mul, hf x hx, cf x hx])
    fun y hy => by rw [mul_add, add_mul, hg y hy, cg y hy]
  obtain ⟨d, hd⟩ := key ((T - u * T * u) * parity (Square K))
    (by
      rw [mul_assoc _ (parity _) u, hpu, mul_neg, ← mul_assoc, ← mul_assoc, ← neg_mul]
      congr 1
      rw [mul_sub, sub_mul, mul_assoc (u * T), huu, mul_one, ← mul_assoc, ← mul_assoc, huu,
        one_mul, neg_sub])
    (fun x hx => ((show Commute _ T from hf x hx).sub_right (cf x hx)).mul_right
      (mem_evenOperators.1 (quant_mem_evenOperators _ hx)).symm)
    fun y hy => ((show Commute _ T from hg y hy).sub_right (cg y hy)).mul_right
      (mem_evenOperators.1 (quant_mem_evenOperators _ hy)).symm
  have hd' : T - u * T * u = d • parity (Square K) := by
    have h := congrArg (· * parity (Square K)) hd
    simp only [mul_assoc, parity_mul_self, mul_one, smul_mul_assoc, one_mul] at h
    simpa only [mul_assoc] using h
  have hT : (2 : ℂ) • T = c • 1 + d • parity (Square K) := by
    rw [← hc', ← hd', two_smul]
    abel
  intro z hz
  have hz' := mem_evenOperators.1 hz
  have h2 : (2 : ℂ) • (z * T) = (2 : ℂ) • (T * z) := by
    rw [← mul_smul_comm, ← smul_mul_assoc, hT, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_one, one_mul, hz']
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- **Additivity**: the even operators of two overlapping intervals that cover a third generate
those of this one. -/
theorem isGeneratedBy_even (f : Emb I K) (g : Emb J K) (hc : f.range ∪ g.range = K.carrier)
    (ho : (interior f.range ∩ interior g.range).Nonempty) :
    (evenNet.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (evenNet.map f x).1) ∪ Set.range (fun y => (evenNet.map g y).1)) := by
  refine ⟨Set.union_subset (Set.range_subset_iff.2 fun x => (evenNet.map f x).2)
    (Set.range_subset_iff.2 fun y => (evenNet.map g y).2), fun Q hQ z hz => ?_⟩
  rw [← SetLike.mem_coe, ← Q.commutant_commutant]
  refine mem_commutant_iff.2 fun T hT => (mul_comm_of_overlap f g hc ho
    (fun x hx => mem_commutant_iff.1 hT _ (hQ (Or.inl ⟨⟨x, hx⟩, rfl⟩)))
    (fun y hy => mem_commutant_iff.1 hT _ (hQ (Or.inr ⟨⟨y, hy⟩, rfl⟩))) z hz).symm

/-- **Strong additivity fails**: the even operators of two subintervals with disjoint interiors do
not generate those of the interval. -/
theorem not_isGeneratedBy_even (f : Emb I K) (g : Emb J K)
    (h : Disjoint (interior f.range) (interior g.range)) :
    ¬ (evenNet.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (evenNet.map f x).1) ∪ Set.range (fun y => (evenNet.map g y).1)) :=
  fun hg => by
  obtain ⟨a, ha⟩ := exists_norm_eq_one I
  obtain ⟨b, hb⟩ := exists_norm_eq_one J
  obtain ⟨T, hT⟩ : ∃ T, quant (halfDensity f) (parity (Square I)) = T := ⟨_, rfl⟩
  have hTs : star T = T := by rw [← hT, ← map_star, star_parity]
  have hS : ∀ z ∈ ({T} : Set (Op K)), star z ∈ ({T} : Set (Op K)) := fun z hz => by
    rw [Set.mem_singleton_iff.1 hz, hTs]
    rfl
  have hle := hg.2 (show _ ⊆ (ofCommutant {T} : Set (Op K)) from ?_)
  · -- the product of two odd involutions is even, and anticommutes with `T`
    obtain ⟨u, hu⟩ : ∃ u, quant (halfDensity f) (odd a ha) = u := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, quant (halfDensity g) (odd b hb) = v := ⟨_, rfl⟩
    have huu : u * u = 1 := by rw [← hu, ← map_mul, odd_mul_self, map_one]
    have hvv : v * v = 1 := by rw [← hv, ← map_mul, odd_mul_self, map_one]
    have hTT : T * T = 1 := by rw [← hT, ← map_mul, parity_mul_self, map_one]
    have hTu : T * u = -(u * T) := by
      rw [← hT, ← hu, ← map_mul, parity_mul_odd, map_neg, map_mul]
    have hTv : T * v = v * T := hT ▸ hv ▸ quant_commute _ _ (inner_halfDensity f g h) _ _
    have hpu : parity (Square K) * u = -(u * parity (Square K)) := by
      rw [← hu, quant_odd, parity_mul_odd]
    have hpv : parity (Square K) * v = -(v * parity (Square K)) := by
      rw [← hv, quant_odd, parity_mul_odd]
    have huv : u * v ∈ evenOperators (Square K) := mem_evenOperators.2 <| by
      rw [← mul_assoc, hpu, neg_mul, mul_assoc, hpv, mul_neg, neg_neg, mul_assoc]
    have h1 := (mem_ofCommutant_of_star_mem hS).1 (hle huv) T rfl
    rw [← mul_assoc, hTu, neg_mul, mul_assoc, hTv, ← mul_assoc, neg_eq_iff_add_eq_zero,
      ← two_smul ℂ, smul_eq_zero] at h1
    have h2 := congrArg (· * (T * (v * u))) (h1.resolve_left two_ne_zero)
    have h3 : u * v * T * (T * (v * u)) = 1 := by
      rw [mul_assoc (u * v), ← mul_assoc T, hTT, one_mul, mul_assoc u, ← mul_assoc v, hvv, one_mul,
        huu]
    simp only [h3, zero_mul] at h2
    exact exponential_ne_zero (0 : Square K)
      (congrArg (fun S : Op K => S (exponential 0)) h2)
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · refine (mem_ofCommutant_of_star_mem hS).2 fun z hz => ?_
      rw [Set.mem_singleton_iff.1 hz, ← hT]
      exact (map_mul _ _ _).symm.trans ((congrArg _ (mem_evenOperators.1
        (orient_mem_evenOperators (reverses f) x.2))).trans (map_mul _ _ _))
    · refine (mem_ofCommutant_of_star_mem hS).2 fun z hz => ?_
      rw [Set.mem_singleton_iff.1 hz, ← hT]
      exact quant_commute _ _ (inner_halfDensity f g h) _ _

end FurtherNotions.FockNet

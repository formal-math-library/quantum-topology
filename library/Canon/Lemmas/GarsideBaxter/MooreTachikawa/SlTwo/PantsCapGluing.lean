/-
The pair of pants glued scheme-theoretically to the cap of `SL₂`.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Exists
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsCap
import Canon.Lemmas.InvariantTheory.Comodule.Points

/-!
# The pants glued to the cap without taking radicals

Twisting the third leg of the pants by the group coordinate of the cap turns the moment equations
into those of the slice through the unit, over any ring.  So a function invariant modulo the ideal
of the equations lies in this ideal once it restricts to zero on the slice, and the gluing of the
pants with the cap is the cotangent bundle.

## Main results

* `GarsideBaxter.MooreTachikawa.SlTwo.mem_pairIdeal_iff_sliceMap_eq_zero`: the kernel of the
  restriction on the functions invariant modulo the ideal.
* `GarsideBaxter.MooreTachikawa.SlTwo.exists_isGluingAlong_pants_cap`: the gluing is `T*SL₂`.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra
open SlTwo (Lie mat tangentE tangentH tangentF smooth_functions)
open HopfAlgebra.SpecialLinearFunctions (entry generic)

namespace GarsideBaxter.MooreTachikawa.SlTwo

section Coaction

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- The coaction of an element is found from the values at the points. -/
theorem coactAlgHom_eq_of_forall_point (a : HamiltonianAction P G) {x : A}
    {w : A ⊗[ℂ] G.functions}
    (h : ∀ g : G.Point, TensorProduct.rid ℂ A (g.toLinearMap.lTensor A w) = a.act g x) :
    a.coactAlgHom x = w :=
  RightComodule.tensor_ext_of_forall_point fun g ↦ (a.act_apply g x).symm.trans (h g).symm

/-- An element that all points move into `y + I` has coaction `y ⊗ 1` modulo `I`. -/
theorem map_coactAlgHom_eq (a : HamiltonianAction P G) {I : Ideal A} {x y : A}
    (h : ∀ g, a.act g x - y ∈ I) :
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ I) (AlgHom.id ℂ G.functions)
      (a.coactAlgHom x) = Ideal.Quotient.mkₐ ℂ I y ⊗ₜ 1 :=
  RightComodule.tensor_ext_of_forall_point fun g ↦ by
    have hw : ∀ w, TensorProduct.rid ℂ (A ⧸ I) (g.toLinearMap.lTensor _
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ I) (AlgHom.id ℂ G.functions) w)) =
        Ideal.Quotient.mkₐ ℂ I (TensorProduct.rid ℂ A (g.toLinearMap.lTensor A w)) := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v => simp
    rw [hw, show TensorProduct.rid ℂ A (g.toLinearMap.lTensor A (a.coactAlgHom x)) = a.act g x
      from (a.act_apply g x).symm]
    simpa using Ideal.Quotient.eq.2 (h g)

/-- An element that all points fix modulo `I` has brackets in `I` with the comoments. -/
theorem bracket_comoment_mem_of_invariant (a : HamiltonianAction P G) {I : Ideal A} {x : A}
    (h : ∀ g, a.act g x - x ∈ I) (ξ : G.LieAlg) : P.bracket (a.comoment ξ) x ∈ I := by
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  set φ := PointDerivation.toForm ℂ G.functions ξ
  have hw : ∀ w, TensorProduct.rid ℂ (A ⧸ I) (φ.lTensor _
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ I) (AlgHom.id ℂ G.functions) w)) =
      Ideal.Quotient.mkₐ ℂ I (TensorProduct.rid ℂ A (φ.lTensor A w)) := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp
  rw [a.bracket_comoment, RightComodule.formAction_apply]
  refine (hw (a.coactAlgHom x)).symm.trans ?_
  rw [map_coactAlgHom_eq a h]
  simp [φ, PointDerivation.toForm_one]

end Coaction

variable {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2}
  {ε : Z.carrier ≃ₐ[ℂ] Polynomial (specialLinear 2).functions}

/-- The moment ideal of the third leg and the cap. -/
abbrev capIdeal (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2) :
    Ideal (pantsCap Z).carrier :=
  pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()

/-- The diagonal action of the third leg and the cap. -/
abbrev capAct (g : (specialLinear 2).Point) :
    (pantsCap Z).carrier →ₐ[ℂ] (pantsCap Z).carrier :=
  pairAct (pantsCap Z) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ()) () g

/-- The diagonal action on a function on the pants. -/
theorem capAct_inPants (g : (specialLinear 2).Point) (p : pants.carrier) :
    capAct g (inPants p : (pantsCap Z).carrier) = inPants ((pants.action 2).act g p) :=
  (congrArg _ (act_inr_inPants g p)).trans (act_inl_inPants 2 g p)

/-- The diagonal action on a function on the cap. -/
theorem capAct_inCap (g : (specialLinear 2).Point) (c : Z.carrier) :
    capAct g (inCap c) = inCap ((Z.action ()).act g c) :=
  (congrArg _ (act_inr_inCap g c)).trans (act_inl_inCap 2 g _)

/-- The comoment map of the third leg, through the two matrices of a point. -/
theorem pants_comoment_two (ξ : Lie) :
    (pants.action 2).comoment ξ = mat ξ 0 1 • (legMatrix pantsVar 1).det -
      mat ξ 1 0 • (legMatrix pantsVar 0).det +
      mat ξ 0 0 • ((legMatrix pantsVar 0).adjugate * legMatrix pantsVar 1).trace := by
  refine MvPolynomial.funext (R := ℂ) fun x ↦ ?_
  have hev : ∀ p : pants.carrier,
      MvPolynomial.eval x (p : MvPolynomial (Fin 3 → Fin 2) ℂ) = pantsEval x p := fun p ↦
    DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval x).symm p
  have hx : ∀ a, (legMatrix pantsVar a).map (pantsEval x) = legMatrix x a := fun a ↦
    Matrix.ext fun i j ↦ pantsEval_var x _
  have hadj : ∀ M : Matrix (Fin 2) (Fin 2) pants.carrier,
      M.adjugate.map (pantsEval x) = (M.map (pantsEval x)).adjugate := fun M ↦
    AlgHom.map_adjugate (pantsEval x) M
  rw [hev, hev, apply_pants_comoment, show (fun u ↦ pantsEval x (pantsVar u)) = x from
    funext (pantsEval_var x), momentValue_two _ (SlTwo.mat_one_one ξ)]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, AlgHom.map_det, AddMonoidHom.map_trace,
    AlgHom.mapMatrix_apply, Matrix.map_mul, hadj, hx]

variable (hZ : IsCapCoordinates Z ε)
include hZ

/-- The comoment map of the cap at the unit of the group, as a polynomial in the parameter. -/
theorem mapAlgHom_comoment (ξ : Lie) :
    Polynomial.mapAlgHom (unitPoint (G := specialLinear 2)) (ε ((Z.action ()).comoment ξ)) =
      Polynomial.C (mat ξ 1 0) + Polynomial.C (mat ξ 0 1) * Polynomial.X := by
  refine Polynomial.funext fun t ↦ ?_
  have h := hZ.capEval_comoment unitPoint t ξ
  rw [capForm_apply, show pointInv (unitPoint (G := specialLinear 2)) =
      (1 : WithConv (specialLinear 2).Point).ofConv from (congrArg WithConv.ofConv inv_one : _),
    show PointDerivation.adjoint (1 : WithConv (specialLinear 2).Point).ofConv ξ = ξ from
      PointDerivation.adjoint_one ξ] at h
  refine ((congrFun (Polynomial.coe_aeval_eq_eval t) _).symm.trans h).trans ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- **The equations of the slice.**  Modulo the moment ideal, every function moved to the unit by
the group coordinate of the cap is a function of its restriction to the slice. -/
theorem exists_twist_eq_comp_sliceMap :
    ∃ ψ : (specialLinear 2).CotangentFunctions →ₐ[ℂ] (pantsCap Z).carrier ⧸ capIdeal Z,
      ∀ z, (∀ g, capAct g z - z ∈ capIdeal Z) →
        Ideal.Quotient.mkₐ ℂ _ z = ψ (sliceMap ε z) := by
  have := smooth_functions
  obtain ⟨d, hd, hdc⟩ := exists_pairAction (pantsCap Z)
    (i := fun _ : Unit ↦ .inl 2) (j := fun _ ↦ .inr ())
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp at h ⊢) ()
  set I := capIdeal Z
  let mk : (pantsCap Z).carrier →ₐ[ℂ] (pantsCap Z).carrier ⧸ I := Ideal.Quotient.mkₐ ℂ I
  let γ₀ : (specialLinear 2).functions →ₐ[ℂ] (pantsCap Z).carrier ⧸ I :=
    ((mk.comp inCap).comp ε.symm.toAlgHom).comp (IsScalarTower.toAlgHom ℂ _ _)
  let mult := Algebra.TensorProduct.lift mk γ₀ fun _ _ ↦ Commute.all _ _
  let τ := mult.comp d.coactAlgHom
  have hmult : ∀ w, mult w = Algebra.TensorProduct.lift (AlgHom.id ℂ _) γ₀
      (fun _ _ ↦ Commute.all _ _)
      (Algebra.TensorProduct.map mk (AlgHom.id ℂ (specialLinear 2).functions) w) := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [mult]
  have hτ : ∀ x y, (∀ g, d.act g x - y ∈ I) → τ x = mk y := fun x y h ↦ by
    change mult (d.coactAlgHom x) = _
    rw [hmult, map_coactAlgHom_eq d h]
    simp [mk]
  have hτI : ∀ a ∈ I, τ a = 0 := fun a ha ↦ by
    refine (hτ a 0 fun g ↦ ?_).trans (map_zero mk)
    rw [sub_zero]
    refine (show I ≤ I.comap (d.act g) from Ideal.span_le.2 ?_) ha
    rintro _ ⟨⟨⟨⟩, ξ⟩, rfl⟩
    refine Set.mem_preimage.2 (Ideal.subset_span ⟨((), PointDerivation.adjoint g ξ), ?_⟩)
    exact (hdc _).symm.trans ((d.act_comoment_adjoint g ξ).symm.trans (congrArg _ (hdc ξ)))
  -- the twist of a function on the group, of the parameter and of a variable
  have hC : ∀ f, τ (inCap (ε.symm (Polynomial.C f))) = algebraMap ℂ _ (unitPoint f) :=
    DFunLike.congr_fun (f := ((τ.comp inCap).comp ε.symm.toAlgHom).comp
        (IsScalarTower.toAlgHom ℂ _ _))
      (g := (Algebra.ofId ℂ _).comp (unitPoint (G := specialLinear 2))) <|
      SpecialLinearFunctions.algHom_ext fun i j ↦ by
    change mult (d.coactAlgHom (inCap (ε.symm (Polynomial.C (entryFunction 2 i j))))) =
      algebraMap ℂ _ (unitPoint (entryFunction 2 i j))
    let a : Fin 2 → (specialLinear 2).functions := fun k ↦ (generic ℂ 2).adjugate i k
    rw [coactAlgHom_eq_of_forall_point d (w := ∑ k,
      inCap (ε.symm (Polynomial.C (entryFunction 2 k j))) ⊗ₜ[ℂ] a k) fun g ↦ ?_]
    · let γ₁ : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] (pantsCap Z).carrier ⧸ I := γ₀
      refine Eq.trans (b := γ₁ (∑ k, entry ℂ 2 k j * (generic ℂ 2).adjugate i k)) ?_ ?_
      · rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (map_mul γ₁ _ _).symm
      have h := congrFun (congrFun (Matrix.adjugate_mul (generic ℂ 2)) i) j
      rw [SpecialLinearFunctions.det_generic, one_smul, Matrix.mul_apply] at h
      refine Eq.trans (congrArg γ₁ ((Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans h)) ?_
      refine Eq.trans ?_ (congrArg (algebraMap ℂ _)
        (SpecialLinearFunctions.counitAlg_entry ℂ 2 i j).symm)
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · rw [hd, capAct_inCap, (ε.eq_symm_apply).2 (hZ.act_base g _), leftShift_entryFunction,
        pointMatrix_pointInv]
      simp only [map_sum, TensorProduct.rid_tmul, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, ← Polynomial.smul_C, map_smul]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • _) ?_
      exact congrFun (congrFun (AlgHom.map_adjugate
        (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (generic ℂ 2)) i) k
  have hX : τ (inCap (ε.symm Polynomial.X)) = mk (inCap (ε.symm Polynomial.X)) :=
    hτ _ _ fun g ↦ by rw [hd, capAct_inCap, hZ.act_param, sub_self]; exact zero_mem _
  set t := mk (inCap (ε.symm Polynomial.X))
  let x : (Fin 3 → Fin 2) → (pantsCap Z).carrier ⧸ I := fun u ↦ τ (inPants (pantsVar u))
  have hP : ∀ p, τ (inPants p) = pantsEval x p :=
    DFunLike.congr_fun (f := τ.comp inPants) (g := pantsEval x) <|
      MvPolynomial.algHom_ext (R := ℂ) fun u ↦ (pantsEval_var x u).symm
  have hc : ∀ c, τ (inCap c) =
      Polynomial.aeval t (Polynomial.mapAlgHom (unitPoint (G := specialLinear 2)) (ε c)) :=
    fun c ↦ by
    have h : (τ.comp inCap).comp ε.symm.toAlgHom =
        (Polynomial.aeval t).comp (Polynomial.mapAlgHom (unitPoint (G := specialLinear 2))) :=
      Polynomial.algHom_ext' (AlgHom.ext fun f ↦ by simp [hC]) (by simp [hX])
    simpa using DFunLike.congr_fun h (ε c)
  -- the three equations
  have hdet : ∀ a, pantsEval x (legMatrix pantsVar a).det = (legMatrix x a).det := fun a ↦ by
    rw [AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ pantsEval_var x _)
  have heq : ∀ ξ, mat ξ 0 1 • ((legMatrix x 1).det + t) +
      mat ξ 1 0 • (1 - (legMatrix x 0).det) +
      mat ξ 0 0 • ((legMatrix x 0).adjugate * legMatrix x 1).trace = 0 := fun ξ ↦ by
    have h := hτI _ (Ideal.subset_span ⟨((), ξ), rfl⟩)
    dsimp only at h
    rw [comoment_add_comoment, map_add, hP, hc, pants_comoment_two, mapAlgHom_comoment hZ] at h
    have hm : ∀ a, (legMatrix pantsVar a).map (pantsEval x) = legMatrix x a := fun a ↦
      Matrix.ext fun i j ↦ pantsEval_var x _
    have hadj : ∀ M : Matrix (Fin 2) (Fin 2) pants.carrier,
        M.adjugate.map (pantsEval x) = (M.map (pantsEval x)).adjugate := fun M ↦
      AlgHom.map_adjugate (pantsEval x) M
    simp only [map_add, map_sub, map_smul, hdet, AddMonoidHom.map_trace, Matrix.map_mul,
      hadj, hm, Polynomial.aeval_C, Polynomial.aeval_X,
      map_mul] at h
    rw [← h]
    simp only [Algebra.smul_def]
    ring
  have hE := heq tangentE
  have hF := heq tangentF
  have hH := heq tangentH
  simp [SlTwo.mat_e, SlTwo.mat_f, SlTwo.mat_h] at hE hF hH
  obtain ⟨γ, N, hγ, hN, hx, hNdet⟩ := exists_sliceValue x (sub_eq_zero.1 hF).symm hH
  let e₁ (i j : Fin 2) : Lie →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).comp mat
  let L : Lie →ₗ[ℂ] (pantsCap Z).carrier ⧸ I := (e₁ 0 0).smulRight (2 * N 0 0) +
    (e₁ 0 1).smulRight (N 1 0) + (e₁ 1 0).smulRight (N 0 1)
  let ψ : (specialLinear 2).CotangentFunctions →ₐ[ℂ] (pantsCap Z).carrier ⧸ I :=
    Algebra.TensorProduct.productMap
      (SpecialLinearFunctions.lift γ hγ : (specialLinear 2).functions →ₐ[ℂ] _)
      (SymmetricAlgebra.lift L)
  have hbase : (Matrix.of fun i j ↦ baseFunction (entryFunction 2 i j)).map
      ψ.toRingHom = γ := Matrix.ext fun i j ↦ by
    refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
    rw [map_one, mul_one]
    exact SpecialLinearFunctions.lift_entry γ hγ i j
  have hfib : fibreMatrix.map ψ.toRingHom = N := by
    have hf : ∀ ξ, ψ (fibreFunction ξ) = L ξ := fun ξ ↦ by
      refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
      exact ((congrArg (· * _) (map_one (SpecialLinearFunctions.lift γ hγ))).trans
        (one_mul _)).trans (SymmetricAlgebra.lift_ι_apply _ _)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibreMatrix, hf, L, e₁, SlTwo.mat_e, SlTwo.mat_f, SlTwo.mat_h, hN, Algebra.smul_def,
        ← mul_assoc, ← map_ofNat (algebraMap ℂ ((pantsCap Z).carrier ⧸ I)), ← map_mul]
  have hψ : ψ.comp (sliceMap ε) = τ := by
    refine pantsCap_algHom_ext ε (fun u ↦ ?_) (fun f ↦ ?_) ?_
    · rw [AlgHom.comp_apply, sliceMap_inPants]
      refine (map_sliceValue ψ.toRingHom _ _ u).trans ?_
      rw [hbase, hfib]
      exact (congrFun hx u).symm
    all_goals
      rw [AlgHom.comp_apply]
      refine (congrArg ψ (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _)).trans ?_
      rw [map_one, one_mul]
    · simp [hC]
      exact ψ.commutes (Coalgebra.counit f)
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
        Polynomial.coe_mapAlgHom, Polynomial.map_X, Polynomial.aeval_X, map_neg, hX]
      rw [show ψ fibreMatrix.det = N.det from (RingHom.map_det
        ψ.toRingHom fibreMatrix).trans
          (congrArg Matrix.det (show ψ.toRingHom.mapMatrix fibreMatrix = N from hfib)),
        hNdet]
      linear_combination -hE
  refine ⟨ψ, fun z hz ↦ ?_⟩
  rw [← AlgHom.comp_apply, hψ]
  exact (hτ z z fun g ↦ by rw [hd]; exact hz g).symm

/-- **The kernel of the restriction to the slice** on the functions invariant modulo the moment
ideal is this ideal. -/
theorem mem_pairIdeal_iff_sliceMap_eq_zero {z : (pantsCap Z).carrier}
    (hz : ∀ g, capAct g z - z ∈ capIdeal Z) : z ∈ capIdeal Z ↔ sliceMap ε z = 0 := by
  refine ⟨sliceMap_eq_zero_of_mem_pairIdeal hZ, fun h ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_twist_eq_comp_sliceMap hZ
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((hψ z hz).trans ?_)
  rw [h, map_zero]

omit hZ in
/-- The functions invariant modulo the moment ideal bracket this ideal into itself. -/
theorem bracket_mem_capIdeal {a w : (pantsCap Z).carrier} (ha : a ∈ capIdeal Z)
    (hw : ∀ g, capAct g w - w ∈ capIdeal Z) :
    (pantsCap Z).poisson.bracket a w ∈ capIdeal Z := by
  have := smooth_functions
  obtain ⟨d, hd, hdc⟩ := exists_pairAction (pantsCap Z)
    (i := fun _ : Unit ↦ .inl 2) (j := fun _ ↦ .inr ())
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp at h ⊢) ()
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨⟨⟩, ξ⟩, rfl⟩ := hu
    dsimp only
    rw [← hdc ξ]
    exact bracket_comoment_mem_of_invariant d (fun g ↦ by rw [hd]; exact hw g) ξ
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add, LinearMap.add_apply] using add_mem hu hv
  | smul r u hu hu' =>
    rw [smul_eq_mul, (pantsCap Z).poisson.bracket_skew_and_leibniz.2]
    exact add_mem (Ideal.mul_mem_left _ _ hu') (Ideal.mul_mem_right _ _ hu)

omit hZ in
/-- A factor outside the glued pair keeps the moment ideal. -/
theorem act_mem_capIdeal {r : Fin 3} (hr : r ≠ 2) (g : (specialLinear 2).Point)
    {a : (pantsCap Z).carrier} (ha : a ∈ capIdeal Z) :
    ((pantsCap Z).action (.inl r)).act g a ∈ capIdeal Z := by
  refine (show capIdeal Z ≤ (capIdeal Z).comap (((pantsCap Z).action (.inl r)).act g) from
    Ideal.span_le.2 ?_) ha
  rintro _ ⟨⟨⟨⟩, ξ⟩, rfl⟩
  refine Set.mem_preimage.2 (Ideal.subset_span ⟨((), ξ), ?_⟩)
  rw [map_add, (pantsCap Z).act_comoment _ _ (by simpa using hr),
    (pantsCap Z).act_comoment _ _ Sum.inl_ne_inr]

/-- **The pants glued to the cap, nilpotent functions kept, are the cotangent bundle**, the first
leg translating on the left and the second on the right. -/
theorem exists_isGluingAlong_pants_cap
    (e : {a : Fin 3 // a ≠ 2} ⊕ {b : Unit // b ≠ ()} ≃ Unit ⊕ Unit)
    (he₀ : e (.inl ⟨0, by decide⟩) = .inl ()) (he₁ : e (.inl ⟨1, by decide⟩) = .inr ()) :
    ∃ T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ specialLinear 2,
      pants.IsGluingAlong Z T 2 () e ∧ T.IsCotangentAlong (Equiv.refl _) := by
  have := smooth_functions
  obtain ⟨T, hT⟩ := exists_isContraction (X := pantsCap Z) (i := fun _ : Unit ↦ .inl 2)
    (j := fun _ ↦ .inr ()) (e := Sum.elim (fun _ ↦ .inl 0) fun _ ↦ .inl 1)
    (β := Unit ⊕ Unit)
    (by rintro ((⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩) ((⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩) h <;> simp at h ⊢)
  refine ⟨T, ?_, pants_cap hZ hT⟩
  set S := pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () with hS
  obtain ⟨π, hπ⟩ := hT
  have hΦ : RightComodule.IsInvariantQuotient S (capIdeal Z).radical ((sliceMap ε).comp S.val) :=
    ⟨sliceMap_invariants_surjective hZ, fun x ↦ (mem_radical_iff_sliceMap_eq_zero hZ x.2).symm⟩
  obtain ⟨σ, hσ⟩ := hπ.isInvariantQuotient.exists_algEquiv hΦ
  set A := (pants.reindex (factorLast (2 : Fin 3))).split
  set B := (Z.reindex ((Equiv.sumComm _ _).trans (factorLast ()))).split
  have hI : momentIdeal A B = capIdeal Z := by
    refine congrArg Ideal.span (Set.ext fun x ↦ ⟨?_, ?_⟩) <;>
      (rintro ⟨⟨⟨⟩, ξ⟩, rfl⟩
       refine ⟨⟨(), ξ⟩, ?_⟩)
    · exact comoment_add_comoment ξ
    · exact (comoment_add_comoment ξ).symm
  have hd : ∀ g z, diagonalAct A B () g z = capAct g z := fun g ↦
    DFunLike.congr_fun (Algebra.TensorProduct.ext' fun p c ↦ by
      change (pants.action 2).act g p ⊗ₜ[ℂ] (Z.action ()).act g c =
        capAct g (p ⊗ₜ[ℂ] c : pants.carrier ⊗[ℂ] Z.carrier)
      have h : ∀ (q : pants.carrier) (b : Z.carrier),
          (q ⊗ₜ[ℂ] b : pants.carrier ⊗[ℂ] Z.carrier) =
            (inPants q * inCap b : (pantsCap Z).carrier) := fun q b ↦
        (congrArg₂ (fun (u : pants.carrier) (v : Z.carrier) ↦ u ⊗ₜ[ℂ] v) (mul_one q).symm
          (one_mul b).symm).trans (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
      refine (h _ _).trans (Eq.trans ?_ (congrArg (capAct g) (h p c)).symm)
      exact (congrArg₂ (· * ·) (capAct_inPants g p) (capAct_inCap g c)).symm.trans
        (map_mul (capAct g) _ _).symm)
  let U := invariantsModulo A B (momentIdeal A B)
  let uv : U →ₐ[ℂ] (pantsCap Z).carrier := U.val
  have hU : ∀ z : (pantsCap Z).carrier,
      (z : pants.carrier ⊗[ℂ] Z.carrier) ∈ U ↔ ∀ g, capAct g z - z ∈ capIdeal Z := fun z ↦ by
    refine ⟨fun h g ↦ ?_, fun h k g ↦ ?_⟩
    · exact (congrArg (· - (z : pants.carrier ⊗[ℂ] Z.carrier)) (hd g z)) ▸
        (SetLike.ext_iff.1 hI _).1 (h () g)
    · cases k
      exact (SetLike.ext_iff.1 hI _).2
        ((congrArg (· - (z : pants.carrier ⊗[ℂ] Z.carrier)) (hd g z)).symm ▸ h g)
  have hUv : ∀ (z : U) g, capAct g (uv z) - uv z ∈ capIdeal Z := fun z ↦ (hU (uv z)).1 z.2
  let ρ : U →ₐ[ℂ] (T.reindex e).split.carrier :=
    σ.symm.toAlgHom.comp ((sliceMap ε).comp uv)
  have hρ : ∀ z : U, ρ z = 0 ↔ uv z ∈ capIdeal Z := fun z ↦
    (map_eq_zero_iff σ.symm σ.symm.injective).trans
      (mem_pairIdeal_iff_sliceMap_eq_zero hZ (hUv z)).symm
  have hsub : ∀ {z s : (pantsCap Z).carrier}, z - s ∈ capIdeal Z → s ∈ S →
      ∀ g, capAct g z - z ∈ capIdeal Z := by
    intro z s hzs hs g
    have hI' : capAct g (z - s) ∈ capIdeal Z := by
      refine (show capIdeal Z ≤ (capIdeal Z).comap (capAct g) from Ideal.span_le.2 ?_) hzs
      rintro _ ⟨⟨⟨⟩, ξ⟩, rfl⟩
      obtain ⟨d, hd, hdc⟩ := exists_pairAction (pantsCap Z)
        (i := fun _ : Unit ↦ .inl 2) (j := fun _ ↦ .inr ())
        (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp at h ⊢) ()
      refine Set.mem_preimage.2 (Ideal.subset_span ⟨((), PointDerivation.adjoint g ξ), ?_⟩)
      dsimp only
      rw [capAct, ← hd, ← hdc, ← hdc, d.act_comoment_adjoint]
    have h := sub_mem hI' hzs
    rw [map_sub, show capAct g s = s from mem_pairInvariants.1 hs () g] at h
    convert h using 1
    ring
  -- a function that differs from an invariant one by the ideal descends with it
  have key : ∀ (v : (pantsCap Z).carrier) (r : S), v - r ∈ capIdeal Z →
      ∃ u : U, uv u = v ∧ ρ u = π r := fun v r h ↦
    ⟨⟨v, (hU v).2 (hsub h r.2)⟩, rfl, σ.symm_apply_eq.2 <|
      (sub_eq_zero.1 ((map_sub _ v r).symm.trans
        (sliceMap_eq_zero_of_mem_pairIdeal hZ h))).trans (hσ r).symm⟩
  have hlift : ∀ z : U, ∃ s : S, uv z - s ∈ capIdeal Z ∧ ρ z = π s :=
    fun z ↦ by
    obtain ⟨s, hs⟩ := sliceMap_invariants_surjective hZ (sliceMap ε (uv z))
    refine ⟨s, (mem_pairIdeal_iff_sliceMap_eq_zero hZ fun g ↦ ?_).2 ?_,
      σ.symm_apply_eq.2 ((hσ s).trans hs).symm⟩
    · rw [map_sub, show capAct g (s : (pantsCap Z).carrier) = s from
        mem_pairInvariants.1 s.2 () g, sub_sub_sub_cancel_right]
      exact hUv z g
    · exact (map_sub _ _ _).trans (sub_eq_zero.2 hs.symm)
  refine Supplements.isGluingAlong_iff.2 ⟨ρ, fun w ↦ ?_,
    fun z ↦ (hρ z).trans (SetLike.ext_iff.1 hI _).symm, fun z w ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := sliceMap_invariants_surjective hZ (σ w)
    obtain ⟨u, -, hu⟩ := key s.1 s (by simp)
    exact ⟨u, hu.trans (σ.injective ((hσ s).trans hs))⟩
  · obtain ⟨s, hs, hs'⟩ := hlift z
    obtain ⟨t, ht, ht'⟩ := hlift w
    obtain ⟨r, hr, hr'⟩ := hπ.bracket s t
    obtain ⟨u, hu, hu'⟩ := key ((pantsCap Z).poisson.bracket (uv z) (uv w)) r <| by
      have h1 := bracket_mem_capIdeal hs (hUv w)
      have h2 := bracket_mem_capIdeal ht (fun g ↦ by
        rw [show capAct g (s : (pantsCap Z).carrier) = s from mem_pairInvariants.1 s.2 () g,
          sub_self]
        exact zero_mem _)
      rw [(pantsCap Z).poisson.bracket_swap] at h2
      rw [map_sub, LinearMap.sub_apply] at h1
      rw [hr]
      convert add_mem h1 (neg_mem_iff.1 h2) using 1
      simp only [map_sub]
      abel
    exact ⟨u, hu, hu'.trans (by rw [hr', hs', ht']; rfl)⟩
  · rintro ⟨a, ha⟩ g z
    obtain ⟨s, hs, hs'⟩ := hlift z
    fin_cases a
    · obtain ⟨r, hr, hr'⟩ := hπ.act (.inl ()) g s
      obtain ⟨u, hu, hu'⟩ := key (((pantsCap Z).action (.inl 0)).act g (uv z)) r <| by
        rw [hr, Sum.elim_inl, ← map_sub]
        exact act_mem_capIdeal (by decide) g hs
      refine ⟨u, hu.trans (DFunLike.congr_fun (prod_act_inl 0 g) _), ?_⟩
      change ρ u = (T.action (e (.inl ⟨0, ha⟩))).act g (ρ z)
      rw [he₀, hu', hr', hs']
    · obtain ⟨r, hr, hr'⟩ := hπ.act (.inr ()) g s
      obtain ⟨u, hu, hu'⟩ := key (((pantsCap Z).action (.inl 1)).act g (uv z)) r <| by
        rw [hr, Sum.elim_inr, ← map_sub]
        exact act_mem_capIdeal (by decide) g hs
      refine ⟨u, hu.trans (DFunLike.congr_fun (prod_act_inl 1 g) _), ?_⟩
      change ρ u = (T.action (e (.inl ⟨1, ha⟩))).act g (ρ z)
      rw [he₁, hu', hr', hs']
    · exact absurd rfl ha
  · rintro ⟨⟨⟩, hb⟩
    exact absurd rfl hb
  · rintro ⟨a, ha⟩ ξ
    fin_cases a
    · obtain ⟨r, hr, hr'⟩ := hπ.comoment (.inl ()) ξ
      obtain ⟨u, hu, hu'⟩ := key _ r (sub_self (r : (pantsCap Z).carrier) ▸ zero_mem _)
      refine ⟨u, hu.trans (hr.trans (prod_comoment_inl 0 ξ)), ?_⟩
      change ρ u = (T.action (e (.inl ⟨0, ha⟩))).comoment ξ
      rw [he₀, hu', hr']
    · obtain ⟨r, hr, hr'⟩ := hπ.comoment (.inr ()) ξ
      obtain ⟨u, hu, hu'⟩ := key _ r (sub_self (r : (pantsCap Z).carrier) ▸ zero_mem _)
      refine ⟨u, hu.trans (hr.trans (prod_comoment_inl 1 ξ)), ?_⟩
      change ρ u = (T.action (e (.inl ⟨1, ha⟩))).comoment ξ
      rw [he₁, hu', hr']
    · exact absurd rfl ha
  · rintro ⟨⟨⟩, hb⟩
    exact absurd rfl hb

end GarsideBaxter.MooreTachikawa.SlTwo

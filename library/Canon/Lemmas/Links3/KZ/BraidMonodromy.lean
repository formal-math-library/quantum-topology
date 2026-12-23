import Canon.Lemmas.Agreement.Braid.HalfTwistExistence
import Canon.Lemmas.ConfigurationSpace.Monodromy
import Canon.Lemmas.Links3.KZ.BraidTransport
import Canon.Lemmas.StrandChord.Horizontal
import Canon.Published3.KZ.BraidWord

/-!
# The monodromy representation of the braid group on chord diagrams

The transport of the Knizhnik–Zamolodchikov form with chord diagrams as coefficients depends only on
the homotopy class of a path of configurations. The half turns of neighbouring points satisfy the
braid relations as loops of unordered configurations, so the values of the braid generators satisfy
them too.

## Main definitions and results

* `Published3.BraidIntegral.pathIntegral γ`: the transport along a path `γ` of configurations.
* `Published3.BraidIntegral.pathIntegral_turnPath`: along a half turn it is the Kontsevich integral.
* `Published3.BraidIntegral.exists_hom_generatorMonodromy`: the monodromy representation.
-/

namespace Published3.BraidIntegral

open StrandChord KZ MulOpposite UnorderedConfigurationSpace
open scoped ContDiff

variable {n : ℕ}

/-- The degrees of the opposite of the algebra of chord diagrams. -/
noncomputable def opDegree (n d : ℕ) : Submodule ℂ (ChordAlgebra ℂ (Fin n))ᵐᵒᵖ :=
  (ChordAlgebra.degreePart ℂ (Fin n) d).comap (opLinearEquiv ℂ).symm.toLinearMap

/-- Degrees add up in products. -/
instance (n : ℕ) : SetLike.GradedMonoid (opDegree n) where
  one_mem := SetLike.GradedOne.one_mem (A := ChordAlgebra.degreePart ℂ (Fin n))
  mul_mem i j a b ha hb := by
    rw [add_comm i j]
    exact SetLike.mul_mem_graded (A := ChordAlgebra.degreePart ℂ (Fin n)) hb ha

/-- The transport of the Knizhnik–Zamolodchikov form along a path of configurations, a series of
chord diagrams with the later chords on the left. -/
noncomputable def pathIntegral {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    CompletedChordAlgebra ℂ (Fin n) :=
  ⟨PowerSeries.mk fun d => unop (PowerSeries.coeff d (pathTransport (opChord n) γ)), fun d => by
    rw [PowerSeries.coeff_mk]
    refine coeff_pathTransport_mem (opChord n) (opDegree n) (fun i j => ?_) γ d
    rw [opChord]
    split_ifs
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨_, Diagram.degree_chord _ _, rfl⟩⟩

/-- The integral along a path followed by a path is the product, the later one on the left. -/
theorem pathIntegral_trans {x y z : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (δ : Path y z) : pathIntegral (γ.trans δ) = pathIntegral δ * pathIntegral γ := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [GradedCompletion.component_apply, pathIntegral, PowerSeries.coeff_mk,
    pathTransport_trans (isAlgFlat_opChord n), PowerSeries.coeff_mul, Finset.unop_sum, unop_mul,
    Prod.fst_swap, Prod.snd_swap]

/-- Homotopic paths have the same integral. -/
theorem pathIntegral_congr {x y : TopCat.configurationSpace (Fin n) ℂ} {γ δ : Path x y}
    (h : γ.Homotopic δ) : pathIntegral γ = pathIntegral δ := by
  simp only [pathIntegral, pathTransport_congr (isAlgFlat_opChord n) h]

/-- The series along a path with its points renumbered. -/
theorem algSeries_comp {A : Type*} [Ring A] [Algebra ℂ A] (T : Fin n × Fin n → A)
    (g : Equiv.Perm (Fin n)) (c : ℝ → Fin n → ℂ) (t : ℝ) :
    FlatTransport.algSeries pairForm T (fun s => c s ∘ g) 0 t =
      FlatTransport.algSeries pairForm (fun p => T (g.symm p.1, g.symm p.2)) c 0 t := by
  have hd s : deriv (fun s => c s ∘ g) s = deriv c s ∘ g :=
    congrArg (fun L : ℝ →L[ℝ] Fin n → ℂ => L 1)
      ((LinearEquiv.funCongrLeft ℝ ℂ g).toContinuousLinearEquiv.comp_fderiv (f := c) (x := s))
  have hw (k : ℕ) (w : Fin k → Fin n × Fin n) (t : ℝ) :
      FlatTransport.wordInt pairForm (fun s => c s ∘ g) 0 k w t =
        FlatTransport.wordInt pairForm c 0 k (fun i => g.prodCongr g (w i)) t := by
    induction k generalizing t with
    | zero => simp
    | succ k ih =>
      rw [FlatTransport.wordInt_succ, FlatTransport.wordInt_succ]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [ih, hd, pairForm_apply]
      rfl
  refine PowerSeries.ext fun k => ?_
  simp only [FlatTransport.algSeries, PowerSeries.coeff_mk, hw]
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => g.prodCongr g) _ _ fun w =>
    congrArg₂ (· • ·) rfl (by simp [FlatTransport.wordProd])

/-- The product of the series of the sides of a polygon with its points renumbered. -/
theorem algPolyProd_comp {A : Type*} [Ring A] [Algebra ℂ A] (T : Fin n × Fin n → A)
    (g : Equiv.Perm (Fin n)) (z : ℕ → Fin n → ℂ) (m : ℕ) :
    FlatTransport.algPolyProd pairForm T (fun i => z i ∘ g) m =
      FlatTransport.algPolyProd pairForm (fun p => T (g.symm p.1, g.symm p.2)) z m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [FlatTransport.algPolyProd, FlatTransport.algPolyProd, ih, ← algSeries_comp]
    refine congrArg (fun c => _ * FlatTransport.algSeries pairForm T c 0 1) (funext fun t => ?_)
    ext i
    simp [AffineMap.lineMap_apply]

/-- The integral along a path with its points renumbered. -/
theorem pathIntegral_map_permute (g : Equiv.Perm (Fin n))
    {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    pathIntegral (γ.map (continuous_permute g)) =
      CompletedChordAlgebra.permute ℂ g.symm (pathIntegral γ) := by
  let φ : (ChordAlgebra ℂ (Fin n))ᵐᵒᵖ →ₐ[ℂ] (ChordAlgebra ℂ (Fin n))ᵐᵒᵖ :=
    AlgHom.op (ChordAlgebra.pull ℂ fun a => some (g a))
  have hT : (fun p : Fin n × Fin n => opChord n (g.symm p.1) (g.symm p.2)) =
      φ ∘ fun p => opChord n p.1 p.2 := funext fun p => by
    simp only [opChord, EmbeddingLike.apply_eq_iff_eq, Function.comp_apply]
    split_ifs with h
    · exact (map_zero φ).symm
    · exact congrArg op (ChordAlgebra.pull_symm_of_chord ℂ g.symm h).symm
  have hX := isOpen_distinctTuples n
  obtain ⟨N, hN⟩ := FlatTransport.exists_isFine hX (continuous_pathPoints γ).continuousOn
    (mapsTo_pathPoints γ _)
  have hN' : FlatTransport.IsFine (distinctTuples n) (fun t => pathPoints γ t ∘ g) N := by
    refine ⟨hN.1, fun i hi => ?_⟩
    obtain ⟨U, ho, hc, hU, hm⟩ := hN.2 i hi
    let L := (LinearEquiv.funCongrLeft ℝ ℂ g.symm).toContinuousLinearEquiv
    refine ⟨L ⁻¹' U, ho.preimage L.continuous, hc.linear_preimage L.toLinearMap, fun z hz => ?_,
      fun t ht => ?_⟩
    · exact fun a b h => g.injective (hU hz ((congrArg z (g.symm_apply_apply a)).trans
        (h.trans (congrArg z (g.symm_apply_apply b)).symm)))
    · rw [Set.mem_preimage, show L (pathPoints γ t ∘ g) = pathPoints γ t from
        funext fun a => congrArg (pathPoints γ t) (g.apply_symm_apply a)]
      exact hm ht
  have key : pathTransport (opChord n) (γ.map (continuous_permute g)) =
      PowerSeries.map φ.toRingHom (pathTransport (opChord n) γ) := by
    refine ((isAlgFlat_opChord n).algTransport_eq_algPolyProd hX hN').trans
      ((algPolyProd_comp _ g _ N).trans ?_)
    rw [hT]
    exact (((isAlgFlat_opChord n).map φ).algTransport_eq_algPolyProd hX hN).symm.trans
      (FlatTransport.map_algTransport φ _ _ _).symm
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedChordAlgebra.permute, CompletedChordAlgebra.component_pull]
  simp only [GradedCompletion.component_apply, pathIntegral, PowerSeries.coeff_mk, key,
    PowerSeries.coeff_map]
  rfl

/-- Iterated integrals depend only on the values inside the interval. -/
theorem iteratedIntegral_congr {k : ℕ} {f g : Fin k → ℝ → ℂ} {a t : ℝ} (hat : a ≤ t)
    (h : ∀ i, ∀ s ∈ Set.Ioo a t, f i s = g i s) :
    iteratedIntegral k f a t = iteratedIntegral k g a t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    refine intervalIntegral.integral_congr_Ioo_of_le hat fun s hs => ?_
    simp only [h _ s hs,
      ih (f := Fin.init f) hs.1.le fun i r hr => h i.castSucc r ⟨hr.1, hr.2.trans hs.2⟩]
    rfl

/-- The half turn of two neighbours among the points `1, …, n`, as a path of configurations. -/
noncomputable def turnPath (i : Fin (n - 1)) : Path (Braid.orderedBase n)
    (permute (Braid.BraidGroup.adjSwap n i) (Braid.orderedBase n)) where
  toFun t := ⟨Braid.halfTwistPoints i t, Braid.halfTwistPoints_injective i t⟩
  continuous_toFun := continuous_tuple fun k => Braid.continuous_halfTwistPoints i k
  source' := Subtype.ext (funext fun k => by
    simp only [Braid.halfTwistPoints, Braid.orderedBase, Set.Icc.coe_zero, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, mul_one, Braid.slot]
    split_ifs with h h'
    · rw [h]; ring
    · rw [h']; push_cast; ring
    · rfl)
  target' := Subtype.ext (funext fun k => by
    simp only [permute, Function.comp_apply, Braid.halfTwistPoints, Braid.orderedBase,
      Braid.BraidGroup.adjSwap, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
      Complex.exp_pi_mul_I, Braid.slot, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> first | omega | (push_cast [*]; ring))

/-- The integral along the half turn is the Kontsevich integral of the generator. -/
theorem pathIntegral_turnPath (i : Fin (n - 1)) :
    pathIntegral (turnPath i) = braidIntegral (halfTurn i) := by
  have he : Set.EqOn (pathPoints (turnPath i)) (fun t => halfTurn i t + 1) (Set.Icc 0 1) := by
    refine fun t ht => funext fun k => ?_
    rw [pathPoints, Path.extend_apply _ ht]
    change Braid.halfTwistPoints i t k = halfTurn i t k + 1
    rw [Braid.halfTwistPoints, halfTurn, mul_right_comm, Braid.slot, Braid.slot]
    split_ifs <;> ring
  have hs : ContDiff ℝ ∞ fun t => halfTurn i t + 1 := by
    refine contDiff_pi.2 fun k => ?_
    simp only [Pi.add_apply, halfTurn]
    have h : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (Real.pi * Complex.I * t) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    split_ifs <;> fun_prop
  have hp : IsPiecewiseSmooth (pathPoints (turnPath i)) 0 1 := by
    refine ⟨1, ![0, 1], Fin.monotone_iff_le_succ.2 fun j => ?_, rfl, rfl, fun j => ?_⟩
    · simp [Subsingleton.elim j 0]
    · obtain rfl := Subsingleton.elim j 0
      exact hs.contDiffOn.congr he
  refine GradedCompletion.ext fun d => ?_
  simp only [GradedCompletion.component_apply, pathIntegral, braidIntegral, PowerSeries.coeff_mk,
    unop_coeff_pathTransport _ hp]
  refine Finset.sum_congr rfl fun P _ => congrArg₂ (· • ·)
    (iteratedIntegral_congr zero_le_one fun j s hs => ?_) ?_
  · have hd : deriv (pathPoints (turnPath i)) s = deriv (halfTurn i) s :=
      (Filter.EventuallyEq.deriv_eq (he.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))).trans
        (deriv_add_const 1)
    simp [pullbackCoeff, hd, he ⟨hs.1.le, hs.2.le⟩]
  · rw [pairingDiagram, map_list_prod, List.map_reverse, List.map_ofFn]
    rfl

/-- The integral along a path is invertible. -/
theorem isUnit_pathIntegral {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    IsUnit (pathIntegral γ) := by
  refine GradedCompletion.isUnit_of_component_zero_eq_one _ ?_
  rw [GradedCompletion.component_apply, pathIntegral, PowerSeries.coeff_mk,
    coeff_zero_pathTransport, unop_one]

/-- An element of the group of strands is the value of a class of loops of unordered configurations:
it is the permutation of a path that lifts such a loop, on top of the integral along this path. The
value of a product is the product of the values in the opposite order (`IsValue.mul`). -/
def IsValue (v : StrandGroup ℂ (Fin n)) (c : Braid.ConfigBraidGroup n) : Prop :=
  ∃ (g : Equiv.Perm (Fin n)) (γ : Path (Braid.orderedBase n) (permute g (Braid.orderedBase n))),
    c = op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((γ.map continuous_mk).cast rfl (mk_permute g _).symm))) ∧
    v = SemidirectProduct.inr g * SemidirectProduct.inl (isUnit_pathIntegral γ).unit

/-- The value of a generator is that of its half turn. -/
theorem isValue_generatorMonodromy (i : Fin (n - 1)) :
    IsValue (generatorMonodromy i) (Braid.halfTwistClass i) :=
  ⟨_, turnPath i, rfl, congrArg (fun u => SemidirectProduct.inr _ * SemidirectProduct.inl u)
    (Units.ext (pathIntegral_turnPath i).symm)⟩

/-- The product of two values is the value of the product of the loops, the right one run first. -/
theorem IsValue.mul {v w : StrandGroup ℂ (Fin n)} {c d : Braid.ConfigBraidGroup n}
    (hv : IsValue v c) (hw : IsValue w d) : IsValue (v * w) (d * c) := by
  obtain ⟨g, γ, rfl, rfl⟩ := hv
  obtain ⟨h, δ, rfl, rfl⟩ := hw
  have hp : permute (g * h) (Braid.orderedBase n) = permute h (permute g (Braid.orderedBase n)) :=
    rfl
  refine ⟨g * h, (δ.trans (γ.map (continuous_permute h))).cast rfl hp, ?_, ?_⟩
  · refine congrArg (fun p => op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
      (Path.ext (funext fun t => (Path.trans_apply _ _ t).trans
        (.trans ?_ (congrArg mk (Path.trans_apply δ (γ.map (continuous_permute h)) t)).symm)))
    split_ifs
    · rfl
    · exact (mk_permute h _).symm
  · have hu : (isUnit_pathIntegral ((δ.trans (γ.map (continuous_permute h))).cast rfl hp)).unit =
        permAut ℂ (Fin n) h⁻¹ (isUnit_pathIntegral γ).unit * (isUnit_pathIntegral δ).unit :=
      Units.ext ((pathIntegral_trans _ _).trans
        (congrArg (· * _) (pathIntegral_map_permute h γ)))
    rw [hu, map_mul, map_mul, SemidirectProduct.inl_aut]
    simp [mul_assoc]

/-- A class of loops has one value. -/
theorem IsValue.unique {v w : StrandGroup ℂ (Fin n)} {c : Braid.ConfigBraidGroup n}
    (hv : IsValue v c) (hw : IsValue w c) : v = w := by
  obtain ⟨g, γ, rfl, rfl⟩ := hv
  obtain ⟨h, δ, hc, rfl⟩ := hw
  obtain ⟨φ, hφ, -⟩ := exists_monodromy_hom (Braid.orderedBase n)
  have h1 := hφ ((γ.map continuous_mk).cast rfl (mk_permute g _).symm) γ.toContinuousMap γ.source
    fun _ => rfl
  have h2 := hφ ((δ.map continuous_mk).cast rfl (mk_permute h _).symm) δ.toContinuousMap δ.source
    fun _ => rfl
  obtain rfl : g = h := permute_left_injective (Braid.orderedBase n) (γ.target.symm.trans (h1.trans
    ((congrArg (fun c => permute (φ c) _) (op_injective hc)).trans (h2.symm.trans δ.target))))
  have hp : γ.Homotopic δ :=
    (isCoveringMap_mk.homotopicRel_iff_comp ⟨0, .inl rfl, γ.source.trans δ.source.symm⟩).2
      (Path.Homotopic.Quotient.exact (op_injective hc))
  exact congrArg (fun u => SemidirectProduct.inr g * SemidirectProduct.inl u)
    (Units.ext (pathIntegral_congr hp))

/-- **The values of the braid generators satisfy the braid relations**: they are the values of a
homomorphism from the braid group, the monodromy representation. -/
theorem exists_hom_generatorMonodromy (n : ℕ) :
    ∃ ρ : Braid.BraidGroup n →* StrandGroup ℂ (Fin n),
      ∀ i, ρ (Braid.BraidGroup.σ i) = generatorMonodromy i := by
  obtain ⟨Φ, hΦ⟩ := RefAgreement.Braid.exists_mulEquiv_halfTwistClass n
  refine ⟨Braid.BraidGroup.lift generatorMonodromy (fun i j h => ?_) fun i j h => ?_,
    Braid.BraidGroup.lift_σ _ _ _⟩
  · refine ((isValue_generatorMonodromy i).mul (isValue_generatorMonodromy j)).unique ?_
    rw [← hΦ, ← hΦ, ← map_mul, ← Braid.BraidGroup.σ_comm h, map_mul, hΦ, hΦ]
    exact (isValue_generatorMonodromy j).mul (isValue_generatorMonodromy i)
  · refine (((isValue_generatorMonodromy i).mul (isValue_generatorMonodromy j)).mul
      (isValue_generatorMonodromy i)).unique ?_
    rw [← mul_assoc, ← hΦ, ← hΦ, ← map_mul, ← map_mul, Braid.BraidGroup.σ_braid h, map_mul,
      map_mul, hΦ, hΦ, mul_assoc (Braid.halfTwistClass j)]
    exact ((isValue_generatorMonodromy j).mul (isValue_generatorMonodromy i)).mul
      (isValue_generatorMonodromy j)

end Published3.BraidIntegral

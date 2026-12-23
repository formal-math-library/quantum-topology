/-
The eigenvalue of a turn of a point of a standard sphere in the vacua of a level.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TurnEigenvalue
import Canon.Lemmas.FurtherProofs.LevelVacua.Factorisation.SewingElements
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.SectionImage
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Evaluation
import Canon.Lemmas.FurtherProofs.LevelVacua.VacuaFunctor

/-!
# The eigenvalue of a turn of a point

A family of diffeomorphisms of a surface which fixes the marked points and turns the coordinates
there uniformly multiplies a covariantly constant section by the exponential of minus the angles
times the energies.  So a diffeomorphism which makes whole turns about the points acts by the
exponential of the angles times the conformal weights of the labels.  On the standard sphere `k`
turns of a small cap about a point, with the integer `s`, are `exp (2 π i k Δ) exp (-π i c s / 4)`,
`Δ` being the conformal weight of the label.

## Main results

* `LevelVacua.IsHorizontal.apply_single_one`: horizontal families along turns and dilations.
* `LevelVacua.ext_energyVectors`: tensors of vectors of definite energy determine forms.
* `LevelVacua.IsVacuaIdentification.map_of_isTurning`: the eigenvalue of whole turns.
* `LevelVacua.IsVacuaIdentification.map_pointTurnHom`: the eigenvalue for a cap of the sphere.
-/

open Set Filter Function Topology HahnSeries BordismB BordismB.MarkedSurface CFT
open FarTopology.ConformalBlocks LieAlgebra.AffineLaurent
open scoped Manifold ContDiff TensorProduct

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LevelVacua

variable {D : LevelData}

section Path

variable {S : MarkedSurface} {m : ℕ} {l : S.points → D.Label}

/-- The operator of the field `z s d/ds` is `-z L 0`. -/
theorem fieldOperator_single_one (w : D.Label) (z : ℂ) :
    fieldOperator D w (single 1 z) = -(z • sugawaraOperator D w 0) := by
  have h : single (-1 : ℤ) (1 : ℂ) * single 1 z = z • single 0 (1 : ℂ) := by
    rw [single_mul_single]
    ext k
    by_cases hk : k = 0 <;> simp [coeff_single_of_ne, hk]
  rw [fieldOperator, h, map_smul, LaurentSeries.seriesOperator_single]

/-- The connection operator of the series `a s` on a tensor of eigenvectors of `L 0`. -/
theorem connectionOperator_single_one_tprod (a : PointIndex S m → ℂ)
    (σ : PointIndex S m → LaurentSeries ℂ) (hσ : ∀ i, ∀ k < 0, (σ i).coeff k = 0)
    {u : ∀ i, D.module (pointWeight D l i)} {δ : PointIndex S m → ℂ}
    (hu : ∀ i, sugawaraOperator D (pointWeight D l i) 0 (u i) = δ i • u i) :
    connectionOperator D l (fun i => single 1 (a i)) σ (PiTensorProduct.tprod ℂ u) =
      (-∑ i, a i * δ i) • PiTensorProduct.tprod ℂ u := by
  let := Classical.decEq (PointIndex S m)
  have hres : ∀ i, (σ i * single 1 (a i)).coeff (-1) = 0 := fun i => by
    rw [show (-1 : ℤ) = -2 + 1 by norm_num, coeff_mul_single_add, hσ i _ (by norm_num), zero_mul]
  rw [connectionOperator, LinearMap.add_apply, motionOperator, LinearMap.sum_apply,
    ← Finset.sum_neg_distrib, Finset.sum_smul]
  simp only [hres, Finset.sum_const_zero, mul_zero, zero_smul, LinearMap.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiTensorProduct.map_tprod]
  have e : (fun j => (Function.update (fun _ => LinearMap.id) i (fieldOperator D
      (pointWeight D l i) (single 1 (a i))) :
        ∀ j, Module.End ℂ (D.module (pointWeight D l j))) j (u j)) =
      Function.update u i ((-(a i * δ i)) • u i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [fieldOperator_single_one, hu, smul_smul]
    · simp [hj]
  refine (congrArg (PiTensorProduct.tprod ℂ) e).trans ?_
  rw [MultilinearMap.map_update_smul, Function.update_eq_self]

/-- **A horizontal family along a path with the series `a s`** multiplies the value on a tensor
of eigenvectors of `L 0` by the exponential of minus the sum of the products of rates and
eigenvalues. -/
theorem IsHorizontal.apply_single_one {c : ℝ → PointedCurve S m} (a : PointIndex S m → ℂ)
    (hV : ∀ t, ∃ V, PointedCurve.IsMotion c t V fun i => single 1 (a i))
    {Φ : ℝ → Module.Dual ℂ (StateSpace D l m)} (h : IsHorizontal D c l Φ)
    {u : ∀ i, D.module (pointWeight D l i)} {δ : PointIndex S m → ℂ}
    (hu : ∀ i, sugawaraOperator D (pointWeight D l i) 0 (u i) = δ i • u i) (t : ℝ) :
    Φ t (PiTensorProduct.tprod ℂ u) =
      Complex.exp (-(∑ i, a i * δ i) * t) * Φ 0 (PiTensorProduct.tprod ℂ u) := by
  set k : ℂ := -∑ i, a i * δ i
  set T := PiTensorProduct.tprod ℂ u
  have hd : ∀ τ, HasDerivAt (fun r : ℝ => Complex.exp (-k * r) * Φ r T) 0 τ := fun τ => by
    obtain ⟨σ, hσ⟩ := exists_isNormalisedConnectionAt (c τ)
    obtain ⟨V, hV⟩ := hV τ
    have h' := h τ V _ σ hV hσ T
    have hneg : ∀ i, ∀ n < 0, (σ i).coeff n = 0 := fun i => by
      obtain ⟨-, η, e, -, h₂, -⟩ := hσ i
      exact h₂
    rw [connectionOperator_single_one_tprod a σ hneg hu, map_smul, smul_eq_mul] at h'
    have he : HasDerivAt (fun r : ℝ => Complex.exp (-k * r)) (Complex.exp (-k * τ) * -k) τ := by
      have h1 : HasDerivAt (fun r : ℝ => -k * (r : ℂ)) (-k) τ := by
        simpa using (((hasDerivAt_id τ).ofReal_comp).const_mul (-k))
      exact h1.cexp
    exact (he.mul h').congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ =>
      (hd τ).deriv) t 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Complex.exp_add]
  simp

end Path

section Energy

variable (D) in
/-- **The vectors of definite energy span** the module of a weight. -/
theorem span_energyVectors (w : D.Label) :
    ⊤ ≤ Submodule.span ℂ {u : D.module w |
      ∃ d : ℕ, sugawaraOperator D w 0 u = ((D.conformalWeight w : ℂ) + d) • u} := by
  obtain ⟨G, -, h0, -⟩ := D.exists_pairing w
  rw [← G.iSup_level]
  refine iSup_le fun d => ?_
  rcases lt_or_ge d 0 with hd | hd
  · rw [G.level_neg d hd]
    exact bot_le
  · lift d to ℕ using hd
    refine fun u hu => Submodule.subset_span ⟨d, ?_⟩
    have h := sugawaraOperator_zero_proj h0 d u
    rwa [G.proj_of_mem hu, Int.cast_natCast] at h

/-- **Forms which agree on tensors of vectors of definite energy are equal.** -/
theorem ext_energyVectors {ι : Type*} [Finite ι] {w : ι → D.Label}
    {f g : Module.Dual ℂ (⨂[ℂ] i, D.module (w i))}
    (h : ∀ (u : ∀ i, D.module (w i)) (d : ι → ℕ),
      (∀ i, sugawaraOperator D (w i) 0 (u i) = ((D.conformalWeight (w i) : ℂ) + d i) • u i) →
        f (PiTensorProduct.tprod ℂ u) = g (PiTensorProduct.tprod ℂ u)) :
    f = g := by
  refine PiTensorProduct.ext (Module.Basis.ext_multilinear
    (fun i => Module.Basis.ofSpan (span_energyVectors D (w i))) fun v => ?_)
  choose d hd using fun i => Module.Basis.ofSpan_subset (span_energyVectors D (w i))
    (Set.mem_range_self (v i))
  exact h _ d hd

end Energy

/-- A diffeomorphism which fixes the marked points moves no factor. -/
theorem pushForm_of_indexEquiv_eq {S : MarkedSurface} {m : ℕ} {φ : Morphism.MarkedDiffeo S S}
    (hφ : ∀ i, indexEquiv φ m i = i) {l : S.points → D.Label}
    (hl : ∀ p : S.points, l ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (Φ : Module.Dual ℂ (StateSpace D l m)) : pushForm D φ l l hl Φ = Φ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  refine (congrArg Φ (pullTensor_tprod hl u)).trans (congrArg Φ (congrArg _ (funext fun i => ?_)))
  have h : ∀ i' (_ : i' = i) (h : pointWeight D l i' = pointWeight D l i),
      moduleCast D h (u i') = u i := by
    rintro _ rfl h
    rfl
  exact h _ (hφ i) _

/-- On a surface without first cohomology the scalar of a morphism is the anomaly of its
integer. -/
theorem isMorphismFactor_of_subsingleton {X Y : Labeled D.Label} (f : X ⟶ Y)
    [Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      Y.toMarkedSurface.surface.carrier ℤ 1)]
    {m : ℕ} (c' : PointedCurve Y.toMarkedSurface m) :
    letI := c'.complexStructure.chartedSpace
    IsMorphismFactor f (frameFactor D.centralCharge 0 f.toMorphism.weight) := by
  let := c'.complexStructure.chartedSpace
  obtain ⟨Λ, hΛ⟩ := exists_isFrameExponent c'.complexStructure f.toMorphism.isotopyClass
  have he : Y.toMarkedSurface.lagrangian =
      Morphism.push f.toMorphism.isotopyClass X.toMarkedSurface.lagrangian :=
    Submodule.ext fun a => by simp [Subsingleton.elim a 0]
  exact ⟨0, by rw [he]; exact hΛ.exists_zero, rfl⟩

section Turns

variable {S : MarkedSurface} {m : ℕ} {c : PointedCurve S m}
  {φ : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} {k : PointIndex S m → ℤ}
  (h : PointedCurve.IsTurning c φ fun i => 2 * Real.pi * k i) {f : Morphism.MarkedDiffeo S S}
  (h1 : φ 1 = f.1)

include h h1

/-- The end of a family of turns moves no point. -/
theorem indexEquiv_eq_of_isTurning (i : PointIndex S m) : indexEquiv f m i = i := by
  rcases i with p | i
  · refine congrArg Sum.inl (Subtype.ext ?_)
    have hp : c.point (.inl p) = p := c.point_inl p
    exact (congrArg f.1 hp.symm).trans ((h1 ▸ h.apply_point 1 (.inl p)).trans hp)
  · rfl

/-- **Whole turns about the points multiply a section** by the exponential of minus the angles times
the conformal weights. -/
theorem apply_image_of_isTurning (h0 : ∀ x, φ 0 x = x) {L : S.points → D.Label}
    (Φ : flatSections D L) :
    Φ.1 m (c.image f) = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
      ∑ i, k i * D.conformalWeight (pointWeight D L i))) • Φ.1 m c := by
  have himg := c.isImage_image f
  have hidx := indexEquiv_eq_of_isTurning h h1
  have e1 : Φ.1 m (c.image f) = Φ.1 m (h.curve 1) := by
    refine (flatSection_eq_of_isExtension_refl Φ (h.isExtension_curve ?_ fun i => ?_)).symm
    · rw [h1]
      exact himg.1
    have hp : f.1 (c.point i) = c.point i := h1 ▸ h.apply_point 1 i
    refine ⟨by rw [← hp, ← himg.point_eq, hidx], ?_⟩
    have ht : Tendsto f.1.symm (𝓝 (c.point i)) (𝓝 (c.point i)) := by
      have h' := f.1.symm.continuous.tendsto (c.point i)
      have hs : f.1.symm (c.point i) = c.point i := f.1.toEquiv.symm_apply_eq.2 hp.symm
      rwa [hs] at h'
    filter_upwards [ht.eventually (himg.coord_eventuallyEq i),
      ht.eventually (h1 ▸ h.coord_apply 1 i)] with y hy hy'
    rw [hidx] at hy
    replace hy : (c.image f).coord i y = c.coord i (f.1.symm y) :=
      (congrArg ((c.image f).coord i) (f.1.apply_symm_apply y).symm).trans hy
    replace hy' : c.coord i y =
        PointedCurve.turnFactor (2 * Real.pi * k i) 1 * c.coord i (f.1.symm y) :=
      (congrArg (c.coord i) (f.1.apply_symm_apply y).symm).trans hy'
    have hone : PointedCurve.turnFactor (2 * Real.pi * k i) 1 = 1 := by
      rw [PointedCurve.turnFactor, ← Complex.exp_int_mul_two_pi_mul_I (k i)]
      push_cast
      ring_nf
    rw [hy, hy', hone, one_mul]
  have e0 : Φ.1 m (h.curve 0) = Φ.1 m c := by
    refine flatSection_eq_of_isExtension_refl Φ (h.isExtension_curve ?_ fun i => ⟨rfl, .rfl⟩)
    exact fun y => (mdifferentiable_id y).congr_of_eventuallyEq (.of_forall h0)
  refine ext_energyVectors fun u d hu => ?_
  rw [e1, LinearMap.smul_apply, smul_eq_mul, (Φ.2.2.2 m _ h.isSmoothPath).apply_single_one
    (fun i => ((2 * Real.pi * k i : ℝ) : ℂ) * Complex.I) h.exists_isMotion hu 1, e0]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-∑ i, k i * d i, ?_⟩
  push_cast
  rw [Finset.mul_sum, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← neg_add,
    ← Finset.sum_add_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)

end Turns

/-- **The eigenvalue of whole turns**: `k i` turns about each point `i`, on a surface without first
cohomology, with the integer `s`, act by `exp (2 π i ∑ k Δ) exp (-π i c s / 4)`. -/
theorem IsVacuaIdentification.map_of_isTurning {V : BordismB.ModularFunctor D.Label}
    {e : SectionIdentification V} (hV : IsVacuaIdentification V e) {X : Labeled D.Label}
    [Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      X.toMarkedSurface.surface.carrier ℤ 1)] {m : ℕ} {c : PointedCurve X.toMarkedSurface m}
    {φ : ℝ → X.toMarkedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.toMarkedSurface.surface.carrier}
    {k : PointIndex X.toMarkedSurface m → ℤ}
    (h : PointedCurve.IsTurning c φ fun i => 2 * Real.pi * k i) (h0 : ∀ x, φ 0 x = x)
    {f : Morphism.MarkedDiffeo X.toMarkedSurface X.toMarkedSurface} (h1 : φ 1 = f.1) (g : X ⟶ X)
    (hg : Quot.mk _ f = g.toMorphism.isotopyClass) (x : V.obj X) :
    V.map g x = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i, k i * D.conformalWeight (pointWeight D X.label i)) *
      Complex.exp (-((Real.pi : ℂ) * Complex.I * D.centralCharge * g.toMorphism.weight) / 4)) •
        x := by
  refine (e _).injective ((bijective_vacuumValue D _ (c.image f)).1 (Subtype.ext ?_))
  show (e _ (V.map _ x)).1 m (c.image f) = (e _ (_ • x)).1 m (c.image f)
  have hΨ := (isPushforward_iff _).1 (hV.1 _ _ g x f hg m c (c.image f) _
    (c.isImage_image f) (isMorphismFactor_of_subsingleton _ (c.image f)))
  refine hΨ.trans ((pushForm_of_indexEquiv_eq (indexEquiv_eq_of_isTurning h h1) _ _).trans ?_)
  rw [map_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
    apply_image_of_isTurning h h1 h0, smul_smul]
  refine congrArg (fun r : ℂ => r • (e X x).1 m c) ?_
  rw [frameFactor, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- **The eigenvalue of a turn of a point**: `k` turns at a point with the label of conformal
weight `Δ`, with the integer `s`, act by `exp (2 π i k Δ) exp (-π i c s / 4)`. -/
theorem IsVacuaIdentification.map_pointTurnHom {V : BordismB.ModularFunctor D.Label}
    {e : SectionIdentification V} (hV : IsVacuaIdentification V e) {n : ℕ} [NeZero n]
    (l : Fin n → D.Label) (j : Fin n) (k s : ℤ) (x : V.obj (standardLabeled l)) :
    V.map (pointTurnHom l j k s) x =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k * D.conformalWeight (l j)) *
        Complex.exp (-((Real.pi : ℂ) * Complex.I * D.centralCharge * s) / 4)) • x := by
  let κ : PointIndex (standardSphere n) 0 → ℤ :=
    Sum.elim (fun p => if (standardNumbering n).symm p = j then k else 0) fun i => i.elim0
  have hκ : turnRate n j k = fun i => 2 * Real.pi * κ i := by
    funext i
    rcases i with p | i
    · by_cases hp : (standardNumbering n).symm p = j <;> simp [turnRate, κ, hp]
    · exact i.elim0
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (standardLabeled l).toMarkedSurface.surface.carrier ℤ 1) :=
    subsingleton_cohomology_standardSphere n
  have h := hV.map_of_isTurning (X := standardLabeled l) (hκ ▸ isTurning_pointCap n j k)
    (fun x => by rw [mul_zero]; exact pointCap_zero n j x) (f := pointTurn n j k)
    (by rw [mul_one]; rfl) (pointTurnHom l j k s) rfl x
  have hs : ∑ i, κ i * D.conformalWeight (pointWeight D (standardLabeled l).label i) =
      k * D.conformalWeight (l j) := by
    refine (Fintype.sum_eq_single (Sum.inl (standardNumbering n j)) ?_).trans ?_
    · rintro (p | i) hne
      · have hp : κ (Sum.inl p) = 0 := if_neg fun e =>
          hne (congrArg Sum.inl ((standardNumbering n).symm_apply_eq.1 e))
        exact mul_eq_zero_of_left (Int.cast_eq_zero.2 hp) _
      · exact i.elim0
    · have hw : (standardLabeled l).label (standardNumbering n j) = l j := standardLabeled_label l j
      have hk : κ (Sum.inl (standardNumbering n j)) = k := if_pos (Equiv.symm_apply_apply _ _)
      exact congrArg₂ (fun (a : ℤ) b => (a : ℝ) * D.conformalWeight b) hk hw
  refine h.trans (congrArg (fun r : ℝ => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * r) *
    Complex.exp (-((Real.pi : ℂ) * Complex.I * D.centralCharge * s) / 4)) • x) hs |>.trans ?_)
  push_cast
  rw [mul_assoc _ (k : ℂ)]

end LevelVacua

end

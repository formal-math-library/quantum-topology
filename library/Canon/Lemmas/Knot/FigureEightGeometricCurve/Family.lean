/-
Riley's representations over the surface of the figure-eight knot.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.Knot.FigureEightGeometricCurve.Charts
import Canon.Lemmas.Knot.FigureEightHolonomy

/-!
# The family of representations of the figure-eight knot

Over a finite point `(s, w)` with `s ≠ 0` the number `y = (3 - s² - s⁻² - w / s²) / 2` is a root of
Riley's polynomial, and the representation that it gives sends the meridian and the longitude to
triangular matrices with upper left entries `s` and `L (s, w)`.  At `(-1, ± i √3)` it is Riley's
discrete faithful one, up to sign and complex conjugation.

## Main results

* `Knot.FigureEightSurface.exists_transport`: the group of the knot and a peripheral pair, read in
  the two-generator presentation.
* `Knot.FigureEightSurface.exists_family`: the family near the complete structure, of a group
  that is not abelian.
-/

noncomputable section

open Set Topology Filter Matrix FigureEightPresentation
open scoped Manifold OnePoint MatrixGroups

namespace Knot.FigureEightSurface

open FigureEightHolonomy
open FigureEightPresentation.Faithful (hom matA matB coe_matA coe_matB)

/-- The two presentations of the group of the figure-eight knot are isomorphic. -/
def twoGeneratorEquiv : APolynomial.FigureEightArtin.ArtinGrp ≃* Grp :=
  MonoidHom.toMulEquiv APolynomial.FigureEightArtin.toTwoGenerator
    APolynomial.FigureEightArtin.ofTwoGenerator
    (MonoidHom.ext ofTwoGenerator_comp_toTwoGenerator)
    (PresentedGroup.ext fun i => by
      open APolynomial.FigureEightArtin in
      fin_cases i
      · show toTwoGenerator (ofTwoGenerator a) = a
        rw [ofTwoGenerator_a, toTwoGenerator_of_zero]
      · show toTwoGenerator (ofTwoGenerator b) = b
        rw [ofTwoGenerator_apply b, lift_b, toTwoGenerator_apply]
        simp only [map_mul, map_inv, PresentedGroup.toGroup.of, Matrix.cons_val_zero,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        group)

/-- The two generators do not commute. -/
theorem a_mul_b_ne : (a * b : Grp) ≠ b * a := fun h => by
  have := congrArg Faithful.hom h
  rw [map_mul, map_mul, show Faithful.hom a = Faithful.matA from lift_a _ _ _,
    show Faithful.hom b = Faithful.matB from lift_b _ _ _] at this
  revert this
  decide +kernel

/-- The group of the figure-eight knot with a peripheral pair, read in the presentation with two
generators: the meridian goes to `a` and the longitude to the longitude word, each up to
inversion, by an isomorphism. -/
theorem exists_transport :
    ∃ (x : figureEight.toSphere.complement)
      (μ ℓ : FundamentalGroup figureEight.toSphere.complement x),
      IsPeripheralPair figureEight.toSphere μ ℓ ∧
      ∃ j : FundamentalGroup figureEight.toSphere.complement x ≃* Grp,
        (j μ = a ∨ j μ = a⁻¹) ∧
        (j ℓ = FigureEightPresentation.longitude ∨ j ℓ = FigureEightPresentation.longitude⁻¹) := by
  obtain ⟨w, L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  obtain ⟨L, hL, hiso'⟩ := hL'.exists_isotopic_of_mk_eq (w' := Braid.figureEightWord)
    (hw.trans Braid.ClosedBraid.mk_figureEightWord.symm)
  obtain ⟨x', μ', ℓ', Θ, hp', hμ, hℓ⟩ := hL.exists_isPeripheralPair_figureEight
  obtain ⟨x, μ, ℓ, hp⟩ := exists_basePoint_isPeripheralPair figureEight.toSphere
  obtain ⟨e, he1, he2⟩ :=
    (hiso'.symm.trans hiso).toSphere.symm.exists_mulEquiv_of_isPeripheralPair hp hp'
  refine ⟨x, μ, ℓ, hp, (e.trans Θ).trans twoGeneratorEquiv, ?_, ?_⟩
  · show APolynomial.FigureEightArtin.toTwoGenerator (Θ (e μ)) = a ∨
      APolynomial.FigureEightArtin.toTwoGenerator (Θ (e μ)) = a⁻¹
    rw [he1]
    rcases hμ with h | h <;>
      simp [h, map_inv, APolynomial.FigureEightArtin.toTwoGenerator_of_zero]
  · show APolynomial.FigureEightArtin.toTwoGenerator (Θ (e ℓ)) =
      FigureEightPresentation.longitude ∨ APolynomial.FigureEightArtin.toTwoGenerator (Θ (e ℓ)) =
      FigureEightPresentation.longitude⁻¹
    rw [he2]
    rcases hℓ with h | h <;>
      simp [h, map_inv, APolynomial.FigureEightArtin.toTwoGenerator_figureEightLongitude]

/-- The root of Riley's polynomial over a point. -/
def rileyRoot (c : ℂ × ℂ) : ℂ :=
  (3 - c.1 ^ 2 - (c.1 ^ 2)⁻¹ - c.2 / c.1 ^ 2) / 2

/-- It is one. -/
theorem riley_rileyRoot {c : ℂ × ℂ} (h : c.1 ≠ 0) (hc : c.2 ^ 2 = poly c.1) :
    riley c.1 (rileyRoot c) = 0 := by
  rw [poly] at hc
  rw [riley, rileyRoot]
  field_simp
  linear_combination hc

open Classical in
/-- The representation over a point, trivial where there is none. -/
def pointRep (c : ℂ × ℂ) : Grp →* SL(2, ℂ) :=
  if h : c.1 ≠ 0 ∧ c.2 ^ 2 = poly c.1 then
    lift (upp c.1 (-1) h.1) (lop c.1 (-rileyRoot c) h.1) (Subtype.ext (by
      rw [coe_relation, neg_one_mul, neg_neg, riley_rileyRoot h.1 h.2, zero_smul, add_zero]))
  else 1

/-- Its values on the generators. -/
theorem pointRep_gen {c : ℂ × ℂ} (h : c.1 ≠ 0) (hc : c.2 ^ 2 = poly c.1) :
    pointRep c a = upp c.1 (-1) h ∧ pointRep c b = lop c.1 (-rileyRoot c) h := by
  rw [pointRep, dif_pos ⟨h, hc⟩]
  exact ⟨lift_a _ _ _, lift_b _ _ _⟩

/-- The images of the meridian and the longitude are triangular with the two eigenvalues. -/
theorem pointRep_peripheral {c : ℂ × ℂ} (h : c.1 ≠ 0) (hc : c.2 ^ 2 = poly c.1) :
    ((pointRep c a) 1 0 = 0 ∧ (pointRep c a) 0 0 = c.1) ∧
      (pointRep c FigureEightPresentation.longitude) 1 0 = 0 ∧
      (pointRep c FigureEightPresentation.longitude) 0 0 = longitudeValue c := by
  obtain ⟨ha, hb⟩ := pointRep_gen h hc
  refine ⟨?_, ?_, ?_⟩
  · rw [ha]
    exact ⟨rfl, rfl⟩
  all_goals
    rw [FigureEightPresentation.longitude]
    simp only [map_mul, map_inv, ha, hb]
  · rw [longitude_apply_one_zero, neg_one_mul, neg_neg, riley_rileyRoot h hc]
    ring
  · rw [longitude_apply_zero_zero, neg_one_mul, neg_neg, riley_rileyRoot h hc, mul_zero, add_zero,
      rileyRoot, longitudeValue, longitudePoly]
    field_simp
    ring

/-- The representations vary continuously along the curve. -/
theorem continuousOn_pointRep (g : Grp) :
    ContinuousOn (fun c => pointRep c g) {c : ℂ × ℂ | c.1 ≠ 0 ∧ c.2 ^ 2 = poly c.1} := by
  set S := {c : ℂ × ℂ | c.1 ≠ 0 ∧ c.2 ^ 2 = poly c.1}
  refine Subgroup.closure_induction (p := fun g _ => ContinuousOn (fun c => pointRep c g) S)
    ?_ ?_ ?_ ?_ (PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top g)
  · rintro _ ⟨i, rfl⟩
    have h1 : ContinuousOn (fun c : ℂ × ℂ => c.1) S := continuousOn_fst
    have h2 : ContinuousOn (fun c : ℂ × ℂ => c.1⁻¹) S := h1.inv₀ fun c hc => hc.1
    have hr : ContinuousOn rileyRoot S := by
      have hq := ((h1.pow 2).inv₀ fun c hc => pow_ne_zero 2 hc.1)
      exact (((continuousOn_const.sub (h1.pow 2)).sub hq).sub
        (continuousOn_snd.div (h1.pow 2) fun c hc => pow_ne_zero 2 hc.1)).div_const 2
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    fin_cases i
    · refine ContinuousOn.congr (f := fun c : ℂ × ℂ => !![c.1, -1; 0, c.1⁻¹]) ?_ fun c hc => ?_
      · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
        fin_cases i <;> fin_cases j <;> simp <;> first | exact h1 | exact h2 | exact continuousOn_const
      · exact congrArg Subtype.val (pointRep_gen hc.1 hc.2).1
    · refine ContinuousOn.congr (f := fun c : ℂ × ℂ => !![c.1, 0; -rileyRoot c, c.1⁻¹]) ?_
        fun c hc => ?_
      · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
        fin_cases i <;> fin_cases j <;> simp <;>
          first | exact h1 | exact h2 | exact hr.neg | exact continuousOn_const
      · exact congrArg Subtype.val (pointRep_gen hc.1 hc.2).2
  · simp only [map_one]
    exact continuousOn_const
  · intro g h _ _ hg hh
    simp only [map_mul]
    exact hg.mul hh
  · intro g _ hg
    simp only [map_inv]
    exact hg.inv

/-- A matrix and its negative have one class in `PSL(2, ℂ)`. -/
theorem class_neg (A : SL(2, ℂ)) :
    QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) (-A) =
      QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) A := by
  refine QuotientGroup.eq.2 ?_
  rw [show (-A)⁻¹ * A = -1 from inv_mul_eq_iff_eq_mul.2 (by rw [neg_mul_neg, mul_one])]
  exact Subgroup.mem_center_iff.2 fun B => by simp

/-- Over `(-1, ± i √3)` the class is Riley's representation. -/
theorem projective_pointRep {σ : Faithful.EInt →+* ℂ} {w : ℂ} (hw : w ^ 2 = poly (-1))
    (hσ : rileyRoot ((-1 : ℂ), w) = σ ⟨0, -1⟩) :
    (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (pointRep ((-1 : ℂ), w)) =
      projectiveHom σ := by
  obtain ⟨ha, hb⟩ := pointRep_gen (c := ((-1 : ℂ), w)) (by norm_num) hw
  have e1 : pointRep ((-1 : ℂ), w) a = -SpecialLinearGroup.map σ matA := by
    rw [ha]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show _ = -(σ (matA i j))
    fin_cases i <;> fin_cases j <;> simp [coe_upp, coe_matA]
  have e2 : pointRep ((-1 : ℂ), w) b = -SpecialLinearGroup.map σ matB := by
    rw [hb]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show _ = -(σ (matB i j))
    fin_cases i <;> fin_cases j <;> simp [coe_lop, coe_matB, hσ]
  refine PresentedGroup.ext fun i => ?_
  fin_cases i
  · show QuotientGroup.mk' _ (pointRep _ a) =
      QuotientGroup.mk' _ (SpecialLinearGroup.map σ (hom a))
    rw [e1, class_neg, show hom a = matA from lift_a _ _ _]
  · show QuotientGroup.mk' _ (pointRep _ b) =
      QuotientGroup.mk' _ (SpecialLinearGroup.map σ (hom b))
    rw [e2, class_neg, show hom b = matB from lift_b _ _ _]

/-- The number `i √3`. -/
def sqrtNegThree : ℂ := ((√3 : ℝ) : ℂ) * Complex.I

/-- Its square is the value of the polynomial at `-1`. -/
theorem sq_sqrtNegThree : sqrtNegThree ^ 2 = poly (-1) := by
  rw [sqrtNegThree, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), poly]
  norm_num

/-- The point of the complete structure. -/
def complete : Surface := point ((-1 : ℂ), sqrtNegThree) sq_sqrtNegThree

/-- The meridian eigenvalue is `-1` at no other point near it. -/
theorem eventually_meridian_ne : ∀ᶠ p in 𝓝[≠] complete, meridian p ≠ -1 := by
  have hr := (neg_sq sqrtNegThree).trans sq_sqrtNegThree
  set q : Surface := point ((-1 : ℂ), -sqrtNegThree) hr
  have hq : q ≠ complete := fun h => by
    have h1 := congrArg (fun r => (affine r).2) h
    simp only [q, complete, affine_point] at h1
    have h2 : (2 : ℂ) * sqrtNegThree = 0 := by linear_combination -h1
    have h3 : sqrtNegThree ^ 2 = 0 := by
      rw [(mul_eq_zero.1 h2).resolve_left two_ne_zero, zero_pow two_ne_zero]
    rw [sq_sqrtNegThree, poly] at h3
    norm_num at h3
  rw [eventually_nhdsWithin_iff]
  have hfin := continuous_proj.continuousAt.preimage_mem_nhds
    (isOpen_ne.mem_nhds (show proj complete ≠ ∞ from OnePoint.coe_ne_infty _))
  filter_upwards [hfin, isOpen_ne.mem_nhds hq.symm] with p hp hpq hne h
  obtain ⟨⟨a, b⟩, hc, rfl⟩ := exists_point hp
  rw [meridian_point] at h
  simp only at h
  subst h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans sq_sqrtNegThree.symm) with e | e
  · exact hne (point_congr (c := ((-1 : ℂ), b)) (c' := ((-1 : ℂ), sqrtNegThree)) (Prod.ext rfl e) hc)
  · exact hpq (point_congr (c := ((-1 : ℂ), b)) (c' := ((-1 : ℂ), -sqrtNegThree)) (Prod.ext rfl e) hc)

/-- The four changes of the affine point that realise the choices of orientation. -/
def turn (f g : Bool) (c : ℂ × ℂ) : ℂ × ℂ :=
  bif f then (bif g then (c.1⁻¹, c.2 / c.1 ^ 4) else glue c)
  else bif g then (c.1, -c.2) else c

/-- They keep the curve, and invert the eigenvalues as indicated. -/
theorem turn_spec (f g : Bool) {c : ℂ × ℂ} (h : c.1 ≠ 0) (hc : c.2 ^ 2 = poly c.1) :
    (turn f g c).1 ≠ 0 ∧ (turn f g c).2 ^ 2 = poly (turn f g c).1 ∧
      (turn f g c).1 = (bif f then c.1⁻¹ else c.1) ∧
      longitudeValue (turn f g c) = bif g then (longitudeValue c)⁻¹ else longitudeValue c := by
  have hi := inv_ne_zero h
  have hneg : ((c.1, -c.2) : ℂ × ℂ).2 ^ 2 = poly c.1 := (neg_sq _).trans hc
  have hinv := eq_inv_of_mul_eq_one_right (longitudeValue_mul_neg h hc)
  cases f <;> cases g <;> simp only [turn, cond_true, cond_false]
  · exact ⟨h, hc, trivial, trivial⟩
  · exact ⟨h, hneg, trivial, hinv⟩
  · exact ⟨hi, sq_glue h hc, rfl, longitudeValue_glue h⟩
  · have e : glue (c.1, -c.2) = (c.1⁻¹, c.2 / c.1 ^ 4) := by simp [glue]
    refine ⟨hi, ?_, trivial, ?_⟩
    · simpa [e] using sq_glue (c := (c.1, -c.2)) h hneg
    · rw [← e]
      exact (longitudeValue_glue (c := (c.1, -c.2)) h).trans hinv

/-- The family near the point of the complete structure. -/
theorem exists_family :
    ∃ (x : figureEight.toSphere.complement)
      (μ ℓ : FundamentalGroup figureEight.toSphere.complement x),
      IsPeripheralPair figureEight.toSphere μ ℓ ∧
      (∃ γ δ : FundamentalGroup figureEight.toSphere.complement x, γ * δ ≠ δ * γ) ∧
      ∃ ρ : Surface → (FundamentalGroup figureEight.toSphere.complement x →* SL(2, ℂ)),
        (∀ γ, ∀ᶠ p in 𝓝 complete, ContinuousAt (fun q => ρ q γ) p) ∧
        FockGoncharov.IsDiscreteFaithful
          ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ complete)) ∧
        ∀ᶠ p in 𝓝 complete, (ρ p ℓ) 1 0 = 0 ∧ (ρ p μ) 1 0 = 0 ∧
          (ρ p ℓ) 0 0 = FigureEightSurface.longitude p ∧ (ρ p μ) 0 0 = meridian p := by
  obtain ⟨x, μ, ℓ, hp, e, hμ, hℓ⟩ := exists_transport
  set j := e.toMonoidHom
  have hj : Function.Injective j := e.injective
  obtain ⟨f, hf⟩ : ∃ f : Bool, j μ = bif f then a⁻¹ else a :=
    hμ.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨g, hg⟩ : ∃ g : Bool, j ℓ =
      bif g then FigureEightPresentation.longitude⁻¹ else FigureEightPresentation.longitude :=
    hℓ.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  refine ⟨x, μ, ℓ, hp, ⟨e.symm a, e.symm b, fun h => a_mul_b_ne ?_⟩,
    fun p => (pointRep (turn f g (affine p))).comp j, ?_, ?_, ?_⟩
  · have h' := congrArg e h
    rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at h'
    exact h'
  all_goals
    set U := {p : Surface | proj p ≠ ∞} ∩ affine ⁻¹' {c : ℂ × ℂ | c.1 ≠ 0} with hU
    have hUo : IsOpen U := continuousOn_affine.isOpen_inter_preimage isOpen_finite
      (isOpen_ne_fun continuous_fst continuous_const)
    have hUc : complete ∈ U := ⟨OnePoint.coe_ne_infty _, by simp [complete]⟩
    have hval : ∀ p ∈ U, (affine p).1 ≠ 0 ∧ (affine p).2 ^ 2 = poly (affine p).1 := by
      rintro p ⟨hp1, hp2⟩
      obtain ⟨c, hc, rfl⟩ := exists_point hp1
      exact ⟨hp2, by rw [affine_point]; exact hc⟩
  · intro γ
    have hT : ContinuousOn (turn f g) {c : ℂ × ℂ | c.1 ≠ 0 ∧ c.2 ^ 2 = poly c.1} := by
      have h1 : ContinuousOn (fun c : ℂ × ℂ => c.1⁻¹) {c | c.1 ≠ 0 ∧ c.2 ^ 2 = poly c.1} :=
        continuousOn_fst.inv₀ fun c hc => hc.1
      cases f <;> cases g <;> unfold turn glue <;> dsimp only [cond_true, cond_false]
      · exact continuousOn_id
      · exact continuousOn_fst.prodMk continuousOn_snd.neg
      · exact h1.prodMk (continuousOn_snd.neg.div (continuousOn_fst.pow 4)
          fun c hc => pow_ne_zero 4 hc.1)
      · exact h1.prodMk (continuousOn_snd.div (continuousOn_fst.pow 4)
          fun c hc => pow_ne_zero 4 hc.1)
    have h2 : ContinuousOn (fun p => pointRep (turn f g (affine p)) (j γ)) U :=
      (continuousOn_pointRep (j γ)).comp (hT.comp (continuousOn_affine.mono inter_subset_left)
        fun p hp => hval p hp) fun p hp =>
          have := turn_spec f g (hval p hp).1 (hval p hp).2
          ⟨this.1, this.2.1⟩
    filter_upwards [hUo.mem_nhds hUc] with p hp
    exact h2.continuousAt (hUo.mem_nhds hp)
  · obtain ⟨w, hw, σ, hσ, hr, hT⟩ : ∃ w, w ^ 2 = poly (-1) ∧ ∃ σ : Faithful.EInt →+* ℂ,
        FigureEightHolonomy.IsEmbedding σ ∧ rileyRoot ((-1 : ℂ), w) = σ ⟨0, -1⟩ ∧
          turn f g (affine complete) = ((-1 : ℂ), w) := by
      have e0 : affine complete = ((-1 : ℂ), sqrtNegThree) := affine_point _ _
      have hpos : rileyRoot ((-1 : ℂ), sqrtNegThree) = toComplex ⟨0, -1⟩ := by
        rw [toComplex_apply, rileyRoot, sqrtNegThree, omega]
        apply Complex.ext <;> simp <;> ring
      have hneg : rileyRoot ((-1 : ℂ), -sqrtNegThree) =
          ((starRingEnd ℂ).comp toComplex) ⟨0, -1⟩ := by
        rw [RingHom.comp_apply, toComplex_apply, rileyRoot, sqrtNegThree, omega]
        apply Complex.ext <;> simp <;> ring
      cases f <;> cases g <;> simp only [turn, cond_true, cond_false, e0, glue]
      · exact ⟨_, sq_sqrtNegThree, toComplex, isEmbedding_toComplex, hpos, rfl⟩
      · exact ⟨_, (neg_sq _).trans sq_sqrtNegThree, _, isEmbedding_toComplex.conj, hneg, rfl⟩
      · exact ⟨_, (neg_sq _).trans sq_sqrtNegThree, _, isEmbedding_toComplex.conj, hneg,
          by norm_num⟩
      · exact ⟨_, sq_sqrtNegThree, toComplex, isEmbedding_toComplex, hpos, by norm_num⟩
    simp only [hT]
    rw [← MonoidHom.comp_assoc, projective_pointRep hw hr]
    exact ⟨(projectiveHom_injective hσ).comp hj, discreteTopology_range_comp hσ j⟩
  · filter_upwards [hUo.mem_nhds hUc] with p hp
    obtain ⟨c, hc, rfl⟩ := exists_point hp.1
    have h0 : c.1 ≠ 0 := by simpa using hp.2
    obtain ⟨ht0, htc, ht1, ht2⟩ := turn_spec f g h0 hc
    obtain ⟨⟨a1, a2⟩, l1, l2⟩ := pointRep_peripheral ht0 htc
    rw [ht1] at a2
    rw [ht2] at l2
    have hinv : ∀ (A : SL(2, ℂ)) (z : ℂ), A 1 0 = 0 → A 0 0 = z⁻¹ → A⁻¹ 1 0 = 0 ∧ A⁻¹ 0 0 = z :=
      fun A z h1 h2 => (APolynomial.FigureEightArtin.inv_apply_iff A z).2 ⟨h1, h2⟩
    simp only [MonoidHom.comp_apply, affine_point, hf, hg, meridian_point, longitude_point]
    cases f <;> cases g <;> simp only [cond_true, cond_false, map_inv] at *
    · exact ⟨l1, a1, l2, a2⟩
    · exact ⟨(hinv _ _ l1 l2).1, a1, (hinv _ _ l1 l2).2, a2⟩
    · exact ⟨l1, (hinv _ _ a1 a2).1, l2, (hinv _ _ a1 a2).2⟩
    · exact ⟨(hinv _ _ l1 l2).1, (hinv _ _ a1 a2).1, (hinv _ _ l1 l2).2, (hinv _ _ a1 a2).2⟩

end Knot.FigureEightSurface

end

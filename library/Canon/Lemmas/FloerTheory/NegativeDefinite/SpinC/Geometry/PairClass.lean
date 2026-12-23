/-
The classes of pairs are those of the fields they make of one fixed field.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.Arcs
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.PairOfFields

/-!
# Classes of pairs and fields

Fix a field `T`.  A pair `(J, P)` with `T` nowhere zero off `P` gives the field `v = J T`,
independent of `T`; conversely two independent fields give a pair.  These are inverse up to
homology: an orthogonal structure is that of its fields, and the forms for which a structure is
orthogonal deform linearly to the metric.  Homotopic fields give homologous pairs.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.pairOfFields oX g F`: the pair of independent fields.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.spinC_eq_pairOfFields`: every class is that of its fields.
* `FloerTheory.NegativeDefinite.SpinC.pairOfFields_spinC_eq`: homotopic fields give one class.
-/

open Module Set Filter Bundle FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

/-- **An orthogonal structure is the structure of any of its pairs of vectors.** -/
theorem exists_eq_pairStructure {B : Form} {T v : E4} {J : E4 →L[ℝ] E4} (hB : IsInnerForm B)
    (hJ : ∀ y, J (J y) = -y) (hJB : ∀ y z, B (J y) (J z) = B y z) (hT : J T = v)
    (h : LinearIndependent ℝ ![T, v]) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ J = pairStructure σ B T v := by
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ LinearMap.ker (LinearMap.prod (B T).toLinearMap (B v).toLinearMap),
      q ≠ (0 : E4) := by
    refine (Submodule.ne_bot_iff _).1 fun hbot => ?_
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hbot)
    simp at this
  obtain ⟨hq1, hq1'⟩ : B T q = 0 ∧ B v q = 0 := by simpa using hq
  have hJv : J v = -T := by rw [← hT, hJ]
  have hskew : ∀ y z, B (J y) z = -B y (J z) := fun y z => by
    rw [← hJB y (J z), hJ, map_neg, neg_neg]
  have hqq : B q (J q) = 0 := by
    have := hskew q q
    rw [hB.1 (J q) q] at this
    linarith
  have hr1 : B T (J q) = 0 := by rw [← neg_eq_zero, ← hskew, hT, hq1']
  have hr1' : B v (J q) = 0 := by
    rw [← neg_eq_zero, ← hskew, hJv, map_neg]
    simp [hq1]
  have hJq0 : J q ≠ 0 := fun h0 => hq0 (neg_eq_zero.1 (by rw [← hJ q, h0, map_zero]))
  have hli : LinearIndependent ℝ ![T, v, q, J q] := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hc
    have h2 : c 2 = 0 := by
      have := congrArg (B q) hc
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hB.1 q T, hq1, hB.1 q v, hq1', hqq,
        mul_zero, zero_add, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (hB.2 _ hq0).ne'
    have h3 : c 3 = 0 := by
      have := congrArg (B (J q)) hc
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hB.1 (J q) T, hr1, hB.1 (J q) v, hr1',
        hB.1 (J q) q, hqq, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (hB.2 _ hJq0).ne'
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hc
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 h _ _ hc
    intro i
    fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ∀ i, b i = ![T, v, q, J q] i := fun i => by
    rw [show ⇑b = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
  set c := det₄ ![T, v, q, J q] / B q q
  have hc : c * B q q = det₄ ![T, v, q, J q] := div_mul_cancel₀ _ (hB.2 _ hq0).ne'
  have hswap : det₄ ![T, v, J q, q] = -det₄ ![T, v, q, J q] := by
    rw [← det₄.map_swap ![T, v, q, J q] (show (2 : Fin 4) ≠ 3 by decide)]
    congr 1
    funext i
    fin_cases i <;> rfl
  set K := planeTurn B T v with hK
  have hspec : ∀ y z, B (K y) z = det₄ ![T, v, y, z] := fun y z => hB.planeTurn_spec y z
  have hKq : K q = c • J q := by
    refine hB.isInvertible.injective (ContinuousLinearMap.coe_injective (b.ext fun i => ?_))
    show B (K q) (b i) = B (c • J q) (b i)
    rw [hspec, map_smul, smul_apply, smul_eq_mul, hb i]
    fin_cases i
    · simp [hB.1 (J q) T, hr1, det₄.map_eq_zero_of_eq ![T, v, q, T] (i := 0) (j := 3) rfl (by decide)]
    · simp [hB.1 (J q) v, hr1', det₄.map_eq_zero_of_eq ![T, v, q, v] (i := 1) (j := 3) rfl (by decide)]
    · simp [hB.1 (J q) q, hqq, det₄.map_eq_zero_of_eq ![T, v, q, q] (i := 2) (j := 3) rfl (by decide)]
    · simp [hJB, hc]
  have hKr : K (J q) = -c • q := by
    refine hB.isInvertible.injective (ContinuousLinearMap.coe_injective (b.ext fun i => ?_))
    show B (K (J q)) (b i) = B (-c • q) (b i)
    rw [hspec, map_smul, smul_apply, smul_eq_mul, hb i]
    fin_cases i
    · simp [hB.1 q T, hq1, det₄.map_eq_zero_of_eq ![T, v, J q, T] (i := 0) (j := 3) rfl (by decide)]
    · simp [hB.1 q v, hq1', det₄.map_eq_zero_of_eq ![T, v, J q, v] (i := 1) (j := 3) rfl (by decide)]
    · simp [hswap, hc]
    · simp [hqq, det₄.map_eq_zero_of_eq ![T, v, J q, J q] (i := 2) (j := 3) rfl (by decide)]
  let S := Real.sqrt (-(LinearMap.trace ℝ E4 (K.comp K).toLinearMap) / 2)
  have happ : ∀ σ y, pairStructure σ B T v y = spanPart B T v y + (σ / S) • K y := fun σ y => rfl
  have hP : ∀ σ, pairStructure σ B T v q = (σ * c / S) • J q := fun σ => by
    rw [happ, spanPart_of_orth hq1 hq1', zero_add, hKq, smul_smul, div_mul_eq_mul_div]
  have hP' : ∀ σ, pairStructure σ B T v (J q) = -(σ * c / S) • q := fun σ => by
    rw [happ, spanPart_of_orth hr1 hr1', zero_add, hKr, smul_smul, div_mul_eq_mul_div, mul_neg,
      neg_div]
  set σ := c / S with hσdef
  have hσ1 : σ * σ = 1 := by
    have h1 := pairStructure_sq hB h (Or.inl rfl) q (σ := 1)
    rw [hP, one_mul, map_smul, hP', one_mul, smul_smul, ← hσdef] at h1
    have h2 : (1 - σ * σ) • q = 0 := by rw [sub_smul, one_smul, sub_eq_add_neg, ← neg_smul,
      show -(σ * σ) = σ * -σ by ring, h1, add_neg_cancel]
    linarith [(smul_eq_zero.1 h2).resolve_right hq0]
  refine ⟨σ, mul_self_eq_one_iff.1 hσ1, ContinuousLinearMap.coe_injective (b.ext fun i => ?_)⟩
  have hσ' : σ * c / S = 1 := by rw [mul_div_assoc, ← hσdef, hσ1]
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hb i]
  fin_cases i
  · exact hT.trans (pairStructure_apply_fst hB h).symm
  · show J v = pairStructure σ B T v v
    rw [hJv, happ, (hB.spanPart_apply h).2, hK, hB.planeTurn_eq_zero.2, smul_zero, add_zero]
  · show J q = pairStructure σ B T v q
    rw [hP, hσ', one_smul]
  · show J (J q) = pairStructure σ B T v (J q)
    rw [hP', hσ', hJ, neg_smul, one_smul]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- Two fields, continuous and independent off finitely many interior points. -/
structure IndependentFields (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] where
  /-- The exceptional points. -/
  points : Finset X
  /-- They are interior. -/
  isInterior : ∀ p ∈ points, (𝓡∂ 4).IsInteriorPoint p
  /-- The first field. -/
  fst : ∀ x : X, TangentSpace (𝓡∂ 4) x
  /-- The second field. -/
  snd : ∀ x : X, TangentSpace (𝓡∂ 4) x
  /-- The first is continuous off the points. -/
  continuousOn_fst : ContinuousOn (fun x => (⟨x, fst x⟩ : TangentBundle (𝓡∂ 4) X)) (points : Set X)ᶜ
  /-- The second is continuous off the points. -/
  continuousOn_snd : ContinuousOn (fun x => (⟨x, snd x⟩ : TangentBundle (𝓡∂ 4) X)) (points : Set X)ᶜ
  /-- They are independent there. -/
  independent : ∀ x ∉ points, LinearIndependent ℝ ![fst x, snd x]

variable (oX : Manifold.Orientation (𝓡∂ 4) X) (g : Metric4 X)

open Classical in
/-- **The pair of independent fields.** -/
def pairOfFields (F : IndependentFields X) : AlmostComplexPair oX where
  punctures := F.points
  isInterior := F.isInterior
  J x := if x ∈ F.points then 0 else fieldsStructure oX g x (F.fst x) (F.snd x)
  eq_zero _ h := if_pos h
  isAlmostComplex := by
    have h := isAlmostComplexFamilyOn_fieldsStructure (oX := oX) (g := g)
      (T := fun _ => F.fst) (v := fun _ => F.snd) (U := (F.points : Set X)ᶜ)
      (F.continuousOn_fst.comp continuous_snd.continuousOn fun q hq => hq.2)
      (F.continuousOn_snd.comp continuous_snd.continuousOn fun q hq => hq.2)
      fun _ _ x hx => F.independent x hx
    exact ⟨h.1.congr fun q hq => by
        beta_reduce
        rw [if_neg (show q.2.1 ∉ F.points from fun h' => hq.2 h')],
      fun t ht x hx => by
        simpa only [if_neg (show x ∉ F.points from fun h' => hx h')] using h.2 t ht x hx⟩

variable {oX} {g}

/-- The pair off its punctures. -/
theorem pairOfFields_J {F : IndependentFields X} {x : X} (hx : x ∉ F.points) :
    (pairOfFields oX g F).J x = fieldsStructure oX g x (F.fst x) (F.snd x) := if_neg hx

/-- The pair takes the first field to the second. -/
theorem pairOfFields_J_fst {F : IndependentFields X} {x : X} (hx : x ∉ F.points) :
    (pairOfFields oX g F).J x (F.fst x) = F.snd x := by
  rw [pairOfFields_J hx]
  exact fieldsStructure_apply_fst (F.independent x hx)

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- A vector other than zero and its image by a complex structure are independent. -/
theorem linearIndependent_apply {x : X} {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : ∀ y, J (J y) = -y) {T : TangentSpace (𝓡∂ 4) x} (hT : T ≠ 0) :
    LinearIndependent ℝ ![T, J T] := by
  refine LinearIndependent.pair_iff.2 fun a c h => ?_
  have h' := congrArg J h
  simp only [map_add, map_smul, hJ, map_zero] at h'
  have e : (a * a + c * c) • T = 0 := by
    linear_combination (norm := module) a • h - c • h'
  exact mul_self_add_mul_self_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hT)

/-- **Homotopic fields give one class.** -/
theorem pairOfFields_spinC_eq [T2Space X] {F F' : IndependentFields X} {C : Set X}
    (hC : IsEmbeddedOneManifold C) (hF : (F.points : Set X) ⊆ C) (hF' : (F'.points : Set X) ⊆ C)
    {T v : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (hT : ContinuousOn (fun q : ℝ × X => (⟨q.2, T q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ Cᶜ))
    (hv : ContinuousOn (fun q : ℝ × X => (⟨q.2, v q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ Cᶜ))
    (hli : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ C, LinearIndependent ℝ ![T t x, v t x])
    (h01 : ∀ x ∉ C, T 0 x = F.fst x ∧ v 0 x = F.snd x ∧ T 1 x = F'.fst x ∧ v 1 x = F'.snd x) :
    (pairOfFields oX g F).spinC = (pairOfFields oX g F').spinC := by
  refine Quot.sound ⟨C, fun t x => fieldsStructure oX g x (T t x) (v t x), hC,
    union_subset hF hF', isAlmostComplexFamilyOn_fieldsStructure hT hv hli, fun x hx => ?_⟩
  obtain ⟨a, b, c, d⟩ := h01 x hx
  rw [pairOfFields_J fun h => hx (hF h), pairOfFields_J fun h => hx (hF' h)]
  exact ⟨by simp only [a, b], by simp only [c, d]⟩

/-- **Every class is that of the fields of one of its pairs.** -/
theorem spinC_eq_pairOfFields [T2Space X] (S : AlmostComplexPair oX) (F : IndependentFields X)
    (hP : (S.punctures : Set X) ⊆ F.points) (hJ : ∀ x ∉ F.points, S.J x (F.fst x) = F.snd x) :
    S.spinC = (pairOfFields oX g F).spinC := by
  obtain ⟨C, hC, hFC, -⟩ := exists_isEmbeddedOneManifold_superset F.points F.isInterior
  have hsq : ∀ x ∉ C, (∀ y, S.J x (S.J x y) = -y) ∧ InducesOrientationAt oX x (S.J x) :=
    fun x hx => S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x fun h => hx (hFC (hP h))
  -- the forms between the one for which `S` is orthogonal and the metric
  let J₄ : X → (E4 →L[ℝ] E4) := fun x => S.J x
  let G : X → Form := fun x => g.inner x
  let B : ℝ → X → Form := fun t x => G x + (1 - t) • (G x).bilinearComp (J₄ x) (J₄ x)
  have hBa : ∀ t x y z, B t x y z = G x y z + (1 - t) * G x (J₄ x y) (J₄ x z) :=
    fun _ _ _ _ => rfl
  have hG : ∀ x, IsInnerForm (G x) := fun x => isInnerForm_inner x
  have hBin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsInnerForm (B t x) := fun t ht x => by
    refine ⟨fun y z => ?_, fun y hy => ?_⟩
    · rw [hBa, hBa, (hG x).1 y z, (hG x).1 (J₄ x y)]
    · rw [hBa]
      have h0 : 0 ≤ G x (J₄ x y) (J₄ x y) := by
        by_cases hz : J₄ x y = 0
        · simp [hz]
        · exact ((hG x).2 _ hz).le
      have := (hG x).2 y hy
      nlinarith [ht.2]
  have hli : ∀ x ∉ C, LinearIndependent ℝ ![F.fst x, F.snd x] := fun x hx =>
    F.independent x fun h => hx (hFC h)
  let H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun t x =>
    formStructure oX x (B t x) (F.fst x) (F.snd x)
  refine Quot.sound ⟨C, H, hC, union_subset (hP.trans hFC) hFC, ⟨?_, fun t ht x hx => ⟨?_, ?_⟩⟩,
    fun x hx => ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro z
    let Z := ↥(Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' Cᶜ) :
      Set (ℝ × TangentBundle (𝓡∂ 4) X))
    have hb : Continuous fun z : Z => z.1.2.proj :=
      (FiberBundle.continuous_proj E4 _).comp (continuous_snd.comp continuous_subtype_val)
    have hout : ∀ z : Z, z.1.2.proj ∈ (F.points : Set X)ᶜ := fun z h => z.2.2 (hFC h)
    refine continuousAt_formStructure (B := fun z : Z => B z.1.1 z.1.2.proj)
      (Eventually.of_forall fun z => hBin _ z.2.1 _) (fun u w hu hw => ?_)
      ((F.continuousOn_fst.comp_continuous hb hout).continuousAt)
      ((F.continuousOn_snd.comp_continuous hb hout).continuousAt)
      ((continuous_snd.comp continuous_subtype_val).continuousAt)
      (Eventually.of_forall fun z => hli _ z.2.2)
    have hJu : ∀ {u : ∀ z : Z, TangentSpace (𝓡∂ 4) z.1.2.proj},
        ContinuousAt (fun z : Z => (⟨z.1.2.proj, u z⟩ : TangentBundle (𝓡∂ 4) X)) z →
        ContinuousAt (fun z : Z =>
          (⟨z.1.2.proj, S.J z.1.2.proj (u z)⟩ : TangentBundle (𝓡∂ 4) X)) z := fun {u} hu => by
      have h := S.isAlmostComplex.1
      rw [continuousOn_iff_continuous_domRestrict] at h
      exact h.continuousAt.comp
        (f := fun z : Z => (⟨(z.1.1, ⟨z.1.2.proj, u z⟩), z.2.1, fun h => z.2.2 (hFC (hP h))⟩ :
          ↥(Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (S.punctures : Set X)ᶜ))))
        (Topology.IsInducing.subtypeVal.continuousAt_iff.2
          ((continuous_fst.comp continuous_subtype_val).continuousAt.prodMk hu))
    show ContinuousAt (fun z : Z => G z.1.2.proj (u z) (w z) + (1 - z.1.1) *
      G z.1.2.proj (J₄ z.1.2.proj (u z)) (J₄ z.1.2.proj (w z))) z
    exact (continuousAt_inner hb.continuousAt hu hw).add
      ((continuousAt_const.sub (continuous_fst.comp continuous_subtype_val).continuousAt).mul
        (continuousAt_inner hb.continuousAt (hJu hu) (hJu hw)))
  · exact pairStructure_sq (hBin t ht x) (hli x hx) (orientSign_spec x (hBin t ht x) (hli x hx)).1
  · exact (orientSign_spec x (hBin t ht x) (hli x hx)).2.1
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain ⟨hJ2, hJo⟩ := hsq x hx
    obtain ⟨σ, hσ, e⟩ := exists_eq_pairStructure (J := S.J x) (hBin 0 h0 x) hJ2
      (fun y z => by
        have e : ∀ p, J₄ x (J₄ x p) = -p := hJ2
        show B 0 x (J₄ x y) (J₄ x z) = B 0 x y z
        have n : ∀ p q, G x (-p) (-q) = G x p q := fun p q => by
          rw [← neg_one_smul ℝ p, ← neg_one_smul ℝ q, map_smul, map_smul, smul_apply, smul_smul]
          norm_num
        rw [hBa, hBa, e, e, n]
        ring)
      (hJ x fun h => hx (hFC h)) (hli x hx)
    show pairStructure _ (B 0 x) _ _ = S.J x
    rw [← (orientSign_spec x (hBin 0 h0 x) (hli x hx)).2.2 σ hσ (e ▸ hJo)]
    exact e.symm
  · show formStructure oX x (B 1 x) _ _ = _
    rw [pairOfFields_J fun h => hx (hFC h), fieldsStructure]
    have e : B 1 x = G x := ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q => by
      rw [hBa, sub_self, zero_mul, add_zero]
    rw [e]

end FloerTheory.NegativeDefinite.SpinC

end

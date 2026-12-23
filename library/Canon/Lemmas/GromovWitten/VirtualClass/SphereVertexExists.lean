/-
Stable polar maps of genus zero with one or two poles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PointVertex
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinStable
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexMap
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.GenusZero

/-!
# Stable polar maps of genus zero with one or two poles

A stable polar map of genus zero with one pole is a polynomial on the sphere.  With two poles it is
a sum of two polynomials on a curve `z w = b`.  The root vectors at the poles fix the coordinates.

## Main results

* `GromovWitten.exists_isPointMap_of_isStable`
* `GromovWitten.exists_isNodeMap_of_isStable`
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint Polynomial
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- **Every monic polynomial is centred by a translation.** -/
theorem exists_comp_eq_centredPolynomial {d : ℕ} (hd : 0 < d) {Q : ℂ[X]} (hQ : Q.Monic)
    (hQd : Q.natDegree = d) :
    ∃ (τ : ℂ) (a : Fin (d - 1) → ℂ), Q.comp (X + C τ) = centredPolynomial d a := by
  have h1 : ∀ τ, (Q.comp (X + C τ)).coeff (d - 1) = Q.coeff (d - 1) + d * τ := fun τ => by
    rw [← taylor_apply, taylor_coeff, eval_eq_sum_range' (n := 2)
      ((natDegree_hasseDeriv_le Q (d - 1)).trans_lt (by omega)), Finset.sum_range_succ,
      Finset.sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff, zero_add, Nat.choose_self,
      show 1 + (d - 1) = d by omega, Nat.choose_symm_of_eq_add (show d = (d - 1) + 1 by omega)]
    rw [← hQd, hQ.coeff_natDegree]
    simp
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  set τ := -Q.coeff (d - 1) / d
  have hm : (Q.comp (X + C τ)).Monic := hQ.comp_X_add_C τ
  have hn : (Q.comp (X + C τ)).natDegree = d := by simp [natDegree_comp, hQd]
  refine ⟨τ, fun i => (Q.comp (X + C τ)).coeff i, ext fun l => ?_⟩
  rw [coeff_centredPolynomial]
  split_ifs with h h'
  · rw [h, ← hn, hm.coeff_natDegree]
  · rfl
  · rcases Nat.lt_or_ge d l with hl | hl
    · exact coeff_eq_zero_of_natDegree_lt (hn ▸ hl)
    · obtain rfl : l = d - 1 := by omega
      rw [h1, mul_div_cancel₀ _ hd', add_neg_cancel]

/-- A sphere can be translated, with the tangent vector at `∞`. -/
theorem exists_translate_sphere {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {s : OnePoint ℂ → Y} (hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s) (hsb : Bijective s) (τ : ℂ) :
    ∃ j : OnePoint ℂ → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j ∧ Bijective j ∧ j ∞ = s ∞ ∧
      (∀ z : ℂ, j z = s ((z + τ : ℂ) : OnePoint ℂ)) ∧
        curveDeriv (fun w : ℂ => j (sphereInv (w : OnePoint ℂ))) 0 1 =
          curveDeriv (fun w : ℂ => s (sphereInv (w : OnePoint ℂ))) 0 1 := by
  let a := ComplementaryLemmas.Plumbing.affine 1 one_ne_zero τ
  have ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a := ComplementaryLemmas.Plumbing.mdifferentiable_of_finite
    a.continuous finite_empty (g := fun z => 1 * z + τ) fun z _ => ⟨by fun_prop, rfl⟩
  have haz : ∀ z : ℂ, a z = ((z + τ : ℂ) : OnePoint ℂ) := fun z => by
    rw [show a z = ((1 * z + τ : ℂ) : OnePoint ℂ) from rfl, one_mul]
  refine ⟨s ∘ a, hs.comp ha, hsb.comp a.bijective, rfl, fun z => congrArg s (haz z), ?_⟩
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => w / (1 + τ * w)) 0 :=
    DifferentiableAt.mdifferentiableAt (by fun_prop (disch := simp))
  have h2 : curveDeriv (fun w : ℂ => w / (1 + τ * w)) 0 1 = 1 := by
    have h : HasDerivAt (fun w : ℂ => w / (1 + τ * w)) ((1 * (1 + τ * 0) - 0 * (τ * 1)) /
        (1 + τ * 0) ^ 2) 0 :=
      (hasDerivAt_id 0).div (((hasDerivAt_id 0).const_mul τ).const_add 1) (by simp)
    rw [curveDeriv_eq_deriv h1]
    simpa [chartAt_self_eq] using h.deriv
  have h3 : (fun w : ℂ => (s ∘ a) (sphereInv (w : OnePoint ℂ))) =ᶠ[𝓝 0]
      (fun w : ℂ => s (sphereInv (w : OnePoint ℂ))) ∘ fun w => w / (1 + τ * w) := by
    have h : ContinuousAt (fun w : ℂ => 1 + τ * w) 0 := by fun_prop
    filter_upwards [h.eventually_ne (by simp : 1 + τ * 0 ≠ 0)] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp only [comp_apply, zero_div, sphereInv_zero]
      rfl
    · rw [comp_apply, comp_apply, sphereInv_coe_of_ne hw0, sphereInv_coe_of_ne (div_ne_zero hw0 hw),
        haz]
      congr 2
      field_simp
  rw [curveDeriv, h3.mfderiv_eq]
  refine (curveDeriv_comp_at ((hs _).comp _ (mdifferentiable_sphereInv_coe _)) h1 1).trans ?_
  rw [h2, zero_div]
  rfl

variable {μ : Fin 1 → ℕ} {P : PolarMap μ} {t : Fin 1 → ℂ}

/-- **A stable polar map of genus zero with one pole is a polynomial.** -/
theorem exists_isPointMap_of_isStable (hP : P.IsStable 0) (ht : ∀ k, P.IsRootVector k (t k)) :
    ∃ a j, IsPointMap (centredPolynomial (μ 0) a) P t j := by
  have := hP.connected
  have : LocallyConnectedSpace P.curve.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨_, hN, hG⟩ := NodalCurve.connectedSpace_of_card_eq_one hP.genus_eq <| by
    have h1 : 0 < Nat.card (ConnectedComponents P.curve.carrier) :=
      have : Nonempty (ConnectedComponents P.curve.carrier) := ⟨.mk (P.curve.mark 0)⟩
      Nat.card_pos
    by_contra h
    have := NodalCurve.card_connectedComponents_add_two_le hP.genus_eq
      (fun x => hP.exists_mark_mem) (by omega)
    omega
  obtain ⟨b, hb⟩ : ∃ b, b ≠ P.curve.mark 0 :=
    have := (tendsto_chartAt_symm_punctured (P.curve.mark 0)).neBot
    nonempty_of_mem (f := 𝓝[≠] P.curve.mark 0) self_mem_nhdsWithin
  have hu := PreconnectedSpace.connectedComponent_eq_univ (P.curve.mark 0)
  obtain ⟨s, a, hs, hse, hsr, -, hsi, hst, hsP⟩ := (ht 0).exists_polynomial
    (by rw [hu, genus_eq_of_homeomorph (Homeomorph.Set.univ _), hG])
    (fun l _ => Subsingleton.elim l 0) (b := b) (hu.symm.subset (mem_univ b)) hb
  obtain ⟨τ, a', ha'⟩ := exists_comp_eq_centredPolynomial (P.order_pos 0)
    (Q := polarPolynomial (μ 0) a + C (FixedMaps.coordinate (P.toFun b)))
    ((monic_polarPolynomial a).add_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1
      (by rw [natDegree_polarPolynomial]; exact P.order_pos 0))))
    (natDegree_add_C.trans (natDegree_polarPolynomial a))
  obtain ⟨j, hj, hjb, hji, hjz, hjt⟩ := exists_translate_sphere hs
    ⟨hse.injective, range_eq_univ.1 (hsr.trans hu)⟩ τ
  refine ⟨a', j, hj, hjb, hN, fun z => ?_, (hji.trans hsi).symm, hst.trans hjt.symm⟩
  rw [hjz, hsP, ← ha']
  simp

section Node

variable {μ : Fin 2 → ℕ} {P : PolarMap μ} {t : Fin 2 → ℂ}

/-- A polar map with two poles on one sphere is a sum of polynomials in `z` and `b / z`. -/
theorem exists_isNodeMap_of_connected [ConnectedSpace P.curve.carrier] (hN : P.curve.nodes = 0)
    (hG : Surface.genus P.curve.carrier = 0) (ht : ∀ k, P.IsRootVector k (t k)) :
    ∃ a q b c j, IsNodeMap (polarPolynomial (μ 0) a) (polarPolynomial (μ 1) q) b c P t j := by
  obtain ⟨e, he, he0⟩ := exists_biholomorph_of_genus_eq_zero hG (p := P.curve.mark 0)
    (b := P.curve.mark 1) (P.curve.injective_mark.ne one_ne_zero)
  obtain ⟨s, hs, hse, hsr, hs0, hsi, hst⟩ := exists_sphere_of_vector e.mdifferentiable_toFun
    (biholHomeomorph e).isOpenEmbedding (ht 0).ne_zero
  replace hs0 := hs0.trans he0
  replace hsi := hsi.trans he
  have hsb : Bijective s := ⟨hse.injective, range_eq_univ.1 (hsr.trans e.toEquiv.range_eq_univ)⟩
  -- the polar part at the second pole
  set S : ℂ → P.curve.carrier := fun z => s z
  have hS : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) S := hs.comp CFT.mdifferentiable_coe_onePoint
  have hκ : curveDeriv S 0 1 ≠ 0 := fun h => one_ne_zero (injective_curveDeriv hS
    (hse.comp OnePoint.isOpenEmbedding_coe) 0 (h.trans (map_zero _).symm))
  set b := t 1 / curveDeriv S 0 1
  have hb : b ≠ 0 := div_ne_zero (ht 1).ne_zero hκ
  have hSb : curveDeriv S 0 b = t 1 := by
    rw [← mul_one b, ← smul_eq_mul, _root_.map_smul, smul_eq_mul, div_mul_cancel₀ _ hκ]
  obtain ⟨a, L, hL⟩ := (ht 0).exists_tendsto_sub hs hsi hst
  have hlim := (ht 1).tendsto (A := S) hs0 (hS 0) hκ mdifferentiableAt_id rfl hSb
  rw [curveDeriv_id] at hlim
  have hfin : ∀ z : ℂ, z ≠ 0 → P.toFun (s z) ≠ ∞ := fun z hz h => by
    obtain ⟨k, hk⟩ := (P.toFun_eq_infty_iff _).1 h
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩
    · exact OnePoint.coe_ne_infty z (hsb.1 (hk.symm.trans hsi.symm))
    · exact hz (OnePoint.coe_injective (hsb.1 (hk.symm.trans hs0.symm)))
  have hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ
      (fun z => FixedMaps.coordinate (P.toFun (S z))) z := fun z hz =>
    mdifferentiableAt_iff_differentiableAt.1 (FixedMaps.mdifferentiableAt_coordinate
      ((P.mdifferentiable _).comp z (hS z)) (hfin z hz))
  obtain ⟨q, H, hH, hq⟩ := exists_eq_polarPart (p₀ := (0 : ℂ)) (z := id) (P.order_pos 1) hb
    (Eventually.of_forall fun _ => mdifferentiableAt_id) rfl (by simp [curveDeriv_id])
    (F := fun z => FixedMaps.coordinate (P.toFun (S z))) (by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0) using (hd z hz).mdifferentiableAt)
    hlim
  -- the difference is constant
  set E : ℂ → ℂ := update (fun z => FixedMaps.coordinate (P.toFun (S z)) -
    (polarPolynomial (μ 0) a).eval z - (polarPolynomial (μ 1) q).eval (b / z)) 0
      (H 0 - (polarPolynomial (μ 0) a).eval 0)
  have hEz : ∀ z : ℂ, z ≠ 0 → E z = FixedMaps.coordinate (P.toFun (S z)) -
      (polarPolynomial (μ 0) a).eval z - (polarPolynomial (μ 1) q).eval (b / z) :=
    fun z hz => update_of_ne hz _ _
  have hE : Differentiable ℂ E := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · refine ((mdifferentiableAt_iff_differentiableAt.1 hH).sub (Polynomial.differentiable
        (polarPolynomial (μ 0) a) 0)).congr_of_eventuallyEq
          (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (update_self _ _ _))
      filter_upwards [hq, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
      rw [hEz z hz0, hz, polarPart, id, Pi.sub_apply]
      ring
    · refine (((hd z hz).sub (Polynomial.differentiable (polarPolynomial (μ 0) a) z)).sub
        ((Polynomial.differentiable (polarPolynomial (μ 1) q) _).comp z
          ((differentiableAt_const b).div differentiableAt_id hz))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw using hEz w hw
  have hElim : Tendsto E (cocompact ℂ) (𝓝 L) := by
    have h0 : Tendsto (fun z : ℂ => (polarPolynomial (μ 1) q).eval (b / z)) (cocompact ℂ)
        (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      refine ((polarPolynomial (μ 1) q).continuous.tendsto' 0 0
        (eval_zero_polarPolynomial (P.order_pos 1) q)).comp ?_
      have h := tendsto_inv₀_cobounded.const_mul b
      rw [mul_zero] at h
      exact h.congr fun z => (div_eq_mul_inv b z).symm
    have h1 := hL.sub h0
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
      using (hEz z hz).symm
  have hPs : ∀ z : ℂ, z ≠ 0 → P.toFun (s z) = ((polarPolynomial (μ 0) a).eval z +
      (polarPolynomial (μ 1) q).eval (b / z) + L : ℂ) := fun z hz => by
    have h := hE.apply_eq_of_tendsto_cocompact z hElim
    rw [hEz z hz] at h
    rw [← FixedMaps.coe_coordinate (hfin z hz), ← h]
    congr 1
    ring
  have hinj : Injective fun y => s (OnePoint.map (b * ·) (sphereInv y)) :=
    hsb.1.comp ((Option.map_injective (mul_right_injective₀ hb)).comp sphereInvHomeomorph.injective)
  refine ⟨a, q, b, L, ![s, fun y => s (OnePoint.map (b * ·) (sphereInv y))],
    Fin.forall_fin_two.2 ⟨hs, hs.comp (mdifferentiable_div hb)⟩,
    Fin.forall_fin_two.2 ⟨hsb.1, hinj⟩, fun y => ⟨0, hsb.2 y⟩, fun x y => ?_, fun e => ?_,
    fun z hz => hPs z (hz hb), fun w hw => ?_, Fin.forall_fin_two.2 ⟨hsi.symm, ?_⟩,
    Fin.forall_fin_two.2 ⟨hst.symm, ?_⟩⟩
  · exact hsb.1.eq_iff.trans (and_iff_right hb).symm
  · refine iff_of_false ?_ fun h => hb h.1
    rintro ⟨k, -⟩
    exact absurd k.pos (by omega)
  · have hw := hw hb
    have h1 : b / w ≠ 0 := div_ne_zero hb hw
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, sphereInv_coe_of_ne hw, OnePoint.map_some,
      ← div_eq_mul_inv, hPs _ h1, div_div_cancel₀ hb]
  · simp [hs0]
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => b * w) 0 :=
      DifferentiableAt.mdifferentiableAt (by fun_prop)
    have h2 : curveDeriv (fun w : ℂ => b * w) 0 1 = b := by
      rw [curveDeriv_eq_deriv h1]
      simp [chartAt_self_eq]
    have h3 := curveDeriv_comp_at (f' := S) (hS _) h1 1
    rw [h2, mul_zero, hSb] at h3
    refine h3.symm.trans (congrArg (fun f : ℂ → P.curve.carrier => curveDeriv f 0 1)
      (funext fun w => ?_))
    change s ((b * w : ℂ) : OnePoint ℂ) = s (OnePoint.map (b * ·) (sphereInv (sphereInv w)))
    rw [sphereInv_sphereInv, OnePoint.map_some]

/-- **A stable polar map of genus zero with two poles is a sum of polynomials** on a curve
`z w = b`. -/
theorem exists_isNodeMap_of_isStable (hP : P.IsStable 0) (ht : ∀ k, P.IsRootVector k (t k)) :
    ∃ a q b c j, IsNodeMap (polarPolynomial (μ 0) a) (polarPolynomial (μ 1) q) b c P t j := by
  have := hP.connected
  have : LocallyConnectedSpace P.curve.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  have hpos : 0 < Nat.card (ConnectedComponents P.curve.carrier) :=
    have : Nonempty (ConnectedComponents P.curve.carrier) := ⟨.mk (P.curve.mark 0)⟩
    Nat.card_pos
  by_cases h1 : Nat.card (ConnectedComponents P.curve.carrier) = 1
  · obtain ⟨_, hN, hG⟩ := NodalCurve.connectedSpace_of_card_eq_one hP.genus_eq h1
    exact exists_isNodeMap_of_connected hN hG ht
  obtain ⟨b, hb, hbk, hG, hu⟩ := NodalCurve.exists_node hP.genus_eq (fun x => hP.exists_mark_mem)
    (by omega)
  have hone : ∀ {x k l}, x ∈ connectedComponent (P.curve.mark k) →
      x ∈ connectedComponent (P.curve.mark l) → k = l := fun {x k l} hk hl => (hu x).unique hk hl
  have hbr : ∀ k, b k ∈ P.curve.branchSet := fun k => by
    refine P.curve.mem_branchSet_iff_exists_pair.2 ⟨_, hb.superset rfl, ?_⟩
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
  have hbm : ∀ k, b k ≠ P.curve.mark k := fun k h => by
    obtain ⟨p, hp⟩ := hbr k
    exact P.curve.mark_ne_branch k p (h.symm.trans hp.symm)
  choose s a hs hse hsr hs0 hsi hst hsP using fun k => (ht k).exists_polynomial (hG k)
    (fun l hl => (hone hl mem_connectedComponent).symm) (hbk k) (hbm k)
  have hb01 : P.toFun (b 0) = P.toFun (b 1) := by
    obtain ⟨l, hl⟩ := hb.superset rfl
    rcases Sym2.eq_iff.1 hl with ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [h ▸ h' ▸ P.toFun_node l, h ▸ h' ▸ (P.toFun_node l).symm]
  refine ⟨a 0, a 1, 0, FixedMaps.coordinate (P.toFun (b 0)), s, hs, fun k => (hse k).injective,
    fun y => ?_, fun x y => iff_of_false (fun h => zero_ne_one (α := Fin 2) ?_) fun h => h.1 rfl,
    fun e => ?_, fun z _ => ?_, fun w _ => ?_, fun k => (hsi k).symm, hst⟩
  · obtain ⟨k, hk⟩ := (hu y).exists
    exact ⟨k, (hsr k).superset hk⟩
  · exact hone ((hsr 0).subset (mem_range_self x)) ((hsr 1).subset (h ▸ mem_range_self y))
  · rw [hb, mem_singleton_iff, hs0, hs0, and_iff_right rfl]
  · rw [hsP, zero_div, eval_zero_polarPolynomial (P.order_pos 1), add_zero]
  · rw [hsP, zero_div, eval_zero_polarPolynomial (P.order_pos 0), zero_add, hb01]

end Node

end GromovWitten

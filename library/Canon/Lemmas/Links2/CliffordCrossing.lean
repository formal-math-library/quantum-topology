/-
Crossings of loops on the Clifford torus.
-/
import Canon.Lemmas.Casson.CliffordSplitting
import Canon.Lemmas.Casson.PlanePush
import Canon.Lemmas.Links2.SingleCrossing

/-!
# Crossings of loops on the Clifford torus

The Clifford torus splits the 3-sphere into two solid tori.  Loops on it have two winding numbers.
The two coordinate circles meet once, on the two axes of the Clifford chart, and two loops that meet
once on the positive axes of any chart of the oriented surface have winding numbers of positive
determinant.

## Main results

* `Published2.Clifford.crossing`: the crossing of the two coordinate circles.
* `Published2.Clifford.det_pos`: the sign of a single crossing.
-/

namespace Published2.Clifford

open Set Filter Topology Manifold3
open scoped Manifold ContDiff unitInterval
open Casson.IsCassonOrientation (IsDiscChart)

/-- The base point `(1, 1)` of the Clifford torus. -/
noncomputable abbrev cliffordBase : ↥(cliffordLowerSide ∩ cliffordUpperSide) :=
  cliffordTorusHomeomorph (Circle.exp 0, Circle.exp 0)

/-- The loop on the Clifford torus that runs `k` times round the first and `l` times round the
second coordinate circle. -/
noncomputable def cliffordLoop (k l : ℤ) : Path cliffordBase cliffordBase :=
  (FundamentalGroup.torusLoop 0 0 k l).map cliffordTorusHomeomorph.continuous

/-- The class on the Clifford torus with two given winding numbers. -/
noncomputable def cliffordClass (k l : ℤ) :
    FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide) cliffordBase :=
  FundamentalGroup.fromPath (.mk (cliffordLoop k l))

theorem isDiscChart_clifford : IsDiscChart (Manifold.sphereOrientation 3) cliffordLowerSide
    cliffordUpperSide (cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ))) :=
  ⟨isOpenEmbedding_cliffordChart_one, fun v => cliffordMap_mem_lower_iff (one_mul 1) (one_mul 1) v,
    fun v => cliffordMap_mem_upper_iff (one_mul 1) (one_mul 1) v,
    fun v _ => ⟨(contMDiff_cliffordChart _ _).contMDiffAt, cliffordChart_preserves _ _ v⟩⟩

theorem ofTan_eq_exp (x : ℝ) : Circle.ofTan x = Circle.exp (2 * Real.arctan x) := by
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.re_ofTan, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_two_arctan]
  · rw [Circle.im_ofTan, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_two_arctan]

theorem coe_cliffordLoop (k l : ℤ) (t : I) :
    ((cliffordLoop k l t : ↥(cliffordLowerSide ∩ cliffordUpperSide)) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      cliffordTorusMap (Circle.exp (2 * Real.pi * (k * t)), Circle.exp (2 * Real.pi * (l * t))) :=
  congrArg cliffordTorusMap (Prod.ext
    (congrArg Circle.exp (by ring)) (congrArg Circle.exp (by ring)))

/-- The Clifford chart on its plane, in angles. -/
theorem cliffordChart_plane (x y : ℝ) :
    cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) !₂[x, y, 0] =
      cliffordTorusMap (Circle.exp (2 * Real.arctan x), Circle.exp (2 * Real.arctan y)) := by
  rw [cliffordChart_eq_torusMap (by simp), ← ofTan_eq_exp, ← ofTan_eq_exp]
  simp

theorem cliffordChart_zero :
    cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) 0 = cliffordBase := by
  show _ = cliffordTorusMap (Circle.exp 0, Circle.exp 0)
  rw [cliffordChart_eq_torusMap (by simp), ofTan_eq_exp, ofTan_eq_exp]
  simp

/-- The two coordinate circles meet only at the base point. -/
theorem endpoints_of_cliffordLoop_eq {s t : I} (h : cliffordLoop 1 0 s = cliffordLoop 0 1 t) :
    (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  have h1 := cliffordTorusMap_injective
    ((coe_cliffordLoop _ _ s).symm.trans ((congrArg Subtype.val h).trans (coe_cliffordLoop _ _ t)))
  have hend : ∀ r : I, Circle.exp (2 * Real.pi * r) = 1 → r = 0 ∨ r = 1 := fun r hr => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hr
    have h2 : (r : ℝ) = n := mul_left_cancel₀ Real.two_pi_pos.ne' (hn.trans (mul_comm _ _))
    have h3 : (0 : ℝ) ≤ n := h2 ▸ r.2.1
    have h4 : (n : ℝ) ≤ 1 := h2 ▸ r.2.2
    have h5 : n = 0 ∨ n = 1 := by
      have : (0 : ℤ) ≤ n := by exact_mod_cast h3
      have : n ≤ 1 := by exact_mod_cast h4
      omega
    rcases h5 with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using h2))
    · exact Or.inr (Subtype.ext (by simpa using h2))
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only [Int.cast_one, Int.cast_zero, zero_mul, one_mul, mul_zero, Circle.exp_zero] at h2 h3
  exact ⟨hend s h2, hend t h3.symm⟩

/-- **The crossing of the two coordinate circles**: near the base point they run along the two axes
of the Clifford chart. -/
theorem crossing : ∀ᶠ t in 𝓝[>] (0 : I), ∃ r > (0 : ℝ),
    ((cliffordLoop 1 0 t : ↥(cliffordLowerSide ∩ cliffordUpperSide)) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) !₂[r, 0, 0] ∧
    (((cliffordLoop 1 0).symm t : ↥(cliffordLowerSide ∩ cliffordUpperSide)) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) !₂[-r, 0, 0] ∧
    ((cliffordLoop 0 1 t : ↥(cliffordLowerSide ∩ cliffordUpperSide)) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) !₂[0, r, 0] ∧
    (((cliffordLoop 0 1).symm t : ↥(cliffordLowerSide ∩ cliffordUpperSide)) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) !₂[0, -r, 0] := by
  have hev : ∀ᶠ t : I in 𝓝[>] 0, 0 < (t : ℝ) ∧ (t : ℝ) < 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show ((0 : I) : ℝ) < 1 / 2 by simp))] with t ht ht'
    exact ⟨ht, ht'⟩
  filter_upwards [hev] with t ⟨ht0, ht1⟩
  have hpi := Real.pi_pos
  have hlt : Real.pi * t < Real.pi / 2 := by nlinarith
  have htan : 0 < Real.tan (Real.pi * t) := Real.tan_pos_of_pos_of_lt_pi_div_two
    (mul_pos hpi ht0) hlt
  have harc : Real.arctan (Real.tan (Real.pi * t)) = Real.pi * t :=
    Real.arctan_tan (by linarith [mul_pos hpi ht0]) hlt
  have hsymm : Circle.exp (2 * Real.pi * (σ t : I)) = Circle.exp (2 * -(Real.pi * t)) :=
    Circle.exp_eq_exp.2 ⟨1, by rw [unitInterval.coe_symm_eq]; push_cast; ring⟩
  refine ⟨_, htan, ?_, ?_, ?_, ?_⟩
  · rw [coe_cliffordLoop, cliffordChart_plane, harc]
    simp [mul_assoc]
  · rw [Path.symm_apply, Function.comp_apply, coe_cliffordLoop, cliffordChart_plane,
      Real.arctan_neg, harc, ← hsymm]
    simp
  · rw [coe_cliffordLoop, cliffordChart_plane, harc]
    simp [mul_assoc]
  · rw [Path.symm_apply, Function.comp_apply, coe_cliffordLoop, cliffordChart_plane,
      Real.arctan_neg, harc, ← hsymm]
    simp
/-- A loop on the Clifford torus, read on the torus. -/
theorem exists_torusPath (p : Path cliffordBase cliffordBase) :
    ∃ p' : Path (Circle.exp 0, Circle.exp 0) (Circle.exp 0, Circle.exp 0),
      (∀ t, cliffordTorusHomeomorph (p' t) = p t) ∧
        ∀ k l : ℤ, FundamentalGroup.fromPath (.mk p) = cliffordClass k l →
          FundamentalGroup.torusEquiv _ _ (FundamentalGroup.fromPath (.mk p')) =
            (Multiplicative.ofAdd k, Multiplicative.ofAdd l) := by
  let p' : Path (Circle.exp 0, Circle.exp 0) (Circle.exp 0, Circle.exp 0) :=
    { toFun := fun t => cliffordTorusHomeomorph.symm (p t)
      continuous_toFun := by fun_prop
      source' := by rw [p.source]; exact cliffordTorusHomeomorph.symm_apply_apply _
      target' := by rw [p.target]; exact cliffordTorusHomeomorph.symm_apply_apply _ }
  have h : ∀ t, cliffordTorusHomeomorph (p' t) = p t := fun t =>
    cliffordTorusHomeomorph.apply_symm_apply _
  refine ⟨p', h, fun k l hp => ?_⟩
  rw [← FundamentalGroup.torusEquiv_torusLoop 0 0 k l]
  congr 1
  refine (FundamentalGroup.map_homeomorph_bijective cliffordTorusHomeomorph _).1 ?_
  refine Eq.trans ?_ hp
  show FundamentalGroup.fromPath (.mk (p'.map cliffordTorusHomeomorph.continuous)) = _
  congr 2
  exact Path.ext (funext h)

/-- The orientation of the angles of the torus is that of the tangents of the half angles. -/
theorem isOrientationPreservingAt_arctan :
    IsOrientationPreservingAt
      (fun z : ℂ => (⟨2 * Real.arctan z.re, 2 * Real.arctan z.im⟩ : ℂ)) 0 := by
  have hpos : ∀ x : ℝ, x ≠ 0 → 0 < x * Real.arctan x := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h
    · exact mul_pos_of_neg_of_neg h (Real.arctan_lt_zero.2 h)
    · exact mul_pos h (Real.arctan_pos.2 h)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, (1 - t) * (2 * Real.arctan x) + t * x = 0 → x = 0 := by
    intro t ht x hx
    by_contra h0
    have h1 := hpos x h0
    have h2 : 0 < x * x := mul_self_pos.2 h0
    have h3 : (1 - t) * (2 * (x * Real.arctan x)) + t * (x * x) = 0 := by linear_combination x * hx
    rcases ht.1.eq_or_lt with h4 | h4
    · rw [← h4] at h3
      linarith
    · nlinarith [mul_pos h4 h2, mul_nonneg (sub_nonneg.2 ht.2) h1.le]
  refine isOrientationPreservingAt_of_segment one_pos (Continuous.continuousOn ?_)
    fun t ht z hz h => hz.2 (Complex.ext (key t ht _ ?_) (key t ht _ ?_))
  · exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun z : ℂ => (2 * Real.arctan z.re, 2 * Real.arctan z.im))
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

/-- **The sign of a single crossing.** Two loops on the Clifford torus meet only at the base point,
and near it they run along the two axes of a chart of the oriented surface, in the positive
direction. Then the determinant of their winding numbers is positive, if it is not zero. -/
theorem det_pos {k l k' l' : ℤ}
    {ψ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {p q : Path cliffordBase cliffordBase}
    (hψ : IsDiscChart (Manifold.sphereOrientation 3) cliffordLowerSide cliffordUpperSide ψ)
    (hψ0 : ψ 0 = cliffordBase) (hp : FundamentalGroup.fromPath (.mk p) = cliffordClass k l)
    (hq : FundamentalGroup.fromPath (.mk q) = cliffordClass k' l')
    (hpq : ∀ s t : I, p s = q t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))
    (hloc : ∀ᶠ t in 𝓝[>] (0 : I), ∃ a > 0, ∃ b > 0, ∃ c > 0, ∃ d > 0,
      p t = ψ !₂[a, 0, 0] ∧ p.symm t = ψ !₂[-b, 0, 0] ∧ q t = ψ !₂[0, c, 0] ∧
        q.symm t = ψ !₂[0, -d, 0])
    (hdet : k * l' - l * k' ≠ 0) : 0 < k * l' - l * k' := by
  obtain ⟨p', hpp', hp'⟩ := exists_torusPath p
  obtain ⟨q', hqq', hq'⟩ := exists_torusPath q
  have hbase : ∀ hψ : IsDiscChart (Manifold.sphereOrientation 3) cliffordLowerSide
      cliffordUpperSide ψ, Casson.planeMap hψ 0 = cliffordBase := fun hψ => Subtype.ext (by
    rw [Casson.coe_planeMap, ← hψ0]
    congr 1
    ext i
    fin_cases i <;> simp)
  have hplane : ∀ w, Casson.planeMap isDiscChart_clifford w = cliffordTorusHomeomorph
      (PlaneTurns.ofAngles ⟨2 * Real.arctan w.re, 2 * Real.arctan w.im⟩) := fun w =>
    Subtype.ext (by
      rw [Casson.coe_planeMap, cliffordChart_eq_torusMap (by simp), ofTan_eq_exp, ofTan_eq_exp]
      rfl)
  obtain ⟨g, hg0, hg, hgo⟩ := Casson.exists_planeMap_transition hψ isDiscChart_clifford
    (z := 0) (z' := 0) (by
      rw [hbase, hplane]
      simp [PlaneTurns.ofAngles])
  refine PlaneTurns.det_pos_of_torus_crossing (hp' k l hp) (hq' k' l' hq) (fun s t h => ?_)
    (e := fun w => cliffordTorusHomeomorph.symm (Casson.planeMap hψ w))
    (cliffordTorusHomeomorph.symm.isOpenEmbedding.comp (Casson.isOpenEmbedding_planeMap hψ))
    (h := fun w => ⟨2 * Real.arctan (g w).re, 2 * Real.arctan (g w).im⟩) ?_ ?_ ?_ ?_ hdet
  · exact hpq s t (by rw [← hpp', ← hqq', h])
  · simp only [hg0, Complex.zero_re, Complex.zero_im, Real.arctan_zero, mul_zero]
    rfl
  · filter_upwards [hg] with w hw
    rw [← hw, hplane, Homeomorph.symm_apply_apply]
  · exact IsOrientationPreservingAt.comp (by
      rw [hg0]
      exact isOrientationPreservingAt_arctan) hgo
  · have key : ∀ {r : Path cliffordBase cliffordBase} {r' : Path (Circle.exp 0, Circle.exp 0)
        (Circle.exp 0, Circle.exp 0)}, (∀ t, cliffordTorusHomeomorph (r' t) = r t) →
        ∀ {t : I} {x y : ℝ}, ((r t : ↥(cliffordLowerSide ∩ cliffordUpperSide)) :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ψ !₂[x, y, 0] →
          r' t = cliffordTorusHomeomorph.symm (Casson.planeMap hψ ⟨x, y⟩) := by
      intro r r' hr t x y hrt
      rw [Homeomorph.eq_symm_apply, hr]
      exact Subtype.ext hrt
    filter_upwards [hloc] with t ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, key hpp' h1, key (fun t => hpp' (σ t)) h2, key hqq' h3,
      key (fun t => hqq' (σ t)) h4⟩

/-! ### The fundamental group and the two solid tori -/

/-- The fundamental group of the Clifford torus, by the two winding numbers. -/
noncomputable def cliffordEquiv :
    FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide) cliffordBase ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective cliffordTorusHomeomorph
    (Circle.exp 0, Circle.exp 0))).symm.trans (FundamentalGroup.torusEquiv _ _)

theorem cliffordEquiv_cliffordClass (k l : ℤ) :
    cliffordEquiv (cliffordClass k l) = (Multiplicative.ofAdd k, Multiplicative.ofAdd l) := by
  refine Eq.trans (congrArg (FundamentalGroup.torusEquiv _ _) ?_)
    (FundamentalGroup.torusEquiv_torusLoop 0 0 k l)
  exact (MulEquiv.symm_apply_eq _).2 rfl

/-- Two classes on the Clifford torus that generate its group are standard generators. -/
theorem isStandardGenerators_of_surjective
    {α β : FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide) cliffordBase}
    (h : Function.Surjective (FreeGroup.lift (Sum.elim (fun _ : Fin 1 => α) fun _ : Fin 1 => β))) :
    SU2Rep.IsStandardGenerators (fun _ : Fin 1 => α) fun _ => β := by
  refine ⟨h, (Casson.CliffordSplitting.ker_eq_normalClosure_commutator cliffordEquiv (Sum.inl 0)
    (Sum.inr 0) (fun k => ?_) _ h).trans ?_⟩
  · rcases k with k | k <;> fin_cases k <;> simp
  · simp [SU2Rep.commutatorProd, List.ofFn_succ]

theorem zpow_mul_zpow_cliffordClass (γ : FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide)
    cliffordBase) : cliffordClass 1 0 ^ (cliffordEquiv γ).1.toAdd *
      cliffordClass 0 1 ^ (cliffordEquiv γ).2.toAdd = γ := by
  refine cliffordEquiv.injective ?_
  rw [map_mul, map_zpow, map_zpow, cliffordEquiv_cliffordClass, cliffordEquiv_cliffordClass]
  refine Prod.ext ?_ ?_ <;> simp [← ofAdd_zsmul]

open Casson.CliffordSplitting in
/-- In the first solid torus a class of the Clifford torus winds as often as its second angle, and
in the second one as often as its first angle. -/
theorem winding_cliffordClass (k l : ℤ) :
    winding cliffordLowerAngle _
        (FundamentalGroup.map (.inclusion inter_subset_left) cliffordBase (cliffordClass k l)) =
      Multiplicative.ofAdd l ∧
    winding upperAngle _
        (FundamentalGroup.map (.inclusion inter_subset_right) cliffordBase (cliffordClass k l)) =
      Multiplicative.ofAdd k := by
  have hpos : ∀ u : Circle, ((1 / √2 : ℝ) : ℂ) * (u : ℂ) = ⟨(u : ℂ).re / √2, (u : ℂ).im / √2⟩ := by
    intro u
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]
      exact (mul_comm _ _).trans (mul_one_div _ _)
    · rw [Complex.im_ofReal_mul]
      exact (mul_comm _ _).trans (mul_one_div _ _)
  let Θ : C(Circle × Circle, ↥(cliffordLowerSide ∩ cliffordUpperSide)) :=
    (cliffordTorusHomeomorph : C(_, _))
  have h1 : (cliffordLowerAngle.comp (.inclusion inter_subset_left)).comp Θ = ContinuousMap.snd :=
    ContinuousMap.ext fun p => by
      obtain ⟨hv, he⟩ := Circle.eq_unitVector (u := p.2) (c := 1 / √2) (by positivity)
        (v := cliffordLowerPair (Set.inclusion inter_subset_left (Θ p))) (by rw [hpos]; rfl)
      exact he.symm
  have h2 : (upperAngle.comp (.inclusion inter_subset_right)).comp Θ = ContinuousMap.fst :=
    ContinuousMap.ext fun p => by
      obtain ⟨hv, he⟩ := Circle.eq_unitVector (u := p.1) (c := 1 / √2) (by positivity)
        (v := cliffordLowerPair (cliffordSideSwap (Set.inclusion inter_subset_right (Θ p))))
        (by rw [hpos]; rfl)
      exact he.symm
  have h3 := FundamentalGroup.torusEquiv_torusLoop 0 0 k l
  constructor
  · refine (winding_map cliffordLowerAngle (.inclusion inter_subset_left) cliffordBase _).trans ?_
    refine (winding_map (cliffordLowerAngle.comp (.inclusion inter_subset_left)) Θ
      (Circle.exp 0, Circle.exp 0) (FundamentalGroup.fromPath (.mk
        (FundamentalGroup.torusLoop 0 0 k l)))).trans ?_
    rw [winding_congr h1]
    exact congrArg Prod.snd h3
  · refine (winding_map upperAngle (.inclusion inter_subset_right) cliffordBase _).trans ?_
    refine (winding_map (upperAngle.comp (.inclusion inter_subset_right)) Θ
      (Circle.exp 0, Circle.exp 0) (FundamentalGroup.fromPath (.mk
        (FundamentalGroup.torusLoop 0 0 k l)))).trans ?_
    rw [winding_congr h2]
    exact congrArg Prod.fst h3

/-- A free generator of the group of the first solid torus: the core circle. -/
noncomputable def lowerBasis :
    FreeGroupBasis (Fin 1) (FundamentalGroup ↥cliffordLowerSide ⟨cliffordBase, cliffordBase.2.1⟩) :=
  (Casson.CliffordSplitting.exists_basis_of_bijective _
    (Casson.CliffordSplitting.bijective_winding_lower _)).choose

/-- A free generator of the group of the second solid torus: the core circle. -/
noncomputable def upperBasis :
    FreeGroupBasis (Fin 1) (FundamentalGroup ↥cliffordUpperSide ⟨cliffordBase, cliffordBase.2.2⟩) :=
  (Casson.CliffordSplitting.exists_basis_of_bijective _
    (Casson.CliffordSplitting.bijective_winding_upper _)).choose

theorem exponentSum_lowerBasis (k l : ℤ) (i : Fin 1) :
    Casson.IsCassonOrientation.exponentSum lowerBasis
      (FundamentalGroup.map (.inclusion inter_subset_left) cliffordBase (cliffordClass k l)) i =
      l := by
  rw [Subsingleton.elim i 0]
  exact ((Casson.CliffordSplitting.exists_basis_of_bijective _
    (Casson.CliffordSplitting.bijective_winding_lower _)).choose_spec _).trans
      (congrArg Multiplicative.toAdd (winding_cliffordClass k l).1)

theorem exponentSum_upperBasis (k l : ℤ) (i : Fin 1) :
    Casson.IsCassonOrientation.exponentSum upperBasis
      (FundamentalGroup.map (.inclusion inter_subset_right) cliffordBase (cliffordClass k l)) i =
      k := by
  rw [Subsingleton.elim i 0]
  exact ((Casson.CliffordSplitting.exists_basis_of_bijective _
    (Casson.CliffordSplitting.bijective_winding_upper _)).choose_spec _).trans
      (congrArg Multiplicative.toAdd (winding_cliffordClass k l).2)

end Published2.Clifford

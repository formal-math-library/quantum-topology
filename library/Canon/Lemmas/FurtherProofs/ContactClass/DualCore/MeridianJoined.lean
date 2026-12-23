/-
The boundary of a disc that ends at a knot, and the meridian.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Tube
import Canon.Lemmas.Topology.CircleDegree

/-!
# The boundary of a disc that ends at a knot is a meridian

A punctured disc that ends at the core of a tube gives an annulus between its boundary and a closed
curve in the tube.  If some map to the circle has degree one on the boundary, then this curve is
homotopic to the meridian.

## Main results

* `FurtherProofs.ContactClass.DualCore.IsCoreDisc.exists_isJoined_meridian`: the boundary of the
  disc is joined to the meridian, and a curve that is joined to a parallel to the parallel through
  the same point.
-/

open scoped Real unitInterval
open Set Filter Topology Function IsLocalCocycle

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-! ### Polar coordinates -/

namespace PuncturedDisc

/-- The point of the punctured disc with the given absolute value and direction. -/
def polar (a : Ioc (0 : ℝ) 1) (u : Circle) : PuncturedDisc :=
  ⟨(a : ℝ) * u, by simpa [abs_of_pos a.2.1, Circle.norm_coe] using a.2.2,
    mul_ne_zero (by exact_mod_cast a.2.1.ne') (Circle.coe_ne_zero u)⟩

/-- The absolute value of a point. -/
def abs (w : PuncturedDisc) : Ioc (0 : ℝ) 1 :=
  ⟨‖(w : ℂ)‖, norm_pos_iff.2 w.2.2, w.2.1⟩

/-- The direction of a point. -/
def dir (w : PuncturedDisc) : Circle :=
  ⟨w / ‖(w : ℂ)‖, mem_sphere_zero_iff_norm.2 (by simp [w.2.2])⟩

theorem norm_polar (a : Ioc (0 : ℝ) 1) (u : Circle) : ‖(polar a u : ℂ)‖ = a := by
  simp [polar, abs_of_pos a.2.1, Circle.norm_coe]

@[fun_prop]
theorem continuous_polar {Y : Type*} [TopologicalSpace Y] {a : Y → Ioc (0 : ℝ) 1} {u : Y → Circle}
    (ha : Continuous a) (hu : Continuous u) : Continuous fun y => polar (a y) (u y) :=
  Continuous.subtype_mk (by fun_prop) _

@[fun_prop]
theorem continuous_abs : Continuous abs :=
  Continuous.subtype_mk (by fun_prop) _

@[fun_prop]
theorem continuous_dir : Continuous dir :=
  Continuous.subtype_mk (continuous_subtype_val.div₀ (by fun_prop) fun w => by simp [w.2.2]) _

theorem polar_one_right (a : Ioc (0 : ℝ) 1) : polar a 1 = ofRadius a :=
  Subtype.ext (by simp [polar, ofRadius])

theorem polar_one_left (u : Circle) : polar ⟨1, by simp⟩ u = ofCircle u :=
  Subtype.ext (by simp [polar, ofCircle])

theorem polar_abs_dir (w : PuncturedDisc) : polar w.abs w.dir = w :=
  Subtype.ext (mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 w.2.2))

end PuncturedDisc

theorem radiusTo_zero (a : Ioc (0 : ℝ) 1) : radiusTo a 0 = ⟨1, by simp⟩ :=
  Subtype.ext (by simp [radiusTo])

theorem radiusTo_one (a : Ioc (0 : ℝ) 1) : radiusTo a 1 = a :=
  Subtype.ext (by simp [radiusTo])

@[fun_prop]
theorem continuous_radiusTo {Y : Type*} [TopologicalSpace Y] {a : Y → Ioc (0 : ℝ) 1} {t : Y → I}
    (ha : Continuous a) (ht : Continuous t) : Continuous fun y => radiusTo (a y) (t y) :=
  Continuous.subtype_mk (by fun_prop) _

variable {X : Type*} [TopologicalSpace X]

/-- The tube as a map of the product of the circle and the punctured disc. -/
theorem PuncturedTube.exists_circle (j : PuncturedTube X) :
    ∃ J : C(Circle × PuncturedDisc, X), ∀ t w, J (Circle.exp t, w) = j.toFun (t, w) := by
  have hq : IsQuotientMap (Circle.exp.prodMap (.id PuncturedDisc)) :=
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
      (Circle.exp.continuous.prodMap continuous_id) (Circle.exp_surjective.prodMap surjective_id)
  have hf : FactorsThrough (⟨j.toFun, j.continuous_toFun⟩ : C(ℝ × PuncturedDisc, X))
      (Circle.exp.prodMap (.id PuncturedDisc)) := by
    rintro ⟨t, w⟩ ⟨t', w'⟩ h
    obtain ⟨h1, rfl : w = w'⟩ := Prod.ext_iff.1 h
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 h1
    have hj : Periodic (fun t => j.toFun (t, w)) (2 * π) := fun t => j.periodic t w
    exact hj.int_mul k t'
  exact ⟨hq.lift _ hf, fun t w => DFunLike.congr_fun (hq.lift_comp _ hf) (t, w)⟩

/-- A closed curve in a tube is homotopic to a power of the meridian.  The parallel is carried
along the same segment. -/
theorem PuncturedTube.exists_annuli (j : PuncturedTube X) (w : C(Circle, ℝ × PuncturedDisc)) :
    ∃ (k : ℤ) (L H : C(Circle × I, X)),
      (∀ t, L (Circle.exp t, 0) = j.toFun ((w 1).1 + t, (w 1).2)) ∧
      (∀ t, L (Circle.exp t, 1) = j.toFun (t, .ofCircle 1)) ∧
      (∀ u, H (u, 0) = j.toFun (w u)) ∧ (∀ u, H (u, 1) = j.toFun (0, .ofCircle (u ^ k))) ∧
      ∀ t, L (1, t) = H (1, t) := by
  obtain ⟨J, hJ⟩ := j.exists_circle
  -- the direction is a power up to homotopy
  obtain ⟨k, φ, hφ⟩ : ∃ (k : ℤ) (φ : C(Circle, ℝ)), ∀ u,
      (w u).2.dir = u ^ k * Circle.exp (φ u) := by
    let g : C(Circle, Circle) := ⟨fun u => (w u).2.dir, by fun_prop⟩
    have hd := Circle.degree_zpow_mul_zpow g (.id _) 1 (-Circle.degree g)
    rw [Circle.degree_id, one_mul, mul_one, add_neg_cancel] at hd
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hd
    refine ⟨Circle.degree g, φ, fun u => ?_⟩
    rw [← hφ]
    simp [g, mul_comm]
  refine ⟨k, ⟨fun p => J (Circle.exp ((1 - p.2) * (w 1).1) * p.1,
      .polar (radiusTo (w 1).2.abs (σ p.2)) (Circle.exp ((1 - p.2) * φ 1))), by fun_prop⟩,
    ⟨fun p => J (Circle.exp ((1 - p.2) * (w p.1).1),
      .polar (radiusTo (w p.1).2.abs (σ p.2)) (p.1 ^ k * Circle.exp ((1 - p.2) * φ p.1))),
      by fun_prop⟩, fun t => ?_, fun t => ?_, fun u => ?_, fun u => ?_, fun t => ?_⟩
  · show J (Circle.exp ((1 - (0 : ℝ)) * (w 1).1) * Circle.exp t,
      .polar (radiusTo (w 1).2.abs (σ 0)) (Circle.exp ((1 - (0 : ℝ)) * φ 1))) = _
    have h1 := hφ 1
    rw [one_zpow, one_mul] at h1
    rw [sub_zero, one_mul, one_mul, unitInterval.symm_zero, radiusTo_one, ← Circle.exp_add, hJ,
      ← h1, PuncturedDisc.polar_abs_dir]
  · show J (Circle.exp ((1 - (1 : ℝ)) * (w 1).1) * Circle.exp t,
      .polar (radiusTo (w 1).2.abs (σ 1)) (Circle.exp ((1 - (1 : ℝ)) * φ 1))) = _
    rw [sub_self, zero_mul, zero_mul, Circle.exp_zero, one_mul, unitInterval.symm_one,
      radiusTo_zero, hJ, PuncturedDisc.polar_one_left]
  · show J (Circle.exp ((1 - (0 : ℝ)) * (w u).1),
      .polar (radiusTo (w u).2.abs (σ 0)) (u ^ k * Circle.exp ((1 - (0 : ℝ)) * φ u))) = _
    rw [sub_zero, one_mul, one_mul, unitInterval.symm_zero, radiusTo_one, ← hφ, hJ,
      PuncturedDisc.polar_abs_dir]
  · show J (Circle.exp ((1 - (1 : ℝ)) * (w u).1),
      .polar (radiusTo (w u).2.abs (σ 1)) (u ^ k * Circle.exp ((1 - (1 : ℝ)) * φ u))) = _
    rw [sub_self, zero_mul, zero_mul, hJ, Circle.exp_zero, mul_one, unitInterval.symm_one,
      radiusTo_zero, PuncturedDisc.polar_one_left]
  · show J (_ * 1, .polar _ _) = J (_, .polar _ (1 ^ k * _))
    rw [mul_one, one_zpow, one_mul]

/-! ### Annuli put together -/

/-- One segment after another. -/
def segmentTrans (d e : I → X) (t : I) : X :=
  if h : (t : ℝ) ≤ 1 / 2 then d ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
  else e ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

/-- The circle as the image of the real line with period one. -/
theorem exists_exp_two_pi_mul (u : Circle) : ∃ t : ℝ, Circle.exp (2 * π * t) = u := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  exact ⟨t / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

/-- An annulus is carried on. -/
theorem IsJoined.trans {γ : Circle → X} {l : ℝ → X} {d : I → X} (h : IsJoined γ l d)
    (L : C(Circle × I, X)) (hL : ∀ t : ℝ, L (Circle.exp (2 * π * t), 0) = l t) :
    IsJoined γ (fun t => L (Circle.exp (2 * π * t), 1)) (segmentTrans d fun t => L (1, t)) := by
  have key (G L : C(Circle × I, X)) (hGL : ∀ u, G (u, 1) = L (u, 0)) : ∃ K : C(Circle × I, X),
      (∀ u, K (u, 0) = G (u, 0)) ∧ (∀ u, K (u, 1) = L (u, 1)) ∧
        ∀ t, K (1, t) = segmentTrans (fun t => G (1, t)) (fun t => L (1, t)) t := by
    let G' : ContinuousMap.Homotopy (G.comp (.prodMk (.id _) (.const _ 0)))
        (G.comp (.prodMk (.id _) (.const _ 1))) :=
      { toContinuousMap := G.comp .prodSwap
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }
    let L' : ContinuousMap.Homotopy (G.comp (.prodMk (.id _) (.const _ 1)))
        (L.comp (.prodMk (.id _) (.const _ 1))) :=
      { toContinuousMap := L.comp .prodSwap
        map_zero_left := fun u => (hGL u).symm
        map_one_left := fun _ => rfl }
    exact ⟨(G'.trans L').toContinuousMap.comp .prodSwap, (G'.trans L').map_zero_left,
      (G'.trans L').map_one_left, fun t => ContinuousMap.Homotopy.trans_apply G' L' (t, 1)⟩
  obtain ⟨G, h0, hd, h1 | h1⟩ := h
  · obtain ⟨K, hK0, hK1, hK⟩ := key G L fun u => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_mul u
      exact (h1 t).trans (hL t).symm
    refine ⟨K, fun u => (hK0 u).trans (h0 u), fun t => ?_, .inl fun t => hK1 _⟩
    rw [hK, funext hd]
  · have hinv (t : ℝ) : (Circle.exp (2 * π * t))⁻¹ = Circle.exp (2 * π * -t) := by
      rw [mul_neg, Circle.exp_neg]
    obtain ⟨K, hK0, hK1, hK⟩ := key G (L.comp ⟨fun p => (p.1⁻¹, p.2), by fun_prop⟩) fun u => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_mul u
      exact (h1 t).trans ((hL (-t)).symm.trans (congrArg (fun v => L (v, 0)) (hinv t).symm))
    refine ⟨K, fun u => (hK0 u).trans (h0 u), fun t => ?_, .inr fun t =>
      (hK1 _).trans (congrArg (fun v => L (v, 1)) (hinv t))⟩
    rw [hK, funext hd]
    simp

/-- The direction of the curve at the end of an annulus is free. -/
theorem IsJoined.reverse {γ : Circle → X} {l : ℝ → X} {d : I → X} (h : IsJoined γ l d) :
    IsJoined γ (fun t => l (-t)) d := by
  obtain ⟨G, h0, hd, h1⟩ := h
  exact ⟨G, h0, hd, h1.symm.imp_right fun h1 t => (h1 t).trans (congrArg l (neg_neg t).symm)⟩

/-- The segment is carried on to a given point of the tube, and joins the boundary of the disc
to a meridian. -/
theorem IsCoreDisc.exists_isJoined_meridian {j : PuncturedTube X} {f : PuncturedDisc → X} {r : ℝ}
    {q : PuncturedDisc → ℝ × PuncturedDisc} (h : IsCoreDisc j f r q) {v : C(X, Circle)}
    {β : C(Circle, X)} (hβ : ∀ u, β u = f (.ofCircle u))
    (hv : (Circle.degree (v.comp β)).natAbs = 1) {s : Ioc (0 : ℝ) 1} (hs : (s : ℝ) < r)
    {γ : Circle → X}
    (hγ : IsJoined γ (fun t => j.toFun ((q (.ofRadius s)).1 + 2 * π * t, (q (.ofRadius s)).2))
      fun t => f (.ofRadius (radiusTo s t))) :
    ∃ d, IsJoined γ (fun t => j.toFun (2 * π * t, .ofCircle 1)) d ∧
      IsJoined β (fun t => j.toFun (0, .ofCircle (Circle.exp (2 * π * t)))) d := by
  obtain ⟨k, L, H, hL0, hL1, hH0, hH1, hLH⟩ := j.exists_annuli ⟨fun u => q (.polar s u),
    h.continuousOn.comp_continuous (by fun_prop) fun u => by
      rwa [Set.mem_ofPred_eq, PuncturedDisc.norm_polar]⟩
  have hL := hγ.trans L fun t => (hL0 _).trans (by rw [← PuncturedDisc.polar_one_right]; rfl)
  have hβ' : IsJoined β (fun t => f (.polar s (Circle.exp (2 * π * t))))
      fun t => f (.ofRadius (radiusTo s t)) := by
    refine ⟨⟨fun p => f (.polar (radiusTo s p.2) p.1), h.isClosedEmbedding.continuous.comp
      (by fun_prop)⟩, fun u => ?_, fun t => ?_, .inl fun t => ?_⟩
    · exact (congrArg f (by rw [radiusTo_zero, PuncturedDisc.polar_one_left])).trans (hβ u).symm
    · exact congrArg f (PuncturedDisc.polar_one_right _)
    · exact congrArg f (by rw [radiusTo_one])
  have hH := hβ'.trans H fun t =>
    (hH0 _).trans (h.apply_eq _ (by rwa [PuncturedDisc.norm_polar])).symm
  have hk : k.natAbs = 1 := by
    obtain ⟨G, hG0, -, hG⟩ := hH
    let m : C(Circle, Circle) := ⟨fun u => v (j.toFun (0, .polar ⟨1, by simp⟩ u)),
      v.continuous.comp (j.continuous_toFun.comp (by fun_prop))⟩
    have hhom : (v.comp β).Homotopic (v.comp (G.comp (.prodMk (.id _) (.const _ 1)))) :=
      ⟨{ toContinuousMap := v.comp (G.comp .prodSwap)
         map_zero_left := fun u => congrArg v (hG0 u)
         map_one_left := fun _ => rfl }⟩
    have hm (u : Circle) : v (H (u, 1)) = m (u ^ k) := by
      rw [hH1, ← PuncturedDisc.polar_one_left]
      rfl
    obtain ⟨k', hk', hGk⟩ : ∃ k' : ℤ, k'.natAbs = k.natAbs ∧ v.comp (G.comp
        (.prodMk (.id _) (.const _ 1))) = m.comp ⟨fun z => z ^ k', continuous_zpow k'⟩ := by
      rcases hG with hG | hG
      · refine ⟨k, rfl, ContinuousMap.ext fun u => ?_⟩
        obtain ⟨t, rfl⟩ := exists_exp_two_pi_mul u
        exact (congrArg v (hG t)).trans (hm _)
      · refine ⟨-k, Int.natAbs_neg k, ContinuousMap.ext fun u => ?_⟩
        obtain ⟨t, rfl⟩ := exists_exp_two_pi_mul u
        refine (congrArg v (hG t)).trans ((hm _).trans (congrArg m ?_))
        show _ = Circle.exp (2 * π * t) ^ (-k)
        rw [mul_neg, Circle.exp_neg, inv_zpow']
    rw [Circle.degree_eq_of_homotopic hhom, hGk, Circle.degree_comp, Circle.degree_zpow,
      Int.natAbs_mul, hk'] at hv
    exact Nat.eq_one_of_mul_eq_one_left hv
  refine ⟨_, by simpa only [hL1] using hL, ?_⟩
  rw [funext hLH]
  rcases Int.natAbs_eq_iff.1 hk with rfl | rfl
  · simpa [hH1] using hH
  · simpa [hH1] using hH.reverse

end FurtherProofs.ContactClass.DualCore

end

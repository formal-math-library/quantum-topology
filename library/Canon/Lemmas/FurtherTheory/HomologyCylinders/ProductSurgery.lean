/-
Surgery on the product along a Y-clasper with independent leaves.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.Clasper.LeafLoops
import Canon.Lemmas.FurtherTheory.HomologyCylinders.LeafTransport
import Canon.Lemmas.FurtherTheory.HomologyCylinders.LeafWall
import Canon.Lemmas.FurtherTheory.HomologyCylinders.PlanarClasper

/-!
# A Y-surgery on the product that changes representations

In genus three and more the standard surface contains a disc with three holes whose boundary curves
are independent.  Surgery on the product along the flat Y-clasper in the thickened disc has a result
over which the transports of the bottom and of the top differ by a central twist: along some loop
the twist is the commutator of two given elements of a group of class two.

## Main results

* `FurtherTheory.HomologyCylinders.winding_surfaceWall`: the wall meets a loop once.
* `FurtherTheory.HomologyCylinders.exists_productSurgery`: the surgery.
-/

open Set Metric Topology Clasper FiniteTypeFoundations
open FundamentalGroup (circleLoop)
open StatementNotions.NullType (windingTransport)
open scoped commutatorElement IsMulCommutative

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ}

/-- The wall is constant along the parallels of the leaves, far from the core. -/
theorem exists_leafWall_leafPoint {h : ℝ} (hh : h = 2 ∨ h = -2) (i : Fin 3) :
    ∃ c, ∀ z, leafWall (h, leafPoint i z) = c := by
  rcases hh with rfl | rfl
  · by_cases hi : i = 0
    · subst hi
      refine ⟨Circle.exp (2 * Real.pi * max 0 (min 1 (7 / 10))), fun z => ?_⟩
      have h0 : slotDir 0 = 1 := by simp [slotDir_eq_cases]
      have e1 : leafPoint 0 z - 21 / 5 = -(((2 + 1 / 20 : ℝ) : ℂ) * z) := by
        rw [leafPoint, h0]
        ring
      have hn : ‖((2 + 1 / 20 : ℝ) : ℂ) * z‖ = 2 + 1 / 20 := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
        norm_num
      have h1 := (abs_le.1 (Complex.abs_im_le_norm ((leafPoint 0 z - 21 / 5) ^ 3))).2
      rw [norm_pow, e1, norm_neg, hn] at h1
      have hre : (Complex.I * coreLevel (stdFlip false (2, leafPoint 0 z))).re =
          -(2 - ((leafPoint 0 z - 21 / 5) ^ 3).im / 32) := by
        simp [coreLevel_stdFlip]
      have him : (Complex.I * coreLevel (stdFlip false (2, leafPoint 0 z))).im = 1 / 20 := by
        simp only [coreLevel_stdFlip, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_add, e1, norm_neg, hn]
        norm_num
      have h2 : 1 ≤ 2 - ((leafPoint 0 z - 21 / 5) ^ 3).im / 32 := by
        rw [e1]
        norm_num at h1 ⊢
        linarith
      rw [leafWall, wedgeCollapse, if_pos (by rw [hre]; linarith), him, hre, neg_neg,
        min_eq_left h2]
      norm_num
    · refine ⟨1, fun z => leafWall_eq_one ?_⟩
      have h1 := slotDir_re_of_ne_zero hi
      have h2 := (abs_le.1 ((Complex.abs_re_le_norm (slotDir i * z)).trans_eq (by
        rw [norm_mul, norm_slotDir, Circle.norm_coe, one_mul]))).1
      have e1 : 21 / 5 - leafPoint i z = ((21 / 5 : ℝ) : ℂ) - ((21 / 5 : ℝ) : ℂ) * slotDir i +
          ((2 + 1 / 20 : ℝ) : ℂ) * (slotDir i * z) := by
        rw [leafPoint]
        push_cast
        ring
      have h3 := Complex.re_le_norm (21 / 5 - leafPoint i z)
      rw [norm_sub_rev, e1, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.ofReal_re, h1] at h3
      exact le_trans (by linarith) (le_abs_self _)
  · exact ⟨1, fun z => leafWall_eq_one_of_le (by norm_num)⟩

/-- The wall at a point of the surface that is placed by `e` if it lies over the disc. -/
theorem surfaceWall_of_section {X : Type*} [TopologicalSpace X] {e : ℂ → X} {r : C(X, ℂ)} {s : ℝ}
    (hre : ∀ ζ ∈ threeHoledDisc, r (e ζ) = ζ) {q : X} (hq : r q ∈ threeHoledDisc → q = e (r q))
    (h : Icc (-1 : ℝ) 1) : surfaceWall e r s (q, h) = leafWall (2 * (s * h), r q) := by
  by_cases hd : r q ∈ threeHoledDisc
  · have h1 := surfaceWall_apply (s := s) hre hd h
    rwa [← hq hd] at h1
  · have h1 : leafWall (2 * (s * h), r q) = 1 := leafWall_eq_one (not_lt.1 fun h' =>
      hd (wallRing_subset (show r q ∈ wallRing from le_of_lt h')))
    rw [h1, surfaceWall_eq_one]
    rintro ⟨ζ, hζ, rfl⟩
    exact hd ((hre ζ hζ).symm ▸ hζ)

/-- **The winding of the wall** along a loop which leaves the disc with three holes through the ring
of the wall once, at a height far above or far below the core. -/
theorem winding_surfaceWall {X : Type*} [TopologicalSpace X] {e : ℂ → X} {r : C(X, ℂ)} {s : ℝ}
    (hre : ∀ ζ ∈ threeHoledDisc, r (e ζ) = ζ) {b c : X} {u : Path b c} {v : Path c b}
    (hu : ∀ s, r (u s) = rayPoint g s) (hue : ∀ s, r (u s) ∈ threeHoledDisc → u s = e (r (u s)))
    (hve : ∀ s, v s ∉ e '' threeHoledDisc) {F : C(X, Circle)} {h : Icc (-1 : ℝ) 1}
    (hF : ∀ q, F q = (surfaceWall e r s (q, h))⁻¹) {m : ℤ}
    (hm : s * h = 1 ∧ m = -1 ∨ s * h = -1 ∧ m = 0) :
    (PathTransport.winding F).toFun (u.trans v) = Multiplicative.ofAdd m := by
  have hFu : ∀ t, F (u t) = (leafWall (2 * (s * h), r (u t)))⁻¹ := fun t => by
    rw [hF, surfaceWall_of_section hre (hue t)]
  rw [PathTransport.map_trans, PathTransport.winding_eq_one F v fun q => by
    rw [hF, surfaceWall_eq_one (hve q), inv_one], mul_one]
  rcases hm with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · have h0 : rayPoint g 0 = 28 / 5 := by simp [rayPoint]
    have h1 : 12 ≤ rayPoint g 1 := by simp [rayPoint, discRadius]
    refine (PathTransport.winding_of_lift F u
      (c := fun t => -max 0 (min 1 ((8 * (rayPoint g t - 31 / 5) + 1) / 2)))
      (by unfold rayPoint; fun_prop) (m := 0) (n := -1) (fun t => ?_) ?_ ?_).trans rfl
    · rw [hFu, hs, mul_one, hu, leafWall_ray (by linarith [(rayPoint_mem g t).1]), mul_neg,
        Circle.exp_neg]
    · rw [h0, min_eq_right (by norm_num), max_eq_left (by norm_num)]
      simp
    · rw [min_eq_left (by linarith), max_eq_right one_pos.le]
      simp
  · exact PathTransport.winding_eq_one F u fun t => by
      rw [hFu, hs, leafWall_eq_one_of_le (by norm_num), inv_one]

/-- Multiplying a path transport by powers of a central element, with the windings of two functions
as exponents. -/
theorem exists_central_pow {X H : Type*} [TopologicalSpace X] [Group H] (τ : PathTransport X H)
    (Φ Φ' : C(X, Circle)) {c : H} (hc : c ∈ Subgroup.center H) (m n : ℤ) :
    ∃ ρ : PathTransport X H, ∀ {a b : X} (p : Path a b), ρ.toFun p = τ.toFun p *
      c ^ (m * ((PathTransport.winding Φ).toFun p).toAdd +
        n * ((PathTransport.winding Φ').toFun p).toAdd) := by
  obtain ⟨ρ, hρ⟩ := PathTransport.exists_central τ ![Φ, Φ']
    ![(⟨c, hc⟩ : Subgroup.center H) ^ m, ⟨c, hc⟩ ^ n]
  refine ⟨ρ, fun p => (hρ p).trans (congrArg (τ.toFun p * ·) ?_)⟩
  have h1 : (windingTransport ![(⟨c, hc⟩ : Subgroup.center H) ^ m, ⟨c, hc⟩ ^ n] ![Φ, Φ']).toFun p =
      ∏ i, (![(⟨c, hc⟩ : Subgroup.center H) ^ m, ⟨c, hc⟩ ^ n] i) ^
        ((PathTransport.winding (![Φ, Φ'] i)).toFun p).toAdd := rfl
  rw [h1, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← zpow_mul, ← zpow_add]
  rfl

/-- **A Y-surgery on the product** that adds commutators to the representations of class two: the
transports `τ n` of the bottom and `τ (n + 1)` of the top extend together over the result, and along
some loop `τ n` is the `n`-th power of a given commutator. -/
theorem exists_productSurgery (hg : 3 ≤ g) :
    ∃ N : Cobordism g g, (Cobordism.identity g).IsYGraphSurgery N ∧
      ∀ (H : Type) [Group H] (_ : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1) (x y : H),
        ∃ (τ : ℤ → PathTransport (standardSurface g) H) (p : standardSurface g) (w : Path p p),
          (∀ n, ∃ t : PathTransport N.carrier H,
            t.comap N.bottom = τ n ∧ t.comap N.top = τ (n + 1)) ∧
          ∀ n, (τ n).toFun w = ⁅x, y⁆ ^ n := by
  obtain ⟨e, r, b, c, u, v, he, hre, hr, hu, hue, hv, hve⟩ := exists_planarPart hg
  have hec : ContinuousOn e threeHoledDisc :=
    continuousOn_iff_continuous_domRestrict.2 he.continuous
  let ψ : ℝ × ℂ → (Cobordism.identity g).carrier := fun p =>
    (e p.2, projIcc (-1 : ℝ) 1 (by norm_num) (p.1 / 2))
  have hval : ∀ a : ℝ, |a| ≤ 1 → (projIcc (-1 : ℝ) 1 (by norm_num) a : ℝ) = a := fun a ha => by
    rw [projIcc_of_mem _ (abs_le.1 ha)]
  have hψ : ContinuousOn ψ (planarSlab threeHoledDisc) :=
    (hec.comp continuousOn_snd fun p hp => hp.2).prodMk
      (continuous_projIcc.comp (continuous_fst.div_const 2)).continuousOn
  have hψi : InjOn ψ (planarSlab threeHoledDisc) := fun a ha b hb h => by
    have h1 := congrArg r (congrArg Prod.fst h)
    have h2 := congrArg (Subtype.val ∘ Prod.snd) h
    have h3 : ∀ q ∈ planarSlab threeHoledDisc, |q.1 / 2| ≤ 1 := fun q hq => by
      rw [abs_le]
      constructor <;> linarith [hq.1.1, hq.1.2]
    refine Prod.ext ?_ ((hre _ ha.2).symm.trans (h1.trans (hre _ hb.2)))
    have h4 : a.1 / 2 = b.1 / 2 := (hval _ (h3 a ha)).symm.trans (h2.trans (hval _ (h3 b hb)))
    linarith
  obtain ⟨s, N, hs, hN, hY⟩ :=
    exists_planarY (Cobordism.identity g) isConnected_threeHoledDisc hψ hψi
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hmap : ∀ p ∈ planarSlab threeHoledDisc,
      surfaceWall e r s (planarMap ψ s p) = leafWall p := fun p hp => by
    refine (surfaceWall_apply hre hp.2 _).trans ?_
    rw [hval _ ?_]
    · rw [show 2 * (s * (s * p.1 / 2)) = p.1 by linear_combination p.1 * hss]
    · have := abs_lt.2 hp.1
      rw [abs_div, abs_mul, hs1, one_mul, abs_two]
      linarith
  have hslab : ∀ q, stdFlip false (stdTube (q, 0)) ∈ planarSlab threeHoledDisc := fun q => by
    have h := flatYChart_mem_planarSlab (.inl 0) (stdTube_mem_leafDomain_of_norm_le_two q
      (w := 0) (by simp)).1
    have h1 : flatYChart (.inl 0) (stdTube (q, 0)) =
      slotRot 0 (stdFlip false (stdTube (q, 0))) := rfl
    rwa [h1, slotRot_zero] at h
  obtain ⟨Ψ₀, hΨ₀, hN'⟩ := hY (fun y => (surfaceWall e r s y)⁻¹)
    ((continuousOn_surfaceWall he hre).mono fun y hy ζ hζ hζy h0 => by
      obtain ⟨q, hq⟩ := exists_eq_stdTube_of_coreLevel_eq_zero h0
      have h1 := hslab q
      rw [← hq, stdFlip_false_involutive] at h1
      refine hy q ?_
      rw [← hq, stdFlip_false_involutive]
      have h2 : s * (2 * (s * (y.2 : ℝ))) / 2 = y.2 := by linear_combination (y.2 : ℝ) * hss
      refine Prod.ext hζy (Subtype.ext ((hval _ ?_).trans h2))
      exact (congrArg abs h2).trans_le (abs_le.2 y.2.2)).inv
    fun i f hf => by
      have hf' : ∀ z : Circle, f z = (leafWall (slotRot i (stdTube ((z : ℂ).arg, 1))))⁻¹ :=
        fun z => (hf z).trans (congrArg (·⁻¹) (hmap _ (flatYChart_mem_planarSlab (.inr (.inr 0))
          (slotRot_stdTube_mem_chartDomain_of_norm_le_two (.inr (.inr (0, i))) _ (by simp)))))
      split_ifs with h
      · subst h
        let f' : C(Circle, Circle) := ⟨fun z => (f z)⁻¹, f.continuous.inv⟩
        have h1 := degree_leafWall_node f' fun z => by
          show (f z)⁻¹ = _
          rw [hf', inv_inv, slotRot_zero]
        have h2 := Circle.degree_zpow_mul_zpow f' f' (-1) 0
        rw [h1] at h2
        exact (congrArg Circle.degree (ContinuousMap.ext fun z => by simp [f'])).trans h2
      · have h1 : f = ContinuousMap.const _ 1 := ContinuousMap.ext fun z => by
          rw [hf', leafWall_slotRot h, inv_one]
          rfl
        rw [h1, Circle.degree_const]
  refine ⟨N, hN, fun H _ hH x y => ?_⟩
  have hc : ⁅x, y⁆ ∈ Subgroup.center H := Subgroup.mem_center_iff.2 fun z =>
    (commutatorElement_eq_one_iff_mul_comm.1 (hH x y z)).symm
  obtain ⟨τ, hτ, hτ'⟩ := exists_leafTransport r hr (a := ![1, x⁻¹, y⁻¹]) rfl
  let E := Ψ₀.comp (modelTop g g)
  let E' := Ψ₀.comp (modelBottom g g)
  have hE : ∀ q, E q = (surfaceWall e r s (q, ⟨1, by norm_num⟩))⁻¹ := fun q =>
    (hΨ₀ _).trans (congrArg (fun y => (surfaceWall e r s y)⁻¹) (productParam_top q))
  have hE' : ∀ q, E' q = (surfaceWall e r s (q, ⟨-1, by norm_num⟩))⁻¹ := fun q =>
    (hΨ₀ _).trans (congrArg (fun y => (surfaceWall e r s y)⁻¹) (productParam_bottom q))
  choose ρ hρ using exists_central_pow τ E E' hc
  -- the representations of the product, with the given values on the leaves
  have hplace : ∀ i (z : Circle), (slotRot i (stdFlip false (stdTube ((z : ℂ).arg, 1)))).2 =
      leafPoint i z ∧ leafPoint i z ∈ threeHoledDisc := fun i z => by
    have h1 : (slotRot i (stdFlip false (stdTube ((z : ℂ).arg, 1)))).2 = leafPoint i z := by
      rw [stdTube_arg, leafPoint]
      simp only [slotRot, stdFlip, Complex.one_re, Bool.false_eq_true, if_false]
      ring
    exact ⟨h1, h1 ▸ (flatYChart_mem_planarSlab (.inl i)
      (stdTube_mem_leafDomain_of_norm_le_two _ (by simp)).1).2⟩
  have hdeg : ∀ (F : C(standardSurface g, Circle)) (h : Icc (-1 : ℝ) 1),
      (∀ q, F q = (surfaceWall e r s (q, h))⁻¹) → (h : ℝ) = 1 ∨ (h : ℝ) = -1 →
        ∀ i (ℓ : C(Circle, standardSurface g)), (∀ z, ℓ z = e (leafPoint i z)) →
          Circle.degree (F.comp ℓ) = 0 := fun F h hF hh i ℓ hℓ => by
    obtain ⟨c, hc⟩ := exists_leafWall_leafPoint (h := 2 * (s * h)) (by
      rcases hs with rfl | rfl <;> rcases hh with hh | hh <;> rw [hh] <;> norm_num) i
    have h1 : F.comp ℓ = ContinuousMap.const _ c⁻¹ := ContinuousMap.ext fun z => by
      show F (ℓ z) = c⁻¹
      rw [hF, hℓ, surfaceWall_apply hre (hplace i z).2, hc]
    rw [h1, Circle.degree_const]
  have hleaf : ∀ (m n : ℤ) i (ℓ : C(Circle, (Cobordism.identity g).carrier)),
      (∀ z : Circle, ℓ z = planarMap ψ s (slotRot i (stdFlip false (stdTube ((z : ℂ).arg, 1))))) →
        ((ρ m n).comap ContinuousMap.fst).toFun (circleLoop ℓ) = ![1, x, y] i := by
    intro m n i ℓ hℓ
    let ℓ' : C(Circle, standardSurface g) := ContinuousMap.fst.comp ℓ
    have hℓ' : ∀ z, ℓ' z = e (leafPoint i z) := fun z =>
      (congrArg Prod.fst (hℓ z)).trans (congrArg e (hplace i z).1)
    have h0 : ((ρ m n).comap ContinuousMap.fst).toFun (circleLoop ℓ) =
        (ρ m n).toFun (circleLoop ℓ') := PathTransport.toFun_congr _ _ _ fun _ => rfl
    rw [h0, hρ, PathTransport.winding_circleLoop, PathTransport.winding_circleLoop,
      hdeg E _ hE (.inl rfl) i ℓ' hℓ', hdeg E' _ hE' (.inr rfl) i ℓ' hℓ',
      hτ i ℓ' fun z => by rw [hℓ', hre _ (hplace i z).2]]
    fin_cases i <;> simp
  have hends : ∀ n : ℤ, ∃ t : PathTransport N.carrier H,
      t.comap N.bottom = ρ n (-n) ∧ t.comap N.top = ρ (n + 1) (-(n + 1)) := fun n => by
    obtain ⟨t', ht'⟩ := hN' H hH ((ρ n (-(n + 1))).comap ContinuousMap.fst) ![1, x, y]
      (hleaf _ _) rfl
    -- the values on the two ends
    have h1 : ∀ {j : C(standardSurface g, modelSurface g g)}, (∀ q, (productParam g (j q)).1 = q) →
        ∀ {a b : standardSurface g} (p : Path a b), (t'.comap N.param).toFun (p.map j.continuous) =
          τ.toFun p * ⁅x, y⁆ ^ (n * ((PathTransport.winding E).toFun p).toAdd +
            -(n + 1) * ((PathTransport.winding E').toFun p).toAdd +
              ((PathTransport.winding (Ψ₀.comp j)).toFun p).toAdd) := fun {j} hj a b p => by
      refine (ht' _).trans ?_
      have h1 := (ρ n (-(n + 1))).toFun_congr (((p.map j.continuous).map
        (productParam g).continuous).map ContinuousMap.fst.continuous) p fun t => hj (p t)
      have h2 : (PathTransport.winding Ψ₀).toFun (p.map j.continuous) =
          (PathTransport.winding (Ψ₀.comp j)).toFun p :=
        PathTransport.winding_congr _ _ _ _ fun _ => rfl
      rw [h2]
      refine (congrArg (· * _) (h1.trans (hρ _ _ p))).trans ?_
      rw [mul_assoc]
      exact congrArg _ (zpow_add ⁅x, y⁆ _ _).symm
    refine ⟨t', PathTransport.ext' fun p => ?_, PathTransport.ext' fun p => ?_⟩
    · refine (h1 (fun q => congrArg Prod.fst (productParam_bottom q)) p).trans ?_
      rw [hρ]
      congr 2
      show _ + ((PathTransport.winding E').toFun p).toAdd = _
      ring
    · refine (h1 (fun q => congrArg Prod.fst (productParam_top q)) p).trans ?_
      rw [hρ]
      congr 2
      show _ + ((PathTransport.winding E).toFun p).toAdd = _
      ring
  have hτw : τ.toFun (u.trans v) = 1 := by
    have h0 : ∀ t, 0 ≤ rayPoint g t := fun t => by linarith [(rayPoint_mem g t).1]
    rw [τ.map_trans, hτ' u fun t => ⟨_, h0 t, hu t⟩, hτ' v fun t => ⟨_, h0 _, hv t⟩, mul_one]
  rcases hs with rfl | rfl
  · have h1 := winding_surfaceWall hre hu hue hve hE (m := -1) (.inl ⟨by norm_num, rfl⟩)
    have h2 := winding_surfaceWall hre hu hue hve hE' (m := 0) (.inr ⟨by norm_num, rfl⟩)
    refine ⟨fun n => ρ n (-n), b, (u.trans v).symm, hends, fun n => ?_⟩
    rw [PathTransport.toFun_symm, hρ, hτw, h1, h2]
    simp
  · have h1 := winding_surfaceWall hre hu hue hve hE (m := 0) (.inr ⟨by norm_num, rfl⟩)
    have h2 := winding_surfaceWall hre hu hue hve hE' (m := -1) (.inl ⟨by norm_num, rfl⟩)
    refine ⟨fun n => ρ n (-n), b, u.trans v, hends, fun n => ?_⟩
    rw [hρ, hτw, h1, h2]
    simp

end FurtherTheory.HomologyCylinders

end

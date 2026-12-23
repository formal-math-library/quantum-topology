/-
The classes of simple essential curves on a charted cusp torus.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspChart
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.FrameCoords
import Canon.Lemmas.SpineCalculus.CuspTorus
import Canon.Lemmas.Topology.PeriodicCurve

/-!
# Simple essential curves on a cusp torus

In a chart of a cusp torus a loop that represents a curve lifts to a path whose displacement is
its translation, a factor times the pairing with the side vectors of a decoration.  If that is
zero the curve is null-homotopic.  If the class is a proper multiple, the lift of the curve meets
its translate by the fraction, so the curve is not simple.

## Main results

* `TuraevViro.GluedTetrahedra.IsCuspChart.translation_ne_zero`: the translation is not zero.
* `TuraevViro.GluedTetrahedra.IsCuspChart.exists_dual`: a cycle meets the loop once.
-/

noncomputable section

open Finset Equiv Topology
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra.IsCuspChart

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ} {h : T.Cusp}
  {Λ : AddSubgroup ℂ} {q : C(ℂ, ↥(T.cuspTorus h))} {P : T.Tet → Fin 4 → Fin 4 → ℂ}
  {Φ : T.Tet → Fin 4 → (Fin 4 → ℝ) → ℂ}

/-- The middles of the crossed sides move by the translation of the loop. -/
theorem sum_middle_eq (hc : T.IsCuspChart z h Λ q P Φ) (D : T.Decoration) {κ : ℂ}
    (hκ : ∀ t a b c, T.cuspAt t a = h → a ≠ b → a ≠ c →
      P t a b - P t a c = κ * D.sideLen t a b c)
    (L : T.CuspLoop) (hL : T.cuspAt (L.step 0).1 ((L.step 0).2 0) = h) :
    ∑ i, (Φ (L.step i).1 ((L.step i).2 0) (sideMiddle ((L.step i).2 0) ((L.step i).2 3)) -
      Φ (L.step i).1 ((L.step i).2 0) (sideMiddle ((L.step i).2 0) ((L.step i).2 2))) =
      κ * T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) := by
  have hcusp : ∀ i, T.cuspAt (L.step i).1 ((L.step i).2 0) = h := fun i =>
    (cuspAt_step L i).trans hL
  let sh : Fin (L.n + 1) → ℂ := fun i =>
    middleShift P Φ (L.step i).1 ((L.step i).2 0) ((L.step i).2 2)
  have hnext : ∀ i, middleShift P Φ (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) = sh (i + 1) :=
      by
    intro i
    have e := L.tet_step_succ i
    show _ = middleShift P Φ _ _ _
    have e1 : (L.step (i + 1)).1 = (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 :=
        congrArg Prod.fst e
    have e2 : (L.step (i + 1)).2 2 = (T.neighbourSide (L.step i).1 ((L.step i).2 3)).2 :=
        congrArg Prod.snd e
    rw [L.vertex_step_succ i, e1, e2]
    exact (hc.middle_glue ((L.step i).2.injective.ne (by decide)) (hcusp i)).1.symm
  have hterm : ∀ i, Φ (L.step i).1 ((L.step i).2 0) (sideMiddle ((L.step i).2 0) ((L.step i).2 3)) -
      Φ (L.step i).1 ((L.step i).2 0) (sideMiddle ((L.step i).2 0) ((L.step i).2 2)) =
      sh (i + 1) - sh i +
        κ / 2 * D.sideLen (L.step i).1 ((L.step i).2 0) ((L.step i).2 2) ((L.step i).2 3) := by
    intro i
    have e2 := sum_erase_erase (L.step i).2 (P (L.step i).1 ((L.step i).2 0))
    have e3 := sum_erase_erase ((L.step i).2 * swap 2 3) (P (L.step i).1 ((L.step i).2 0))
    simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 2 = 3 by decide,
      show swap (2 : Fin 4) 3 3 = 2 by decide] at e3
    have ek := hκ (L.step i).1 ((L.step i).2 0) ((L.step i).2 2) ((L.step i).2 3) (hcusp i)
      ((L.step i).2.injective.ne (by decide)) ((L.step i).2.injective.ne (by decide))
    rw [← hnext i]
    simp only [sh, middleShift, e2, e3]
    linear_combination ek / 2
  simp only [hterm, sum_add_distrib, sum_sub_distrib]
  rw [show ∑ i, sh (i + 1) = ∑ i, sh i from Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) sh,
    sub_self, zero_add, ← mul_sum, D.cuspPairing_sideVec_loopFlux L]
  ring

/-- **A lift of a represented curve** moves by the translation of the loop. -/
theorem exists_curveLift (hI : ∀ t a, T.ideal t a) (hc : T.IsCuspChart z h Λ q P Φ)
    (D : T.Decoration) {κ : ℂ}
    (hκ : ∀ t a b c, T.cuspAt t a = h → a ≠ b → a ≠ c →
      P t a b - P t a c = κ * D.sideLen t a b c)
    (L : T.CuspLoop) (hL : T.cuspAt (L.step 0).1 ((L.step 0).2 0) = h) {μ : C(Circle, M)}
    (hμT : ∀ θ, μ θ ∈ T.cuspTorus h) (hrep : L.Represents μ) :
    ∃ g : C(ℝ, ℂ), (∀ s, g (s + 1) = g s + κ *
        T.cuspPairing D.sideVec (T.complexFlux (loopFlux L))) ∧
      ∀ s, (q (g s) : M) = μ (Circle.exp (2 * Real.pi * s)) := by
  have := hc.discrete
  obtain ⟨x, γ, c, hγ, hcγ, ⟨F⟩⟩ := SpineCalculus.exists_realization_of_represents hrep
  have hF : ∀ p : I × Circle, F p ∈ T.cuspTorus h :=
    IdealDeveloping.forall_mem_cuspTorus hI F.toHomotopy.toContinuousMap
      (fun p => F.prop' p.1 p.2) (x₀ := ((1 : I), (1 : Circle)))
      (by rw [show F.toHomotopy.toContinuousMap (1, 1) = μ 1 from F.apply_one 1]; exact hμT 1)
  let ff : C(ℝ × ℝ, ↥(T.cuspTorus h)) :=
    ⟨fun p => ⟨F (Set.projIcc 0 1 zero_le_one p.1, Circle.exp (2 * Real.pi * p.2)), hF _⟩,
      by fun_prop⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := hc.covering.existsUnique_continuousMap_lifts ff (0, 0)
    (Function.surjInv hc.surjective (ff (0, 0))) (Function.surjInv_eq hc.surjective _)
  have hGq : ∀ p, q (G p) = ff p := fun p => congrFun hG p
  have hper : ∀ p : ℝ × ℝ, G (p.1, p.2 + 1) - G p ∈ Λ := fun p => (hc.eq_iff _ _).1 (by
    rw [hGq, hGq]
    refine Subtype.ext ?_
    show F _ = F _
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
  have hconst : ∀ p : ℝ × ℝ, G (p.1, p.2 + 1) - G p = G (0, 0 + 1) - G (0, 0) := fun p =>
    congrArg Subtype.val (PreconnectedSpace.constant inferInstance
      (f := fun p => (⟨_, hper p⟩ : Λ)) (Continuous.subtype_mk (by fun_prop) _) (x := p)
      (y := ((0 : ℝ), (0 : ℝ))))
  -- the steps of the loop
  have hN : (0 : ℝ) < L.n + 1 := by positivity
  have hseg : ∀ i : Fin (L.n + 1), G (0, ((i : ℕ) + 1) / (L.n + 1)) - G (0, (i : ℕ) / (L.n + 1)) =
      Φ (L.step i).1 ((L.step i).2 0) (sideMiddle ((L.step i).2 0) ((L.step i).2 3)) -
        Φ (L.step i).1 ((L.step i).2 0) (sideMiddle ((L.step i).2 0) ((L.step i).2 2)) := by
    intro i
    set π := (L.step i).2 with hπ
    have hh : T.cuspAt (L.step i).1 (π 0) = h := (cuspAt_step L i).trans hL
    have ha : ∀ s : I, CuspLoop.segmentPoint π s (π 0) = 2 / 3 := fun s => by
      simp [CuspLoop.segmentPoint]
    have hmem : ∀ s : I, G (0, ((i : ℕ) + (s : ℝ)) / (L.n + 1)) -
        Φ (L.step i).1 (π 0) (CuspLoop.segmentPoint π s) ∈ Λ := by
      intro s
      refine (hc.eq_iff _ _).1 (Subtype.ext ?_)
      rw [hGq, hc.apply_chart _ _ ⟨_, CuspLoop.segmentPoint_mem π s _⟩ hh (ha s)]
      set u := ((i : ℕ) + (s : ℝ)) / (L.n + 1) with hu
      have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := by
        have := s.2.1
        have := s.2.2
        have hi : ((i : ℕ) : ℝ) + 1 ≤ L.n + 1 := by exact_mod_cast i.isLt
        exact ⟨by positivity, (div_le_one hN).2 (by linarith)⟩
      show F (Set.projIcc 0 1 zero_le_one 0, Circle.exp (2 * Real.pi * u)) = _
      rw [Set.projIcc_left, show (⟨0, Set.left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl,
        F.apply_zero, hcγ ⟨u, hu01⟩, ← γ.extend_apply hu01, hu, hγ i s]
      rfl
    have hcont : Continuous fun s : I => (⟨_, hmem s⟩ : Λ) := by
      refine Continuous.subtype_mk (Continuous.sub (by fun_prop) ?_) _
      refine (hc.continuousOn _ _ hh).comp_continuous (continuous_pi fun a => ?_)
        fun s => ⟨CuspLoop.segmentPoint_mem π s _, ha s⟩
      obtain ⟨y, rfl⟩ := π.surjective a
      simp only [CuspLoop.segmentPoint, Function.comp_apply, Equiv.symm_apply_apply]
      fin_cases y <;> simp <;> fun_prop
    have e := congrArg Subtype.val
      (PreconnectedSpace.constant inferInstance hcont (x := (1 : I)) (y := (0 : I)))
    simp only [segmentPoint_one, segmentPoint_zero, Set.Icc.coe_one, Set.Icc.coe_zero,
      add_zero] at e
    linear_combination e
  have htotal : G (0, 0 + 1) - G (0, 0) =
      κ * T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) := by
    rw [← hc.sum_middle_eq D hκ L hL, ← sum_congr rfl fun i _ => hseg i,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => G (0, ((i : ℝ) + 1) / (L.n + 1)) -
        G (0, (i : ℝ) / (L.n + 1)))]
    have := sum_range_sub (fun i : ℕ => G (0, (i : ℝ) / (L.n + 1))) (L.n + 1)
    push_cast at this
    rw [this, div_self hN.ne', zero_div, zero_add]
  refine ⟨⟨fun s => G (1, s), by fun_prop⟩, fun s => ?_, fun s => ?_⟩
  · show G (1, s + 1) = G (1, s) + _
    linear_combination hconst (1, s) + htotal
  · show (q (G (1, s)) : M) = _
    rw [hGq]
    show F (Set.projIcc 0 1 zero_le_one 1, _) = _
    rw [Set.projIcc_right]
    exact F.apply_one _

/-- **The translation of an essential curve is not zero.** -/
theorem translation_ne_zero (hI : ∀ t a, T.ideal t a) (hc : T.IsCuspChart z h Λ q P Φ)
    (D : T.Decoration) (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2))
    (L : T.CuspLoop) (hL : T.cuspAt (L.step 0).1 ((L.step 0).2 0) = h) {μ : C(Circle, M)}
    (hμT : ∀ θ, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, l θ ∈ T.cuspTorus h)
    (hrep : L.Represents μ) :
    T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) ≠ 0 := by
  intro h0
  obtain ⟨κ, -, hκ⟩ := hc.exists_factor D hz
  obtain ⟨g, hper, hg⟩ := hc.exists_curveLift hI D hκ L hL hμT hrep
  simp only [h0, mul_zero, add_zero] at hper
  have hq : IsQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective).comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isQuotientMap
  let e : C(ℝ, Circle) := ⟨fun s => Circle.exp (2 * Real.pi * s), by fun_prop⟩
  have he : IsQuotientMap e := hq
  have hfac : Function.FactorsThrough g e := fun s s' hss => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hss
    have : s = s' + (m : ℝ) * 1 := by
      have := Real.pi_pos
      nlinarith
    rw [this]
    exact Function.Periodic.int_mul hper m s'
  set g' := he.lift g hfac
  have hg' : ∀ s, g' (e s) = g s :=
      fun s => congrFun (congrArg DFunLike.coe (he.lift_comp g hfac)) s
  have hμ : ∀ θ, (q (g' θ) : M) = μ θ := fun θ => by
    obtain ⟨s, rfl⟩ := he.surjective θ
    rw [hg', hg]
    rfl
  refine hess ⟨q 0, ⟨{
    toFun := fun p => (q ((((1 : ℝ) - p.1 : ℝ) : ℂ) * g' p.2) : M)
    continuous_toFun := by fun_prop
    map_zero_left := fun θ => by simp [hμ]
    map_one_left := fun θ => by simp
    prop' := fun t θ => (q _).2 }⟩⟩

/-- **A cycle meets a simple essential curve once.** -/
theorem exists_dual (hT : T.IsTorusCusped) (hc : T.IsCuspChart z h Λ q P Φ) (D : T.Decoration)
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (L : T.CuspLoop)
    (hL : T.cuspAt (L.step 0).1 ((L.step 0).2 0) = h) {μ : C(Circle, M)}
    (hμ : Function.Injective μ) (hμT : ∀ θ, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, l θ ∈ T.cuspTorus h)
    (hrep : L.Represents μ) :
    ∃ φ ∈ T.cuspCycles h,
      T.cuspPairing (T.complexFlux (loopFlux L)) (T.complexFlux φ) = 1 := by
  have hI : ∀ t a, T.ideal t a := hT.1.1
  have hT0 := hc.translation_ne_zero hI D hz L hL hμT hess hrep
  obtain ⟨κ, hκ0, hκ⟩ := hc.exists_factor D hz
  obtain ⟨g, hper, hg⟩ := hc.exists_curveLift hI D hκ L hL hμT hrep
  obtain ⟨F⟩ := hT.nonempty_cuspFrame
  set φ₁ := F.cycle (h, false)
  set φ₂ := F.cycle (h, true)
  have h₁ : φ₁ ∈ T.cuspCycles h := F.cycle_mem (h, false)
  have h₂ : φ₂ ∈ T.cuspCycles h := F.cycle_mem (h, true)
  obtain ⟨a, b, u, hu⟩ := F.cycle_span h _ (hL ▸ loopFlux_mem_cuspCycles L)
  set B := T.complexFlux (T.boundaryMap h u)
  have hLflux : T.complexFlux (loopFlux L) =
      (a : ℂ) • T.complexFlux φ₁ + (b : ℂ) • T.complexFlux φ₂ + B := by
    funext t x y
    have := congrFun (congrFun (congrFun hu t) x) y
    simp only [B, complexFlux, Pi.add_apply, Pi.smul_apply, this, Pi.sub_apply]
    push_cast
    simp [φ₁, φ₂]
  have hB : ∀ {ψ : T.Tet → Fin 4 → Fin 4 → ℂ}, T.IsCuspCycle ψ → T.cuspPairing B ψ = 0 :=
    fun hψ => by
      simp only [B, complexFlux_boundaryMap]
      exact cuspPairing_boundary hψ _ fun t π hπ => boundaryFlux_of_even _ t hπ
  have hsB : T.cuspPairing D.sideVec B = 0 := by
    rw [cuspPairing_swap, hB (D.isCuspCycle_sideVec hT.1), neg_zero]
  set T₁ := T.cuspPairing D.sideVec (T.complexFlux φ₁)
  set T₂ := T.cuspPairing D.sideVec (T.complexFlux φ₂)
  have hTL : T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) = a * T₁ + b * T₂ := by
    rw [hLflux, cuspPairing_add_right, cuspPairing_add_right, cuspPairing_smul_right,
      cuspPairing_smul_right, hsB, add_zero]
  have hmem₁ := hc.factor_mul_pairing_mem D hκ h₁
  have hmem₂ := hc.factor_mul_pairing_mem D hκ h₂
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  set d : ℤ := (Int.gcd a b : ℤ)
  set ν := κ * (a' * T₁ + b' * T₂)
  have hν : ν ∈ Λ := by
    have e : ν = a' • (κ * T₁) + b' • (κ * T₂) := by
      simp only [ν, zsmul_eq_mul]
      ring
    rw [e]
    exact add_mem (zsmul_mem hmem₁ _) (zsmul_mem hmem₂ _)
  have hl : κ * T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) = d * ν := by
    rw [hTL, ha', hb']
    simp only [ν]
    push_cast
    ring
  have hlne : (d : ℂ) * ν ≠ 0 := hl ▸ mul_ne_zero hκ0 hT0
  have hd1 : d = 1 := by
    obtain ⟨s, v, hsv⟩ := PeriodicCurve.exists_eq_add g.continuous (hl ▸ hlne) hper ((d : ℝ)⁻¹)
    have hdne : (d : ℂ) ≠ 0 := left_ne_zero_of_mul hlne
    have e : g v = g s + ν := by
      rw [hsv, hl]
      push_cast
      field_simp
    have hexp : Circle.exp (2 * Real.pi * v) = Circle.exp (2 * Real.pi * s) := by
      refine hμ ?_
      rw [← hg, ← hg, (hc.eq_iff _ _).2 (by rw [e, add_sub_cancel_left]; exact hν)]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    have hv : v = s + (m : ℝ) * 1 := by
      have := Real.pi_pos
      nlinarith
    have hp : Function.Periodic (fun x : ℝ => g x - x * (d * ν)) 1 := fun x => by
      simp only [hper, hl, Complex.ofReal_add, Complex.ofReal_one]
      ring
    have := Function.Periodic.int_mul hp m s
    simp only [← hv, e] at this
    have hkey : ((m * d : ℤ) : ℂ) * ν = 1 * ν := by
      rw [hv] at this
      push_cast at this ⊢
      linear_combination -this
    have := mul_right_cancel₀ (right_ne_zero_of_mul hlne) hkey
    have hmd : m * d = 1 := by exact_mod_cast this
    exact Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg _) hmd
  have hbez : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
    rw [← Int.gcd_eq_gcd_ab]
    exact hd1
  set x := Int.gcdA a b
  set y := Int.gcdB a b
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, (ε : ℂ) * T.cuspPairing (T.complexFlux φ₁) (T.complexFlux φ₂) = 1 := by
    rcases cuspPairing_basis hT.1 h₁ h₂ (F.cycle_span h) (F.cycle_ind h) with e | e
    · exact ⟨1, by rw [e]; norm_num⟩
    · exact ⟨-1, by rw [e]; norm_num⟩
  refine ⟨(ε * x) • φ₂ - (ε * y) • φ₁, sub_mem (Submodule.smul_mem _ _ h₂)
    (Submodule.smul_mem _ _ h₁), ?_⟩
  have hφ : T.complexFlux ((ε * x) • φ₂ - (ε * y) • φ₁) =
      ((ε * x : ℤ) : ℂ) • T.complexFlux φ₂ + ((-(ε * y) : ℤ) : ℂ) • T.complexFlux φ₁ := by
    funext t i j
    simp only [complexFlux, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [hφ, hLflux]
  simp only [cuspPairing_add_left, cuspPairing_smul_left, cuspPairing_add_right,
    cuspPairing_smul_right, cuspPairing_self, hB (isCuspCycle_of_mem h₁).map,
    hB (isCuspCycle_of_mem h₂).map, cuspPairing_swap (T.complexFlux φ₁) (T.complexFlux φ₂)]
  have hb' : (a : ℂ) * x + b * y = 1 := by exact_mod_cast hbez
  push_cast
  linear_combination ((a : ℂ) * x + b * y) * hε + hb'

end TuraevViro.GluedTetrahedra.IsCuspChart

end

/-
The homology of the thickened annulus, counted by its turns around the axis.
-/
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscBoundary
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Topology.LowSpheres

/-!
# The homology of a solid torus

## Main results

* `SkeinCount.injective_turn`: in a space with the homotopy type of the circle, turns detect the
  first homology.
-/

open AlgebraicTopology CategoryTheory JHolomorphic Metric Set SkeinsOnBranes

noncomputable section

namespace SkeinCount

/-- Turns detect the first homology of the circle. -/
theorem injective_turn_id : Function.Injective (turn (ContinuousMap.id Circle)) := by
  let C := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨ψ⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 1) one_ne_zero
  let χ : (singularChainComplexB ℤ Circle).homology 1 ≃+ ℤ :=
    (((singularHomologyLinearEquivOfHomotopyEquiv C 1
      Circle.homeomorphSphere.toHomotopyEquiv).trans ψ).trans ULift.moduleEquiv).toAddEquiv
  obtain ⟨x, hx⟩ : ∃ x, turn (ContinuousMap.id Circle) x ≠ 0 := by
    refine ⟨(HomologicalComplex.homologyMap (singularChainMap ℤ direction) 1).hom
      ((relativeHomology.boundary ℤ (univ : Set ℂ) ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom
        (discClass ({0}ᶜ : Set ℂ) fun z => z)), ?_⟩
    rw [turn_map]
    exact turn_boundary_discClass_id.trans_ne Real.two_pi_pos.ne'
  have hz : ∀ y, turn (ContinuousMap.id Circle) y =
      χ y * turn (ContinuousMap.id Circle) (χ.symm 1) := fun y => by
    conv_lhs => rw [← χ.symm_apply_apply y, ← mul_one (χ y), ← smul_eq_mul, map_zsmul, map_zsmul]
    exact zsmul_eq_mul _ _
  have h1 : turn (ContinuousMap.id Circle) (χ.symm 1) ≠ 0 := fun h => hx (by rw [hz, h, mul_zero])
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  rw [hz] at hy
  exact χ.map_eq_zero_iff.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 hy).resolve_right h1))

/-- **Turns detect** the first homology of a space with the homotopy type of the circle. -/
theorem injective_turn {Y : Type} [TopologicalSpace Y] (h : ContinuousMap.HomotopyEquiv Y Circle) :
    Function.Injective (turn h.toFun) := by
  have h1 : Function.Injective
      (HomologicalComplex.homologyMap (singularChainMap ℤ h.toFun) 1).hom :=
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 h).injective
  intro x y hxy
  have h2 := fun x => turn_map (ContinuousMap.id Circle) h.toFun x
  rw [ContinuousMap.id_comp] at h2
  exact h1 (injective_turn_id ((h2 x).trans (hxy.trans (h2 y).symm)))

/-- Such a space has no second homology. -/
theorem subsingleton_homology_two {Y : Type} [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv Y Circle) :
    Subsingleton ((singularChainComplexB ℤ Y).homology 2) := by
  let C := ModuleCat.of ℤ (ULift.{0} ℤ)
  have := subsingleton_singularHomology_sphere (M := C) (d := 1) two_ne_zero (by norm_num)
  exact (singularHomologyLinearEquivOfHomotopyEquiv C 2
    (h.trans Circle.homeomorphSphere.toHomotopyEquiv)).toEquiv.subsingleton

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- Classes of `X` as relative classes. -/
theorem fromAbsolute_comp_map (L : Set X) :
    relativeHomology.fromAbsolute ℤ (univ : Set X) ∅ (subset_univ _) 2 ≫
      relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ L)
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2 =
      relativeHomology.fromAbsolute ℤ (univ : Set X) L (subset_univ _) 2 := by
  rw [relativeHomology.fromAbsolute_naturality, restrictPair_id, singularChainMap_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]

/-- The classes without boundary are those of `X`. -/
theorem boundary_eq_zero_iff_exists {c : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2} :
    (relativeHomology.boundary ℤ univ L (subset_univ L) 1).hom c = 0 ↔
      ∃ x, (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ L)
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom x = c := by
  refine (relativeHomology.boundary_eq_zero_iff ℤ _ _ (subset_univ L) 1 c).trans
    ⟨fun ⟨x, hx⟩ => ⟨_, (congrArg (fun f => f.hom x) (fromAbsolute_comp_map L)).trans hx⟩,
      fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
    (subset_univ (∅ : Set X)) 2).2 x
  exact ⟨y, (congrArg (fun f => f.hom y) (fromAbsolute_comp_map L)).symm.trans hx⟩

/-- **The relative classes.**  If the class of the sphere `P` generates the second homology of `X`
and `L` has the homotopy type of the circle, then `H₂(X, L)` is free on `P` and any class whose
boundary turns once. -/
theorem bijective_relativeClass (h : ContinuousMap.HomotopyEquiv L Circle) {P : OnePoint ℂ → X}
    (hP : Function.Bijective fun k : ℤ => k • sphereClass P)
    {b : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2}
    (hb : turn h.toFun ((relativeHomology.boundary ℤ univ L (subset_univ L) 1).hom b) =
      2 * Real.pi) :
    Function.Bijective fun k : ℤ × ℤ => k.1 • (relativeHomology.map ℤ (ContinuousMap.id X)
      (subset_univ ∅) (subset_univ L) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P) +
        k.2 • b := by
  let i := (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ L)
    (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom
  let d := (relativeHomology.boundary ℤ univ L (subset_univ L) 1).hom
  have hL := subsingleton_homology_two h
  have hi : Function.Injective i := (injective_iff_map_eq_zero i).2 fun c hc => by
    obtain ⟨x, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
      (subset_univ (∅ : Set X)) 2).2 c
    obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ (subset_univ L) 2 x).1
      ((congrArg (fun f => f.hom x) (fromAbsolute_comp_map L)).symm.trans hc)
    rw [Subsingleton.elim y 0, map_zero, map_zero]
  have hd : ∀ c, d c = 0 ↔ ∃ x, i x = c := fun c => boundary_eq_zero_iff_exists
  have hT : ∀ (x) (m : ℤ), turn h.toFun (d (i x + m • b)) = m * (2 * Real.pi) := fun x m => by
    rw [map_add, (hd _).2 ⟨x, rfl⟩, zero_add, map_zsmul, map_zsmul, zsmul_eq_mul]
    exact congrArg (_ * ·) hb
  suffices Function.Bijective fun k : ℤ × ℤ => i (k.1 • sphereClass P) + k.2 • b from
    (congrArg Function.Bijective (funext fun k : ℤ × ℤ => congrArg (· + k.2 • b)
      (map_zsmul i k.1 (sphereClass P)))).mp this
  refine ⟨fun k k' hk => ?_, fun c => ?_⟩
  · have h2 := congrArg (fun c => turn h.toFun (d c)) hk
    simp only [hT] at h2
    have h2 : k.2 = k'.2 := by exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h2
    refine Prod.ext (hP.1 (hi (add_right_cancel (b := k.2 • b) (hk.trans ?_)))) h2
    rw [h2]
  · obtain ⟨m, hm⟩ := exists_int_turn h.toFun (d c)
    obtain ⟨x, hx⟩ := (hd (c - m • b)).1 <| injective_turn h <| by
      have h0 := hT 0 m
      rw [map_zero, zero_add] at h0
      rw [map_sub, map_sub, hm, h0, map_zero, mul_comm, sub_self]
    obtain ⟨k, rfl⟩ := hP.2 x
    exact ⟨(k, m), (congrArg (· + m • b) hx).trans (sub_add_cancel _ _)⟩

/-- The thickened annulus has the homotopy type of the circle, by the direction from the axis. -/
theorem exists_annulusHomotopyEquiv : ∃ h : ContinuousMap.HomotopyEquiv
    (Homfly.thickening Homfly.Annulus.region) Circle,
      ∀ p, (h.toFun p : ℂ) = Homfly.shadow p / (‖Homfly.shadow p‖ : ℂ) := by
  have hm : ∀ {p}, p ∈ Homfly.thickening Homfly.Annulus.region ↔
      1 < ‖Homfly.shadow p‖ ∧ ‖Homfly.shadow p‖ < 2 := Homfly.Annulus.mem_thickening_region
  have h0 : ∀ p : Homfly.thickening Homfly.Annulus.region, 0 < ‖Homfly.shadow p‖ :=
    fun p => one_pos.trans (hm.1 p.2).1
  have hc : Continuous Homfly.shadow := Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1))
  have hs : ∀ (w : ℂ) (t : ℝ), Homfly.shadow !₂[w.re, w.im, t] = w := fun w t => by
    simp [Homfly.shadow]
  let f : C(Homfly.thickening Homfly.Annulus.region, Circle) := direction.comp
    ⟨fun p => ⟨Homfly.shadow p, norm_pos_iff.1 (h0 p)⟩,
      (hc.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(Circle, Homfly.thickening Homfly.Annulus.region) :=
    ⟨fun c => ⟨!₂[(3 / 2 * c : ℂ).re, (3 / 2 * c : ℂ).im, 0], by
      rw [hm, hs, norm_mul, Circle.norm_coe]
      norm_num⟩, by fun_prop⟩
  let w : unitInterval × Homfly.thickening Homfly.Annulus.region → ℂ := fun q =>
    ((1 - q.1) * (3 / 2) / ‖Homfly.shadow q.2‖ + q.1 : ℝ) • Homfly.shadow q.2
  have hwc : Continuous w := by
    have h1 : Continuous fun q : unitInterval × Homfly.thickening Homfly.Annulus.region =>
        Homfly.shadow q.2 := hc.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun q : unitInterval × Homfly.thickening Homfly.Annulus.region =>
        (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((((continuous_const.sub h2).mul continuous_const).div h1.norm fun q =>
      (h0 q.2).ne').add h2).smul h1
  have hw : ∀ q, ‖w q‖ = (1 - q.1) * (3 / 2) + q.1 * ‖Homfly.shadow q.2‖ := fun q => by
    rw [norm_smul, Real.norm_of_nonneg (add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2)
      (by norm_num)) (h0 _).le) q.1.2.1), add_mul, div_mul_cancel₀ _ (h0 _).ne']
  refine ⟨⟨f, g, ⟨⟨⟨fun q => ⟨!₂[(w q).re, (w q).im, q.1 * (q.2 : EuclideanSpace ℝ (Fin 3)) 2], ?_⟩,
    ?_⟩, fun p => ?_, fun p => ?_⟩⟩, ?_⟩, fun p => rfl⟩
  · have h1 := (hm.1 q.2.2).1
    have h2 := (hm.1 q.2.2).2
    have h3 := q.1.2.1
    have h4 := q.1.2.2
    rw [hm, hs, hw]
    constructor <;> nlinarith
  · have h1 := Complex.continuous_re.comp hwc
    have h2 := Complex.continuous_im.comp hwc
    exact Continuous.subtype_mk (by fun_prop) _
  · have h1 : w (0, p) = 3 / 2 * (f p : ℂ) := by
      show ((1 - ((0 : unitInterval) : ℝ)) * (3 / 2) / ‖Homfly.shadow p‖ +
        ((0 : unitInterval) : ℝ)) • Homfly.shadow p =
          3 / 2 * (Homfly.shadow p / (‖Homfly.shadow p‖ : ℂ))
      rw [Icc.coe_zero, sub_zero, one_mul, add_zero, Complex.real_smul]
      push_cast
      ring
    refine Subtype.ext ?_
    show !₂[(w (0, p)).re, (w (0, p)).im, ((0 : unitInterval) : ℝ) * _] = !₂[_, _, _]
    rw [h1, Icc.coe_zero, zero_mul]
  · have h1 : w (1, p) = Homfly.shadow p := by
      show ((1 - ((1 : unitInterval) : ℝ)) * (3 / 2) / ‖Homfly.shadow p‖ +
        ((1 : unitInterval) : ℝ)) • Homfly.shadow p = _
      rw [Icc.coe_one, sub_self, zero_mul, zero_div, zero_add, one_smul]
    refine Subtype.ext ?_
    show !₂[(w (1, p)).re, (w (1, p)).im, ((1 : unitInterval) : ℝ) * _] = _
    rw [h1, Icc.coe_one, one_mul]
    ext i
    fin_cases i <;> rfl
  · have h1 : f.comp g = ContinuousMap.id Circle := ContinuousMap.ext fun c =>
      Circle.ext <| by
        show Homfly.shadow !₂[_, _, _] / (‖Homfly.shadow !₂[_, _, _]‖ : ℂ) = c
        rw [hs, norm_mul, Circle.norm_coe]
        norm_num
    rw [h1]

end SkeinCount

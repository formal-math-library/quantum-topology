/-
Every smooth link of the 3-sphere has peripheral systems and Milnor words.
-/
import Canon.Lemmas.Knot.MilnorLinkGroup
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold3.TubeSolidTorus

/-!
# Existence of peripheral systems and of Milnor words

Each component of a smooth link of the 3-sphere has an orientation preserving tube with
null-homologous parallel in the open set left free by the other components; joining the tubes to a
base point gives a peripheral system. The meridians generate the group of the link modulo each
term of the lower central series, so the longitudes are represented by words in them.

## Main results

* `Knot.Link.exists_isPeripheralSystem`
* `Knot.Link.exists_isMilnorWords`
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Knot.Link

variable {m : ℕ}

/-- Every component of a smooth link of the 3-sphere has an orientation preserving tube that
misses the other components, runs with the parameter, and has null-homologous parallel. -/
theorem exists_isPositiveTube_of_component
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (i : Fin m) :
    ∃ (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsPositiveTube (range (L i)) ν),
      (∀ j, j ≠ i → Disjoint (range ν) (range (L j))) ∧
      (∀ t, L i t = ν (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩)) ∧
      Abelianization.of (h.isTube.parallel (1, 1)) = 1 := by
  have hU : IsOpen (⋃ j, ⋃ (_ : j ≠ i), range (L j))ᶜ :=
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      ((L.periodic j).compact_of_continuous (by positivity)
        (L.contMDiff j).continuous).isClosed).isOpen_compl
  have hc : (L.component i).carrier = range (L i) :=
    iUnion_const (ι := Fin 1) (range (L i))
  obtain ⟨T, hTU, ho, hl⟩ :=
    Tube.exists_preserves_abelianization_parallel_eq_one_sphere (L.component i) hU (by
      rw [hc]
      rintro y ⟨s, rfl⟩ hy
      obtain ⟨j, hji, t, ht⟩ := mem_iUnion₂.1 hy
      exact hji (L.injective ht).1)
  have hcone : ∀ u : EuclideanSpace ℝ (Fin 4), u 2 ^ 2 + u 3 ^ 2 < 1 →
      solidTorusCone (Manifold3.tubeSolidTorus T) =ᶠ[𝓝 u] T.cone 0 := by
    intro u hu
    have hc2 : Continuous fun v : EuclideanSpace ℝ (Fin 4) => v 2 ^ 2 + v 3 ^ 2 := by fun_prop
    filter_upwards [(isOpen_lt hc2 continuous_const).mem_nhds hu] with v hv
    have hv' : ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 := by
      rw [← abs_norm, ← sq_le_one_iff_abs_le_one, Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    rw [solidTorusCone, if_pos (le_of_lt hv), Manifold3.tubeSolidTorus_exp]
    simp [discPoint, max_eq_left hv', Tube.cone]
  have hν : IsPositiveTube (range (L i)) (Manifold3.tubeSolidTorus T) :=
    ⟨hc ▸ Manifold3.isTube_tubeSolidTorus T, fun u hu0 hu1 =>
      ((Tube.preservesOrientation_sphere_iff_cone T).1 ho 0 u hu0 hu1).congr (hcone u hu1).symm⟩
  refine ⟨_, hν, fun j hji => Set.disjoint_left.2 ?_, fun t => ?_, ?_⟩
  · rintro y ⟨⟨z, w⟩, rfl⟩ hy
    refine hTU (mem_iUnion.2 ⟨0, (Complex.arg (z : ℂ), (w : ℂ)), ⟨mem_univ _, w.2⟩, rfl⟩) ?_
    exact mem_iUnion₂.2 ⟨j, hji, hy⟩
  · rw [Manifold3.tubeSolidTorus_exp]
    exact (T.core 0 t).symm
  · refine hl 0 (hν.isTube.boundaryTorus (1, 1))
      ((torusParallelLoop (1, 1)).map hν.isTube.boundaryTorus.continuous) fun s => ?_
    show Manifold3.tubeSolidTorus T (torusInclusion (1 * Circle.exp (2 * Real.pi * s), 1)) = _
    rw [one_mul]
    exact Manifold3.tubeSolidTorus_exp T _ _

/-- Every smooth link of the 3-sphere has a peripheral system. -/
theorem exists_isPeripheralSystem (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (x : ↥(⋃ j, range (L j))ᶜ)
      (mer lon : Fin m → FundamentalGroup ↥(⋃ j, range (L j))ᶜ x),
      IsPeripheralSystem (fun i => L i) mer lon := by
  choose ν hν hd hcore hpar using L.exists_isPositiveTube_of_component
  let circ : Fin m → C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun i =>
    ⟨fun z => ν i (z, ⟨0, mem_closedBall_self zero_le_one⟩),
      (hν i).isTube.1.continuous.comp (by fun_prop)⟩
  have hr : ∀ i, range (circ i) = range (L i) := fun i => by
    rw [← (show Function.Surjective Circle.exp from fun z => ⟨_, Circle.exp_arg z⟩).range_comp
      (circ i)]
    exact congrArg range (funext fun t => (hcore i t).symm)
  have hP := SingularHomology.isPathConnected_compl_iUnion_range_circle (n := 3)
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) le_rfl circ
    (fun i z z' e => congrArg Prod.fst ((hν i).isTube.1.injective e))
    (fun i j hij => by
      simp only [Function.onFun, hr]
      refine Set.disjoint_left.2 ?_
      rintro y ⟨s, rfl⟩ ⟨t, ht⟩
      exact hij (L.injective ht).1.symm)
  simp only [hr] at hP
  have hps : PathConnectedSpace ↥(⋃ j, range (L j))ᶜ := isPathConnected_iff_pathConnectedSpace.1 hP
  obtain ⟨x⟩ := hps.nonempty
  exact ⟨x, _, _, fun i => ⟨ν i, hν i, hd i, OrderIso.refl ℝ, PathConnectedSpace.somePath _ _,
    fun _ => rfl, hcore i, hpar i, rfl, rfl⟩⟩

/-- Every smooth link of the 3-sphere has Milnor words modulo each term of the lower central
series. -/
theorem exists_isMilnorWords (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (q : ℕ) : ∃ w, IsMilnorWords (fun i => L i) q w := by
  obtain ⟨x, mer, lon, h⟩ := L.exists_isPeripheralSystem
  set f := FreeGroup.lift fun i => (mer i)⁻¹
  set Γ := (⊤ : Subgroup (FundamentalGroup ↥(⋃ j, range (L j))ᶜ x)).lowerCentralSeries (q - 1)
  have hsurj : ∀ g, ∃ y, f y * g ∈ Γ := fun g => by
    obtain ⟨y, hy⟩ := FreeGroup.exists_mk_map_eq_mk_of_bijective h.bijective_abelianization (q - 1)
      g⁻¹
    have h1 := Γ.inv_mem (show (f y)⁻¹ * g⁻¹ ∈ Γ from QuotientGroup.eq.1 hy)
    rw [mul_inv_rev, inv_inv, inv_inv] at h1
    exact ⟨y, Subgroup.Normal.mem_comm inferInstance h1⟩
  choose w hw using fun j => hsurj (lon j)
  refine ⟨w, x, mer, lon, h, fun j => ?_⟩
  have hop : FreeGroup.lift (fun i => MulOpposite.op (mer i)) =
      (MulEquiv.inv' _).toMonoidHom.comp f :=
    FreeGroup.ext_hom _ _ fun a => by simp [f, MulEquiv.inv']
  rw [hop]
  simpa [MulEquiv.inv'] using hw j

end Knot.Link

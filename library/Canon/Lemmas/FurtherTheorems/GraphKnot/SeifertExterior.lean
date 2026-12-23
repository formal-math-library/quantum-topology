/-
The group of a knot with Seifert fibred exterior has a centre.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.NormalSurfaces.TorusFamily.BoundaryFibres
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibreLoop

/-!
# Knots with Seifert fibred exterior

The fibres of a Seifert fibration of the exterior of a knot are circles of one slope on the
boundary torus.  Some power of such a circle is carried to itself or its inverse by every
conjugation; it commutes with the meridian, which generates the first homology, so it is central.
It is not trivial if the boundary torus is injective on fundamental groups.

## Main results

* `FurtherTheorems.GraphKnot.exists_ne_one_forall_mul_comm`: the group of a knot with Seifert fibred
  exterior and injective boundary torus has a centre.
-/

noncomputable section

open Set Topology unitInterval FundamentalGroup Manifold3
open NormalSurfaces.TorusFamily NormalSurfaces.SeifertClass
open scoped Manifold

namespace FurtherTheorems.GraphKnot

/-- If every conjugation keeps an element up to inversion, and a homomorphism to the signs is
trivial when it is trivial on an element that commutes with it, then the element is central. -/
theorem mul_comm_of_conj_eq_or_inv {G : Type*} [Group G] {d m : G}
    (hconj : ∀ c, c * d * c⁻¹ = d ∨ c * d * c⁻¹ = d⁻¹) (hm : m * d = d * m)
    (hG : ∀ φ : G →* ℤˣ, φ m = 1 → ∀ c, φ c = 1) (c : G) : c * d = d * c := by
  classical
  by_cases hd : d = d⁻¹
  · rcases hconj c with h | h
    · exact mul_inv_eq_iff_eq_mul.1 h
    · exact mul_inv_eq_iff_eq_mul.1 (h.trans hd.symm)
  have hinv : ∀ c, c * d⁻¹ * c⁻¹ = (c * d * c⁻¹)⁻¹ := fun c => by group
  let φ : G →* ℤˣ :=
    { toFun := fun c => if c * d * c⁻¹ = d then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => by
        have hab : a * b * d * (a * b)⁻¹ = a * (b * d * b⁻¹) * a⁻¹ := by group
        rw [hab]
        rcases hconj b with hb | hb <;> rcases hconj a with ha | ha
        · simp [hb, ha]
        · simp [hb, ha, Ne.symm hd]
        · simp [hb, ha, hinv, Ne.symm hd]
        · simp [hb, ha, hinv, Ne.symm hd] }
  have hφ : φ m = 1 := if_pos (mul_inv_eq_iff_eq_mul.2 hm)
  have h := hG φ hφ c
  by_contra hne
  have : φ c = -1 := if_neg fun h => hne (mul_inv_eq_iff_eq_mul.1 h)
  rw [h] at this
  exact absurd this (by decide)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The boundary torus of a tube, parametrised by two circles. -/
def boundaryMap (T : Knot.Tube K) : C(Circle × Circle, ↥T.exterior) where
  toFun p := ⟨T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)),
    T.apply_mem_exterior_iff.2 (Circle.norm_coe p.2).ge⟩
  continuous_toFun := (T.isOpenEmbedding_apply_arg.continuous.comp
    (by fun_prop : Continuous fun p : Circle × Circle => (p.1, (p.2 : ℂ)))).subtype_mk _

/-- The parametrisation of the boundary torus is injective. -/
theorem boundaryMap_injective (T : Knot.Tube K) : Function.Injective (boundaryMap T) :=
  fun p q h => by
    have h' : ((p.1, (p.2 : ℂ)) : Circle × ℂ) = (q.1, (q.2 : ℂ)) :=
      T.isOpenEmbedding_apply_arg.injective (congrArg Subtype.val h)
    exact Prod.ext (congrArg Prod.fst h' :) (Circle.ext (congrArg Prod.snd h' :))

/-- The boundary of the exterior is the boundary torus of the tube. -/
theorem range_boundaryMap (T : Knot.Tube K) :
    range (boundaryMap T) = TopManifold.boundary 3 T.exterior := by
  rw [T.boundary_exterior_knot]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe p.2⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
    have hw' : ‖w‖ = 1 := by simpa using hw
    exact ⟨(Circle.exp t, Circle.ofNormOne w hw'), Subtype.ext ((T.apply_arg_exp 0 t w).trans hx)⟩

/-- The fibres of a Seifert fibration of the exterior on the boundary torus are the circles
`{u} × S¹` of suitable coordinates. -/
theorem exists_boundary_coordinates (T : Knot.Tube K) (S : SeifertFibration ↥T.exterior) :
    ∃ ψ : Circle × Circle ≃ₜ Circle × Circle, ψ 1 = 1 ∧
      ∀ a b, S.fibres.r (boundaryMap T (ψ a)) (boundaryMap T (ψ b)) ↔ a.1 = b.1 := by
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  let x := boundaryMap T 1
  let c : Circle × Circle ≃ₜ range (boundaryMap T) :=
    ((boundaryMap T).continuous.isClosedEmbedding
      (boundaryMap_injective T)).isEmbedding.toHomeomorph
  have hx : x ∈ TopManifold.boundary 3 T.exterior := range_boundaryMap T ▸ mem_range_self _
  have hB : connectedComponentIn (TopManifold.boundary 3 T.exterior) x =
      range (boundaryMap T) := by
    rw [← range_boundaryMap T]
    exact (isConnected_range (boundaryMap T).continuous).isPreconnected.connectedComponentIn
      (mem_range_self _)
  obtain ⟨h, hh⟩ := exists_homeomorph_fibres S hx ⟨(Homeomorph.setCongr hB).trans c.symm⟩
  let ψ := h.trans ((Homeomorph.setCongr hB).trans c.symm)
  have hψ : ∀ a, boundaryMap T (ψ a) = h a := fun a =>
    congrArg Subtype.val (c.apply_symm_apply (Homeomorph.setCongr hB (h a)))
  refine ⟨(Homeomorph.mulLeft (ψ.symm 1)).trans ψ, ?_, fun a b => ?_⟩
  · show ψ (ψ.symm 1 * 1) = 1
    rw [mul_one, ψ.apply_symm_apply]
  · show S.fibres.r (boundaryMap T (ψ (ψ.symm 1 * a))) (boundaryMap T (ψ (ψ.symm 1 * b))) ↔ _
    rw [hψ, hψ, hh]
    exact mul_right_inj _

/-- If the boundary is injective on fundamental groups then so is the parametrisation of the
boundary torus. -/
theorem injective_map_boundaryMap (T : Knot.Tube K)
    (hinj : IsPi1Injective (TopManifold.boundary 3 ↥T.exterior)) (p : Circle × Circle) :
    Function.Injective (FundamentalGroup.map (boundaryMap T) p) := by
  let c : Circle × Circle ≃ₜ TopManifold.boundary 3 ↥T.exterior :=
    ((boundaryMap T).continuous.isClosedEmbedding
      (boundaryMap_injective T)).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_boundaryMap T))
  let f : C(Circle × Circle, TopManifold.boundary 3 ↥T.exterior) := c
  have hf : Function.Injective (FundamentalGroup.map f p) :=
    FundamentalGroup.map_injective_of_leftInverse f c.symm c.symm_apply_apply p
  refine fun α β h => hf (hinj (f p) ?_)
  rw [← map_comp_apply, ← map_comp_apply]
  exact h

/-- A homomorphism from the group of the exterior of a knot to a commutative group is trivial if it
is trivial on the meridian. -/
theorem map_eq_one_of_map_meridian (T : Knot.Tube K) {x : ↥T.exterior} (q : Path x x)
    (hq : ∀ s : I, (q s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    {A : Type*} [CommGroup A] (φ : FundamentalGroup ↥T.exterior x →* A)
    (hφ : φ (fromPath (Path.Homotopic.Quotient.mk q)) = 1) (c : FundamentalGroup ↥T.exterior x) :
    φ c = 1 := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hmem : ∀ y, y ∈ K.complement ↔ y ∈ (range (K 0))ᶜ := fun y => by
    rw [← Knot.Tube.coe_complement_knot K]
    rfl
  let i : C(↥T.exterior, ↥(range (K 0))ᶜ) :=
    ⟨fun y => ⟨y, (hmem y).1 (T.exteriorInclusion y).2⟩, by fun_prop⟩
  let r : C(↥(range (K 0))ᶜ, ↥T.exterior) :=
    T.exteriorRetraction.comp ⟨fun y => ⟨y, (hmem y).2 y.2⟩, by fun_prop⟩
  have hri : r.comp i = ContinuousMap.id _ :=
    ContinuousMap.ext T.exteriorRetraction_exteriorInclusion
  have hx : r (i x) = x := ContinuousMap.congr_fun hri x
  have key : ∀ a : FundamentalGroup ↥T.exterior x, mapOfEq r hx (mapOfEq i rfl a) = a :=
    fun a => by
      obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
      exact (mapOfEq_mapOfEq r i rfl hx _).trans
        ((mapOfEq_congr hri hx rfl _).trans (mapOfEq_rfl _ _))
  have h := T.map_eq_one_of_map_meridian 0 (q.map i.continuous) hq (φ.comp (mapOfEq r hx))
    (by
      show φ (mapOfEq r hx (fromPath (Path.Homotopic.Quotient.mk (q.map i.continuous)))) = 1
      have := key (fromPath (Path.Homotopic.Quotient.mk q))
      rw [mapOfEq_rfl] at this
      exact (congrArg φ this).trans hφ)
    (mapOfEq i rfl c)
  exact (congrArg φ (key c)).symm.trans h

/-- **The group of a knot with Seifert fibred exterior has a centre.**  If the exterior of a knot
admits a Seifert fibration and its boundary torus is injective on fundamental groups, then some
element other than the identity commutes with all others. -/
theorem exists_ne_one_forall_mul_comm (T : Knot.Tube K) (S : SeifertFibration ↥T.exterior)
    (hinj : IsPi1Injective (TopManifold.boundary 3 ↥T.exterior)) :
    ∃ (x : ↥T.exterior) (d : FundamentalGroup ↥T.exterior x), d ≠ 1 ∧ ∀ c, c * d = d * c := by
  obtain ⟨ψ, hψ1, hψ⟩ := exists_boundary_coordinates T S
  let Ψ : C(Circle × Circle, ↥T.exterior) := (boundaryMap T).comp ψ
  let ι : C(Circle, Circle × Circle) := ⟨fun z => (1, z), by fun_prop⟩
  let g : C(Circle, ↥T.exterior) := Ψ.comp ι
  have hg : Function.Injective g := fun z w h =>
    congrArg Prod.snd (ψ.injective (boundaryMap_injective T h))
  have hfib : range g ∈ S.fibres.classes := by
    refine ⟨g 1, ?_⟩
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (hψ _ _).2 rfl
    · intro hy
      have hy' : y ∈ range (boundaryMap T) := by
        rw [range_boundaryMap]
        exact S.mem_boundary_of_rel (range_boundaryMap T ▸ mem_range_self _) hy
      obtain ⟨p, rfl⟩ := hy'
      obtain ⟨a, rfl⟩ := ψ.surjective p
      have ha : a.1 = 1 := (hψ _ _).1 hy
      exact ⟨a.2, congrArg (fun b => boundaryMap T (ψ b)) (Prod.ext ha.symm rfl)⟩
  have hginj : Function.Injective (FundamentalGroup.map g 1) := fun α β h =>
    FundamentalGroup.map_injective_of_leftInverse ι ContinuousMap.snd (fun _ => rfl) 1
      (FundamentalGroup.map_injective_of_leftInverse (ψ : C(_, _)) (ψ.symm : C(_, _))
        ψ.symm_apply_apply _ (injective_map_boundaryMap T hinj _ (by
          rw [← map_comp_apply, ← map_comp_apply, ← map_comp_apply, ← map_comp_apply]
          exact h)))
  have := T.locallyPathConnectedSpace_exterior
  obtain ⟨k, hk, hd⟩ := exists_zpow_isOrbitClass hg hfib
  set d := FundamentalGroup.map g 1 (Circle.positiveGenerator 1) ^ k with hdk
  refine ⟨g 1, d, fun h => hk ?_, ?_⟩
  · rw [hdk, ← map_zpow] at h
    have h1 := congrArg (Circle.fundamentalGroupEquiv 1) (hginj (h.trans (map_one _).symm))
    rw [map_zpow, Circle.fundamentalGroupEquiv_positiveGenerator, MulEquiv.map_one,
      ← ofAdd_zsmul] at h1
    simpa using h1
  have hconj : ∀ c, c * d * c⁻¹ = d ∨ c * d * c⁻¹ = d⁻¹ := fun c => by
    obtain ⟨Γ, rfl⟩ := Quotient.exists_rep c
    obtain ⟨N, hN⟩ := exists_fibreModel S (g 1)
    have h1 := (hd.mulEquivOfPath Γ).eq_or_inv N hN
    rw [fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply] at h1
    rcases hd.eq_or_inv N hN with h2 | h2
    · rwa [← h2] at h1
    · rw [← inv_eq_iff_eq_inv.2 h2, inv_inv] at h1
      exact h1.symm
  let q : Path (1 : Circle × Circle) 1 :=
    { toFun := fun s => ψ.symm (1, Circle.exp (2 * Real.pi * s))
      continuous_toFun := by fun_prop
      source' := by
        rw [ψ.symm_apply_eq, hψ1]
        simp
      target' := by
        rw [ψ.symm_apply_eq, hψ1]
        simp }
  have hm : ∀ a b : FundamentalGroup (Circle × Circle) 1, a * b = b * a := fun a b =>
    (torusEquiv 1 1).injective (by rw [map_mul, map_mul, mul_comm])
  refine mul_comm_of_conj_eq_or_inv hconj
    (m := FundamentalGroup.map Ψ 1 (fromPath (Path.Homotopic.Quotient.mk q))) ?_ fun φ hφ =>
      map_eq_one_of_map_meridian T (q.map Ψ.continuous) (fun s => ?_) φ hφ
  · have hd' : d = FundamentalGroup.map Ψ 1
        (FundamentalGroup.map ι 1 (Circle.positiveGenerator 1) ^ k) := by
      rw [map_zpow, hdk]
      exact congrArg (· ^ k) (map_comp_apply Ψ ι 1 _)
    rw [hd', ← map_mul, ← map_mul, hm]
  · show (boundaryMap T (ψ (ψ.symm (1, Circle.exp (2 * Real.pi * s)))) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [ψ.apply_symm_apply]
    show T 0 (Complex.arg ((1 : Circle) : ℂ), _) = _
    rw [Circle.coe_one, Complex.arg_one, Circle.coe_exp]
    push_cast
    rfl

end FurtherTheorems.GraphKnot

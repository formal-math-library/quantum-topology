/-
The torus of a cable on the fundamental group of the exterior.
-/
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Canon.Lemmas.Knot.Cable.Group
import Canon.Lemmas.Manifold3.BicollarProper
import Canon.Lemmas.FurtherTheorems.GraphKnot.CablePieces
import Canon.Lemmas.FurtherTheorems.GraphKnot.SeifertExterior

/-!
# Injective boundary tori

The boundary torus of the exterior of a knot is injective on fundamental groups if the parallel has
infinite order and the group has a homomorphism to a free product of two commutative groups that
kills the parallel and is trivial in no factor: the image of the meridian then has infinite order,
since an element of finite order of a free product is conjugate into a factor.  For the tube of a
cable the parallel is a slope of the companion.

## Main results

* `FurtherTheorems.GraphKnot.isPi1Injective_range`
* `FurtherTheorems.GraphKnot.isPi1Injective_boundary_of_coprodI`
* `FurtherTheorems.GraphKnot.exists_path_map_torusLoop`: the parallel of the tube of a cable.
-/

open Set Topology Metric unitInterval FundamentalGroup Manifold3 Monoid
open FurtherProofs.GraphManifold (orbitPoint cableGluing cableTube orbitPoint_mul
  Gluing.homeo_apply)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphKnot

section Torus

variable {X : Type*} [TopologicalSpace X]

/-- An embedded torus that is injective on fundamental groups at one point is so at all. -/
theorem isPi1Injective_range [T2Space X] {b : C(Circle × Circle, X)} (hb : Function.Injective b)
    {p : Circle × Circle} (h : Function.Injective (FundamentalGroup.map b p)) :
    IsPi1Injective (range b) := by
  have hb' : IsEmbedding b := (b.continuous.isClosedEmbedding hb).isEmbedding
  rintro ⟨_, p', rfl⟩
  refine Function.Injective.of_comp_right (fun α β h' =>
    FundamentalGroup.map_injective_of_pathConnectedSpace b h p' ?_)
    (FundamentalGroup.map_homeomorph_bijective hb'.toHomeomorph p').2
  exact ((map_comp_apply _ _ _ _).trans h').trans (map_comp_apply _ _ _ _).symm

/-- The class of the loop that turns `p` times along the first circle and `q` times along the
second. -/
private abbrev torusClass (p q : ℤ) :
    FundamentalGroup (Circle × Circle) (Circle.exp 0, Circle.exp 0) :=
  fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop 0 0 p q))

/-- A map of the torus is injective on fundamental groups if the image of the first circle has
infinite order, and the image of the second has infinite order after a homomorphism that kills the
first. -/
private theorem injective_map_torus (b : C(Circle × Circle, X)) {H : Type*} [Group H]
    (F : FundamentalGroup X (b (Circle.exp 0, Circle.exp 0)) →* H)
    (h1 : F (FundamentalGroup.map b _ (torusClass 1 0)) = 1)
    (h2 : ¬ IsOfFinOrder (F (FundamentalGroup.map b _ (torusClass 0 1))))
    (h3 : ¬ IsOfFinOrder (FundamentalGroup.map b _ (torusClass 1 0))) :
    Function.Injective (FundamentalGroup.map b (Circle.exp 0, Circle.exp 0)) := by
  rw [injective_iff_map_eq_one]
  intro α hα
  obtain ⟨r, s, rfl⟩ : ∃ r s : ℤ, α = torusClass 1 0 ^ r * torusClass 0 1 ^ s := by
    refine ⟨Multiplicative.toAdd (torusEquiv _ _ α).1, Multiplicative.toAdd (torusEquiv _ _ α).2,
      (torusEquiv (Circle.exp 0) (Circle.exp 0)).injective ?_⟩
    rw [map_mul, map_zpow, map_zpow, torusEquiv_torusLoop, torusEquiv_torusLoop]
    refine Prod.ext ?_ ?_ <;> apply Multiplicative.toAdd.injective <;> simp
  rw [map_mul, map_zpow, map_zpow] at hα
  have hs : s = 0 := by
    by_contra hs
    refine h2 (isOfFinOrder_iff_zpow_eq_one.2 ⟨s, hs, ?_⟩)
    have := congrArg F hα
    rwa [map_mul, map_zpow, map_zpow, h1, one_zpow, one_mul, map_one] at this
  subst hs
  rw [zpow_zero, mul_one] at hα ⊢
  have hr : r = 0 := by
    by_contra hr
    exact h3 (isOfFinOrder_iff_zpow_eq_one.2 ⟨r, hr, hα⟩)
  rw [hr, zpow_zero]

end Torus

/-- An element of finite order of a free product vanishes in one of the factors. -/
theorem exists_lift_mulSingle_eq_one {ι : Type*} [DecidableEq ι] [Nontrivial ι] {A : ι → Type*}
    [∀ i, CommGroup (A i)] {x : CoprodI A} (hx : IsOfFinOrder x) :
    ∃ l, CoprodI.lift (Pi.mulSingle l (MonoidHom.id (A l))) x = 1 := by
  classical
  obtain ⟨i, a, u, rfl⟩ := CoprodI.exists_conj_of_isOfFinOrder hx
  obtain ⟨l, hl⟩ := exists_ne i
  refine ⟨l, ?_⟩
  rw [map_mul, map_mul, map_inv, CoprodI.lift_of, mul_inv_eq_one, Pi.mulSingle_eq_of_ne hl.symm,
    MonoidHom.one_apply, mul_one]

variable {K C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q u v : ℤ} {κ : ℝ}

/-- The boundary torus of the exterior of a knot is injective on fundamental groups if the parallel
has infinite order and vanishes in a free product of commutative groups, to whose factors the group
maps non-trivially. -/
theorem isPi1Injective_boundary_of_coprodI (T : Knot.Tube K) {ι : Type*} [DecidableEq ι]
    [Nontrivial ι] {A : ι → Type*} [∀ i, CommGroup (A i)]
    (F : FundamentalGroup ↥T.exterior (boundaryMap T (Circle.exp 0, Circle.exp 0)) →* CoprodI A)
    (h1 : F (FundamentalGroup.map (boundaryMap T) _ (fromPath (Path.Homotopic.Quotient.mk
      (FundamentalGroup.torusLoop 0 0 1 0)))) = 1)
    (h2 : ∀ l, ∃ g, CoprodI.lift (Pi.mulSingle l (MonoidHom.id (A l))) (F g) ≠ 1)
    (h3 : ¬ IsOfFinOrder (FundamentalGroup.map (boundaryMap T) _ (fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop 0 0 1 0))))) :
    IsPi1Injective (TopManifold.boundary 3 ↥T.exterior) := by
  rw [← range_boundaryMap]
  refine isPi1Injective_range (boundaryMap_injective T)
    (injective_map_torus (boundaryMap T) F h1 (fun h => ?_) h3)
  obtain ⟨l, hl⟩ := exists_lift_mulSingle_eq_one h
  obtain ⟨g, hg⟩ := h2 l
  refine hg (map_eq_one_of_map_meridian T ((FundamentalGroup.torusLoop 0 0 0 1).map
    (boundaryMap T).continuous) (fun s => ?_)
      ((CoprodI.lift (Pi.mulSingle l (MonoidHom.id (A l)))).comp F) hl g)
  show T 0 (Complex.arg ((Circle.exp (0 + ((0 : ℤ) : ℝ) * s * (2 * Real.pi)) : Circle) : ℂ),
    ((Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi)) : Circle) : ℂ)) = _
  rw [Knot.Tube.apply_arg_exp, Circle.coe_exp]
  congr 2
  · simp
  · push_cast
    ring_nf

/-- The points of the boundary torus of the tube of a cable that are farthest from the knot. -/
private theorem orbitPoint_radialShrink_one (h : q * v - p * u = 1) (h0 : 0 < κ) (a : Circle) :
    orbitPoint (cableGluing h) (1 + κ * Knot.radialShrink 1 1, a) =
      (a ^ q, ((1 + κ / √2 : ℝ) : ℂ) * (a ^ p : Circle)) := by
  have h1 : (1 + κ * Knot.radialShrink 1 1 : ℂ) =
      ((1 + κ / √2 : ℝ) : ℂ) * ((1 : Circle) : ℂ) := by
    rw [Knot.radialShrink]
    norm_num
    rfl
  have h2 := orbitPoint_mul (cableGluing h) (r := 1 + κ / √2) (by positivity) (1, a)
  rw [← h1, Gluing.homeo_apply, Torus.monomialMap_apply] at h2
  rw [h2]
  have h3 : (cableGluing h).1 = !![u, q; v, p] := rfl
  simp [h3]

/-- The parallel of the tube of a cable is the slope of the companion along which the cable runs. -/
theorem exists_path_map_torusLoop (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) (h0 : 0 < κ)
    (h1 : κ < 1) :
    ∃ δ : Path ((cableTube hC h h0 h1).exteriorInclusion
        (boundaryMap (cableTube hC h h0 h1) (Circle.exp 0, Circle.exp 0)))
        (hC.outerPush (T.basePoint 0)),
      fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map
        (cableTube hC h h0 h1).exteriorInclusion _ (FundamentalGroup.map
          (boundaryMap (cableTube hC h h0 h1)) _ (fromPath (Path.Homotopic.Quotient.mk
            (FundamentalGroup.torusLoop 0 0 1 0))))) =
        FundamentalGroup.map hC.outerPush (T.basePoint 0)
          (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q) := by
  -- the radius grows to `2`
  let R : I → ℝ := fun r => (1 - r) * (1 + κ / √2) + r * 2
  have hR : ∀ r, 1 < R r := fun r => by
    have h2 : 0 < κ / √2 := by positivity
    show 1 < (1 - (r : ℝ)) * (1 + κ / √2) + r * 2
    rcases r.2.1.eq_or_lt with h3 | h3
    · rw [← h3]
      linarith
    · nlinarith [r.2.2]
  let F : I → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun r a =>
    T.solidMap (a ^ q, (R r : ℂ) * (a ^ p : Circle))
  have hF : ∀ r a, F r a ∈ C.complement := fun r a hx => by
    obtain ⟨m, hm, -, hmx⟩ := hC.mem_carrier_iff.1 hx
    rw [T.solidMap_injective hmx, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (hR r).le)] at hm
    exact (hR r).ne' hm
  let H : C(I × I, C.complement) :=
    ⟨fun x => ⟨F x.1 (Circle.exp (2 * Real.pi * x.2)), hF _ _⟩,
      Continuous.subtype_mk (T.isOpenEmbedding_solidMap.continuous.comp (by
        have hs : Continuous fun x : I × I => Circle.exp (2 * Real.pi * (x.2 : ℝ)) := by fun_prop
        have hr : Continuous fun x : I × I => R x.1 := by fun_prop
        exact (hs.zpow q).prodMk ((Complex.continuous_ofReal.comp hr).mul
          (continuous_subtype_val.comp (hs.zpow p))))) _⟩
  let γ := ((FundamentalGroup.torusLoop 0 0 1 0).map
    (boundaryMap (cableTube hC h h0 h1)).continuous).map
      (cableTube hC h h0 h1).exteriorInclusion.continuous
  let γ' := (T.torusLoop 0 p q).map hC.outerPush.continuous
  have hH0 : ∀ s : I, γ s = H (0, s) := fun s => by
    refine Subtype.ext ?_
    show (cableTube hC h h0 h1).solidMap (Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi)),
      ((Circle.exp (0 + ((0 : ℤ) : ℝ) * s * (2 * Real.pi)) : Circle) : ℂ)) =
        T.solidMap (Circle.exp (2 * Real.pi * s) ^ q,
          (R 0 : ℂ) * (Circle.exp (2 * Real.pi * s) ^ p : Circle))
    rw [show 0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi) = 2 * Real.pi * s by push_cast; ring,
      show 0 + ((0 : ℤ) : ℝ) * s * (2 * Real.pi) = 0 by push_cast; ring, Circle.exp_zero,
      Circle.coe_one, solidMap_cableTube, orbitPoint_radialShrink_one h h0]
    simp [R]
  have hH1 : ∀ s : I, γ' s = H (1, s) := fun s => by
    refine Subtype.ext ?_
    show (T.scale 2 two_ne_zero).shrink 1 (T 0 (q * (2 * Real.pi * s),
        Complex.exp (p * (2 * Real.pi * s) * Complex.I))) =
      T.solidMap (Circle.exp (2 * Real.pi * s) ^ q,
        (R 1 : ℂ) * (Circle.exp (2 * Real.pi * s) ^ p : Circle))
    rw [show Complex.exp (p * (2 * Real.pi * s) * Complex.I) =
      (Circle.exp ((p : ℝ) * (2 * Real.pi * s)) : ℂ) by rw [Circle.coe_exp]; push_cast; rfl,
      Knot.Tube.shrink_scale_two_torus, ← Circle.exp_zsmul, ← Circle.exp_zsmul, zsmul_eq_mul,
      zsmul_eq_mul, Knot.Tube.solidMap_exp]
    simp [R]
  let δ : Path ((cableTube hC h h0 h1).exteriorInclusion
      (boundaryMap (cableTube hC h h0 h1) (Circle.exp 0, Circle.exp 0)))
        (hC.outerPush (T.basePoint 0)) :=
    { toFun := fun r => H (r, 0)
      continuous_toFun := H.continuous.comp (Continuous.prodMk_left 0)
      source' := (hH0 0).symm.trans γ.source
      target' := (hH1 0).symm.trans γ'.source }
  refine ⟨δ, ?_⟩
  rw [show T.meridianClass 0 ^ p * T.parallelClass 0 ^ q =
    fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q)) from
      (T.torus_eq_zpow_mul_zpow 0 (T.torusLoop 0) (fun _ _ _ => rfl) p q).symm]
  refine transport_of_freeHomotopy H (fun r => Subtype.ext ?_) γ γ' δ hH0 hH1 fun r => rfl
  show F r (Circle.exp (2 * Real.pi * ((0 : I) : ℝ))) =
    F r (Circle.exp (2 * Real.pi * ((1 : I) : ℝ)))
  rw [Icc.coe_zero, Icc.coe_one, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]

end FurtherTheorems.GraphKnot

end

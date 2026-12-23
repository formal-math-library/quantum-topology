/-
The core of a solid torus in the resolved conifold, and homomorphisms on the relative classes.
-/
import Canon.Braid.Closure
import Canon.Homfly.FramedAnnulus.SkeinCount.Thickening
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldSphere
import Canon.Lemmas.FurtherProofs.SkeinCount.SolidTorus
import Canon.Lemmas.Surface.CurveSystem

/-!
# Solid tori in the resolved conifold

The core of a solid torus `L` in the resolved conifold `X` bounds a disc, and `H₂(X, L)` is free on
the zero section and this disc.

## Main results

* `SkeinCount.exists_coreDisc`: the disc.
* `SkeinCount.exists_hom`: homomorphisms with given values on the generators.
-/

open AlgebraicTopology ConifoldTransition JHolomorphic Metric Set SkeinsOnBranes Topology

noncomputable section

namespace SkeinCount

variable {X : Type} [TopologicalSpace X] {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
  {i : thickening Homfly.Annulus.region → X}

/-- A solid torus has the homotopy type of the circle, by the direction from the axis. -/
theorem exists_torusHomotopyEquiv (hi : IsEmbedding i) :
    ∃ h : ContinuousMap.HomotopyEquiv (range i) Circle, ∀ p : thickening Homfly.Annulus.region,
      (h.toFun ⟨i p, mem_range_self p⟩ : ℂ) =
        Homfly.shadow p / (‖Homfly.shadow p‖ : ℂ) := by
  obtain ⟨h, hh⟩ := exists_annulusHomotopyEquiv
  refine ⟨hi.toHomeomorph.symm.toHomotopyEquiv.trans h, fun p => Eq.trans ?_ (hh p)⟩
  exact congrArg (fun q => (h.toFun q : ℂ)) (hi.toHomeomorph.symm_apply_apply p)

/-- The core of the thickened annulus. -/
theorem cyl_core (t : ℝ) : Braid.ClosedBraid.cyl (3 / 2, 0) t =
    !₂[(3 / 2 * Complex.exp (t * Complex.I)).re, (3 / 2 * Complex.exp (t * Complex.I)).im, 0] := by
  have h2 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; rfl
  rw [← h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rfl

/-- The core of the solid torus bounds a disc in the resolved conifold. -/
theorem exists_coreDisc (he : IsEmbedding e) (hr : range e = resolvedConifold)
    (hi : Continuous i) : ∃ u : ℂ → X, ContinuousOn u (closedBall 0 1) ∧
      ∀ t : ℝ, ∃ h,
        u (Complex.exp (t * Complex.I)) = i ⟨Braid.ClosedBraid.cyl (3 / 2, 0) t, h⟩ := by
  have : SimplyConnectedSpace X := by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    exact (((he.toHomeomorph.trans (Homeomorph.setCongr hr)).toHomotopyEquiv).trans
      ((zeroSectionHomotopyEquiv fun _ hx => hx.1).symm.trans
        zeroSectionHomeomorphSphere.toHomotopyEquiv)).simplyConnectedSpace
  have hm : ∀ z : sphere (0 : ℂ) 1, (!₂[(3 / 2 * z : ℂ).re, (3 / 2 * z : ℂ).im, 0] :
      EuclideanSpace ℝ (Fin 3)) ∈ thickening Homfly.Annulus.region := fun z => by
    refine Homfly.Annulus.mem_thickening_region.2 ?_
    rw [show Homfly.shadow !₂[(3 / 2 * z : ℂ).re, (3 / 2 * z : ℂ).im, 0] = 3 / 2 * z from rfl,
      norm_mul, mem_sphere_zero_iff_norm.1 z.2]
    norm_num
  let c : C(sphere (0 : ℂ) 1, X) := ⟨fun z => i ⟨_, hm z⟩, hi.comp (by fun_prop)⟩
  let r : C(Circle, sphere (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩, by fun_prop⟩
  have hc : c.Nullhomotopic :=
    (Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace (c.comp r)).comp_left
      (⟨fun z => ⟨z, z.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(sphere (0 : ℂ) 1, Circle))
  obtain ⟨G, hG⟩ : ∃ G : C(closedBall (0 : ℂ) 1, X),
      ∀ z : sphere (0 : ℂ) 1, G ⟨z, sphere_subset_closedBall z.2⟩ = c z := by
    obtain ⟨y, hy⟩ := hc
    obtain ⟨F⟩ := hy.symm
    have hn : ∀ p : unitInterval × sphere (0 : ℂ) 1,
        ‖(p.1 : ℝ) • (p.2 : ℂ)‖ = (p.1 : ℝ) := fun p => by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one, Real.norm_of_nonneg p.1.2.1]
    let q : unitInterval × sphere (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun p =>
      ⟨(p.1 : ℝ) • (p.2 : ℂ), mem_closedBall_zero_iff.2 ((hn p).trans_le p.1.2.2)⟩
    have hq : Continuous q := Continuous.subtype_mk (by fun_prop) _
    have hs : Function.Surjective q := fun w =>
      ⟨(⟨‖(w : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩,
        ⟨Complex.exp (Complex.arg w * Complex.I),
          mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)⟩), Subtype.ext (by
        show ‖(w : ℂ)‖ • Complex.exp (Complex.arg w * Complex.I) = (w : ℂ)
        rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I])⟩
    have hF : ∀ p p', q p = q p' → F p = F p' := by
      rintro ⟨t, z⟩ ⟨t', z'⟩ h
      have h' : (t : ℝ) • (z : ℂ) = (t' : ℝ) • (z' : ℂ) := congrArg Subtype.val h
      have ht : t = t' :=
        Subtype.ext ((hn (t, z)).symm.trans ((congrArg norm h').trans (hn (t', z'))))
      rcases eq_or_ne (t : ℝ) 0 with h0 | h0
      · rw [← ht, show t = 0 from Subtype.ext h0]
        exact (F.apply_zero z).trans (F.apply_zero z').symm
      · rw [← ht] at h' ⊢
        exact congrArg (fun w => F (t, w)) (Subtype.ext (smul_right_injective ℂ h0 h'))
    refine ⟨⟨fun w => F (Function.surjInv hs w),
      (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.2 ((map_continuous F).congr fun p =>
        hF p (Function.surjInv hs (q p)) (Function.surjInv_eq hs (q p)).symm)⟩, fun z => ?_⟩
    have h1 : q (1, z) = ⟨z, sphere_subset_closedBall z.2⟩ := Subtype.ext (one_smul ℝ (z : ℂ))
    exact (hF (Function.surjInv hs ⟨z, sphere_subset_closedBall z.2⟩) (1, z)
      ((Function.surjInv_eq hs _).trans h1.symm)).trans (F.apply_one z)
  let u : ℂ → X := Function.extend Subtype.val G fun _ => G ⟨0, by simp⟩
  have hu : ∀ z : closedBall (0 : ℂ) 1, u z = G z := fun z =>
    Subtype.val_injective.extend_apply _ _ z
  refine ⟨u, continuousOn_iff_continuous_domRestrict.2 (G.continuous.congr fun z => (hu z).symm),
    fun t => ?_⟩
  have ht : Complex.exp (t * Complex.I) ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t)
  exact ⟨cyl_core t ▸ hm ⟨_, ht⟩, (hu ⟨_, sphere_subset_closedBall ht⟩).trans ((hG ⟨_, ht⟩).trans
    (congrArg i (Subtype.ext (cyl_core t).symm)))⟩

/-- The boundary of a disc turns `n` times if it runs `n` times along the core. -/
theorem turn_disc {h : ContinuousMap.HomotopyEquiv (range i) Circle}
    (hh : ∀ p : thickening Homfly.Annulus.region,
      (h.toFun ⟨i p, mem_range_self p⟩ : ℂ) = Homfly.shadow p / (‖Homfly.shadow p‖ : ℂ))
    {u : ℂ → X} (hu : ContinuousOn u (closedBall 0 1)) {n : ℤ} (hc : ∀ t : ℝ, ∃ h,
      u (Complex.exp (t * Complex.I)) = i ⟨Braid.ClosedBraid.cyl (3 / 2, 0) (n * t), h⟩) :
    turn h.toFun ((relativeHomology.boundary ℤ univ (range i) (subset_univ _) 1).hom
      (discClass (range i) u)) = 2 * Real.pi * n := by
  have hz : ∀ z ∈ sphere (0 : ℂ) 1, ∃ p : thickening Homfly.Annulus.region, u z = i p ∧
      Homfly.shadow p = 3 / 2 * z ^ n := fun z hz => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Complex.exp (t * Complex.I) = z := ⟨z.arg, by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at this⟩
    obtain ⟨hp, hp'⟩ := hc t
    refine ⟨_, hp', ?_⟩
    show Homfly.shadow (Braid.ClosedBraid.cyl (3 / 2, 0) (n * t)) = _
    rw [cyl_core, ← Complex.exp_int_mul, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
    rfl
  have hL : MapsTo u (sphere 0 1) (range i) := fun z h => by
    obtain ⟨p, hp, -⟩ := hz z h
    exact ⟨p, hp.symm⟩
  refine turn_boundary_discClass hu hL h.toFun fun z h' => ?_
  obtain ⟨p, hp, hp'⟩ := hz z h'
  refine (congrArg (fun q => (h.toFun q : ℂ)) (Subtype.ext hp)).trans ((hh p).trans ?_)
  rw [hp', norm_mul, norm_zpow, mem_sphere_zero_iff_norm.1 h', one_zpow]
  norm_num

/-- The boundary of a disc that caps the core turns once. -/
theorem turn_coreDisc {h : ContinuousMap.HomotopyEquiv (range i) Circle}
    (hh : ∀ p : thickening Homfly.Annulus.region,
      (h.toFun ⟨i p, mem_range_self p⟩ : ℂ) = Homfly.shadow p / (‖Homfly.shadow p‖ : ℂ))
    {u : ℂ → X} (hu : ContinuousOn u (closedBall 0 1)) (hc : ∀ t : ℝ, ∃ h,
      u (Complex.exp (t * Complex.I)) = i ⟨Braid.ClosedBraid.cyl (3 / 2, 0) t, h⟩) :
    turn h.toFun ((relativeHomology.boundary ℤ univ (range i) (subset_univ _) 1).hom
      (discClass (range i) u)) = 2 * Real.pi :=
  (turn_disc hh hu (n := 1) fun t => by
    rw [Int.cast_one, one_mul]
    exact hc t).trans (by simp)

/-- There are homomorphisms with any values on the zero section and on a disc that caps the core. -/
theorem exists_hom (he : IsEmbedding e) (hr : range e = resolvedConifold) (hi : IsEmbedding i)
    {P : OnePoint ℂ → X} (hP : ∀ z, e (P z) = (sphereVector z, 0)) {u : ℂ → X}
    (hu : ContinuousOn u (closedBall 0 1)) (hc : ∀ t : ℝ, ∃ h, u (Complex.exp (t * Complex.I)) =
      i ⟨Braid.ClosedBraid.cyl (3 / 2, 0) t, h⟩) (a b : ℤ × ℤ) :
    ∃ d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ,
      d ((relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ (range i))
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)) = a ∧
      d (discClass (range i) u) = b := by
  obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hi
  let x := (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ (range i))
    (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)
  let T : ℤ × ℤ →+ relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 :=
    (zmultiplesHom _ x).coprod (zmultiplesHom _ (discClass (range i) u))
  have hT : Function.Bijective T :=
    bijective_relativeClass h (bijective_zsmul_zeroSection he hr hP) (turn_coreDisc hh hu hc)
  let φ := (AddEquiv.ofBijective T hT).symm
  have hx : φ x = (1, 0) := (AddEquiv.ofBijective T hT).symm_apply_eq.2
    (show x = (1 : ℤ) • x + (0 : ℤ) • discClass (range i) u by simp)
  have hb : φ (discClass (range i) u) = (0, 1) := (AddEquiv.ofBijective T hT).symm_apply_eq.2
    (show _ = (0 : ℤ) • x + (1 : ℤ) • discClass (range i) u by simp)
  refine ⟨((zmultiplesHom _ a).coprod (zmultiplesHom _ b)).comp φ.toAddMonoidHom, ?_, ?_⟩
  · exact (congrArg (fun k : ℤ × ℤ => k.1 • a + k.2 • b) hx).trans (by simp)
  · exact (congrArg (fun k : ℤ × ℤ => k.1 • a + k.2 • b) hb).trans (by simp)

/-- A solid torus in a fibre of the resolved conifold. -/
def fibreTorus (p : thickening Homfly.Annulus.region) : resolvedConifold :=
  ⟨(![0, 0, 1], ![![Homfly.shadow p, ((p : EuclideanSpace ℝ (Fin 3)) 2 : ℂ)], 0]), by
    constructor
    · simp [dotProduct, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [lineProjection, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num⟩

/-- The solid torus in the fibre is embedded. -/
theorem isEmbedding_fibreTorus : IsEmbedding fibreTorus := by
  have hs : Continuous Homfly.shadow := Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1))
  let g : resolvedConifold → EuclideanSpace ℝ (Fin 3) := fun x =>
    !₂[(x.1.2 0 0).re, (x.1.2 0 0).im, (x.1.2 0 1).re]
  have hg : Continuous g := by fun_prop
  have hc : Continuous fibreTorus := by
    refine Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun k =>
      continuous_pi fun l => ?_)) _
    fin_cases k <;> fin_cases l
    exacts [hs.comp continuous_subtype_val, Complex.continuous_ofReal.comp (by fun_prop),
      continuous_const, continuous_const]
  refine IsEmbedding.of_comp hc hg ?_
  rw [show g ∘ fibreTorus = Subtype.val from funext fun p => by
    ext k
    fin_cases k <;> rfl]
  exact IsEmbedding.subtypeVal

end SkeinCount

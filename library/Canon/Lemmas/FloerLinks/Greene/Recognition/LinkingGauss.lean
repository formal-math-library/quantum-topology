/-
The linking number read by circle maps of a complement is the Gauss linking number.
-/
import Canon.Lemmas.Export.CGP.SphereGluing.Change
import Canon.Lemmas.FloerLinks.Greene.Recognition.Linking
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Topology.CircleClass

/-!
# Linking by circle maps and by the integral of Gauss

For a knot of space, seen in the three-sphere, a map of the complement to the circle which winds
once on the meridian of a positive tube winds on a loop as often as the loop links the knot.

## Main results

* `FloerLinks.Greene.hasWinding_iff_fundamentalGroupEquiv`: the winding is the class in the
  group of the circle.
* `FloerLinks.Greene.hasLinking_linkingWith`: the linking number is the one of Gauss.
-/

open Metric Set
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FloerLinks.Greene

/-- The winding of a closed curve is its class in the group of the circle. -/
theorem hasWinding_iff_fundamentalGroupEquiv {f : ℝ → Circle} (hf : Continuous f) {z : Circle}
    (p : Path z z) (hp : ∀ s : I, p s = f (2 * π * s)) (d : ℤ) :
    HasWinding f d ↔ Circle.fundamentalGroupEquiv z
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = Multiplicative.ofAdd d := by
  have key : ∀ e : ℤ, HasWinding f e → Circle.fundamentalGroupEquiv z
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = Multiplicative.ofAdd e := by
    rintro e ⟨l, hl, hle, hl2⟩
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff p ⟨fun s => l (2 * π * s), by fun_prop⟩
      (fun s => (hle _).trans (hp s).symm) e).2 ?_
    simp [hl2]
  refine ⟨key d, fun h => ?_⟩
  have hcl : f (2 * π) = f 0 := by
    have h0 := hp 0
    have h1 := hp 1
    rw [p.source, show 2 * π * ((0 : I) : ℝ) = 0 by simp] at h0
    rw [p.target, show 2 * π * ((1 : I) : ℝ) = 2 * π by simp] at h1
    exact h1.symm.trans h0
  obtain ⟨e, he⟩ := exists_hasWinding hf hcl
  rwa [Multiplicative.ofAdd.injective (h.symm.trans (key e he))]

/-- The winding of a circle map on the loops at a point. -/
def windingHom {X : Type*} [TopologicalSpace X] (Θ : C(X, Circle)) (b : X) :
    FundamentalGroup X b →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv _).toMonoidHom.comp (FundamentalGroup.map Θ b)

/-- The winding does not depend on the base point. -/
theorem windingHom_mulEquivOfPath {X : Type*} [TopologicalSpace X] (Θ : C(X, Circle)) {b b' : X}
    (q : Path b b') (g : FundamentalGroup X b) :
    windingHom Θ b' (FundamentalGroup.fundamentalGroupMulEquivOfPath q g) = windingHom Θ b g := by
  show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map _ b'
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q g)) = Circle.fundamentalGroupEquiv _ _
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    Circle.fundamentalGroupEquiv_mulEquivOfPath]

variable {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The inclusion of the complement in space into the complement in the sphere. -/
def complementToSphere (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    C(↥(range (k 0))ᶜ, k.toSphere.complement) :=
  ⟨fun y => ⟨Knot.stereoInv y, fun h => y.2 <| by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    rw [Subsingleton.elim i 0, Knot.Link.toSphere_apply] at hs
    exact ⟨s, Knot.stereoInv_injective hs⟩⟩,
    (Knot.continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩

/-- A positive tube of the knot in the sphere thins to one which comes from space, with a
meridian homotopic to the meridian of the given one in the complement. -/
theorem exists_spaceTube (U : Knot.Tube k.toSphere)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (S : Knot.Tube k) (c : ℝ), 0 < c ∧ 0 < S.coreFrameDet 0 ∧ ∀ t : ℝ,
      Knot.stereoInv (S 0 (0, Complex.exp (t * Complex.I))) =
        U 0 (0, (c : ℂ) * Complex.exp (t * Complex.I)) := by
  obtain ⟨s, hs, hpole⟩ : ∃ s : ℝ, 0 ≤ s ∧
      ∀ p : ℝ × ℂ, U 0 (p.1, Knot.radialShrink s p.2) ≠ Knot.spherePole := by
    by_cases h : ∃ p : ℝ × ℂ, U 0 p = Knot.spherePole
    · obtain ⟨⟨t₀, w₀⟩, h₀⟩ := h
      have hw : w₀ ≠ 0 := by
        rintro rfl
        rw [U.core, Knot.Link.toSphere_apply] at h₀
        exact Knot.stereoInv_ne_spherePole _ h₀
      have hn : 0 < Complex.normSq w₀ := Complex.normSq_pos.2 hw
      refine ⟨(Complex.normSq w₀)⁻¹, inv_nonneg.2 hn.le, fun p hp => ?_⟩
      have he := (U.injective (hp.trans h₀.symm)).2.1
      have hlt := Knot.mul_normSq_radialShrink_lt (inv_nonneg.2 hn.le) p.2
      rw [he, inv_mul_cancel₀ hn.ne'] at hlt
      exact lt_irrefl _ hlt
    · exact ⟨0, le_rfl, fun p hp => h ⟨_, hp⟩⟩
  obtain ⟨S, hS⟩ := (U.squeeze (fun _ => s) fun _ => hs).exists_toSphere_eq fun i p => by
    rw [Subsingleton.elim i 0]
    exact hpole p
  have hpos : S.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := by
    rw [hS]
    exact Export.SphereGluing.preservesOrientation_squeeze hU _ _
  have hc : 0 < (√(1 + s))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  refine ⟨S, (√(1 + s))⁻¹, hc, S.preservesOrientation_toSphere_iff.1 hpos, fun t => ?_⟩
  have h := congrArg (fun T : Knot.Tube k.toSphere => T 0 (0, Complex.exp (t * Complex.I))) hS
  refine Eq.trans h ?_
  show U 0 (0, Knot.radialShrink s _) = _
  rw [Knot.radialShrink, Complex.real_smul, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]

/-- **The linking number is the one of Gauss**: a loop of space off the knot links it, in the
sphere, as often as its linking integral says. -/
theorem hasLinking_linkingWith (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓ : ∀ z, ℓ z ∉ range (k 0)) :
    HasLinking k.toSphere (fun t => Knot.stereoInv (ℓ (Circle.exp t)))
      (Knot.linkingWith ((k.contDiff 0).of_le (by simp)) (k.periodic 0) ℓ hℓ) := by
  intro U hU Θ hΘ γ' hγ'
  set hK : ContDiff ℝ 1 (k 0) := (k.contDiff 0).of_le (by simp)
  obtain ⟨S, c, hc, hS, hSU⟩ := exists_spaceTube U hU
  -- the meridian of the thinned tube winds once
  let μ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (S.meridianLoop 0))
  have hW : windingHom (Θ.comp (complementToSphere k)) (S.framingBase 0) μ =
      Multiplicative.ofAdd 1 := by
    let e : ℝ → ↥(range (k 0))ᶜ := fun t =>
      ⟨S 0 (0, Complex.exp (t * Complex.I)), S.apply_notMem_range 0 0 (Complex.exp_ne_zero _)⟩
    let m : I × ℝ → ℂ := fun p => (((1 - p.1 : ℝ) + p.1 * c : ℝ) : ℂ) *
      Complex.exp (p.2 * Complex.I)
    have hm : ∀ p, m p ≠ 0 := fun p => mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt (by
      rcases (p.1.2.1).eq_or_lt with h | h
      · rw [← h]; norm_num
      · exact add_pos_of_nonneg_of_pos (by linarith [p.1.2.2]) (mul_pos h hc))))
      (Complex.exp_ne_zero _)
    have hF : ∀ p, U 0 (0, m p) ∉ k.toSphere.carrier := fun p h => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim i 0] at hs
      exact U.apply_notMem_range 0 0 (hm p) ⟨s, hs⟩
    have hcont : Continuous fun p : I × ℝ => Θ ⟨U 0 (0, m p), hF p⟩ :=
      Θ.continuous.comp (((U.contMDiff 0).continuous.comp
        (by fun_prop : Continuous fun p : I × ℝ => ((0 : ℝ), m p))).subtype_mk _)
    have hper : ∀ s : I, m (s, 2 * π) = m (s, 0) := fun s => by
      simp [m, Complex.exp_two_pi_mul_I]
    have hw := HasWinding.of_homotopy ⟨_, hcont⟩
      (fun s => congrArg Θ (Subtype.ext (congrArg (fun z => U 0 (0, z)) (hper s))))
      (hΘ (fun t => ⟨U 0 (0, m (0, t)), hF _⟩) fun t => by simp [m])
    have he : (fun t => Θ (complementToSphere k (e t))) =
        fun t => Θ ⟨U 0 (0, m (1, t)), hF _⟩ := funext fun t => congrArg Θ (Subtype.ext (by
      show Knot.stereoInv _ = U 0 (0, m (1, t))
      rw [hSU]
      simp [m]))
    have hec : Continuous fun t => Θ (complementToSphere k (e t)) := by
      rw [he]
      exact hcont.comp (continuous_const.prodMk continuous_id)
    refine (hasWinding_iff_fundamentalGroupEquiv hec
      ((S.meridianLoop 0).map (Θ.comp (complementToSphere k)).continuous) (fun s => ?_) 1).1
      (he ▸ hw)
    refine congrArg (fun y => Θ (complementToSphere k y)) (Subtype.ext ?_)
    show S 0 (0, _) = S 0 (0, _)
    congr 3
    push_cast
    ring
  have hL : Knot.linkingHom hK (k.periodic 0) (S.framingBase 0) μ = Multiplicative.ofAdd 1 := by
    have h := Knot.toAdd_linkingHom_mul hK (k.periodic 0) (γ := S.meridian 0 0)
      (((S.meridian 0).contDiff 0).of_le (by simp))
      (fun u t h => S.apply_notMem_range 0 0 (Complex.exp_ne_zero _) ⟨u, h⟩) (S.meridianLoop 0)
      (fun s => by
        show S 0 (0, _) = S 0 (0, _)
        congr 3
        push_cast
        ring)
    rw [S.linkingIntegral_meridian 0, Real.sign_of_pos hS] at h
    refine Multiplicative.toAdd.injective (Int.cast_injective (α := ℝ) ?_)
    have h' := mul_right_cancel₀ (by positivity : (4 * π : ℝ) ≠ 0)
      (h.trans (mul_comm _ _) : _ = (1 : ℝ) * (4 * π))
    simpa using h'
  -- so the two classes agree
  have : PathConnectedSpace ↥(range (k 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (S.isPathConnected_compl_range 0)
  have key := Knot.monoidHom_int_eq_of_forall_eq_one μ μ
    (fun φ hφ g => S.map_eq_one_of_map_meridian 0 (S.meridianLoop 0) (fun _ => rfl) φ hφ g)
    _ _ hW hL
  let ℓ' : C(Circle, ↥(range (k 0))ᶜ) := ⟨fun z => ⟨ℓ z, hℓ z⟩, ℓ.continuous.subtype_mk _⟩
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (FundamentalGroup.circleLoop ℓ'))
  have hg : windingHom (Θ.comp (complementToSphere k)) (ℓ' 1) g =
      Multiplicative.ofAdd (Knot.linkingWith hK (k.periodic 0) ℓ hℓ) := by
    rw [← windingHom_mulEquivOfPath (Θ.comp (complementToSphere k))
      (PathConnectedSpace.somePath (ℓ' 1) (S.framingBase 0)) g, key,
      Knot.linkingHom_mulEquivOfPath]
    exact Knot.linkingHom_fromPath_circleLoop hK (k.periodic 0) ℓ'
  have hf : Continuous fun t => Θ (complementToSphere k (ℓ' (Circle.exp t))) := by fun_prop
  have he : (fun t => Θ (γ' t)) = fun t => Θ (complementToSphere k (ℓ' (Circle.exp t))) :=
    funext fun t => congrArg Θ (Subtype.ext (hγ' t))
  rw [he]
  exact (hasWinding_iff_fundamentalGroupEquiv hf
    ((FundamentalGroup.circleLoop ℓ').map (Θ.comp (complementToSphere k)).continuous)
    (fun s => rfl) _).2 hg

end FloerLinks.Greene

end

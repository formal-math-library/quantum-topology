import Canon.Bridge.Proofs.Kirby.FibreMeridian
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FurtherTheory.MeridianCircle.Disks
import Canon.Lemmas.Knot.ComplementInclusion
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.MeridianConj
import Canon.Lemmas.Knot.PeripheralCircles
import Canon.Lemmas.Knot.SphereFramingLinking

/-!
# Meridians of a link

A meridian of a component of a link can be read as a curve or as an element of the group of the
link.  `Canon.Link.IsMeridian` says that a closed curve of period one runs along the edge of an
embedded disc that the link crosses once, at the centre; `Knot.Link.IsMeridianCircle` says that a
subset is the boundary circle of a meridian disk; and `Knot.Link.IsMeridian` says that an
element of the group of a link of the 3-sphere is the class of such a circle, in the direction of
the right-hand rule.

## Main statements

* `Published.Links.Meridian.isMeridian_iff_isMeridianCircle`,
  `Published.Links.Meridian.isMeridian_iff_ofPeriodOne`: a closed curve is a meridian exactly when
  its image is a meridian circle.
* `Published.Links.Meridian.isMeridian`: the elements of the group that are meridians are exactly
  the classes of the simple closed curves that are meridians and have linking number `1` with the
  component.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Real Set Metric FundamentalGroup

namespace Published.Links.Meridian

/-- Euclidean 3-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### Curves -/

section Curve

variable {n : ℕ} {L : Knot.Link (𝓡 3) E n} {i : Fin n}

/-- The boundary circle of a fibre of a tube in exponential coordinates. -/
private theorem range_fibre_circle (T : Knot.Tube L) (a : Fin n) (t : ℝ) :
    (range fun θ : ℝ => T a (t, Complex.exp (θ * Complex.I))) =
      (fun z => T a (t, z)) '' sphere 0 1 := by
  rw [show (fun θ : ℝ => T a (t, Complex.exp (θ * Complex.I))) =
      (fun z => T a (t, z)) ∘ circleMap 0 1 from
    funext fun θ => by simp [circleMap], range_comp, range_circleMap, abs_one]

/-- A meridian disc of the form of period one of a link is a meridian disk of the link. -/
theorem exists_meridianDisk {η : ℂ → E} (h : L.toPeriodOne.IsMeridianDisc i η) :
    ∃ (t : ℝ) (v : TangentSpace (𝓡 3) (L i t)) (D : SingularInstanton.MeridianDisk L i t v),
      ∀ w, D w = η w := by
  obtain ⟨t, h0, hne⟩ := h.crosses
  refine ⟨2 * π * t, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) η 0 (1 : ℂ), ⟨η, h.smooth.contMDiff, fun w hw => ?_,
    h.injOn, h0, fun w hw j s e => ?_, fun w e => ?_, rfl⟩, fun w => rfl⟩
  · rw [mfderiv_eq_fderiv]
    exact h.immersed w (by simpa using hw)
  · by_contra hw0
    refine h.avoids w (by simpa using hw) hw0 ?_
    rw [Knot.Link.image_toPeriodOne, e]
    exact mem_iUnion.2 ⟨j, s, rfl⟩
  · rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at e
    refine hne ((2 * π) • w) ?_
    rw [map_smul]
    show _ = deriv (fun s => L i (2 * π * s)) t
    rw [Knot.Link.deriv_curve_comp_const_mul]
    exact congrArg ((2 * π) • ·) ((show fderiv ℝ η 0 w = fderiv ℝ (L i) (2 * π * t) (1 : ℝ) from
      e).trans fderiv_apply_one_eq_deriv)

/-- **Meridians as curves.**  A closed curve `c` is a meridian of the `i`-th component of the form
of period one of a link `L`, in the sense of `Canon.Link.IsMeridian`, exactly when its image is a
meridian circle of the `i`-th component of `L`, in the sense of `Knot.Link.IsMeridianCircle`. -/
theorem isMeridian_iff_isMeridianCircle {c : ℝ → E} :
    L.toPeriodOne.IsMeridian i c ↔ L.IsMeridianCircle i (range c) := by
  constructor
  · rintro ⟨η, hη, hc⟩
    obtain ⟨t, v, D, hD⟩ := exists_meridianDisk hη
    exact ⟨t, v, D, hc.trans (image_congr fun w _ => (hD w).symm)⟩
  · rintro ⟨t, v, D, hc⟩
    obtain ⟨T, hT⟩ := FurtherTheory.exists_tube_circle D
    exact ⟨_, T.isMeridianDisc_fibre i t,
      hc.trans (image_congr fun w hw => (hT w (mem_sphere_zero_iff_norm.1 hw)).symm)⟩

/-- The same for any link `M` of period one: a closed curve `c` is a meridian of a component of `M`,
in the sense of `Canon.Link.IsMeridian`, exactly when its image is a meridian circle of that
component of the form of period `2π` of `M`, in the sense of `Knot.Link.IsMeridianCircle`. -/
theorem isMeridian_iff_ofPeriodOne {M : Canon.Link} {j : Fin M.numComponents} {c : ℝ → E} :
    M.IsMeridian j c ↔
      (Knot.Link.ofPeriodOne M (Equiv.refl _)).IsMeridianCircle j (range c) := by
  rw [← isMeridian_iff_isMeridianCircle]
  obtain ⟨m, f, _, _, _, _⟩ := M
  have key : ∀ (f' : Fin m → ℝ → E) (_ : f' = f) (h₁ h₂ h₃ h₄),
      Canon.Link.IsMeridian ⟨m, f, ‹_›, ‹_›, ‹_›, ‹_›⟩ j c ↔
        Canon.Link.IsMeridian ⟨m, f', h₁, h₂, h₃, h₄⟩ j c := by
    rintro _ rfl _ _ _ _
    rfl
  exact key _ (funext fun i => funext fun t => congrArg (f i)
    (inv_mul_cancel_left₀ (by positivity) t)) _ _ _ _

end Curve

/-! ### Loops along one circle -/

/-- Two loops that run once along one simple closed curve are carried to one another by a path,
up to inversion. -/
theorem exists_transport_of_range_eq {X : Type*} [TopologicalSpace X] [T2Space X] {c c' : ℝ → X}
    (hc : Continuous c) (hc' : Continuous c') (hp : Function.Periodic c (2 * π))
    (hp' : Function.Periodic c' (2 * π)) (hi : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * π))
    (hi' : ∀ s t, c' s = c' t → ∃ k : ℤ, s - t = k * (2 * π)) (hr : range c = range c') {b b' : X}
    (γ : Path b b) (γ' : Path b' b') (hγ : ∀ s : I, γ s = c (2 * π * s))
    (hγ' : ∀ s : I, γ' s = c' (2 * π * s)) :
    ∃ δ : Path b b', fundamentalGroupMulEquivOfPath δ (fromPath (.mk γ)) = fromPath (.mk γ') ∨
      fundamentalGroupMulEquivOfPath δ (fromPath (.mk γ)) = (fromPath (.mk γ'))⁻¹ := by
  obtain ⟨ε, θ, hθ, hcθ⟩ := Circle.exists_orderIso_flip_of_range_eq hc hc' hp hp' hi hi' hr
  have hf : Continuous (Knot.Link.flip ε) := by
    cases ε
    · exact continuous_id
    · exact continuous_neg
  have hper : ∀ u, c' (Knot.Link.flip ε (u + 2 * π)) = c' (Knot.Link.flip ε u) := fun u => by
    cases ε
    · exact hp' u
    · show c' (-(u + 2 * π)) = c' (-u)
      rw [neg_add, ← sub_eq_add_neg, hp'.sub_eq]
  have hθc : Continuous θ := θ.continuous
  -- move the parameter `θ u` to `u` along a segment
  let K : C(I × I, X) := ⟨fun q => c' (Knot.Link.flip ε
    ((1 - (q.1 : ℝ)) * θ (2 * π * q.2) + q.1 * (2 * π * q.2))), hc'.comp (hf.comp (by fun_prop))⟩
  have hK : ∀ r, K (r, 0) = K (r, 1) := fun r => by
    have h1 : θ (2 * π * ((1 : I) : ℝ)) = θ (2 * π * ((0 : I) : ℝ)) + 2 * π := by
      rw [← hθ]
      simp
    show c' (Knot.Link.flip ε _) = c' (Knot.Link.flip ε _)
    rw [← hper]
    congr 2
    rw [h1]
    simp only [Icc.coe_zero, Icc.coe_one]
    ring
  have h0 : ∀ s, γ s = K (0, s) := fun s => by
    rw [hγ, hcθ]
    simp [K]
  have h1 : ∀ s : I, K (1, s) = c' (Knot.Link.flip ε (2 * π * s)) := fun s => by simp [K]
  have hb : K (1, 0) = b' := by
    rw [h1, ← γ'.source, hγ']
    cases ε <;> simp [Knot.Link.flip]
  let δ : Path b b' :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := K.continuous.comp (by fun_prop)
      source' := by rw [← h0 0, γ.source]
      target' := hb }
  refine ⟨δ, ?_⟩
  cases ε
  · exact Or.inl (transport_of_freeHomotopy K hK γ γ' δ h0 (fun s => by
      rw [h1, hγ']
      rfl) fun _ => rfl)
  · refine Or.inr ((transport_of_freeHomotopy K hK γ γ'.symm δ h0 (fun s => ?_) fun _ => rfl).trans
      (by rw [Path.Homotopic.Quotient.mk_symm]; rfl))
    rw [h1]
    show γ' (unitInterval.symm s) = c' (-(2 * π * s))
    rw [hγ', unitInterval.coe_symm_eq, ← hp' (-(2 * π * s))]
    congr 1
    ring

/-! ### Elements of the group -/

section Group

variable {n : ℕ} {L : Knot.Link (𝓡 3) E n} {i : Fin n}

/-- The complement of a link of `ℝ³` in the complement of its image in the 3-sphere. -/
def toSphereComplement (L : Knot.Link (𝓡 3) E n) : C(L.complement, L.toSphere.complement) where
  toFun y := ⟨Knot.stereoInv y, (L.toSphere.mem_complement _).2 fun j s h =>
    (L.mem_complement _).1 y.2 j s (Knot.stereoInv_injective h)⟩
  continuous_toFun := Continuous.subtype_mk
    (Knot.continuous_stereoInv.comp continuous_subtype_val) _

/-- A tube of a link of `ℝ³` can be reflected so that it preserves the orientation of the
3-sphere; the boundary circles of its fibres stay the same. -/
theorem exists_positive_tube (T : Knot.Tube L) :
    ∃ T' : Knot.Tube L, T'.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ j t, (range fun θ : ℝ => T' j (t, Complex.exp (θ * Complex.I))) =
        range fun θ : ℝ => T j (t, Complex.exp (θ * Complex.I)) := by
  obtain ⟨c, hc⟩ := T.toSphere.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  refine ⟨T.conjOn c, hc, fun j t => ?_⟩
  have h : ∀ b : Bool, (range fun θ : ℝ => T j (Knot.Tube.discConjIf b
      (t, Complex.exp (θ * Complex.I)))) =
        range fun θ : ℝ => T j (t, Complex.exp (θ * Complex.I)) := by
    intro b
    cases b
    · rfl
    · refine Eq.trans (congrArg range (funext fun θ => congrArg (T j) ?_))
        (neg_surjective.range_comp fun θ : ℝ => T j (t, Complex.exp (θ * Complex.I)))
      show Knot.Tube.discConj (t, Complex.exp (θ * Complex.I)) = _
      rw [Knot.Tube.discConj_apply, ← Complex.exp_conj]
      simp
  exact h (c j)

/-- The meridian of a tube that preserves the orientation of the 3-sphere has Gauss linking
integral `4π` with its component. -/
theorem linkingIntegral_meridian_eq {T : Knot.Tube L}
    (hT : T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) :
    Knot.linkingIntegral (L i) (T.meridian i 0) = 4 * π := by
  have h := (T.toSphere.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair.1 hT) i
  rw [show T.toSphere.meridianPair i = (T.meridianPair i).toSphere from
    Knot.Link.ext fun j t => by fin_cases j <;> rfl, Knot.Link.sphereLinkingNumber_toSphere,
    Knot.Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h
  obtain ⟨k, hk⟩ := (T.meridianPair i).exists_int_linkingIntegral (by decide : (0 : Fin 2) ≠ 1)
  rw [hk, mul_div_cancel_left₀ _ (by positivity : (4 * π : ℝ) ≠ 0), round_intCast] at h
  rw [h, Int.cast_one, mul_one] at hk
  exact hk

/-- The meridian loop of a tube. -/
theorem torusLoop_one_zero {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    (i : Fin n) (s : I) :
    (T.torusLoop i 1 0 s : M) = T i (0, Complex.exp (2 * π * s * Complex.I)) := by
  show T i (((0 : ℤ) : ℝ) * (2 * π * s), Complex.exp (((1 : ℤ) : ℂ) * (2 * π * s) * Complex.I)) = _
  simp

/-- The parallel loop of a tube. -/
theorem torusLoop_zero_one {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    (i : Fin n) (s : I) : (T.torusLoop i 0 1 s : M) = T i (2 * π * s, 1) := by
  show T i (((1 : ℤ) : ℝ) * (2 * π * s), Complex.exp (((0 : ℤ) : ℂ) * (2 * π * s) * Complex.I)) = _
  simp

/-- **Meridians as elements of the group.**  Let `L` be a link of `ℝ³` and let `g` be an element of
the group of its image in the 3-sphere.  Then `g` is a meridian of the `i`-th component, in the
sense of `Knot.Link.IsMeridian`, exactly when `g` is the class, carried to the base point along
some path, of a simple closed curve `c` that is a meridian of this component in the sense of
`Canon.Link.IsMeridian` and whose direction is that of the right-hand rule: its linking number with
the component is `1`, that is, the Gauss linking integral is `4π`. -/
theorem isMeridian {x : L.toSphere.complement} (g : FundamentalGroup L.toSphere.complement x) :
    L.toSphere.IsMeridian i g ↔ ∃ c : ℝ → E, L.toPeriodOne.IsMeridian i c ∧
      L.toPeriodOne.IsExtraCurve c ∧
      Knot.linkingIntegral (L i) (fun t => c ((2 * π)⁻¹ * t)) = 4 * π ∧
      ∃ (y : L.toSphere.complement) (p : Path y y) (γ : Path y x),
        (∀ s : I, (p s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv (c s)) ∧
        fundamentalGroupMulEquivOfPath γ (fromPath (.mk p)) = g := by
  have hπ : (2 * π) ≠ 0 := by positivity
  constructor
  · rintro ⟨S, hS, γ, rfl⟩
    obtain ⟨T₀⟩ := Knot.Tube.nonempty L
    obtain ⟨T, hT, -⟩ := exists_positive_tube T₀
    refine ⟨fun u => T i (0, Complex.exp (2 * π * u * Complex.I)), ?_, ?_, ?_, ?_⟩
    · refine ⟨_, T.isMeridianDisc_fibre i 0, Eq.trans ?_ (range_fibre_circle T i 0)⟩
      have hs : Function.Surjective fun u : ℝ => 2 * π * u := fun y =>
        ⟨y / (2 * π), mul_div_cancel₀ y hπ⟩
      refine Eq.trans (congrArg range (funext fun u => ?_))
        (hs.range_comp fun θ : ℝ => T i (0, Complex.exp (θ * Complex.I)))
      simp
    · have hc : ∀ u : ℝ, Complex.exp (2 * π * u * Complex.I) = (1 : ℝ) • Canon.rimPoint u :=
        fun u => by
          rw [one_smul, Canon.rimPoint_eq]
          push_cast
          rfl
      simp only [hc]
      exact (T.isMeridianDisc_fibre i 0).isExtraCurve (s := 1) ⟨one_pos, le_rfl⟩
    · rw [← linkingIntegral_meridian_eq hT i]
      refine congrArg (Knot.linkingIntegral (L i)) (funext fun t => ?_)
      show T i (0, _) = T i (0, Complex.exp (t * Complex.I))
      congr 3
      push_cast
      field_simp
    · obtain ⟨-, δ, hδ, -⟩ := S.exists_path_meridian_parallel T.toSphere hS hT i
        (S.torusLoop i 1 0) (S.torusLoop i 0 1) (T.toSphere.torusLoop i 1 0)
        (T.toSphere.torusLoop i 0 1) (torusLoop_one_zero S i) (torusLoop_zero_one S i)
        (torusLoop_one_zero T.toSphere i) (torusLoop_zero_one T.toSphere i)
      refine ⟨_, T.toSphere.torusLoop i 1 0, δ.trans γ, torusLoop_one_zero T.toSphere i, ?_⟩
      rw [fundamentalGroupMulEquivOfPath_trans, hδ]
      rfl
  · rintro ⟨c, hc, he, hl, y, p, γ, hp, rfl⟩
    obtain ⟨t, _, D, hD⟩ := isMeridian_iff_isMeridianCircle.1 hc
    obtain ⟨T₀, hT₀⟩ := FurtherTheory.exists_tube_circle D
    have hr : range c = range fun θ : ℝ => T₀ i (t, Complex.exp (θ * Complex.I)) := by
      rw [hD, range_fibre_circle]
      exact image_congr fun w hw => (hT₀ w (mem_sphere_zero_iff_norm.1 hw)).symm
    obtain ⟨T, hT, hTr⟩ := exists_positive_tube T₀
    rw [← hTr] at hr
    -- the curve and the fibre circle in the complement of the link
    have hcm : ∀ s, c s ∈ L.complement := fun s => (L.mem_complement _).2 fun j u e =>
      he.ne_curve j s ((2 * π)⁻¹ * u) (by
        rw [Knot.Link.toPeriodOne_curve, mul_inv_cancel_left₀ hπ]
        exact e.symm)
    let a : ℝ → L.complement := fun s => ⟨c ((2 * π)⁻¹ * s), hcm _⟩
    let m : ℝ → L.complement := fun s =>
      ⟨T i (t, Complex.exp (s * Complex.I)), T.mem_complement i t (Complex.exp_ne_zero _)⟩
    have ha : Continuous a := (he.smooth.continuous.comp (by fun_prop)).subtype_mk _
    have hm : Continuous m :=
      ((T.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _
    have hap : Function.Periodic a (2 * π) := fun s => Subtype.ext (by
      show c ((2 * π)⁻¹ * (s + 2 * π)) = c ((2 * π)⁻¹ * s)
      rw [mul_add, inv_mul_cancel₀ hπ, he.periodic])
    have hmp : Function.Periodic m (2 * π) := fun s => Subtype.ext (by
      show T i (t, Complex.exp (((s + 2 * π : ℝ) : ℂ) * Complex.I)) = _
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      simp [m])
    have hai : ∀ s t, a s = a t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t e => by
      obtain ⟨k, hk⟩ := he.eq_imp _ _ (Subtype.ext_iff.1 e)
      refine ⟨-k, ?_⟩
      have := congrArg ((2 * π) * ·) hk
      simp only [mul_add, mul_inv_cancel_left₀ hπ] at this
      push_cast
      linarith
    have hmi : ∀ s u, m s = m u → ∃ k : ℤ, s - u = k * (2 * π) := fun s u e => by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (T.disc_eq_of_apply_eq (Subtype.ext_iff.1 e))
      refine ⟨k, ?_⟩
      have h2 : ((s - u : ℝ) : ℂ) * Complex.I = ((k * (2 * π) : ℝ) : ℂ) * Complex.I := by
        push_cast
        linear_combination hk
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
    have hrange : range m = range a := by
      have hs : Function.Surjective fun s : ℝ => (2 * π)⁻¹ * s := fun s =>
        ⟨2 * π * s, inv_mul_cancel_left₀ hπ s⟩
      refine (Subtype.val_injective.image_injective) ?_
      rw [← range_comp, ← range_comp]
      exact hr.symm.trans (hs.range_comp c).symm
    let P : Path (a 0) (a 0) :=
      { toFun := fun s => a (2 * π * s)
        continuous_toFun := ha.comp (by fun_prop)
        source' := by simp
        target' := by simpa using hap 0 }
    let Q : Path (m 0) (m 0) :=
      { toFun := fun s => m (2 * π * s)
        continuous_toFun := hm.comp (by fun_prop)
        source' := by simp
        target' := by simpa using hmp 0 }
    obtain ⟨δ, hδ⟩ := exists_transport_of_range_eq hm ha hmp hap hmi hai hrange Q P (fun _ => rfl)
      fun _ => rfl
    -- move the fibre over `0` to the fibre over `t`
    let K : C(I × I, L.complement) :=
      ⟨fun q => ⟨T i (q.1 * t, Complex.exp (2 * π * q.2 * Complex.I)),
        T.mem_complement i _ (Complex.exp_ne_zero _)⟩,
        ((T.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _⟩
    let τ : Path (T.basePoint i) (m 0) :=
      { toFun := fun r => K (r, 0)
        continuous_toFun := K.continuous.comp (by fun_prop)
        source' := Subtype.ext (by simp [K, Knot.Tube.basePoint])
        target' := Subtype.ext (by simp [K, m]) }
    have hτ : fundamentalGroupMulEquivOfPath τ (T.meridianClass i) = fromPath (.mk Q) :=
      transport_of_freeHomotopy K (fun r => Subtype.ext (by simp [K])) (T.torusLoop i 1 0) Q τ
        (fun s => Subtype.ext (by rw [torusLoop_one_zero]; simp [K]))
        (fun s => Subtype.ext (by
          show T i (t, Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I)) = _
          simp [K])) fun _ => rfl
    rw [← hτ, ← fundamentalGroupMulEquivOfPath_trans] at hδ
    -- the linking number excludes the opposite direction
    have hL : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le ENat.LEInfty.out
    let lk : ∀ b : L.complement, FundamentalGroup L.complement b →* Multiplicative ℤ := fun b =>
      (Knot.linkingHom hL (L.periodic i) _).comp (FundamentalGroup.map (L.complementInclusion i) b)
    have hlk : ∀ {b : L.complement} (q : Path b b) {f : ℝ → E}, ContDiff ℝ 1 f →
        (∀ u s, L i u ≠ f s) → (∀ s : I, (q s : E) = f (2 * π * s)) →
        Knot.linkingIntegral (L i) f = 4 * π →
        lk b (fromPath (.mk q)) = Multiplicative.ofAdd 1 := by
      intro b q f hf hne hq h
      have h' := Knot.toAdd_linkingHom_mul hL (L.periodic i) hf hne
        (q.map (L.complementInclusion i).continuous) hq
      rw [h, mul_eq_right₀ (by positivity)] at h'
      exact Multiplicative.toAdd.injective (Int.cast_injective (h'.trans Int.cast_one.symm))
    have hinv : ∀ {b b' : L.complement} (q : Path b b') (g : FundamentalGroup L.complement b),
        lk b' (fundamentalGroupMulEquivOfPath q g) = lk b g := fun q g => by
      show Knot.linkingHom hL _ _
        (FundamentalGroup.map _ _ (fundamentalGroupMulEquivOfPath q g)) = _
      rw [map_fundamentalGroupMulEquivOfPath, Knot.linkingHom_mulEquivOfPath]
      rfl
    have hP : lk _ (fromPath (.mk P)) = Multiplicative.ofAdd 1 :=
      hlk P (f := fun s => c ((2 * π)⁻¹ * s))
        ((he.smooth.comp (contDiff_const.mul contDiff_id)).of_le ENat.LEInfty.out)
        (fun u s e => (L.mem_complement _).1 (hcm ((2 * π)⁻¹ * s)) i u e) (fun s => rfl) hl
    have hQ : lk _ (T.meridianClass i) = Multiplicative.ofAdd 1 :=
      hlk (T.torusLoop i 1 0) (f := T.meridian i 0)
        (((T.meridian i).contDiff 0).of_le ENat.LEInfty.out)
        (fun u s e => (L.mem_complement _).1 (T.mem_complement i 0 (Complex.exp_ne_zero _)) i u e)
        (fun s => (torusLoop_one_zero T i s).trans (by
          show _ = T i (0, Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I))
          push_cast
          rfl)) (linkingIntegral_meridian_eq hT i)
    replace hδ : fundamentalGroupMulEquivOfPath (τ.trans δ) (T.meridianClass i) =
        fromPath (.mk P) := by
      refine hδ.resolve_right fun h => ?_
      have h' := congrArg (lk _) h
      rw [hinv, hQ, map_inv, hP, ← ofAdd_neg] at h'
      exact absurd (Multiplicative.ofAdd.injective h') (by decide)
    -- pass to the 3-sphere
    have hy : y = toSphereComplement L (a 0) := Subtype.ext (by
      rw [← p.source, hp]
      simp [toSphereComplement, a])
    subst hy
    have hpP : p = P.map (toSphereComplement L).continuous := Path.ext (funext fun s =>
      Subtype.ext ((hp s).trans (congrArg Knot.stereoInv (by
        show c s = c ((2 * π)⁻¹ * (2 * π * s))
        rw [inv_mul_cancel_left₀ hπ]))))
    let ν : Path (T.toSphere.basePoint i) (toSphereComplement L (a 0)) :=
      (τ.trans δ).map (toSphereComplement L).continuous
    refine ⟨T.toSphere, hT, ν.trans γ, (fundamentalGroupMulEquivOfPath_trans ν γ _).trans
      (congrArg (fundamentalGroupMulEquivOfPath γ) ?_)⟩
    have h := congrArg (FundamentalGroup.map (toSphereComplement L) _) hδ
    rw [map_fundamentalGroupMulEquivOfPath] at h
    subst hpP
    exact h

end Group

end Published.Links.Meridian

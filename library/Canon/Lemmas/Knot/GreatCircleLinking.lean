/-
The linking number of the great circle of the 3-sphere with the parallel of a tube, read in the
group of the great circle.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.CircleWinding
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Knot.StereographicLinking
import Canon.Lemmas.Knot.TubeExistence

/-!
# Linking with the great circle and winding around it

The group of the great circle `x₂ = x₃ = 0` of the 3-sphere is infinite cyclic: the integer of a
loop of the complement is the number of times its last two coordinates wind around the origin.
The linking number with the great circle, defined by the integral of Gauss after stereographic
projection, is another such integer.  The two agree: both are homomorphisms on the fundamental
group of the complement of the projected circle in `ℝ³`, this group is generated in homology by
a meridian, and both take the value `1` on one explicit curve.

Hence, for every tube of the great circle, the framing read in the group of the circle is the
linking number of the circle with the parallel of the tube.

## Main results

* `Knot.linkingHom_mulEquivOfPath`: the linking homomorphism of a closed curve does not depend
  on the base point.
* `Knot.SphereTube.linkingHom_eq_stereoWindingHom`: for the stereographic image of the great
  circle, the linking homomorphism is the winding homomorphism.
* `Knot.Tube.corePairAt`, `Knot.Tube.corePair_isotopic_corePairAt`: the pair of a component and
  a curve beside it in a tube, up to isotopy the pair of the component and its parallel.
* `Knot.SphereTube.groupEquivOfEq_parallelLoop_eq_sphereLinkingNumber`: for every tube of the
  great circle, the integer of the parallel is the linking number of the great circle with the
  parallel.
* `Knot.SphereTube.isZeroFramed_iff_sphereLinkingNumber_eq_zero`: a tube of the great circle is
  zero-framed exactly when this linking number is zero.
-/

open scoped Manifold ContDiff unitInterval
open Metric

noncomputable section

namespace Knot

/-- The linking homomorphism of a closed curve does not depend on the base point: carrying a
class along a path of the complement does not change its value. -/
theorem linkingHom_mulEquivOfPath {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {b b' : ↥(Set.range K)ᶜ} (δ : Path b b')
    (g : FundamentalGroup ↥(Set.range K)ᶜ b) :
    linkingHom hK hp b' (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      linkingHom hK hp b g := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  show AddCircle.fundamentalGroupEquiv (4 * Real.pi) _
      (FundamentalGroup.map (solidAngleMap hK hp) b'
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g)) =
    AddCircle.fundamentalGroupEquiv (4 * Real.pi) _
      (FundamentalGroup.map (solidAngleMap hK hp) b g)
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    AddCircle.fundamentalGroupEquiv_mulEquivOfPath]

/-- Two homomorphisms to the integers that take the value `1` on one and the same element are
equal, if every homomorphism to the integers that is trivial on a given element `μ` is
trivial. -/
theorem monoidHom_int_eq_of_forall_eq_one {G : Type*} [Group G] (μ c : G)
    (hμ : ∀ φ : G →* Multiplicative ℤ, φ μ = 1 → ∀ g, φ g = 1)
    (φ₁ φ₂ : G →* Multiplicative ℤ) (h₁ : φ₁ c = Multiplicative.ofAdd 1)
    (h₂ : φ₂ c = Multiplicative.ofAdd 1) : φ₁ = φ₂ := by
  set a₁ : ℤ := Multiplicative.toAdd (φ₁ μ) with ha₁
  set a₂ : ℤ := Multiplicative.toAdd (φ₂ μ) with ha₂
  let ψ : G →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd
        (a₂ * Multiplicative.toAdd (φ₁ g) - a₁ * Multiplicative.toAdd (φ₂ g))
      map_one' := by simp
      map_mul' := fun x y => by
        rw [← ofAdd_add, map_mul φ₁ x y, map_mul φ₂ x y, toAdd_mul, toAdd_mul]
        congr 1
        ring }
  have hψμ : ψ μ = 1 := by
    show Multiplicative.ofAdd (a₂ * Multiplicative.toAdd (φ₁ μ) -
      a₁ * Multiplicative.toAdd (φ₂ μ)) = 1
    rw [← ha₁, ← ha₂, mul_comm, sub_self]
    rfl
  have hψ : ∀ g, a₂ * Multiplicative.toAdd (φ₁ g) = a₁ * Multiplicative.toAdd (φ₂ g) := by
    intro g
    have h : Multiplicative.toAdd (ψ g) = 0 := by
      rw [hμ ψ hψμ g]
      rfl
    have h' : a₂ * Multiplicative.toAdd (φ₁ g) - a₁ * Multiplicative.toAdd (φ₂ g) = 0 := h
    exact sub_eq_zero.1 h'
  have hc := hψ c
  rw [h₁, h₂] at hc
  have h12 : a₂ = a₁ := by simpa using hc
  have ha : a₁ ≠ 0 := by
    intro h0
    have h3 : φ₁ μ = 1 := by
      have h4 : Multiplicative.toAdd (φ₁ μ) = 0 := h0
      exact Multiplicative.toAdd.injective h4
    have h5 := hμ φ₁ h3 c
    rw [h₁] at h5
    exact one_ne_zero (Multiplicative.ofAdd.injective h5 : (1 : ℤ) = 0)
  ext g
  have h6 := hψ g
  rw [h12] at h6
  exact mul_left_cancel₀ ha h6

namespace SphereTube

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A knot of `ℝ³` whose image in the 3-sphere is the great circle goes to the great circle
point by point. -/
theorem stereoInv_apply_of_toSphere_eq (hk : k.toSphere = greatCircle) (t : ℝ) :
    stereoInv (k 0 t) = greatCircle 0 t := by
  rw [← Link.toSphere_apply, hk]

/-- The inverse stereographic projection carries the complement of a knot of `ℝ³` that goes to
the great circle into the complement of the great circle. -/
theorem stereoInv_notMem_range (hk : k.toSphere = greatCircle) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∉ Set.range (k 0)) : stereoInv y ∉ Set.range (greatCircle 0) := by
  rintro ⟨t, ht⟩
  rw [← stereoInv_apply_of_toSphere_eq hk t] at ht
  exact hy ⟨t, stereoInv_injective ht⟩

/-- The inverse stereographic projection, as a map from the complement of a knot of `ℝ³` that
goes to the great circle into the complement of the great circle. -/
def stereoComplMap (hk : k.toSphere = greatCircle) :
    C(↥(Set.range (k 0))ᶜ, ↥(Set.range (greatCircle 0))ᶜ) :=
  ⟨fun y => ⟨stereoInv y.1, stereoInv_notMem_range hk y.2⟩,
    Continuous.subtype_mk (continuous_stereoInv.comp continuous_subtype_val) _⟩

/-- The winding homomorphism of a knot of `ℝ³` that goes to the great circle: a loop of the
complement of the knot is carried to the 3-sphere and sent to its integer in the group of the
great circle. -/
def stereoWindingHom (hk : k.toSphere = greatCircle) (b : ↥(Set.range (k 0))ᶜ) :
    FundamentalGroup ↥(Set.range (k 0))ᶜ b →* Multiplicative ℤ :=
  (Sphere3.groupEquivOfEq (range_greatCircle 0) (stereoComplMap hk b)).toMonoidHom.comp
    (FundamentalGroup.map (stereoComplMap hk) b)

/-- The winding homomorphism on the class of a loop `q`: the integer of any loop of the
complement of the great circle that runs through the images of the points of `q`. -/
theorem stereoWindingHom_mk (hk : k.toSphere = greatCircle) {b : ↥(Set.range (k 0))ᶜ} (q : Path b b)
    {x : ↥(Set.range (greatCircle 0))ᶜ} (p : Path x x)
    (hpq : ∀ s : I, ((p s : ↥(Set.range (greatCircle 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv (q s).1) :
    stereoWindingHom hk b (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      Sphere3.groupEquivOfEq (range_greatCircle 0) x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) :=
  Sphere3.groupEquivOfEq_congr (range_greatCircle 0) (range_greatCircle 0)
    (q.map (stereoComplMap hk).continuous) p fun s => (hpq s).symm

/-- The winding homomorphism does not depend on the base point. -/
theorem stereoWindingHom_mulEquivOfPath (hk : k.toSphere = greatCircle) {b b' : ↥(Set.range (k 0))ᶜ}
    (δ : Path b b') (g : FundamentalGroup ↥(Set.range (k 0))ᶜ b) :
    stereoWindingHom hk b' (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      stereoWindingHom hk b g := by
  show Sphere3.groupEquivOfEq (range_greatCircle 0) _
      (FundamentalGroup.map (stereoComplMap hk) b'
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g)) =
    Sphere3.groupEquivOfEq (range_greatCircle 0) _ (FundamentalGroup.map (stereoComplMap hk) b g)
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, Sphere3.groupEquivOfEq_transport]

/-- **Linking with the great circle is winding around it.**  For a knot of `ℝ³` whose image in
the 3-sphere is the great circle, the linking homomorphism, given by the integral of Gauss, is
the winding homomorphism, given by the angle of the last two coordinates in the sphere. -/
theorem linkingHom_eq_stereoWindingHom (hk : k.toSphere = greatCircle) (b : ↥(Set.range (k 0))ᶜ) :
    linkingHom ((k.contDiff 0).of_le (by simp)) (k.periodic 0) b = stereoWindingHom hk b := by
  have hK : ContDiff ℝ 1 (k 0) := (k.contDiff 0).of_le (by simp)
  obtain ⟨T₀⟩ := Tube.nonempty k
  -- the reference curve: the stereographic image of the once twisted parallel
  obtain ⟨k₁, hk₁, hI⟩ := exists_toSphere_eq_corePair_tube 1
  have h01 : k₁ 0 = k 0 := by
    funext t
    apply stereoInv_injective
    rw [stereoInv_apply_of_toSphere_eq hk, ← Link.toSphere_apply, hk₁, Tube.corePair_zero]
  have hne : ∀ u t, k 0 u ≠ k₁ 1 t := fun u t => by
    rw [← h01]
    exact k₁.apply_ne_of_ne (by decide) u t
  have hmem : ∀ t, k₁ 1 t ∈ (Set.range (k 0))ᶜ := fun t ⟨u, hu⟩ => hne u t hu
  let b₁ : ↥(Set.range (k 0))ᶜ := ⟨k₁ 1 0, hmem 0⟩
  let c₁ : Path b₁ b₁ :=
    { toFun := fun s => ⟨k₁ 1 (2 * Real.pi * s), hmem _⟩
      continuous_toFun := Continuous.subtype_mk ((k₁.contDiff 1).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        show k₁ 1 (2 * Real.pi * ((0 : I) : ℝ)) = k₁ 1 0
        simp
      target' := by
        apply Subtype.ext
        show k₁ 1 (2 * Real.pi * ((1 : I) : ℝ)) = k₁ 1 0
        have h := k₁.periodic 1 0
        simpa using h }
  have hL : linkingHom hK (k.periodic 0) b₁
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c₁)) = Multiplicative.ofAdd 1 := by
    have h := toAdd_linkingHom_mul hK (k.periodic 0) ((k₁.contDiff 1).of_le (by simp)) hne c₁
      (fun s => rfl)
    have hI' : linkingIntegral (k 0) (k₁ 1) = 4 * Real.pi * ((1 : ℤ) : ℝ) := by
      rw [← h01]
      exact hI
    rw [hI'] at h
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    have h1 : ((Multiplicative.toAdd (linkingHom hK (k.periodic 0) b₁
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c₁))) : ℤ) : ℝ) = 1 := by
      have h2 : ((Multiplicative.toAdd (linkingHom hK (k.periodic 0) b₁
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c₁))) : ℤ) : ℝ) * (4 * Real.pi) =
          1 * (4 * Real.pi) := by
        rw [h]
        push_cast
        exact mul_comm _ _
      exact mul_right_cancel₀ hpi h2
    have h3 : Multiplicative.toAdd (linkingHom hK (k.periodic 0) b₁
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c₁))) = 1 := by
      exact_mod_cast h1
    exact Multiplicative.toAdd.injective h3
  have hW : stereoWindingHom hk b₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c₁)) =
      Multiplicative.ofAdd 1 := by
    rw [stereoWindingHom_mk hk c₁ ((tube 1).parallelLoop 0) fun s => ?_]
    · exact groupEquivOfEq_parallelLoop_tube 1
    · show tube 1 0 (2 * Real.pi * s, 1) = stereoInv (k₁ 1 (2 * Real.pi * s))
      rw [← Link.toSphere_apply, hk₁, Tube.corePair_one]
      rfl
  -- the meridian of a tube generates the homology of the complement
  have hpc : PathConnectedSpace ↥(Set.range (k 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T₀.isPathConnected_compl_range 0)
  have key : ∀ g : FundamentalGroup ↥(Set.range (k 0))ᶜ (T₀.framingBase 0),
      linkingHom hK (k.periodic 0) (T₀.framingBase 0) g =
        stereoWindingHom hk (T₀.framingBase 0) g := by
    have h := monoidHom_int_eq_of_forall_eq_one
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T₀.meridianLoop 0)))
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath b₁ (T₀.framingBase 0))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c₁)))
      (fun φ hφ g => T₀.map_eq_one_of_map_meridian 0 (T₀.meridianLoop 0) (fun s => rfl) φ hφ g)
      (linkingHom hK (k.periodic 0) (T₀.framingBase 0)) (stereoWindingHom hk (T₀.framingBase 0))
      (by rw [linkingHom_mulEquivOfPath]; exact hL)
      (by rw [stereoWindingHom_mulEquivOfPath]; exact hW)
    exact fun g => DFunLike.congr_fun h g
  ext g
  rw [← linkingHom_mulEquivOfPath hK (k.periodic 0)
      (PathConnectedSpace.somePath b (T₀.framingBase 0)) g,
    ← stereoWindingHom_mulEquivOfPath hk (PathConnectedSpace.somePath b (T₀.framingBase 0)) g]
  exact congrArg _ (key _)

end SphereTube

/-! ### The pair of a component and a curve of the tube beside it -/

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The link with two components formed by the `i`-th component of a link and the curve
`t ↦ T i (t, w)` that runs beside it in the tube `T`, for a point `w ≠ 0` of the disc.  For
`w = 1` the curve is the parallel, and the link is `T.corePair i`. -/
def corePairAt (T : Tube L) (i : Fin n) (w : ℂ) (hw : w ≠ 0) : Link (𝓡 3) M 2 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun j t := T i (t, ((j : ℕ) : ℂ) * w)
  contMDiff' _ := contMDiff_comp_curve (T.contMDiff i) contDiff_id contDiff_const
  periodic' _ t := T.periodic i t _
  mfderiv_ne_zero' j t :=
    mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id t)
      (hasDerivAt_const t (((j : ℕ) : ℂ) * w)) (Or.inl one_ne_zero) (T.mfderiv_injective i _)
  injective' _ _ _ _ h :=
    ⟨Fin.ext (Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hw (T.injective h).2.1)),
      (T.injective h).2.2⟩

/-- The component labelled `0` of the pair is the `i`-th component of the link. -/
theorem corePairAt_zero (T : Tube L) (i : Fin n) (w : ℂ) (hw : w ≠ 0) (t : ℝ) :
    T.corePairAt i w hw 0 t = L i t := by
  simp [corePairAt, ← T.core i t]

/-- The component labelled `1` of the pair is the curve `t ↦ T i (t, w)`. -/
theorem corePairAt_one (T : Tube L) (i : Fin n) (w : ℂ) (hw : w ≠ 0) (t : ℝ) :
    T.corePairAt i w hw 1 t = T i (t, w) := by
  simp [corePairAt]

/-- Turning the point of the disc around the origin moves the pair of a component and the curve
beside it by an isotopy: the pair of the component and its parallel is isotopic to the pair of
the component and the curve `t ↦ T i (t, e^{iθ})`. -/
theorem corePair_isotopic_corePairAt (T : Tube L) (i : Fin n) (θ : ℝ) :
    (T.corePair i).IsotopicB
      (T.corePairAt i (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)) := by
  have hF : Link.IsSmoothFamily fun u : ℝ =>
      T.corePairAt i (Complex.exp (((u * θ : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _) := by
    intro j
    show ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ =>
      T i (p.2, ((j : ℕ) : ℂ) * Complex.exp (((p.1 * θ : ℝ) : ℂ) * Complex.I))
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((p.1 * θ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)
    exact (T.contMDiff i).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 (contDiff_const.mul (h1.mul contDiff_const).cexp)))
  have h := Link.isotopic_of_isSmoothFamily hF 0 1
  have h0 : T.corePairAt i (Complex.exp ((((0 : ℝ) * θ : ℝ) : ℂ) * Complex.I))
      (Complex.exp_ne_zero _) = T.corePair i :=
    Link.ext fun j t => by simp [corePairAt, corePair]
  have h1 : T.corePairAt i (Complex.exp ((((1 : ℝ) * θ : ℝ) : ℂ) * Complex.I))
      (Complex.exp_ne_zero _) =
      T.corePairAt i (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _) :=
    Link.ext fun j t => by simp [corePairAt]
  rw [← h0, ← h1]
  exact h

end Tube

namespace SphereTube

/-! ### The winding of the curves beside the great circle -/

/-- A point of a tube of the great circle off the core does not lie on the great circle. -/
theorem tube_notMem_greatCircle (T : Tube greatCircle) (u : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T 0 (u, w) ∉ Sphere3.greatCircle := by
  rw [← range_greatCircle 0]
  exact T.apply_notMem_range 0 u hw

/-- The angle of the last two coordinates along the boundary torus of a tube of the great circle,
as a map of the plane: `(u, v) ↦ toCircle (T 0 (u, e^{iv}))`. -/
def tubeAngle (T : Tube greatCircle) : C(ℝ × ℝ, Circle) :=
  ⟨fun p => Sphere3.toCircle ⟨T 0 (p.1, Complex.exp (p.2 * Complex.I)),
    tube_notMem_greatCircle T p.1 (Complex.exp_ne_zero _)⟩, by
    refine Sphere3.toCircle.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (T.continuous 0).comp (by fun_prop)⟩

/-- The value of the angle map at `(u, v)`: the angle of the last two coordinates of the point
`T 0 (u, e^{iv})`. -/
theorem tubeAngle_apply (T : Tube greatCircle) (u v : ℝ) :
    tubeAngle T (u, v) = Sphere3.toCircle ⟨T 0 (u, Complex.exp (v * Complex.I)),
      tube_notMem_greatCircle T u (Complex.exp_ne_zero _)⟩ := rfl

/-- The angle of the last two coordinates along the boundary torus of a tube of the great circle
has a continuous logarithm `Φ` on the plane, and `Φ` grows by a fixed integer multiple of `2π`
when the circle coordinate runs once around. -/
theorem exists_lift_tubeAngle_add (T : Tube greatCircle) :
    ∃ (Φ : C(ℝ × ℝ, ℝ)) (p : ℤ), (∀ x, Circle.exp (Φ x) = tubeAngle T x) ∧
      ∀ u v, Φ (u + 2 * Real.pi, v) = Φ (u, v) + p * (2 * Real.pi) := by
  obtain ⟨Φ, hΦ⟩ := Circle.exists_lift_plane (tubeAngle T)
  have hP : ∀ x : ℝ × ℝ, Circle.exp (Φ (x.1 + 2 * Real.pi, x.2)) = Circle.exp (Φ x) := by
    intro x
    rw [hΦ, hΦ, tubeAngle_apply, tubeAngle_apply]
    congr 1
    exact Subtype.ext (T.periodic 0 x.1 _)
  obtain ⟨p, hp⟩ := Circle.exists_int_forall_eq_add
    (f := fun x : ℝ × ℝ => Φ (x.1 + 2 * Real.pi, x.2)) (g := Φ)
    (Φ.continuous.comp (by fun_prop)) Φ.continuous hP
  exact ⟨Φ, p, hΦ, fun u v => hp (u, v)⟩

/-- All the curves `s ↦ T 0 (2πs, e^{iv})` that run beside the great circle on the boundary
torus of a tube have the same integer in the group of the great circle. -/
theorem groupEquivOfEq_eq_of_tubeCurve (T : Tube greatCircle) (v v' : ℝ)
    {x y : ↥(Set.range (greatCircle 0))ᶜ} (γ : Path x x) (δ : Path y y)
    (hγ : ∀ s : I, ((γ s : ↥(Set.range (greatCircle 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (2 * Real.pi * s, Complex.exp (v * Complex.I)))
    (hδ : ∀ s : I, ((δ s : ↥(Set.range (greatCircle 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (2 * Real.pi * s, Complex.exp (v' * Complex.I))) :
    Sphere3.groupEquivOfEq (range_greatCircle 0) x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Sphere3.groupEquivOfEq (range_greatCircle 0) y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) := by
  obtain ⟨Φ, p, hΦ, hp⟩ := exists_lift_tubeAngle_add T
  have key : ∀ (w : ℝ) {z : ↥(Set.range (greatCircle 0))ᶜ} (ε : Path z z),
      (∀ s : I, ((ε s : ↥(Set.range (greatCircle 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T 0 (2 * Real.pi * s, Complex.exp (w * Complex.I))) →
      Sphere3.groupEquivOfEq (range_greatCircle 0) z
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ε)) = Multiplicative.ofAdd p := by
    intro w z ε hε
    rw [Sphere3.groupEquivOfEq_mk]
    let Θ : C(I, ℝ) := ⟨fun s => Φ (2 * Real.pi * s, w), by fun_prop⟩
    have hΘ : ∀ s, Circle.exp (Θ s) = Sphere3.toCircle
        ((ε.map (Sphere3.complHomeomorph (range_greatCircle 0)).continuous) s) := by
      intro s
      show Circle.exp (Φ (2 * Real.pi * s, w)) = _
      rw [hΦ, tubeAngle_apply]
      congr 1
      exact Subtype.ext (hε s).symm
    refine (Sphere3.fundamentalGroupGreatCircleCompl_eq_iff _ Θ hΘ p).2 ?_
    show Φ (2 * Real.pi * ((1 : I) : ℝ), w) = Φ (2 * Real.pi * ((0 : I) : ℝ), w) + p * (2 * Real.pi)
    have h := hp 0 w
    simpa using h
  rw [key v γ hγ, key v' δ hδ]

/-! ### Linking number and winding integer -/

/-- The great circle misses the pole of the stereographic projection. -/
theorem greatCircle_ne_spherePole (t : ℝ) : greatCircle 0 t ≠ spherePole := by
  intro h
  have h3 : ((greatCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 3 = 1 := by
    rw [h]
    simp [spherePole]
  rw [coe_greatCircle] at h3
  simp at h3

/-- Of the two curves `t ↦ T 0 (t, 1)` and `t ↦ T 0 (t, -1)` beside the great circle in a tube,
one misses the pole of the stereographic projection: there is an angle `v` such that the pair
of the great circle and the curve `t ↦ T 0 (t, e^{iv})` misses the pole. -/
theorem exists_corePairAt_ne_spherePole (T : Tube greatCircle) :
    ∃ v : ℝ, ∀ j t,
      T.corePairAt 0 (Complex.exp (v * Complex.I)) (Complex.exp_ne_zero _) j t ≠ spherePole := by
  have h0 : ∀ (v : ℝ) (t : ℝ),
      T.corePairAt 0 (Complex.exp (v * Complex.I)) (Complex.exp_ne_zero _) 0 t ≠ spherePole :=
    fun v t => by
      rw [Tube.corePairAt_zero]
      exact greatCircle_ne_spherePole t
  by_cases h : ∀ t, T 0 (t, 1) ≠ spherePole
  · refine ⟨0, fun j t => ?_⟩
    fin_cases j
    · exact h0 0 t
    · show T.corePairAt 0 _ _ 1 t ≠ _
      rw [Tube.corePairAt_one]
      simpa using h t
  · obtain ⟨t₀, ht⟩ := not_forall.1 h
    have ht₀ : T 0 (t₀, 1) = spherePole := not_not.1 ht
    refine ⟨Real.pi, fun j t => ?_⟩
    fin_cases j
    · exact h0 Real.pi t
    · show T.corePairAt 0 _ _ 1 t ≠ _
      rw [Tube.corePairAt_one, Complex.exp_pi_mul_I]
      intro h1
      have h2 := T.disc_eq_of_apply_eq (h1.trans ht₀.symm)
      norm_num at h2

/-- **Linking with the great circle, for a curve beside it.**  Let `T` be a tube of the great
circle and let the pair of the great circle and the curve `t ↦ T 0 (t, e^{iv})` miss the pole.
Then the linking number of the pair is the integer, in the group of the great circle, of a loop
that runs once along the curve. -/
theorem groupEquivOfEq_eq_sphereLinkingNumber_corePairAt (T : Tube greatCircle) (v : ℝ)
    (hmiss : ∀ j t,
      T.corePairAt 0 (Complex.exp (v * Complex.I)) (Complex.exp_ne_zero _) j t ≠ spherePole)
    {x : ↥(Set.range (greatCircle 0))ᶜ} (γ : Path x x)
    (hγ : ∀ s : I, ((γ s : ↥(Set.range (greatCircle 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (2 * Real.pi * s, Complex.exp (v * Complex.I))) :
    Sphere3.groupEquivOfEq (range_greatCircle 0) x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd
        ((T.corePairAt 0 (Complex.exp (v * Complex.I))
          (Complex.exp_ne_zero _)).sphereLinkingNumber 0 1) := by
  obtain ⟨k₂, hk₂, -⟩ := (T.corePairAt 0 (Complex.exp (v * Complex.I))
    (Complex.exp_ne_zero _)).exists_toSphere_eq hmiss
  let k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := k₂.component 0
  have hk : k.toSphere = greatCircle := by
    refine Link.ext fun i t => ?_
    rw [Fin.fin_one_eq_zero i]
    show stereoInv (k₂ 0 t) = greatCircle 0 t
    rw [← Link.toSphere_apply, hk₂, Tube.corePairAt_zero]
  have hK : ContDiff ℝ 1 (k 0) := (k.contDiff 0).of_le (by simp)
  have hne : ∀ u t, k 0 u ≠ k₂ 1 t := fun u t => k₂.apply_ne_of_ne (by decide) u t
  have hmem : ∀ t, k₂ 1 t ∈ (Set.range (k 0))ᶜ := fun t ⟨u, hu⟩ => hne u t hu
  let b₁ : ↥(Set.range (k 0))ᶜ := ⟨k₂ 1 0, hmem 0⟩
  let c₁ : Path b₁ b₁ :=
    { toFun := fun s => ⟨k₂ 1 (2 * Real.pi * s), hmem _⟩
      continuous_toFun := Continuous.subtype_mk ((k₂.contDiff 1).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        show k₂ 1 (2 * Real.pi * ((0 : I) : ℝ)) = k₂ 1 0
        simp
      target' := by
        apply Subtype.ext
        show k₂ 1 (2 * Real.pi * ((1 : I) : ℝ)) = k₂ 1 0
        have h := k₂.periodic 1 0
        simpa using h }
  have h := toAdd_linkingHom_mul hK (k.periodic 0) ((k₂.contDiff 1).of_le (by simp)) hne c₁
    (fun s => rfl)
  have hW : stereoWindingHom hk b₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c₁)) =
      Sphere3.groupEquivOfEq (range_greatCircle 0) x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
    stereoWindingHom_mk hk c₁ γ fun s => by
      rw [hγ s]
      show T 0 (2 * Real.pi * s, Complex.exp (v * Complex.I)) =
        stereoInv (k₂ 1 (2 * Real.pi * s))
      rw [← Link.toSphere_apply, hk₂, Tube.corePairAt_one]
  rw [linkingHom_eq_stereoWindingHom hk b₁, hW] at h
  have hcast := k₂.linkingNumber_cast (i := 0) (j := 1) (by decide)
  have hS : (T.corePairAt 0 (Complex.exp (v * Complex.I))
      (Complex.exp_ne_zero _)).sphereLinkingNumber 0 1 = k₂.linkingNumber 0 1 := by
    rw [← hk₂, Link.sphereLinkingNumber_toSphere]
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h1 : ((Multiplicative.toAdd (Sphere3.groupEquivOfEq (range_greatCircle 0) x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℝ) =
      ((k₂.linkingNumber 0 1 : ℤ) : ℝ) := by
    rw [hcast, eq_div_iff hpi]
    exact h
  have h2 : Multiplicative.toAdd (Sphere3.groupEquivOfEq (range_greatCircle 0) x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = k₂.linkingNumber 0 1 := by
    exact_mod_cast h1
  rw [hS, ← h2]
  rfl

/-- **The framing of a tube of the great circle is a linking number.**  For every tube of the
great circle `x₂ = x₃ = 0` of the 3-sphere, the integer of the parallel in the group of the great
circle is the linking number of the great circle with the parallel. -/
theorem groupEquivOfEq_parallelLoop_eq_sphereLinkingNumber (T : Tube greatCircle) :
    Sphere3.groupEquivOfEq (range_greatCircle 0) (T.framingBase 0)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0))) =
      Multiplicative.ofAdd ((T.corePair 0).sphereLinkingNumber 0 1) := by
  obtain ⟨v, hv⟩ := exists_corePairAt_ne_spherePole T
  let y : ↥(Set.range (greatCircle 0))ᶜ :=
    ⟨T 0 (0, Complex.exp (v * Complex.I)), T.apply_notMem_range 0 0 (Complex.exp_ne_zero _)⟩
  let δ : Path y y :=
    { toFun := fun s => ⟨T 0 (2 * Real.pi * s, Complex.exp (v * Complex.I)),
        T.apply_notMem_range 0 _ (Complex.exp_ne_zero _)⟩
      continuous_toFun := Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        show T 0 (2 * Real.pi * ((0 : I) : ℝ), _) = T 0 (0, _)
        simp
      target' := by
        apply Subtype.ext
        show T 0 (2 * Real.pi * ((1 : I) : ℝ), _) = T 0 (0, _)
        have h := T.periodic 0 0 (Complex.exp (v * Complex.I))
        simpa using h }
  have hpar : ∀ s : I, (((T.parallelLoop 0) s : ↥(Set.range (greatCircle 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (2 * Real.pi * s, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := fun s => by
    show T 0 (2 * Real.pi * s, 1) = _
    simp
  rw [groupEquivOfEq_eq_of_tubeCurve T 0 v (T.parallelLoop 0) δ hpar (fun s => rfl),
    groupEquivOfEq_eq_sphereLinkingNumber_corePairAt T v hv δ (fun s => rfl),
    (T.corePair_isotopic_corePairAt 0 v).sphereLinkingNumber_eq 0 1]

/-- A tube of the great circle of the 3-sphere is zero-framed, its parallel being null-homologous
in the complement, exactly when the linking number of the great circle with the parallel is
zero. -/
theorem isZeroFramed_iff_sphereLinkingNumber_eq_zero (T : Tube greatCircle) :
    T.IsZeroFramed ↔ (T.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  rw [isZeroFramed_iff, groupEquivOfEq_parallelLoop_eq_sphereLinkingNumber]
  exact ⟨fun h => Multiplicative.ofAdd.injective h, fun h => by rw [h]; rfl⟩

end SphereTube

end Knot

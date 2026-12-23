/-
The image of a component left out of a surgery, with its tube and framing.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.Knot.TubeFraming

/-!
# The knot that a component becomes after a surgery on the others

Let `φ` be a surgery map along the sublink of all components but `b` of a framed link with tube
`T`.  Then `φ ∘ T b` is a tube of a knot of the result.  In the 3-sphere, for coefficients `0 / 1`,
the linking number `k` of that knot with its pushed parallel satisfies `B β = k e_b` for some
integral `β` with `β b = 1`, where `B` is the linking matrix of the whole framed link.

* `Manifold3.IsSurgeryMap.exists_pushedTube`
* `Manifold3.IsSurgeryMap.exists_mulVec_eq_single`
* `Knot.Tube.exists_reframe`: the framing of one component can be changed alone.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The framing of the component `b` of an oriented tube can be changed to any integer, the tubes
of the other components staying as they are. -/
theorem exists_reframe (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (b : Fin n) (k : ℤ) :
    ∃ T' : Knot.Tube L, T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (T'.corePair b).sphereLinkingNumber 0 1 = k ∧ ∀ i, i ≠ b → ∀ x, T' i x = T i x := by
  refine ⟨T.twist (Pi.single b (k - (T.corePair b).sphereLinkingNumber 0 1)),
    fun i => twist_preserves _ (hT i), ?_, fun i hi x => ?_⟩
  · rw [sphereLinkingNumber_corePair_twist_of_preservesOrientation hT, Pi.single_eq_same]
    ring
  · obtain ⟨t, w⟩ := x
    rw [twist_apply, Pi.single_eq_of_ne hi]
    simp

/-- Components parametrized alike have the same pair of core and parallel. -/
theorem corePair_congr {n' : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    {T : Knot.Tube L} {T' : Knot.Tube L'} {i : Fin n} {i' : Fin n'}
    (h : ∀ x, T' i' x = T i x) : T'.corePair i' = T.corePair i :=
  Knot.Link.ext fun _ _ => h _

end Knot.Tube

namespace Manifold3

/-- Off the sublink of the others, the points of the tube of a component. -/
theorem mem_complement_sublink {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {k m : ℕ} {L : Knot.Link (𝓡 3) Y m}
    (T : Knot.Tube L) {e : Fin k ↪ Fin m} {b : Fin m} (hb : ∀ i, e i ≠ b) (x : ℝ × ℂ) :
    T b x ∈ (L.sublink e).complement := by
  rw [Knot.Link.mem_complement]
  intro i t h
  change L (e i) t = _ at h
  rw [← T.core] at h
  exact hb i (T.injective h).1

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- A component left out of a surgery is carried to a knot, and its tube to a tube. -/
theorem IsSurgeryMap.exists_pushedTube {k m : ℕ} {L : Knot.Link (𝓡 3) Y m} {T : Knot.Tube L}
    {e : Fin k ↪ Fin m} {p q : Fin k → ℤ} {g : Y → M}
    (hg : IsSurgeryMap oY (T.sublink e) p q oM g) (hT : T.PreservesOrientation oY) {b : Fin m}
    (hb : ∀ i, e i ≠ b) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (U : Knot.Tube K), U.PreservesOrientation oM ∧
      ∀ i x, U i x = g (T b x) := by
  let e₀ : Fin 1 ↪ Fin m := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
  have hmem : ∀ x, T b x ∈ (L.sublink e).complement := mem_complement_sublink T hb
  obtain ⟨K, U, hU⟩ := hg.exists_tube (T.sublink e₀) fun _ => hmem
  refine ⟨K, U, fun i x => ?_, hU⟩
  rw [show U i = g ∘ T b from funext (hU i)]
  exact (hg.contMDiffAt_preservesAt (hmem x)).2.comp (g := g) (f := T b) (hT b x)
    ((hg.contMDiffAt_preservesAt (hmem x)).1.mdifferentiableAt (by simp))
    ((T.contMDiff_self b).mdifferentiableAt (by simp))

/-- **The framing of the pushed knot.**  After a surgery with coefficients `0 / 1` on all
components but `b` of a framed link of the 3-sphere that gives the 3-sphere, the linking number
`k` of the image of `b` with the image of its parallel is given by `B β = k e_b`, `β b = 1`. -/
theorem IsSurgeryMap.exists_mulVec_eq_single {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} {T : Knot.Tube L}
    {b : Fin (m + 1)}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succAboveEmb b)) 0 1
      (Manifold.sphereOrientation 3) g)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (U : Knot.Tube K)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUg : ∀ i x, U i x = g (T b x)) :
    ∃ β : Fin (m + 1) → ℤ, β b = 1 ∧
      (L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).mulVec β =
        Pi.single b ((U.corePair 0).sphereLinkingNumber 0 1) := by
  classical
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T) :
    PathConnectedSpace L.complement)
  have := (isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube U) :
    PathConnectedSpace K.complement)
  set e := Fin.succAboveEmb b
  have heb : ∀ i, e i ≠ b := fun i => Fin.succAbove_ne b i
  have hinj := hg.injOn
  have hcont := hg.continuousOn
  have hK : ∀ i t, K i t = g (L b t) := fun i t => by rw [← U.core, hUg, T.core]
  have hsub : ∀ y : L.complement, (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      (L.sublink e).complement := fun y => by
    rw [Knot.Link.mem_complement]
    exact fun i t => (L.mem_complement y.1).1 y.2 (e i) t
  have hLb : ∀ t, L b t ∈ (L.sublink e).complement := fun t => by
    rw [← T.core]; exact mem_complement_sublink T heb _
  have hmem : ∀ y : L.complement, g y ∈ K.complement := fun y => by
    rw [Knot.Link.mem_complement]
    intro i t h
    rw [hK] at h
    exact (L.mem_complement y.1).1 y.2 b t (hinj (hLb t) (hsub y) h)
  let f : C(L.complement, K.complement) := ⟨fun y => ⟨g y, hmem y⟩,
    Continuous.subtype_mk (hcont.comp_continuous continuous_subtype_val hsub) _⟩
  -- winding around the new knot
  let y₀ : L.complement := T.basePoint b
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  let Q : ∀ i, Path (U.basePoint i) (f y₀) := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨χ, hχm, -, hχk, -, -⟩ := U.exists_monoidHom_torusLoop_sphere Q 0
  let ζ : FundamentalGroup L.complement y₀ →* Multiplicative ℤ :=
    χ.comp (FundamentalGroup.map f y₀)
  let μ : Fin (m + 1) → FundamentalGroup L.complement y₀ := fun i =>
    fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0)))
  let lam : Fin (m + 1) → FundamentalGroup L.complement y₀ := fun i =>
    fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 0 1)))
  -- the values on the loops of `b`
  have hval : ∀ a c : ℤ, ζ (fundamentalGroupMulEquivOfPath (P b)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop b a c)))) =
      χ (fundamentalGroupMulEquivOfPath (Q 0)
        (fromPath (Path.Homotopic.Quotient.mk (U.torusLoop 0 a c)))) := by
    intro a c
    obtain ⟨ℓ, hℓ⟩ := exists_circleMap (T.torusLoop b a c)
    obtain ⟨κ, hκ⟩ := exists_circleMap (U.torusLoop 0 a c)
    have hfℓ : f.comp ℓ = κ := ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      apply Subtype.ext
      show g (ℓ _ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [hℓ, hκ, T.coe_torusLoop, U.coe_torusLoop, hUg]
    have h1 := ((representsLoop_mulEquivOfPath_iff (P b)).2
      (representsLoop_fromPath _ ℓ hℓ)).map f
    rw [hfℓ] at h1
    exact RepresentsLoop.map_eq χ h1
      ((representsLoop_mulEquivOfPath_iff (Q 0)).2 (representsLoop_fromPath _ κ hκ))
  -- the parallels of the others bound discs away from the knot
  obtain ⟨-, -, h, r, s, -, -, -, hhs, -, -, hdet, hglue, hhinj, hcore⟩ := hg
  have hpar : ∀ j, j ≠ b → ζ (lam j) = 1 := by
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    obtain ⟨ℓ, hℓ⟩ := exists_circleMap (T.torusLoop (b.succAbove i) 0 1)
    have hdisc : ∀ w : ℂ, h i (0, w) ∈ K.complement := by
      intro w
      rw [Knot.Link.mem_complement]
      intro a t hat
      rw [hK] at hat
      rcases eq_or_ne w 0 with rfl | hw
      · exact hcore i 0 ⟨⟨L b t, hLb t⟩, hat⟩
      · have hr : r i = -1 := by
          have := hdet i
          simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at this
          linarith
        set u := Real.log ‖w‖
        have hx : T (b.succAbove i) (w.arg, ((Real.exp u : ℝ) : ℂ)) ∈
            (L.sublink e).complement := by
          rw [Knot.Link.mem_complement]
          intro a' t' h'
          change L (e a') t' = _ at h'
          rw [← T.core] at h'
          have h3 := (T.injective h').2.1
          rw [eq_comm, Complex.ofReal_eq_zero] at h3
          exact absurd h3 (Real.exp_pos u).ne'
        have hg' := hglue i ⟨_, hx⟩ 0 u w.arg (by
          simp [hr, Knot.Tube.sublink_apply, e, Fin.succAboveEmb_apply])
        have hexp : Complex.exp ((u : ℂ) + (w.arg : ℂ) * Complex.I) = w := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
            Complex.norm_mul_exp_arg_mul_I]
        rw [hexp, ← hat] at hg'
        have h4 := hinj hx (hLb t) hg'
        rw [← T.core b t] at h4
        exact Fin.succAbove_ne b i (T.injective h4).1
    let D : C(ℂ, K.complement) := ⟨fun w => ⟨h i (0, w), hdisc w⟩,
      Continuous.subtype_mk ((hhs i).continuous.comp (by fun_prop)) _⟩
    let ι : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
    have heq : f.comp ℓ = D.comp ((ContinuousMap.id ℂ).comp ι) := ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      apply Subtype.ext
      show g (ℓ _ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = h i (0, _)
      have hg' := hglue i ⟨ℓ (Circle.exp (2 * Real.pi * t)), hsub _⟩ 0 0 (2 * Real.pi * t) (by
        rw [hℓ, T.coe_torusLoop]
        simp [Knot.Tube.sublink_apply, e, Fin.succAboveEmb_apply])
      refine hg'.trans ?_
      refine congrArg (fun z : ℂ => h i (0, z)) ?_
      show _ = ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ)
      rw [Circle.coe_exp]
      simp
    have hnull : (f.comp ℓ).Nullhomotopic := by
      rw [heq]
      exact ((id_nullhomotopic ℂ).comp_left ι).comp_right D
    exact killsLoop_of_nullhomotopic χ hnull _
      (((representsLoop_mulEquivOfPath_iff (P _)).2 (representsLoop_fromPath _ ℓ hℓ)).map f)
  -- compare with the linking matrix
  let β : Fin (m + 1) → ℤ := fun i => Multiplicative.toAdd (ζ (μ i))
  obtain ⟨ξ, hξm, hξp⟩ := T.exists_monoidHom_linkingMatrix hT P β
  have hζ : ζ = ξ := MonoidHom.ext fun x => by
    have h1 := T.eq_one_of_forall_torusLoop (ζ / ξ) P (fun i => by
      rw [MonoidHom.div_apply, div_eq_one, hξm]
      rfl) x
    rwa [MonoidHom.div_apply, div_eq_one] at h1
  refine ⟨β, ?_, funext fun j => ?_⟩
  · exact congrArg Multiplicative.toAdd ((hval 1 0).trans hχm)
  · have h1 : ζ (lam j) = Multiplicative.ofAdd
        ((L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).mulVec β j) := by
      rw [hζ, hξp]
      simp only [Matrix.mulVec, dotProduct, smul_eq_mul]
    rcases eq_or_ne j b with rfl | hj
    · rw [Pi.single_eq_same]
      exact (Multiplicative.ofAdd.injective
        (h1.symm.trans ((hval 0 1).trans (hχk _ ((U.hasFraming_iff_corePair hU 0 _).2 rfl)))))
    · rw [Pi.single_eq_of_ne hj]
      exact ofAdd_eq_one.1 (h1.symm.trans (hpar j hj))

end Manifold3

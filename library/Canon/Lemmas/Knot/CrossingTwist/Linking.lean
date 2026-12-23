/-
Linking numbers under the twist of a crossing.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.CrossingTwist.Meridian
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Skein.Homotopy.Dense

/-!
# Linking numbers under the twist of a crossing

The twist in a coordinate ball, defined off a circle `c`, changes the linking number of two
disjoint closed curves that avoid `c` by the product of their linking numbers with `c`.

For an embedded curve `y`, the defect of the formula is a homomorphism on the fundamental group
of the complement of `c` and `y`; it is trivial on the meridians, hence trivial.  An arbitrary
curve is homotopic to an embedded one in the complement of `c` and of the other curve.

## Main results

* `Knot.CrossingTwist.linkingWith_core_twistLoop`: the linking with `c` is kept.
* `Knot.CrossingTwist.linkingWith_twistKnot`: the formula for an embedded curve and a loop.
* `Knot.CrossingTwist.curveLinkingNumber_ballTwist`: the formula for two smooth closed curves.
-/

open Set Function
open scoped ContDiff Topology Manifold unitInterval

noncomputable section

namespace Knot.CrossingTwist

/-! ### Meridians of a tube -/

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A meridian of a component does not link the other components. -/
theorem linkingWith_meridianOf_of_ne (T : Tube L) {i j : Fin n} (hij : j ≠ i)
    (hK : ContDiff ℝ 1 (L j)) (hp : Function.Periodic (L j) (2 * Real.pi))
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range (L j))
    (h : ∀ z : Circle, ℓ z = T i (0, z)) : linkingWith hK hp ℓ hℓ = 0 := by
  have hmiss : ∀ w : ℂ, T i (0, w) ∉ range (L j) := by
    rintro w ⟨t, ht⟩
    rw [← T.core j t] at ht
    exact hij (T.injective ht).1
  have hTc : Continuous (T i) := (T.contDiff_apply i).continuous
  let H : C(I × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => T i (0, ((1 - (x.1 : ℝ) : ℝ) : ℂ) * x.2), hTc.comp (by fun_prop)⟩
  rw [linkingWith_eq_of_homotopy hK hp hℓ (ℓ' := ContinuousMap.const _ (T i (0, 0)))
    (fun _ => hmiss 0) H (fun x => hmiss _) (fun z => by simp [H, h z])
    (fun z => by simp [H]), linkingWith_const hK hp (fun _ => hmiss 0) fun _ => rfl]

/-- A meridian links its component once, with the sign of the frame of the tube. -/
theorem linkingWith_meridianOf (T : Tube L) (i : Fin n) (hK : ContDiff ℝ 1 (L i))
    (hp : Function.Periodic (L i) (2 * Real.pi)) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓ : ∀ z, ℓ z ∉ range (L i)) (h : ∀ z : Circle, ℓ z = T i (0, z)) :
    (linkingWith hK hp ℓ hℓ : ℝ) = Real.sign (T.coreFrameDet i) := by
  have h1 := linkingWith_mul_eq hK hp (((T.meridian i).contDiff 0).of_le ENat.LEInfty.out) ℓ hℓ
    fun t => by rw [h, Circle.coe_exp]; rfl
  rw [T.linkingIntegral_meridian i, mul_comm (4 * Real.pi)] at h1
  exact mul_right_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) h1

/-- An orientation-preserving map of the complement of `K` carries a meridian of a knot in that
complement to a loop that links the image of the knot with the sign of the frame of the tube. -/
theorem linkingWith_comp_meridianOf (T : Tube L) (i : Fin n)
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : ∀ x, T i x ∈ U) (hs : ∀ p ∈ U, ContDiffAt ℝ ∞ h p) (hi : InjOn h U)
    (hd : ∀ p ∈ U, 0 < (fderiv ℝ h p).det) {J : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hJ : ContDiff ℝ 1 J) (hp : Function.Periodic J (2 * Real.pi))
    (hJe : ∀ t, J t = h (L i t)) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓ : ∀ z, ℓ z ∉ range J) (hℓe : ∀ z : Circle, ℓ z = h (T i (0, z))) :
    (linkingWith hJ hp ℓ hℓ : ℝ) = Real.sign (T.coreFrameDet i) := by
  let F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun x => h (T i x)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_iff_contDiffAt.2 fun x => (hs _ (hT x)).comp x (T.contDiff_apply i).contDiffAt
  have hdF : ∀ v, fderiv ℝ F (0, 0) v =
      fderiv ℝ h (T i (0, 0)) (fderiv ℝ (T i) (0, 0) v) := fun v => by
    rw [fderiv_fun_comp (0, 0) ((hs _ (hT _)).differentiableAt (by simp))
      (((T.contDiff_apply i).differentiable (by simp)) _), ContinuousLinearMap.comp_apply]
  have e : ∀ a b c : EuclideanSpace ℝ (Fin 3), GaussLinking.det3 (coords3 a) (coords3 b)
      (coords3 c) = (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det := by
    intro a b c
    simp [Matrix.det_fin_three, GaussLinking.det3, coords3_apply]
    ring
  have hdet : GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
      (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) =
      (fderiv ℝ h (T i (0, 0))).det * T.coreFrameDet i := by
    rw [hdF, hdF, hdF, e, det_rows_map, ← e]
    rfl
  have hpos := hd _ (hT (0, 0))
  have hne : GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
      (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hpos.ne' (T.coreFrameDet_ne_zero i)
  have hint := linkingIntegral_core_meridian (F := F) (hF.of_le ENat.LEInfty.out)
    (fun t w => by simp only [F, T.periodic i t w])
    (fun s t w w' he => (T.injective (hi (hT _) (hT _) he)).2) hne
  have e1 : (fun s => F (s, 0)) = J := funext fun s => by simp only [F, T.core i s, hJe]
  have hγ : ContDiff ℝ 1 fun θ : ℝ => F (0, Complex.exp (θ * Complex.I)) :=
    (hF.comp (contDiff_const.prodMk (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)))).of_le ENat.LEInfty.out
  rw [e1, hdet] at hint
  have h1 := linkingWith_mul_eq hJ hp hγ ℓ hℓ fun t => by rw [hℓe, Circle.coe_exp]
  have hsign : Real.sign ((fderiv ℝ h (T i (0, 0))).det * T.coreFrameDet i) =
      Real.sign (T.coreFrameDet i) := by
    rcases lt_or_gt_of_ne (T.coreFrameDet_ne_zero i) with hd' | hd'
    · rw [Real.sign_of_neg hd', Real.sign_of_neg (mul_neg_of_pos_of_neg hpos hd')]
    · rw [Real.sign_of_pos hd', Real.sign_of_pos (mul_pos hpos hd')]
  rw [hint, hsign, mul_comm (4 * Real.pi)] at h1
  exact mul_right_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) h1

/-! ### The twist -/

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ Skein.standardBall)
  (hdet : ∀ p, 0 < (fderiv ℝ φ p).det)

/-- A point off the circle is off the range of the knot of the circle. -/
theorem notMem_range_coreKnot {x : EuclideanSpace ℝ (Fin 3)} (h : x ∉ φ '' coreSet) :
    x ∉ range (coreKnot hφ hinj hdet 0) := by rwa [range_coreKnot]

/-- The image of a loop off the circle under the twist. -/
def twistLoop (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ φ '' coreSet) :
    C(Circle, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun z => ballTwist φ (ℓ z), continuous_iff_continuousAt.2 fun z =>
    (contDiffAt_ballTwist hφ hinj hdet (hℓ z)).continuousAt.comp ℓ.continuous.continuousAt⟩

/-- The twisted loop is the loop followed by the twist of the ball. -/
@[simp] theorem twistLoop_apply (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓ : ∀ z, ℓ z ∉ φ '' coreSet) (z : Circle) :
    twistLoop hφ hinj hdet ℓ hℓ z = ballTwist φ (ℓ z) := rfl

/-- The twist in the ball on the complement of the circle, as a map to the complement of a closed
curve that is the image of a curve. -/
def twistToCompl {J : ℝ → EuclideanSpace ℝ (Fin 3)} {X : Type*} [TopologicalSpace X]
    (f : C(X, EuclideanSpace ℝ (Fin 3))) (hf : ∀ x, f x ∉ φ '' coreSet)
    (hJ : ∀ x, ballTwist φ (f x) ∉ range J) : C(X, ↥(range J)ᶜ) :=
  ⟨fun x => ⟨ballTwist φ (f x), hJ x⟩, (continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_ballTwist hφ hinj hdet (hf x)).continuousAt.comp
      f.continuous.continuousAt).subtype_mk _⟩

/-- The linking number of the circle with a loop. -/
def coreLinking (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ φ '' coreSet) : ℤ :=
  linkingWith (((coreKnot hφ hinj hdet).contDiff 0).of_le ENat.LEInfty.out)
    ((coreKnot hφ hinj hdet).periodic 0) ℓ fun z => by rw [range_coreKnot]; exact hℓ z

/-- **The twist keeps the linking number with its circle.** -/
theorem linkingWith_core_twistLoop (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓ : ∀ z, ℓ z ∉ φ '' coreSet)
    (hℓ' : ∀ z, twistLoop hφ hinj hdet ℓ hℓ z ∉ φ '' coreSet) :
    coreLinking hφ hinj hdet (twistLoop hφ hinj hdet ℓ hℓ) hℓ' =
      coreLinking hφ hinj hdet ℓ hℓ := by
  set c := coreKnot hφ hinj hdet with hc
  obtain ⟨T⟩ := Tube.nonempty c
  let X := c.complementOf Finset.univ
  have hX : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∉ φ '' coreSet := fun x h => by
    rw [← range_coreKnot hφ hinj hdet] at h
    obtain ⟨t, ht⟩ := h
    exact (c.mem_complementOf _ _).1 x.2 0 (Finset.mem_univ _) t ht
  have hX0 : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∉ range (c 0) := fun x h =>
    hX x (by rwa [hc, range_coreKnot] at h)
  let incl : C(X, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
  let f0 : C(X, ↥(range (c 0))ᶜ) :=
    ⟨fun x => ⟨x, hX0 x⟩, continuous_subtype_val.subtype_mk _⟩
  let f1 : C(X, ↥(range (c 0))ᶜ) := twistToCompl hφ hinj hdet incl hX fun x =>
    notMem_range_coreKnot hφ hinj hdet (ballTwist_notMem hinj (hX x))
  have : PathConnectedSpace X :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf _)
  let b : X := T.meridianOf Finset.univ 0 1
  set hK := ((c.contDiff 0).of_le ENat.LEInfty.out : ContDiff ℝ 1 (c 0))
  set hp := c.periodic 0
  -- the two linkings of the meridian
  let μ : C(Circle, EuclideanSpace ℝ (Fin 3)) := incl.comp (T.meridianOf Finset.univ 0)
  set e := coreLinking hφ hinj hdet μ (fun z => hX _) with he
  set e' := coreLinking hφ hinj hdet (twistLoop hφ hinj hdet μ fun z => hX _)
    (fun z => ballTwist_notMem hinj (hX _)) with he'
  let ξ : FundamentalGroup X b →* Multiplicative ℤ :=
    ((zpowGroupHom e).comp ((linkingHom hK hp (f1 b)).comp (FundamentalGroup.map f1 b))) *
      ((zpowGroupHom (-e')).comp ((linkingHom hK hp (f0 b)).comp (FundamentalGroup.map f0 b)))
  have hval : ∀ (g : FundamentalGroup X b) (γ : C(Circle, X)),
      FundamentalGroup.RepresentsLoop g γ →
      Multiplicative.toAdd (ξ g) =
        e * coreLinking hφ hinj hdet (twistLoop hφ hinj hdet (incl.comp γ) fun z => hX _)
            (fun z => ballTwist_notMem hinj (hX _)) +
          -e' * coreLinking hφ hinj hdet (incl.comp γ) (fun z => hX _) := by
    intro g γ hg
    simp only [ξ, MonoidHom.mul_apply, MonoidHom.comp_apply, zpowGroupHom_apply, toAdd_mul,
      toAdd_zpow, smul_eq_mul]
    rw [linkingHom_eq_linkingWith hK hp f1 hg
      (twistLoop hφ hinj hdet (incl.comp γ) fun z => hX _) (fun z => (f1 (γ z)).2) fun z => rfl,
      linkingHom_eq_linkingWith hK hp f0 hg (incl.comp γ) (fun z => hX0 _) fun z => rfl]
    rfl
  have hkill : ∀ g, ξ g = 1 := by
    refine T.eq_one_of_forall_meridianOf Finset.univ ξ fun i _ g hg => ?_
    obtain rfl := Subsingleton.elim i 0
    apply Multiplicative.toAdd.injective
    rw [hval g _ hg, toAdd_one]
    show e * e' + -e' * e = 0
    ring
  have hmain : ∀ γ : C(Circle, X),
      e * coreLinking hφ hinj hdet (twistLoop hφ hinj hdet (incl.comp γ) fun z => hX _)
          (fun z => ballTwist_notMem hinj (hX _)) =
        e' * coreLinking hφ hinj hdet (incl.comp γ) (fun z => hX _) := by
    intro γ
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop b γ
    have h := hval g γ hg
    rw [hkill g, toAdd_one] at h
    linarith
  -- the loop that is fixed shows that the two linkings of the meridian agree
  have hmem : ∀ (m : C(Circle, EuclideanSpace ℝ (Fin 3))), (∀ z, m z ∉ φ '' coreSet) →
      ∀ z, m z ∈ c.complementOf Finset.univ := fun m hm z =>
    (c.mem_complementOf _ _).2 fun i _ t ht => hm z (by
      rw [← range_coreKnot hφ hinj hdet]
      exact ⟨t, by rw [← Subsingleton.elim i 0]; exact ht⟩)
  have ha := axisLoop_notMem hφ hinj
  have hfix : twistLoop hφ hinj hdet (axisLoop hφ) ha = axisLoop hφ :=
    ContinuousMap.ext fun z => ballTwist_axisLoop hφ hinj z
  let γax : C(Circle, X) :=
    ⟨fun z => ⟨axisLoop hφ z, hmem _ ha z⟩, (axisLoop hφ).continuous.subtype_mk _⟩
  have h1 := hmain γax
  have hax : ∀ h, coreLinking hφ hinj hdet (axisLoop hφ) h = 1 := fun _ =>
    linkingWith_axisLoop hφ hinj hdet _
  have hee : e = e' := by
    have e1 : ∀ h, coreLinking hφ hinj hdet (twistLoop hφ hinj hdet (axisLoop hφ) ha) h = 1 := by
      intro h
      exact (linkingWith_congr _ _ hfix _ fun z => notMem_range_coreKnot hφ hinj hdet (ha z)).trans
        (hax ha)
    have h2 : e * 1 = e' * 1 := by
      have := h1
      rwa [show coreLinking hφ hinj hdet (twistLoop hφ hinj hdet
          (incl.comp γax) fun z => hX (γax z))
          (fun z => ballTwist_notMem hinj (hX (γax z))) = 1 from e1 _,
        show coreLinking hφ hinj hdet (incl.comp γax) (fun z => hX (γax z)) = 1 from hax _]
        at this
    simpa using h2
  have he0 : e ≠ 0 := by
    intro h0
    have hs := linkingWith_meridianOf T 0 hK hp μ (fun z => hX0 _) fun z => rfl
    rw [show linkingWith hK hp μ (fun z => hX0 _) = e from rfl, h0, Int.cast_zero] at hs
    rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero 0) with h | h <;>
      rw [h] at hs <;> norm_num at hs
  have h := hmain ⟨fun z => ⟨ℓ z, hmem _ hℓ z⟩, ℓ.continuous.subtype_mk _⟩
  rw [← hee] at h
  exact mul_left_cancel₀ he0 h

/-- The image of a knot off the circle under the twist. -/
def twistKnot (y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hy : ∀ t, y 0 t ∉ φ '' coreSet) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ t => ballTwist φ (y 0 t))
    (fun _ => contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_ballTwist hφ hinj hdet (hy t)).comp t (y.contDiff 0).contDiffAt)
    (fun _ t => congrArg (ballTwist φ) (y.periodic 0 t))
    (fun _ t h => by
      have hd := (((contDiffAt_ballTwist hφ hinj hdet (hy t)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t
        (((y.contDiff 0).differentiable (by simp)) t).hasDerivAt).deriv
      rw [show deriv (ballTwist φ ∘ y 0) t = 0 from h] at hd
      have hA := ((fderiv ℝ (ballTwist φ) (y 0 t)).toContinuousLinearEquivOfDetNeZero
        (det_fderiv_ballTwist_pos hφ hinj hdet (hy t)).ne').injective
      exact y.deriv_ne_zero 0 t (hA (by rw [map_zero]; exact hd.symm)))
    fun i j s t h => by
      refine ⟨Subsingleton.elim _ _, (y.injective (i := 0) (j := 0) ?_).2⟩
      exact injOn_ballTwist hinj (hy s) (hy t) h

/-- The twisted knot is the knot followed by the twist of the ball. -/
theorem twistKnot_apply (y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hy : ∀ t, y 0 t ∉ φ '' coreSet) (i : Fin 1) (t : ℝ) :
    twistKnot hφ hinj hdet y hy i t = ballTwist φ (y 0 t) := rfl

/-- The linking number of a knot with a loop. -/
abbrev knotLinking (y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range (y 0)) : ℤ :=
  linkingWith ((y.contDiff 0).of_le ENat.LEInfty.out) (y.periodic 0) ℓ hℓ

/-- The defect of the formula is a multiple of the linking number with the circle. -/
theorem exists_knotLinking_twistKnot (y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hy : ∀ t, y 0 t ∉ φ '' coreSet) :
    ∃ a : ℤ, ∀ (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ φ '' coreSet)
      (hℓy : ∀ z, ℓ z ∉ range (y 0))
      (hℓy' : ∀ z, twistLoop hφ hinj hdet ℓ hℓ z ∉ range (twistKnot hφ hinj hdet y hy 0)),
      knotLinking (twistKnot hφ hinj hdet y hy) (twistLoop hφ hinj hdet ℓ hℓ) hℓy' =
        knotLinking y ℓ hℓy + a * coreLinking hφ hinj hdet ℓ hℓ := by
  set c := coreKnot hφ hinj hdet with hc
  have hdisj : ∀ (i j : Fin 1) s t, c i s ≠ y j t := fun i j s t h => hy t (by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    rw [← range_coreKnot hφ hinj hdet]
    exact ⟨s, h⟩)
  let L := c.append y hdisj
  obtain ⟨T⟩ := Tube.nonempty L
  have hL0 : L (Fin.castAdd 1 0) = c 0 := funext fun t => Link.append_castAdd c y hdisj 0 t
  have hL1 : L (Fin.natAdd 1 0) = y 0 := funext fun t => Link.append_natAdd c y hdisj 0 t
  set y' := twistKnot hφ hinj hdet y hy with hy'
  let X := L.complementOf Finset.univ
  have hXc : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∉ range (c 0) := by
    rintro x ⟨t, ht⟩
    exact (L.mem_complementOf _ _).1 x.2 (Fin.castAdd 1 0) (Finset.mem_univ _) t
      (by rw [hL0]; exact ht)
  have hXy : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∉ range (y 0) := by
    rintro x ⟨t, ht⟩
    exact (L.mem_complementOf _ _).1 x.2 (Fin.natAdd 1 0) (Finset.mem_univ _) t
      (by rw [hL1]; exact ht)
  have hX : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∉ φ '' coreSet := fun x h =>
    hXc x (by rwa [hc, range_coreKnot])
  have hXy' : ∀ x : X, ballTwist φ x ∉ range (y' 0) := by
    rintro x ⟨t, ht⟩
    exact hXy x ⟨t, injOn_ballTwist hinj (hy t) (hX x) ht⟩
  let incl : C(X, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
  let fc : C(X, ↥(range (c 0))ᶜ) := ⟨fun x => ⟨x, hXc x⟩, continuous_subtype_val.subtype_mk _⟩
  let fy : C(X, ↥(range (y 0))ᶜ) := ⟨fun x => ⟨x, hXy x⟩, continuous_subtype_val.subtype_mk _⟩
  let fy' : C(X, ↥(range (y' 0))ᶜ) := twistToCompl hφ hinj hdet incl hX hXy'
  have : PathConnectedSpace X :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf _)
  let b : X := T.meridianOf Finset.univ (Fin.castAdd 1 0) 1
  let μ : C(Circle, X) := T.meridianOf Finset.univ (Fin.castAdd 1 0)
  set e := coreLinking hφ hinj hdet (incl.comp μ) (fun z => hX _) with he
  set a := e * knotLinking y' (twistLoop hφ hinj hdet (incl.comp μ) fun z => hX _)
    (fun z => hXy' _) with ha
  refine ⟨a, ?_⟩
  have hKc : ContDiff ℝ 1 (c 0) := (c.contDiff 0).of_le ENat.LEInfty.out
  have hKy : ContDiff ℝ 1 (y 0) := (y.contDiff 0).of_le ENat.LEInfty.out
  have hKy' : ContDiff ℝ 1 (y' 0) := (y'.contDiff 0).of_le ENat.LEInfty.out
  let ξ : FundamentalGroup X b →* Multiplicative ℤ :=
    ((linkingHom hKy' (y'.periodic 0) (fy' b)).comp (FundamentalGroup.map fy' b)) *
      ((zpowGroupHom (-1)).comp
        ((linkingHom hKy (y.periodic 0) (fy b)).comp (FundamentalGroup.map fy b))) *
      ((zpowGroupHom (-a)).comp
        ((linkingHom hKc (c.periodic 0) (fc b)).comp (FundamentalGroup.map fc b)))
  have hval : ∀ (g : FundamentalGroup X b) (γ : C(Circle, X)),
      FundamentalGroup.RepresentsLoop g γ →
      Multiplicative.toAdd (ξ g) =
        knotLinking y' (twistLoop hφ hinj hdet (incl.comp γ) fun z => hX _) (fun z => hXy' _) +
          -1 * knotLinking y (incl.comp γ) (fun z => hXy _) +
          -a * coreLinking hφ hinj hdet (incl.comp γ) (fun z => hX _) := by
    intro g γ hg
    simp only [ξ, MonoidHom.mul_apply, MonoidHom.comp_apply, zpowGroupHom_apply, toAdd_mul,
      toAdd_zpow, smul_eq_mul]
    rw [linkingHom_eq_linkingWith hKy' (y'.periodic 0) fy' hg
      (twistLoop hφ hinj hdet (incl.comp γ) fun z => hX _) (fun z => hXy' _) fun z => rfl,
      linkingHom_eq_linkingWith hKy (y.periodic 0) fy hg (incl.comp γ) (fun z => hXy _)
        fun z => rfl,
      linkingHom_eq_linkingWith hKc (c.periodic 0) fc hg (incl.comp γ) (fun z => hXc _)
        fun z => rfl]
    rfl
  have hne : Fin.natAdd 1 (0 : Fin 1) ≠ Fin.castAdd 1 (0 : Fin 1) := by decide
  have hkill : ∀ g, ξ g = 1 := by
    refine T.eq_one_of_forall_meridianOf Finset.univ ξ fun i _ g hg => ?_
    apply Multiplicative.toAdd.injective
    rw [hval g _ hg, toAdd_one]
    revert hg
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> intro hg <;>
      obtain rfl := Subsingleton.elim j 0
    · have hy0 : knotLinking y (incl.comp μ) (fun z => hXy _) = 0 := by
        have h := linkingWith_meridianOf_of_ne T hne (L := L)
          (by rw [hL1]; exact hKy) (by rw [hL1]; exact y.periodic 0) (incl.comp μ)
          (fun z => by rw [hL1]; exact hXy _) fun z => rfl
        exact (linkingWith_congr_curve _ _ hL1.symm _ _ _ _ _).trans h
      have hee : e * e = 1 := by
        have h := linkingWith_meridianOf T (Fin.castAdd 1 0) (by rw [hL0]; exact hKc)
          (by rw [hL0]; exact c.periodic 0) (incl.comp μ)
          (fun z => by rw [hL0]; exact hXc _) fun z => rfl
        have h' : (e : ℝ) = Real.sign (T.coreFrameDet (Fin.castAdd 1 0)) := by
          rw [← h]
          exact_mod_cast linkingWith_congr_curve _ _ hL0.symm _ _ _ _ _
        have h2 : ((e * e : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
          push_cast
          rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero (Fin.castAdd 1 0))
            with hs | hs <;> rw [h', hs] <;> norm_num
        exact_mod_cast h2
      show knotLinking y' (twistLoop hφ hinj hdet (incl.comp μ) fun z => hX _) _ +
        -1 * knotLinking y (incl.comp μ) _ + -a * e = 0
      rw [hy0, ha]
      linear_combination
        (-knotLinking y' (twistLoop hφ hinj hdet (incl.comp μ) fun z => hX _) (fun z => hXy' _))
          * hee
    · set ν : C(Circle, X) := T.meridianOf Finset.univ (Fin.natAdd 1 0)
      have hc0 : coreLinking hφ hinj hdet (incl.comp ν) (fun z => hX _) = 0 := by
        have h := linkingWith_meridianOf_of_ne T hne.symm (L := L)
          (by rw [hL0]; exact hKc) (by rw [hL0]; exact c.periodic 0) (incl.comp ν)
          (fun z => by rw [hL0]; exact hXc _) fun z => rfl
        exact (linkingWith_congr_curve _ _ hL0.symm _ _ _ _ _).trans h
      have hTU : ∀ x, T (Fin.natAdd 1 0) x ∈ (φ '' coreSet)ᶜ := by
        intro x h
        rw [← range_coreKnot hφ hinj hdet] at h
        obtain ⟨t, ht⟩ := h
        have ht' : L (Fin.castAdd 1 0) t = T (Fin.natAdd 1 0) x := by rw [hL0]; exact ht
        rw [← T.core] at ht'
        exact hne (T.injective ht').1.symm
      have h1 := linkingWith_comp_meridianOf T (Fin.natAdd 1 0) hTU
        (fun p hp => contDiffAt_ballTwist hφ hinj hdet hp) (injOn_ballTwist hinj)
        (fun p hp => det_fderiv_ballTwist_pos hφ hinj hdet hp) hKy' (y'.periodic 0)
        (fun t => by rw [hL1]; rfl) (twistLoop hφ hinj hdet (incl.comp ν) fun z => hX _)
        (fun z => hXy' _) fun z => rfl
      have h2 : ((knotLinking y (incl.comp ν) fun z => hXy _ : ℤ) : ℝ) =
          Real.sign (T.coreFrameDet (Fin.natAdd 1 0)) := by
        have h := linkingWith_meridianOf T (Fin.natAdd 1 0) (by rw [hL1]; exact hKy)
          (by rw [hL1]; exact y.periodic 0) (incl.comp ν)
          (fun z => by rw [hL1]; exact hXy _) fun z => rfl
        rw [← h]
        exact_mod_cast linkingWith_congr_curve _ _ hL1.symm _ _ _ _ _
      have h3 : knotLinking y' (twistLoop hφ hinj hdet (incl.comp ν) fun z => hX _)
          (fun z => hXy' _) = knotLinking y (incl.comp ν) (fun z => hXy _) := by
        exact_mod_cast h1.trans h2.symm
      rw [h3, hc0]
      ring
  intro ℓ hℓ hℓy hℓy'
  have hmem : ∀ z, ℓ z ∈ X := fun z => (L.mem_complementOf _ _).2 fun i _ t ht => by
    revert ht
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> intro ht <;>
      obtain rfl := Subsingleton.elim j 0
    · rw [hL0] at ht
      exact hℓ z (by rw [← range_coreKnot hφ hinj hdet]; exact ⟨t, ht⟩)
    · rw [hL1] at ht
      exact hℓy z ⟨t, ht⟩
  let γ : C(Circle, X) := ⟨fun z => ⟨ℓ z, hmem z⟩, ℓ.continuous.subtype_mk _⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop b γ
  have h := hval g γ hg
  rw [hkill g, toAdd_one] at h
  change 0 = knotLinking y' (twistLoop hφ hinj hdet ℓ hℓ) hℓy' + -1 * knotLinking y ℓ hℓy +
    -a * coreLinking hφ hinj hdet ℓ hℓ at h
  linarith

/-- **The linking number of a knot and a loop under the twist.** -/
theorem linkingWith_twistKnot (y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hy : ∀ t, y 0 t ∉ φ '' coreSet) (ℓy : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓye : ∀ t, ℓy (Circle.exp t) = y 0 t) (hyc : ∀ z, ℓy z ∉ φ '' coreSet)
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ φ '' coreSet)
    (hℓy : ∀ z, ℓ z ∉ range (y 0))
    (hℓy' : ∀ z, twistLoop hφ hinj hdet ℓ hℓ z ∉ range (twistKnot hφ hinj hdet y hy 0)) :
    knotLinking (twistKnot hφ hinj hdet y hy) (twistLoop hφ hinj hdet ℓ hℓ) hℓy' =
      knotLinking y ℓ hℓy +
        coreLinking hφ hinj hdet ℓy hyc * coreLinking hφ hinj hdet ℓ hℓ := by
  obtain ⟨a, ha⟩ := exists_knotLinking_twistKnot hφ hinj hdet y hy
  suffices h : a = coreLinking hφ hinj hdet ℓy hyc by rw [ha ℓ hℓ hℓy hℓy', h]
  set c := coreKnot hφ hinj hdet with hc
  set y' := twistKnot hφ hinj hdet y hy with hy'
  -- a small meridian of the circle, inside a ball around the circle that misses both knots
  have hy'c : ∀ t, y' 0 t ∉ φ '' coreSet := fun t => ballTwist_notMem hinj (hy t)
  obtain ⟨δ, hδ, hδ1, hsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ δ →
      φ (tubeMap (θ, w)) ∉ range (y 0) ∪ range (y' 0) := by
    have hclosed : IsClosed (range (y 0) ∪ range (y' 0)) :=
      ((y.isCompact_range_component 0).union (y'.isCompact_range_component 0)).isClosed
    have hW : IsOpen ((fun x : ℝ × ℂ => φ (tubeMap x)) ⁻¹' (range (y 0) ∪ range (y' 0))ᶜ) :=
      hclosed.isOpen_compl.preimage (hφ.continuous.comp contDiff_tubeMap.continuous)
    have hsub : Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({0} : Set ℂ) ⊆
        (fun x : ℝ × ℂ => φ (tubeMap x)) ⁻¹' (range (y 0) ∪ range (y' 0))ᶜ := by
      rintro ⟨θ, w⟩ ⟨-, rfl : w = 0⟩
      have hmem : φ (tubeMap (θ, 0)) ∈ φ '' coreSet := mem_image_of_mem φ (tubeMap_zero_mem θ)
      rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · exact hy t (ht ▸ hmem)
      · exact hy'c t (ht ▸ hmem)
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
      hW hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
    refine ⟨min (δ / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun θ w hw => ?_⟩
    have hwv : w ∈ v := hball (by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [min_le_left (δ / 2) 1])
    have hper : Function.Periodic (fun θ : ℝ => tubeMap (θ, w)) (2 * Real.pi) :=
      fun θ => tubeMap_periodic θ w
    obtain ⟨θ', hθ', he⟩ := hper.exists_mem_Ico₀ (by positivity) θ
    rw [he]
    exact huv ⟨hu (Ico_subset_Icc_self hθ'), hwv⟩
  set μ := meridianLoop hφ δ with hμ
  have hμc : ∀ z, μ z ∉ φ '' coreSet := meridianLoop_notMem hφ hinj hδ hδ1
  have hμeval : ∀ t, μ (Circle.exp t) = φ (tubeMap (0, δ * Complex.exp (t * Complex.I))) :=
    fun t => curveLoop_exp _ _ _ t
  have hμy : ∀ z, μ z ∉ range (y 0) := fun z h => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [hμeval] at h
    exact hsmall 0 _ (by simp [abs_of_pos hδ]) (Or.inl h)
  have hμy' : ∀ z, twistLoop hφ hinj hdet μ hμc z ∉ range (y' 0) := by
    rintro z ⟨t, ht⟩
    exact hμy z ⟨t, injOn_ballTwist hinj (hy t) (hμc z) ht⟩
  have h1 := ha μ hμc hμy hμy'
  have hμ1 : coreLinking hφ hinj hdet μ hμc = 1 :=
    linkingWith_meridianLoop hφ hinj hdet hδ hδ1 _
  -- the meridian contracts without meeting the knot
  have hμ0 : knotLinking y μ hμy = 0 := by
    have hq : φ (tubeMap (0, 0)) ∉ range (y 0) := fun h =>
      hsmall 0 0 (by simp [hδ.le]) (Or.inl h)
    refine (linkingWith_eq_of_homotopy _ _ hμy
      (ℓ' := ContinuousMap.const _ (φ (tubeMap (0, 0)))) (fun _ => hq)
      ⟨fun x => φ (tubeMap (0, (((1 - (x.1 : ℝ)) * δ : ℝ) : ℂ) * x.2)),
        hφ.continuous.comp (contDiff_tubeMap.continuous.comp (by fun_prop))⟩ (fun x h => ?_)
      (fun z => ?_) fun z => ?_).trans (linkingWith_const _ _ (fun _ => hq) fun _ => rfl)
    · refine hsmall 0 _ ?_ (Or.inl h)
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sub_nonneg.2 x.1.2.2) hδ.le)]
      nlinarith [x.1.2.1]
    · obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [hμeval]
      simp [Circle.coe_exp]
    · simp
  -- the twisted meridian runs once around the circle
  obtain ⟨L, hL, hL2, hLμ⟩ := exists_lift_twistMap_tubeMap hδ hδ1
  have hμ' : knotLinking y' (twistLoop hφ hinj hdet μ hμc) hμy' =
      coreLinking hφ hinj hdet ℓy hyc := by
    -- the lift is periodic up to a full turn, so it gives a homotopy of loops
    let Θ : ℝ → ℝ := fun t => L (toIcoMod Real.two_pi_pos 0 t) +
      (t - toIcoMod Real.two_pi_pos 0 t)
    have hper : ∀ u : ℝ, Function.Periodic (fun t : ℝ => φ (tubeMap ((1 - u) * Θ t + u * (t + L 0),
        (((1 - u) * δ : ℝ) : ℂ) * Complex.exp (t * Complex.I)))) (2 * Real.pi) := by
      intro u t
      have e : Θ (t + 2 * Real.pi) = Θ t + 2 * Real.pi := by
        simp only [Θ, toIcoMod_add_right]
        ring
      simp only [e]
      rw [show (1 - u) * (Θ t + 2 * Real.pi) + u * (t + 2 * Real.pi + L 0) =
        ((1 - u) * Θ t + u * (t + L 0)) + 2 * Real.pi by ring, tubeMap_periodic]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hΘc : Continuous Θ := by
      have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      have hq : Continuous fun z : AddCircle (2 * Real.pi) =>
          AddCircle.liftIco (2 * Real.pi) 0 (fun t => L t - t) z :=
        AddCircle.liftIco_zero_continuous (by simp [hL2]) (hL.sub continuous_id).continuousOn
      have e : Θ = fun t : ℝ => AddCircle.liftIco (2 * Real.pi) 0 (fun t => L t - t)
          (t : AddCircle (2 * Real.pi)) + t := by
        funext t
        rw [AddCircle.liftIco, comp_apply, Set.domRestrict_apply]
        show Θ t = (L (toIcoMod Real.two_pi_pos 0 t) - toIcoMod Real.two_pi_pos 0 t) + t
        simp only [Θ]
        ring
      rw [e]
      exact (hq.comp (AddCircle.continuous_mk' _)).add continuous_id
    let H : C(I × Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun x =>
      φ (tubeMap ((1 - (x.1 : ℝ)) * Θ (Complex.arg x.2) + x.1 * (Complex.arg x.2 + L 0),
        (((1 - (x.1 : ℝ)) * δ : ℝ) : ℂ) * Complex.exp (Complex.arg x.2 * Complex.I))), by
      have hc : Continuous fun p : I × ℝ => φ (tubeMap ((1 - (p.1 : ℝ)) * Θ p.2 +
          p.1 * (p.2 + L 0), (((1 - (p.1 : ℝ)) * δ : ℝ) : ℂ) *
            Complex.exp (p.2 * Complex.I))) :=
        hφ.continuous.comp (contDiff_tubeMap.continuous.comp (by fun_prop))
      have hq : Topology.IsQuotientMap fun p : I × ℝ => (p.1, Circle.exp p.2) :=
        (IsOpenQuotientMap.id.prodMap ⟨exists_exp_eq, Circle.exp.continuous,
          Circle.isAddQuotientCoveringMap_exp.isCoveringMap.isOpenMap⟩).isQuotientMap
      rw [hq.continuous_iff]
      convert hc using 1
      funext p
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp p.2))
      show φ _ = φ _
      rw [hk]
      exact (hper p.1).int_mul k p.2⟩
    have hH : ∀ x, H x ∉ range (y' 0) := fun x h => hsmall _ _ (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sub_nonneg.2 x.1.2.2) hδ.le)]
      nlinarith [x.1.2.1]) (Or.inr h)
    let ℓc : C(Circle, EuclideanSpace ℝ (Fin 3)) := curveLoop (fun t => c 0 (t + L 0))
      ((c.contDiff 0).continuous.comp (continuous_id.add continuous_const))
      (fun t => by
        simp only
        rw [show t + 2 * Real.pi + L 0 = t + L 0 + 2 * Real.pi by ring, c.periodic 0])
    let ℓc0 : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
      curveLoop (c 0) (c.contDiff 0).continuous (c.periodic 0)
    have hcy' : ∀ t, c 0 t ∉ range (y' 0) := fun t h =>
      hsmall t 0 (by simp [hδ.le]) (Or.inr h)
    have hℓce : ∀ t, ℓc (Circle.exp t) = c 0 (t + L 0) := fun t => curveLoop_exp _ _ _ t
    have hℓc : ∀ z, ℓc z ∉ range (y' 0) := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [hℓce]
      exact hcy' _
    have hℓc0 : ∀ z, ℓc0 z ∉ range (y' 0) := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [show ℓc0 (Circle.exp t) = c 0 t from curveLoop_exp _ _ _ t]
      exact hcy' _
    refine (linkingWith_eq_of_homotopy _ _ hμy' hℓc H hH (fun z => ?_) fun z => ?_).trans ?_
    · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico 0 (2 * Real.pi), Circle.exp t = z := by
        obtain ⟨t, rfl⟩ := exists_exp_eq z
        obtain ⟨t', ht', he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos t
        exact ⟨t', ht', he.symm⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      rw [twistLoop_apply, hμeval, ballTwist_apply hinj (tubeMap_mem_standardBall
        (x := ((0 : ℝ), (δ : ℂ) * Complex.exp (t * Complex.I)))
        ((Complex.abs_re_le_norm _).trans (by simp [abs_of_pos hδ]; linarith))
        ((Complex.abs_im_le_norm _).trans (by simp [abs_of_pos hδ]; linarith))),
        hLμ t (Ico_subset_Icc_self ht) 0]
      show φ _ = φ _
      rw [hk]
      refine ((hper 0).int_mul k t).trans ?_
      have hΘ : Θ t = L t := by
        simp only [Θ, (toIcoMod_eq_self Real.two_pi_pos).2 (by rwa [zero_add])]
        ring
      simp [hΘ]
    · obtain ⟨t, rfl⟩ := exists_exp_eq z
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      rw [hℓce]
      show φ _ = _
      rw [hk, hc, coreKnot_apply]
      refine ((hper 1).int_mul k t).trans ?_
      simp
    · have hrot : linkingWith ((y'.contDiff 0).of_le ENat.LEInfty.out) (y'.periodic 0) ℓc hℓc =
          linkingWith ((y'.contDiff 0).of_le ENat.LEInfty.out) (y'.periodic 0) ℓc0 hℓc0 := by
        refine linkingWith_eq_of_homotopy _ _ hℓc hℓc0
          ⟨fun x => ℓc0 (x.2 * Circle.exp ((1 - (x.1 : ℝ)) * L 0)), by fun_prop⟩
          (fun x => hℓc0 _) (fun z => ?_) fun z => by simp
        obtain ⟨t, rfl⟩ := exists_exp_eq z
        simp [hℓce, ← Circle.exp_add, show ∀ t, ℓc0 (Circle.exp t) = c 0 t from
          fun t => curveLoop_exp _ _ _ t]
      rw [hrot]
      have hloop : ∀ t, twistLoop hφ hinj hdet ℓy hyc (Circle.exp t) = y' 0 t := fun t => by
        rw [twistLoop_apply, hℓye]
        rfl
      rw [linkingWith_symm _ _ ((c.contDiff 0).of_le ENat.LEInfty.out) (c.periodic 0)
        (twistLoop hφ hinj hdet ℓy hyc) ℓc0 hℓc0
        (fun z => notMem_range_coreKnot hφ hinj hdet (ballTwist_notMem hinj (hyc z))) hloop
        fun t => curveLoop_exp _ _ _ t]
      exact linkingWith_core_twistLoop hφ hinj hdet ℓy hyc fun z => ballTwist_notMem hinj (hyc z)
  rw [hμ', hμ0, hμ1, zero_add, mul_one] at h1
  exact h1.symm

/-- **The linking number of two smooth closed curves under the twist.** -/
theorem curveLinkingNumber_ballTwist {α β : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hpα : Function.Periodic α (2 * Real.pi))
    (hpβ : Function.Periodic β (2 * Real.pi)) (hne : ∀ s t, α s ≠ β t)
    (hαc : ∀ t, α t ∉ φ '' coreSet) (hβc : ∀ t, β t ∉ φ '' coreSet) :
    curveLinkingNumber (fun t => ballTwist φ (α t)) (fun t => ballTwist φ (β t)) =
      curveLinkingNumber α β +
        curveLinkingNumber (coreKnot hφ hinj hdet 0) α *
          curveLinkingNumber (coreKnot hφ hinj hdet 0) β := by
  set c := coreKnot hφ hinj hdet with hc
  have hhα : ContDiff ℝ ∞ fun t => ballTwist φ (α t) := contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_ballTwist hφ hinj hdet (hαc t)).comp t hα.contDiffAt
  have hhβ : ContDiff ℝ ∞ fun t => ballTwist φ (β t) := contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_ballTwist hφ hinj hdet (hβc t)).comp t hβ.contDiffAt
  have hphα : Function.Periodic (fun t => ballTwist φ (α t)) (2 * Real.pi) := fun t => by
    simp only [hpα t]
  let ℓα := curveLoop α hα.continuous hpα
  let ℓβ := curveLoop β hβ.continuous hpβ
  have hαc' : ∀ z, ℓα z ∉ φ '' coreSet := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z; rw [curveLoop_exp]; exact hαc t
  have hβc' : ∀ z, ℓβ z ∉ φ '' coreSet := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z; rw [curveLoop_exp]; exact hβc t
  have hβα : ∀ z, ℓβ z ∉ range α := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [curveLoop_exp]
    rintro ⟨s, hs⟩
    exact hne s t hs
  -- an embedded curve near `α`
  have hXc : IsClosed (φ '' coreSet ∪ range β) := by
    refine IsClosed.union ?_ ?_
    · rw [← range_coreKnot hφ hinj hdet]
      exact (c.isCompact_range_component 0).isClosed
    · rw [← hpβ.image_Icc Real.two_pi_pos 0]
      exact (isCompact_Icc.image hβ.continuous).isClosed
  have hαX : ∀ z, ℓα z ∈ (φ '' coreSet ∪ range β)ᶜ := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [curveLoop_exp]
    rintro (h | ⟨s, hs⟩)
    exacts [hαc t h, hne t s hs.symm]
  obtain ⟨ε, hε, hthick⟩ := (isCompact_range ℓα.continuous).exists_thickening_subset_open
    hXc.isOpen_compl (by rintro _ ⟨z, rfl⟩; exact hαX z)
  obtain ⟨k, κ, hk, hκe, hκN, -⟩ := Skein.Homotopy.exists_knot_mem_of_isOpen
    finrank_euclideanSpace_fin ℓα
    (show ∀ z, (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).IsInteriorPoint (ℓα z) from
      fun z => BoundarylessManifold.isInteriorPoint) (Metric.isOpen_ball (x := ℓα) (ε := ε))
    (Metric.mem_ball_self hε) (Fin.elim0 (α := ℝ → EuclideanSpace ℝ (Fin 3))) fun j => j.elim0
  have hk' : ContDiff ℝ ∞ k := (hk.1 0).contDiff
  have hs0 : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  let y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ t => k ((2 * Real.pi)⁻¹ * t))
      (fun _ => hk'.comp (contDiff_const.mul contDiff_id))
      (fun _ t => by
        show k _ = k _
        rw [mul_add, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)]
        exact hk.2.1 0 _)
      (fun _ t h => by
        have hd := ((hk'.differentiable (by simp)) ((2 * Real.pi)⁻¹ * t)).hasDerivAt.scomp t
          ((hasDerivAt_id t).const_mul (2 * Real.pi)⁻¹)
        have h' : deriv (fun t => k ((2 * Real.pi)⁻¹ * t)) t = 0 := h
        rw [show (fun t => k ((2 * Real.pi)⁻¹ * t)) = k ∘ HMul.hMul (2 * Real.pi)⁻¹
          from rfl, hd.deriv, mul_one, smul_eq_zero] at h'
        have hi := hk.2.2.1 0 ((2 * Real.pi)⁻¹ * t)
        rw [mfderiv_eq_fderiv] at hi
        refine one_ne_zero (α := ℝ) (hi ?_)
        show fderiv ℝ k _ 1 = fderiv ℝ k _ 0
        rw [map_zero]
        simpa using h'.resolve_left hs0)
      fun i j s t h => by
        obtain ⟨-, m, hm⟩ := hk.2.2.2.1 0 0 _ _ h
        refine ⟨Subsingleton.elim _ _, -m, ?_⟩
        field_simp at hm
        push_cast
        linarith
  have hκy : ∀ t, κ (Circle.exp t) = y 0 t := fun t => by
    show _ = k _
    rw [← hκe, mul_inv_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0)]
  have hnear : ∀ (u : I) (z : Circle), (1 - (u : ℝ)) • ℓα z + (u : ℝ) • κ z ∉
      φ '' coreSet ∪ range β := by
    intro u z
    refine hthick (Metric.mem_thickening_iff.2 ⟨ℓα z, mem_range_self z, ?_⟩)
    have hd : dist (κ z) (ℓα z) < ε :=
      ((ContinuousMap.dist_lt_iff hε).1 (Metric.mem_ball.1 hκN)) z
    rw [dist_eq_norm] at hd ⊢
    rw [show (1 - (u : ℝ)) • ℓα z + (u : ℝ) • κ z - ℓα z = (u : ℝ) • (κ z - ℓα z) by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg u.2.1]
    nlinarith [u.2.2, norm_nonneg (κ z - ℓα z)]
  let H : C(I × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => (1 - (x.1 : ℝ)) • ℓα x.2 + (x.1 : ℝ) • κ x.2, by fun_prop⟩
  have hκX : ∀ z, κ z ∉ φ '' coreSet ∪ range β := fun z => by simpa using hnear 1 z
  have hκc : ∀ z, κ z ∉ φ '' coreSet := fun z h => hκX z (Or.inl h)
  have hyc : ∀ t, y 0 t ∉ φ '' coreSet := fun t => by rw [← hκy]; exact hκc _
  -- the linking numbers of the embedded curve are those of `α`
  have hK := hβ.of_le (ENat.LEInfty.out (m := 1))
  have hhK := hhβ.of_le (ENat.LEInfty.out (m := 1))
  have hphβ : Function.Periodic (fun t => ballTwist φ (β t)) (2 * Real.pi) := fun t => by
    simp only [hpβ t]
  have hκβ : ∀ z, κ z ∉ range β := fun z h => hκX z (Or.inr h)
  have hαβ : ∀ z, ℓα z ∉ range β := fun z h => hαX z (Or.inr h)
  have htwist : ∀ (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ φ '' coreSet),
      (∀ z, ℓ z ∉ range β) → ∀ z, twistLoop hφ hinj hdet ℓ hℓ z ∉
        range fun t => ballTwist φ (β t) := by
    rintro ℓ hℓ h z ⟨t, ht⟩
    exact h z ⟨t, injOn_ballTwist hinj (hβc t) (hℓ z) ht⟩
  have e1 : linkingWith hK hpβ ℓα hαβ = linkingWith hK hpβ κ hκβ :=
    linkingWith_eq_of_homotopy _ _ _ _ H (fun x h => hnear x.1 x.2 (Or.inr h))
      (fun z => by simp [H]) fun z => by simp [H]
  have e2 : coreLinking hφ hinj hdet ℓα hαc' = coreLinking hφ hinj hdet κ hκc :=
    linkingWith_eq_of_homotopy _ _ _ _ H
      (fun x h => hnear x.1 x.2 (Or.inl (by rwa [range_coreKnot] at h)))
      (fun z => by simp [H]) fun z => by simp [H]
  have e3 : linkingWith hhK hphβ (twistLoop hφ hinj hdet ℓα hαc') (htwist _ _ hαβ) =
      linkingWith hhK hphβ (twistLoop hφ hinj hdet κ hκc) (htwist _ _ hκβ) := by
    refine linkingWith_eq_of_homotopy _ _ _ _
      ⟨fun x => ballTwist φ (H x), continuous_iff_continuousAt.2 fun x =>
        (contDiffAt_ballTwist hφ hinj hdet (p := H x) fun h =>
          hnear x.1 x.2 (Or.inl h)).continuousAt.comp H.continuous.continuousAt⟩
      (fun x => ?_) (fun z => by simp [H]) fun z => by simp [H]
    rintro ⟨t, ht⟩
    exact hnear x.1 x.2 (Or.inr ⟨t, injOn_ballTwist hinj (hβc t)
      (fun h => hnear x.1 x.2 (Or.inl h)) ht⟩)
  -- the formula for the embedded curve
  have hβy : ∀ z, ℓβ z ∉ range (y 0) := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [curveLoop_exp]
    rintro ⟨s, hs⟩
    exact hκβ (Circle.exp s) ⟨t, by rw [hκy, hs]⟩
  have hβy' : ∀ z, twistLoop hφ hinj hdet ℓβ hβc' z ∉
      range (twistKnot hφ hinj hdet y hyc 0) := by
    rintro z ⟨t, ht⟩
    exact hβy z ⟨t, injOn_ballTwist hinj (hyc t) (hβc' z) ht⟩
  have hmain := linkingWith_twistKnot hφ hinj hdet y hyc κ hκy hκc ℓβ hβc' hβy hβy'
  have s1 : linkingWith hK hpβ κ hκβ = knotLinking y ℓβ hβy :=
    linkingWith_symm hK hpβ ((y.contDiff 0).of_le ENat.LEInfty.out) (y.periodic 0) ℓβ κ hκβ hβy
      (fun t => curveLoop_exp _ _ _ t) hκy
  have s2 : linkingWith hhK hphβ (twistLoop hφ hinj hdet κ hκc) (htwist _ _ hκβ) =
      knotLinking (twistKnot hφ hinj hdet y hyc) (twistLoop hφ hinj hdet ℓβ hβc') hβy' :=
    linkingWith_symm hhK hphβ (((twistKnot hφ hinj hdet y hyc).contDiff 0).of_le ENat.LEInfty.out)
      ((twistKnot hφ hinj hdet y hyc).periodic 0) _ _ _ _
      (fun t => by simp [ℓβ, curveLoop_exp]) fun t => by simp [hκy, twistKnot_apply]
  have hcK : ContDiff ℝ 1 (c 0) := (c.contDiff 0).of_le ENat.LEInfty.out
  rw [curveLinkingNumber_eq_linkingWith hcK (c.periodic 0) (hα.of_le ENat.LEInfty.out) ℓα
      (fun z => notMem_range_coreKnot hφ hinj hdet (hαc' z)) (fun t => curveLoop_exp _ _ _ t),
    curveLinkingNumber_eq_linkingWith hcK (c.periodic 0) (hβ.of_le ENat.LEInfty.out) ℓβ
      (fun z => notMem_range_coreKnot hφ hinj hdet (hβc' z)) (fun t => curveLoop_exp _ _ _ t),
    curveLinkingNumber_eq_linkingWith (hα.of_le ENat.LEInfty.out) hpα hK ℓβ hβα
      fun t => curveLoop_exp _ _ _ t,
    curveLinkingNumber_eq_linkingWith (hhα.of_le ENat.LEInfty.out) hphα hhK
      (twistLoop hφ hinj hdet ℓβ hβc')
      (by
        rintro z ⟨t, ht⟩
        exact hβα z ⟨t, injOn_ballTwist hinj (hαc t) (hβc' z) ht⟩)
      fun t => by simp [ℓβ, curveLoop_exp],
    linkingWith_symm (hα.of_le ENat.LEInfty.out) hpα hK hpβ ℓα ℓβ hβα hαβ
      (fun t => curveLoop_exp _ _ _ t) (fun t => curveLoop_exp _ _ _ t),
    linkingWith_symm (hhα.of_le ENat.LEInfty.out) hphα hhK hphβ
      (twistLoop hφ hinj hdet ℓα hαc') (twistLoop hφ hinj hdet ℓβ hβc') _ (htwist _ _ hαβ)
      (fun t => by simp [ℓα, curveLoop_exp]) (fun t => by simp [ℓβ, curveLoop_exp]),
    e3, s2, hmain, e1, s1]
  show _ + coreLinking hφ hinj hdet κ hκc * _ = _ + coreLinking hφ hinj hdet ℓα hαc' * _
  rw [e2]
  rfl

end Knot.CrossingTwist

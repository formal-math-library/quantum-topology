/-
The class of a twist along a band is a power of the Dehn twist about its core.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.Core
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Published2.DehnTwist.MappingClass
import Canon.Surface.PositiveDehnTwist

/-!
# Twists along bands as powers of Dehn twists

Let `b` be an annular band in an oriented surface, off a set of marked points.  The mapping class
of the twist along `b` by `n` turns is the `n`-th power of a Dehn twist about the core of `b`: of
the right-handed one if the parametrisation of `b` preserves the orientation, and of the left-handed
one if it reverses it.

## Main results

* `Published2.Links.DehnTwistPower.twistClass_eq_zpow`
* `Published2.Links.DehnTwistPower.isDehnTwist_twistClass`,
  `Published2.Links.DehnTwistPower.isPositiveDehnTwist_twistClass`
* `Published2.Links.DehnTwistPower.isPositiveDehnTwist_iff`: the left-handed Dehn twists are the
  twists along the bands that reverse the orientation, with any angle function.
* `Published2.Links.DehnTwistPower.exists_zpow_of_isAnnularBand`: the same for the open bands of the
  proofs and their twists.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DehnTwistPower

open Published2.DehnTwist (AnnularBand Profile)
open Published2.Links.DehnTwist (stepProfile middleBand)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S} (hP : Disjoint (range b) P)

/-- Along one band the numbers of turns add up. -/
theorem twist_add (f : Profile) (m n : ℤ) : b.twist f (m + n) = b.twist f m * b.twist f n := by
  refine (AnnularBand.eq_twist (fun p => ?_) fun x hx => ?_).symm
  · rw [Homeomorph.mul_apply, AnnularBand.twist_apply, AnnularBand.twist_apply]
    refine congrArg b (Prod.ext ?_ rfl)
    change p.1 * f.turn p.2 ^ n * f.turn p.2 ^ m = p.1 * f.turn p.2 ^ (m + n)
    rw [zpow_add, mul_assoc, mul_comm (f.turn p.2 ^ m)]
  · rw [Homeomorph.mul_apply, b.twist_apply_of_notMem f n hx, b.twist_apply_of_notMem f m hx]

/-- **The class of the twist by `n` turns is the `n`-th power** of the class of the twist by one
turn. -/
theorem twistClass_eq_zpow (n : ℤ) : b.twistClass o hP n = b.twistClass o hP 1 ^ n := by
  let F : Multiplicative ℤ →* Surface.Mod o P :=
    MonoidHom.mk' (fun n => b.twistClass o hP n.toAdd) fun m n => by
      rw [← b.mk_twistDiffeo o hP stepProfile, ← b.mk_twistDiffeo o hP stepProfile,
        ← b.mk_twistDiffeo o hP stepProfile, ← QuotientGroup.mk_mul]
      exact congrArg _ (Subtype.ext (twist_add b stepProfile _ _))
  have h : Multiplicative.ofAdd n = Multiplicative.ofAdd 1 ^ n := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  exact (congrArg F h).trans (map_zpow F (Multiplicative.ofAdd 1) n)

/-- With the angle function of the proofs the twist of the annulus by one turn is the one in the
definition of Dehn twists. -/
theorem annulusTwist_stepProfile (n : ℤ) :
    stepProfile.annulusTwist n = Surface.AnnulusTwist.twist n := by
  refine Homeomorph.ext fun p => Prod.ext ?_ rfl
  change p.1 * Circle.exp (2 * Real.pi * Canon.Band.step (3 * ((p.2 : ℝ) - 1 / 2))) ^ n =
    p.1 * Circle.exp (2 * Real.pi * n * Surface.AnnulusTwist.profile p.2)
  rw [← Circle.exp_intCast_mul, Canon.Band.step, Surface.AnnulusTwist.profile]
  ring_nf

/-- The core of a band as a subset of its image. -/
theorem image_eq_range_core : b '' {p | (p.2 : ℝ) = 1 / 2} = range b.core := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, congrArg b (Prod.ext rfl (Subtype.ext (Eq.symm hp)))⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl, rfl⟩

/-- Along a band that preserves the orientation, the twist by one turn is the right-handed Dehn
twist about the core. -/
theorem isDehnTwist_twistClass
    (ho : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b) :
    Surface.IsDehnTwist o P (range b.core) (b.twistClass o hP 1) := by
  refine ⟨b, b.twistDiffeo o hP stepProfile 1, b.isEmbedding, b.contMDiff, ho, hP,
    image_eq_range_core b, fun p => ?_, fun x hx => b.twist_apply_of_notMem stepProfile 1 hx,
    b.mk_twistDiffeo o hP stepProfile 1⟩
  refine (b.twist_apply stepProfile 1 p).trans ?_
  rw [annulusTwist_stepProfile, Int.cast_one]

/-- **A band turned over**: the band `(z, t) ↦ b (z⁻¹, t)` has the image and the core of `b` and the
opposite orientation, and its twists are those of `b` in the opposite direction. -/
theorem exists_reversed
    (ho : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o) b) :
    ∃ b' : AnnularBand I S, range b' = range b ∧ range b'.core = range b.core ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b' ∧
      ∀ (f : Profile) (n : ℤ), b'.twist f n = b.twist f (-n) := by
  let v : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 :=
    (Homeomorph.inv Circle).prodCongr (Homeomorph.refl _)
  have hv : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ v :=
    (contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id
  have hvv : Involutive v := fun p => Prod.ext (inv_inv p.1) rfl
  have hvo := Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
    (Manifold.Orientation.preservesAt_id (Manifold.Orientation.icc 0 1))
    ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
  have hO : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o (b ∘ v) :=
    fun p => by
    have h1 := ho (v p)
    rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg,
      ← Manifold.Orientation.neg_prod] at h1
    exact h1.comp (hvo p) ((b.contMDiff _).mdifferentiableAt (by simp))
      ((hv _).mdifferentiableAt (by simp))
  let b' : AnnularBand I S :=
    { toFun := b ∘ v
      isEmbedding := b.isEmbedding.comp v.isEmbedding
      contMDiff := b.contMDiff.comp hv
      bijective_mfderiv := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hO }
  have hr : range b' = range b := v.surjective.range_comp b
  refine ⟨b', hr, (Equiv.inv Circle).surjective.range_comp b.core, hO, fun f n => ?_⟩
  refine AnnularBand.eq_twist (fun p => ?_) fun x hx => b'.twist_apply_of_notMem f n (hr ▸ hx)
  have h1 := b'.twist_apply f n (v p)
  rw [show b' (v p) = b p from congrArg b (hvv p)] at h1
  rw [h1]
  refine congrArg b (Prod.ext ?_ rfl)
  change (p.1⁻¹ * f.turn p.2 ^ n)⁻¹ = p.1 * f.turn p.2 ^ (-n)
  rw [mul_inv, inv_inv, zpow_neg]

/-- **The positive Dehn twists about `c` are the twists by one turn along the bands with core `c`
that reverse the product orientation**, the orientation of a band in the plane being of this kind.
Any angle function may be taken. -/
theorem isPositiveDehnTwist_iff (f : Profile) {c : Set S} {φ : Surface.Mod o P} :
    Surface.IsPositiveDehnTwist o P c φ ↔
      ∃ (b : AnnularBand I S) (hP : Disjoint (range b) P),
        (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o) b ∧
          range b.core = c ∧ QuotientGroup.mk (b.twistDiffeo o hP f 1) = φ := by
  have key (b b' : AnnularBand I S) (hP : Disjoint (range b) P) (hP' : Disjoint (range b') P)
      (h : ∀ (f : Profile) (n : ℤ), b'.twist f n = b.twist f (-n)) :
      b'.twistClass o hP' 1 = (b.twistClass o hP 1)⁻¹ := by
    rw [← zpow_neg_one, ← twistClass_eq_zpow, ← b.mk_twistDiffeo o hP f,
      ← b'.mk_twistDiffeo o hP' f]
    exact congrArg _ (Subtype.ext (h f 1))
  constructor
  · rintro ⟨e, g, he, hs, ho, hP, rfl, hge, hgo, hφ⟩
    let b : AnnularBand I S :=
      ⟨e, he, hs, Surface.AnnulusExtension.bijective_mfderiv_of_preserves ho⟩
    have ho' : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (- -o)
        b := by
      rwa [Manifold.Orientation.neg_neg]
    obtain ⟨b', hr, hc, hb', ht⟩ := exists_reversed b (-o) ho'
    refine ⟨b', hr ▸ hP, hb', hc.trans (image_eq_range_core b).symm, ?_⟩
    rw [b'.mk_twistDiffeo, key b b' hP (hr ▸ hP) ht, ← b.mk_twistDiffeo o hP stepProfile,
      inv_eq_iff_eq_inv, ← hφ]
    refine congrArg _ (Subtype.ext ?_)
    refine (AnnularBand.eq_twist (fun p => ?_) hgo).symm
    rw [annulusTwist_stepProfile, Int.cast_one]
    exact hge p
  · rintro ⟨b, hP, ho, rfl, rfl⟩
    obtain ⟨b', hr, hc, hb', ht⟩ := exists_reversed b o ho
    have h := isDehnTwist_twistClass b' o (hr ▸ hP) hb'
    rwa [key b b' hP (hr ▸ hP) ht, hc, ← b.mk_twistDiffeo o hP f] at h

/-- Along a band that reverses the orientation, the twist by one turn is the left-handed Dehn twist
about the core. -/
theorem isPositiveDehnTwist_twistClass
    (ho : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o) b) :
    Surface.IsPositiveDehnTwist o P (range b.core) (b.twistClass o hP 1) :=
  (isPositiveDehnTwist_iff o stepProfile).2 ⟨b, hP, ho, rfl, b.mk_twistDiffeo o hP stepProfile 1⟩

/-- A band preserves the orientation of the surface or reverses it. -/
theorem preserves_or_preserves_neg :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∨
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o) b := by
  obtain ⟨p₀⟩ : Nonempty (Circle × Icc (0 : ℝ) 1) := inferInstance
  have hpre : ∀ o' : Manifold.Orientation I S,
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt o' b p₀ →
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o' b :=
    fun o' h p => h.of_isPreconnected isPreconnected_univ
      (fun x _ => (b.contMDiff x).of_le (by simp)) (fun x _ => b.bijective_mfderiv x)
      (mem_univ _) (mem_univ p)
  exact (Manifold.Orientation.preservesAt_or_neg _ o (b.bijective_mfderiv p₀)).imp (hpre o) (hpre _)

/-- **The classes of the twists along an open band of the proofs are the powers of a Dehn twist**
about its core: of the right-handed one if the band preserves the orientation, of the left-handed
one if it reverses it. -/
theorem exists_zpow_of_isAnnularBand {S : Type} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] (o : Manifold.Orientation I S) {P : Set S} {e : ℝ × ℝ → S}
    (he : Canon.IsAnnularBand I e) (hP : Disjoint (range e) P) :
    ∃ φ : Surface.Mod o P,
      ((Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o (middleBand he) ∧
          Surface.IsDehnTwist o P (Canon.Band.core e) φ ∨
        (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o)
            (middleBand he) ∧
          Surface.IsPositiveDehnTwist o P (Canon.Band.core e) φ) ∧
      ∀ n : ℤ, ∃ F : Surface.diffeoGroup o P, ⇑(F : S ≃ₜ S) = Canon.Band.twist e n ∧
        (QuotientGroup.mk F : Surface.Mod o P) = φ ^ n := by
  have hr : range (middleBand he) ⊆ range e := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    have h := Published2.Links.DehnTwist.middleBand_apply he (t / (2 * Real.pi)) p.2
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht] at h
    exact h ▸ mem_range_self _
  have hP' : Disjoint (range (middleBand he)) P := hP.mono_left hr
  rw [Published2.Links.DehnTwist.core_eq_range_core he]
  refine ⟨(middleBand he).twistClass o hP' 1, ?_, fun n =>
    ⟨(middleBand he).twistDiffeo o hP' stepProfile n,
      (Published2.Links.DehnTwist.twist_eq he n).symm,
      ((middleBand he).mk_twistDiffeo o hP' stepProfile n).trans (twistClass_eq_zpow _ o hP' n)⟩⟩
  exact (preserves_or_preserves_neg (middleBand he) o).imp
    (fun h => ⟨h, isDehnTwist_twistClass _ o hP' h⟩)
    fun h => ⟨h, isPositiveDehnTwist_twistClass _ o hP' h⟩

end Published2.Links.DehnTwistPower

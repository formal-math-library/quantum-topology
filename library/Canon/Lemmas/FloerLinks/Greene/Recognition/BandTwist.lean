/-
Twisting a loop along a band.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Port.Topology.DiscKernel
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.DoublePointCurve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Twisting a loop along a band

If a loop closed up across a band is a power of the core, some twist of the crossing makes it
null, and an injective loop is an embedded circle spanned by the disc of a null homotopy.

## Main results

* `FloerLinks.Greene.exists_twist_homotopic_refl`: the twist;
* `FloerLinks.Greene.exists_isEmbedding_of_loop`: the circle.
-/

open Set Metric Topology
open scoped Real unitInterval

noncomputable section

namespace FloerLinks.Greene

variable {X : Type} [TopologicalSpace X]

/-- The segment across a band twisted `n` times. -/
def twistSegment (Φ : C(ℝ × ℝ, X)) (hΦ : ∀ t x, Φ (t + 2 * π, x) = Φ (t, x)) (n : ℤ) :
    Path (Φ (0, -1)) (Φ (0, 1)) where
  toFun s := Φ (π * n * (2 * (s : ℝ)), 2 * (s : ℝ) - 1)
  continuous_toFun := Φ.continuous.comp (by fun_prop)
  source' := congrArg Φ (Prod.ext (by simp) (by simp))
  target' := by
    have hper : Function.Periodic (fun t => Φ (t, (1 : ℝ))) (2 * π) := fun t => hΦ t 1
    show Φ _ = Φ _
    exact (congrArg Φ (Prod.ext (y := ((n : ℝ) * (2 * π), (1 : ℝ))) (by simp; ring)
      (by norm_num))).trans (by simpa using hper.int_mul n 0)

/-- **A twist makes the loop null.** -/
theorem exists_twist_homotopic_refl (Φ : C(ℝ × ℝ, X))
    (hΦ : ∀ t x, Φ (t + 2 * π, x) = Φ (t, x)) (γ : Path (Φ (0, 1)) (Φ (0, -1)))
    (κ : Path (Φ (0, 0)) (Φ (0, 0))) (hκ : ∀ s : I, κ s = Φ (2 * π * s, 0))
    (hpow : ∀ (a : Path (Φ (0, -1)) (Φ (0, 0))) (b : Path (Φ (0, 0)) (Φ (0, 1))),
      (∀ s : I, a s = Φ (0, (s : ℝ) - 1)) → (∀ s : I, b s = Φ (0, (s : ℝ))) →
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (b.trans (γ.trans a))) ∈
        Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk κ))) :
    ∃ n : ℤ, ((twistSegment Φ hΦ n).trans γ).Homotopic (Path.refl _) := by
  have hper : ∀ (n : ℤ) x, Φ ((n : ℝ) * (2 * π), x) = Φ (0, x) := fun n x => by
    have hp : Function.Periodic (fun t => Φ (t, x)) (2 * π) := fun t => hΦ t x
    simpa using hp.int_mul n 0
  let a : Path (Φ (0, -1)) (Φ (0, 0)) :=
    { toFun := fun s => Φ (0, (s : ℝ) - 1)
      continuous_toFun := Φ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  let b : Path (Φ (0, 0)) (Φ (0, 1)) :=
    { toFun := fun s => Φ (0, (s : ℝ))
      continuous_toFun := Φ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  obtain ⟨m, hm⟩ := hpow a b (fun _ => rfl) fun _ => rfl
  refine ⟨-m, ?_⟩
  set n : ℤ := -m
  let kn : Path (Φ (0, 0)) (Φ (0, 0)) :=
    { toFun := fun s => Φ ((n : ℝ) * (2 * π) * s, 0)
      continuous_toFun := Φ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simpa using hper n 0 }
  -- the twisted segment goes round the core
  have hseg : Path.Homotopic (twistSegment Φ hΦ n) (a.trans (kn.trans b)) := by
    let pR : Path ((0 : ℝ), (-1 : ℝ)) ((n : ℝ) * (2 * π), 1) :=
      { toFun := fun s => (π * n * (2 * (s : ℝ)), 2 * (s : ℝ) - 1)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by
          simp only [Set.Icc.coe_one]
          exact Prod.ext (by ring) (by norm_num) }
    let aR : Path ((0 : ℝ), (-1 : ℝ)) (0, 0) :=
      { toFun := fun s => (0, (s : ℝ) - 1)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    let kR : Path ((0 : ℝ), (0 : ℝ)) ((n : ℝ) * (2 * π), 0) :=
      { toFun := fun s => ((n : ℝ) * (2 * π) * s, 0)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    let bR : Path ((n : ℝ) * (2 * π), (0 : ℝ)) ((n : ℝ) * (2 * π), 1) :=
      { toFun := fun s => ((n : ℝ) * (2 * π), (s : ℝ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hF := congrArg (fun Q => Path.Homotopic.Quotient.cast Q rfl (hper n 1).symm)
      (Path.Homotopic.Quotient.eq.2
        ((SimplyConnectedSpace.paths_homotopic pR (aR.trans (kR.trans bR))).map Φ))
    have e1 : ∀ s, (twistSegment Φ hΦ n) s = (pR.map Φ.continuous) s := fun s => rfl
    have e2 : ∀ s, (a.trans (kn.trans b)) s = ((aR.trans (kR.trans bR)).map Φ.continuous) s := by
      intro s
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> first | rfl | exact (hper n _).symm
    simp only [← Path.Homotopic.Quotient.mk_cast] at hF
    rw [show ((pR.map Φ.continuous).cast rfl (hper n 1).symm) = twistSegment Φ hΦ n from
        Path.ext (funext fun s => (e1 s).symm),
      show (((aR.trans (kR.trans bR)).map Φ.continuous).cast rfl (hper n 1).symm) =
        a.trans (kn.trans b) from Path.ext (funext fun s => (e2 s).symm)] at hF
    exact Path.Homotopic.Quotient.exact hF
  -- the power of the core
  have hkn : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk kn) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk κ) ^ n := by
    have hp : Function.Periodic (fun t => Φ (t, (0 : ℝ))) (2 * π) := fun t => hΦ t 0
    let K : C(Circle, X) := ⟨Manifold.circleDescent fun t => Φ (t, 0), by
      refine (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2 ?_
      rw [show Manifold.circleDescent (fun t => Φ (t, (0 : ℝ))) ∘ Circle.exp =
        fun t => Φ (t, 0) from
        funext (Manifold.circleDescent_exp hp)]
      exact Φ.continuous.comp (by fun_prop)⟩
    have hK : ∀ t, K (Circle.exp t) = Φ (t, 0) := Manifold.circleDescent_exp hp
    have h0 : K (Circle.exp 0) = Φ (0, 0) := hK 0
    have hl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 n)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) ^ n := by
      refine (Circle.fundamentalGroupEquiv (Circle.exp 0)).injective ?_
      rw [map_zpow, Circle.fundamentalGroupEquiv_loop, Circle.fundamentalGroupEquiv_loop]
      simp [← ofAdd_zsmul]
    have e : ∀ (j : ℤ) (P : Path (Φ (0, 0)) (Φ (0, 0))),
        (∀ s : I, P s = Φ ((j : ℝ) * (2 * π) * s, 0)) →
        FundamentalGroup.mapOfEq K h0
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 j))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P) := fun j P hP => by
      rw [FundamentalGroup.mapOfEq_apply]
      refine congrArg (fun Q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Q))
        (Path.ext (funext fun s => ?_) :
          ((Circle.loop 0 j).map K.continuous).cast h0.symm h0.symm = P)
      show K (Circle.exp (0 + j * s * (2 * π))) = P s
      rw [hK, hP]
      exact congrArg Φ (Prod.ext (by ring) rfl)
    rw [← e n kn (fun _ => rfl), ← e 1 κ (fun s => by rw [hκ]; simp), hl, map_zpow]
  -- the loop
  have hloop : Path.Homotopic.Quotient.mk (kn.trans (b.trans (γ.trans a))) =
      Path.Homotopic.Quotient.refl _ := by
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (b.trans (γ.trans a))) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk kn) = 1
    rw [hkn, ← hm, ← zpow_add]
    simp [n]
  refine Path.Homotopic.Quotient.exact ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hseg,
    Path.Homotopic.Quotient.mk_refl]
  simp only [Path.Homotopic.Quotient.mk_trans] at hloop ⊢
  set A := Path.Homotopic.Quotient.mk a
  set N := Path.Homotopic.Quotient.mk kn
  set B := Path.Homotopic.Quotient.mk b
  set C' := Path.Homotopic.Quotient.mk γ
  calc (A.trans (N.trans B)).trans C'
      = ((A.trans (N.trans B)).trans C').trans (A.trans A.symm) := by simp
    _ = (A.trans (N.trans (B.trans (C'.trans A)))).trans A.symm := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by rw [hloop]; simp

/-- **An injective loop is an embedded circle, spanned by the disc of a null homotopy.** -/
theorem exists_isEmbedding_of_loop [T2Space X] {Y : Type} [TopologicalSpace Y] (ι : C(X, Y))
    {x : X} (p : Path x x)
    (hinj : ∀ s t, p s = p t → s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)))
    (hnull : (p.map ι.continuous).Homotopic (Path.refl _)) :
    ∃ (e : Circle → X) (f : C(closedBall (0 : ℂ) 1, Y)), IsEmbedding e ∧ range e = range p ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → f z = ι (e u) := by
  let g : ℝ → X := fun t => p.extend (Int.fract (t / (2 * π)))
  have hgp : Function.Periodic g (2 * π) := fun t => by
    simp only [g]
    rw [add_div, div_self (by positivity), Int.fract_add_one]
  have hgc : Continuous g :=
    (p.continuous_extend.continuousOn.comp_fract'' (by simp)).comp (by fun_prop)
  let e : Circle → X := Manifold.circleDescent g
  have hec : Continuous e := by
    refine (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2 ?_
    rw [show e ∘ Circle.exp = g from funext (Manifold.circleDescent_exp hgp)]
    exact hgc
  have hI : ∀ t : ℝ, Int.fract (t / (2 * π)) ∈ I := fun t =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hg : ∀ t, g t = p ⟨_, hI t⟩ := fun t => Path.extend_apply p (hI t)
  have hei : Function.Injective e := by
    refine (Manifold.injective_circleDescent_iff hgp).2 fun s t h => ?_
    rw [hg, hg] at h
    have hfr : Int.fract (s / (2 * π)) = Int.fract (t / (2 * π)) := by
      rcases hinj _ _ h with h' | ⟨h1, h2⟩
      · exact congrArg Subtype.val h'
      · have h0 : ∀ r : ℝ, ((⟨_, hI r⟩ : I) = 0 ∨ (⟨_, hI r⟩ : I) = 1) →
            Int.fract (r / (2 * π)) = 0 := fun r hr => hr.elim (fun e => congrArg Subtype.val e)
          fun e => absurd (congrArg Subtype.val e) (Int.fract_lt_one _).ne
        rw [h0 s h1, h0 t h2]
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 hfr
    refine ⟨m, ?_⟩
    field_simp at hm
    linarith
  obtain ⟨F, hF⟩ := Port.exists_disc_of_homotopic_refl hnull
  let f : C(closedBall (0 : ℂ) 1, Y) :=
    ⟨fun z => F ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), mem_closedBall_zero_iff.2 (by
        rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  refine ⟨e, f, (hec.isClosedEmbedding hei).isEmbedding, ?_, fun z u hzu => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, (hg _).symm⟩
    · rintro _ ⟨s, rfl⟩
      refine ⟨Circle.exp (2 * π * s), ?_⟩
      rw [show e (Circle.exp (2 * π * s)) = g (2 * π * s) from Manifold.circleDescent_exp hgp _]
      simp only [g, mul_div_cancel_left₀ _ (show (2 * π : ℝ) ≠ 0 by positivity)]
      rcases s.2.2.eq_or_lt with h | h
      · obtain rfl : s = 1 := Subtype.ext h
        simp
      · rw [Int.fract_eq_self.2 ⟨s.2.1, h⟩, Path.extend_apply p s.2]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [show e (Circle.exp t) = g t from Manifold.circleDescent_exp hgp _, hg]
    show F _ = _
    refine Eq.trans (congrArg F (Subtype.ext ?_)) (hF ⟨_, hI t⟩)
    show Complex.orthonormalBasisOneI.repr (z : ℂ) = Port.turnPolar (Int.fract (t / (2 * π)), 1)
    rw [hzu, Circle.coe_exp, Port.turnPolar, Complex.ofReal_one, one_mul,
      show (2 * π * Int.fract (t / (2 * π)) : ℝ) = t - (⌊t / (2 * π)⌋ : ℝ) * (2 * π) by
        rw [Int.fract]; field_simp]
    refine congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨⌊t / (2 * π)⌋, ?_⟩)
    push_cast
    ring

end FloerLinks.Greene

end

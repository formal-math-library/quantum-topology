import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryCoreTube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MeridianDescent.PushedKnot
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.SlopeFillings.Coefficients
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.SlopeFillings.Order
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryMapSnoc

/-!
# Seifert maps

A tube with a Seifert map carries the orders of its surgeries: coefficient `a` gives `|a|` times
the order of the manifold.  Such a tube is found about a component left out of a surgery on a
link of the 3-sphere as soon as the rows of the others of the relation matrix kill integers with
one on that component, with coefficients shifted by the remaining entry; about the core of a
surgery of coefficient `±1` on one, the surgery back having the opposite coefficient; and about
the same knot with the orientation reversed.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MeridianDescent.firstHomologyOrder_of_isSeifertMap`
* `FurtherProofs.DInvariant.FloerTheory.MeridianDescent.exists_isSeifertMap`
* `FurtherProofs.DInvariant.FloerTheory.MeridianDescent.exists_isSeifertMap_dual`
* `FurtherProofs.DInvariant.FloerTheory.MeridianDescent.exists_isSeifertMap_conj`
-/

open scoped Manifold ContDiff Real

open Set Metric FundamentalGroup Manifold3 FurtherProofs.DInvariant.Manifold3 unitInterval

open FurtherProofs.DInvariant.FloerTheory.InfinityLarge

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MeridianDescent

open FurtherProofs.DInvariant

section Knot

variable {Y : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) Y.carrier 1}
  {T : Knot.Tube K} {u : C(↥K.complement, Circle)}

/-- **Orders of the surgeries on a Seifert framed tube.** -/
theorem firstHomologyOrder_of_isSeifertMap (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (ho : T.PreservesOrientation Y.orientation) (hu : IsSeifertMap T u) {a : ℤ}
    {N : BordismB.ClosedOrientedManifold 3}
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation) :
    firstHomologyOrder N.carrier = a.natAbs * firstHomologyOrder Y.carrier ∧
      (a ≠ 0 → IsRationalHomologySphere (𝓡 3) N.carrier) := by
  have := hY.2.2.2.2.1
  have : PathConnectedSpace Y.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) _
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  obtain ⟨d, hd1, hd⟩ := SlopeFillings.exists_slopeOrder hY ho
  obtain ⟨N₀, hN₀⟩ := exists_closed_isOrientedDehnSurgery Y T ho (p := fun _ => 0)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  have := hN₀.pathConnectedSpace
  -- the degree vanishes on the parallel and not on the meridian
  let w : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (u (T.basePoint 0))).toMonoidHom.comp
      (FundamentalGroup.map u (T.basePoint 0))
  have hw : ∀ p q : ℤ, w (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))) =
      Multiplicative.ofAdd p := fun p q => by
    obtain ⟨ℓ, hℓ⟩ := exists_circleMap (T.torusLoop 0 p q)
    have h := (Circle.representsLoop_iff _ _).1 ((representsLoop_fromPath _ ℓ hℓ).map u)
    refine h.trans (congrArg Multiplicative.ofAdd ?_)
    refine hu ℓ (fun s => q * s) (fun s => p * s) p q (by fun_prop) (by fun_prop)
      (fun s => by ring) (fun s => by ring) fun s => ?_
    obtain ⟨t, ht⟩ := exists_unitInterval_exp_eq (Circle.exp s)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ht
    rw [← ht, hℓ, T.coe_torusLoop]
    have hq : T 0 ((q : ℝ) * (2 * π * t), Complex.exp ((p : ℂ) * (2 * π * t) * Complex.I)) =
        T 0 (q * s + (q * k : ℤ) * (2 * π),
          Complex.exp (((p * s : ℝ) : ℂ) * Complex.I + (p * k : ℤ) * (2 * π * Complex.I))) := by
      have hc : (2 * (π : ℂ) * ((t : ℝ) : ℂ)) = (s : ℂ) + k * (2 * π) := by exact_mod_cast hk
      refine congrArg (T 0) (Prod.ext ?_ (congrArg Complex.exp ?_))
      · show (q : ℝ) * (2 * π * t) = _
        rw [hk]
        push_cast
        ring
      · rw [hc]
        push_cast
        ring
    refine hq.trans ?_
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Circle.coe_exp]
    exact (show Function.Periodic (fun v => T 0 (v, Complex.exp (((p * s : ℝ) : ℂ) * Complex.I)))
      (2 * π) from fun v => T.periodic 0 v _).int_mul (q * k) (q * s)
  let W : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) →+ ℤ :=
    (Abelianization.lift w).toAdditiveLeft
  have hWl : ∀ p q : ℤ, W (Additive.ofMul (Abelianization.of
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))))) = p := fun p q => by
    show Multiplicative.toAdd (Abelianization.lift w (Abelianization.of _)) = p
    rw [Abelianization.lift_apply_of, hw, toAdd_ofAdd]
  have h0 : (d (0, 1)).natAbs = 0 := by
    rw [← (hd 0 1 N₀ hN₀).1,
      hN₀.firstHomologyOrder_eq_index (T.torusLoop 0 0 1) fun t => T.coe_torusLoop 0 0 1 t,
      ← Nat.zero_dvd]
    suffices hker : W.ker.index = 0 by
      have := AddSubgroup.index_dvd_of_le
        (AddSubgroup.zmultiples_le.2 (AddMonoidHom.mem_ker.2 (hWl 0 1)))
      rwa [hker] at this
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 fun k => ⟨_, hWl k 0⟩,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_zero]
    exact Or.inr inferInstance
  have hlin : d (a, 1) = a * d (1, 0) + d (0, 1) := by
    rw [show ((a, 1) : ℤ × ℤ) = a • ((1, 0) : ℤ × ℤ) + (0, 1) by simp, map_add, map_zsmul,
      smul_eq_mul]
  rw [Int.natAbs_eq_zero] at h0
  rw [h0, add_zero] at hlin
  obtain ⟨hord, hq⟩ := hd a 1 N hN
  refine ⟨by rw [hord, hlin, Int.natAbs_mul, hd1], fun ha => hq ?_⟩
  rw [hlin, mul_ne_zero_iff, ← Int.natAbs_ne_zero (a := d (1, 0)), hd1]
  have := hY.2.2.2.2.2
  exact ⟨ha, Nat.card_pos.ne'⟩

/-- **The dual knot.**  The core of a surgery of coefficient `±1` on a Seifert framed tube has a
Seifert framed tube along which the surgery with the opposite coefficient gives the manifold
back. -/
theorem exists_isSeifertMap_dual (hu : IsSeifertMap T u) {e : ℤ} (he : e = 1 ∨ e = -1)
    {W : BordismB.ClosedOrientedManifold 3}
    (hW : IsOrientedDehnSurgery Y.orientation T (fun _ => e) (fun _ => 1) W.orientation) :
    ∃ (K' : Knot.Link (𝓡 3) W.carrier 1) (U : Knot.Tube K') (v : C(↥K'.complement, Circle)),
      U.PreservesOrientation W.orientation ∧ IsSeifertMap U v ∧
      IsOrientedDehnSurgery W.orientation U (fun _ => -e) (fun _ => 1) Y.orientation := by
  obtain ⟨K', U, r, s, Φ, hdet, hU, hglue, hiff⟩ := hW.exists_coreTube
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> rfl
  have hrs : r 0 = e * s 0 - 1 := by linear_combination -hdet 0
  refine ⟨K', U.twist fun _ => -(e * r 0),
    ⟨fun z => u (Φ.symm z) ^ e, (continuous_zpow e).comp (u.continuous.comp Φ.symm.continuous)⟩,
    fun i => Knot.Tube.twist_preserves _ (hU i), fun γ A B p q hA hB hAp hBp hγ => ?_, ?_⟩
  · let θ : ℝ → ℝ := fun x => B x + (-(e * r 0) : ℤ) * A x
    let ξ : C(Circle, K.complement) :=
      (⟨Φ.symm, Φ.symm.continuous⟩ : C(↥K'.complement, ↥K.complement)).comp γ
    have hξ : ∀ x, (ξ (Circle.exp x) : Y.carrier) =
        T 0 (θ x + s 0 * A x, (Circle.exp (e * θ x + r 0 * A x) : ℂ)) := by
      intro x
      let y : K.complement := ⟨T 0 (θ x + s 0 * A x, (Circle.exp (e * θ x + r 0 * A x) : ℂ)),
        T.mem_complement 0 _ (Circle.coe_ne_zero _)⟩
      have hy : Φ y = γ (Circle.exp x) := by
        apply Subtype.ext
        rw [hγ, Circle.coe_exp (B x),
          show Complex.exp ((B x : ℂ) * Complex.I) =
            Complex.exp (((0 : ℝ) : ℂ) + (B x : ℂ) * Complex.I) by simp,
          Knot.Tube.twist_apply_exp]
        refine hglue 0 y (A x) 0 (θ x) ?_
        simp only [y, Circle.coe_exp, Int.cast_one, one_mul, Complex.ofReal_zero, zero_add]
      show (Φ.symm (γ (Circle.exp x)) : Y.carrier) = _
      rw [← hy, Φ.symm_apply_apply]
    have hdeg := hu ξ (fun x => θ x + s 0 * A x) (fun x => e * θ x + r 0 * A x)
      (e * (p - e * r 0 * q) + r 0 * q) (p - e * r 0 * q + s 0 * q) (by fun_prop) (by fun_prop)
      (fun x => by simp only [θ, hAp, hBp]; push_cast; ring)
      (fun x => by simp only [θ, hAp, hBp]; push_cast; ring) hξ
    calc Circle.degree _ = Circle.degree ⟨fun z => u (ξ z) ^ e * u (ξ z) ^ (0 : ℤ),
          ((continuous_zpow e).comp (u.comp ξ).continuous).mul
            ((continuous_zpow 0).comp (u.comp ξ).continuous)⟩ := by
          congr 1
          ext z
          simp [ξ]
      _ = e * (e * (p - e * r 0 * q) + r 0 * q) + 0 * (e * (p - e * r 0 * q) + r 0 * q) := by
          rw [← hdeg]
          exact Circle.degree_zpow_mul_zpow (u.comp ξ) (u.comp ξ) e 0
      _ = p := by linear_combination (p - e * r 0 * q) * hee
  · rw [FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff, hiff]
    refine SlopeFillings.isOrientedDehnSurgery_of_neg
      (isOrientedDehnSurgery_one_zero Y.orientation T hW.2.1) (fun i => ?_) fun i => ?_
    · obtain rfl := Subsingleton.elim i 0
      linear_combination -(1 + r 0) * hee
    · obtain rfl := Subsingleton.elim i 0
      rw [hrs]
      linear_combination -(s 0) * hee

/-- **The reversed knot.**  The conjugate tube has the inverse map as a Seifert map. -/
theorem exists_isSeifertMap_conj (hu : IsSeifertMap T u) :
    ∃ v : C(↥K.complement, Circle), IsSeifertMap T.conj v := by
  refine ⟨⟨fun z => u z ^ (-1 : ℤ), (continuous_zpow _).comp u.continuous⟩,
    fun γ A B p q hA hB hAp hBp hγ => ?_⟩
  have hdeg := hu γ A (fun x => -B x) (-p) q hA hB.neg hAp
    (fun x => by rw [hBp]; push_cast; ring) fun x => by
      rw [hγ, Knot.Tube.conj_apply, Circle.exp_neg, Circle.coe_inv_eq_conj]
  calc Circle.degree _ = Circle.degree ⟨fun z => u (γ z) ^ (-1 : ℤ) * u (γ z) ^ (0 : ℤ),
        ((continuous_zpow _).comp (u.comp γ).continuous).mul
          ((continuous_zpow 0).comp (u.comp γ).continuous)⟩ := by
        congr 1
        ext z
        simp
    _ = -1 * -p + 0 * -p := by
        rw [← hdeg]
        exact Circle.degree_zpow_mul_zpow (u.comp γ) (u.comp γ) (-1) 0
    _ = p := by ring

end Knot

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
  {T : Knot.Tube L} {f : Fin n → ℤ} {M : BordismB.ClosedOrientedManifold 3}

/-- **A Seifert framed tube about a component left out of a surgery.** -/
theorem exists_isSeifertMap (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.sublink Fin.castSuccEmb) f
      (fun _ => 1) M.orientation) (x : Fin n → ℤ) {c : ℤ}
    (hx : (surgeryRelationMatrix T (Fin.snoc f 0) fun _ => 1).mulVec (Fin.snoc x 1) =
      Pi.single (Fin.last n) c) :
    ∃ (K : Knot.Link (𝓡 3) M.carrier 1) (U : Knot.Tube K) (u : C(↥K.complement, Circle)),
      U.PreservesOrientation M.orientation ∧ IsSeifertMap U u ∧
      ∀ (a : ℤ) (N : BordismB.ClosedOrientedManifold 3),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (Fin.snoc f a) (fun _ => 1)
          N.orientation →
        ∃ W : BordismB.ClosedOrientedManifold 3,
          IsOrientedDehnSurgery M.orientation U (fun _ => a + c) (fun _ => 1) W.orientation ∧
          ∃ φ : W.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, W.orientation.Preserves N.orientation φ := by
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hM
  obtain ⟨K, U, hU, hUg⟩ := hg.exists_pushedTube (T := T) (b := Fin.last n) hT
    Fin.castSucc_ne_last
  obtain ⟨u, hu⟩ := exists_circleMap_pushedKnot hg hT hU hUg x hx
  refine ⟨K, U.twist fun _ => -c, u, fun i => Knot.Tube.twist_preserves _ (hU i),
    fun γ A B p q hA hB hAp hBp hγ => ?_, fun a N hN => ?_⟩
  · rw [hu γ A (fun s => B s + (-c : ℤ) * A s) (p - c * q) q hA (by fun_prop) hAp
      (fun s => by simp only [hAp, hBp]; push_cast; ring) fun s => ?_]
    · ring
    rw [hγ, Circle.coe_exp, Circle.coe_exp,
      show Complex.exp ((B s : ℂ) * Complex.I) =
        Complex.exp (((0 : ℝ) : ℂ) + (B s : ℂ) * Complex.I) by simp, Knot.Tube.twist_apply_exp]
    simp
  · obtain ⟨W, hW⟩ := exists_closed_isOrientedDehnSurgery M U hU (p := fun _ => a)
      (q := fun _ => 1) fun _ => isCoprime_one_right
    obtain ⟨g₂, hg₂⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hW
    have h₁ := (hg.snoc (T := T) hT (fun _ _ => rfl) (hUg 0) hg₂).isOrientedDehnSurgery
    have hq : (Fin.snoc (fun _ => 1) 1 : Fin (n + 1) → ℤ) = fun _ => 1 := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    rw [hq] at h₁
    refine ⟨W, ?_, h₁.exists_diffeomorph hN⟩
    rw [FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff]
    simpa using hW

end FurtherProofs.DInvariant.FloerTheory.MeridianDescent

/-
The group of a cable curve: the group of the companion with a root of the slope adjoined.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FundamentalGroup.VanKampenAmalgam
import Canon.Lemmas.Knot.Cable.GroupPieces
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# The group of a curve on the boundary torus of a tube

For a tube `T` of a knot `K` of the 3-sphere with meridian `μ` and parallel `λ`, and the curve
`C` of type `(p, q)` on its boundary torus, `q > 0`, the group of `C` is the group of `K` with a
`q`-th root of `μ ^ p λ ^ q` adjoined.  The homomorphism from the group of `K` is induced by the
radial push `Knot.Tube.IsTorusCurve.outerPush`.

* `Knot.Tube.IsTorusCurve.exists_pushout`: the universal property.
* `Knot.Tube.IsTorusCurve.exists_path_forall_shell`: loops outside the solid torus of the tube
  and near it are images of `μ ^ i λ ^ k`, with `k` the winding of the circle coordinate.
* `Knot.Tube.IsTorusCurve.exists_transport_shell_eq`: the same, for a loop with a given lift.
* `Knot.Tube.IsZeroFramed.exists_monoidHom_meridianClass`: the abelianisation of the group of
  `K`, with the values on `μ` and `λ`.
-/

open Set Metric unitInterval FundamentalGroup
open scoped Manifold

namespace Knot.Tube

open CableModel

variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {p q : ℤ}

/-- The shrinking map onto the doubled solid torus carries the boundary torus of a tube radially
to radius `2`. -/
theorem shrink_scale_two_torus (T : Tube K) (t : ℝ) (w : Circle) :
    (T.scale 2 two_ne_zero).shrink 1 (T 0 (t, (w : ℂ))) = T 0 (t, 2 * (w : ℂ)) := by
  have h1 : T 0 (t, (w : ℂ)) = (T.scale 2 two_ne_zero) 0 (t, (w : ℂ) / 2) := by
    rw [scale_apply]
    congr 2
    push_cast
    ring
  rw [h1, shrink_apply, scale_apply]
  congr 2
  simp only [radial]
  rw [show ‖(w : ℂ) / 2‖ = 1 / 2 by simp [Circle.norm_coe], max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
    Complex.real_smul]
  push_cast
  ring

namespace IsTorusCurve

/-- Moving into the outer piece and then changing the base point is, followed by the inclusion
into the complement of the curve, the push followed by the change of base point. -/
theorem map_val_toCableOuter (h : T.IsTorusCurve p q C) {b : K.complement}
    {a : ↥(cableOuter T p q C)} (δ : Path (h.toCableOuter b) a)
    (g : FundamentalGroup K.complement b) :
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a
        (fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map h.toCableOuter b g)) =
      fundamentalGroupMulEquivOfPath (X := C.complement) (x₀ := h.outerPush b)
        (δ.map continuous_subtype_val) (FundamentalGroup.map h.outerPush b g) := by
  refine (map_fundamentalGroupMulEquivOfPath ⟨Subtype.val, continuous_subtype_val⟩ δ _).trans ?_
  refine congrArg (fundamentalGroupMulEquivOfPath (X := C.complement) (x₀ := h.outerPush b)
    (δ.map continuous_subtype_val)) ?_
  induction g using Quotient.inductionOn with
  | _ γ => rfl

/-- **The group of a cable curve.**  For the curve `C` of type `(p, q)`, `q > 0`, on the boundary
torus of a tube with meridian `μ` and parallel `λ`, the group of `C` has an element `c` whose
`q`-th power is the image of `μ ^ p λ ^ q`, and a homomorphism on it is the same as a
homomorphism `f` on the group of the knot with a `q`-th root of `f (μ ^ p λ ^ q)`. -/
theorem exists_pushout (h : T.IsTorusCurve p q C) (hq : 0 < q) :
    ∃ c : FundamentalGroup C.complement (h.outerPush (T.basePoint 0)),
      FundamentalGroup.map h.outerPush (T.basePoint 0)
          (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q) = c ^ q ∧
      (∀ (H : Type) [Group H] (f : FundamentalGroup K.complement (T.basePoint 0) →* H) (x : H),
        f (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q) = x ^ q →
        ∃ g : FundamentalGroup C.complement (h.outerPush (T.basePoint 0)) →* H,
          g.comp (FundamentalGroup.map h.outerPush (T.basePoint 0)) = f ∧ g c = x) ∧
      ∀ (H : Type) [Group H]
        (g g' : FundamentalGroup C.complement (h.outerPush (T.basePoint 0)) →* H),
        g.comp (FundamentalGroup.map h.outerPush (T.basePoint 0)) =
            g'.comp (FundamentalGroup.map h.outerPush (T.basePoint 0)) →
          g c = g' c → g = g' := by
  obtain ⟨u, v, huv⟩ : IsCoprime p q := by
    by_contra hc
    exact T.not_torus_of_not_isCoprime 0 1 hc C fun t => by rw [h t, one_mul]
  -- the models of the common part and of the inner piece
  let eOff : ContinuousMap.HomotopyEquiv Circle ↥(cableOuter T p q C ∩ cableInner T p q C) :=
    (offHomotopyEquiv p hq u v huv).symm.trans h.offHomeomorph.toHomotopyEquiv
  let eIn : ContinuousMap.HomotopyEquiv ↥(cableInner T p q C) Circle :=
    h.innerHomeomorph.symm.toHomotopyEquiv.trans (innerHomotopyEquiv p q)
  have hcoe : ∀ s : Circle, ((eOff.toFun s).1 : C.complement).1 =
      T.solidMap (point p q 2 (1 / 2) s) := fun s => rfl
  have hmap : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (g : FundamentalGroup X x),
      mulEquivOfHomotopyEquiv e x g = FundamentalGroup.map e.toFun x g := by
    intro X Y _ _ e x g
    induction g using Quotient.inductionOn with
    | _ γ => rfl
  have hpA : IsPathConnected (cableOuter T p q C) :=
    isPathConnected_iff_pathConnectedSpace.2 (by
      have := Link.pathConnectedSpace_complement_knot K
      exact (h.outerHomotopyEquiv hq).symm.pathConnectedSpace)
  have hpB : IsPathConnected (cableInner T p q C) :=
    isPathConnected_iff_pathConnectedSpace.2 eIn.pathConnectedSpace
  have hpAB : IsPathConnected (cableOuter T p q C ∩ cableInner T p q C) :=
    isPathConnected_iff_pathConnectedSpace.2 eOff.symm.pathConnectedSpace
  -- the base point and the generator of the common part
  let z₀ : Circle := Circle.exp 0
  let x₀ : C.complement := (eOff.toFun z₀).1
  have hx₀A : x₀ ∈ cableOuter T p q C := (eOff.toFun z₀).2.1
  have hx₀B : x₀ ∈ cableInner T p q C := (eOff.toFun z₀).2.2
  let ℓ : FundamentalGroup Circle z₀ := fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))
  let w : FundamentalGroup ↥(cableOuter T p q C ∩ cableInner T p q C)
      ⟨x₀, mem_inter hx₀A hx₀B⟩ := FundamentalGroup.map eOff.toFun z₀ ℓ
  have hw : ∀ c : FundamentalGroup ↥(cableOuter T p q C ∩ cableInner T p q C)
      ⟨x₀, mem_inter hx₀A hx₀B⟩, ∃ k : ℤ, c = w ^ k := by
    intro c
    obtain ⟨a, ha⟩ := (mulEquivOfHomotopyEquiv eOff z₀).surjective c
    refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv z₀ a), ?_⟩
    have ha' : a = ℓ ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv z₀ a) := by
      apply (Circle.fundamentalGroupEquiv z₀).injective
      rw [map_zpow, Circle.fundamentalGroupEquiv_loop, ← ofAdd_zsmul, smul_eq_mul, mul_one,
        ofAdd_toAdd]
    exact (ha.symm.trans (hmap eOff z₀ a)).trans
      ((congrArg (FundamentalGroup.map eOff.toFun z₀) ha').trans (map_zpow _ ℓ _))
  let eV : FundamentalGroup ↥(cableInner T p q C) ⟨x₀, hx₀B⟩ ≃* Multiplicative ℤ :=
    (mulEquivOfHomotopyEquiv eIn ⟨x₀, hx₀B⟩).trans (Circle.fundamentalGroupEquiv _)
  have hwV : eV (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ w) =
      Multiplicative.ofAdd q := by
    refine (congrArg (Circle.fundamentalGroupEquiv _) (hmap eIn _ _)).trans ?_
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff
      ((((Circle.loop 0 1).map eOff.toFun.continuous).map
        (ContinuousMap.inclusion (inter_subset_right (s := cableOuter T p q C))).continuous).map
          eIn.toFun.continuous)
      ⟨fun s : I => (q : ℝ) * (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi)), by fun_prop⟩
      (fun s => ?_) q).2 ?_
    · show Circle.exp ((q : ℝ) * (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi))) =
        (h.innerHomeomorph.symm (ContinuousMap.inclusion inter_subset_right
          (eOff.toFun (Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi)))))).1.1
      have hpt : h.innerHomeomorph.symm (ContinuousMap.inclusion inter_subset_right
          (eOff.toFun (Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi))))) =
          ⟨point p q 2 (1 / 2) (Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi))),
            offFins_subset_inner
              (point_mem_offFins hq two_pos (by norm_num) one_half_pos one_half_lt_one _)⟩ := by
        apply h.innerHomeomorph.injective
        rw [Homeomorph.apply_symm_apply]
        exact Subtype.ext (Subtype.ext (hcoe _))
      rw [hpt]
      show _ = Circle.exp _ ^ q
      rw [← Circle.exp_zsmul, zsmul_eq_mul]
    · show (q : ℝ) * (0 + ((1 : ℤ) : ℝ) * ((1 : I) : ℝ) * (2 * Real.pi)) =
        (q : ℝ) * (0 + ((1 : ℤ) : ℝ) * ((0 : I) : ℝ) * (2 * Real.pi)) + q * (2 * Real.pi)
      rw [Icc.coe_one, Icc.coe_zero]
      push_cast
      ring
  obtain ⟨c₀, hc₀, hex, huniq⟩ := exists_root_of_isOpen_union (T.isOpen_cableOuter p hq C)
    (T.isOpen_cableInner p hq C) h.cableOuter_union_cableInner hpA hpB hpAB hx₀A hx₀B eV w hw q hwV
  -- loops on the torus of radius `2`, and their track to the common part
  have hK : ∀ a : I × I, ∃ hC : T.solidMap
      (point p q 2 ((a.1 : ℝ) / 2) (Circle.exp (2 * Real.pi * a.2))) ∈ C.complement,
      (⟨_, hC⟩ : C.complement) ∈ cableOuter T p q C := by
    intro a
    have key : ∀ m : Circle × ℂ, ‖m.2‖ ≤ 1 →
        T.solidMap m ≠ T.solidMap (point p q 2 ((a.1 : ℝ) / 2)
          (Circle.exp (2 * Real.pi * a.2))) := by
      intro m hn hm
      rw [T.solidMap_injective hm, norm_snd_point zero_le_two] at hn
      norm_num at hn
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨m, hn, -, hm⟩ := h.mem_carrier_iff.1 hx
      exact key m hn.le hm
    · rintro ⟨m, ⟨hn, -⟩, hm⟩
      exact key m hn hm
  let F : C(I × I, ↥(cableOuter T p q C)) :=
    ⟨fun a => ⟨⟨_, (hK a).1⟩, (hK a).2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk
        (T.isOpenEmbedding_solidMap.continuous.comp ?_) _) _
      unfold point
      have hs : Continuous fun a : I × I => Circle.exp (2 * Real.pi * (a.2 : ℝ)) := by fun_prop
      exact (hs.zpow q).prodMk (Continuous.mul continuous_const (continuous_subtype_val.comp
        ((Circle.exp.continuous.comp (by fun_prop)).mul (hs.zpow p))))⟩
  have hper : ∀ r, F (r, 0) = F (r, 1) := by
    intro r
    apply Subtype.ext
    apply Subtype.ext
    show T.solidMap (point p q 2 ((r : ℝ) / 2) (Circle.exp (2 * Real.pi * ((0 : I) : ℝ)))) =
      T.solidMap (point p q 2 ((r : ℝ) / 2) (Circle.exp (2 * Real.pi * ((1 : I) : ℝ))))
    rw [Icc.coe_zero, Icc.coe_one, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]
  have hF0 : ∀ s : I, h.toCableOuter (T.torusLoop 0 p q s) = F (0, s) := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    show (T.scale 2 two_ne_zero).shrink 1 (T 0 (q * (2 * Real.pi * s),
        Complex.exp (p * (2 * Real.pi * s) * Complex.I))) =
      T.solidMap (point p q 2 (((0 : I) : ℝ) / 2) (Circle.exp (2 * Real.pi * s)))
    have hexp : Complex.exp (p * (2 * Real.pi * s) * Complex.I) =
        (Circle.exp ((p : ℝ) * (2 * Real.pi * s)) : ℂ) := by
      rw [Circle.coe_exp]
      push_cast
      rfl
    rw [hexp, shrink_scale_two_torus]
    simp only [point, Icc.coe_zero, zero_div, mul_zero, Circle.exp_zero, one_mul,
      ← Circle.exp_zsmul, zsmul_eq_mul, solidMap_exp]
    norm_num
  have hF1 : ∀ s : I, (ContinuousMap.inclusion inter_subset_left
      (eOff.toFun (Circle.loop 0 1 s)) : ↥(cableOuter T p q C)) = F (1, s) := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    show T.solidMap (point p q 2 (1 / 2) (Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi)))) =
      T.solidMap (point p q 2 (((1 : I) : ℝ) / 2) (Circle.exp (2 * Real.pi * s)))
    rw [Icc.coe_one]
    congr 4
    push_cast
    ring
  let δ : Path (h.toCableOuter (T.basePoint 0)) (⟨x₀, hx₀A⟩ : ↥(cableOuter T p q C)) :=
    { toFun := fun r => F (r, 0)
      continuous_toFun := F.continuous.comp (Continuous.prodMk_left 0)
      source' := (hF0 0).symm.trans (congrArg h.toCableOuter (T.torusLoop 0 p q).source)
      target' := by
        refine (hF1 0).symm.trans ?_
        apply Subtype.ext
        show (eOff.toFun (Circle.loop 0 1 0)).1 = (eOff.toFun z₀).1
        rw [(Circle.loop 0 1).source] }
  let ΦA : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup ↥(cableOuter T p q C) ⟨x₀, hx₀A⟩ :=
    (mulEquivOfHomotopyEquiv (h.outerHomotopyEquiv hq) (T.basePoint 0)).trans
      (fundamentalGroupMulEquivOfPath δ)
  let jX : FundamentalGroup C.complement (h.outerPush (T.basePoint 0)) ≃*
      FundamentalGroup C.complement x₀ :=
    fundamentalGroupMulEquivOfPath (x₀ := h.outerPush (T.basePoint 0))
      (δ.map continuous_subtype_val)
  have hΦ : ∀ g, FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀A⟩ (ΦA g) =
      jX (FundamentalGroup.map h.outerPush (T.basePoint 0) g) := fun g =>
    (congrArg _ (congrArg (fundamentalGroupMulEquivOfPath δ)
      (hmap (h.outerHomotopyEquiv hq) _ g))).trans (h.map_val_toCableOuter δ g)
  have hm : ΦA (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q) =
      FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ w := by
    have hs : T.meridianClass 0 ^ p * T.parallelClass 0 ^ q =
        fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q)) :=
      (T.torus_eq_zpow_mul_zpow 0 (T.torusLoop 0) (fun _ _ _ => rfl) p q).symm
    rw [hs]
    refine (congrArg (fundamentalGroupMulEquivOfPath δ) (hmap (h.outerHomotopyEquiv hq)
      (T.basePoint 0) (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))))).trans ?_
    exact transport_of_freeHomotopy F hper
      ((T.torusLoop 0 p q).map h.toCableOuter.continuous)
      (((Circle.loop 0 1).map eOff.toFun.continuous).map
        (ContinuousMap.inclusion (inter_subset_left (t := cableInner T p q C))).continuous)
      δ hF0 hF1 (fun r => rfl)
  refine ⟨jX.symm c₀, ?_, ?_, ?_⟩
  · apply jX.injective
    rw [map_zpow jX, MulEquiv.apply_symm_apply, ← hΦ, hm]
    exact hc₀
  · intro H _ f x hf
    obtain ⟨g, hg, hgc⟩ := hex H (f.comp ΦA.symm.toMonoidHom) x (by
      show f (ΦA.symm _) = x ^ q
      rw [← hm, MulEquiv.symm_apply_apply]
      exact hf)
    refine ⟨g.comp jX.toMonoidHom, MonoidHom.ext fun a => ?_, ?_⟩
    · show g (jX (FundamentalGroup.map h.outerPush (T.basePoint 0) a)) = f a
      rw [← hΦ]
      exact (DFunLike.congr_fun hg (ΦA a)).trans (congrArg f (ΦA.symm_apply_apply a))
    · show g (jX (jX.symm c₀)) = x
      rw [MulEquiv.apply_symm_apply]
      exact hgc
  · intro H _ g g' hgj hgc
    have hU : (g.comp jX.symm.toMonoidHom).comp
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀A⟩) =
        (g'.comp jX.symm.toMonoidHom).comp
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀A⟩) := by
      refine MonoidHom.ext fun a => ?_
      obtain ⟨b, rfl⟩ := ΦA.surjective a
      refine (congrArg (fun a => g (jX.symm a)) (hΦ b)).trans
        (Eq.trans ?_ (congrArg (fun a => g' (jX.symm a)) (hΦ b)).symm)
      simp only [MulEquiv.symm_apply_apply]
      exact DFunLike.congr_fun hgj b
    have key := huniq H _ _ hU hgc
    refine MonoidHom.ext fun a => ?_
    simpa using DFunLike.congr_fun key (jX a)

/-- **Loops in an outer shell.**  At a point of the tube of radius more than `1`, the loops that
stay at radius more than `1` in the tube are, after one change of base point, the images of
`μ ^ i λ ^ k`, where `k` is the winding of the circle coordinate of the tube. -/
theorem exists_path_forall_shell (h : T.IsTorusCurve p q C) {y : C.complement} {t₀ : ℝ} {w₀ : ℂ}
    (hw₀ : 1 < ‖w₀‖) (hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (t₀, w₀)) :
    ∃ δ : Path y (h.outerPush (T.basePoint 0)), ∀ (γ : Path y y)
      (_ : ∀ s, ∃ (t : ℝ) (w : ℂ), 1 < ‖w‖ ∧
        (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (t, w))
      (hr : ∀ s, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (T 0))
      {a : Circle} (qa : Path a a) (k : ℤ), (∀ s, qa s = T.angleCoord 0 ⟨γ s, hr s⟩) →
      Circle.fundamentalGroupEquiv a (fromPath (Path.Homotopic.Quotient.mk qa)) =
        Multiplicative.ofAdd k →
      ∃ i : ℤ, fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.map h.outerPush (T.basePoint 0)
          (T.meridianClass 0 ^ i * T.parallelClass 0 ^ k) := by
  have hmemK : ∀ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ} {w : ℂ}, 1 < ‖w‖ →
      x = T 0 (t, w) → x ∈ K.complement := fun {x t w} hw hx => hx ▸ T.mem_complement 0 t (by
    rintro rfl
    norm_num at hw)
  have hmemC : ∀ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ} {w : ℂ}, 1 < ‖w‖ →
      x = T 0 (t, w) → ∀ r : I, (T.scale 2 two_ne_zero).shrink r x ∈ C.complement := by
    intro x t w hw hx r hxc
    obtain ⟨m, hn, -, hm⟩ := h.mem_carrier_iff.1 hxc
    obtain ⟨c, hc1, hc, -⟩ := T.exists_shrink_scale_two r (Circle.exp t) (w := w) (by
      rintro rfl
      norm_num at hw)
    rw [hx, ← T.solidMap_exp, hc] at hm
    rw [T.solidMap_injective hm] at hn
    dsimp only at hn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hc1)] at hn
    nlinarith
  let y' : K.complement := ⟨y, hmemK hw₀ hy⟩
  obtain ⟨δ', hδ'⟩ := T.exists_path_forall_transport_eq_winding 0 (y := y') ⟨(t₀, w₀), hy.symm⟩
  have hcont : ∀ (g : I × I → K.complement), Continuous g →
      Continuous fun a : I × I => (T.scale 2 two_ne_zero).shrink a.1 (g a).1 := fun g hg =>
    continuous_subtype_val.comp
      ((T.scale 2 two_ne_zero).shrinkHomotopy.continuous.comp (continuous_fst.prodMk hg))
  let δ₀ : Path y (h.outerPush y') :=
    { toFun := fun r => ⟨(T.scale 2 two_ne_zero).shrink r y.1, hmemC hw₀ hy r⟩
      continuous_toFun :=
        ((hcont (fun _ => y') continuous_const).comp (Continuous.prodMk_left 0)).subtype_mk _
      source' := Subtype.ext ((T.scale 2 two_ne_zero).shrink_zero y.1)
      target' := rfl }
  refine ⟨δ₀.trans (δ'.map h.outerPush.continuous), ?_⟩
  intro γ hγ hr a qa k hqa hk
  have hγK : ∀ s, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K.complement := fun s => by
    obtain ⟨t, w, hw, hx⟩ := hγ s
    exact hmemK hw hx
  let γ' : Path y' y' :=
    { toFun := fun s => ⟨γ s, hγK s⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := by apply Subtype.ext; show (γ 0).1 = y.1; rw [γ.source]
      target' := by apply Subtype.ext; show (γ 1).1 = y.1; rw [γ.target] }
  obtain ⟨e, he⟩ := hδ' γ' hr qa k hqa hk
  have hH : ∀ a : I × I, (T.scale 2 two_ne_zero).shrink a.1 (γ a.2).1 ∈ C.complement := fun a => by
    obtain ⟨t, w, hw, hx⟩ := hγ a.2
    exact hmemC hw hx a.1
  let H : C(I × I, C.complement) := ⟨fun a => ⟨_, hH a⟩,
    (hcont (fun a => γ' a.2) (γ'.continuous.comp continuous_snd)).subtype_mk _⟩
  have h1 := transport_of_freeHomotopy H (fun r => by
      apply Subtype.ext
      show (T.scale 2 two_ne_zero).shrink r (γ 0).1 = (T.scale 2 two_ne_zero).shrink r (γ 1).1
      rw [γ.source, γ.target])
    γ (γ'.map h.outerPush.continuous) δ₀
    (fun s => Subtype.ext ((T.scale 2 two_ne_zero).shrink_zero (γ s).1).symm)
    (fun s => rfl) (fun r => by
      apply Subtype.ext
      show (T.scale 2 two_ne_zero).shrink r y.1 = (T.scale 2 two_ne_zero).shrink r (γ 0).1
      rw [γ.source])
  refine ⟨e, ?_⟩
  have hcomm : T.parallelClass 0 ^ k * T.meridianClass 0 ^ e =
      T.meridianClass 0 ^ e * T.parallelClass 0 ^ k :=
    ((T.torus_commute 0 (T.torusLoop 0) (fun _ _ _ => rfl) 0 1 1 0).zpow_zpow k e).eq
  rw [fundamentalGroupMulEquivOfPath_trans, h1, ← hcomm, ← he]
  exact (map_fundamentalGroupMulEquivOfPath h.outerPush δ'
    (fromPath (Path.Homotopic.Quotient.mk γ'))).symm

/-- A loop `s ↦ T 0 (x s)` of the outer shell whose circle coordinate advances by `2πk` is, up to
a change of base point, the image of `μ ^ i λ ^ k` for some `i`. -/
theorem exists_transport_shell_eq (h : T.IsTorusCurve p q C) {y : C.complement} (γ : Path y y)
    (x : C(I, ℝ × ℂ)) (hx : ∀ s, 1 < ‖(x s).2‖)
    (hγ : ∀ s, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (x s)) (k : ℤ)
    (hk : (x 1).1 - (x 0).1 = k * (2 * Real.pi)) :
    ∃ (δ : Path y (h.outerPush (T.basePoint 0))) (i : ℤ),
      fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.map h.outerPush (T.basePoint 0)
          (T.meridianClass 0 ^ i * T.parallelClass 0 ^ k) := by
  obtain ⟨δ, hδ⟩ := h.exists_path_forall_shell (y := y) (t₀ := (x 0).1) (w₀ := (x 0).2) (hx 0)
    (by simpa using hγ 0)
  let qa : Path (Circle.exp (x 0).1) (Circle.exp (x 0).1) :=
    { toFun := fun s => Circle.exp (x s).1
      continuous_toFun := by fun_prop
      source' := rfl
      target' := Circle.exp_eq_exp.2 ⟨k, by linarith⟩ }
  refine ⟨δ, hδ γ (fun s => ⟨_, _, hx s, hγ s⟩) (fun s => ⟨x s, (hγ s).symm⟩) qa k (fun s => ?_) ?_⟩
  · have hv : (⟨(γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ⟨x s, (hγ s).symm⟩⟩ :
        range (T 0)) = T.rangeMap 0 (x s) := Subtype.ext (hγ s)
    rw [hv, angleCoord_rangeMap]
    rfl
  · exact (Circle.fundamentalGroupEquiv_apply_eq_iff qa
      ⟨fun s => (x s).1, continuous_fst.comp x.continuous⟩ (fun s => rfl) k).2
      (by show (x 1).1 = (x 0).1 + k * (2 * Real.pi); linarith)

end IsTorusCurve

/-- **The abelianisation at a zero-framed tube.**  The group of a knot has a surjection to the
integers with kernel the commutator subgroup and value `1` at the meridian of a tube, and the
parallel of the tube lies in the commutator subgroup when the tube is zero-framed. -/
theorem IsZeroFramed.exists_monoidHom_meridianClass (hT : T.IsZeroFramed) :
    ∃ φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ,
      Function.Surjective φ ∧ φ.ker = commutator _ ∧
      φ (T.meridianClass 0) = Multiplicative.ofAdd 1 ∧
      T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)) := by
  obtain ⟨φ, hφ, hker, hμ⟩ :=
    T.exists_monoidHom_ker_eq_commutator_sphere 0 (T.meridianLoop 0) (fun _ => rfl)
  let e : K.complement ≃ₜ ↥(range (K 0))ᶜ := Homeomorph.setCongr (coe_complement_knot K)
  let f : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup ↥(range (K 0))ᶜ (T.framingBase 0) :=
    MulEquiv.ofBijective (FundamentalGroup.map (e : C(K.complement, ↥(range (K 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective e _)
  refine ⟨φ.comp f.toMonoidHom, hφ.comp f.surjective, ?_, ?_, ?_⟩
  · ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    constructor
    · intro hg
      have h1 : f g ∈ commutator _ := hker ▸ MonoidHom.mem_ker.2 hg
      rw [← Abelianization.ker_of, MonoidHom.mem_ker] at h1 ⊢
      apply f.abelianizationCongr.injective
      rw [abelianizationCongr_of, map_one]
      exact h1
    · intro hg
      exact MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker (φ.comp f.toMonoidHom) hg)
  · refine Eq.trans (congrArg φ ?_) hμ
    have hp : (T.torusLoop 0 1 0).map e.continuous = T.meridianLoop 0 := by
      ext1
      funext s
      exact Subtype.ext (T.coe_torusLoop_one_zero 0 s)
    rw [← hp]
    rfl
  · rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
      (T.coe_torusLoop_zero_one 0)).1 hT

end Knot.Tube

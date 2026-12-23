/-
Two copies of a piece with slits are glued.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Filled

/-!
# Slit sums

Let `T` be an involution of a piece which turns its frame by half a turn about a plane, and let `h`
be an invariant complex function.  One copy of the piece is cut where `h` is positive or zero, and
another one where `h` is negative or zero.  Both copies are glued by the identity where `h` is above
the real line and by `T` where it is below.  So the points `x` and `T x` are exchanged along a path
around the zeros of `h`.

## Main definitions

* `FurtherProofs.PropertyP.SpinTurn.both`: the frame is turned by a unit function on both sides.
* `FurtherProofs.PropertyP.Piece.IsHalfTurn s T V`: the involutions.
* `FurtherProofs.PropertyP.Piece.IsSlitSum s T h χ V l r`: the union, with the embeddings of the
  copies.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_glue_restrict`: parts of two pieces are glued.
* `FurtherProofs.PropertyP.Piece.IsHalfTurn.exists_isSlitSum`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter TopologicalSpace Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- A quarter of the angle of a complex number, as a unit complex number. -/
def quarterTurn (z : ℂ) : ℂ := exp ((log z).im / 4 * I)

/-- The product of `t` with a quarter of the angle of `z` between `0` and `2 π`, as a unit complex
number. -/
def slitTurn (t : ℝ) (z : ℂ) : ℂ := exp (t * (Real.pi / 4 + (log (-z)).im / 4) * I)

theorem norm_quarterTurn (z : ℂ) : ‖quarterTurn z‖ = 1 := by
  rw [quarterTurn, ← ofReal_ofNat, ← ofReal_div, norm_exp_ofReal_mul_I]

theorem norm_slitTurn (t : ℝ) (z : ℂ) : ‖slitTurn t z‖ = 1 := by
  rw [slitTurn, ← ofReal_ofNat, ← ofReal_div, ← ofReal_div, ← ofReal_add, ← ofReal_mul,
    norm_exp_ofReal_mul_I]

theorem slitTurn_zero (z : ℂ) : slitTurn 0 z = 1 := by simp [slitTurn]

theorem contDiffAt_quarterTurn {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℝ ∞ quarterTurn z := by
  have h1 : ContDiffAt ℝ ∞ log z := (contDiffAt_log hz).restrict_scalars ℝ
  have h2 : ContDiff ℝ ∞ fun w : ℂ => exp (w.im / 4 * I) :=
    contDiff_exp.comp (((ofRealCLM.contDiff.comp imCLM.contDiff).div_const 4).mul contDiff_const)
  exact h2.contDiffAt.comp z h1

theorem contDiffAt_slitTurn {p : ℝ × ℂ} (hp : -p.2 ∈ slitPlane) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => slitTurn p.1 p.2) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (p.1, log (-p.2))) p :=
    contDiffAt_fst.prodMk (((contDiffAt_log hp).restrict_scalars ℝ).comp p contDiffAt_snd.neg)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => exp (q.1 * (Real.pi / 4 + q.2.im / 4) * I) :=
    contDiff_exp.comp (((ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_const.add
      ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).div_const 4))).mul
        contDiff_const)
  exact h2.contDiffAt.comp p h1

theorem slitTurn_of_im_pos {z : ℂ} (hz : 0 < z.im) : slitTurn 1 z = quarterTurn z := by
  rw [quarterTurn, slitTurn, log_im, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]
  congr 1
  push_cast
  ring

theorem slitTurn_of_im_neg {z : ℂ} (hz : z.im < 0) : slitTurn 1 z = I * quarterTurn z := by
  refine Eq.trans ?_ (congrArg (· * quarterTurn z) exp_pi_div_two_mul_I)
  rw [quarterTurn, slitTurn, ← exp_add, log_im, log_im, arg_neg_eq_arg_add_pi_of_im_neg hz]
  congr 1
  push_cast
  ring

variable {G : Type} [Group G] {q : G → ℍ[ℝ]}

namespace Piece

variable {X W : Piece G q}

/-- On the open set `V` the map `T` is an involution and turns the frame by half a turn about the
plane of `1` and `s`. -/
structure IsHalfTurn (s : ℍ[ℝ]) (T : X → X) (V : Set X) : Prop where
  isOpen : IsOpen V
  smul_mem (g : G) {x : X} : x ∈ V → g • x ∈ V
  mapsTo : MapsTo T V V
  contMDiffOn : ContMDiffOn (𝓡 4) (𝓡 4) ∞ T V
  map_smul (g : G) {x : X} : x ∈ V → T (g • x) = g • T x
  apply_apply {x : X} : x ∈ V → T (T x) = x
  mfderiv_frame (i : Fin 4) {x : X} : x ∈ V →
    mfderiv (𝓡 4) (𝓡 4) T x (X.frame i x) = ∑ j, pairTurn s s i j • X.frame j (T x)

/-- The piece `W` is the union of two parts of the piece `X`: the part where `h` is neither positive
nor zero, and the part of `V` where it is neither negative nor zero.  They are glued by the identity
where `h` is above the real line and by `T` where it is below.  The frame turns with a quarter of
the angle of `h` on both sides, where `χ` is one. -/
structure IsSlitSum (s : ℍ[ℝ]) (T : X → X) (h : X → ℂ) (χ : X → ℝ) (V : Set X) (l r : X → W) :
    Prop where
  contMDiff_cut : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ
  cut_smul (g : G) (x : X) : χ (g • x) = χ x
  isPartOn_left : IsPartOn l {x | -h x ∈ slitPlane}
  isPartOn_right : IsPartOn r {x | x ∈ V ∧ h x ∈ slitPlane}
  eq_of_im_pos {x : X} : x ∈ V → 0 < (h x).im → l x = r x
  eq_of_im_neg {x : X} : x ∈ V → (h x).im < 0 → l x = r (T x)
  of_eq {x y : X} : -h x ∈ slitPlane → y ∈ V → h y ∈ slitPlane → l x = r y →
    x ∈ V ∧ (h x).im ≠ 0
  exists_eq (z : W) : (∃ x, -h x ∈ slitPlane ∧ l x = z) ∨ ∃ y ∈ V, h y ∈ slitPlane ∧ r y = z
  mfderiv_left (i : Fin 4) {x : X} : -h x ∈ slitPlane →
    mfderiv (𝓡 4) (𝓡 4) l x (X.frame i x) =
      ∑ j, pairTurn (unitQuaternion s (slitTurn (χ x) (h x)))
        (unitQuaternion s (slitTurn (χ x) (h x))) i j • W.frame j (l x)
  mfderiv_right (i : Fin 4) {x : X} : x ∈ V → h x ∈ slitPlane →
    mfderiv (𝓡 4) (𝓡 4) r x (X.frame i x) =
      ∑ j, pairTurn (unitQuaternion s (quarterTurn (h x)))
        (unitQuaternion s (quarterTurn (h x))) i j • W.frame j (r x)

end Piece

/-- The change of the frame by a unit function on both sides. -/
def SpinTurn.both {X : Piece G q} {u : X → ℍ[ℝ]} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hu1 : ∀ x, ‖u x‖ = 1) (huG : ∀ (g : G) x, u (g • x) = u x) : SpinTurn X where
  left := u
  right := u
  path _ := 1
  contMDiff_left := hu
  contMDiff_right := hu
  contMDiff_path _ _ := contMDiff_const
  norm_left := hu1
  norm_right := hu1
  det_ne_zero _ := by simp
  left_smul := huG
  right_smul := huG
  path_smul _ _ _ := rfl
  path_zero _ := rfl

private theorem map_inv_smul {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (D : V →ₗ[ℝ] W) {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.det ≠ 0) {v : Fin 4 → V}
    {w : Fin 4 → W} (h : ∀ i, D (v i) = ∑ j, (A * B⁻¹) i j • w j) (i : Fin 4) :
    D (∑ j, A⁻¹ i j • v j) = ∑ j, B⁻¹ i j • w j := by
  simp only [map_sum, map_smul, h]
  rw [sum_smul_sum_smul, ← mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit, one_mul]

/-- A map which takes one changed frame to another one. -/
theorem SpinTurn.isEmbedding_target {X Y : Piece G q} (A : SpinTurn X) (B : SpinTurn Y)
    {O : Opens X} {hO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O} {k : O → Y} (hk : Function.Injective k)
    (hks : ContMDiff (𝓡 4) (𝓡 4) ∞ k) (hkG : ∀ (g : G) (x : O), k ⟨g • x.1, hO g x x.2⟩ = g • k x)
    (hkf : ∀ i (x : O), mfderiv (𝓡 4) (𝓡 4) k x (X.frame i x.1) =
      ∑ j, (A.matrix x * (B.matrix (k x))⁻¹) i j • Y.frame j (k x)) :
    Piece.IsEmbedding (X := A.target.restrict O hO) (Y := B.target) k where
  injective := hk
  contMDiff := hks
  map_smul := hkG
  mfderiv_frame i := fun x : O => map_inv_smul (V := EuclideanSpace ℝ (Fin 4))
    (W := EuclideanSpace ℝ (Fin 4)) (mfderiv (𝓡 4) (𝓡 4) k x).toLinearMap
      (A.det_matrix_ne_zero x.1) (fun i => hkf i x) i

/-- **Parts of two pieces are glued** by a map which fits to the changes `A` and `B` of their
frames. -/
theorem Piece.exists_glue_restrict {X Y : Piece G q} {U : Opens X}
    {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} {V : Opens Y} {hV : ∀ (g : G), ∀ y ∈ V, g • y ∈ V}
    (A : SpinTurn (X.restrict U hU)) (B : SpinTurn (Y.restrict V hV)) {O : Opens U}
    (hO : ∀ (g : G), ∀ x ∈ O, (⟨g • x.1, hU g x x.2⟩ : U) ∈ O) {σ : X → Y}
    (hσV : MapsTo (fun x : U => σ x) O V) (hσi : InjOn (fun x : U => σ x) O)
    (hσs : ∀ x ∈ O, ContMDiffAt (𝓡 4) (𝓡 4) ∞ σ x) (hσG : ∀ (g : G), ∀ x ∈ O, σ (g • x.1) = g • σ x)
    (hσf : ∀ i x (hx : x ∈ O), mfderiv (𝓡 4) (𝓡 4) σ x (X.frame i x.1) =
      ∑ j, (A.matrix x * (B.matrix ⟨σ x, hσV hx⟩)⁻¹) i j • Y.frame j (σ x)) {t : X → ℝ}
    (h0 : IsClosed {x : U | x ∈ O ∧ 0 ≤ t x}) (h1 : IsClosed {y : V | ∃ x ∈ O, t x ≤ 0 ∧ σ x = y})
    (x₀ : U) (y₀ : V) :
    ∃ (W : Piece G q) (l : X → W) (r : Y → W), IsPartOn l U ∧ IsPartOn r V ∧
      (∀ x ∈ O, l x = r (σ x)) ∧ (∀ x : U, ∀ y ∈ V, l x = r y → x ∈ O ∧ σ x = y) ∧
      (∀ z, (∃ x ∈ U, l x = z) ∨ ∃ y ∈ V, r y = z) ∧
      (∀ i (x : U), mfderiv (𝓡 4) (𝓡 4) l x (X.frame i x.1) =
        ∑ j, A.matrix x i j • W.frame j (l x)) ∧
      ∀ i (y : V), mfderiv (𝓡 4) (𝓡 4) r y (Y.frame i y.1) =
        ∑ j, B.matrix y i j • W.frame j (r y) := by
  classical
  have hσs' : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fun x : U => σ x) O := fun x hx =>
    ((hσs x hx).comp x (contMDiff_subtype_val x)).contMDiffWithinAt
  let k (x : O) : V := ⟨σ x.1, hσV x.2⟩
  have hj : IsEmbedding (X := A.target.restrict O hO) (Y := A.target) (Subtype.val : O → U) :=
    isEmbedding_val (X := A.target) O hO
  have hk : IsEmbedding (X := A.target.restrict O hO) (Y := B.target) k := by
    refine A.isEmbedding_target B (O := O) (k := k) (fun x y hxy => Subtype.ext (hσi x.2 y.2
      (congrArg Subtype.val hxy))) (contMDiff_codRestrict hσV hσs') (fun g x =>
        Subtype.ext (hσG g x.1 x.2)) fun i x => (mfderiv_codRestrict hσV hσs' x _).trans ?_
    exact (congrArg (fun B => B (X.frame i x.1.1)) (mfderiv_restrict (X := X) (Y := Y) (U := U)
      (f := σ) (x := x.1) ((hσs x.1 x.2).mdifferentiableAt (by simp)))).trans (hσf i x.1 x.2)
  have h2 : (Subtype.val : O → U) '' {x | 0 ≤ t x.1} = {x : U | x ∈ O ∧ 0 ≤ t x} := Set.ext fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  have h3 : k '' {x | t x.1 ≤ 0} = {y : V | ∃ x ∈ O, t x ≤ 0 ∧ σ x = y} := Set.ext fun y =>
    ⟨fun ⟨x, hx, hxy⟩ => ⟨x.1, x.2, hx, congrArg Subtype.val hxy⟩,
      fun ⟨x, hx, hxt, hxy⟩ => ⟨⟨x, hx⟩, hxt, Subtype.ext hxy⟩⟩
  obtain ⟨W, l, r, hl, hr, hlr, hlr', hW⟩ := exists_glue hj hk (t := fun x : O => t x.1)
    ((congrArg (IsClosed (X := U)) h2).mpr h0) ((congrArg (IsClosed (X := V)) h3).mpr h1)
  let l' (x : X) : W := if hx : x ∈ U then l ⟨x, hx⟩ else l x₀
  let r' (y : Y) : W := if hy : y ∈ V then r ⟨y, hy⟩ else r y₀
  have hl' (x : U) : l' x = l x := dif_pos x.2
  have hr' (y : V) : r' y = r y := dif_pos y.2
  have h4 : A.IsTurn (Y := W) (fun x : U => l' x) :=
    (congrArg (A.IsTurn (Y := W)) (funext hl')).mpr
      (A.isTurn_target.comp_isEmbedding (Z := W) contMDiff_id hl)
  have h5 : B.IsTurn (Y := W) (fun y : V => r' y) :=
    (congrArg (B.IsTurn (Y := W)) (funext hr')).mpr
      (B.isTurn_target.comp_isEmbedding (Z := W) contMDiff_id hr)
  have h6 : IsPartOn l' (U : Set X) := (isPartOn_iff_isPart_restrict (hU := hU)).2
    ((congrArg (IsPart (X := X.restrict U hU) (Y := W)) (funext hl')).mpr
      ((A.isTurn_target.comp_isEmbedding (Z := W) contMDiff_id hl).isPart hl.injective hl.contMDiff
        hl.map_smul))
  have h7 : IsPartOn r' (V : Set Y) := (isPartOn_iff_isPart_restrict (hU := hV)).2
    ((congrArg (IsPart (X := Y.restrict V hV) (Y := W)) (funext hr')).mpr
      ((B.isTurn_target.comp_isEmbedding (Z := W) contMDiff_id hr).isPart hr.injective hr.contMDiff
        hr.map_smul))
  refine ⟨W, l', r', h6, h7, fun x hx => ?_, fun x y hy hxy => ?_, fun z => ?_, fun i x => ?_,
    fun i y => ?_⟩
  · exact (hl' x).trans ((hlr ⟨x, hx⟩).trans (hr' (k ⟨x, hx⟩)).symm)
  · obtain ⟨p, rfl, hp⟩ := hlr' x ⟨y, hy⟩ ((hl' x).symm.trans (hxy.trans (hr' ⟨y, hy⟩)))
    exact ⟨p.2, congrArg Subtype.val hp⟩
  · exact (hW z).imp (fun ⟨x, hx⟩ => ⟨x.1, x.2, (hl' x).trans hx⟩) fun ⟨y, hy⟩ =>
      ⟨y.1, y.2, (hr' y).trans hy⟩
  · exact (congrArg (fun B => B (X.frame i x.1)) (mfderiv_restrict (U := U) (x := x)
      ((h6.contMDiffAt x.2).mdifferentiableAt (by simp)))).symm.trans (h4 i x)
  · exact (congrArg (fun B => B (Y.frame i y.1)) (mfderiv_restrict (U := V) (x := y)
      ((h7.contMDiffAt y.2).mdifferentiableAt (by simp)))).symm.trans (h5 i y)

/-- **Two copies of a piece are glued along a slit.** -/
theorem Piece.IsHalfTurn.exists_isSlitSum {X : Piece G q} {s : ℍ[ℝ]} (hs : s * s = -1) {T : X → X}
    {V : Set X} (hT : IsHalfTurn s T V) {h : X → ℂ} (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ h)
    (hhG : ∀ (g : G) x, h (g • x) = h x) (hhT : ∀ x ∈ V, h (T x) = h x)
    (hV : IsClosed {x | x ∈ V ∧ |(h x).im| ≤ (h x).re}) {χ : X → ℝ}
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ) (hχG : ∀ (g : G) x, χ (g • x) = χ x) (hχV : ∀ x ∈ V, χ x = 1)
    {x₀ y₀ : X} (hx₀ : -h x₀ ∈ slitPlane) (hy₀ : y₀ ∈ V ∧ h y₀ ∈ slitPlane) :
    ∃ (W : Piece G q) (l r : X → W), IsSlitSum s T h χ V l r := by
  classical
  let a (x : X) : ℍ[ℝ] := unitQuaternion s (slitTurn (χ x) (h x))
  let b (x : X) : ℍ[ℝ] := unitQuaternion s (quarterTurn (h x))
  -- the two parts
  let U : Opens X := ⟨{x | -h x ∈ slitPlane}, isOpen_slitPlane.preimage hh.continuous.neg⟩
  let U' : Opens X := ⟨{x | x ∈ V ∧ h x ∈ slitPlane}, hT.isOpen.inter
    (isOpen_slitPlane.preimage hh.continuous)⟩
  have hU (g : G) : ∀ x ∈ U, g • x ∈ U := fun x hx => by
    show -h (g • x) ∈ slitPlane
    rw [hhG]
    exact hx
  have hU' (g : G) : ∀ x ∈ U', g • x ∈ U' := fun x hx => ⟨hT.smul_mem g hx.1, by
    rw [hhG]
    exact hx.2⟩
  obtain ⟨A, hA⟩ : ∃ A : SpinTurn (X.restrict U hU), ∀ x : U,
      A.matrix x = pairTurn (a x) (a x) := by
    refine ⟨SpinTurn.both (u := fun x : U => a x) (contMDiff_unitQuaternion contMDiff_const fun x =>
      ?_) (fun x => norm_unitQuaternion hs (norm_slitTurn _ _)) fun g x => ?_,
        fun x => one_mul _⟩
    · exact (contDiffAt_slitTurn (p := (χ x.1, h x.1)) x.2).comp_contMDiffAt
        (f := fun x : U => (χ x, h x)) (((hχ.comp contMDiff_subtype_val).prodMk_space
          (hh.comp contMDiff_subtype_val)) x)
    · show a (g • x.1) = a x.1
      simp only [a, hhG, hχG]
  obtain ⟨B, hB⟩ : ∃ B : SpinTurn (X.restrict U' hU'), ∀ x : U',
      B.matrix x = pairTurn (b x) (b x) := by
    refine ⟨SpinTurn.both (u := fun x : U' => b x) (contMDiff_unitQuaternion contMDiff_const
      fun x => ?_) (fun x => norm_unitQuaternion hs (norm_quarterTurn _)) fun g x => ?_,
        fun x => one_mul _⟩
    · exact (contDiffAt_quarterTurn (z := h x.1) x.2.2).comp_contMDiffAt
        (f := fun x : U' => h x) ((hh.comp contMDiff_subtype_val) x)
    · show b (g • x.1) = b x.1
      simp only [b, hhG]
  -- the common part
  have hc : Continuous fun x => (h x).im := continuous_im.comp hh.continuous
  let O : Opens U := ⟨{x : U | x.1 ∈ V ∧ (h x.1).im ≠ 0}, (hT.isOpen.inter
    (isOpen_ne_fun hc continuous_const)).preimage continuous_subtype_val⟩
  let σ (x : X) : X := if 0 < (h x).im then x else T x
  have hσ {x : X} (hx : x ∈ V) : σ x ∈ V ∧ h (σ x) = h x ∧ σ (σ x) = x ∧
      ∀ g : G, σ (g • x) = g • σ x := by
    by_cases h1 : 0 < (h x).im
    · simp only [σ, hhG, if_pos h1]
      exact ⟨hx, trivial, trivial, fun _ => trivial⟩
    · simp only [σ, hhG, hhT x hx, if_neg h1, hT.apply_apply hx]
      exact ⟨hT.mapsTo hx, trivial, trivial, fun g => hT.map_smul g hx⟩
  have hs0 {z : ℂ} (hz : z.im ≠ 0) : z ∈ slitPlane := mem_slitPlane_iff.2 (.inr hz)
  have hσd {x : X} (hx : x ∈ V) (hx0 : (h x).im ≠ 0) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ σ x ∧ ∀ i,
      mfderiv (𝓡 4) (𝓡 4) σ x (X.frame i x) = ∑ j, (pairTurn (a x) (a x) *
        (pairTurn (b (σ x)) (b (σ x)))⁻¹) i j • X.frame j (σ x) := by
    have hb1 (y : X) : IsUnit (pairTurn (b y) (b y)).det := by
      rw [det_pairTurn, norm_unitQuaternion hs (norm_quarterTurn _)]
      simp
    rcases hx0.lt_or_gt with h1 | h1
    · have h2 : σ =ᶠ[𝓝 x] T := (hc.continuousAt.eventually_lt continuousAt_const h1).mono
        fun y hy => if_neg hy.not_gt
      refine ⟨((hT.contMDiffOn.contMDiffAt (hT.isOpen.mem_nhds hx)).congr_of_eventuallyEq h2),
        fun i => ?_⟩
      have h3 : pairTurn (a x) (a x) = pairTurn s s * pairTurn (b (T x)) (b (T x)) := by
        have h4 : unitQuaternion s I = s := by simp [unitQuaternion]
        simp only [a, b]
        rw [hχV x hx, slitTurn_of_im_neg h1, unitQuaternion_mul hs, h4, pairTurn_mul, hhT x hx]
      rw [h2.mfderiv_eq, h2.eq_of_nhds, h3, mul_assoc, Matrix.mul_nonsing_inv _ (hb1 _), mul_one]
      exact hT.mfderiv_frame i hx
    · have h2 : σ =ᶠ[𝓝 x] id := (continuousAt_const.eventually_lt hc.continuousAt h1).mono
        fun y hy => if_pos hy
      refine ⟨contMDiffAt_id.congr_of_eventuallyEq h2, fun i => ?_⟩
      have h3 : a x = b x := by
        simp only [a, b]
        rw [hχV x hx, slitTurn_of_im_pos h1]
      rw [h2.mfderiv_eq, h2.eq_of_nhds, id, h3, Matrix.mul_nonsing_inv _ (hb1 _), mfderiv_id]
      simp [Matrix.one_apply]
  have hσU : MapsTo (fun x : U => σ x) O U' := fun x hx => ⟨(hσ hx.1).1, by
    show h (σ x) ∈ slitPlane
    rw [(hσ hx.1).2.1]
    exact hs0 hx.2⟩
  have h1 : {x : U | x ∈ O ∧ 0 ≤ (h x).re - |(h x).im|} =
      Subtype.val ⁻¹' {x | x ∈ V ∧ |(h x).im| ≤ (h x).re} := by
    ext x
    refine ⟨fun hx => ⟨hx.1.1, sub_nonneg.1 hx.2⟩, fun hx => ⟨⟨hx.1, fun h0 => ?_⟩,
      sub_nonneg.2 hx.2⟩⟩
    have h1 : |(h x.1).im| ≤ (h x.1).re := hx.2
    rw [h0, abs_zero] at h1
    have h2 := mem_slitPlane_iff.1 (show -h x.1 ∈ slitPlane from x.2)
    simp only [neg_re, neg_im, h0, neg_zero, ne_eq, not_true_eq_false, or_false] at h2
    linarith
  have h2 : {y : U' | ∃ x ∈ O, (h x).re - |(h x).im| ≤ 0 ∧ σ x = y} =
      Subtype.val ⁻¹' {x | (h x).re ≤ |(h x).im|} := by
    ext y
    constructor
    · rintro ⟨x, hx, hxt, hxy⟩
      show (h y).re ≤ |(h y).im|
      rw [← hxy, (hσ hx.1).2.1]
      exact sub_nonpos.1 hxt
    · intro hy
      have h1 : (h y.1).re ≤ |(h y.1).im| := hy
      have h2 : (h y.1).im ≠ 0 := fun h0 => by
        have h2 := mem_slitPlane_iff.1 y.2.2
        rw [h0, abs_zero] at h1
        simp only [h0, ne_eq, not_true_eq_false, or_false] at h2
        linarith
      obtain ⟨h3, h4, h5, -⟩ := hσ y.2.1
      refine ⟨⟨σ y, ?_⟩, ⟨h3, ?_⟩, ?_, h5⟩
      · show -h (σ y) ∈ slitPlane
        rw [h4]
        exact hs0 (by simpa using h2)
      · show (h (σ y)).im ≠ 0
        rwa [h4]
      · show (h (σ y)).re - |(h (σ y)).im| ≤ 0
        rw [h4]
        linarith
  obtain ⟨W, l, r, hl, hr, hlr, hlr', hW, hlf, hrf⟩ := exists_glue_restrict A B (O := O) (σ := σ)
    (t := fun x => (h x).re - |(h x).im|) (fun g x hx => ⟨hT.smul_mem g hx.1, by
      show (h (g • x.1)).im ≠ 0
      rw [hhG]
      exact hx.2⟩) hσU (fun x hx y hy hxy => Subtype.ext (by
        rw [← (hσ hx.1).2.2.1, ← (hσ hy.1).2.2.1]
        exact congrArg σ hxy)) (fun x hx => (hσd hx.1 hx.2).1) (fun g x hx => (hσ hx.1).2.2.2 g)
    (fun i x hx => by
      rw [hA, hB]
      exact (hσd hx.1 hx.2).2 i) (h1 ▸ hV.preimage continuous_subtype_val)
    (h2 ▸ (isClosed_le (continuous_re.comp hh.continuous) (continuous_abs.comp hc)).preimage
      continuous_subtype_val) ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
  have hU0 {x : X} (hx : (h x).im ≠ 0) : x ∈ U := hs0 (by simpa using hx)
  refine ⟨W, l, r, ⟨hχ, hχG, hl, hr, fun {x} hx hx0 => ?_, fun {x} hx hx0 => ?_,
    fun {x y} hx hy hy' hxy => (hlr' ⟨x, hx⟩ y ⟨hy, hy'⟩ hxy).1, fun z => ?_, fun i x hx => ?_,
      fun i x hx hx' => ?_⟩⟩
  · exact (hlr ⟨x, hU0 hx0.ne'⟩ ⟨hx, hx0.ne'⟩).trans (congrArg r (if_pos hx0))
  · exact (hlr ⟨x, hU0 hx0.ne⟩ ⟨hx, hx0.ne⟩).trans (congrArg r (if_neg hx0.not_gt))
  · exact (hW z).imp id fun ⟨y, hy, hz⟩ => ⟨y, hy.1, hy.2, hz⟩
  · rw [hlf i ⟨x, hx⟩, hA]
  · rw [hrf i ⟨x, hx, hx'⟩, hB]

end FurtherProofs.PropertyP

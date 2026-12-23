/-
Link cobordisms put in the shell of the unit 4-ball.
-/
import Canon.Lemmas.FoamCategories.Ball.RadialCobordism
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.SurfaceTangent
import Canon.Lemmas.Lasagna.UnitBall.RadialImmersion

/-!
# A link cobordism in the shell of the unit ball

A link cobordism of `ℝ³` between two links gives, in the radial coordinates of the shell between
the ball of half the radius and the ball, a morphism of the unit balls with these links which is
the cobordism in standard form.

## Main results

* `FloerLinks.Ball.exists_isStandard_unitBall`: the morphism.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold Function Filter FoamCat Lasagna Lasagna.RadialProduct

noncomputable section

namespace FloerLinks.Ball

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The point of `ℝ⁴` for a point of space at a height in the slab. -/
private abbrev radial (q : E31) : EuclideanSpace ℝ (Fin 4) :=
  ((1 + q.2) / 2) • (Knot.stereoInv q.1 : EuclideanSpace ℝ (Fin 4))

variable {n m : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The point of the ball for a point of space at a height in the slab. -/
def shellPoint (q : E31) : UnitBall.Pt := UnitBall.retract (radial q)

/-- Points of the slab go into the closed ball. -/
theorem radial_mem_closedBall {q : E31} (h0 : 0 ≤ q.2) (h1 : q.2 ≤ 1) :
    radial q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_closedBall_zero_iff, norm_radial (show -1 ≤ q.2 by linarith)]
  linarith

/-- The value of a point of the slab in the space. -/
theorem val_shellPoint {q : E31} (h0 : 0 ≤ q.2) (h1 : q.2 ≤ 1) :
    UnitBall.val (shellPoint q) = radial q :=
  UnitBall.coe_retract (mem_closedBall_zero_iff.1 (radial_mem_closedBall h0 h1))

/-- The radial coordinates between the ball and its half are points of the shell. -/
theorem shellPoint_eq_radialCollar (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    shellPoint (x, t) = UnitBall.radialCollar (1 / 2) (1 / 2) (Knot.stereoInv x, t) := by
  rw [BallCobordism.radialCollar_half]
  rfl

/-- Radial coordinates meet the shell of a cobordism over the points at the same height. -/
theorem radialCollar_mem_image_iff (S : Knot.LinkCobordism K K') {a b t : ℝ}
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h0 : 0 < a + b * t) (h1 : a + b * t ≤ 1) :
    UnitBall.radialCollar a b (p, t) ∈ shellPoint '' S.surface ↔
      ∃ x, (x, 2 * (a + b * t) - 1) ∈ S.surface ∧ Knot.stereoInv x = p := by
  constructor
  · rintro ⟨q, hq, he⟩
    have hv := congrArg UnitBall.val he
    rw [val_shellPoint hq.2.1 hq.2.2, UnitBall.coe_radialCollar h0.le h1] at hv
    obtain ⟨e2, e1⟩ := eq_of_radial_eq_smul (by linarith [hq.2.1]) h0 hv
    exact ⟨q.1, e2 ▸ hq, e1⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, hx, UnitBall.val_injective ?_⟩
    rw [val_shellPoint hx.2.1 hx.2.2, UnitBall.coe_radialCollar h0.le h1, radial]
    congr 1
    ring

section Frames

variable {S : Knot.LinkCobordism K K'} [ChartedSpace (EuclideanHalfSpace 2) S.surface]
  [IsManifold (𝓡∂ 2) ∞ S.surface]

/-- The surface of the cobordism in the ball. -/
def shellMap (S : Knot.LinkCobordism K K') (s : S.surface) : UnitBall.Pt := shellPoint s

omit [IsManifold (𝓡∂ 2) ∞ S.surface] in
/-- The surface in the ball is smooth. -/
theorem contMDiff_shellMap
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31)) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (shellMap S) :=
  UnitBall.contMDiffOn_retract.comp_contMDiff (contDiff_radial.contMDiff.comp hι)
    fun s => radial_mem_closedBall s.2.2.1 s.2.2.2

omit [IsManifold (𝓡∂ 2) ∞ S.surface] in
/-- The differential of the surface in the ball, read in the space. -/
theorem dVal_mfderiv_shellMap
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31)) (s : S.surface)
    (w : EuclideanSpace ℝ (Fin 2)) :
    UnitBall.dVal (shellMap S s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) (shellMap S) s w) =
      fderiv ℝ radial (s : E31)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) s w) := by
  refine (UnitBall.dVal_mfderiv ((contMDiff_shellMap hι s).mdifferentiableAt (by simp)) w).trans ?_
  rw [show (fun y => UnitBall.val (shellMap S y)) = radial ∘ Subtype.val from
    funext fun y => val_shellPoint y.2.2.1 y.2.2.2]
  have h := mfderiv_comp_apply s
    ((contDiff_radial.differentiable (by simp) (s : E31)).mdifferentiableAt)
    ((hι s).mdifferentiableAt (by simp)) w
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- **Positive bases of the surface in the ball.**  Two images of vectors of a map of the plane
into the cobordism with negative exterior product give, in the ball, a positive basis. -/
theorem exists_basis_shellMap
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31))
    (hinj : ∀ x : S.surface,
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x))
    {o : Manifold.Orientation (𝓡∂ 2) S.surface}
    (ho : ∀ (x : S.surface) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun x) ↔
        Knot.wedge (S.coframe x) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x (b 0))
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x (b 1)) < 0)
    {Φ : ℝ × ℝ → E31} {q : ℝ × ℝ} {x : S.surface} (hΦ : DifferentiableAt ℝ Φ q)
    (hev : ∀ᶠ r in 𝓝 q, Φ r ∈ S.carrier) (hx : Φ q = x) {v w : ℝ × ℝ}
    (hneg : Knot.wedge (S.coframe x) (fderiv ℝ Φ q v) (fderiv ℝ Φ q w) < 0)
    {y : UnitBall.Pt} (hy : UnitBall.val y = radial (x : E31))
    {U U' : TangentSpace (𝓡∂ 4) y}
    (hU : UnitBall.dVal y U = fderiv ℝ radial (x : E31) (fderiv ℝ Φ q v))
    (hU' : UnitBall.dVal y U' = fderiv ℝ radial (x : E31) (fderiv ℝ Φ q w)) :
    ((⟨y, U⟩, ⟨y, U'⟩) : TangentBundle (𝓡∂ 4) UnitBall.Pt × TangentBundle (𝓡∂ 4) UnitBall.Pt) ∈
      {p | ∃ (s : S.surface) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ∧
        p = (⟨shellMap S s, mfderiv (𝓡∂ 2) (𝓡∂ 4) (shellMap S) s (b 0)⟩,
          ⟨shellMap S s, mfderiv (𝓡∂ 2) (𝓡∂ 4) (shellMap S) s (b 1)⟩)} := by
  obtain rfl : shellMap S x = y :=
    UnitBall.val_injective ((val_shellPoint x.2.2.1 x.2.2.2).trans hy.symm)
  obtain ⟨dv, hdv⟩ : ∃ dv : EuclideanSpace ℝ (Fin 2) →L[ℝ] E31,
      dv = mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u, dv u = fderiv ℝ Φ q v :=
    hdv ▸ mem_range_mfderiv_val hι hinj hΦ hev hx v
  obtain ⟨u₁, hu₁⟩ : ∃ u, dv u = fderiv ℝ Φ q w :=
    hdv ▸ mem_range_mfderiv_val hι hinj hΦ hev hx w
  have hli : LinearIndependent ℝ (![u₀, u₁] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    have h := congrArg dv hcd
    rw [map_add, map_smul, map_smul, hu₀, hu₁, map_zero] at h
    have h₁ := congrArg (S.coframe (x : E31)).1 h
    have h₂ := congrArg (S.coframe (x : E31)).2 h
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at h₁ h₂
    simp only [Knot.wedge] at hneg
    constructor <;> by_contra hne <;> refine hne ((mul_eq_zero.1 ?_).resolve_right hneg.ne)
    · linear_combination ((S.coframe (x : E31)).2 (fderiv ℝ Φ q w)) * h₁ -
        ((S.coframe (x : E31)).1 (fderiv ℝ Φ q w)) * h₂
    · linear_combination ((S.coframe (x : E31)).1 (fderiv ℝ Φ q v)) * h₂ -
        ((S.coframe (x : E31)).2 (fderiv ℝ Φ q v)) * h₁
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb0 : b 0 = u₀ := by simp [b]
  have hb1 : b 1 = u₁ := by simp [b]
  have key : ∀ u, UnitBall.dVal (shellMap S x) (mfderiv (𝓡∂ 2) (𝓡∂ 4) (shellMap S) x u) =
      fderiv ℝ radial (x : E31) (dv u) := fun u => by
    rw [hdv]
    exact dVal_mfderiv_shellMap hι x u
  have hw : Knot.wedge (S.coframe (x : E31)) (dv (b 0)) (dv (b 1)) < 0 := by
    rw [hb0, hb1, hu₀, hu₁]
    exact hneg
  refine ⟨x, b, (ho x b).2 ?_, Prod.ext ?_ ?_⟩
  · subst hdv
    exact hw
  · refine congrArg (Bundle.TotalSpace.mk _) ((UnitBall.bijective_mfderiv_val _).1
      (hU.trans ?_))
    rw [← hu₀, ← hb0]
    exact (key _).symm
  · refine congrArg (Bundle.TotalSpace.mk _) ((UnitBall.bijective_mfderiv_val _).1
      (hU'.trans ?_))
    rw [← hu₁, ← hb1]
    exact (key _).symm

end Frames

/-- **The collar of a shell at one of its ends.**  Where the cobordism is the cylinder over `M`,
the radial coordinates are a collar of the surface in the shell. -/
theorem isCollaredAlong_radialCollar (S : Knot.LinkCobordism K K') {k : ℕ}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {a b ε s τ : ℝ}
    {γ : Fin k → ℝ → UnitBall.Pt} (hτ : a = (1 + τ) / 2) (ha : a ∈ Icc (1 / 2 : ℝ) 1)
    (hε : 0 < ε) (hs : 0 < s * b) (hrad : ∀ t ∈ Ico 0 ε, a + b * t ∈ Icc (1 / 2 : ℝ) 1)
    (hside : ∀ r ∈ Icc (1 / 2 : ℝ) 1, 0 ≤ (r - a) / b)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i))
    (hval : ∀ i t, UnitBall.val (γ i t) = a • UnitBall.sphereCurve M i t)
    (hlevel : ∀ t ∈ Ico 0 ε, ∀ x, (x, 2 * (a + b * t) - 1) ∈ S.surface ↔ x ∈ M.carrier)
    (hco : ∀ i t, S.coframe (M i t, τ) = Knot.collarCoframe (deriv (M i) t))
    (hev : ∀ᶠ t in 𝓝 τ, ∀ x ∈ M.carrier, (x, t) ∈ S.carrier)
    (T : OrientedSurface (𝓡∂ 4) UnitBall.Pt) (hT : T.carrier = shellPoint '' S.surface)
    (hframes : ∀ (x : S.surface) (Φ : ℝ × ℝ → E31) (q v w : ℝ × ℝ),
      DifferentiableAt ℝ Φ q → (∀ᶠ r in 𝓝 q, Φ r ∈ S.carrier) → Φ q = x →
      Knot.wedge (S.coframe x) (fderiv ℝ Φ q v) (fderiv ℝ Φ q w) < 0 →
      ∀ (y : UnitBall.Pt), UnitBall.val y = radial (x : E31) →
      ∀ U U' : TangentSpace (𝓡∂ 4) y,
        UnitBall.dVal y U = fderiv ℝ radial (x : E31) (fderiv ℝ Φ q v) →
        UnitBall.dVal y U' = fderiv ℝ radial (x : E31) (fderiv ℝ Φ q w) →
        ((⟨y, U⟩, ⟨y, U'⟩) : TangentBundle (𝓡∂ 4) UnitBall.Pt ×
          TangentBundle (𝓡∂ 4) UnitBall.Pt) ∈ T.frames) :
    IsCollaredAlong {q : UnitBall.Pt | 1 / 2 ≤ ‖UnitBall.val q‖}
      {q : UnitBall.Pt | ‖UnitBall.val q‖ = a} γ s T := by
  have hb : b ≠ 0 := fun h => by simp [h] at hs
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have hJ : ∀ t ∈ Ico 0 ε, 0 < a + b * t ∧ a + b * t ≤ 1 := fun t ht =>
    ⟨by linarith [(hrad t ht).1], (hrad t ht).2⟩
  have hJu : UniqueDiffOn ℝ (Ico 0 ε) := uniqueDiffOn_Ico 0 ε
  have h0 : (0 : ℝ) ∈ Ico 0 ε := left_mem_Ico.2 hε
  have hfoot : ∀ p i t, UnitBall.radialCollar a b (p, 0) = γ i t ↔
      Knot.stereoInv (M i t) = p := by
    intro p i t
    constructor
    · intro e
      have e' := congrArg UnitBall.val e
      rw [UnitBall.coe_radialCollar (q := (p, 0)) (hJ 0 h0).1.le (hJ 0 h0).2, hval, mul_zero,
        add_zero] at e'
      exact (Subtype.ext (smul_right_injective _ ha0 e')).symm
    · rintro rfl
      exact UnitBall.val_injective (by
        rw [UnitBall.coe_radialCollar (hJ 0 h0).1.le (hJ 0 h0).2, hval]
        simp [UnitBall.sphereCurve])
  refine ⟨ε, UnitBall.radialCollar a b, hε, UnitBall.contMDiffOn_radialCollar hJ,
    UnitBall.injOn_radialCollar hb hJ,
    fun q hq => UnitBall.bijective_mfderivWithin_radialCollar hb hJ hJu hq,
    ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [UnitBall.image_radialCollar fun t ht => hJ t ((mem_singleton_iff.1 ht).symm ▸ h0)]
    simp
  · rw [UnitBall.image_radialCollar hJ]
    rintro y ⟨t, ht, hy⟩
    exact (hrad t ht).1.trans_eq hy.symm
  · have hU : IsOpen {y : UnitBall.Pt | |‖UnitBall.val y‖ - a| < |b| * ε} :=
      isOpen_lt ((UnitBall.contMDiff_val.continuous.norm.sub continuous_const).abs)
        continuous_const
    have hxU : x ∈ {y : UnitBall.Pt | |‖UnitBall.val y‖ - a| < |b| * ε} := by
      rw [mem_ofPred_eq, show ‖UnitBall.val x‖ = a from hx, sub_self, abs_zero]
      exact mul_pos (abs_pos.2 hb) hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin]
      with y hy hyA
    rw [UnitBall.image_radialCollar hJ]
    refine ⟨(‖UnitBall.val y‖ - a) / b, ⟨hside _ ⟨hyA, UnitBall.norm_val_le y⟩, ?_⟩, ?_⟩
    · have := (div_lt_iff₀' (abs_pos.2 hb)).2 hy
      rw [← abs_div] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    · field_simp
      ring
  · rw [hT]
    ext y
    constructor
    · rintro ⟨hy, ⟨p, t⟩, hq, rfl⟩
      obtain ⟨x, hx, rfl⟩ :=
        (radialCollar_mem_image_iff S p (hJ t hq.2).1 (hJ t hq.2).2).1 hy
      obtain ⟨i, u, rfl⟩ := mem_iUnion.1 ((hlevel t hq.2 x).1 hx)
      exact ⟨_, ⟨hq, i, u, (hfoot _ i u).2 rfl⟩, rfl⟩
    · rintro ⟨⟨p, t⟩, ⟨hq, i, u, e⟩, rfl⟩
      exact ⟨(radialCollar_mem_image_iff S p (hJ t hq.2).1 (hJ t hq.2).2).2
        ⟨M i u, (hlevel t hq.2 _).2 (mem_iUnion.2 ⟨i, u, rfl⟩), (hfoot p i u).1 e⟩,
        mem_image_of_mem _ hq⟩
  · intro p i t e
    have hlev : (M i t, τ) ∈ S.surface := by
      have h := (hlevel 0 h0 (M i t)).2 (mem_iUnion.2 ⟨i, t, rfl⟩)
      rwa [show 2 * (a + b * 0) - 1 = τ by linarith] at h
    have hp : (Knot.stereoInv (M i t)) = p := (hfoot p i t).1 e
    refine hframes ⟨_, hlev⟩ (fun r => (M i r.1, r.2)) (t, τ) ((2 * (s * b)) • (0, 1)) (1, 0)
      ((M.contDiff_cylinderMap i).differentiable (by simp) _)
      (((continuous_snd.tendsto (t, τ)).eventually hev).mono fun r hr =>
        hr _ (mem_iUnion.2 ⟨i, r.1, rfl⟩)) rfl ?_ _ ?_ _ _ ?_ ?_
    · rw [map_smul, M.fderiv_cylinderMap_fst, M.fderiv_cylinderMap_snd, hco]
      have hv := M.deriv_ne_zero i t
      have hpos : 0 < ‖deriv (M i) t‖ ^ 2 * (s * b) :=
        mul_pos (pow_pos (norm_pos_iff.2 hv) 2) hs
      simp [Knot.wedge, Knot.collarCoframe]
      nlinarith
    · rw [hval, radial, ← hτ]
      rfl
    · rw [map_smul, map_smul, M.fderiv_cylinderMap_snd,
        fderiv_radial, map_zero, smul_zero, add_zero, smul_smul]
      rw [← e]
      refine ((UnitBall.dVal _).map_smul _ _).trans ?_
      refine (congrArg (s • ·) (UnitBall.dVal_mfderivWithin_radialCollar hJ hJu h0 0 1)).trans ?_
      rw [map_zero, smul_zero, zero_add, mul_one, smul_smul, hp]
      congr 1
      ring
    · rw [M.fderiv_cylinderMap_fst, fderiv_radial, ← hτ, zero_div,
        zero_smul, zero_add]
      refine (UnitBall.dVal_mfderiv ((hγ i).mdifferentiableAt (by simp)) _).trans ?_
      rw [show (fun u => UnitBall.val (γ i u)) = fun u => a • UnitBall.sphereCurve M i u from
        funext (hval i), mfderiv_eq_fderiv]
      change (fderiv ℝ (fun u => a • UnitBall.sphereCurve M i u) t :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (1 : ℝ) = _
      rw [← UnitBall.deriv_sphereCurve M i t]
      exact fderiv_apply_one_eq_deriv.trans ((((UnitBall.contDiff_sphereCurve M i).differentiable
        (by simp)) t).hasDerivAt.const_smul a).deriv

/-- **A cobordism in the shell.**  Every link cobordism is, in the radial coordinates, a morphism
of the unit balls with its two links: its standard form. -/
theorem exists_isStandard_unitBall (S : Knot.LinkCobordism K K') :
    ∃ f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K'),
      f.IsStandard UnitBall.retract UnitBall.retract S := by
  obtain ⟨cs, hman, hsd, hinj, hbd⟩ := S.exists_chartedSpace
  let _ := cs
  have := hman
  have hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31) := hsd.contMDiff
  obtain ⟨o, ho⟩ := Knot.exists_orientation_of_wedge_neg (S := S.carrier) (c := S.coframe)
    (F := S.surface) (fun _ hy => hy.1) hι hinj fun x => S.exists_chart' x.1 x.2.1
  have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨η, hη, htop⟩ := S.top'
  let T : OrientedSurface (𝓡∂ 4) UnitBall.Pt :=
    { carrier := range (shellMap S)
      boundary := shellMap S '' (𝓡∂ 2).boundary S.surface
      frames := {p | ∃ (s : S.surface) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ∧
        p = (⟨shellMap S s, mfderiv (𝓡∂ 2) (𝓡∂ 4) (shellMap S) s (b 0)⟩,
          ⟨shellMap S s, mfderiv (𝓡∂ 2) (𝓡∂ 4) (shellMap S) s (b 1)⟩)}
      exists_parametrization' := ⟨S.surface, _, inferInstance, inferInstance, cs, hman, o,
        shellMap S, contMDiff_shellMap hι, fun s s' h => Subtype.ext (injOn_radial
          (show -1 < (s : E31).2 by linarith [s.2.2.1]) (show -1 < (s' : E31).2 by
            linarith [s'.2.2.1])
          ((val_shellPoint s.2.2.1 s.2.2.2).symm.trans
            ((congrArg UnitBall.val h).trans (val_shellPoint s'.2.2.1 s'.2.2.2)))),
        fun s w w' h => hinj s (injective_fderiv_radial
          (show -1 < (s : E31).2 by linarith [s.2.2.1])
          (((dVal_mfderiv_shellMap hι s w).symm.trans (congrArg (UnitBall.dVal _) h)).trans
            (dVal_mfderiv_shellMap hι s w'))), rfl, rfl, rfl⟩ }
  have hcar : T.carrier = shellPoint '' S.surface :=
    (range_comp' shellPoint Subtype.val).trans (by rw [Subtype.range_coe])
  have hsub : T.carrier ⊆ (UnitBall.half '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ := by
    rw [hcar, UnitBall.compl_image_half_interior]
    rintro _ ⟨q, hq, rfl⟩
    show 1 / 2 ≤ ‖UnitBall.val (shellPoint q)‖
    rw [val_shellPoint hq.2.1 hq.2.2, norm_radial (show -1 ≤ q.2 by linarith [hq.2.1])]
    linarith [hq.2.1]
  have hlev0 : ∀ x, shellPoint (x, 0) = UnitBall.half (UnitBall.chart x) := fun x =>
    UnitBall.val_injective (by
      rw [val_shellPoint le_rfl zero_le_one, UnitBall.coe_half, radial]
      norm_num
      rfl)
  have hlev1 : ∀ x, shellPoint (x, 1) = UnitBall.chart x := fun x =>
    UnitBall.val_injective (by
      rw [val_shellPoint zero_le_one le_rfl, radial]
      norm_num
      rfl)
  have hcl : ∀ {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      (UnitBall.link L).carrier = UnitBall.chart '' L.carrier := fun L =>
    L.carrier_map UnitBall.chart UnitBall.contMDiff_chart UnitBall.chart_injective
      UnitBall.mfderiv_chart_injective
  have hbdy : T.boundary =
      (UnitBall.link K').carrier ∪ UnitBall.half '' (UnitBall.link K).carrier := by
    show shellMap S '' _ = _
    rw [hbd, hcl, hcl]
    ext y
    constructor
    · rintro ⟨⟨⟨x, t⟩, hq⟩, hl, rfl⟩
      rcases hl with hl | hl <;> obtain rfl : t = _ := hl
      · exact .inr ⟨_, ⟨x, mem_surface_levels.1.1 hq, rfl⟩, (hlev0 x).symm⟩
      · exact .inl ⟨x, mem_surface_levels.2.1 hq, (hlev1 x).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨⟨(x, 1), mem_surface_levels.2.2 hx⟩, .inr rfl, hlev1 x⟩
      · exact ⟨⟨(x, 0), mem_surface_levels.1.2 hx⟩, .inl rfl, hlev0 x⟩
  let f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K') :=
    { embedding := UnitBall.half
      contMDiff_embedding' := UnitBall.contMDiff_half
      injective_embedding' := UnitBall.half_injective
      preserves_embedding' := UnitBall.preserves_half
      range_subset_interior' := UnitBall.range_half_subset
      surface := T
      surface_subset' := hsub
      boundary_eq' := hbdy
      collar_outer' := by
        rw [UnitBall.compl_image_half_interior,
          show (𝓡∂ 4).boundary (BallLink.unitBall K').space = _ from
            Set.ext UnitBall.isBoundaryPoint_iff]
        refine isCollaredAlong_radialCollar S (M := K') (a := 1) (b := -(1 / 2))
          (ε := min 1 η) (τ := 1) (by norm_num) (by norm_num) (lt_min one_pos hη) (by norm_num)
          (fun t ht => ⟨by linarith [ht.2, min_le_left (1 : ℝ) η], by linarith [ht.1]⟩)
          (fun r hr => div_nonneg_of_nonpos (by linarith [hr.2]) (by norm_num))
          (fun i => (UnitBall.link K').contMDiff i) (fun i t => by rw [one_smul]; rfl)
          (fun t ht x => ?_) (fun i t => (htop 1 (by linarith)).2 i t)
          ((eventually_gt_nhds (show 1 - η < (1 : ℝ) by linarith)).mono
            fun t ht x hx => ((htop t ht).1 x).2 hx) T hcar
          fun x Φ q v w hΦ hev hx hneg y hy U U' hU hU' =>
            exists_basis_shellMap hι hinj ho hΦ hev hx hneg hy hU hU'
        have h1 := ht.2.trans_le (min_le_left 1 η)
        have h2 := ht.2.trans_le (min_le_right 1 η)
        have h3 := ht.1
        exact (and_iff_left ⟨by linarith, by linarith⟩).trans ((htop _ (by linarith)).1 x)
      collar_inner' := by
        rw [UnitBall.compl_image_half_interior,
          show UnitBall.half '' (𝓡∂ 4).boundary (BallLink.unitBall K).space = _ from
            UnitBall.image_half_boundary]
        refine isCollaredAlong_radialCollar S (M := K) (a := 1 / 2) (b := 1 / 2)
          (ε := min 1 ε) (τ := 0) (by norm_num) (by norm_num) (lt_min one_pos hε) (by norm_num)
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, min_le_left (1 : ℝ) ε]⟩)
          (fun r hr => div_nonneg (by linarith [hr.1]) (by norm_num))
          (fun i => UnitBall.contMDiff_half.comp ((UnitBall.link K).contMDiff i))
          (fun _ _ => UnitBall.coe_half _)
          (fun t ht x => ?_) (fun i t => (hbot 0 hε).2 i t)
          ((eventually_lt_nhds hε).mono fun t ht x hx => ((hbot t ht).1 x).2 hx) T hcar
          fun x Φ q v w hΦ hev hx hneg y hy U U' hU hU' =>
            exists_basis_shellMap hι hinj ho hΦ hev hx hneg hy hU hU'
        have h1 := ht.2.trans_le (min_le_left 1 ε)
        have h2 := ht.2.trans_le (min_le_right 1 ε)
        have h3 := ht.1
        exact (and_iff_left ⟨by linarith, by linarith⟩).trans ((hbot _ (by linarith)).1 x) }
  -- membership in radial coordinates
  have hmem : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ t ∈ Icc (0 : ℝ) 1,
      UnitBall.retract (((1 + t) / 2) • (p : EuclideanSpace ℝ (Fin 4))) ∈ T.carrier ↔
        ∃ x, (x, t) ∈ S.surface ∧ Knot.stereoInv x = p := fun p t ht => by
    rw [← BallCobordism.radialCollar_half (p, t), hcar,
      radialCollar_mem_image_iff S p (by linarith [ht.1]) (by linarith [ht.2]),
      show 2 * (1 / 2 + 1 / 2 * t) - 1 = t by ring]
  refine ⟨f, UnitBall.isBallParametrization_pt, UnitBall.isBallParametrization_pt,
    fun x hx => ?_, ?_, ⟨Knot.spherePole, ⟨Knot.contMDiff_stereoInv,
      Knot.stereoInv_injective, Knot.range_stereoInv_eq_compl_pole, Knot.preserves_stereoInv⟩,
      fun t ht => ?_⟩, fun i s => ?_, fun i s => ?_, fun x t ht => ?_,
    fun V φ hφ v hv ht => ?_⟩
  · show UnitBall.half (UnitBall.retract x) = _
    rw [UnitBall.half, UnitBall.coe_retract (mem_closedBall_zero_iff.1 hx)]
  · rw [← funext BallCobordism.radialCollar_half]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := UnitBall.shell_props
    refine ⟨h1, h2, h3, h4, h5, h6, min ε η, lt_min hε hη, fun p t ht => ⟨fun hlt => ?_,
      fun hgt => ?_⟩⟩
    · have h := hmem p t ht
      rw [← BallCobordism.radialCollar_half (p, t)] at h
      refine h.trans ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨UnitBall.chart x, (hcl K).ge ⟨x, ((hbot t (hlt.trans_le (min_le_left _ _))).1 x).1
          hx.1, rfl⟩, ?_⟩
        rw [← shellPoint_eq_radialCollar]
        exact (hlev0 x).symm
      · rintro ⟨y, hy, e⟩
        obtain ⟨x, hx, rfl⟩ := (hcl K).le hy
        refine ⟨x, ⟨((hbot t (hlt.trans_le (min_le_left _ _))).1 x).2 hx, ht⟩, ?_⟩
        have e' : UnitBall.shell (Knot.stereoInv x, 0) = UnitBall.shell (p, 0) := by
          refine Eq.trans ?_ e
          show _ = UnitBall.half (UnitBall.chart x)
          rw [← hlev0 x, shellPoint_eq_radialCollar]
          rfl
        exact congrArg Prod.fst (h2 ⟨mem_univ _, le_rfl, zero_le_one⟩
          ⟨mem_univ _, le_rfl, zero_le_one⟩ e')
    · have h := hmem p t ht
      rw [← BallCobordism.radialCollar_half (p, t)] at h
      have hgt' : 1 - η < t := by linarith [min_le_right ε η]
      refine h.trans ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        refine (hcl K').ge ⟨x, ((htop t hgt').1 x).1 hx.1, ?_⟩
        rw [← shellPoint_eq_radialCollar]
        exact (hlev1 x).symm
      · intro e
        obtain ⟨x, hx, e⟩ := (hcl K').le e
        refine ⟨x, ⟨((htop t hgt').1 x).2 hx, ht⟩, ?_⟩
        have e' : UnitBall.shell (Knot.stereoInv x, 1) = UnitBall.shell (p, 1) := by
          refine Eq.trans ?_ e
          rw [← hlev1 x, shellPoint_eq_radialCollar]
          rfl
        exact congrArg Prod.fst (h2 ⟨mem_univ _, zero_le_one, le_rfl⟩
          ⟨mem_univ _, zero_le_one, le_rfl⟩ e')
  · show _ ∉ T.carrier
    rw [hmem _ t ht]
    rintro ⟨x, -, hx⟩
    exact Knot.range_stereoInv_eq_compl_pole.le ⟨x, hx⟩ rfl
  · exact hlev0 (K i s)
  · exact hlev1 (K' i s)
  · refine Iff.trans ⟨fun h => ⟨x, ⟨h, ht⟩, rfl⟩, ?_⟩ (hmem _ t ht).symm
    rintro ⟨x', hx', e⟩
    obtain rfl := Knot.stereoInv_injective e
    exact hx'.1
  · intro F
    have hφd : DifferentiableAt ℝ φ v := hφ.differentiableAt hv
    have hev : ∀ᶠ r in 𝓝 v, φ r ∈ S.carrier := by
      obtain ⟨U, -, hU⟩ := hφ.2.2.2.1 V subset_rfl hφ.1
      exact (hφ.1.eventually_mem hv).mono fun r hr =>
        (hU ▸ mem_image_of_mem φ hr : φ r ∈ S.carrier ∩ U).1
    let s : S.surface := ⟨φ v, hev.self_of_nhds, ht.1.le, ht.2.le⟩
    have hO : IsOpen {r | r ∈ V ∧ (φ r).2 ∈ Ioo (0 : ℝ) 1} :=
      (continuous_snd.comp_continuousOn hφ.2.1.continuousOn).isOpen_inter_preimage hφ.1 isOpen_Ioo
    have hFd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v :=
      ((UnitBall.contMDiffOn_retract.comp
        (contDiff_radial.comp_contDiffOn (hφ.2.1.mono
          (show {r | r ∈ V ∧ (φ r).2 ∈ Ioo (0 : ℝ) 1} ⊆ V from fun r hr => hr.1))).contMDiffOn
        fun r hr => radial_mem_closedBall hr.2.1.le hr.2.2.le) v ⟨hv, ht⟩ |>.contMDiffAt
          (hO.mem_nhds ⟨hv, ht⟩)).mdifferentiableAt (by simp)
    have hdF : ∀ e, UnitBall.dVal (F v) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v e) =
        fderiv ℝ radial (φ v) (fderiv ℝ φ v e) := fun e => by
      refine (UnitBall.dVal_mfderiv hFd e).trans ?_
      rw [(show (fun w => UnitBall.val (F w)) =ᶠ[𝓝 v] radial ∘ φ from
        Filter.eventually_of_mem (hO.mem_nhds ⟨hv, ht⟩)
          fun r hr => val_shellPoint hr.2.1.le hr.2.2.le).mfderiv_eq, mfderiv_eq_fderiv,
        fderiv_comp v (contDiff_radial.differentiable (by simp) _) hφd]
      rfl
    refine exists_basis_shellMap hι hinj ho (x := s) hφd hev rfl ?_
      (val_shellPoint ht.1.le ht.2.le) (hdF _) (hdF _)
    have hp := hφ.2.2.2.2 v hv
    simp only [Knot.wedge] at hp ⊢
    linarith

end FloerLinks.Ball

end

/-
The part of a ribbon diagram over a surface in a cube round a coupon.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Cube
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Picture
import Canon.Lemmas.RibbonGraph.Surface.CubeMap
import Canon.Lemmas.RibbonGraph.Surface.Generic.Legs
import Canon.Lemmas.RibbonGraph.Surface.LegDirection
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch

/-!
# A coupon and its legs seen in a cube

An embedded cube over a surface has a smooth left inverse, defined on the whole thickened surface.
It carries curves, squares and framings near the cube to curves, squares and framings in space.

Let the cube contain a coupon of a ribbon diagram and initial pieces of its legs, which leave the
cube through its bottom and top face, and nothing else of the diagram. Read through the cube, the
coupon and these pieces form a ribbon diagram of the cube.

## Main definitions

* `FurtherNotions.CouponCube.pullDeriv`: the differential of a map to space.
* `FurtherNotions.CouponCube.IsCubeInverse`: smooth left inverses of a cube.
* `FurtherNotions.CouponCube.legTime`: the parameter of a ribbon at a parameter of its piece.
* `FurtherNotions.CouponCube.IsView`: the diagram meets the cube in this way.

## Main results

* `FurtherNotions.CouponCube.exists_isCubeInverse`: the left inverse.
* `FurtherNotions.CouponCube.contDiff_pullDeriv`: it carries smooth framings to smooth framings.
* `FurtherNotions.CouponCube.IsView.isPicture`: the diagram of the cube.
* `FurtherNotions.CouponCube.IsView.figure_inside`: it is the part of the diagram in the cube.
-/

open Set Function Filter Bundle TopologicalSpace RibbonGraphB CategoryTheory MonoidalCategory
open RibbonDiagramB
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.CouponCube

/-! ### Left inverses of embedded cubes -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The differential at `q` of a map from `M × ℝ` to space, on tangent vectors of `M × ℝ` written
as triples. -/
def pullDeriv (Θ : M × ℝ → ℝ × ℝ × ℝ) (q : M × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) Θ q :
    (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ).comp
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chain rule for a map to `M × ℝ` followed by a map to space. -/
theorem fderiv_comp_space {Θ : M × ℝ → ℝ × ℝ × ℝ} {f : F → M × ℝ} {x : F}
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) Θ (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) f x) (w : F) :
    fderiv ℝ (fun y => Θ (f y)) x w = pullDeriv Θ (f x) (spaceDeriv f x w) := by
  rw [spaceDeriv_eq_mfderiv hf, ← mfderiv_eq_fderiv]
  exact (mfderiv_comp_apply x hΘ hf w).trans
    (congrArg (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) Θ (f x))
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm_apply_apply _).symm)

/-- The map `Θ` to space is smooth and a left inverse of the cube `ε`, also near the cube. -/
structure IsCubeInverse (ε : ℝ × ℝ × ℝ → M × ℝ) (Θ : M × ℝ → ℝ × ℝ × ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Θ
  left : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ z in 𝓝 x, Θ (ε z) = z

namespace IsCubeInverse

variable {U : Opens M} {ε : ℝ × ℝ × ℝ → M × ℝ} {Θ : M × ℝ → ℝ × ℝ × ℝ} (h : IsCubeInverse ε Θ)
  (hε : IsSurfaceCube U ε) {x : ℝ × ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
include h hε hx

/-- The differential of the left inverse is a left inverse of the differential of the cube. -/
theorem pullDeriv_spaceDeriv (w : ℝ × ℝ × ℝ) : pullDeriv Θ (ε x) (spaceDeriv ε x w) = w := by
  rw [← fderiv_comp_space (h.contMDiff.mdifferentiableAt (by simp))
    (hε.contMDiff.mdifferentiableAt (by simp)),
    Filter.EventuallyEq.fderiv_eq (f₁ := fun z => Θ (ε z)) (f := id) (h.left x hx), fderiv_id]
  rfl

/-- The differential of the left inverse is an inverse of the differential of the cube. -/
theorem spaceDeriv_pullDeriv (v : ℝ × ℝ × ℝ) : spaceDeriv ε x (pullDeriv Θ (ε x) v) = v := by
  obtain ⟨L, hL⟩ := exists_spaceDerivCLM ε x
  have hinj : Injective L := injective_of_det3_pos L (by
    rw [hL, hL, hL]
    exact (hε.2.2.2 x hx).2.2)
  obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj v
  exact (congrArg (spaceDeriv ε x) ((congrArg (pullDeriv Θ (ε x)) (hL w)).trans
    (h.pullDeriv_spaceDeriv hε hx w))).trans (hL w).symm

/-- The left inverse keeps the orientation of space at the points of the cube. -/
theorem det3_pullDeriv_pos : 0 < det3 (pullDeriv Θ (ε x) (1, 0, 0)) (pullDeriv Θ (ε x) (0, 1, 0))
    (pullDeriv Θ (ε x) (0, 0, 1)) := by
  have h1 := det3_map (pullDeriv Θ (ε x)) (spaceDeriv ε x (1, 0, 0)) (spaceDeriv ε x (0, 1, 0))
    (spaceDeriv ε x (0, 0, 1))
  simp only [h.pullDeriv_spaceDeriv hε hx] at h1
  exact pos_of_mul_pos_left (by rw [← h1]; norm_num [det3]) (hε.2.2.2 x hx).2.2.le

end IsCubeInverse

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- A smooth map to space carries smooth vectors along a map to `M × ℝ` to smooth vectors. -/
theorem contDiff_pullDeriv {Θ : M × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Θ)
    {f : F → M × ℝ} {n : F → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ fun z => (f z).2)
    (hn : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun z =>
      (⟨(f z).1, ((n z).1, (n z).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
    (hn3 : ContDiff ℝ ∞ fun z => (n z).2.2) :
    ContDiff ℝ ∞ fun z => pullDeriv Θ (f z) (n z) := by
  have hline : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ).tangent ∞
      (fun z => (⟨(f z).2, (n z).2.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro z
    rw [contMDiffAt_totalSpace]
    refine ⟨hf.contMDiff.contMDiffAt, ?_⟩
    simp only [TangentBundle.trivializationAt_apply, mfld_simps]
    simpa [chartAt_self_eq] using hn3.contMDiff.contMDiffAt
  have hlift : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun z => (⟨f z, (((n z).1, (n z).2.1), (n z).2.2)⟩ :
        TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ × ℝ)) (M := M) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ)).comp (hn.prodMk hline)
  exact contMDiff_iff_contDiff.1
    ((contMDiff_snd_tangentBundle_modelSpace (I := 𝓘(ℝ, ℝ × ℝ × ℝ))).comp
      ((hΘ.contMDiff_tangentMap le_rfl).comp hlift))

/-- **An embedded cube has a smooth left inverse**, defined on the whole thickened surface. -/
theorem exists_isCubeInverse [T2Space M] {U : Opens M} {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : IsSurfaceCube U ε) : ∃ Θ, IsCubeInverse ε Θ := by
  have hloc : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∃ O : Set (ℝ × ℝ × ℝ), IsOpen O ∧ x ∈ O ∧ InjOn ε O ∧
      ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ ε z := by
    intro x hx
    obtain ⟨Φ, hxΦ, hΦ⟩ := hε.isLocalDiffeomorphAt hx
    exact ⟨Φ.source, Φ.open_source, hxΦ, fun a ha b hb h => Φ.injOn ha hb
      ((hΦ ha).symm.trans (h.trans (hΦ hb))), fun z hz => ⟨Φ, hz, hΦ⟩⟩
  obtain ⟨V₀, hV₀, hKV₀, hinj₀⟩ := hε.2.2.1.exists_isOpen_superset isCompact_Icc
    (fun x _ => hε.contMDiff.continuous.continuousAt) fun x hx => by
      obtain ⟨O, hO, hxO, hi, -⟩ := hloc x hx
      exact ⟨O, hO.mem_nhds hxO, hi⟩
  choose O hO hxO _ hOd using hloc
  set V : Set (ℝ × ℝ × ℝ) := V₀ ∩ ⋃ x, ⋃ hx, O x hx with hV
  have hVo : IsOpen V := hV₀.inter (isOpen_iUnion fun x => isOpen_iUnion fun hx => hO x hx)
  have hKV : Icc 0 1 ⊆ V := fun x hx => ⟨hKV₀ hx, mem_iUnion₂.2 ⟨x, hx, hxO x hx⟩⟩
  have hVi : InjOn ε V := hinj₀.mono inter_subset_left
  have hVd : ∀ z ∈ V,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ ε z := fun z hz => by
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 hz.2
    exact hOd x hx z h
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCV, hχ0⟩ := Manifold.exists_contDiff_eq_one_near isCompact_Icc
    hVo hKV
  have hVim : IsOpen (ε '' V) := Manifold.isOpen_image_of_isLocalDiffeomorphAt hVo hVd
  have hCim : IsClosed (ε '' C) := (hC.image hε.contMDiff.continuous).isClosed
  classical
  refine ⟨fun y => if y ∈ ε '' V then χ (invFunOn ε V y) • invFunOn ε V y else 0, fun y => ?_,
    fun x hx => ?_⟩
  · by_cases hy : y ∈ ε '' V
    · obtain ⟨z, hz, rfl⟩ := hy
      have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn hVo hVi hz (hVd z hz)).contMDiffAt
      refine ((hχ.contMDiff.contMDiffAt.comp _ h1).smul h1).congr_of_eventuallyEq ?_
      filter_upwards [hVim.mem_nhds ⟨z, hz, rfl⟩] with y hy
      exact if_pos hy
    · refine (contMDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hCim.isOpen_compl.mem_nhds fun h => hy (image_mono hCV h)] with z hz
      split_ifs with h
      · obtain ⟨v, hv, rfl⟩ := h
        rw [hVi.leftInvOn_invFunOn hv, hχ0 v fun h => hz ⟨v, h, rfl⟩, zero_smul]
      · rfl
  · filter_upwards [hVo.mem_nhds (hKV hx), hχ1.filter_mono (nhds_le_nhdsSet hx)] with z hz hz1
    rw [if_pos ⟨z, hz, rfl⟩, hVi.leftInvOn_invFunOn hz, hz1, one_smul]

end

section

/-! ### Distances from an end -/

/-- An end has distance zero from itself. -/
theorem fromEnd_level (e : Bool) : fromEnd e (level e) = 0 := by
  cases e <;> simp [fromEnd, level, outward]

/-- The other end has distance one. -/
theorem fromEnd_level_not (e : Bool) : fromEnd e (level !e) = 1 := by
  cases e <;> simp [fromEnd, level, outward]

/-- The point at distance zero from an end is the end. -/
theorem fromEnd_zero (e : Bool) : fromEnd e 0 = level e := by
  simp [fromEnd]

/-- The points at distances between `0` and `1` from an end lie in the unit interval. -/
theorem fromEnd_mem (e : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : fromEnd e u ∈ Icc (0 : ℝ) 1 := by
  cases e
  · simpa [fromEnd, level, outward] using hu
  · simp only [fromEnd, level, outward, if_true, mem_Icc]
    constructor <;> linarith [hu.1, hu.2]

/-- The point at the distance `s` from an end differs from it by `|s|`. -/
theorem abs_fromEnd_sub (e : Bool) (s : ℝ) : |fromEnd e s - level e| = |s| := by
  cases e <;> simp [fromEnd, outward]

/-- Points at different distances from an end are different. -/
theorem fromEnd_injective (e : Bool) : Function.Injective (fromEnd e) := fun s s' h => by
  cases e <;> simpa [fromEnd, outward] using h

/-- The derivative of the point at a given distance is the negative of the outward direction. -/
theorem hasDerivAt_fromEnd (e : Bool) (u : ℝ) : HasDerivAt (fromEnd e) (-outward e) u := by
  have h := ((hasDerivAt_id u).const_mul (outward e)).const_sub (level e)
  rw [mul_one] at h
  exact h

/-- The point at a given distance from an end depends smoothly on the distance. -/
theorem contDiff_fromEnd (e : Bool) : ContDiff ℝ ∞ (fromEnd e) :=
  contDiff_const.sub (contDiff_const.mul contDiff_id)

/-- Two points near the two ends of the unit interval are different. -/
theorem eq_of_fromEnd_eq {e e' : Bool} {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 2))
    (hs' : s' ∈ Ico (0 : ℝ) (1 / 2)) (h : fromEnd e s = fromEnd e' s') : e = e' ∧ s = s' := by
  have h1 : e = e' := by
    cases e <;> cases e' <;> simp only [fromEnd, level, outward, if_true, Bool.false_eq_true,
      if_false] at h ⊢ <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  subst h1
  exact ⟨rfl, fromEnd_injective e h⟩

/-! ### The pieces of the legs -/

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : RibbonGraphB} (x : Γ.Colouring C) (c : Fin Γ.coupons)

/-- The parameter of a ribbon at the parameter `u` of its initial piece of length `m`; the pieces
run upwards, from the bottom face to the coupon or from the coupon to the top face. -/
def legTime (p : Leg (legRow x c false) (legRow x c true)) (m u : ℝ) : ℝ :=
  fromEnd (legBase x c p).2 (m * fromEnd p.isLeft u)

/-- The sign of the direction in which a piece runs through its ribbon. -/
def legSign (p : Leg (legRow x c false) (legRow x c true)) : ℝ :=
  outward (legBase x c p).2 * outward p.isLeft

/-- The sign of the direction of a piece has square one. -/
theorem legSign_mul_self (p : Leg (legRow x c false) (legRow x c true)) :
    legSign x c p * legSign x c p = 1 := by
  unfold legSign
  cases (legBase x c p).2 <;> cases p.isLeft <;> simp [outward]

/-- The direction of an entry of the rows is that of its ribbon, seen along the piece. -/
theorem outward_legDir (p : Leg (legRow x c false) (legRow x c true)) :
    outward (legDir p) * legSign x c p = outward (Γ.dir (legBase x c p).1) := by
  rw [legDir_eq, upward, legSign]
  cases (legBase x c p).2 <;> cases p.isLeft <;> cases Γ.dir (legBase x c p).1 <;> simp [outward]

/-- The colour of the coupon as a morphism between the objects of the rows of its legs. -/
def legsColour : tensorList (endObjs (legRow x c false)) ⟶ tensorList (endObjs (legRow x c true)) :=
  eqToHom (tensorList_endObjs_legRow x c false) ≫ x.coupon c ≫
    eqToHom (tensorList_endObjs_legRow x c true).symm

variable {x c} {m : ℝ} (p : Leg (legRow x c false) (legRow x c true))

/-- A piece runs through its ribbon at the speed `m`, in the direction given by its sign. -/
theorem hasDerivAt_legTime (m u : ℝ) : HasDerivAt (legTime x c p m) (m * legSign x c p) u := by
  have h := (hasDerivAt_fromEnd (legBase x c p).2 (m * fromEnd p.isLeft u)).comp u
    ((hasDerivAt_fromEnd p.isLeft u).const_mul m)
  refine h.congr_deriv ?_
  rw [legSign]
  ring

/-- The parameter of a piece is smooth. -/
theorem contDiff_legTime (m : ℝ) : ContDiff ℝ ∞ (legTime x c p m) :=
  (contDiff_fromEnd _).comp (contDiff_const.mul (contDiff_fromEnd _))

/-- At the coupon a piece has the parameter of the end of its ribbon there. -/
theorem legTime_attached (m : ℝ) : legTime x c p m (level p.isLeft) = level (legBase x c p).2 := by
  rw [legTime, fromEnd_level, mul_zero, fromEnd_zero]

/-- At the face of the cube a piece has the parameter at the distance `m` from this end. -/
theorem legTime_free (m : ℝ) :
    legTime x c p m (level !p.isLeft) = fromEnd (legBase x c p).2 m := by
  rw [legTime, fromEnd_level_not, mul_one]

/-- The distance of a point of a piece from the end of its ribbon at the coupon is `m` times its
distance in the piece. -/
theorem abs_legTime_sub (hm : 0 ≤ m) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |legTime x c p m u - level (legBase x c p).2| = m * fromEnd p.isLeft u := by
  rw [legTime, abs_fromEnd_sub, abs_of_nonneg (mul_nonneg hm (fromEnd_mem _ hu).1)]

/-- Distances in a piece shorter than half of its ribbon are less than one half. -/
theorem mul_fromEnd_mem (hm : m ∈ Ioo (0 : ℝ) (1 / 2)) (e : Bool) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : m * fromEnd e u ∈ Ico (0 : ℝ) (1 / 2) := by
  obtain ⟨h0, h1⟩ := fromEnd_mem e hu
  exact ⟨mul_nonneg hm.1.le h0, (mul_le_of_le_one_right hm.1.le h1).trans_lt hm.2⟩

/-- The parameters of a piece lie in the unit interval. -/
theorem legTime_mem (hm : m ∈ Ioo (0 : ℝ) (1 / 2)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    legTime x c p m u ∈ Icc (0 : ℝ) 1 := by
  have h := mul_fromEnd_mem hm p.isLeft hu
  exact fromEnd_mem _ ⟨h.1, by linarith [h.2]⟩

/-- The free ends of the pieces lie on the boundary of the cube. -/
theorem free_mem (x : Γ.Colouring C) (c : Fin Γ.coupons)
    (p : Leg (legRow x c false) (legRow x c true)) :
    (1 / 2, legPlace x c p, level !p.isLeft) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have h1 := legPlace_mem x c p
  have h2 := level_mem_Icc (!p.isLeft)
  exact ⟨⟨by norm_num, h1.1.le, h2.1⟩, by norm_num, h1.2.le, h2.2⟩

/-- The pieces of the legs do not overlap. -/
theorem eq_of_legTime_eq {p q : Leg (legRow x c false) (legRow x c true)} {m m' : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) (1 / 2)) (hm' : m' ∈ Ioo (0 : ℝ) (1 / 2)) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (h1 : (legBase x c p).1 = (legBase x c q).1) (h2 : legTime x c p m u = legTime x c q m' u') :
    p = q ∧ m * fromEnd p.isLeft u = m' * fromEnd q.isLeft u' := by
  obtain ⟨h3, h4⟩ := eq_of_fromEnd_eq (mul_fromEnd_mem hm _ hu) (mul_fromEnd_mem hm' _ hu') h2
  exact ⟨legBase_injective x c (Prod.ext h1 h3), h4⟩

end Legs

/-! ### The view -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

section Read

variable (Θ : M × ℝ → ℝ × ℝ × ℝ) {Γ : RibbonGraphB} (x : Γ.Colouring C) (c : Fin Γ.coupons)
  (γ : Fin Γ.ribbons → ℝ → M × ℝ) (ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ)
  (m : Leg (legRow x c false) (legRow x c true) → ℝ)
  (a d : Leg (legRow x c false) (legRow x c true) → ℝ → ℝ)

/-- The curves of the pieces of the legs, read through the map `Θ` to space. -/
def viewCurve (p : Leg (legRow x c false) (legRow x c true)) (u : ℝ) : ℝ × ℝ × ℝ :=
  Θ (γ (legBase x c p).1 (legTime x c p (m p) u))

/-- The framings of the pieces of the legs, read through the map `Θ` to space, stretched by `a` and
moved by a multiple `d` of the velocity. -/
def viewFrame (p : Leg (legRow x c false) (legRow x c true)) (u : ℝ) : ℝ × ℝ × ℝ :=
  a p u • pullDeriv Θ (γ (legBase x c p).1 (legTime x c p (m p) u))
    (ν (legBase x c p).1 (legTime x c p (m p) u)) + d p u • deriv (viewCurve Θ x c γ m p) u

end Read

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The velocity of a curve of the view. -/
theorem deriv_viewCurve {D : SurfaceDiagram U A B} {c : Fin D.graph.coupons}
    {ε : ℝ × ℝ × ℝ → M × ℝ} {Θ : M × ℝ → ℝ × ℝ × ℝ} (hΘ : IsCubeInverse ε Θ)
    {m : Leg (legRow D.colouring c false) (legRow D.colouring c true) → ℝ} (p) (u : ℝ) :
    deriv (viewCurve Θ D.colouring c D.strand m p) u =
      (m p * legSign D.colouring c p) • pullDeriv Θ
        (D.strand (legBase D.colouring c p).1 (legTime D.colouring c p (m p) u))
        (spaceDeriv (D.strand (legBase D.colouring c p).1)
          (legTime D.colouring c p (m p) u) 1) := by
  have h1 := (hasDerivAt_legTime p (m p) u).hasFDerivAt
  have h2 := (D.contMDiff_strand (legBase D.colouring c p).1).mdifferentiableAt (n := ∞)
    (x := legTime D.colouring c p (m p) u) (by simp)
  rw [← fderiv_apply_one_eq_deriv]
  refine (fderiv_comp_space (f := fun u => D.strand (legBase D.colouring c p).1
    (legTime D.colouring c p (m p) u)) (hΘ.contMDiff.mdifferentiableAt (by simp))
    (h2.comp u h1.hasMFDerivAt.mdifferentiableAt) 1).trans ?_
  rw [spaceDeriv_comp h2 h1, ← map_smul, ← spaceDeriv_smul]
  simp

/-- The cube `ε` with the left inverse `Θ` meets the diagram `D` in the coupon `c`, which lies in
its interior and climbs in it, and in initial pieces of the legs of `c`, of the lengths `m`, which
run to the points of their rows on the bottom and the top face and are vertical there, with the
standard framing up to the numbers `a` and `d`. -/
structure IsView (D : SurfaceDiagram U A B) (c : Fin D.graph.coupons) (ε : ℝ × ℝ × ℝ → M × ℝ)
    (Θ : M × ℝ → ℝ × ℝ × ℝ)
    (m : Leg (legRow D.colouring c false) (legRow D.colouring c true) → ℝ)
    (a d : Leg (legRow D.colouring c false) (legRow D.colouring c true) → ℝ → ℝ) : Prop where
  isSurfaceCube : IsSurfaceCube U ε
  isCubeInverse : IsCubeInverse ε Θ
  length_mem : ∀ p, m p ∈ Ioo (0 : ℝ) (1 / 2)
  contDiff_left : ∀ p, ContDiff ℝ ∞ (a p)
  contDiff_right : ∀ p, ContDiff ℝ ∞ (d p)
  pos : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, 0 < a p u
  plaque_mem : ∀ q ∈ unitSquare, D.plaque c q ∈ ε '' openCube
  upward : ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Θ (D.plaque c q)) q (0, 1)).2.2
  plaque_notMem : ∀ c', c' ≠ c → ∀ q ∈ unitSquare, D.plaque c' q ∉ ε '' Icc 0 1
  strand_mem : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, u ≠ level (!p.isLeft) →
    D.strand (legBase D.colouring c p).1 (legTime D.colouring c p (m p) u) ∈ ε '' openCube
  strand_free : ∀ p, D.strand (legBase D.colouring c p).1
    (legTime D.colouring c p (m p) (level !p.isLeft)) =
      ε (1 / 2, legPlace D.colouring c p, level !p.isLeft)
  strand_notMem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ ε '' Icc 0 1 →
    ∃ p, ∃ u ∈ Icc (0 : ℝ) 1, (legBase D.colouring c p).1 = r ∧
      legTime D.colouring c p (m p) u = s
  vertical : ∀ p, ∀ᶠ u in 𝓝[Icc 0 1] (level !p.isLeft),
    (viewCurve Θ D.colouring c D.strand m p u).1 = 1 / 2 ∧
      (viewCurve Θ D.colouring c D.strand m p u).2.1 = legPlace D.colouring c p ∧
        viewFrame Θ D.colouring c D.strand D.framing m a d p u = (1, 0, 0)

namespace IsView

variable {D : SurfaceDiagram U A B} {c : Fin D.graph.coupons} {ε : ℝ × ℝ × ℝ → M × ℝ}
  {Θ : M × ℝ → ℝ × ℝ × ℝ}
  {m : Leg (legRow D.colouring c false) (legRow D.colouring c true) → ℝ}
  {a d : Leg (legRow D.colouring c false) (legRow D.colouring c true) → ℝ → ℝ}
  (h : IsView D c ε Θ m a d)
include h

/-- The pieces of the legs lie in the closed cube. -/
theorem exists_mem (p) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ∃ z ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    ε z = D.strand (legBase D.colouring c p).1 (legTime D.colouring c p (m p) u) := by
  by_cases hu' : u = level (!p.isLeft)
  · subst hu'
    exact ⟨_, free_mem D.colouring c p, (h.strand_free p).symm⟩
  · obtain ⟨z, hz, e⟩ := h.strand_mem p u hu hu'
    exact ⟨z, openCube_subset_Icc hz, e⟩

/-- A point of the closed cube is found again from its image. -/
theorem inverse_apply {z : ℝ × ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : Θ (ε z) = z :=
  (h.isCubeInverse.left z hz).self_of_nhds

/-- The cube carries the curves of the view to the pieces of the legs. -/
theorem apply_viewCurve (p) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    viewCurve Θ D.colouring c D.strand m p u ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
      ε (viewCurve Θ D.colouring c D.strand m p u) =
        D.strand (legBase D.colouring c p).1 (legTime D.colouring c p (m p) u) := by
  obtain ⟨z, hz, e⟩ := h.exists_mem p hu
  rw [viewCurve, ← e, h.inverse_apply hz]
  exact ⟨hz, rfl⟩

/-- The cube carries the square of the view to the coupon. -/
theorem apply_viewSquare {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Θ (D.plaque c q) ∈ openCube ∧ ε (Θ (D.plaque c q)) = D.plaque c q := by
  obtain ⟨z, hz, e⟩ := h.plaque_mem q hq
  rw [← e, h.inverse_apply (openCube_subset_Icc hz)]
  exact ⟨hz, rfl⟩

/-- The differential of the square of the view. -/
theorem fderiv_viewSquare (q w : ℝ × ℝ) : fderiv ℝ (fun q => Θ (D.plaque c q)) q w =
    pullDeriv Θ (D.plaque c q) (spaceDeriv (D.plaque c) q w) :=
  fderiv_comp_space (h.isCubeInverse.contMDiff.mdifferentiableAt (by simp))
    ((D.contMDiff_plaque c).mdifferentiableAt (by simp)) w

/-- The differential of the left inverse is injective at the points of the cube. -/
theorem injective_pullDeriv {z : ℝ × ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    Injective (pullDeriv Θ (ε z)) :=
  injective_of_det3_pos _ (h.isCubeInverse.det3_pullDeriv_pos h.isSurfaceCube hz)

/-- The curves of the view are attached to its square as the legs to the coupon. -/
theorem isLegAt_view (p) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hleg : IsSurfaceLegAt (D.strand (legBase D.colouring c p).1)
      (D.framing (legBase D.colouring c p).1) (D.plaque c) (legBase D.colouring c p).2
      (!p.isLeft) y) :
    IsLegAt (viewCurve Θ D.colouring c D.strand m p)
      (viewFrame Θ D.colouring c D.strand D.framing m a d p) (fun q => Θ (D.plaque c q)) p.isLeft
      (!p.isLeft) y := by
  obtain ⟨h1, ⟨α, β, hβ, h2⟩, h3⟩ := hleg
  have hq : (y, level !p.isLeft) ∈ unitSquare := ⟨⟨hy.1.le, hy.2.le⟩, level_mem_Icc _⟩
  obtain ⟨hz, hz'⟩ := h.apply_viewSquare hq
  have ho : ∀ e : Bool, outward e * outward e = 1 := fun e => by cases e <;> simp [outward]
  have hv := deriv_viewCurve h.isCubeInverse (m := m) p (level p.isLeft)
  rw [legTime_attached, h1] at hv
  have h4 : spaceDeriv (D.strand (legBase D.colouring c p).1)
      (level (legBase D.colouring c p).2) 1 = -outward (legBase D.colouring c p).2 •
        (α • spaceDeriv (D.plaque c) (y, level !p.isLeft) (1, 0) +
          (β * outward !p.isLeft) • spaceDeriv (D.plaque c) (y, level !p.isLeft) (0, 1)) := by
    rw [← h2, smul_smul, neg_mul_neg, ho, one_smul]
  refine ⟨?_, ⟨m p * α, m p * β, mul_pos (h.length_mem p).1 hβ, ?_⟩, ?_⟩
  · rw [viewCurve, legTime_attached, h1]
  · rw [hv, h4, h.fderiv_viewSquare, h.fderiv_viewSquare, map_smul, map_add, map_smul, map_smul,
      legSign]
    have e : -outward p.isLeft * (m p * (outward (legBase D.colouring c p).2 * outward p.isLeft)) *
        -outward (legBase D.colouring c p).2 = m p := by
      linear_combination m p * outward p.isLeft * outward p.isLeft *
        ho (legBase D.colouring c p).2 + m p * ho p.isLeft
    rw [smul_smul, smul_smul, e, smul_add, smul_smul, smul_smul]
    ring_nf
  · rw [h.fderiv_viewSquare, h.fderiv_viewSquare, viewFrame, hv, legTime_attached, h1, h4, map_smul,
      map_add, map_smul, map_smul]
    have h5 := mul_pos
      (h.isCubeInverse.det3_pullDeriv_pos h.isSurfaceCube (openCube_subset_Icc hz)) h3
    rw [hz', ← det3_map] at h5
    refine lt_of_lt_of_eq (mul_pos (h.pos p (level p.isLeft) (level_mem_Icc _)) h5) ?_
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- The free ends of the curves of the view are vertical. -/
theorem isVerticalEnd_view (p) : IsVerticalEnd (viewCurve Θ D.colouring c D.strand m p)
    (viewFrame Θ D.colouring c D.strand D.framing m a d p) (!p.isLeft) (!p.isLeft)
    (1 / 2, legPlace D.colouring c p) (1, 0) := by
  have h1 := (h.vertical p).self_of_nhdsWithin (level_mem_Icc _)
  refine ⟨?_, h1.2.2, ?_⟩
  · rw [viewCurve, h.strand_free, h.inverse_apply (free_mem D.colouring c p)]
  · filter_upwards [h.vertical p] with u hu
    exact ⟨hu.1, hu.2.1, hu.2.2.trans h1.2.2.symm⟩

omit h in
/-- The positions of the legs at a base of the coupon. -/
theorem exists_positions (top : Bool) :
    ∃ y : Fin (D.graph.legs c top).length → ℝ, StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1 ∧
      IsSurfaceLegAt (D.strand ((D.graph.legs c top).get i).1)
        (D.framing ((D.graph.legs c top).get i).1) (D.plaque c) ((D.graph.legs c top).get i).2
        top (y i) := by
  obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
  exact ⟨fun i => xs.get (i.cast h3.length_eq), fun i j hij => h1.strictMono_get hij,
    fun i => ⟨h2 _ (List.get_mem _ _), h3.get i.2 (i.cast h3.length_eq).2⟩⟩

/-- **The view is a diagram of the cube.** -/
theorem isPicture : IsPicture (viewCurve Θ D.colouring c D.strand m)
    (viewFrame Θ D.colouring c D.strand D.framing m a d) fun q => Θ (D.plaque c q) := by
  have hcurve : ∀ p, ContDiff ℝ ∞ (viewCurve Θ D.colouring c D.strand m p) := fun p =>
    contMDiff_iff_contDiff.1 (h.isCubeInverse.contMDiff.comp
      ((D.contMDiff_strand _).comp (contDiff_legTime p (m p)).contMDiff))
  have hstrand : ∀ {p q u u'}, u ∈ Icc (0 : ℝ) 1 → u' ∈ Icc (0 : ℝ) 1 →
      D.strand (legBase D.colouring c p).1 (legTime D.colouring c p (m p) u) =
        D.strand (legBase D.colouring c q).1 (legTime D.colouring c q (m q) u') →
      p = q ∧ u = u' := by
    intro p q u u' hu hu' e
    obtain ⟨e1, e2⟩ := D.strand_injective _ _ _ _ (legTime_mem p (h.length_mem p) hu)
      (legTime_mem q (h.length_mem q) hu') e
    have hann : D.graph.annular (legBase D.colouring c p).1 ≠ true := fun hr =>
      D.graph.annular_not_leg _ _ c _ hr (legBase_mem D.colouring c p)
    obtain ⟨rfl, e3⟩ := eq_of_legTime_eq (h.length_mem p) (h.length_mem q) hu hu' e1
      (e2.resolve_right fun h => hann h.1)
    exact ⟨rfl, fromEnd_injective _ (mul_left_cancel₀ (h.length_mem p).1.ne' e3)⟩
  refine ⟨hcurve, fun p => ?_, ?_, h.upward, fun q hq => ?_, fun q hq q' hq' e => ?_,
    fun q hq => (h.apply_viewSquare hq).1, fun p u hu => ?_, fun p q u hu u' hu' e => ?_,
    fun p u hu q hq e => ?_, fun p u hu hu' => ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · have h1 := (contDiff_legTime p (m p)).contMDiff
    exact ((h.contDiff_left p).smul (contDiff_pullDeriv h.isCubeInverse.contMDiff
      ((D.strand_contMDiff _).2.comp (contDiff_legTime p (m p)))
      ((D.framing_contMDiff _).1.comp h1)
      ((D.framing_contMDiff _).2.comp (contDiff_legTime p (m p))))).add
        ((h.contDiff_right p).smul (contDiff_infty_iff_deriv.1 (hcurve p)).2)
  · exact contMDiff_iff_contDiff.1 (h.isCubeInverse.contMDiff.comp (D.contMDiff_plaque c))
  · obtain ⟨hz, hz'⟩ := h.apply_viewSquare hq
    have e : ⇑(fderiv ℝ (fun q => Θ (D.plaque c q)) q) =
        pullDeriv Θ (D.plaque c q) ∘ spaceDeriv (D.plaque c) q := funext (h.fderiv_viewSquare q)
    rw [e, ← hz']
    exact (h.injective_pullDeriv (openCube_subset_Icc hz)).comp (D.plaque_immersion c q hq)
  · have e' : D.plaque c q = D.plaque c q' := by
      rw [← (h.apply_viewSquare hq).2, ← (h.apply_viewSquare hq').2]
      exact congrArg ε e
    exact (D.plaque_injective c c q q' hq hq' e').2
  · obtain ⟨z, hz, e⟩ := h.exists_mem p hu
    have h1 := D.framing_independent (legBase D.colouring c p).1 _
      (legTime_mem p (h.length_mem p) hu)
    have hk : m p * legSign D.colouring c p ≠ 0 := mul_ne_zero (h.length_mem p).1.ne' fun h0 => by
      have := legSign_mul_self D.colouring c p
      simp [h0] at this
    rw [LinearIndependent.pair_iff] at h1 ⊢
    intro α β hαβ
    rw [viewFrame, deriv_viewCurve h.isCubeInverse, ← e] at hαβ
    have h2 : pullDeriv Θ (ε z) ((α * (m p * legSign D.colouring c p) +
        β * d p u * (m p * legSign D.colouring c p)) •
          spaceDeriv (D.strand (legBase D.colouring c p).1) (legTime D.colouring c p (m p) u) 1 +
        (β * a p u) • D.framing (legBase D.colouring c p).1 (legTime D.colouring c p (m p) u)) =
          pullDeriv Θ (ε z) 0 := by
      rw [map_zero, ← hαβ, map_add, map_smul, map_smul]
      module
    obtain ⟨h3, h4⟩ := h1 _ _ (h.injective_pullDeriv hz h2)
    obtain rfl : β = 0 := (mul_eq_zero.1 h4).resolve_right (h.pos p u hu).ne'
    rw [zero_mul, zero_mul, add_zero] at h3
    exact ⟨(mul_eq_zero.1 h3).resolve_right hk, rfl⟩
  · refine hstrand hu hu' ?_
    rw [← (h.apply_viewCurve p hu).2, ← (h.apply_viewCurve q hu').2, e]
  · obtain ⟨e', top, h1, h2, h3⟩ := D.strand_plaque (legBase D.colouring c p).1 c
      (legTime D.colouring c p (m p) u) q (legTime_mem p (h.length_mem p) hu) hq (by
        rw [← (h.apply_viewCurve p hu).2, ← (h.apply_viewSquare hq).2]
        exact congrArg ε e)
    obtain ⟨p', hp'⟩ := exists_legBase D.colouring c h1
    have h4 := eq_of_legTime_eq (h.length_mem p) (h.length_mem p') hu (level_mem_Icc p'.isLeft)
      (congrArg Prod.fst hp').symm (by rw [h2, legTime_attached, hp'])
    obtain ⟨rfl, h5⟩ := h4
    refine ⟨fromEnd_injective _ (mul_left_cancel₀ (h.length_mem p).1.ne' h5), ?_⟩
    have h6 : top = !p.isLeft := by
      by_contra hne
      exact D.graph.legs_disjoint c top c _ (fun h => hne (congrArg Prod.snd h)) (hp' ▸ h1)
        (legBase_mem D.colouring c p)
    rw [h3, h6]
  · obtain ⟨z, hz, e⟩ := h.strand_mem p u hu hu'
    rw [viewCurve, ← e, h.inverse_apply (openCube_subset_Icc hz)]
    exact hz
  · exact h.isVerticalEnd_view (Sum.inl j)
  · exact h.isVerticalEnd_view (Sum.inr j)
  · obtain ⟨y, hy, hy'⟩ := exists_positions (D := D) (c := c) false
    exact ⟨fun j => y (j.cast (length_legRow D.colouring c false)), fun i j hij => hy hij,
      fun j => ⟨(hy' _).1, h.isLegAt_view (Sum.inl j) (hy' _).1 (hy' _).2⟩⟩
  · obtain ⟨y, hy, hy'⟩ := exists_positions (D := D) (c := c) true
    exact ⟨fun j => y (j.cast (length_legRow D.colouring c true)), fun i j hij => hy hij,
      fun j => ⟨(hy' _).1, h.isLegAt_view (Sum.inr j) (hy' _).1 (hy' _).2⟩⟩

/-- The cube carries the vectors of the view to those of the legs. -/
theorem spaceDeriv_view (p) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (α β : ℝ) :
    spaceDeriv ε (viewCurve Θ D.colouring c D.strand m p u)
      (α • viewFrame Θ D.colouring c D.strand D.framing m a d p u +
        β • deriv (viewCurve Θ D.colouring c D.strand m p) u) =
      (α * a p u) • D.framing (legBase D.colouring c p).1 (legTime D.colouring c p (m p) u) +
        ((α * d p u + β) * (m p * legSign D.colouring c p)) •
          spaceDeriv (D.strand (legBase D.colouring c p).1)
            (legTime D.colouring c p (m p) u) 1 := by
  obtain ⟨hz, e⟩ := h.apply_viewCurve p hu
  refine Eq.trans (congrArg (spaceDeriv ε _) ?_)
    (h.isCubeInverse.spaceDeriv_pullDeriv h.isSurfaceCube hz _)
  rw [e, viewFrame, deriv_viewCurve h.isCubeInverse, map_add, map_smul, map_smul]
  module

/-- **The view is the part of the diagram in the cube.** -/
theorem figure_inside : D.figure.inside (ε '' Icc 0 1) =
    (h.isPicture.diagram (legsColour D.colouring c)).figure.push ε := by
  have hs := legSign_mul_self D.colouring c
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨r, s, hs01, α, hα, β, hβ, δ, rfl⟩, hz⟩
    obtain ⟨p, u, hu, rfl, rfl⟩ := h.strand_notMem r s hs01 hz
    have hm := (h.length_mem p).1
    have ha := h.pos p u hu
    refine ⟨_, (h.isPicture.mem_figure_fst_iff _).2 ⟨p, u, hu, α / m p, div_pos hα hm, β / a p u,
      div_pos hβ ha, δ * legSign D.colouring c p / m p - β / a p u * d p u, rfl⟩, ?_⟩
    have h1 := h.spaceDeriv_view p hu 0 (α / m p * outward (legDir p))
    rw [zero_smul, zero_add] at h1
    refine Prod.ext (h.apply_viewCurve p hu).2 (Prod.ext (h1.trans ?_)
      (Prod.ext ((h.spaceDeriv_view p hu _ _).trans ?_) (legCol_eq D.colouring c p)))
    · rw [← outward_legDir D.colouring c p, zero_mul, zero_smul, zero_add]
      congr 1
      field_simp
      ring
    · congr 2
      · field_simp
      · rw [add_sub_cancel, show δ * legSign D.colouring c p / m p *
          (m p * legSign D.colouring c p) = δ * (legSign D.colouring c p * legSign D.colouring c p)
            by field_simp, hs, mul_one]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, u, hu, α, hα, β, hβ, δ, rfl⟩ := (h.isPicture.mem_figure_fst_iff _).1 hw
    have hm := (h.length_mem p).1
    have h1 := h.spaceDeriv_view p hu 0 (α * outward (legDir p))
    rw [zero_smul, zero_add] at h1
    refine ⟨⟨(legBase D.colouring c p).1, legTime D.colouring c p (m p) u,
      legTime_mem p (h.length_mem p) hu, α * m p, mul_pos hα hm, β * a p u,
      mul_pos hβ (h.pos p u hu), (β * d p u + δ) * (m p * legSign D.colouring c p),
      Prod.ext (h.apply_viewCurve p hu).2 (Prod.ext (h1.trans ?_)
        (Prod.ext (h.spaceDeriv_view p hu _ _) (legCol_eq D.colouring c p)))⟩,
      _, (h.apply_viewCurve p hu).1, rfl⟩
    rw [← outward_legDir D.colouring c p, zero_mul, zero_smul, zero_add]
    congr 1
    ring
  · rintro ⟨⟨c', rfl⟩, y, ⟨q, rfl⟩, hy⟩
    obtain rfl : c' = c := by_contra fun hne => h.plaque_notMem c' hne q q.2 hy
    refine ⟨(unitSquare.domRestrict fun q => Θ (D.plaque c' q),
      Arrow.mk (legsColour D.colouring c')), ?_, Prod.ext (funext fun q =>
        (h.apply_viewSquare q.2).2) (Assembly.arrow_mk_eqToHom _ _ _)⟩
    rw [h.isPicture.figure_snd]
    exact mem_singleton _
  · rintro ⟨w, hw, rfl⟩
    rw [h.isPicture.figure_snd] at hw
    obtain rfl := hw
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    refine ⟨⟨c, Prod.ext (funext fun q => (h.apply_viewSquare q.2).2.symm)
      (Assembly.arrow_mk_eqToHom _ _ _).symm⟩, _, ⟨⟨(0, 0), h0⟩, rfl⟩, _,
      openCube_subset_Icc (h.apply_viewSquare h0).1, rfl⟩

end IsView

end

end FurtherNotions.CouponCube

end

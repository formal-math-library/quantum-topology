/-
Coordinates of the model half tube, and manifolds moved inside half tubes.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinates of half tubes

The model half tube, the product of the circle and a half-space of dimension three, is the part
`z ≠ 0`, `0 ≤ d` of the space `ℂ × ℝ × ℝ` with coordinates `(z, t, d)`; its first coordinate in the
half-space is the depth `d` and its second one the logarithm of `|z|`.  So isotopies of this space
that keep the sides of the hyperplane `d = 0` move a manifold inside a half tube, and the change of
coordinates between two half tubes extends over the hyperplane to a smooth map.

## Main results

* `FurtherNotions.RelativeHandlebody.HalfTube.exists_diffeomorph_of_supportedFamily`: a manifold is
  moved inside a half tube.
* `FurtherNotions.RelativeHandlebody.HalfTube.exists_coordinateChange`: the change of coordinates.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.HalfTube

/-! ### The coordinates -/

/-- The coordinates of a point of the model half tube. -/
def coord (p : Circle × EuclideanHalfSpace 3) : ℂ × ℝ × ℝ :=
  (Real.exp (p.2.1 1) • (p.1 : ℂ), p.2.1 2, p.2.1 0)

/-- The point of the model half tube with given coordinates. -/
def point (x : ℂ × ℝ × ℝ) : Circle × EuclideanHalfSpace 3 :=
  (Complex.circleArg x.1, (𝓡∂ 3).symm !₂[x.2.2, Real.log ‖x.1‖, x.2.1])

/-- The first coordinate of a point of the model half tube is not zero. -/
theorem coord_fst_ne_zero (p : Circle × EuclideanHalfSpace 3) : (coord p).1 ≠ 0 :=
  smul_ne_zero (Real.exp_ne_zero _) p.1.coe_ne_zero

/-- The depth of a point of the model half tube is not negative. -/
theorem coord_nonneg (p : Circle × EuclideanHalfSpace 3) : 0 ≤ (coord p).2.2 := p.2.2

/-- The absolute value of the first coordinate of a point of the model half tube. -/
theorem norm_coord_fst (p : Circle × EuclideanHalfSpace 3) :
    ‖(coord p).1‖ = Real.exp (p.2.1 1) := by
  rw [coord, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, Real.abs_exp]

/-- The second component of the point with given coordinates. -/
theorem point_snd {x : ℂ × ℝ × ℝ} (h : 0 ≤ x.2.2) :
    (point x).2.1 = !₂[x.2.2, Real.log ‖x.1‖, x.2.1] :=
  Manifold.HalfSpace.val_symm (y := !₂[x.2.2, Real.log ‖x.1‖, x.2.1]) h

/-- A point of the model half tube is the point with its coordinates. -/
theorem point_coord (p : Circle × EuclideanHalfSpace 3) : point (coord p) = p := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show Complex.circleArg (Real.exp (p.2.1 1) • (p.1 : ℂ)) = p.1
    rw [Complex.real_smul, Complex.circleArg_ofReal_mul_coe (Real.exp_pos _)]
  · rw [point_snd (coord_nonneg p), norm_coord_fst, Real.log_exp]
    ext i
    fin_cases i <;> rfl

/-- The coordinates of the point with given coordinates, for `z ≠ 0` and `0 ≤ d`. -/
theorem coord_point {x : ℂ × ℝ × ℝ} (h1 : x.1 ≠ 0) (h2 : 0 ≤ x.2.2) : coord (point x) = x := by
  rw [coord, point_snd h2]
  refine Prod.ext ?_ rfl
  show Real.exp (Real.log ‖x.1‖) • (Complex.circleArg x.1 : ℂ) = x.1
  rw [Real.exp_log (norm_pos_iff.2 h1), Complex.real_smul, Complex.norm_mul_circleArg]

/-- The coordinates of the model half tube are smooth. -/
theorem contMDiff_coord :
    ContMDiff ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ, ℂ × ℝ × ℝ) ∞ coord := by
  have hi : ∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      fun p : Circle × EuclideanHalfSpace 3 => p.2.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp
      ((𝓡∂ 3).contMDiff.comp contMDiff_snd)
  have hc : ContMDiff ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ, ℂ) ∞
      fun p : Circle × EuclideanHalfSpace 3 => (p.1 : ℂ) := by
    have := finrank_real_complex_fact'
    exact contMDiff_coe_sphere.comp contMDiff_fst
  have h1 : ContMDiff ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      fun p : Circle × EuclideanHalfSpace 3 => Real.exp (p.2.1 1) :=
    Real.contDiff_exp.contMDiff.comp (hi 1)
  exact (h1.smul hc).prodMk_space ((hi 2).prodMk_space (hi 0))

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- A smooth map into the coordinate space with values `z ≠ 0`, `0 ≤ d` gives a smooth map into the
model half tube. -/
theorem contMDiffOn_point_comp {f : P → ℂ × ℝ × ℝ} {s : Set P}
    (hf : ContMDiffOn IP 𝓘(ℝ, ℂ × ℝ × ℝ) ∞ f s) (h1 : ∀ p ∈ s, (f p).1 ≠ 0)
    (h2 : ∀ p ∈ s, 0 ≤ (f p).2.2) :
    ContMDiffOn IP ((𝓡 1).prod (𝓡∂ 3)) ∞ (fun p => point (f p)) s := by
  refine ContMDiffOn.prodMk (fun p hp => ?_) ?_
  · exact ContMDiffAt.comp_contMDiffWithinAt (g := Complex.circleArg) p
      (Complex.contMDiffAt_circleArg (h1 p hp)) (contDiff_fst.contMDiff.comp_contMDiffOn hf p hp)
  · refine Manifold.HalfSpace.contMDiffOn_symm_comp
      (p := fun p => !₂[(f p).2.2, Real.log ‖(f p).1‖, (f p).2.1]) (fun p hp => ?_) h2
    have h3 : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ × ℝ =>
        (!₂[x.2.2, Real.log ‖x.1‖, x.2.1] : EuclideanSpace ℝ (Fin 3))) (f p) := by
      rw [contDiffAt_piLp]
      intro i
      fin_cases i
      · exact contDiffAt_snd.snd
      · exact ContDiffAt.log (f := fun x : ℂ × ℝ × ℝ => ‖x.1‖)
          (contDiffAt_fst.norm ℝ (h1 p hp)) (norm_ne_zero_iff.2 (h1 p hp))
      · exact contDiffAt_snd.fst
    exact h3.contMDiffAt.comp_contMDiffWithinAt p (hf p hp)

/-- The point of the model half tube depends smoothly on its coordinates. -/
theorem contMDiffOn_point :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 3)) ∞ point {x | x.1 ≠ 0 ∧ 0 ≤ x.2.2} :=
  contMDiffOn_point_comp (f := id) contMDiffOn_id (fun _ hx => hx.1) fun _ hx => hx.2

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {q q' : Circle × EuclideanHalfSpace 3 → B}

/-! ### Isotopies inside a half tube -/

/-- An isotopy of the coordinates, supported off the axis `z = 0` and keeping the sides of the
hyperplane `d = 0`, gives an isotopy of a manifold with support in a half tube. -/
theorem exists_diffeomorph_family [T2Space B]
    (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q) (hinj : Injective q)
    {O : Set (ℂ × ℝ × ℝ)} (hO : ∀ x ∈ O, x.1 ≠ 0) {Θ : ℝ → ℂ × ℝ × ℝ → ℂ × ℝ × ℝ}
    (hΘ : Manifold.IsSupportedFamily O Θ)
    (hside : ∀ t x, SignType.sign (Θ t x).2.2 = SignType.sign x.2.2) :
    ∃ Ξ : ℝ → B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ B,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun p : ℝ × B => Ξ p.1 p.2) ∧
      (∀ x, Ξ 0 x = x) ∧ (∀ s p, Ξ s (q p) = q (point (Θ s (coord p)))) ∧
      ∀ s, ∀ x ∉ q '' (coord ⁻¹' O), Ξ s x = x := by
  have key : ∀ {Θ : ℝ → ℂ × ℝ × ℝ → ℂ × ℝ × ℝ}, Manifold.IsSupportedFamily O Θ →
      (∀ t x, SignType.sign (Θ t x).2.2 = SignType.sign x.2.2) →
      (∀ s p, (Θ s (coord p)).1 ≠ 0 ∧ 0 ≤ (Θ s (coord p)).2.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 3))) ((𝓡 1).prod (𝓡∂ 3)) ∞
        fun p : ℝ × Circle × EuclideanHalfSpace 3 => point (Θ p.1 (coord p.2)) := by
    intro Θ hΘ hside
    have h : ∀ s p, (Θ s (coord p)).1 ≠ 0 ∧ 0 ≤ (Θ s (coord p)).2.2 := by
      refine fun s p => ⟨?_, ?_⟩
      · by_cases hp : coord p ∈ O
        · exact hO _ (hΘ.mapsTo s hp)
        · rw [hΘ.eq_of_notMem s hp]
          exact coord_fst_ne_zero p
      · rw [← sign_nonneg_iff, hside, sign_nonneg_iff]
        exact p.2.2
    refine ⟨h, contMDiffOn_univ.1 (contMDiffOn_point_comp ?_ (fun p _ => (h p.1 p.2).1)
      fun p _ => (h p.1 p.2).2)⟩
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 3))) 𝓘(ℝ, ℝ × ℂ × ℝ × ℝ) ∞
        fun p : ℝ × Circle × EuclideanHalfSpace 3 => (p.1, coord p.2) :=
      contMDiff_fst.prodMk_space (contMDiff_coord.comp contMDiff_snd)
    exact (hΘ.1.contMDiff.comp h1).contMDiffOn
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hside' : ∀ t x, SignType.sign (Θ' t x).2.2 = SignType.sign x.2.2 := fun t x => by
    rw [← hside t, (hinv t x).2]
  obtain ⟨C, hC, hCO, hfix⟩ := hΘ.2.2.2
  have hC' : IsCompact (coord ⁻¹' C) := by
    have h1 : IsCompact (C ∩ {x | 0 ≤ x.2.2}) :=
      hC.inter_right (isClosed_le continuous_const (by fun_prop))
    have h2 : ContinuousOn point (C ∩ {x | 0 ≤ x.2.2}) :=
      contMDiffOn_point.continuousOn.mono fun x hx => ⟨hO x (hCO hx.1), hx.2⟩
    convert h1.image_of_continuousOn h2 using 1
    ext p
    constructor
    · exact fun hp => ⟨coord p, ⟨hp, p.2.2⟩, point_coord p⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_preimage, coord_point (hO x (hCO hx.1)) hx.2]
      exact hx.1
  obtain ⟨h, hk⟩ := key hΘ hside
  obtain ⟨h', hk'⟩ := key hΘ' hside'
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞ'⟩ := Manifold.exists_diffeomorph_family_implant hinj hq hC'
    (k := fun s p => point (Θ s (coord p))) (l := fun s p => point (Θ' s (coord p))) hk hk'
    (fun s p => by
      simp only [coord_point (h' s p).1 (h' s p).2, (hinv s _).2, point_coord])
    (fun s p => by
      simp only [coord_point (h s p).1 (h s p).2, (hinv s _).1, point_coord])
    (fun p => by rw [hΘ.2.1, point_coord])
    fun s p hp => by rw [hfix s _ hp, point_coord]
  exact ⟨Ξ, hΞ, hΞ0, hΞq, fun s x hx => hΞ' s x fun h => hx (image_mono (preimage_mono hCO) h)⟩

/-- The end of an isotopy of the coordinates gives a diffeomorphism of a manifold with support in a
half tube, which preserves orientation. -/
theorem exists_diffeomorph_of_supportedFamily [T2Space B] [IsManifold (𝓡∂ 4) ∞ B]
    [IsManifold (𝓡∂ 4) 1 B]
    (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q) (hinj : Injective q)
    {O : Set (ℂ × ℝ × ℝ)} (hO : ∀ x ∈ O, x.1 ≠ 0) {U : Set B} (hOU : q '' (coord ⁻¹' O) ⊆ U)
    {Θ : ℝ → ℂ × ℝ × ℝ → ℂ × ℝ × ℝ} (hΘ : Manifold.IsSupportedFamily O Θ)
    (hside : ∀ t x, SignType.sign (Θ t x).2.2 = SignType.sign x.2.2) :
    ∃ Ψ : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ B, (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧
      (∀ x ∉ U, Ψ x = x) ∧
      ∀ x : ℂ × ℝ × ℝ, x.1 ≠ 0 → 0 ≤ x.2.2 → Ψ (q (point x)) = q (point (Θ 1 x)) := by
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞU⟩ := exists_diffeomorph_family hq hinj hO hΘ hside
  refine ⟨Ξ 1, fun o => o.preserves_of_diffeomorph_family Ξ hΞ (Diffeomorph.ext hΞ0) 1,
    fun x hx => hΞU 1 x fun h => hx (hOU h), fun x h1 h2 => ?_⟩
  rw [hΞq, coord_point h1 h2]

/-! ### The change of coordinates between two half tubes -/

/-- **The change of coordinates between two half tubes** extends over the hyperplane `d = 0` to a
smooth map. -/
theorem exists_coordinateChange (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q)
    (hq' : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q') (hinj' : Injective q')
    {A : Set (ℂ × ℝ × ℝ)} (hA : IsCompact A)
    (hA' : ∀ x ∈ A, x.1 ≠ 0 ∧ 0 ≤ x.2.2 ∧ q (point x) ∈ range q') :
    ∃ G : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ, ContDiff ℝ ∞ G ∧ ∀ᶠ x in 𝓝ˢ A, 0 ≤ x.2.2 →
      (G x).1 ≠ 0 ∧ 0 ≤ (G x).2.2 ∧ q' (point (G x)) = q (point x) := by
  have hpt : ContMDiffOn 𝓘(ℝ, ℂ × ℝ × ℝ) (𝓡∂ 4) ∞ (fun x => q (point x))
      {x | x.1 ≠ 0 ∧ 0 ≤ x.2.2} := hq.contMDiff.comp_contMDiffOn contMDiffOn_point
  have hrange : IsOpen (range q') := hq'.isLocalHomeomorph.isOpenMap.isOpen_range
  obtain ⟨V, hV, hAV, hVR⟩ : ∃ V, IsOpen V ∧ A ⊆ V ∧
      ∀ x ∈ V, 0 ≤ x.2.2 → x.1 ≠ 0 ∧ q (point x) ∈ range q' := by
    refine eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 fun x hx => ?_)
    obtain ⟨h1, h2, h3⟩ := hA' x hx
    have h4 := (hpt.continuousOn x ⟨h1, h2⟩).eventually_mem (hrange.mem_nhds h3)
    filter_upwards [eventually_nhdsWithin_iff.1 h4, continuousAt_fst.eventually_ne h1]
      with y h5 h6 h7
    exact ⟨h6, h5 ⟨h6, h7⟩⟩
  set g : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ := fun x => coord (invFunOn q' univ (q (point x))) with hg
  have hgV : ContDiffOn ℝ ∞ g (V ∩ {x | 0 ≤ x.2.2}) := by
    refine contMDiffOn_iff_contDiffOn.1 fun x hx => ?_
    obtain ⟨h1, p, hp⟩ := hVR x hx.1 hx.2
    have h2 := (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hinj'.injOn (mem_univ p)
      (hq' p)).contMDiffAt
    rw [hp] at h2
    exact contMDiff_coord.contMDiffAt.comp_contMDiffWithinAt x (h2.comp_contMDiffWithinAt x
      (hpt.mono (fun y hy => ⟨(hVR y hy.1 hy.2).1, hy.2⟩) x hx))
  obtain ⟨L, hL, hAL, hLV⟩ := exists_compact_between hA hV hAV
  set ℓ : ℂ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))
  obtain ⟨G, hG, hGg⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, ℂ × ℝ × ℝ))
    (C := L ∩ {x | 0 ≤ x.2.2}) (f := g)
    (hL.isClosed.inter (isClosed_le continuous_const (by fun_prop))) fun x hx => by
      obtain ⟨g', O, hO, hxO, hg', hgg'⟩ :=
        SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ (e := (0, 0, 1)) rfl
          (a := 0) hgV (hV.mem_nhds (hLV hx.1))
      exact ⟨O, hO.mem_nhds hxO, g', hg'.contMDiffOn, fun y hy => hgg' y hy.1 hy.2.2⟩
  refine ⟨G, hG.contDiff, ?_⟩
  filter_upwards [isOpen_interior.mem_nhdsSet.2 hAL] with x hx h0
  obtain ⟨-, p, hp⟩ := hVR x (hLV (interior_subset hx)) h0
  rw [hGg ⟨interior_subset hx, h0⟩]
  refine ⟨coord_fst_ne_zero _, coord_nonneg _, ?_⟩
  simp only [hg, point_coord]
  exact invFunOn_eq ⟨p, mem_univ p, hp⟩

/-- The interior points of the model half tube. -/
theorem isInteriorPoint_iff (p : Circle × EuclideanHalfSpace 3) :
    ((𝓡 1).prod (𝓡∂ 3)).IsInteriorPoint p ↔ 0 < p.2.1 0 := by
  have h := congrArg (fun s => p ∈ s) (ModelWithCorners.interior_prod (I := 𝓡 1) (J := 𝓡∂ 3)
    (M := Circle) (N := EuclideanHalfSpace 3))
  rw [← Manifold.HalfSpace.mem_interior_iff]
  simpa [ModelWithCorners.interior, BoundarylessManifold.isInteriorPoint] using h

/-- The change of coordinates keeps the boundary. -/
theorem pos_iff_of_apply_eq (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q)
    (hq' : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q') {x y : ℂ × ℝ × ℝ}
    (hx : 0 ≤ x.2.2) (hy : 0 ≤ y.2.2) (h : q' (point y) = q (point x)) :
    0 < y.2.2 ↔ 0 < x.2.2 := by
  have h0 : ∀ {x : ℂ × ℝ × ℝ}, 0 ≤ x.2.2 →
      (((𝓡 1).prod (𝓡∂ 3)).IsInteriorPoint (point x) ↔ 0 < x.2.2) := fun h => by
    rw [isInteriorPoint_iff, point_snd h]
    rfl
  rw [← h0 hx, ← h0 hy, (hq' _).isInteriorPoint_iff (by simp),
    (hq (point x)).isInteriorPoint_iff (by simp), h]

end FurtherNotions.RelativeHandlebody.HalfTube

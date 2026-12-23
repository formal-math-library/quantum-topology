/-
A smooth sphere of Euclidean three-space minus a point is the image of the plane.
-/
import Canon.Lemmas.Knot.RadialCollar
import Canon.Lemmas.Knot.SpanBordism
import Canon.Lemmas.Knot.DiscBordism
import Canon.Lemmas.Bordism.PlanarDisc
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Surface.TypeGenus

/-!
# A punctured sphere as the image of the plane

Let `S` be a subset of `ℝ³` and `φ` a chart of `ℝ³`, with target containing the closed ball of
radius two, that carries `S` to the plane `y₀ = 0`.  Suppose that the complement `F₀` in `S` of
the open unit disc of the chart is a two-sided spanning surface of genus zero of the unit circle
of the chart.  Then `S` minus the centre of the chart is the image of the plane under a smooth
injective map `d` with injective differential which, outside a compact set, is the inverse of
the chart composed with the inversion `w ↦ w / |w|²`
(`Knot.exists_plane_parametrisation`).

The surface `F₀` is the carrier of a bordism from the empty manifold to the circle whose collar
is radial in the chart (`Knot.exists_radial_collar`,
`Knot.IsOrientedSpan.exists_bordism_of_collar`); the bordism is connected of genus zero, hence
equivalent to the standard disc (`BordismB.equiv_disc_of_genus_eq_zero`), by a diffeomorphism
which respects the collars.  The collar of the standard disc is `(s, z) ↦ (1 - arctan s / π) z`
and that of `F₀` is `(s, z) ↦ φ⁻¹ (0, z / (1 - arctan s / π))`, so the identification of the
closed unit disc with `F₀` is `w ↦ φ⁻¹ (0, w / |w|²)` near the unit circle; this formula
extends it to the whole plane.
-/

open scoped Manifold ContDiff Topology
open Set Real

namespace Knot

/-- A two-sided spanning surface `F` of a knot of `ℝ³`, with a structure of smooth surface with
boundary for which the inclusion is a smooth domain with injective differential, and with a
given collar `c` of its boundary, is the carrier of a bordism from the empty 1-manifold to the
circle whose outgoing collar is `c`.  This is
`Knot.IsOrientedSpan.exists_bordism_of_isSmoothDomain` with the collar prescribed. -/
theorem IsOrientedSpan.exists_bordism_of_collar
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan K F ν)
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (hinj : ∀ x : F, Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x))
    {c : EuclideanHalfSpace 1 × Circle → F}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hcinj : Function.Injective c)
    (hbd : (𝓡∂ 2).boundary F = c '' {p | p.1.1 0 = 0}) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle)
      (e : W.carrier ≃ₜ F),
      Manifold.IsSmoothDomain (𝓡∂ 2) (fun x : W.carrier => (e x : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ x : W.carrier, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun x : W.carrier => (e x : EuclideanSpace ℝ (Fin 3))) x)) ∧
      ∀ p : EuclideanHalfSpace 1 × Circle, e (W.outCollar p) = c p := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 h.isCompact
  -- the orientation given by the normal field
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ
      (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr (by simp))
  have hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) := hsd.contMDiff.of_le (by simp)
  have hNc : Continuous fun x : F => ν x := h.continuousOn.domRestrict
  -- the collar preserves this orientation or its opposite
  have hloc : ∀ p ∈ (univ : Set (EuclideanHalfSpace 1 × Circle)),
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c p := fun p _ => hc p
  have hbij : Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c
      (Manifold.halfLineMk 0, (1 : Circle))) :=
    ((hc (Manifold.halfLineMk 0, (1 : Circle))).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡∂ 2) F,
      (BordismB.halfLine.prod BordismB.circle.orientation).Reverses o c := by
    rcases Manifold.Orientation.preservesAt_or_neg
      (BordismB.halfLine.prod BordismB.circle.orientation)
      (Manifold.Orientation.ofTransverse b hι hNc hinj (h.notMem_range_mfderiv hsd)) hbij
      with h0 | h0
    · exact ⟨-Manifold.Orientation.ofTransverse b hι hNc hinj (h.notMem_range_mfderiv hsd),
        Manifold.Orientation.reverses_neg_iff.2 fun p =>
          h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
            isPreconnected_univ_halfLine_prod_circle hloc (mem_univ _) (mem_univ p)⟩
    · exact ⟨Manifold.Orientation.ofTransverse b hι hNc hinj (h.notMem_range_mfderiv hsd),
        fun p => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
          isPreconnected_univ_halfLine_prod_circle hloc (mem_univ _) (mem_univ p)⟩
  -- the bordism: the incoming end is empty, the given collar is the outgoing collar
  have hempty : (fun p : EuclideanHalfSpace 1 ×
      (BordismB.ClosedOrientedManifold.empty 1).carrier => (isEmptyElim p.2 : F)) ''
        {p | p.1.1 0 = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨p, -, -⟩ := hx
      exact isEmptyElim p.2
  exact ⟨{ carrier := F
           orientation := o
           inCollar := fun p => isEmptyElim p.2
           outCollar := c
           isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
           injective_inCollar := fun p => isEmptyElim p.2
           preserves_inCollar := fun p => isEmptyElim p.2
           isLocalDiffeomorph_outCollar := hc
           injective_outCollar := hcinj
           reverses_outCollar := ho
           disjoint_range := Set.disjoint_left.2 fun x hx => by
             obtain ⟨p, -⟩ := hx
             exact isEmptyElim p.2
           boundary_eq := by rw [hempty, empty_union]; exact hbd },
    Homeomorph.refl _, hsd, hinj, fun _ => rfl⟩

/-- A map with a differentiable local left inverse has injective differential. -/
theorem injective_fderiv_of_eventually_leftInverse {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : V → V'} {g : V' → V}
    {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Function.Injective (fderiv ℝ f x) := by
  have h1 : fderiv ℝ (g ∘ f) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) := fderiv_comp x hg hf
  have h2 : fderiv ℝ (g ∘ f) x = ContinuousLinearMap.id ℝ V := by
    have h3 : (g ∘ f) =ᶠ[𝓝 x] id := h
    rw [h3.fderiv_eq, fderiv_id]
  have key : ∀ u, fderiv ℝ g (f x) (fderiv ℝ f x u) = u := fun u => by
    have h4 := DFunLike.congr_fun (h1.symm.trans h2) u
    simpa using h4
  intro u v huv
  rw [← key u, ← key v, huv]

section Plane

variable {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- The origin of `ℝ³` is the point of the plane `x = 0` with complex coordinate `0`. -/
theorem levelPoint_zero_zero : levelPoint 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [levelPoint]

/-- The norm of the image of a point of the plane under the inversion in the unit circle. -/
theorem norm_inversion_zero_one (w : ℂ) : ‖EuclideanGeometry.inversion (0 : ℂ) 1 w‖ = ‖w‖⁻¹ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : ℂ) w 1
  rwa [dist_zero_right, dist_zero_right, one_pow, one_div] at h

/-- The inverse of a chart of `ℝ³`, restricted to the plane `y₀ = 0` and composed with the
inversion in the unit circle, is smooth at the points `w` with `|w| > 1/2` when the target of
the chart contains the closed ball of radius two. -/
theorem contDiffAt_symm_levelPoint_inversion
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target) {w : ℂ}
    (hw : 1 / 2 < ‖w‖) :
    ContDiffAt ℝ ∞ (fun w : ℂ => φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 w))) w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    norm_num at hw
  have hφs : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have ht : levelPoint 0 (EuclideanGeometry.inversion 0 1 w) ∈ φ.target := by
    apply hball
    rw [mem_closedBall_zero_iff, norm_levelPoint_zero, norm_inversion_zero_one]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => EuclideanGeometry.inversion (0 : ℂ) 1 w) w :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hw0
  exact (hφs.contDiffAt (φ.open_target.mem_nhds ht)).comp w
    ((contDiff_levelPoint 0).contDiffAt.comp w h1)

/-- The inverse of a chart of `ℝ³`, restricted to the plane `y₀ = 0` and composed with the
inversion in the unit circle, has injective differential at the points `w` with `|w| > 1/2` when
the target of the chart contains the closed ball of radius two. -/
theorem injective_fderiv_symm_levelPoint_inversion
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target) {w : ℂ}
    (hw : 1 / 2 < ‖w‖) :
    Function.Injective (fderiv ℝ
      (fun w : ℂ => φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 w))) w) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    norm_num at hw
  have hφc : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have htar : ∀ v : ℂ, 1 / 2 < ‖v‖ →
      levelPoint 0 (EuclideanGeometry.inversion 0 1 v) ∈ φ.target := by
    intro v hv
    apply hball
    rw [mem_closedBall_zero_iff, norm_levelPoint_zero, norm_inversion_zero_one]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hleft : ∀ v : ℂ, 1 / 2 < ‖v‖ → EuclideanGeometry.inversion (0 : ℂ) 1
      (planeCoord (φ (φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 v))))) = v := by
    intro v hv
    rw [φ.right_inv (htar v hv), planeCoord_levelPoint,
      EuclideanGeometry.inversion_inversion _ one_ne_zero]
  refine injective_fderiv_of_eventually_leftInverse
    (g := fun x => EuclideanGeometry.inversion (0 : ℂ) 1 (planeCoord (φ x)))
    ((contDiffAt_symm_levelPoint_inversion hφ hball hw).differentiableAt (by simp)) ?_ ?_
  · have hsrc : φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 w)) ∈ φ.source :=
      φ.map_target (htar w hw)
    have h1 : ContDiffAt ℝ ∞ (fun x => planeCoord (φ x))
        (φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 w))) :=
      contDiff_planeCoord.contDiffAt.comp _ (hφc.contDiffAt (φ.open_source.mem_nhds hsrc))
    have hne : planeCoord (φ (φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 w)))) ≠ 0 := by
      rw [φ.right_inv (htar w hw), planeCoord_levelPoint]
      exact fun h0 => hw0 ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h0)
    exact (contDiffAt_const.inversion contDiffAt_const h1 hne).differentiableAt (by simp)
  · have hopen : IsOpen {v : ℂ | 1 / 2 < ‖v‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hw] with v hv
    exact hleft v hv

variable {F : Set (EuclideanSpace ℝ (Fin 3))} [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **A spanning surface of genus zero of a chart circle is a disc, compatibly with the chart.**
Let `φ` be a chart of `ℝ³` whose target contains the closed ball of radius two, and let `F` be a
two-sided spanning surface of genus zero of the unit circle of the plane `y₀ = 0` of the chart
which, in the chart and inside the ball of radius two, is the part `|z| ≥ 1` of that plane.
Then `F` is the image of the closed unit disc under a smooth map `d` of the plane, injective
on the disc, with injective differential, which near the unit circle and outside it is the
inverse of the chart composed with the inversion in the unit circle. -/
theorem exists_disc_parametrisation
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hF1 : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ < 2 → φ.symm (levelPoint 0 z) ∈ F)
    (hF2 : ∀ x ∈ F, x ∈ φ.source → ‖φ x‖ < 2 → (φ x) 0 = 0 ∧ 1 ≤ ‖planeCoord (φ x)‖)
    (hK : ∀ t : ℝ, K₀ 0 t = φ.symm !₂[0, Real.cos t, Real.sin t])
    (hF : IsOrientedSpan K₀ F ν) (h0 : Surface.IsOfType F 0 1 0)
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (hinj : ∀ x : F, Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x))
    (hbd : (𝓡∂ 2).boundary F = Subtype.val ⁻¹' K₀.carrier) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ d ∧
      Set.InjOn d (Metric.closedBall 0 1) ∧ d '' Metric.closedBall 0 1 = F ∧
      (∀ w, Function.Injective (fderiv ℝ d w)) ∧
      ∃ ρ₀ : ℝ, 1 / 2 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ w : ℂ, ρ₀ < ‖w‖ →
        d w = φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 w)) := by
  classical
  have hpi := Real.pi_pos
  -- the radial collar, whose bottom is the circle
  obtain ⟨c, hc, hcinj, hcv⟩ := exists_radial_collar hsd hφ hball hF1 hF2
  have hcirc : ∀ t : ℝ, levelPoint 0 (Circle.exp t : ℂ) = !₂[0, Real.cos t, Real.sin t] := by
    intro t
    rw [Circle.coe_exp, levelPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hbot : ∀ t : ℝ, (c (Manifold.halfLineMk 0, Circle.exp t) : EuclideanSpace ℝ (Fin 3)) =
      K₀ 0 t := by
    intro t
    rw [hcv, Manifold.halfLineCoord_mk_of_nonneg le_rfl, Real.arctan_zero, zero_div, sub_zero,
      inv_one, Complex.ofReal_one, one_mul, hcirc, hK]
  have hcim : c '' {p | p.1.1 0 = 0} = Subtype.val ⁻¹' K₀.carrier := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      have hp0 : p.1 = Manifold.halfLineMk 0 := by
        rw [← Manifold.halfLineMk_coord p.1]
        exact congrArg Manifold.halfLineMk hp
      obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp t = p.2 := ⟨Complex.arg p.2, Circle.exp_arg _⟩
      have hpe : p = (Manifold.halfLineMk 0, Circle.exp t) := Prod.ext hp0 ht.symm
      show (c p : EuclideanSpace ℝ (Fin 3)) ∈ K₀.carrier
      rw [hpe, hbot]
      exact mem_iUnion.2 ⟨0, mem_range_self t⟩
    · intro x hx
      obtain ⟨i, t, ht⟩ : ∃ i t, K₀ i t = (x : EuclideanSpace ℝ (Fin 3)) := by
        simpa [Link.carrier] using hx
      refine ⟨(Manifold.halfLineMk 0, Circle.exp t), ?_, Subtype.ext ?_⟩
      · exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
      · rw [hbot, ← ht, Subsingleton.elim i 0]
  -- the bordism with this collar is a disc
  obtain ⟨W, e, he, hei, hWc⟩ :=
    hF.exists_bordism_of_collar hsd hinj hc hcinj (hbd.trans hcim.symm)
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 hF.isConnected
  have hW : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  have hg : ∀ cc, BordismB.genus W cc = 0 := fun cc => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe cc
    exact ((BordismB.isOfType_carrier W x).of_homeomorph e).genus_unique h0
  obtain ⟨ψ, -, -, ε, hε, hψ⟩ := BordismB.equiv_disc_of_genus_eq_zero W hg
  obtain ⟨ι, hι, hrange, hcollar⟩ := BordismB.disc_spec
  -- the standard disc in `ℝ³`
  obtain ⟨θ, hθ⟩ : ∃ θ : BordismB.disc.carrier → EuclideanSpace ℝ (Fin 3),
      θ = fun x => (e (ψ.symm x) : EuclideanSpace ℝ (Fin 3)) := ⟨_, rfl⟩
  have hθsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ θ := by
    rw [hθ]
    exact he.contMDiff.comp ψ.symm.contMDiff
  have hθinj : Function.Injective θ := by
    rw [hθ]
    exact he.injective.comp ψ.symm.injective
  have hθrange : Set.range θ = F := by
    rw [hθ]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e (ψ.symm y)).2
    · intro hx
      exact ⟨ψ (e.symm ⟨x, hx⟩), by simp⟩
  have hθimm : ∀ x, Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) θ x) := by
    intro x
    have hψd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ.symm x :=
      ψ.symm.contMDiff.mdifferentiableAt (by simp)
    have hψinj : Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ.symm x) :=
      ((ψ.symm.isLocalDiffeomorph x).bijective_mfderiv (by simp)).1
    have hed : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun x : W.carrier => (e x : EuclideanSpace ℝ (Fin 3))) (ψ.symm x) :=
      he.contMDiff.mdifferentiableAt (by simp)
    have hT : θ = (fun x : W.carrier => (e x : EuclideanSpace ℝ (Fin 3))) ∘ ψ.symm := by
      rw [hθ]
      rfl
    rw [hT, mfderiv_comp x hed hψd]
    exact (hei _).comp hψinj
  have hθcollar : ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 < ε →
      θ (BordismB.disc.outCollar p) = c p := by
    intro p hp
    rw [hθ]
    show (e (ψ.symm (BordismB.disc.outCollar p)) : EuclideanSpace ℝ (Fin 3)) = c p
    rw [← hψ p hp, ψ.symm_apply_apply, hWc]
  -- the inverse of the model of the disc
  have : Nonempty BordismB.disc.carrier := by
    have h1 : (0 : ℂ) ∈ Set.range ι := by
      rw [hrange]
      exact Metric.mem_closedBall_self zero_le_one
    exact ⟨h1.choose⟩
  obtain ⟨g, hg'⟩ : ∃ g : ℂ → BordismB.disc.carrier, g = Function.invFun ι := ⟨_, rfl⟩
  have hιg : ∀ w : ℂ, ‖w‖ ≤ 1 → ι (g w) = w := by
    intro w hw
    rw [hg']
    refine Function.invFun_eq ?_
    have h1 : w ∈ Set.range ι := by
      rw [hrange]
      exact mem_closedBall_zero_iff.2 hw
    exact h1
  have hgι : ∀ x, g (ι x) = x := by
    intro x
    rw [hg']
    exact Function.leftInverse_invFun hι.1 x
  have hιle : ∀ x, ‖ι x‖ ≤ 1 := fun x => by
    have h1 : ι x ∈ Metric.closedBall (0 : ℂ) 1 := hrange ▸ mem_range_self x
    exact mem_closedBall_zero_iff.1 h1
  -- the radius where the collars are matched
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = 1 - Real.arctan ε / π := ⟨_, rfl⟩
  have hρ₀1 : ρ₀ < 1 := by
    rw [hρ₀]
    have := div_pos (Real.arctan_pos.2 hε) hpi
    linarith
  have hρ₀2 : 1 / 2 < ρ₀ := by
    rw [hρ₀]
    have h1 : Real.arctan ε / π < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith [Real.arctan_lt_pi_div_two ε]
    linarith
  obtain ⟨out, hout⟩ : ∃ out : ℂ → EuclideanSpace ℝ (Fin 3),
      out = fun w => φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 w)) := ⟨_, rfl⟩
  have hseam : ∀ w : ℂ, ρ₀ < ‖w‖ → ‖w‖ ≤ 1 → θ (g w) = out w := by
    intro w hw0 hw1
    have hwpos : 0 < ‖w‖ := by linarith
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - ‖w‖ := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; linarith
    have hπa : π * a < Real.arctan ε := by
      have h1 : a < Real.arctan ε / π := by rw [ha]; rw [hρ₀] at hw0; linarith
      rw [lt_div_iff₀ hpi] at h1
      linarith
    have hπa2 : π * a < π / 2 := lt_trans hπa (Real.arctan_lt_pi_div_two ε)
    have hπa0 : 0 ≤ π * a := mul_nonneg hpi.le ha0
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.tan (π * a) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by
      rw [hs]
      exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two hπa0 hπa2.le
    have harc : Real.arctan s = π * a := by
      rw [hs]
      exact Real.arctan_tan (by linarith) hπa2
    have hsε : s < ε := Real.arctan_strictMono.lt_iff_lt.1 (by rw [harc]; exact hπa)
    have hone : 1 - Real.arctan s / π = ‖w‖ := by
      rw [harc, mul_div_cancel_left₀ _ hpi.ne', ha, sub_sub_cancel]
    obtain ⟨p, hp⟩ : ∃ p : EuclideanHalfSpace 1 × Circle,
        p = (Manifold.halfLineMk s, Circle.exp (Complex.arg w)) := ⟨_, rfl⟩
    have hp1 : p.1.1 0 = s := by
      rw [hp]
      exact Manifold.halfLineCoord_mk_of_nonneg hs0
    have hp2 : (p.2 : ℂ) = Complex.exp (Complex.arg w * Complex.I) := by
      rw [hp, Circle.coe_exp]
    have hz : (‖w‖ : ℂ) * (p.2 : ℂ) = w := by
      rw [hp2]
      exact Complex.norm_mul_exp_arg_mul_I w
    have hιp : ι (BordismB.disc.outCollar p) = w := by
      rw [hcollar p, hp1, hone]
      exact hz
    have hgw : g w = BordismB.disc.outCollar p := hι.1 (by rw [hιg w hw1, hιp])
    rw [hgw, hθcollar p (by rw [hp1]; exact hsε), hcv, hout]
    have hp1' : Manifold.halfLineCoord p.1 = s := hp1
    rw [hp1', hone]
    congr 2
    rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add,
      add_zero, Complex.real_smul]
    have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hwpos.ne'
    have h5 : (((1 / ‖w‖) ^ 2 : ℝ) : ℂ) * ((‖w‖ : ℂ) * (p.2 : ℂ)) =
        ((‖w‖⁻¹ : ℝ) : ℂ) * (p.2 : ℂ) := by
      push_cast
      field_simp
    rw [← h5, hz]
  -- the parametrisation
  obtain ⟨d, hd⟩ : ∃ d : ℂ → EuclideanSpace ℝ (Fin 3),
      d = fun w => if ‖w‖ ≤ 1 then θ (g w) else out w := ⟨_, rfl⟩
  have hd_in : ∀ w : ℂ, ‖w‖ ≤ 1 → d w = θ (g w) := fun w hw => by
    rw [hd]
    exact if_pos hw
  have hd_out : ∀ w : ℂ, ρ₀ < ‖w‖ → d w = out w := by
    intro w hw
    by_cases h1 : ‖w‖ ≤ 1
    · rw [hd_in w h1, hseam w hw h1]
    · rw [hd]
      exact if_neg h1
  have hev_in : ∀ w : ℂ, ‖w‖ < 1 → d =ᶠ[𝓝 w] θ ∘ g := by
    intro w hw
    have hopen : IsOpen {v : ℂ | ‖v‖ < 1} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hw] with v hv
    exact hd_in v (le_of_lt hv)
  have hev_out : ∀ w : ℂ, ρ₀ < ‖w‖ → d =ᶠ[𝓝 w] out := by
    intro w hw
    have hopen : IsOpen {v : ℂ | ρ₀ < ‖v‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hw] with v hv
    exact hd_out v hv
  have hgsm : ∀ w : ℂ, ‖w‖ < 1 → ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ g w := by
    intro w hw
    refine hι.2.2.1 𝓘(ℝ, ℂ) g w ?_
    have hopen : IsOpen {v : ℂ | ‖v‖ < 1} := isOpen_lt continuous_norm continuous_const
    have hev : (ι ∘ g) =ᶠ[𝓝 w] id := by
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact hιg v (le_of_lt hv)
    exact contMDiffAt_id.congr_of_eventuallyEq hev
  refine ⟨d, ?_, ?_, ?_, ?_, ρ₀, hρ₀2, hρ₀1, fun w hw => by rw [hd_out w hw, hout]⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : ‖w‖ < 1
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (θ ∘ g) w :=
        hθsm.contMDiffAt.comp w (hgsm w hw)
      exact (contMDiffAt_iff_contDiffAt.1 h1).congr_of_eventuallyEq (hev_in w hw)
    · have hw' : ρ₀ < ‖w‖ := by linarith
      have h1 : ContDiffAt ℝ ∞ out w := by
        rw [hout]
        exact contDiffAt_symm_levelPoint_inversion hφ hball (by linarith)
      exact h1.congr_of_eventuallyEq (hev_out w hw')
  · -- injectivity on the disc
    intro w hw w' hw' h
    rw [mem_closedBall_zero_iff] at hw hw'
    rw [hd_in w hw, hd_in w' hw'] at h
    rw [← hιg w hw, ← hιg w' hw', hθinj h]
  · -- the image of the disc
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      rw [hd_in w (mem_closedBall_zero_iff.1 hw), ← hθrange]
      exact mem_range_self _
    · intro x hx
      rw [← hθrange] at hx
      obtain ⟨y, rfl⟩ := hx
      refine ⟨ι y, mem_closedBall_zero_iff.2 (hιle y), ?_⟩
      rw [hd_in _ (hιle y), hgι]
  · -- the differential
    intro w
    by_cases hw : ‖w‖ < 1
    · have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) g w := (hgsm w hw).mdifferentiableAt (by simp)
      have hιd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ι (g w) :=
        hι.2.1.mdifferentiableAt (by simp)
      have hginj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g w) := by
        have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ι ∘ g) w =
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι (g w)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g w) :=
          mfderiv_comp w hιd hgd
        have hopen : IsOpen {v : ℂ | ‖v‖ < 1} := isOpen_lt continuous_norm continuous_const
        have hev : (ι ∘ g) =ᶠ[𝓝 w] id := by
          filter_upwards [hopen.mem_nhds hw] with v hv
          exact hιg v (le_of_lt hv)
        have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ι ∘ g) w) := by
          rw [hev.mfderiv_eq, mfderiv_id]
          exact Function.injective_id
        rw [h2] at h3
        exact Function.Injective.of_comp h3
      have hθd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) θ (g w) :=
        hθsm.mdifferentiableAt (by simp)
      have hcomp : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (θ ∘ g) w) := by
        rw [mfderiv_comp w hθd hgd]
        exact (hθimm _).comp hginj
      rw [mfderiv_eq_fderiv] at hcomp
      rwa [(hev_in w hw).fderiv_eq]
    · have hw' : ρ₀ < ‖w‖ := by linarith
      rw [(hev_out w hw').fderiv_eq, hout]
      exact injective_fderiv_symm_levelPoint_inversion hφ hball (by linarith)

/-- **A sphere minus a point is the image of the plane.**  Let `φ` be a chart of `ℝ³`, with
target containing the closed ball of radius two, that carries the set `S` to the plane `y₀ = 0`,
and suppose that `S` minus the open unit disc of the chart is a two-sided spanning surface of
genus zero of the unit circle of the chart.  Then `S` minus the centre `φ⁻¹ 0` of the chart is
the image of the plane under a smooth injective map `d` with injective differential, and
outside a disc of radius less than one `d` is the inverse of the chart composed with the
inversion in the unit circle. -/
theorem exists_plane_parametrisation {S : Set (EuclideanSpace ℝ (Fin 3))}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0})
    (hK : ∀ t : ℝ, K₀ 0 t = φ.symm !₂[0, Real.cos t, Real.sin t])
    (hF : IsOrientedSpan K₀ (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) ν)
    (h0 : Surface.IsOfType ↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) 0 1 0) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ d ∧ Function.Injective d ∧
      (∀ w, Function.Injective (fderiv ℝ d w)) ∧ Set.range d = S \ {φ.symm 0} ∧
      ∃ ρ₀ : ℝ, 1 / 2 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ w : ℂ, ρ₀ < ‖w‖ →
        d w = φ.symm (levelPoint 0 (EuclideanGeometry.inversion 0 1 w)) := by
  -- the set in the chart
  have htar : ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ≤ 2 → y ∈ φ.target := fun y hy =>
    hball (mem_closedBall_zero_iff.2 hy)
  have hS1 : ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ≤ 2 → y 0 = 0 → φ.symm y ∈ S := by
    intro y hy hy0
    have h1 : y ∈ φ.target ∩ {y | y 0 = 0} := ⟨htar y hy, hy0⟩
    rw [← hS] at h1
    obtain ⟨x, ⟨hx, hxS⟩, rfl⟩ := h1
    rwa [φ.left_inv hx]
  have hS2 : ∀ x ∈ S, x ∈ φ.source → (φ x) 0 = 0 := by
    intro x hxS hx
    have h1 : φ x ∈ φ.target ∩ {y | y 0 = 0} := hS ▸ mem_image_of_mem φ ⟨hx, hxS⟩
    exact h1.2
  have hF1 : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ < 2 →
      φ.symm (levelPoint 0 z) ∈ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} := by
    intro z h1 h2
    have hzn : ‖levelPoint 0 z‖ ≤ 2 := by
      rw [norm_levelPoint_zero]
      exact h2.le
    refine ⟨hS1 _ hzn (by simp [levelPoint]), ?_⟩
    rintro ⟨y, ⟨-, hy1⟩, hy⟩
    have h3 := φ.symm.injOn (htar y (by linarith)) (htar _ hzn) hy
    rw [h3, norm_levelPoint_zero] at hy1
    linarith
  have hF2 : ∀ x ∈ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}, x ∈ φ.source → ‖φ x‖ < 2 →
      (φ x) 0 = 0 ∧ 1 ≤ ‖planeCoord (φ x)‖ := by
    rintro x ⟨hxS, hxn⟩ hx -
    have h0 := hS2 x hxS hx
    refine ⟨h0, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    refine hxn ⟨φ x, ⟨h0, ?_⟩, φ.left_inv hx⟩
    have h1 : levelPoint 0 (planeCoord (φ x)) = φ x := by
      rw [← h0]
      exact levelPoint_planeCoord (φ x)
    rw [← h1, norm_levelPoint_zero]
    exact hlt
  -- the disc
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ :=
    exists_chartedSpace_of_isSurfaceAt hF.isSurfaceAt hF.isSurfaceWithEdgeAt
  obtain ⟨d, hd, hdinj, hdim, hdimm, ρ₀, hρ₀2, hρ₀1, hdout⟩ :=
    @exists_disc_parametrisation φ _ cs hm K₀ ν hφ hball hF1 hF2 hK hF h0 hsd hinj hbd
  have hin : ∀ w : ℂ, ‖w‖ ≤ 1 → d w ∈ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} := by
    intro w hw
    rw [← hdim]
    exact mem_image_of_mem d (mem_closedBall_zero_iff.2 hw)
  have hnorm : ∀ w : ℂ, 1 < ‖w‖ → ‖levelPoint 0 (EuclideanGeometry.inversion 0 1 w)‖ < 1 := by
    intro w hw
    rw [norm_levelPoint_zero, norm_inversion_zero_one]
    exact inv_lt_one_of_one_lt₀ hw
  have hout : ∀ w : ℂ, 1 < ‖w‖ → d w ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} := by
    intro w hw
    rw [hdout w (by linarith)]
    exact mem_image_of_mem _ ⟨by simp [levelPoint], hnorm w hw⟩
  have hzero : φ.symm 0 ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} :=
    mem_image_of_mem _ ⟨by simp, by simp⟩
  refine ⟨d, hd, ?_, hdimm, ?_, ρ₀, hρ₀2, hρ₀1, hdout⟩
  · -- injectivity
    intro w w' h
    by_cases hw : ‖w‖ ≤ 1 <;> by_cases hw' : ‖w'‖ ≤ 1
    · exact hdinj (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hw') h
    · exact absurd (h ▸ hout w' (not_le.1 hw')) (hin w hw).2
    · exact absurd (h.symm ▸ hout w (not_le.1 hw)) (hin w' hw').2
    · rw [not_le] at hw hw'
      rw [hdout w (by linarith), hdout w' (by linarith)] at h
      have h1 := φ.symm.injOn (htar _ (by linarith [hnorm w hw]))
        (htar _ (by linarith [hnorm w' hw'])) h
      exact EuclideanGeometry.inversion_injective 0 one_ne_zero (levelPoint_injective 0 h1)
  · -- the image
    apply Subset.antisymm
    · rintro _ ⟨w, rfl⟩
      by_cases hw : ‖w‖ ≤ 1
      · exact ⟨(hin w hw).1, fun h => (hin w hw).2 (h ▸ hzero)⟩
      · rw [not_le] at hw
        refine ⟨?_, fun h => ?_⟩
        · rw [hdout w (by linarith)]
          exact hS1 _ (by linarith [hnorm w hw]) (by simp [levelPoint])
        · rw [hdout w (by linarith)] at h
          have h1 : levelPoint 0 (EuclideanGeometry.inversion 0 1 w) = 0 :=
            φ.symm.injOn (htar _ (by linarith [hnorm w hw])) (htar 0 (by simp)) h
          have h2 : EuclideanGeometry.inversion (0 : ℂ) 1 w = 0 :=
            levelPoint_injective 0 (h1.trans levelPoint_zero_zero.symm)
          rw [(EuclideanGeometry.inversion_eq_center one_ne_zero).1 h2, norm_zero] at hw
          linarith
    · rintro x ⟨hxS, hx0⟩
      by_cases hxF : x ∈ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}
      · rw [← hdim] at hxF
        obtain ⟨w, -, rfl⟩ := hxF
        exact mem_range_self w
      · have hxD : x ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} :=
          not_not.1 fun hn => hxF ⟨hxS, hn⟩
        obtain ⟨y, ⟨hy0, hy1⟩, rfl⟩ := hxD
        have hy : levelPoint 0 (planeCoord y) = y := by
          rw [← hy0]
          exact levelPoint_planeCoord y
        have hu : planeCoord y ≠ 0 := by
          intro h
          rw [h, levelPoint_zero_zero] at hy
          exact hx0 (by rw [← hy]; rfl)
        have hun : ‖planeCoord y‖ < 1 := by
          rw [← norm_levelPoint_zero, hy]
          exact hy1
        have hw : 1 < ‖EuclideanGeometry.inversion (0 : ℂ) 1 (planeCoord y)‖ := by
          rw [norm_inversion_zero_one]
          exact (one_lt_inv₀ (norm_pos_iff.2 hu)).2 hun
        refine ⟨EuclideanGeometry.inversion (0 : ℂ) 1 (planeCoord y), ?_⟩
        rw [hdout _ (by linarith), EuclideanGeometry.inversion_inversion _ one_ne_zero, hy]

end Plane

end Knot

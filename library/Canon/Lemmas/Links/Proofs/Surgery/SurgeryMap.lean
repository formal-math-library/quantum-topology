import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# Surgery maps and surgeries on framed links given by tubes

Surgery on an oriented 3-manifold `Y` along a framed link is described twice in the library by a map
of `Y` to the result. `Manifold3.IsSurgeryMap` measures the surgery in a tube of period `2π`, with
coefficients `p / q`, and asks for new solid tori up to a choice of their longitudes;
`Canon.IsFramedSurgeryGluing` reads the tubes on the circle and exchanges the two circles of every
punctured tube. For the coefficient `0 / 1` both say the same of the map.

## Main results

* `Published.Links.SurgeryMap.isSurgeryMap_iff`: a map is a surgery map with coefficients `0 / 1`
  along a tube exactly when, with some new solid tori, it is a gluing for the framed link of the
  tube.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Published.Links.SurgeryMap

/-- The solid torus run backwards and twisted `s` times: `(z, w) ↦ (z⁻¹, zˢ w)`. -/
def twistBack (s : ℤ) :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun q := (q.1⁻¹, ((q.1 ^ s : Circle) : ℂ) * q.2)
  invFun q := (q.1⁻¹, ((q.1 ^ s : Circle) : ℂ) * q.2)
  left_inv q := Prod.ext (inv_inv _) (by
    show ((q.1⁻¹ ^ s : Circle) : ℂ) * (((q.1 ^ s : Circle) : ℂ) * q.2) = q.2
    rw [← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one, one_mul])
  right_inv q := Prod.ext (inv_inv _) (by
    show ((q.1⁻¹ ^ s : Circle) : ℂ) * (((q.1 ^ s : Circle) : ℂ) * q.2) = q.2
    rw [← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one, one_mul])
  contMDiff_toFun := contMDiff_fst.inv.prodMk
    ((contDiff_fst.mul contDiff_snd).contMDiff.comp
      ((Canon.contMDiff_coe_circle_zpow s).prodMk_space contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.inv.prodMk
    ((contDiff_fst.mul contDiff_snd).contMDiff.comp
      ((Canon.contMDiff_coe_circle_zpow s).prodMk_space contMDiff_snd))

/-- The change of coordinates of the solid torus on a point. -/
theorem twistBack_apply (s : ℤ) (q : Circle × ℂ) :
    twistBack s q = (q.1⁻¹, ((q.1 ^ s : Circle) : ℂ) * q.2) := rfl

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oY : Manifold.Orientation (𝓡 3) Y} {oN : Manifold.Orientation (𝓡 3) N}
  {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {ψ : Y → N}

/-- The exchange of the two circles of a punctured solid torus in exponential coordinates. -/
theorem exchangeCircles_exp (a u φ : ℝ) :
    Canon.exchangeCircles (Circle.exp a, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) =
      (Circle.exp φ, Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I)) := by
  have hn : ‖Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)‖ = Real.exp u := by
    simp [Complex.norm_exp]
  refine Prod.ext (Circle.ext ?_) ?_
  · have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I))
    rw [hn, Complex.exp_add, ← Complex.ofReal_exp,
      mul_right_inj' (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero u))] at h
    rw [Canon.exchangeCircles, Circle.coe_exp, Circle.coe_exp, Complex.exp_add, ← Complex.ofReal_exp]
    exact h
  · simp only [Canon.exchangeCircles, hn]
    rw [Circle.coe_exp, Complex.exp_add, Complex.ofReal_exp]

/-- A surgery map with coefficients `0 / 1` along a tube is a gluing for the framed link of the
tube, with suitable new solid tori. -/
theorem exists_isFramedSurgeryGluing {T : Knot.Tube L}
    (h : Manifold3.IsSurgeryMap oY T 0 1 oN ψ) :
    ∃ σ : Fin n → Circle × ℂ → N,
      Canon.IsFramedSurgeryGluing oY.toOther oN.toOther T.circleTube σ ψ := by
  have hat := fun {x} (hx : x ∈ L.complement) => h.contMDiffAt_preservesAt hx
  have hψ := h.injOn
  obtain ⟨hN, hT, k, r, s, hemb, -, -, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := h
  obtain ⟨K', T', hT'⟩ := Manifold3.SurgeryData.exists_tube hemb.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hr : ∀ i, r i = -1 := fun i => by
    have := hdet i
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at this
    omega
  have hU : (⋃ i, Canon.coreCircle (T.circleTube i)) = L.carrier := T.iUnion_coreCircle_circleTube
  have hmem : ∀ x, x ∈ (⋃ i, Canon.coreCircle (T.circleTube i))ᶜ ↔ x ∈ L.complement := fun x => by
    rw [hU]
    exact Iff.rfl
  -- the new solid tori at an angle
  have hσ : ∀ i (a : ℝ) (w : ℂ), (T'.circleTube i ∘ twistBack (s i)) (Circle.exp a, w) =
      k i (-a, ((Circle.exp a ^ s i : Circle) : ℂ) * w) := fun i a w => by
    show T'.circleTube i ((Circle.exp a)⁻¹, _) = _
    rw [← Circle.exp_neg, T'.circleTube_exp, hT']
  have hσ0 : ∀ i, Canon.coreCircle (T'.circleTube i ∘ twistBack (s i)) =
      range fun t : ℝ => k i (t, 0) := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨-Complex.arg (z : ℂ), ?_⟩
      have := hσ i (Complex.arg (z : ℂ)) 0
      rw [Circle.exp_arg, mul_zero] at this
      exact this.symm
    · rintro _ ⟨t, rfl⟩
      refine ⟨Circle.exp (-t), ?_⟩
      have := hσ i (-t) 0
      rw [neg_neg, mul_zero] at this
      exact this
  refine ⟨fun i => T'.circleTube i ∘ twistBack (s i),
    { link := T.isFramedLinkTubes_circleTube hT
      newTube_isOpenEmbedding := fun i =>
        (T'.isOpenEmbedding_circleTube i).comp (twistBack (s i)).toHomeomorph.isOpenEmbedding
      newTube_isLocalDiffeomorph := fun i p =>
        ((twistBack (s i)).isLocalDiffeomorph p).comp (𝓡 3) N
          (T'.isLocalDiffeomorph_circleTube i _)
      newTube_disjoint := fun i j hij => ?_
      contMDiffOn := fun x hx => (hat ((hmem x).1 hx)).1.contMDiffWithinAt
      injOn := fun x hx y hy e => hψ ((hmem x).1 hx) ((hmem y).1 hy) e
      image_compl := ?_
      orientation := fun x hx => ?_
      gluing := fun i z x hx => ?_
      nhds_le_map := fun p _ hp => absurd hp (Canon.not_isBoundaryPoint p) }⟩
  · show Disjoint (Canon.coreCircle (T'.circleTube i ∘ twistBack (s i)))
      (Canon.coreCircle (T'.circleTube j ∘ twistBack (s j)))
    rw [hσ0, hσ0, disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', e⟩
    exact hij (hinj _ _ _ _ _ _ e).1.symm
  · simp only [hσ0]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩ hm
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      exact hcore i t ⟨⟨x, (hmem x).1 hx⟩, e.symm⟩
    · rcases (hcov ▸ mem_univ y : y ∈ _ ∪ _) with ⟨x, rfl⟩ | hx
      · exact mem_image_of_mem ψ ((hmem x).2 x.2)
      · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx
        rcases eq_or_ne w 0 with rfl | hw
        · exact absurd (mem_iUnion.2 ⟨i, mem_range_self t⟩) hy
        · obtain ⟨x, -, -, e, -⟩ := Manifold3.SurgeryData.exists_tube_eq hglue i (x := (t, w)) hw
          exact ⟨x, (hmem x).2 x.2, e.symm⟩
  · refine (oY.preservesAt_iff_other oN ψ x).1 (hat ((hmem x).1 fun hm => ?_)).2
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hx i hi
  · obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨u, φ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hx
    have hpow : ((Circle.exp φ ^ s i : Circle) : ℂ) = Complex.exp ((s i * φ : ℝ) * Complex.I) := by
      rw [← Circle.exp_zsmul, Circle.coe_exp, zsmul_eq_mul]
    rw [exchangeCircles_exp, hσ, T.circleTube_exp, hpow, ← Complex.exp_add]
    refine (hglue i ⟨_, T.mem_complement i _ hx⟩ (-φ) u (a + s i * φ) ?_).trans ?_
    · simp only [Pi.zero_apply, Pi.one_apply, hr]
      refine congrArg (T i) (Prod.ext ?_ (congrArg Complex.exp ?_))
      · simp
      · simp
    · refine congrArg (k i) (Prod.ext rfl (congrArg Complex.exp ?_))
      push_cast
      ring

/-- A gluing for the framed link of a tube is a surgery map with coefficients `0 / 1` along the
tube. -/
theorem isSurgeryMap_of_isFramedSurgeryGluing [T2Space N] {T : Knot.Tube L}
    {σ : Fin n → Circle × ℂ → N}
    (g : Canon.IsFramedSurgeryGluing oY.toOther oN.toOther T.circleTube σ ψ) :
    Manifold3.IsSurgeryMap oY T 0 1 oN ψ := by
  have hT : T.PreservesOrientation oY := by
    obtain ⟨L₁, T₁, hT₁, hT₁', -⟩ := g.link.exists_tube
    intro i
    have h := hT₁ i
    rwa [show T₁ i = T i from (hT₁' i).trans (T.circleTube_comp_exp i)] at h
  have hU : (⋃ i, Canon.coreCircle (T.circleTube i)) = L.carrier := T.iUnion_coreCircle_circleTube
  have hmem : ∀ x, x ∈ (⋃ i, Canon.coreCircle (T.circleTube i))ᶜ ↔ x ∈ L.complement := fun x => by
    rw [hU]
    exact Iff.rfl
  have hat : ∀ x ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx =>
    g.isLocalDiffeomorphAt ((hmem x).2 hx)
  have hor : ∀ x ∈ L.complement, oY.PreservesAt oN ψ x := fun x hx =>
    (oY.preservesAt_iff_other oN ψ x).2 (g.preservesOrientationAt ((hmem x).2 hx))
  obtain ⟨hemb, hgs, ho⟩ := Manifold3.isOpenEmbedding_of_preservesAt (oY := oY) (oM := oN)
    (U := L.complement) (f := ψ) (fun x hx => (hat x hx).contMDiffAt) hor
    fun x hx y hy e => g.injOn ((hmem x).2 hx) ((hmem y).2 hy) e
  have hloc := fun i =>
    Manifold3.isLocalDiffeomorphAt_reversedCover (g.newTube_isLocalDiffeomorph i)
  -- off its core a new solid torus is the old one with its two angles exchanged
  have hglue : ∀ (i : Fin n) (t u θ : ℝ),
      ψ (T i (θ, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))) =
        Manifold3.reversedCover (σ i) (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) :=
    fun i t u θ => by
      rw [← T.circleTube_exp, g.gluing i _ _ (Complex.exp_ne_zero _), exchangeCircles_exp]
      rfl
  refine ⟨inferInstance, hT, fun i => Manifold3.reversedCover (σ i), fun _ => -1, fun _ => 0, hemb,
    hgs, ho, fun i x => (hloc i x).contMDiffAt, fun i x => ?_, ?_, fun i => by simp,
    fun i y t u θ hy => ?_, fun i j t t' w w' e => ?_, fun i t => ?_⟩
  · -- the sign is the same everywhere, and at a point off the core it is that of the old tube
    set S := Manifold3.surgeryMap T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0)
    let x₀ : ℝ × ℂ := Manifold3.expCoord (0, ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
    have hx₀ : x₀.2 ≠ 0 := Complex.exp_ne_zero _
    have hS : ∀ q : ℝ × ℂ, q.2 ≠ 0 →
        S (T i q) ∈ L.complement ∧ ψ (S (T i q)) = Manifold3.reversedCover (σ i) q := by
      rintro ⟨t, w⟩ hw
      obtain ⟨u, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw
      rw [show S (T i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) = _ from
        Clasper.TubeSurgery.surgeryMap_exchange_apply T i t u θ]
      exact ⟨T.mem_complement i _ (Complex.exp_ne_zero _), hglue i t u θ⟩
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) x₀ :=
      (T.contMDiff_self i x₀).mdifferentiableAt (by simp)
    have hSd : MDifferentiableAt (𝓡 3) (𝓡 3) S (T i x₀) :=
      (Manifold3.contMDiffAt_surgeryMap T _ _ _ _ i _).mdifferentiableAt (by simp)
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ (fun y _ => hloc i y) (mem_univ x₀) ?_ (mem_univ x)
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      ((hor _ (hS x₀ hx₀).1).comp (f := S ∘ T i)
        ((Manifold3.preservesAt_surgeryMap T hT (fun _ => by norm_num) i _).comp (hT i x₀) hSd hd)
        ((hat _ (hS x₀ hx₀).1).mdifferentiableAt (by simp)) (hSd.comp x₀ hd)) ?_
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hx₀] with q hq
      using (hS q hq).2
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : ∃ i, y ∈ Canon.coreCircle (σ i)
    · obtain ⟨i, z, rfl⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨i, (-Complex.arg (z : ℂ), 0), by
        simp [Manifold3.reversedCover, Circle.exp_arg]⟩)
    · obtain ⟨x, hx, rfl⟩ : y ∈ ψ '' (⋃ i, Canon.coreCircle (T.circleTube i))ᶜ := by
        rw [g.image_compl]
        simpa using hy
      exact Or.inl ⟨⟨x, (hmem x).1 hx⟩, rfl⟩
  · rw [hy]
    refine Eq.trans (congrArg (fun x => ψ (T i x)) ?_) (hglue i t u θ)
    simp
  · obtain ⟨rfl, h⟩ := g.newTube_injective e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    exact ⟨rfl, congrArg Prod.snd h, -m, by push_cast; linarith⟩
  · rintro ⟨y, e⟩
    exact g.map_notMem_core ((hmem y).2 y.2) i ⟨Circle.exp (-t), e.symm⟩

/-- **Surgery maps are gluings for framed links.** A map `ψ` is a surgery map
`Manifold3.IsSurgeryMap` with coefficients `0 / 1` along a tube exactly when its target is a
Hausdorff space and `ψ` is, with some new solid tori, a gluing `Canon.IsFramedSurgeryGluing` for
the framed link that the tube gives on the circle. -/
theorem isSurgeryMap_iff (T : Knot.Tube L) :
    Manifold3.IsSurgeryMap oY T 0 1 oN ψ ↔ T2Space N ∧ ∃ σ : Fin n → Circle × ℂ → N,
      Canon.IsFramedSurgeryGluing oY.toOther oN.toOther T.circleTube σ ψ :=
  ⟨fun h => ⟨h.1, exists_isFramedSurgeryGluing h⟩,
    fun ⟨_, _, g⟩ => isSurgeryMap_of_isFramedSurgeryGluing g⟩

end Published.Links.SurgeryMap

end

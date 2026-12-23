/-
Functions of the two ends of a bordism increase along the fields of the collars.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Interior
import Canon.Lemmas.Manifold.MorsePostcomp

/-!
# Functions which separate the two ends

A smooth function to the unit interval which is zero exactly at the incoming and one exactly at
the outgoing end, and has no critical point at the ends, increases along the collars near the
ends, uniformly as the ends are compact.  So in the coordinate of the interval it is tame for the
standard ends of the interior, whether or not it is a collar coordinate.

## Main definitions

* `BordismB.IsEndFunction W g`: such a function;
* `BordismB.IsInteriorModel W ι E f₀`: the standard ends `E` of the interior, whose height is
  read off `f₀` near the ends.

## Main results

* `BordismB.IsEndFunction.eventually_differential_pos`: the function increases near the ends;
* `BordismB.IsEndFunction.isTame`: tameness;
* `BordismB.exists_isInteriorModel`: there is a model.
-/

noncomputable section

open Set Filter Function Topology Canon HandleCalculus
open scoped Manifold ContDiff

namespace BordismB

section HalfLine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {L : Type*} [TopologicalSpace L] [ChartedSpace G L] {φ : EuclideanHalfSpace 1 × L → ℝ}

/-- The derivative in the direction of the half line. -/
def halfLineDeriv (J : ModelWithCorners ℝ F G) (φ : EuclideanHalfSpace 1 × L → ℝ)
    (q : EuclideanHalfSpace 1 × L) : ℝ :=
  (mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) φ q : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ)
    (EuclideanSpace.single 0 1, 0)

/-- The derivative in the direction of the half line is continuous. -/
theorem continuous_halfLineDeriv [IsManifold J ∞ L]
    (hφ : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ φ) : Continuous (halfLineDeriv J φ) := by
  have h1 : Continuous fun p : EuclideanHalfSpace 1 =>
      (⟨p, EuclideanSpace.single 0 1⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin 1)))))
  have h2 : Continuous fun y : L => (⟨y, 0⟩ : TangentBundle J L) :=
    (Bundle.contMDiff_zeroSection ℝ (F := F) (IB := J) (n := ∞)
      (TangentSpace J : L → Type _)).continuous
  have h3 := (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1) (I' := J) (n := ∞)
    (M := EuclideanHalfSpace 1) (M' := L)).continuous.comp
      ((h1.comp continuous_fst).prodMk (h2.comp continuous_snd))
  have h4 := (hφ.continuous_tangentMap (by simp)).comp h3
  exact (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp h4).snd :)

/-- The derivative along a half line at a positive parameter. -/
theorem hasDerivAt_halfLineDeriv (hφ : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ φ) {s : ℝ}
    (hs : 0 < s) (y : L) :
    HasDerivAt (fun s' => φ (Manifold.halfLineMk s', y))
      (halfLineDeriv J φ (Manifold.halfLineMk s, y)) s := by
  set e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
  set D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) φ (Manifold.halfLineMk s, y) with hD
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡∂ 1).prod J)
      (fun s' : ℝ => ((Manifold.halfLineMk s', y) : EuclideanHalfSpace 1 × L)) s
      (e.prod (0 : ℝ →L[ℝ] F)) :=
    (Manifold.hasMFDerivAt_halfLineMk hs).prodMk (hasMFDerivAt_const y s)
  have hφd : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) φ (Manifold.halfLineMk s, y) D :=
    ((hφ _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasFDerivAt (fun s' => φ (Manifold.halfLineMk s', y))
      (D.comp (e.prod (0 : ℝ →L[ℝ] F))) s :=
    (HasMFDerivAt.comp (g := φ) s hφd hγ).hasFDerivAt
  refine h1.hasDerivAt.congr_deriv ?_
  show D (e 1, 0) = D (EuclideanSpace.single 0 1, 0)
  rw [show e 1 = EuclideanSpace.single 0 1 from Manifold.equivOfUnique_symm_eq_single (1 : ℝ)]

/-- A function which is non-negative, zero at the end and without critical point there has
positive derivative into the half line at the end. -/
theorem halfLineDeriv_pos [IsManifold J ∞ L] (hφ : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ φ)
    (hnn : ∀ q, 0 ≤ φ q) (h0 : ∀ y, φ (Manifold.halfLineMk 0, y) = 0) {y : L}
    (hne : mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) φ (Manifold.halfLineMk 0, y) ≠ 0) :
    0 < halfLineDeriv J φ (Manifold.halfLineMk 0, y) := by
  set D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) φ (Manifold.halfLineMk 0, y) with hD
  -- along the end the derivative vanishes
  have htan : ∀ v : F, D (0, v) = 0 := fun v => by
    have hι : HasMFDerivAt J ((𝓡∂ 1).prod J)
        (fun y' : L => ((Manifold.halfLineMk 0, y') : EuclideanHalfSpace 1 × L)) y
        ((0 : F →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (ContinuousLinearMap.id ℝ F)) :=
      (hasMFDerivAt_const (Manifold.halfLineMk 0) y).prodMk (hasMFDerivAt_id y)
    have hcomp := HasMFDerivAt.comp (g := φ) y ((hφ _).mdifferentiableAt (by simp)).hasMFDerivAt hι
    rw [show (φ ∘ fun y' : L => ((Manifold.halfLineMk 0, y') : EuclideanHalfSpace 1 × L)) =
      fun _ => (0 : ℝ) from funext h0] at hcomp
    have h2 := hcomp.mfderiv
    rw [mfderiv_const] at h2
    exact (DFunLike.congr_fun h2.symm v :)
  have hn : halfLineDeriv J φ (Manifold.halfLineMk 0, y) ≠ 0 := fun hz => hne (by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v₁, v₂⟩ := v
    change D (v₁, v₂) = 0
    have : (v₁, v₂) = v₁ 0 • ((EuclideanSpace.single 0 1, 0) :
        EuclideanSpace ℝ (Fin 1) × F) + (0, v₂) := by
      refine Prod.ext ?_ (by simp)
      ext i
      rw [Subsingleton.elim i 0]
      simp
    rw [this, map_add, map_smul, htan, add_zero]
    exact (congrArg (v₁ 0 • ·) hz).trans (smul_zero _))
  refine (lt_or_gt_of_ne hn).resolve_left fun hneg => ?_
  have hc : Continuous fun s => halfLineDeriv J φ (Manifold.halfLineMk s, y) :=
    (continuous_halfLineDeriv hφ).comp (Manifold.continuous_halfLineMk.prodMk continuous_const)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto 0).eventually (eventually_lt_nhds hneg))
  have hanti : StrictAntiOn (fun s => φ (Manifold.halfLineMk s, y)) (Icc 0 (δ / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hφ.continuous.comp
      (Manifold.continuous_halfLineMk.prodMk continuous_const)).continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_halfLineDeriv hφ hs.1 y).deriv]
    refine hb ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2]
  have h1 := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (half_pos hδ)
  simp only [h0] at h1
  exact absurd (hnn _) h1.not_ge

end HalfLine

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- A smooth function to the unit interval, zero exactly at the incoming and one exactly at the
outgoing end, with no critical point at the ends. -/
structure IsEndFunction (W : BordismB M N) (g : W.carrier → ℝ) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g
  /-- The values lie in the unit interval. -/
  mem_Icc : ∀ x, g x ∈ Icc (0 : ℝ) 1
  /-- Zero is taken at the incoming end. -/
  eq_zero_iff : ∀ x, g x = 0 ↔ x ∈ range W.inEnd
  /-- One is taken at the outgoing end. -/
  eq_one_iff : ∀ x, g x = 1 ↔ x ∈ range W.outEnd
  /-- The critical points are interior. -/
  isInteriorPoint : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g x →
    (𝓡∂ (m + 1)).IsInteriorPoint x

/-- The incoming end is the collar at parameter zero. -/
theorem range_inEnd (W : BordismB M N) :
    range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · rintro ⟨⟨p, y⟩, hp, rfl⟩
    refine ⟨y, ?_⟩
    show W.inCollar (Manifold.halfLineMk 0, y) = _
    rw [← Manifold.halfLineMk_coord p, show Manifold.halfLineCoord p = 0 from hp]

/-- The outgoing end is the collar at parameter zero. -/
theorem range_outEnd (W : BordismB M N) :
    range W.outEnd = W.outCollar '' {p | p.1.1 0 = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · rintro ⟨⟨p, y⟩, hp, rfl⟩
    refine ⟨y, ?_⟩
    show W.outCollar (Manifold.halfLineMk 0, y) = _
    rw [← Manifold.halfLineMk_coord p, show Manifold.halfLineCoord p = 0 from hp]

/-- The boundary consists of the two ends. -/
theorem boundary_eq_union_ends (W : BordismB M N) :
    (𝓡∂ (m + 1)).boundary W.carrier = range W.inEnd ∪ range W.outEnd := by
  rw [range_inEnd, range_outEnd, W.boundary_eq]

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [IsManifold (𝓡 (m + 1)) ∞ U]

/-- The interior with standard ends: the field is that of the collars near the ends, and the
height is `f₀` in the coordinate of the interval there. -/
structure IsInteriorModel (W : BordismB M N) [Nonempty M.carrier] [Nonempty N.carrier]
    (ι : U → W.carrier) (E : Ends (m + 1) U) (f₀ : W.carrier → ℝ) : Prop where
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding ι
  /-- The image is the interior. -/
  range_eq : range ι = (𝓡∂ (m + 1)).interior W.carrier
  /-- The field is that of the collars. -/
  isCollarField : IsCollarField W ι E.field
  /-- The reference function separates the ends. -/
  isEndFunction : IsEndFunction W f₀
  /-- Near the ends the height is the reference function in the coordinate of the interval. -/
  eventually_height : ∀ᶠ u in cocompact U, E.height u = endCoord (f₀ (ι u))

/-- An adapted Morse function of the collars separates the ends. -/
theorem isEndFunction_of_isAdapted {f : W.carrier → ℝ}
    (hf : Canon.IsAdaptedMorseFunction (𝓡∂ (m + 1)) f (W.inCollar '' {p | p.1.1 0 = 0})
      (W.outCollar '' {p | p.1.1 0 = 0})) : IsEndFunction W f := by
  refine ⟨hf.isMorse.1, hf.mem_Icc, fun x => ?_, fun x => ?_, fun x hx => (hf.isMorse.2 x hx).1⟩
  · rw [range_inEnd, ← hf.preimage_zero]
    rfl
  · rw [range_outEnd, ← hf.preimage_one]
    rfl

/-- There is a model of the interior. -/
theorem exists_isInteriorModel (W : BordismB M N) [Nonempty M.carrier] [Nonempty N.carrier] :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : T2Space U) (_ : SigmaCompactSpace U)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U) (_ : IsManifold (𝓡 (m + 1)) ∞ U)
      (ι : U → W.carrier) (E : Ends (m + 1) U) (f₀ : W.carrier → ℝ),
      IsInteriorModel W ι E f₀ := by
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := W.exists_interior
  obtain ⟨E, hE, hEf⟩ := exists_interior_ends hι he hr
  obtain ⟨f₀, δ, hf₀, hh₀, -⟩ := exists_isCollaredHeight (W := W)
  obtain ⟨heq, -⟩ := hEf f₀ δ _ _ hf₀ hh₀
  exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, E, f₀,
    hι, he, hr, hE, isEndFunction_of_isAdapted hf₀, heq.mono fun u hu => hu.symm⟩

namespace IsEndFunction

variable {g g' : W.carrier → ℝ}

/-- Interior points have values strictly between the ends. -/
theorem mem_Ioo (hg : IsEndFunction W g) {x : W.carrier}
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) : g x ∈ Ioo (0 : ℝ) 1 := by
  have hnb : x ∉ range W.inEnd ∪ range W.outEnd := fun h =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      (show x ∈ (𝓡∂ (m + 1)).boundary W.carrier from W.boundary_eq_union_ends ▸ h)
  exact ⟨(hg.mem_Icc x).1.lt_of_ne fun h => hnb (.inl ((hg.eq_zero_iff x).1 h.symm)),
    (hg.mem_Icc x).2.lt_of_ne fun h => hnb (.inr ((hg.eq_one_iff x).1 h))⟩

/-- Points with values strictly between the ends are interior. -/
theorem isInteriorPoint_of_mem_Ioo (hg : IsEndFunction W g) {x : W.carrier}
    (hx : g x ∈ Ioo (0 : ℝ) 1) : (𝓡∂ (m + 1)).IsInteriorPoint x := by
  refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => ?_
  replace hb : x ∈ range W.inEnd ∪ range W.outEnd := W.boundary_eq_union_ends ▸ hb
  rcases hb with h | h
  · exact hx.1.ne' ((hg.eq_zero_iff x).2 h)
  · exact hx.2.ne ((hg.eq_one_iff x).2 h)

variable [Nonempty M.carrier] [Nonempty N.carrier] {ι : U → W.carrier} {E : Ends (m + 1) U}
  {f₀ : W.carrier → ℝ}

/-- The values on the interior lie strictly between the ends. -/
theorem mem_Ioo_apply (hg : IsEndFunction W g) (hM : IsInteriorModel W ι E f₀) (u : U) :
    g (ι u) ∈ Ioo (0 : ℝ) 1 :=
  hg.mem_Ioo (((hM.isLocalDiffeomorph u).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint)

/-- The strips inside the open interval are compact in the interior. -/
theorem isCompact_preimage (hg : IsEndFunction W g) (hM : IsInteriorModel W ι E f₀) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) : IsCompact {u | g (ι u) ∈ Icc a b} := by
  refine hM.isOpenEmbedding.toIsEmbedding.isInducing.isCompact_preimage'
    (K := g ⁻¹' Icc a b) (isClosed_Icc.preimage hg.contMDiff.continuous).isCompact fun x hx => ?_
  rw [hM.range_eq]
  exact hg.isInteriorPoint_of_mem_Ioo ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩

/-- At the upper end the function tends to one. -/
theorem eventually_top (hg : IsEndFunction W g) (hM : IsInteriorModel W ι E f₀) {η : ℝ}
    (hη : η < 1) : ∀ᶠ u in E.top, η < g (ι u) := by
  have hf := hM.isEndFunction
  obtain ⟨ξ, hξ, hξ1⟩ : ∃ ξ, (∀ x, g x ≤ η → f₀ x ≤ ξ) ∧ ξ < 1 := by
    rcases ({x | g x ≤ η}).eq_empty_or_nonempty with he | hne
    · exact ⟨0, fun x hx => absurd (show x ∈ {x | g x ≤ η} from hx) (he ▸ notMem_empty x),
        one_pos⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := (isClosed_le hg.contMDiff.continuous continuous_const).isCompact
        |>.exists_isMaxOn hne hf.contMDiff.continuous.continuousOn
      refine ⟨f₀ x₀, fun x hx => hmax hx, (hf.mem_Icc x₀).2.lt_of_ne fun h => ?_⟩
      have := (hg.eq_one_iff x₀).2 ((hf.eq_one_iff x₀).1 h)
      linarith [show g x₀ ≤ η from hx₀]
  refine eventually_inf_principal.2 ?_
  filter_upwards [hM.eventually_height,
    (hf.isCompact_preimage hM (a := 1 / 2) (b := max ξ (1 / 2)) one_half_pos
      (max_lt hξ1 (by norm_num))).compl_mem_cocompact] with u hu hc (hp : 0 < E.height u)
  rw [mem_compl_iff, mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le, not_le] at hc
  rw [hu] at hp
  have hs := hf.mem_Ioo_apply hM u
  rcases hc with h | h
  · have : Real.log (f₀ (ι u)) ≤ Real.log (1 - f₀ (ι u)) := Real.log_le_log hs.1 (by linarith)
    simp only [endCoord] at hp
    linarith
  · by_contra! hle
    linarith [hξ _ hle, le_max_left ξ (1 / 2)]

/-- At the lower end the function tends to zero. -/
theorem eventually_bot (hg : IsEndFunction W g) (hM : IsInteriorModel W ι E f₀) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ u in E.bot, g (ι u) < η := by
  have hf := hM.isEndFunction
  obtain ⟨ξ, hξ, hξ0⟩ : ∃ ξ, (∀ x, η ≤ g x → ξ ≤ f₀ x) ∧ 0 < ξ := by
    rcases ({x | η ≤ g x}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, fun x hx => absurd (show x ∈ {x | η ≤ g x} from hx) (he ▸ notMem_empty x),
        one_pos⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (isClosed_le continuous_const hg.contMDiff.continuous).isCompact
        |>.exists_isMinOn hne hf.contMDiff.continuous.continuousOn
      refine ⟨f₀ x₀, fun x hx => hmin hx, (hf.mem_Icc x₀).1.lt_of_ne fun h => ?_⟩
      have := (hg.eq_zero_iff x₀).2 ((hf.eq_zero_iff x₀).1 h.symm)
      linarith [show η ≤ g x₀ from hx₀]
  refine eventually_inf_principal.2 ?_
  filter_upwards [hM.eventually_height,
    (hf.isCompact_preimage hM (a := min ξ (1 / 2)) (b := 1 / 2) (lt_min hξ0 one_half_pos)
      (by norm_num)).compl_mem_cocompact] with u hu hc (hp : E.height u < 0)
  rw [mem_compl_iff, mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le, not_le] at hc
  rw [hu] at hp
  have hs := hf.mem_Ioo_apply hM u
  rcases hc with h | h
  · by_contra! hle
    linarith [hξ _ hle, min_le_left ξ (1 / 2)]
  · have : Real.log (1 - f₀ (ι u)) ≤ Real.log (f₀ (ι u)) :=
      Real.log_le_log (by linarith [hs.2]) (by linarith)
    simp only [endCoord] at hp
    linarith

omit [IsManifold (𝓡 (m + 1)) ∞ U] [Nonempty M.carrier] [Nonempty N.carrier] in
/-- A function on the bordism read along a collar field. -/
theorem differential_comp_collarField {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L] [Nonempty L]
    {c : EuclideanHalfSpace 1 × L → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hi : Injective c)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g)
    (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι) {u : U}
    {v : EuclideanSpace ℝ (Fin (m + 1))}
    {p : EuclideanHalfSpace 1 × L} (hp : c p = ι u)
    (hp0 : Manifold.halfLineCoord p.1 ∈ Ioo (0 : ℝ) 1)
    (hv : mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m))
      (Manifold.collarCoord c (fun s => σ * endCoord s) ∘ ι) u v =
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) :
    differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (g ∘ ι) u v =
      σ * deriv Real.sigmoid (endCoord (Manifold.halfLineCoord p.1)) *
        halfLineDeriv (𝓡 m) (g ∘ c) p := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set ρ := Manifold.collarCoord c (fun s => σ * endCoord s) ∘ ι with hρ
  have hρd : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ u :=
    (hι u).comp _ _ (hp ▸ isLocalDiffeomorphAt_endCollarCoord hc hi hσ hp0)
  set K : ℝ × L → ℝ := fun q => g (c (Manifold.halfLineMk (Real.sigmoid (σ * q.1)), q.2)) with hK
  have hKs : ContMDiff (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ K := by
    refine (hg.comp hc.contMDiff).comp ((Manifold.contMDiff_halfLineMk_comp ?_
      (fun q => (Real.sigmoid_pos _).le)).prodMk contMDiff_snd)
    exact (((contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul contDiff_id)).contMDiff).comp
      contMDiff_fst
  have hin : ∀ᶠ w in 𝓝 u, ∃ q, c q = ι w ∧ Manifold.halfLineCoord q.1 ∈ Ioo (0 : ℝ) 1 := by
    have hop : IsOpen (c '' {q | Manifold.halfLineCoord q.1 ∈ Ioo (0 : ℝ) 1}) :=
      hc.isLocalHomeomorph.isOpenMap _ (isOpen_Ioo.preimage
        (Manifold.continuous_halfLineCoord.comp continuous_fst))
    filter_upwards [(hι u).contMDiffAt.continuousAt.eventually_mem
      (hop.mem_nhds
      (show ι u ∈ c '' {q | Manifold.halfLineCoord q.1 ∈ Ioo (0 : ℝ) 1} from ⟨p, hp0, hp⟩))]
      with w hw
    obtain ⟨q, hq, hqw⟩ := hw
    exact ⟨q, hqw, hq⟩
  have heq : g ∘ ι =ᶠ[𝓝 u] K ∘ ρ := by
    filter_upwards [hin] with w hw
    obtain ⟨q, hqw, hq⟩ := hw
    simp only [comp_apply, hK, hρ, ← hqw, Manifold.collarCoord_apply hi, ← mul_assoc, hσσ,
      one_mul, sigmoid_endCoord hq, Manifold.halfLineMk_coord]
  have hv' : differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (g ∘ ι) u v =
      (mfderiv (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) K (ρ u) : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        ((1 : ℝ), 0) := by
    rw [differential, heq.mfderiv_eq, mfderiv_comp u ((hKs _).mdifferentiableAt (by simp))
      (hρd.mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) K (ρ u) ·) hv
  set τ : ℝ := σ * endCoord (Manifold.halfLineCoord p.1) with hτ
  have hρu : ρ u = (τ, p.2) := by
    simp [hρ, hτ, ← hp, Manifold.collarCoord_apply hi]
  have hστ : σ * τ = endCoord (Manifold.halfLineCoord p.1) := by rw [hτ, ← mul_assoc, hσσ, one_mul]
  have h1 : HasDerivAt (fun t => K (t, p.2))
      ((mfderiv (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) K (τ, p.2) : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        ((1 : ℝ), 0)) τ := by
    set D : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      mfderiv (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) K (τ, p.2)
    have hγ : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 m)) (fun t : ℝ => ((t, p.2) : ℝ × L)) τ
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))) :=
      (hasMFDerivAt_id τ).prodMk (hasMFDerivAt_const p.2 τ)
    have hKd : HasMFDerivAt (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) K (τ, p.2) D :=
      ((hKs _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h : HasFDerivAt (fun t => K (t, p.2))
        (D.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m)))) τ :=
      (HasMFDerivAt.comp (g := K) τ hKd hγ).hasFDerivAt
    exact h.hasDerivAt
  have h2 : HasDerivAt (fun t => K (t, p.2))
      (halfLineDeriv (𝓡 m) (g ∘ c) p *
        (deriv Real.sigmoid (endCoord (Manifold.halfLineCoord p.1)) * σ)) τ := by
    have hs : HasDerivAt (fun t => Real.sigmoid (σ * t))
        (deriv Real.sigmoid (σ * τ) * σ) τ := by
      exact (((contDiff_sigmoid.differentiable (by simp)) (σ * τ)).hasDerivAt.comp τ
        ((hasDerivAt_id' τ).const_mul σ)).congr_deriv (by simp)
    have h3 := hasDerivAt_halfLineDeriv (J := 𝓡 m) (φ := g ∘ c) (hg.comp hc.contMDiff)
      (s := Real.sigmoid (σ * τ)) (Real.sigmoid_pos _) p.2
    have h4 := h3.comp τ hs
    rw [hστ, sigmoid_endCoord hp0, Manifold.halfLineMk_coord] at h4
    exact h4
  rw [hv', hρu, h1.unique h2]
  ring

/-- Near the ends the function increases along the standard field. -/
theorem eventually_differential_pos (hg : IsEndFunction W g) (hM : IsInteriorModel W ι E f₀) :
    ∀ᶠ u in cocompact U, 0 < differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (g ∘ ι) u (E.field u) := by
  have hg' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun x => 1 - g x :=
    contMDiff_const.sub hg.contMDiff
  have hne : ∀ x, x ∈ range W.inEnd ∪ range W.outEnd →
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx h =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (hg.isInteriorPoint x ⟨(hg.contMDiff x).mdifferentiableAt (by simp), h⟩)
      (show x ∈ (𝓡∂ (m + 1)).boundary W.carrier from W.boundary_eq_union_ends ▸ hx)
  have key : ∀ {L : Type} [TopologicalSpace L] [CompactSpace L]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L]
      (c : EuclideanHalfSpace 1 × L → W.carrier) (h : W.carrier → ℝ),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c →
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h → (∀ x, 0 ≤ h x) →
      (∀ y, h (c (Manifold.halfLineMk 0, y)) = 0) →
      (∀ y, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h (c (Manifold.halfLineMk 0, y)) ≠ 0) →
      ∃ δ, 0 < δ ∧ ∀ p, Manifold.halfLineCoord p.1 < δ → 0 < halfLineDeriv (𝓡 m) (h ∘ c) p := by
    intro L _ _ _ _ c h hc hh hnn h0 hd
    have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ (h ∘ c) := hh.comp hc.contMDiff
    exact Manifold.exists_forall_halfLineCoord_lt_mem
      (isOpen_lt continuous_const (continuous_halfLineDeriv hs)) fun y =>
        halfLineDeriv_pos hs (fun q => hnn _) h0 fun hz => hd y (by
          refine ContinuousLinearMap.ext fun w => ?_
          obtain ⟨w', rfl⟩ := ((hc _).mfderivToContinuousLinearEquiv (by simp)).surjective w
          have h2 := DFunLike.congr_fun hz w'
          rw [mfderiv_comp _ ((hh _).mdifferentiableAt (by simp))
            ((hc _).mdifferentiableAt (by simp))] at h2
          exact h2)
  obtain ⟨δ₁, hδ₁, hin⟩ := key W.inCollar g W.isLocalDiffeomorph_inCollar hg.contMDiff
    (fun x => (hg.mem_Icc x).1) (fun y => (hg.eq_zero_iff _).2 ⟨y, rfl⟩)
    fun y => hne _ (.inl ⟨y, rfl⟩)
  obtain ⟨δ₂, hδ₂, hout⟩ := key W.outCollar (fun x => 1 - g x) W.isLocalDiffeomorph_outCollar hg'
    (fun x => sub_nonneg.2 (hg.mem_Icc x).2)
    (fun y => by
      show 1 - g (W.outEnd y) = 0
      rw [(hg.eq_one_iff _).2 ⟨y, rfl⟩, sub_self])
    fun y hz => hne _ (.inr ⟨y, rfl⟩) ((Manifold.isCriticalPoint_postcomp_iff
      (g := fun z : ℝ => 1 - z) ((hg.contMDiff _).mdifferentiableAt (by simp))
      (differentiableAt_id.const_sub 1) (by simp)).1
        ⟨(hg' _).mdifferentiableAt (by simp), hz⟩).2
  obtain ⟨δ, hδ, hδ₁', hδ₂', hδh⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ 1 / 2 :=
    ⟨min (min δ₁ δ₂) (1 / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  set S : Set W.carrier := W.inCollar '' {p | Manifold.halfLineCoord p.1 < δ} ∪
    W.outCollar '' {p | Manifold.halfLineCoord p.1 < δ}
  have hS : IsOpen S := (W.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenMap _
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)).union
    (W.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenMap _
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const))
  have hcK : IsCompact (ι ⁻¹' Sᶜ) := by
    refine hM.isOpenEmbedding.toIsEmbedding.isInducing.isCompact_preimage'
      hS.isClosed_compl.isCompact fun x hx => ?_
    rw [hM.range_eq]
    refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => hx ?_
    replace hb : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
    rw [W.boundary_eq] at hb
    rcases hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact .inl ⟨p, (show p.1.1 0 = 0 from hp).trans_lt hδ, rfl⟩
    · exact .inr ⟨p, (show p.1.1 0 = 0 from hp).trans_lt hδ, rfl⟩
  have hpos : ∀ {s : ℝ}, 0 < deriv Real.sigmoid s := fun {s} => by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos s) (sub_pos.2 (Real.sigmoid_lt_one s))
  filter_upwards [hcK.compl_mem_cocompact, hM.isCollarField] with u hu hX
  rw [mem_compl_iff, mem_preimage, mem_compl_iff, not_not] at hu
  rcases hu with ⟨p, hp, hpu⟩ | ⟨p, hp, hpu⟩
  · replace hp : Manifold.halfLineCoord p.1 < δ := hp
    have hp0 : Manifold.halfLineCoord p.1 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨(Manifold.halfLineCoord_nonneg _).lt_of_ne fun h => ?_, by linarith⟩
      have := hg.mem_Ioo_apply hM u
      rw [← hpu, (hg.eq_zero_iff _).2 (W.range_inEnd ▸ ⟨p, h.symm, rfl⟩)] at this
      exact lt_irrefl _ this.1
    rw [differential_comp_collarField W.isLocalDiffeomorph_inCollar W.injective_inCollar
      (.inl rfl) hg.contMDiff hM.isLocalDiffeomorph hpu hp0 (hX.1 p hpu (by linarith))]
    exact mul_pos (by rw [one_mul]; exact hpos) (hin p (by linarith))
  · replace hp : Manifold.halfLineCoord p.1 < δ := hp
    have hp0 : Manifold.halfLineCoord p.1 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨(Manifold.halfLineCoord_nonneg _).lt_of_ne fun h => ?_, by linarith⟩
      have := hg.mem_Ioo_apply hM u
      rw [← hpu, (hg.eq_one_iff _).2 (W.range_outEnd ▸ ⟨p, h.symm, rfl⟩)] at this
      exact lt_irrefl _ this.2
    rw [differential_comp_collarField W.isLocalDiffeomorph_outCollar W.injective_outCollar
      (.inr rfl) hg.contMDiff hM.isLocalDiffeomorph hpu hp0 (hX.2 p hpu (by linarith))]
    have h' : halfLineDeriv (𝓡 m) ((fun x => 1 - g x) ∘ W.outCollar) p =
        -halfLineDeriv (𝓡 m) (g ∘ W.outCollar) p := by
      have hd := Manifold.mfderiv_postcomp (g := fun z : ℝ => 1 - z)
        (((hg.contMDiff.comp W.isLocalDiffeomorph_outCollar.contMDiff) p).mdifferentiableAt
          (by simp)) (differentiableAt_id.const_sub 1)
      refine (DFunLike.congr_fun hd _).trans ?_
      simp [halfLineDeriv]
      rfl
    have := hout p (by linarith)
    rw [h'] at this
    nlinarith [hpos (s := endCoord (Manifold.halfLineCoord p.1))]

/-- In the coordinate of the interval, shifted and scaled, the function is tame. -/
theorem isTame (hg : IsEndFunction W g) (hM : IsInteriorModel W ι E f₀) {c d : ℝ} (hd : 0 < d) :
    E.IsTame fun u => (endCoord (g (ι u)) - c) / d where
  tendsto_top := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hg.eventually_top hM (η := Real.sigmoid (b * d + c))
      (Real.sigmoid_lt_one _)] with u hu
    have hs := hg.mem_Ioo_apply hM u
    rw [le_div_iff₀ hd, le_sub_iff_add_le]
    by_contra! hlt
    have := Real.sigmoid_strictMono hlt
    rw [sigmoid_endCoord hs] at this
    linarith
  tendsto_bot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hg.eventually_bot hM (η := Real.sigmoid (b * d + c))
      (Real.sigmoid_pos _)] with u hu
    have hs := hg.mem_Ioo_apply hM u
    rw [div_le_iff₀ hd, sub_le_iff_le_add]
    by_contra! hlt
    have := Real.sigmoid_strictMono hlt
    rw [sigmoid_endCoord hs] at this
    linarith
  pos := by
    filter_upwards [hg.eventually_differential_pos hM] with u hu
    have hs := hg.mem_Ioo_apply hM u
    have he : HasDerivAt (fun s => (endCoord s - c) / d) (deriv endCoord (g (ι u)) / d)
        (g (ι u)) :=
      (((contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
        (by simp)).hasDerivAt.sub_const c).div_const d
    have hpd : 0 < deriv endCoord (g (ι u)) := by
      refine (lt_or_gt_of_ne (deriv_endCoord_ne_zero hs).symm).resolve_right fun hlt => ?_
      have h1 : HasDerivAt endCoord ((g (ι u))⁻¹ + (1 - g (ι u))⁻¹) (g (ι u)) := by
        refine ((Real.hasDerivAt_log hs.1.ne').sub
          (((hasDerivAt_id _).const_sub 1).log (sub_pos.2 hs.2).ne')).congr_deriv ?_
        simp only [neg_div, sub_neg_eq_add, one_div]
      rw [h1.deriv] at hlt
      linarith [inv_pos.2 hs.1, inv_pos.2 (sub_pos.2 hs.2)]
    have hgd : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (g ∘ ι) u :=
      ((hg.contMDiff.comp hM.isLocalDiffeomorph.contMDiff) u).mdifferentiableAt (by simp)
    refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun (Manifold.mfderiv_postcomp
      (g := fun s => (endCoord s - c) / d) hgd he.differentiableAt) (E.field u)).symm
    show (0 : ℝ) < deriv (fun s => (endCoord s - c) / d) (g (ι u)) *
      differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (g ∘ ι) u (E.field u)
    rw [he.deriv]
    exact mul_pos (div_pos hpd hd) hu

end IsEndFunction

end BordismB

end

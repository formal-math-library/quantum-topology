/-
Whitney models whose pushed circle bounds a disc, in a spin open set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnCircle
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnPushed
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnedTubes
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.BoundingDisc

/-!
# Models whose pushed circle bounds

Let a path connected open set `S` meet a Whitney model in the complement of the two sheets, inside
a spin open set, and let the circles of the model be contractible in `S`.  A turn over the upper
arc changes by one the value on the pushed circle of a class odd on turns, so after one turn or
none the circle takes the value of a circle in a ball and bounds a disc in `S` with the framing of
the model.

## Main results

* `FurtherProofs.CyclicFour.exists_boundingModel`: the turned model and the disc.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall SimplyConnectedFour
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

variable {X : ClosedFour} {S O : Set X.carrier}

/-- The circles in `S` read through `Θ` on `N` are contractible in `S`. -/
def IsContracted (S : Set X.carrier) (Θ : ℂ × ℂ → X.carrier) (N : Set (ℂ × ℂ)) : Prop :=
  ∀ c : C(Circle, ↥S), (∃ c' : C(Circle, ℂ × ℂ), ∀ θ, c' θ ∈ N ∧ (c θ : X.carrier) = Θ (c' θ)) →
    c.Nullhomotopic

/-- Circles read through a second map into the image are read through the first one. -/
theorem IsContracted.of_mapsTo {Θ e : ℂ × ℂ → X.carrier} {N V : Set (ℂ × ℂ)}
    (h : IsContracted S Θ N) (hN : IsOpen N)
    (hΘ : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ z) (hinj : InjOn Θ N)
    (heN : MapsTo e V (Θ '' N)) : IsContracted S e V := by
  rintro c ⟨c', hc'⟩
  choose w hw hwe using fun θ => heN (hc' θ).1
  refine h c ⟨⟨w, continuous_iff_continuousAt.2 fun θ₀ => ?_⟩, fun θ =>
    ⟨hw θ, (hc' θ).2.trans (hwe θ).symm⟩⟩
  obtain ⟨φ, hφ, heq⟩ := hΘ _ (hw θ₀)
  have hcΘ : ∀ θ, (c θ : X.carrier) = Θ (w θ) := fun θ => (hc' θ).2.trans (hwe θ).symm
  have hval : Continuous fun θ => (c θ : X.carrier) := continuous_subtype_val.comp c.continuous
  have hφc : φ (w θ₀) = c θ₀ := (heq hφ).symm.trans (hcΘ θ₀).symm
  have htgt : (c θ₀ : X.carrier) ∈ φ.target := hφc ▸ φ.map_source hφ
  have hsymm : ContinuousAt (fun θ => φ.symm (c θ : X.carrier)) θ₀ :=
    (φ.toOpenPartialHomeomorph.continuousAt_symm htgt).comp' (f := fun θ => (c θ : X.carrier))
      hval.continuousAt
  have h0 : φ.symm (c θ₀ : X.carrier) = w θ₀ := hφc ▸ φ.left_inv hφ
  have hev : (fun θ => φ.symm (c θ : X.carrier)) =ᶠ[𝓝 θ₀] w := by
    filter_upwards [hval.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds htgt),
      hsymm.preimage_mem_nhds (h0.symm ▸ hN.mem_nhds (hw θ₀))] with θ ht hN'
    refine hinj hN' (hw θ) ?_
    exact (heq (φ.map_target ht)).trans ((φ.right_inv ht).trans (hcΘ θ))
  exact hsymm.congr hev

/-- Contractible maps to a path connected space are homotopic. -/
theorem homotopic_of_nullhomotopic {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [PathConnectedSpace Y] {f g : C(A, Y)} (hf : f.Nullhomotopic) (hg : g.Nullhomotopic) :
    f.Homotopic g := by
  obtain ⟨y, hy⟩ := hf
  obtain ⟨z, hz⟩ := hg
  refine hy.trans (ContinuousMap.Homotopic.trans ?_ hz.symm)
  let γ := PathConnectedSpace.somePath y z
  exact ⟨{ toFun := fun q => γ q.1, continuous_toFun := by fun_prop,
           map_zero_left := fun _ => γ.source, map_one_left := fun _ => γ.target }⟩

/-- Equal tubes have equal frames. -/
private theorem frameLoop_congr_eq {U U' : CircleModel → X.carrier} (h : U = U')
    (hU : IsCircleTube X U) (hU' : IsCircleTube X U') (hB : ∀ θ, U (0, θ) ∈ S)
    (hB' : ∀ θ, U' (0, θ) ∈ S) : hU.frameLoop hB = hU'.frameLoop hB' := by
  subst h
  rfl

/-- **A model whose circle bounds.** -/
theorem exists_boundingModel (hS : IsOpen S) [PathConnectedSpace ↥S] (hO : IsOpen O) (hSO : S ⊆ O)
    {v : singularHomology 1 ↥(framesOn X.orientation O) →+ ZMod 2} (hv : IsTurnOdd v)
    {F F' : SphereModel → X.carrier} {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {Θ : ℂ × ℂ → X.carrier} {N : Set (ℂ × ℂ)} (hm : IsWhitneyModel F F' p q Θ N)
    (hNO : MapsTo Θ N O) (hoff : ∀ z ∈ N, Θ z ∈ S ↔ z ∉ sheet ∪ sheet')
    (hnull : IsContracted S Θ N) :
    ∃ (Θ₁ : ℂ × ℂ → X.carrier) (N₁ : Set (ℂ × ℂ)) (ρ : Circle → ℝ) (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ)
      (E : ℂ × ℂ → X.carrier) (W : Set (ℂ × ℂ)),
      IsWhitneyModel F F' p q Θ₁ N₁ ∧ IsPushed ρ r τ N₁ ∧
      (∀ z ∈ N₁, Θ₁ z ∈ S ↔ z ∉ sheet ∪ sheet') ∧ Θ₁ '' N₁ ⊆ Θ '' N ∧
      (∀ z ∈ whitneyEdge ×ˢ ({0} : Set ℂ), Θ₁ z = Θ z) ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ E ∧ Injective E ∧ range E ⊆ S ∧
      IsOpen W ∧ (∀ θ, (radialPoint θ (ρ θ), (0 : ℂ)) ∈ W) ∧ EqOn E Θ₁ W := by
  classical
  -- the boxes and the circle
  obtain ⟨η, hη0, hη, hb, hb'⟩ := exists_turnBox_subset hm.isOpen hm.edge_subset
  let N₁ := turnNhd N η
  have hN₁o : IsOpen N₁ := (hm.isOpen.inter (isOpen_turnDomain η)).connectedComponentIn
  have he₁ : whitneyEdge ×ˢ {0} ⊆ N₁ := edge_subset_turnNhd hη0 hm.edge_subset
  have hm₁ : IsWhitneyModel F F' p q Θ N₁ :=
    hm.mono hN₁o he₁ fun z hz => (turnNhd_subset hz).1
  obtain ⟨ρ, r, hP₂⟩ := exists_isPushed (hN₁o.inter (isOpen_turnRoom η))
    (subset_inter he₁ (edge_subset_turnRoom hη0))
  have hP : ∀ τ, IsPushed ρ r τ N₁ := fun τ =>
    ⟨(hP₂ τ).contMDiff, (hP₂ τ).pos, (hP₂ τ).radius_lt, (hP₂ τ).mem_interior,
      fun _ hx => ⟨((hP₂ τ).range_subset hx).1.1, ((hP₂ τ).range_subset hx).2⟩,
      fun θ t ht hd => ((hP₂ τ).between_subset θ t ht hd).1⟩
  obtain ⟨o, ho⟩ := hm₁.exists_orientation isPreconnected_connectedComponentIn
  obtain ⟨τ, hU₀⟩ := hm₁.exists_isCircleTube_pushed hP
  obtain ⟨z, hz0, hz, -, -, hdeg'⟩ := (hP₂ τ).exists_turnCircle hη inter_subset_right
  set Q := pushedTube ρ r τ with hQdef
  let m' : C(Circle, Circle) := ⟨middleTurn (swapCircle z), hz.swap.continuous_middleTurn⟩
  have hQ : ∀ x, Q x ∈ N₁ \ (sheet ∪ sheet') := fun x => (hP τ).range_subset (mem_range_self x)
  have hQd : ∀ x, Q x ∈ turnDomain η := fun x => (turnNhd_subset (hQ x).1).2
  have hQl : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ Q :=
    (hP τ).isLocalDiffeomorph_pushedTube
  have hQc : Continuous fun θ : Circle => Q (0, θ) :=
    hQl.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hQ0 : ∀ θ, Q (0, θ) = (radialPoint θ (ρ θ), 0) := fun θ => by
    simp [hQdef, pushedTube, squash, Complex.ext_iff]
  have hQo : ∀ x, modelOrientation.PreservesAt (planesOrientation o) Q x := fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (ho _ (hQ x).1) (hU₀.preserves x)
      ((hm₁.isLocalDiffeomorphAt _ (hQ x).1).contMDiffAt.mdifferentiableAt (by simp))
      ((hQl x).contMDiffAt.mdifferentiableAt (by simp))
  -- the turned models
  have hmaps := fun j => mapsTo_doubleTurn hη0 hη hm.edge_subset hb hb' 0 j
  have hmodel : ∀ j, IsWhitneyModel F F' p q (Θ ∘ doubleTurn η 0 j) N₁ := fun j =>
    hm.comp_doubleTurn hη0 hη hb hb' 0 j
  have hoff₁ : ∀ j, ∀ w ∈ N₁, (Θ ∘ doubleTurn η 0 j) w ∈ S ↔ w ∉ sheet ∪ sheet' := fun j w hw => by
    rw [comp_apply, hoff _ (turnNhd_subset (hmaps j hw)).1]
    exact not_congr (or_congr (doubleTurn_mem_iff hη 0 j w).1 (doubleTurn_mem_iff hη 0 j w).2)
  have hl : ∀ j x, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (doubleTurn η 0 j) (Q x) :=
    fun j x => isLocalDiffeomorphAt_doubleTurn hη 0 j (hQd x)
  have hU : ∀ j, IsCircleTube X ((Θ ∘ doubleTurn η 0 j) ∘ Q) := fun j => by
    have hout := fun x => hm₁.isLocalDiffeomorphAt _ (hmaps j (hQ x).1)
    refine ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (hQl x)
      ((hmodel j).isLocalDiffeomorphAt _ (hQ x).1), fun x y hxy =>
      (hP τ).injective_pushedTube ((hmodel j).injOn (hQ x).1 (hQ y).1 hxy), fun x => ?_⟩
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.PreservesAt.comp (ho _ (hmaps j (hQ x).1))
        (preservesAt_doubleTurn hη 0 j (hQd x))
        ((hout x).contMDiffAt.mdifferentiableAt (by simp))
        ((hl j x).contMDiffAt.mdifferentiableAt (by simp))) (hQo x)
      (((hmodel j).isLocalDiffeomorphAt _ (hQ x).1).contMDiffAt.mdifferentiableAt (by simp))
      ((hQl x).contMDiffAt.mdifferentiableAt (by simp))
  have hUS : ∀ j θ, ((Θ ∘ doubleTurn η 0 j) ∘ Q) (0, θ) ∈ S := fun j θ =>
    (hoff₁ j _ (hQ _).1).2 (hQ _).2
  -- a small model
  have hDo : IsOpen (N₁ ∩ Θ ⁻¹' S) := ContinuousOn.isOpen_inter_preimage
    (fun w hw => (hm₁.isLocalDiffeomorphAt w hw).contMDiffAt.continuousAt.continuousWithinAt)
    hN₁o hS
  obtain ⟨jb, hjb, hjbi, hjbo, hjbr⟩ := exists_model_ball (X := X) (o := o) hDo
    (z₀ := Q (0, 1)) ⟨(hQ _).1, (hoff _ (turnNhd_subset (hQ _).1).1).2 (hQ _).2⟩
    (fun w hw => hm₁.isLocalDiffeomorphAt w hw.1) (hm₁.injOn.mono inter_subset_left)
    fun w hw => ho w hw.1
  have hjbS : range jb ⊆ S := hjbr.trans (image_subset_iff.2 fun _ hw => hw.2)
  have hT : IsCircleTube X (jb ∘ Q) :=
    ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (hQl x) (hjb _),
      hjbi.comp (hP τ).injective_pushedTube, fun x =>
      Manifold.Orientation.PreservesAt.comp (hjbo _) (hQo x)
        (hjb.contMDiff.mdifferentiableAt (by simp))
        ((hQl x).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hTS : ∀ θ, (jb ∘ Q) (0, θ) ∈ S := fun θ => hjbS (mem_range_self _)
  -- the circles are homotopic
  have hTn : (coreOn hT hTS).Nullhomotopic := by
    let J : C(ℂ × ℂ, ↥S) :=
      ⟨fun w => ⟨jb w, hjbS (mem_range_self w)⟩, hjb.contMDiff.continuous.subtype_mk _⟩
    exact ((id_nullhomotopic (ℂ × ℂ)).comp_right J).comp_left ⟨fun θ : Circle => Q (0, θ), hQc⟩
  have hUn : ∀ j, (coreOn (hU j) (hUS j)).Nullhomotopic := fun j => by
    refine hnull _ ⟨⟨fun θ => doubleTurn η 0 j (Q (0, θ)), continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (f := fun θ : Circle => Q (0, θ)) (hl j _).contMDiffAt.continuousAt
        hQc.continuousAt⟩, fun θ => ⟨(turnNhd_subset (hmaps j (hQ _).1)).1, rfl⟩⟩
  -- the turn
  have hu := hv.restrictHom hSO
  set u := restrictHom (preimage_mono hSO : framesOn X.orientation S ⊆ framesOn X.orientation O) v
  have hchoice : ∃ j : ℤ, u (closedCurveClass ((hU j).frameLoop (hUS j))) =
        u (closedCurveClass (hT.frameLoop hTS)) := by
    let a : ℤ → ZMod 2 := fun j => u (closedCurveClass ((hU j).frameLoop (hUS j)))
    have hshift : ∀ j, a j = a 0 + j := fun j => by
      obtain ⟨o', ho'⟩ := exists_orientation_sheetSwap o
      let D := sheetSwap ⁻¹' N₁
      have hbox : ∀ y ∈ turnBox η, y ∈ D ∧ Θ (sheetSwap y) ∈ O := fun y hy =>
        ⟨image_turnBox_subset_turnNhd hη0 hm.edge_subset hb' ⟨y, hy, rfl⟩, hNO (hb' ⟨y, hy, rfl⟩)⟩
      have hdi : ∀ y ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Θ ∘ sheetSwap) y :=
        fun y hy => IsLocalDiffeomorphAt.comp _ _ (sheetSwapDiffeo.isLocalDiffeomorph y)
          (hm₁.isLocalDiffeomorphAt _ hy)
      have hoi : ∀ y ∈ D, (planesOrientation o').PreservesAt X.orientation (Θ ∘ sheetSwap) y :=
        fun y hy => Manifold.Orientation.PreservesAt.comp (ho _ hy) (ho' y).2
          ((hm₁.isLocalDiffeomorphAt _ hy).contMDiffAt.mdifferentiableAt (by simp))
          (contDiff_sheetSwap.contMDiff.mdifferentiableAt (by simp))
      have heq : (Θ ∘ sheetSwap) ∘ sheetTurn η j ∘ sheetSwap ∘ Q = (Θ ∘ doubleTurn η 0 j) ∘ Q :=
        funext fun x => by simp only [comp_apply, doubleTurn, sheetTurn', sheetTurn_zero]
      have heq0 : (Θ ∘ sheetSwap) ∘ sheetSwap ∘ Q = (Θ ∘ doubleTurn η 0 0) ∘ Q :=
        funext fun x => by
          simp only [comp_apply, doubleTurn, sheetTurn', sheetTurn_zero, sheetSwap_sheetSwap]
      have key := hv.apply_turned hO
        (hN₁o.preimage contDiff_sheetSwap.continuous) hdi hoi hη hbox (P := sheetSwap ∘ Q)
        (fun x => IsLocalDiffeomorphAt.comp _ _ (hQl x) (sheetSwapDiffeo.isLocalDiffeomorph _))
        (fun x => show sheetSwap (sheetSwap (Q x)) ∈ N₁ by rw [sheetSwap_sheetSwap]; exact (hQ x).1)
        (fun θ => sheetSwap_mem_turnDomain (hQd _)) j (heq0 ▸ hU 0) (heq ▸ hU j)
        (fun θ => hSO (by
          have := congrFun heq0 (0, θ)
          simp only [comp_apply] at this ⊢
          rw [this]
          exact hUS 0 θ))
        (fun θ => hSO (by
          have := congrFun heq (0, θ)
          simp only [comp_apply] at this ⊢
          rw [this]
          exact hUS j θ)) m' fun θ => (hz.swap.turnMultiplier_eq θ).symm.trans (by
            rw [comp_apply, hz0, sheetSwap_mk_zero]
            rfl)
      rw [hdeg' hz.swap.continuous_middleTurn] at key
      have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
      rw [hneg, mul_one] at key
      have hval : ∀ k, a k = v (closedCurveClass ((hU k).frameLoop fun θ => hSO (hUS k θ))) :=
        fun k => restrictHom_closedCurveClass _ _ _
      rw [hval, hval, frameLoop_congr_eq heq.symm _ _ _ _]
      exact key.trans (congrArg (· + (j : ZMod 2))
        (congrArg (fun c => v (closedCurveClass c)) (frameLoop_congr_eq heq0 _ _ _ _)))
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective (u (closedCurveClass (hT.frameLoop hTS)) + a 0)
    refine ⟨j, (hshift j).trans ?_⟩
    rw [hj]
    generalize a 0 = x
    generalize u _ = y
    revert x y
    decide
  obtain ⟨j, hj⟩ := hchoice
  obtain ⟨E, W, hE, hEi, -, hES, hW, hQW, hEW⟩ :=
    exists_bounding_extension hS hQl hjb hjbi hjbo hjbS (hU j) (hUS j) hT hTS
      (homotopic_of_nullhomotopic (hUn j) hTn) hu hj
  refine ⟨Θ ∘ doubleTurn η 0 j, N₁, ρ, r, τ, E, W, hmodel j, hP τ, hoff₁ j, ?_, ?_, hE, hEi, hES,
    hW, fun θ => hQ0 θ ▸ hQW θ, hEW⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, (turnNhd_subset (hmaps j hw)).1, rfl⟩
  · intro w hw
    refine congrArg Θ (doubleTurn_of_mem_sheets hη 0 j ?_)
    obtain ⟨⟨-, h⟩, h0⟩ := hw
    rcases h with h | h
    · exact Or.inl ⟨h, by simp [show w.2 = 0 from h0]⟩
    · exact Or.inr ⟨h, by simp [show w.2 = 0 from h0]⟩

end FurtherProofs.CyclicFour

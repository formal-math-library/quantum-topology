/-
Good circles pushed into the disc of a Whitney model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.ParityOdd
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Stage
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnCircle
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnDegree
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnPushed
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnedTubes

/-!
# The choice of the turns

A turn over the arc on the second sphere changes the goodness of the pushed circle in the first
surgery, one over the arc on the first sphere that in the second surgery, and each changes the
degree by one.  In odd form goodness on one side and the degree give goodness on the other.  So
there are turns after which the circle is good on both sides and of degree zero.

## Main results

* `HandleCalculus.Wall.IsSpherePair.exists_goodPushed`: the good pushed circle.
* `HandleCalculus.Wall.IsSpherePair.exists_whitneyStep_of_odd`: the step in odd form.
-/

open Set Function Filter Topology Metric Manifold Canon
open BordismB (IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- A pushed tube lies in a larger set. -/
private theorem IsPushed.mono {ρ : Circle → ℝ} {r : ℝ} {τ : ℂ ≃ₗᵢ[ℝ] ℂ} {N N' : Set (ℂ × ℂ)}
    (h : IsPushed ρ r τ N) (hN : N ⊆ N') : IsPushed ρ r τ N' :=
  ⟨h.contMDiff, h.pos, h.radius_lt, h.mem_interior,
    fun _ hx => ⟨hN (h.range_subset hx).1, (h.range_subset hx).2⟩,
    fun θ t ht hd => hN (h.between_subset θ t ht hd)⟩

/-- The turn through nothing over the upper arc. -/
private theorem sheetTurn'_zero (η : ℝ) (z : ℂ × ℂ) : sheetTurn' η 0 z = z := by
  rw [sheetTurn', sheetTurn_zero, sheetSwap_sheetSwap]

/-- Equal tubes have equal frames. -/
private theorem frameLoop_eq {M : ClosedFour} {U U' : CircleModel → M.carrier} {B : Set M.carrier}
    (h : U = U') (hU : IsCircleTube M U) (hU' : IsCircleTube M U') (hB : ∀ θ, U (0, θ) ∈ B)
    (hB' : ∀ θ, U' (0, θ) ∈ B) : hU.frameLoop hB = hU'.frameLoop hB' := by
  subst h
  rfl

/-- In `ℤ/2`, one is equal to a value exactly when that is one. -/
private theorem eq_one_iff_iff {v w d : ZMod 2} (h : v = 1 ↔ (w = 1 ↔ d = 0)) : v = w + d := by
  revert v w d
  decide

variable {Z Z' M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- **A good pushed circle.**  In odd form some model of two crossings has a pushed circle of
degree zero which is good in both surgeries. -/
theorem IsSpherePair.exists_goodPushed (hp : IsSpherePair Z Z' M F F')
    (hfin : (sphereCore F ∩ sphereCore F').Finite) (hodd : ¬ HasEvenForm M)
    {T : CircleModel → Z.carrier} {h : Z.carrier → M.carrier}
    {T' : CircleModel → Z'.carrier} {h' : Z'.carrier → M.carrier}
    {p q : S2} {Θ : ℂ × ℂ → M.carrier} {N : Set (ℂ × ℂ)}
    (e : IsExchange Z M T F h) (e' : IsExchange Z' M T' F' h')
    (hm : IsWhitneyModel F F' p q Θ N) {f : M.carrier → Circle} {ε : ℤˣ}
    (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ)
    (hw : ∀ (x : S2) (r : ℝ), 0 < r → (∀ w : R2, ‖w‖ ≤ r → F (x, w) ∉ sphereCore F') →
      Circle.winding (fun z => f (F (x, planeVector z))) 0 r = 1)
    (hw' : ∀ (x : S2) (r : ℝ), 0 < r → (∀ w : R2, ‖w‖ ≤ r → F' (x, w) ∉ sphereCore F) →
      Circle.winding (fun z => f (F' (x, planeVector z))) 0 r = ε) :
    ∃ (Θ₁ : ℂ × ℂ → M.carrier) (N₁ : Set (ℂ × ℂ)) (ρ : Circle → ℝ) (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ)
      (hU : IsCircleTube M (Θ₁ ∘ pushedTube ρ r τ))
      (hUF : ∀ x, (Θ₁ ∘ pushedTube ρ r τ) x ∉ sphereCore F ∪ sphereCore F')
      (V : CircleModel → Z.carrier) (V' : CircleModel → Z'.carrier)
      (hV : IsCircleTube Z V) (hV' : IsCircleTube Z' V'),
      IsWhitneyModel F F' p q Θ₁ N₁ ∧ IsPushed ρ r τ N₁ ∧
      h ∘ V = Θ₁ ∘ pushedTube ρ r τ ∧ (∀ x, V x ∉ circleCore T) ∧
      h' ∘ V' = Θ₁ ∘ pushedTube ρ r τ ∧ (∀ x, V' x ∉ circleCore T') ∧
      hV.IsGood ∧ hV'.IsGood ∧
      Circle.degree (⟨fun θ => f ((Θ₁ ∘ pushedTube ρ r τ) (0, θ)), hf.comp_continuous
        (hU.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0))
        fun _ => hUF _⟩ : C(Circle, Circle)) = 0 := by
  have := hp.left.1
  have := hp.right.1
  -- the boxes, the neighbourhood and the circle
  obtain ⟨η₀, hη₀, hη₀4, hb₀, hb₀', -, -⟩ := exists_turnBand_subset hm.isOpen hm.edge_subset
  let η := η₀ / 2
  have hη0 : 0 < η := half_pos hη₀
  have hη : η ≤ 1 / 4 := (half_le_self hη₀.le).trans hη₀4
  have hb : turnBox η ⊆ N := (turnBox_mono (half_le_self hη₀.le)).trans hb₀
  have hb' : sheetSwap '' turnBox η ⊆ N :=
    (image_mono (turnBox_mono (half_le_self hη₀.le))).trans hb₀'
  let N₁ := turnNhd N η
  have hN₁o : IsOpen N₁ := (hm.isOpen.inter (isOpen_turnDomain η)).connectedComponentIn
  have he₁ : whitneyEdge ×ˢ {0} ⊆ N₁ := edge_subset_turnNhd hη0 hm.edge_subset
  have hm₁ : IsWhitneyModel F F' p q Θ N₁ :=
    hm.mono hN₁o he₁ fun z hz => (turnNhd_subset hz).1
  obtain ⟨ρ, r, hP₂⟩ := exists_isPushed (hN₁o.inter (isOpen_turnRoom η))
    (subset_inter he₁ (edge_subset_turnRoom hη0))
  have hP : ∀ τ, IsPushed ρ r τ N₁ := fun τ => (hP₂ τ).mono inter_subset_left
  obtain ⟨o, ho⟩ := hm₁.exists_orientation isPreconnected_connectedComponentIn
  obtain ⟨τ, hU₀⟩ := hm₁.exists_isCircleTube_pushed hP
  obtain ⟨z, hz0, hz, -, hdeg, hdeg'⟩ := (hP₂ τ).exists_turnCircle hη inter_subset_right
  set Q := pushedTube ρ r τ
  let m : C(Circle, Circle) := ⟨middleTurn z, hz.continuous_middleTurn⟩
  let m' : C(Circle, Circle) := ⟨middleTurn (swapCircle z), hz.swap.continuous_middleTurn⟩
  have hQ : ∀ x, Q x ∈ N₁ \ (sheet ∪ sheet') := fun x => (hP τ).range_subset (mem_range_self x)
  have hQd : ∀ x, Q x ∈ turnDomain η := fun x => (turnNhd_subset (hQ x).1).2
  have hQl : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ Q :=
    (hP τ).isLocalDiffeomorph_pushedTube
  -- the turned tubes
  have hmaps := mapsTo_doubleTurn hη0 hη hm.edge_subset hb hb'
  have hmodel : ∀ i j, IsWhitneyModel F F' p q (Θ ∘ doubleTurn η i j) N₁ := fun i j =>
    hm.comp_doubleTurn hη0 hη hb hb' i j
  have hU : ∀ i j, IsCircleTube M ((Θ ∘ doubleTurn η i j) ∘ Q) := fun i j => by
    have hl : ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (doubleTurn η i j) (Q x) :=
      fun x => isLocalDiffeomorphAt_doubleTurn hη i j (hQd x)
    have hout := fun x => hm₁.isLocalDiffeomorphAt _ (hmaps i j (hQ x).1)
    refine ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (hQl x)
      ((hmodel i j).isLocalDiffeomorphAt _ (hQ x).1), fun x y hxy =>
      (hP τ).injective_pushedTube ((hmodel i j).injOn (hQ x).1 (hQ y).1 hxy), fun x => ?_⟩
    have hQo : modelOrientation.PreservesAt (planesOrientation o) Q x :=
      Manifold.Orientation.PreservesAt.of_comp_left (ho _ (hQ x).1) (hU₀.preserves x)
        ((hm₁.isLocalDiffeomorphAt _ (hQ x).1).contMDiffAt.mdifferentiableAt (by simp))
        ((hQl x).contMDiffAt.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.PreservesAt.comp (ho _ (hmaps i j (hQ x).1))
        (preservesAt_doubleTurn hη i j (hQd x))
        ((hout x).contMDiffAt.mdifferentiableAt (by simp))
        ((hl x).contMDiffAt.mdifferentiableAt (by simp))) hQo
      (((hmodel i j).isLocalDiffeomorphAt _ (hQ x).1).contMDiffAt.mdifferentiableAt (by simp))
      ((hQl x).contMDiffAt.mdifferentiableAt (by simp))
  have hUF : ∀ i j x, ((Θ ∘ doubleTurn η i j) ∘ Q) x ∉ sphereCore F ∪ sphereCore F' :=
    fun i j x hx => (hQ x).2 (hx.imp ((hmodel i j).mem_core_iff _ (hQ x).1).1
      ((hmodel i j).mem_core_iff' _ (hQ x).1).1)
  choose V hV hVU hVT using fun i j =>
    e.exists_preimageTube (hU i j) fun x hx => hUF i j x (Or.inl hx)
  choose V' hV' hVU' hVT' using fun i j =>
    e'.exists_preimageTube (hU i j) fun x hx => hUF i j x (Or.inr hx)
  -- the two classes
  obtain ⟨u, hu, hu1⟩ := e.exists_isTurnOdd_compl (isSpinOn_univ_of_hasEvenForm hp.left.2)
  obtain ⟨u', hu', hu1'⟩ := e'.exists_isTurnOdd_compl (isSpinOn_univ_of_hasEvenForm hp.right.2)
  let a : ℤ → ℤ → ZMod 2 := fun i j =>
    u (closedCurveClass ((hU i j).frameLoop fun θ hx => hUF i j _ (Or.inl hx)))
  let a' : ℤ → ℤ → ZMod 2 := fun i j =>
    u' (closedCurveClass ((hU i j).frameLoop fun θ hx => hUF i j _ (Or.inr hx)))
  have hlow : ∀ i, a' i 0 = a' 0 0 + i := fun i => by
    have heq : ∀ k, (Θ ∘ doubleTurn η k 0) ∘ Q = Θ ∘ sheetTurn η k ∘ Q := fun k =>
      funext fun x => by simp only [comp_apply, doubleTurn, sheetTurn'_zero]
    have heq0 : (Θ ∘ doubleTurn η 0 0) ∘ Q = Θ ∘ Q :=
      (heq 0).trans (funext fun x => by simp only [comp_apply, sheetTurn_zero])
    have hA : ∀ k θ, Θ (sheetTurn η k (Q (0, θ))) ∈ (sphereCore F')ᶜ := fun k θ hx =>
      hUF k 0 (0, θ) (Or.inr (by rw [congrFun (heq k) (0, θ)]; exact hx))
    have key := hu'.apply_turned e'.sphereTube.isClosed_core.isOpen_compl hN₁o
      hm₁.isLocalDiffeomorphAt ho hη (fun y hy => ⟨turnBox_subset_turnNhd hη0 hm.edge_subset hb hy,
        fun hx => notMem_sheet'_of_mem_turnBox hη hy
          ((hm₁.mem_core_iff' _ (turnBox_subset_turnNhd hη0 hm.edge_subset hb hy)).1 hx)⟩)
      hQl (fun x => (hQ x).1) (fun θ => hQd _) i hU₀ (heq i ▸ hU i 0)
      (fun θ hx => hA 0 θ (by rwa [sheetTurn_zero])) (hA i) m
      fun θ => (hz.turnMultiplier_eq θ).symm.trans (by rw [hz0])
    rw [hdeg hz.continuous_middleTurn, Int.cast_one, mul_one] at key
    refine Eq.trans ?_ (key.trans ?_)
    · exact congrArg (fun c => u' (closedCurveClass c)) (frameLoop_eq (heq i) _ _ _ _)
    · exact congrArg (· + (i : ZMod 2)) (congrArg (fun c => u' (closedCurveClass c))
        (frameLoop_eq heq0.symm _ _ _ _))
  have hupp : ∀ i j, a i j = a i 0 + j := fun i j => by
    obtain ⟨o', ho'⟩ := exists_orientation_sheetSwap o
    let Θi : ℂ × ℂ → M.carrier := Θ ∘ sheetTurn η i ∘ sheetSwap
    let D := sheetSwap ⁻¹' N₁
    have hturn : ∀ y ∈ N₁, sheetTurn η i y ∈ N₁ := fun y hy => by
      have := hmaps i 0 hy
      rwa [doubleTurn, sheetTurn'_zero] at this
    have hbox : ∀ y ∈ turnBox η, y ∈ D ∧ Θi y ∈ (sphereCore F)ᶜ := fun y hy => by
      have hy' : sheetSwap y ∈ N₁ :=
        image_turnBox_subset_turnNhd hη0 hm.edge_subset hb' ⟨y, hy, rfl⟩
      exact ⟨hy', fun hx => notMem_sheet'_of_mem_turnBox hη hy ((sheetSwap_mem_iff y).1.1
        ((sheetTurn_mem_iff hη i _).1.1 ((hm₁.mem_core_iff _ (hturn _ hy')).1 hx)))⟩
    have hdi : ∀ y ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θi y := fun y hy =>
      IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (sheetSwapDiffeo.isLocalDiffeomorph y)
        (isLocalDiffeomorphAt_sheetTurn hη i (turnNhd_subset hy).2))
        (hm₁.isLocalDiffeomorphAt _ (hturn _ hy))
    have hoi : ∀ y ∈ D, (planesOrientation o').PreservesAt M.orientation Θi y := fun y hy =>
      Manifold.Orientation.PreservesAt.comp (ho _ (hturn _ hy))
        (Manifold.Orientation.PreservesAt.comp (preservesAt_sheetTurn hη i (turnNhd_subset hy).2)
          (ho' y).2 ((isLocalDiffeomorphAt_sheetTurn hη i (turnNhd_subset hy).2).contMDiffAt
            |>.mdifferentiableAt (by simp))
          (contDiff_sheetSwap.contMDiff.mdifferentiableAt (by simp)))
        ((hm₁.isLocalDiffeomorphAt _ (hturn _ hy)).contMDiffAt.mdifferentiableAt (by simp))
        (((isLocalDiffeomorphAt_sheetTurn hη i (turnNhd_subset hy).2).contMDiffAt
            |>.mdifferentiableAt (by simp)).comp y
          (contDiff_sheetSwap.contMDiff.mdifferentiableAt (by simp)))
    have heq : ∀ k, Θi ∘ sheetTurn η k ∘ sheetSwap ∘ Q = (Θ ∘ doubleTurn η i k) ∘ Q := fun k => rfl
    have heq0 : Θi ∘ sheetSwap ∘ Q = (Θ ∘ doubleTurn η i 0) ∘ Q :=
      funext fun x => by simp only [Θi, comp_apply, doubleTurn, sheetTurn'_zero,
        sheetSwap_sheetSwap]
    have key := hu.apply_turned e.sphereTube.isClosed_core.isOpen_compl
      (hN₁o.preimage contDiff_sheetSwap.continuous) hdi hoi hη hbox (P := sheetSwap ∘ Q)
      (fun x => IsLocalDiffeomorphAt.comp _ _ (hQl x) (sheetSwapDiffeo.isLocalDiffeomorph _))
      (fun x => show sheetSwap (sheetSwap (Q x)) ∈ N₁ by rw [sheetSwap_sheetSwap]; exact (hQ x).1)
      (fun θ => sheetSwap_mem_turnDomain (hQd _)) j (heq0 ▸ hU i 0) (hU i j)
      (fun θ hx => hUF i 0 (0, θ) (Or.inl (by rw [← congrFun heq0 (0, θ)]; exact hx)))
      (fun θ hx => hUF i j (0, θ) (Or.inl hx)) m'
      fun θ => (hz.swap.turnMultiplier_eq θ).symm.trans (by
        rw [comp_apply, hz0, sheetSwap_mk_zero]
        rfl)
    rw [hdeg' hz.swap.continuous_middleTurn] at key
    have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    rw [hneg, mul_one] at key
    exact key.trans (congrArg (· + (j : ZMod 2)) (congrArg (fun c => u (closedCurveClass c))
      (frameLoop_eq heq0 _ _ _ _)))
  -- the degree
  let d : ℤ → ℤ → ℤ := fun i j => Circle.degree (⟨fun θ => f (((Θ ∘ doubleTurn η i j) ∘ Q) (0, θ)),
    hf.comp_continuous ((hU i j).isLocalDiffeomorph.contMDiff.continuous.comp
      (Continuous.prodMk_right 0)) fun _ => hUF i j _⟩ : C(Circle, Circle))
  obtain ⟨α, β, hd⟩ : ∃ α β : ℤˣ, ∀ i j, d i j = d 0 0 + i * α + j * β := by
    let c : C(Circle, ℂ × ℂ) := ⟨fun θ => (z θ, 0), z.continuous.prodMk continuous_const⟩
    have hc : ∀ θ, c θ = Q (0, θ) := fun θ => (hz0 θ).symm
    let cj : ℤ → C(Circle, ℂ × ℂ) := fun j => ⟨fun θ => sheetTurn' η j (c θ),
      continuous_iff_continuousAt.2 fun θ => by
        have h0 : sheetTurn' η j = doubleTurn η 0 j := funext fun y => (sheetTurn_zero η _).symm
        rw [h0]
        exact ((isLocalDiffeomorphAt_doubleTurn hη 0 j (hc θ ▸ hQd _)).contMDiffAt.continuousAt.comp
          c.continuous.continuousAt)⟩
    have h8 : η ≤ 1 / 8 := by
      simp only [η]
      linarith
    have h2η : 2 * η = η₀ := mul_div_cancel₀ η₀ two_ne_zero
    have hb2 : turnBox (2 * η) ⊆ N := by
      rw [h2η]
      exact hb₀
    obtain ⟨α, hα⟩ := exists_degree_sheetTurn e.sphereTube e'.sphereTube hf (ε := 1)
      (fun x r hr hx => (hw x r hr hx).trans Units.val_one.symm) hm hη0 h8 hb2
    obtain ⟨p', q', hms⟩ := hm.comp_sheetSwap
    obtain ⟨β, hβ⟩ := exists_degree_sheetTurn e'.sphereTube e.sphereTube
      (union_comm (sphereCore F) (sphereCore F') ▸ hf) hw' hms hη0 h8 fun y hy => by
        show sheetSwap y ∈ N
        exact hb₀' ⟨y, h2η ▸ hy, rfl⟩
    have hin : ∀ i j θ, doubleTurn η i j (c θ) ∈ (N ∩ turnDomain η) \ (sheet ∪ sheet') :=
      fun i j θ => hc θ ▸ ⟨turnNhd_subset (hmaps i j (hQ _).1), fun hx => (hQ _).2
        (hx.imp (doubleTurn_mem_iff hη i j _).1.1 (doubleTurn_mem_iff hη i j _).2.1)⟩
    have hj0 : ∀ j y, sheetTurn' η j y = doubleTurn η 0 j y := fun j y => (sheetTurn_zero η _).symm
    refine ⟨α, -β, fun i j => ?_⟩
    have h1 : d i j = d 0 j + i * α := by
      have h := hα i (cj j) (fun θ hx => (hin 0 j θ).2 (Or.inl (hj0 j (c θ) ▸ hx))) m
        ⟨fun θ => f (((Θ ∘ doubleTurn η 0 j) ∘ Q) (0, θ)),
          hf.comp_continuous ((hU 0 j).isLocalDiffeomorph.contMDiff.continuous.comp
            (Continuous.prodMk_right 0)) fun _ => hUF 0 j _⟩
        ⟨fun θ => f (((Θ ∘ doubleTurn η i j) ∘ Q) (0, θ)),
          hf.comp_continuous ((hU i j).isLocalDiffeomorph.contMDiff.continuous.comp
            (Continuous.prodMk_right 0)) fun _ => hUF i j _⟩
        (fun θ => ((turnMultiplier_sheetTurn' hη j _).trans (hz.turnMultiplier_eq θ)).symm)
        (fun θ => by
          show f (Θ (doubleTurn η 0 j (Q (0, θ)))) = f (Θ (sheetTurn' η j (c θ)))
          rw [hc, hj0])
        (fun θ => by
          show f (Θ (doubleTurn η i j (Q (0, θ)))) = f (Θ (doubleTurn η i j (c θ)))
          rw [hc])
      rw [hdeg hz.continuous_middleTurn, mul_one] at h
      exact h
    have h2 : d 0 j = d 0 0 + j * β * -1 := by
      have h := hβ j ⟨fun θ => sheetSwap (c θ), contDiff_sheetSwap.continuous.comp c.continuous⟩
        (fun θ hx => (hQ (0, θ)).2 (hc θ ▸ Or.inr ((sheetSwap_mem_iff _).1.1 hx))) m'
        ⟨fun θ => f (((Θ ∘ doubleTurn η 0 0) ∘ Q) (0, θ)),
          hf.comp_continuous ((hU 0 0).isLocalDiffeomorph.contMDiff.continuous.comp
            (Continuous.prodMk_right 0)) fun _ => hUF 0 0 _⟩
        ⟨fun θ => f (((Θ ∘ doubleTurn η 0 j) ∘ Q) (0, θ)),
          hf.comp_continuous ((hU 0 j).isLocalDiffeomorph.contMDiff.continuous.comp
            (Continuous.prodMk_right 0)) fun _ => hUF 0 j _⟩
        (fun θ => ((congrArg _ (sheetSwap_mk_zero (z θ))).trans
          (hz.swap.turnMultiplier_eq θ)).symm)
        (fun θ => by
          show f (Θ (doubleTurn η 0 0 (Q (0, θ)))) = f (Θ (sheetSwap (sheetSwap (c θ))))
          rw [sheetSwap_sheetSwap, hc, ← hj0, sheetTurn'_zero])
        (fun θ => by
          show f (Θ (doubleTurn η 0 j (Q (0, θ)))) = f (Θ (sheetTurn' η j (c θ)))
          rw [hc, hj0])
      rw [hdeg' hz.swap.continuous_middleTurn] at h
      exact h
    rw [h1, h2, Units.val_neg]
    ring
  -- the parities
  have hpar : ∀ i j, (hV i j).IsGood ↔ ((hV' i j).IsGood ↔ Even (d i j)) := fun i j =>
    hp.isGood_iff hfin hodd e e' hf hw (hU i j) (fun θ => hUF i j _) (hV i j) (hVU i j)
      (fun θ => hVT i j _) (hV' i j) (hVU' i j) fun θ => hVT' i j _
  have hgood : ∀ i j, (hV i j).IsGood ↔ a i j = 1 := fun i j =>
    hu1 (hU i j) (hV i j) (hVU i j) _ fun θ => hVT i j _
  have hgood' : ∀ i j, (hV' i j).IsGood ↔ a' i j = 1 := fun i j =>
    hu1' (hU i j) (hV' i j) (hVU' i j) _ fun θ => hVT' i j _
  have hunit : ∀ x : ℤˣ, ((x : ℤ) : ZMod 2) = 1 := fun x => by
    rcases Int.units_eq_one_or x with rfl | rfl <;> decide
  have hbase : ∀ i, a i 0 = a' 0 0 + d 0 0 := fun i => by
    have hh := hpar i 0
    rw [hgood, hgood', ← ZMod.intCast_eq_zero_iff_even] at hh
    rw [eq_one_iff_iff hh, hlow, hd i 0]
    push_cast
    rw [hunit α, mul_one, zero_mul, add_zero]
    generalize a' 0 0 = x, (i : ZMod 2) = y, ((d 0 0 : ℤ) : ZMod 2) = w
    revert x y w
    decide
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective (a' 0 0 + ((d 0 0 : ℤ) : ZMod 2) + 1)
  let i : ℤ := -((d 0 0 + j * β) * α)
  have hzero : d i j = 0 := by
    rw [hd]
    rcases Int.units_eq_one_or α with hα | hα <;> simp only [i, hα] <;> push_cast <;> ring
  have hg : (hV i j).IsGood := by
    rw [hgood, hupp, hbase, hj]
    generalize a' 0 0 + ((d 0 0 : ℤ) : ZMod 2) = x
    revert x
    decide
  refine ⟨Θ ∘ doubleTurn η i j, N₁, ρ, r, τ, hU i j, hUF i j, V i j, V' i j, hV i j, hV' i j,
    hmodel i j, hP τ, hVU i j, hVT i j, hVU' i j, hVT' i j, hg, ?_, hzero⟩
  exact ((hpar i j).1 hg).2 (by rw [hzero]; exact Even.zero)

/-- **The Whitney step in odd form**: crossed spheres of a pair lose two crossings after one
stabilisation of each manifold. -/
theorem IsSpherePair.exists_whitneyStep_of_odd (hp : IsSpherePair Z Z' M F F')
    (hodd : ¬ HasEvenForm M) {s : Finset S2} (hs : IsCrossed F F' s) (hne : s.Nonempty) :
    ∃ (j : ℕ) (Z₁ Z₁' M₁ : ClosedFour) (F₁ F₁' : SphereModel → M₁.carrier) (s₁ : Finset S2),
      IsStabilisation j Z Z₁ ∧ IsStabilisation j Z' Z₁' ∧ IsSpherePair Z₁ Z₁' M₁ F₁ F₁' ∧
        IsCrossed F₁ F₁' s₁ ∧ s₁.card < s.card :=
  exists_whitneyStep_of_goodPushed hp (fun {_ _ _ _ _ _ _ _} e e' hm {_ _} hf hw hw' =>
    hp.exists_goodPushed (hs.1 ▸ s.finite_toSet.image _) hodd e e' hm hf hw hw') hs hne

end HandleCalculus.Wall

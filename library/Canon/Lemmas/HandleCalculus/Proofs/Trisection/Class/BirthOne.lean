/-
Births of indices one and two keep the class.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Main
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.Block
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.NewSystem
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.Node
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.Scale
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.Tops
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.Upper
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.KeptSteps

/-!
# Births of indices one and two

A pair of indices one and two born on the level of a node, in a chart off a guard, keeps the class:
with the side `y₃ - ε` in the chart, pieces of the old field become those of the new one by one
stabilisation in the chart, up to carrying.

## Main results

* `HandleCalculus.Trisect.keepsClass_of_isBirth_one`.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Transverse functions have transverse sums and differences. -/
theorem linearIndependent_add_sub {u w : M → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u)
    (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w) {b : ℝ} (hb : b ≠ 0) {x : M}
    (hi : LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) u x, differential (𝓡 4) 𝓘(ℝ, ℝ) w x]) :
    LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => u y + b * w y) x,
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => u y - b * w y) x] := by
  rw [show (fun y => u y - b * w y) = fun y => u y + (-b) * w y by funext y; ring,
    differential_add_const_mul hu hw, differential_add_const_mul hu hw, LinearIndependent.pair_iff]
  intro p q hpq
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hi (p + q) (b * (p - q))
    (by rw [← hpq]; module)
  have := (mul_eq_zero.1 h2).resolve_left hb
  constructor <;> linarith

omit [IsManifold (𝓡 4) ∞ M] in
/-- A function with no critical zero in a copy of a level is transverse to the level there. -/
theorem IsLevelCopy.linearIndependent_of_regular {N : ClosedOrientedManifold 3}
    {κ : N.carrier → M} {X : M → EuclideanSpace ℝ (Fin 4)} {h ν : M → ℝ} (hκ : IsLevelCopy κ h)
    (hh : IsFlowCut X h) (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν)
    (hreg : ∀ q, ν (κ q) = 0 → ¬IsCriticalPoint (𝓡 3) (ν ∘ κ) q) {x : M} (hx : h x = 0)
    (hx' : ν x = 0) :
    LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) ν x] :=
  hκ.linearIndependent_extension hh hν (fun _ => rfl) (u := ν ∘ κ)
    (fun q hq e => hreg q hq ⟨(hν.comp hκ.contMDiff).mdifferentiableAt (by simp), e⟩) hx hx'

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **A birth of indices one and two on the level keeps the class.** -/
theorem keepsClass_of_isBirth_one (o : Manifold.Orientation (𝓡 4) M)
    {X Y : M → EuclideanSpace ℝ (Fin 4)} {f g : M → ℝ} {a b₀ : ℝ}
    {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {φ : ℝ → M → M} {N : Node M}
    {cb : Fin N.count → ℂ × ℂ → M} {T₀ r₀ : ℝ} {h : M → ℝ}
    (hf : IsMorseFunction (𝓡 4) f) (hg : IsMorseFunction (𝓡 4) g)
    (hX : IsPseudoGradient f X) (hY : IsPseudoGradient g Y)
    (hb : IsBirth (n := 3) f g 1 a b₀ ψ) (hN : IsFieldNode X φ N)
    (hgd : IsGuard X φ N cb T₀ r₀) (hoff : ∀ x ∈ ψ.source, x ∉ guardSet φ cb T₀ r₀)
    (hout : ∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x))
    (hflat : ∀ x ∈ ψ.source, N.cut x = a * flat (morseSign 1) (ψ x))
    (hh : IsFlowCut Y h) (hneg : ∀ p i, IsLinearZero Y p i → (h p < 0 ↔ i ≤ 1))
    (heq : ∀ x ∉ ψ.source, h x = N.cut x)
    (hheight : ∀ x ∈ ψ.source, h x = a * height (morseSign 1) 0 (ψ x)) :
    KeepsClass o X Y := by
  have ha := hb.scale_pos
  obtain ⟨-, hiff⟩ := hb.isLinearZero_iff hg.1 hX hY hout hread hN.isLinearZero
  obtain ⟨φY, η, hφY, hη, hηpos, hηper, hηray, -, hNY⟩ :=
    hgd.exists_node_oneTwo hN hX hb hg.1 hY hout hread hoff hh heq hheight
  have hflowX := isConvergentFlow_of_isPseudoGradient hf hX hN.isFlow hN.isLinearZero
  have hflowY := isConvergentFlow_of_isPseudoGradient hg hY hφY hNY.isLinearZero
  obtain ⟨e₁, he₁, hblock⟩ := hb.exists_stabilisation (o := o)
  obtain ⟨ε, hε, hεe⟩ : ∃ ε, ε ∈ Ioc (0 : ℝ) (1 / 4) ∧ ε ≤ e₁ :=
    ⟨min (1 / 4) e₁, ⟨lt_min (by norm_num) he₁, min_le_left _ _⟩, min_le_right _ _⟩
  -- tubes so small that the new one is near the circle
  obtain ⟨l, ⟨hl, hl1⟩, hsmall⟩ := exists_shrink_radial_le hη.continuous hηper
    (e := ε / 2) (by linarith [hε.1])
  obtain ⟨η', hη', hη'pos, hη'per, hη'ray, hη'eq⟩ :=
    exists_scale_shrink hη hηpos hηper hηray hl hl1
  have hr4 : 0 < r₀ / 4 := by linarith [hgd.radius_pos]
  have hr41 : r₀ / 4 ≤ 1 := by linarith [hgd.radius_le]
  set N₁ := N.shrink (r₀ / 4)
  have hN₁f : IsFieldNode X φ N₁ := hN.shrink hr4 hr41
  have hN₂f : IsFieldNode X φ (N₁.shrink l) := hN₁f.shrink hl hl1
  have htube : ∀ i p, (N₁.shrink l).tube i p ∉ ψ.source := fun i p hp => hoff _ hp
    (hgd.tube_mem hN hr4 (by linarith [hgd.radius_pos]) i (p.1, shrinkDisc l p.2))
  obtain ⟨S₀, hS₀⟩ := exists_isTubedTriple o.toOther hf hX hN
  obtain ⟨S₁, hS₁, -⟩ := hS₀.exists_shrink hN hr4 hr41 o
  obtain ⟨T, hT, -⟩ := IsTubedTriple.exists_shrink hN₁f hS₁ hl hl1 o
  obtain ⟨htwo, L, κ, S, g₀, U, νU, vU, hconn, hκ, hS, hSt, hg₀, hU, hbU, hνU⟩ := id hT
  -- the copy of the new level and its tubes
  obtain ⟨L', κ', hconn', hκ'⟩ :=
    exists_connected_levelCopy o.toOther hg hY hNY.isLinearZero hh hneg
  set NY := (N₁.extend h fun _ : Fin 1 => hb.radialTube η).shrink l
  have hNYf : IsFieldNode Y φY NY := hNY.shrink hl hl1
  obtain ⟨hSY, hSYt⟩ := hκ'.exists_isTubes hh (tube := NY.tube) hNYf.isTubeSystem
  obtain ⟨hS', hS't⟩ := hκ'.exists_isTubes hh (tube := (N₁.shrink l).tube)
    ⟨hN₂f.isTubeSystem.contMDiff, hN₂f.isTubeSystem.periodic,
      hN₂f.isTubeSystem.mfderiv_injective, hN₂f.isTubeSystem.injective,
      fun i p => (heq _ (htube i p)).trans (hN₂f.isTubeSystem.mem i p)⟩
  set Sn : ℝ × ℂ → L'.carrier := fun p => invFun κ' (hb.radialTube η (p.1, shrinkDisc l p.2))
  have happ : (Fin.append (fun i p => invFun κ' ((N₁.shrink l).tube i p)) fun _ : Fin 1 => Sn) =
      fun i p => invFun κ' (NY.tube i p) := by
    funext i p
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (congrFun (Fin.append_left _ _ i) p).trans
        (congrArg (invFun κ') (congrFun (Fin.append_left N₁.tube
          (fun _ : Fin 1 => hb.radialTube η) i) (p.1, shrinkDisc l p.2)).symm)
    · exact (congrFun (Fin.append_right _ _ i) p).trans
        (congrArg (invFun κ') (congrFun (Fin.append_right N₁.tube
          (fun _ : Fin 1 => hb.radialTube η) i) (p.1, shrinkDisc l p.2)).symm)
  have hnew : ∀ p, κ' (Sn p) = hb.radialTube η' p := fun p => by
    have h1 := hSYt (Fin.natAdd N₁.count (0 : Fin 1)) p
    simp only [NY, Node.shrink, Node.extend, Fin.append_right] at h1
    simp only [Sn]
    rw [h1, IsBirth.radialTube, IsBirth.radialTube, hη'eq]
  obtain ⟨ν, hνs, hνψ, hregκ, hregκ', hmove, hV, hside⟩ := BirthSide.exists_birthSide hb
    hN.isFlowCut hN.isFlow hh hread ha hflat hheight heq hκ hκ' hS hS'
    (fun i p => (hS't i p).trans (hSt i p).symm) (fun i p hp => htube i p (hSt i p ▸ hp))
    hg₀ hU hε
  obtain ⟨gY, hgY⟩ := exists_isTubeFun hSY (ρ := 3 / 4) (by norm_num)
  have hgood := hside η' hη' hη'pos hη'per hη'ray (fun p => by
      rw [hη'eq]; exact hsmall l ⟨hl, le_rfl⟩ p.1 p.2)
    Sn (by rw [happ]; exact hSY) hnew gY (by rw [happ]; exact hgY)
  rw [happ] at hgood
  -- the old pieces with this side
  have hin : ∀ q, κ q ∈ twoSet X φ N.cut → q ∈ tubeDomain S (3 / 4) := fun q hq => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 (htwo hq)
    rw [← hSt] at e
    exact mem_iUnion.2 ⟨i, p, ⟨trivial, ball_subset_closedBall hp⟩, hκ.injective e⟩
  have hsub : ∀ {A : Set L.carrier}, IsGoodSide g₀ (tubeDomain S (3 / 4)) A →
      tubeDomain S (3 / 4) ⊆ A := fun {A} h' => let ⟨_, _, _, _, h'⟩ := h'; h'
  have hA := hbU.1
  obtain ⟨v, T₁, hT₁⟩ := exists_isBuilt_of_side hA hN.isFlowCut hνs hN.neg_iff
    (fun x hx hx' => hκ.linearIndependent_of_regular hN.isFlowCut hνs hregκ hx hx')
    fun y q hy hq hlim => by
      obtain ⟨p, rfl⟩ : y ∈ range κ := hκ.range_eq.symm ▸ hy
      exact hsub hV (hin p ⟨hy, q, hq, hlim⟩)
  have hTT₁ : IsCarried o T T₁ := IsBuiltOver.isCarried_of_flowsOff hA hκ hin
    (.of_isGoodSide hU) (hsub hU) hmove ⟨νU, vU, hbU, hνU⟩ ⟨ν, v, hT₁, fun q => Iff.rfl⟩ o
  -- a large upper cut
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn
    hνs.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn
    hN.isFlowCut.contMDiff.continuous.continuousOn
  have h125 : closedBall (0 : Space 3) 125 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset
  set K := ψ.symm '' closedBall 0 125
  obtain ⟨w, hw, hwneg, hwpos, η₀, hη₀, hwK⟩ := exists_upper_large hN hflowX hgd
    (hT₁.1.cut_top.isFlowCut ()) (hT₁.1.top_neg_iff ())
    (K := K) ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono h125))
    (fun x hx => hoff x (hb.core_subset_source (by norm_num) hx)) (C₁ + C₂ + 2)
  have hAw : (Corner.mk N.cut ν w).IsOf X φ :=
    { flow := fun _ => hflowX
      cut_level := hT₁.1.cut_level
      rated_side := hT₁.1.rated_side
      cut_top := isCutFamily_const hflowX.contMDiff_field hw
      level_neg_iff := hT₁.1.level_neg_iff
      top_neg_iff := fun _ => hwneg
      indep := hT₁.1.indep
      top_pos := fun u x hx hx' => hwpos x (hT₁.1.top_pos u x hx hx') }
  obtain ⟨δ₀, hδ₀, hbuilt⟩ := hAw.exists_isBuilt
  obtain ⟨η₂, -, hT₂⟩ := hbuilt δ₀ ⟨hδ₀, le_rfl⟩
  have hTT₂ := hTT₁.trans (hT₁.isCarried_upper hT₂ o)
  -- the slope
  obtain ⟨b₁, hb₁, hblock⟩ := hblock ε ⟨hε.1, hεe⟩
  obtain ⟨δ, hδ, hcutY⟩ := Metric.eventually_nhds_iff.1
    ((isCutFamily_const (P := Unit) hflowY.contMDiff_field hh).eventually_add_mul
      (isRatedFamily_const hflowY.contMDiff_field hνs) fun _ => hφY)
  set e₂ := min (min b₁ (1 / 3)) (min (δ / 4) (η₀ / (4 * (|C₁| + 1))))
  obtain ⟨b, hT1, hb0, hbe⟩ := ((hT₂.eventually_isCarried_centred o).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < e₂ by positivity))).exists
  simp only [e₂, lt_min_iff] at hbe
  obtain ⟨⟨hbb, hb3⟩, hbδ, hbη⟩ := hbe
  obtain ⟨η₁, ⟨hW0, hTT₀⟩, hη₁0, hη₁1⟩ := (hT1.and (Ioo_mem_nhdsGT one_pos)).exists
  set W₀ := builtWalls (fun x => N.cut x - b * ν x) ν w (2 * b) η₁
  have hl₀ : ∀ x, W₀.left x = N.cut x + b * ν x := fun x => by
    show N.cut x - b * ν x + 2 * b * ν x = _
    ring
  have htopW : ∀ x, N.cut x - b * ν x + 2 * (2 * b) * ν x = N.cut x + 3 * b * ν x :=
    fun x => by ring
  have hbν : ∀ x, |b * ν x| ≤ b * |C₁| := fun x => by
    rw [abs_mul, abs_of_pos hb0]
    exact mul_le_mul_of_nonneg_left ((hC₁ x trivial).trans (le_abs_self _)) hb0.le
  obtain ⟨c, hcs, hcreg, hcpiece, hcT, hcle, hcW⟩ := exists_chartTop hb.mem_atlas
    hb.closedBall_subset hW0.isRegular hN.isFlowCut.contMDiff hνs hl₀ (fun _ => rfl)
    (fun x => (roundMin_le_left (η := η₁) hη₁0).trans (htopW x).le) (η₀ := η₀)
    (fun x => by
      have h1 := (lt_div_iff₀ (by positivity)).1 hbη
      nlinarith [hbν x, abs_nonneg C₁])
    fun x hxs hxn hxh => by
      have hxK : x ∈ K := ⟨ψ x, mem_closedBall_zero_iff.2 hxn.le, ψ.left_inv hxs⟩
      refine (roundMin_eq_left hη₁0 ?_).trans (htopW x)
      have h1 := hwK x hxK hxh.le
      have h2 : |N.cut x| ≤ C₂ := hC₂ x trivial
      have h3 : |ν x| ≤ C₁ := hC₁ x trivial
      nlinarith [abs_le.1 h2, abs_le.1 h3]
  rw [show W₀.left = (fun x => N.cut x + b * ν x) from funext hl₀,
    show W₀.right = (fun x => N.cut x - b * ν x) from rfl] at hcreg hcpiece
  have hD : IsBirthWallData ψ a ε b N.cut h ν c :=
    ⟨hb.mem_atlas, hb.closedBall_subset, ha, hb0, hN.isFlowCut.contMDiff, hh.contMDiff, hνs, hcs,
      hνψ, hflat, hheight, heq, hcT, hcreg⟩
  have hcY : ∀ k ∈ Icc (-1 : ℝ) 3, IsFlowCut Y (fun x => h x + k * b * ν x) ∧
      ∀ x, Y x = 0 → (h x + k * b * ν x < 0 ↔ h x < 0) := fun k hk =>
    hcutY (y := k * b) (by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hb0]
      nlinarith [abs_le.2 ⟨show (-3 : ℝ) ≤ k by linarith [hk.1], hk.2⟩]) ()
  obtain ⟨hl', hl'0⟩ := hcY 1 (by norm_num)
  obtain ⟨hr', hr'0⟩ := hcY (-1) (by norm_num)
  simp only [one_mul] at hl' hl'0
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hr' hr'0
  obtain ⟨h3', -⟩ := hcY 3 (by norm_num)
  have hne : ∀ {u : M → ℝ}, IsFlowCut Y u → ∀ x, u x = 0 →
      differential (𝓡 4) 𝓘(ℝ, ℝ) u x ≠ 0 := fun hu x hx e => by
    have := hu.pos x hx
    rw [e] at this
    exact lt_irrefl _ this
  have hindY : ∀ x, h x + b * ν x = 0 → h x - b * ν x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h y + b * ν y) x,
        differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h y - b * ν y) x] := fun x h1 h2 =>
    linearIndependent_add_sub hh.contMDiff hνs hb0.ne'
      (hκ'.linearIndependent_of_regular hh hνs hregκ' (by linarith)
        ((mul_eq_zero.1 (show b * ν x = 0 by linarith)).resolve_left hb0.ne'))
  -- the last factor
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space 3) 47).exists_bound_of_continuousOn
    (((contDiff_height (morseSign 1) 0).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := basisVector 3))).continuousOn
  have hβ : 0 < b / a := div_pos hb0 ha
  obtain ⟨μ₀, hμ₀, hpos⟩ := exists_topForm_flowField_pos hε.1 hβ
  set μ := min μ₀ (min (b / a * ε) (b / a / (|C| + 1)))
  have hμ : μ ∈ Ioc 0 μ₀ := ⟨lt_min hμ₀.1 (lt_min (mul_pos hβ hε.1) (by positivity)),
    min_le_left _ _⟩
  have hμ1 : μ ∈ Ioc (0 : ℝ) 1 := ⟨hμ.1, hμ.2.trans hμ₀.2⟩
  have hμC : μ * |C| < 2 * (b / a) := by
    have h1 : μ ≤ b / a / (|C| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity)).1 h1
    nlinarith [hμ.1]
  obtain ⟨hreg, hcar⟩ := hD.isCarried ⟨hμ.1.le, hμ1.2⟩
    (fun y hy => (hC y hy).trans (le_abs_self C)) (hne hl') (hne hr') hindY hμC o
  set W' := birthWalls ψ (mixShape μ 1) N.cut h ν c b
  have hW' : IsWallSystem Y φY W' := hD.isWallSystem hflowY (hreg 1 (by norm_num)) hl' hr' h3'
    (fun p i hp => (hl'0 p hp.field_eq_zero).trans (hneg p i hp))
    (fun p i hp => (hr'0 p hp.field_eq_zero).trans (hneg p i hp)) hout hread
    (fun x _ hx => by
      have he := hcW x (.inl hx.ge)
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) c x = differential (𝓡 4) 𝓘(ℝ, ℝ) W₀.top x from
        he.mfderiv_eq]
      exact hW0.cut_top.pos x (he.self_of_nhds.symm.trans hx))
    (fun p hp i hi => by
      rw [(hcW p (.inr hp)).self_of_nhds]
      rcases (hiff p i).1 hi with ⟨-, h'⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hW0.top_neg_iff p i h'
      all_goals exact absurd (ψ.map_target (hb.axisPoint_mem_target (by norm_num))) hp)
    (fun p hp i hi => by
      rcases (hiff p i).1 hi with ⟨h', -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hp h'
      · exact ⟨by norm_num, 1, one_pow 2,
          ψ.right_inv (hb.axisPoint_mem_target (one_pow 2))⟩
      · exact ⟨by norm_num, -1, by norm_num, ψ.right_inv (hb.axisPoint_mem_target (by norm_num))⟩)
    hμ1 (hpos μ hμ)
    (by linarith [(min_le_right μ₀ _).trans (min_le_left (b / a * ε) (b / a / (|C| + 1))),
      mul_pos hβ hε.1])
  obtain ⟨v', T', hT', hW'T⟩ := hW'.exists_isBuilt_centred hb0 hh.contMDiff hνs (fun _ => rfl)
    (fun _ => rfl) hcY (fun x (hx : 0 ≤ h x + b * ν x) => by
      show c x + (h x - N.cut x) - chartFactor ψ (mixShape μ 1) x * (h x + b * ν x) ≤
        2 * (h x + b * ν x) - (h x - b * ν x)
      nlinarith [hcle x, (chartFactor_mem_Icc (ψ := ψ)
        (isTopShape_mixShape ⟨hμ.1.le, hμ1.2⟩ (u := 1) (by norm_num)).mem_Icc x).1]) o
  have hTY : IsTubedTriple Y φY NY.cut NY.tube T' := by
    exact ⟨(twoSet_subset_core hNYf).trans (iUnion_mono fun i => image_mono (prod_mono le_rfl
      (singleton_subset_iff.2 (mem_ball_self (by norm_num))))), L', κ', _, gY, _, ν, v', hconn',
      hκ', hSY, hSYt, hgY, hgood, hT', fun q => Iff.rfl⟩
  -- the stabilisation in the chart
  have hbox : ∀ x ∈ ψ.source, |ψ x 0| ≤ 68 → transSq (ψ x) ≤ 93 ^ 2 →
      ‖ψ x‖ ≤ 121 ∧ plateau 68 93 (ψ x) = 1 := fun x _ h1 h2 => by
    have h0 : ψ x 0 ^ 2 ≤ 68 ^ 2 := by nlinarith [sq_abs (ψ x 0), abs_nonneg (ψ x 0)]
    exact ⟨by nlinarith [norm_sq_eq (ψ x), norm_nonneg (ψ x)],
      plateau_eq_one (by norm_num) (by norm_num) h0 h2⟩
  set Wb : WallTriple M := ⟨fun x => N.cut x + b * ν x, fun x => N.cut x - b * ν x,
    fun x => c x - chartFactor ψ (plateau 68 93) x * (N.cut x + b * ν x)⟩
  set Vb := birthWalls ψ (mixShape μ 0) N.cut h ν c b
  have hmix : mixShape μ 0 = plateau 68 93 := funext fun y => by simp [mixShape]
  have hst : IsStabilisation o Wb.piece Vb.piece := by
    refine hblock b ⟨hb0, hbb.le⟩ Wb Vb (fun x hx h1 h2 => ?_) (fun x hx h1 h2 => ?_)
      fun x hx => ?_
    · obtain ⟨hn, hp⟩ := hbox x hx h1 h2
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [Wb, chartFactor_of_mem hx, hp, (hcT x hx hn).self_of_nhds, hνψ x hx hn,
          hflat x hx]
        try ring
    · obtain ⟨hn, hp⟩ := hbox x hx h1 h2
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [Vb, birthWalls, hmix, chartFactor_of_mem hx, hp, (hcT x hx hn).self_of_nhds,
          hνψ x hx hn, hflat x hx, hheight x hx]
        try ring
    · have he := (hD.new_eventuallyEq hx).self_of_nhds
      refine ⟨?_, ?_, ?_⟩ <;> simp [Wb, Vb, birthWalls, hmix, he]
  have hTW : IsCarried o T Wb.piece := by
    refine (hTT₂.trans hTT₀).trans ?_
    rw [← hcpiece]
    exact hD.isCarried_old o
  have hlW : IsLocallyTrisected Wb.piece := hTW.isLocallyTrisected hT.isLocallyTrisected
  exact ⟨T, T', ⟨φ, _, hN₂f, hT⟩, ⟨φY, _, hNYf, hTY⟩,
    ((IsStablyEquivalent.of_isCarried hTW).trans (.of_isStabilisation hst) hlW).trans
      (.of_isCarried (hcar.trans hW'T)) (hst.isLocallyTrisected hlW)⟩

end HandleCalculus.Trisect

end

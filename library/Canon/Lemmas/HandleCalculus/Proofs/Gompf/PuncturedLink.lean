/-
A surgery link of a closed three-manifold with good tubes in a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodNull
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.PuncturedSpin
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.DualTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.SlabTube
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Good surgery links of punctured collars

Let a closed three-manifold less a point have a collar in a closed four-manifold in which no turn
bounds, and let closed curves in the collar be contractible.  Then the three-manifold is surgery
on a link in the three-sphere whose new solid tori, thickened in the collar, are good circle tubes
of the four-manifold.

## Main results

* `HandleCalculus.Gompf.IsPuncturedCollar.exists_link`: the link and the tubes.
-/

open Set Function Filter Topology Metric Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

variable {M : ClosedFour} {L : BordismB.ClosedOrientedManifold 3}
  {i : EuclideanSpace ℝ (Fin 3) → L.carrier} {b : ℝ × L.carrier → M.carrier} {y₀ : L.carrier}
  {δ : ℝ}

/-- A solid tube of the level whose frames have the value one gives a good tube. -/
private theorem exists_goodTube (hb : IsPuncturedCollar b y₀ δ) {S : Set M.carrier}
    (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, γ θ ∈ S) → γ.Nullhomotopic)
    {w : singularHomology 1 ↥(framesOn M.orientation S) →+ ZMod 2}
    (hw : ∀ γ, w (closedCurveClass γ) = 0 ↔ ((frameIncl M.orientation S).comp γ).Nullhomotopic)
    {γ : C(Circle, PositiveFrames L.orientation.toOther 3)}
    {Λ : C(Circle, ↥(framesOn M.orientation S))}
    (hΛ : ∀ θ (k : Fin 3), (Λ θ).1.1 k.castSucc =
      tangentMap (𝓡 3) (𝓡∂ 4) (fun y => b (0, y)) ((γ θ).1 k))
    (hΛ3 : ∀ θ, (Λ θ).1.1 3 = tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 4)
      (fun t : ℝ => b (t, PositiveFrames.foot L.orientation.toOther 3 (γ θ))) ⟨(0 : ℝ), (-1 : ℝ)⟩)
    (hΛw : w (closedCurveClass Λ) = 1) {σ : ℝ × ℂ → L.carrier}
    (hσ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ) (hper : ∀ t z, σ (t + 1, z) = σ (t, z))
    (hinj : ∀ p q, σ p = σ q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) {ρ : ℝ} (hρ : 0 < ρ)
    (hρδ : ρ ≤ δ) (hσy : ∀ t z, ‖z‖ < ρ → σ (t, z) ≠ y₀) {η : ℝ} (hη : η = 1 ∨ η = -1)
    (hγ : ∀ t : ℝ,
      (γ (Circle.exp (2 * π * t))).1 0 =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ ⟨(t, 0), ((1 : ℝ), (0 : ℂ))⟩ ∧
      (γ (Circle.exp (2 * π * t))).1 1 =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ ∧
      (γ (Circle.exp (2 * π * t))).1 2 =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ ⟨(t, 0), ((0 : ℝ), η • Complex.I)⟩) :
    ∃ (U : CircleModel → M.carrier) (hU : IsCircleTube M U), hU.IsGoodNull ∧
      ∀ (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ), U (a, Circle.exp (2 * π * t)) =
        b (η * squash ρ a 2, σ (t, (squash ρ a 0 : ℂ) + (squash ρ a 1 : ℂ) * Complex.I)) := by
  have hcomp : ∀ (t : ℝ) (v : ℝ × ℂ), tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) (fun p => b (0, σ p))
      ⟨(t, 0), v⟩ = tangentMap (𝓡 3) (𝓡∂ 4) (fun x => b (0, x))
        (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ ⟨(t, 0), v⟩) := fun t v =>
    tangentMap_comp_at (⟨(t, 0), v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
      (((hb.isLocalDiffeomorphAt (0, σ (t, 0)) (by simpa using hb.pos)
        (hσy t 0 (by simpa))).contMDiffAt.comp _
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
      (hσ.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨U, hU, hUS, hUf, hUc⟩ := exists_slabTube (X := {y₀}ᶜ)
    (fun p hp hp' => hb.isLocalDiffeomorphAt p hp hp') hb.injOn hσ hσy hper hinj hρ hρδ hη Λ
    fun t => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcomp, ← (hγ t).1]
        exact hΛ _ 0
      · rw [hcomp, ← (hγ t).2.1]
        exact hΛ _ 1
      · rw [hcomp, ← (hγ t).2.2]
        exact hΛ _ 2
      · refine (hΛ3 _).trans ?_
        rw [show PositiveFrames.foot L.orientation.toOther 3 (γ (Circle.exp (2 * π * t))) =
          σ (t, 0) from congrArg Bundle.TotalSpace.proj (hγ t).1]
  exact ⟨U, hU, (hU.isGoodNull_iff_of_forall (hn _ hUS) hUS hw).2 (hUc ▸ hΛw), hUf⟩

/-- **A surgery link with good tubes**: the closed three-manifold is surgery on a link whose new
solid tori miss the point and, thickened in the collar, are disjoint good tubes in a given
neighbourhood of the level. -/
theorem IsPuncturedCollar.exists_link [ConnectedSpace M.carrier] [ConnectedSpace L.carrier]
    {m : M.carrier} (hm : ¬TurnBounds univ m) (hb : IsPuncturedCollar b (i 0) δ)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hij : Injective i)
    (hn : ∀ γ : C(Circle, M.carrier),
      (∀ θ, γ θ ∈ b '' {p | |p.1| < δ ∧ p.2 ≠ i 0}) → γ.Nullhomotopic)
    {V : Set M.carrier} (hV : IsOpen V) (hbV : ∀ y, y ≠ i 0 → b (0, y) ∈ V) :
    ∃ (E : SpatialFramedLink) (τ : Fin E.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → L.carrier) (σ : Fin E.numComponents → ℝ × ℂ → L.carrier) (ρ : ℝ)
      (U : Fin E.numComponents → CircleModel → M.carrier) (hU : ∀ j, IsCircleTube M (U j)),
      0 < ρ ∧ E.toLink.IsSurgeryGluing L.toOther.orientation τ ψ σ ∧
      (∀ j t z, ‖z‖ ≤ ρ → σ j (t, z) ≠ i 0) ∧ (∀ j, (hU j).IsGoodNull) ∧
      (Pairwise fun j l => Disjoint (range (U j)) (range (U l))) ∧ (∀ j p, U j p ∈ V) ∧
      ∀ j (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ), ∃ s : ℝ, |s| ≤ |squash ρ a 2| ∧
        U j (a, Circle.exp (2 * π * t)) = b (s, σ j (t, (((squash ρ a) 0 : ℝ) : ℂ) +
          (((squash ρ a) 1 : ℝ) : ℂ) * Complex.I)) := by
  let A : Set (ℝ × L.carrier) := {p | |p.1| < δ ∧ p.2 ≠ i 0}
  have h0 : |(0 : ℝ)| < δ := by simpa using hb.pos
  have hA : IsOpen A := (isOpen_lt (f := fun p : ℝ × L.carrier => |p.1|) (by fun_prop)
    continuous_const).inter (isOpen_compl_singleton.preimage continuous_snd)
  have hbc : ContinuousOn b A := fun p hp =>
    (hb.isLocalDiffeomorphAt p hp.1 hp.2).contMDiffAt.continuousAt.continuousWithinAt
  -- the class on the frames over the collar, and the spin structure
  have : PathConnectedSpace ↥(b '' A) := by
    have : LocallyPathConnectedSpace L.carrier :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) L.carrier
    have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace L.carrier›
    have h := (IsOpenEmbedding.of_continuous_injective_isOpenMap hi.contMDiff.continuous hij
      hi.isOpenMap).isPathConnected_compl_image_closedBall
        (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) le_rfl
    rw [closedBall_zero, image_singleton] at h
    have h' := ((convex_Ioo (-δ) δ).isPathConnected ⟨0, by simpa using hb.pos⟩).prod h
    refine isPathConnected_iff_pathConnectedSpace.1 (IsPathConnected.image' ?_ hbc)
    convert h' using 1
    ext p
    exact and_congr abs_lt Iff.rfl
  obtain ⟨w, hw, hw0⟩ := exists_isTurnOdd_nullhomotopic (S := b '' A)
    (fun γ => hn _ fun θ => (γ θ).2) hm
  obtain ⟨s, hs⟩ := hb.exists_spinStructure hi hij
    (fun p hp hp' => mem_image_of_mem b (show p ∈ A from ⟨hp, hp'⟩)) hw
  -- the link and its new tubes
  have : ConnectedSpace L.toOther.carrier := ‹ConnectedSpace L.carrier›
  obtain ⟨E, τ, ψ, σ, ρ₀, hρ₀, gl, hσP, hframes⟩ :=
    exists_evenGluing (L := L.toOther) s (finite_singleton (i 0))
  have hsys := gl.isSurgeryExchange.target_tubes
  have hσ0 : ∀ j t z, ‖z‖ ≤ ρ₀ → σ j (t, z) ≠ i 0 := hσP
  have hσc : ∀ j, Continuous (σ j) := fun j => (hsys.isLocalDiffeomorph j).contMDiff.continuous
  -- the radius
  let K : Set L.carrier := ⋃ j, σ j '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ₀)
  have hK : IsCompact K :=
    isCompact_iUnion fun j => (isCompact_closedTube (hσc j) (hsys.periodic j) ρ₀).1
  have hKmem : ∀ j t z, ‖z‖ ≤ ρ₀ → σ j (t, z) ∈ K := fun j t z hz =>
    mem_iUnion.2 ⟨j, (isCompact_closedTube (hσc j) (hsys.periodic j) ρ₀).2 t z hz⟩
  have hKP : ∀ y ∈ K, y ≠ i 0 := fun y hy => by
    obtain ⟨j, ⟨t, z⟩, ⟨-, hz⟩, rfl⟩ := mem_iUnion.1 hy
    exact hσ0 j t z (mem_closedBall_zero_iff.1 hz)
  obtain ⟨ρ, hρ, hρ₀', hρδ, hρV⟩ : ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ ≤ δ ∧ ∀ s y, |s| < ρ → y ∈ K →
      b (s, y) ∈ V := by
    obtain ⟨I, Y, hI, -, hI0, hY, hIY⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ))) hK (hbc.isOpen_inter_preimage hA hV) (by
        rintro ⟨t, y⟩ ⟨rfl, hy⟩
        exact ⟨⟨h0, hKP y hy⟩, hbV y (hKP y hy)⟩)
    obtain ⟨d, hd0, hdI⟩ := Metric.mem_nhds_iff.1 (hI.mem_nhds (hI0 rfl))
    refine ⟨min (min ρ₀ d) δ, lt_min (lt_min hρ₀ hd0) hb.pos,
      (min_le_left _ _).trans (min_le_left _ _), min_le_right _ _,
      fun s y hs hy => (hIY (mk_mem_prod (hdI ?_) (hY hy))).2⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  -- the tubes
  have main : ∀ j, ∃ (U : CircleModel → M.carrier) (hU : IsCircleTube M U) (η : ℝ),
      (η = 1 ∨ η = -1) ∧ hU.IsGoodNull ∧ ∀ (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        U (a, Circle.exp (2 * π * t)) = b (η * squash ρ a 2,
          σ j (t, (squash ρ a 0 : ℂ) + (squash ρ a 1 : ℂ) * Complex.I)) := fun j => by
    obtain ⟨η, γ, hη, hγ, hval⟩ := hframes j
    have hfoot : ∀ θ, PositiveFrames.foot L.orientation.toOther 3 (γ θ) ≠ i 0 := fun θ => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
      rw [show PositiveFrames.foot L.orientation.toOther 3 (γ (Circle.exp (2 * π * t))) =
        σ j (t, 0) from congrArg Bundle.TotalSpace.proj (hγ t).1]
      exact hσ0 j t 0 (by simpa using hρ₀.le)
    obtain ⟨Λ, hΛ, hΛ3, hΛw⟩ := hs γ hfoot
    obtain ⟨U, hU, hgood, hUf⟩ := exists_goodTube hb hn hw0 hΛ hΛ3 (hΛw.trans hval)
      (hsys.isLocalDiffeomorph j) (hsys.periodic j) (fun p q hpq => (hsys.eq_imp j j p q hpq).2)
      hρ hρδ (fun t z hz => hσ0 j t z (hz.le.trans hρ₀')) hη hγ
    exact ⟨U, hU, η, hη, hgood, hUf⟩
  choose U hU η hη hgood hUf using main
  have hsq : ∀ j (a : EuclideanSpace ℝ (Fin 3)), |η j * squash ρ a 2| = |squash ρ a 2| :=
    fun j a => by rcases hη j with h | h <;> simp [h]
  have hsρ : ∀ j (a : EuclideanSpace ℝ (Fin 3)), |η j * squash ρ a 2| < ρ := fun j a =>
    (hsq j a).trans_lt ((norm_coords_le _).2.trans_lt (norm_squash_lt hρ a))
  have hzρ : ∀ (a : EuclideanSpace ℝ (Fin 3)),
      ‖((squash ρ a 0 : ℝ) : ℂ) + ((squash ρ a 1 : ℝ) : ℂ) * Complex.I‖ ≤ ρ₀ := fun a =>
    (norm_coords_le _).1.trans ((norm_squash_lt hρ a).le.trans hρ₀')
  refine ⟨E, τ, ψ, σ, ρ, U, hU, hρ, gl, fun j t z hz => hσ0 j t z (hz.trans hρ₀'), hgood,
    fun j l hjl => disjoint_left.2 ?_, fun j p => ?_, fun j a t => ⟨_, (hsq j a).le, hUf j a t⟩⟩
  · rintro _ ⟨⟨a, φ⟩, rfl⟩ ⟨⟨a', φ'⟩, hq⟩
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq φ
    obtain ⟨t', rfl⟩ := exists_exp_two_pi_eq φ'
    rw [hUf, hUf] at hq
    have := hb.injOn ⟨(hsρ l a').trans_le hρδ, hσ0 l t' _ (hzρ a')⟩
      ⟨(hsρ j a).trans_le hρδ, hσ0 j t _ (hzρ a)⟩ hq
    exact hjl (hsys.eq_imp l j _ _ (congrArg Prod.snd this)).1.symm
  · obtain ⟨a, φ⟩ := p
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq φ
    rw [hUf]
    exact hρV _ _ (hsρ j a) (hKmem j t _ (hzρ a))

end HandleCalculus.Gompf

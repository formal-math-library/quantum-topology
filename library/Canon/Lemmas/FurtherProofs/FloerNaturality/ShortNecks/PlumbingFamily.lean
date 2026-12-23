/-
Connected sums with moving parameters, marked by one surface, are a smooth family.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Precomposition
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily

/-!
# Families of connected sums

The connected sums of two surfaces along discs of different sizes are quotients of pieces of them.
Let them be marked by a surface sewn to the torus.  When the marking is the composite of the
inclusion of a piece with a smooth family of surfaces marked by the old one, and with one map of the
torus, the sums are a smooth family of surfaces.

## Main results

* `FurtherProofs.FloerNaturality.exists_oldMap_or_newMap`: the points of the sewn surface.
* `FurtherProofs.FloerNaturality.isSurfaceFamily_of_parts`: the smooth family.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Complex structures that depend smoothly on the parameter do so after holomorphic maps. -/
theorem dependsSmoothly_comp_of_mdifferentiableAt {P Z : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℝ, ℂ) ∞ Z]
    {Y R : P → Type*} [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace ℂ (Y p)]
    [∀ p, TopologicalSpace (R p)] [∀ p, ChartedSpace ℂ (R p)] {F : ∀ p, Z → Y p} {G : ∀ p, Z → R p}
    {e : ∀ p, Y p → R p} {T : Set P} {A : Set Z}
    (h : DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := Y) F
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) T A)
    (hF : ∀ p ∈ T, ∀ z ∈ A, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F p) z)
    (he : ∀ p ∈ T, ∀ z ∈ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e p) (F p z))
    (hG : ∀ p ∈ T, ∀ z ∈ A, G p =ᶠ[𝓝 z] e p ∘ F p) :
    DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := R) G
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) T A := by
  obtain ⟨K, hK, hKs⟩ := h
  refine ⟨K, fun p hp z hz v => ?_, hKs⟩
  have hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e p) (F p z) := by
    have hc := (he p hp z hz).hasMFDerivAt
    exact HasMFDerivAt.mdifferentiableAt ⟨hc.1, HasFDerivWithinAt.restrictScalars ℝ hc.2⟩
  have hcomp : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G p) z u) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e p) (F p z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F p) z u) := fun u => by
    rw [(hG p hp z hz).mfderiv_eq, mfderiv_comp z hr (hF p hp z hz)]
    rfl
  exact (hcomp _).trans ((congrArg _ (hK p hp z hz v)).trans
    ((ModuliTransport.mfderiv_real_smul_I (he p hp z hz) _).trans
      (congrArg (fun u : ℂ => Complex.I • u) (hcomp v).symm)))

section Cover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A point of the model is on the old piece or is a point of the torus off the disc of the
puncture. -/
theorem exists_oldMap_or_newMap {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)
    (q : ModelSurface c) : (∃ x ∈ (oldMap c).source, oldMap c x = q) ∨
      ∃ y ∈ (newMap c).source, 1 ≤ ‖centredLift y‖ ∧ newMap c y = q := by
  rcases mem_oldMap_target_or c q with h | h
  · exact Or.inl ⟨_, (oldMap c).map_target h, (oldMap c).right_inv h⟩
  have hy := (newMap c).map_target h
  have hq := (newMap c).right_inv h
  set y := (newMap c).symm q
  by_cases hyT : y ∈ (torusCoordinates.coord 0).source
  swap
  · exact Or.inr ⟨y, hy, not_lt.1 fun hn => hyT ((mem_torusCoordinates_source y).2 hn), hq⟩
  set v := torusCoordinates.coord 0 y with hv
  have hyv := (torusCoordinates.coord 0).left_inv hyT
  have hv4 : ‖v‖ < 4 := by
    have := (torusCoordinates.coord 0).map_source hyT
    rwa [torusCoordinates_target, mem_ball_zero_iff] at this
  have hv1 : 1 / 4 < ‖v‖ := by
    by_contra hn
    rw [newMap_source c hc] at hy
    exact hy ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 hn), hyv⟩
  have hv0 : 0 < ‖v‖ := by linarith
  have ht : v⁻¹ ∈ (c.coord 0).target := by
    rw [hc, mem_ball_zero_iff, norm_inv, inv_lt_comm₀ hv0 (by norm_num)]
    linarith
  have hxs : (c.coord 0).symm v⁻¹ ∈ (oldMap c).source := by
    rw [oldMap_source]
    rintro ⟨u, hu, he⟩
    have hut : u ∈ (c.coord 0).target := hc ▸ closedBall_subset_ball (by norm_num) hu
    rw [(c.coord 0).symm.injOn hut ht he, mem_closedBall_zero_iff, norm_inv,
      inv_le_comm₀ hv0 (by norm_num)] at hu
    linarith
  refine Or.inl ⟨_, hxs, ?_⟩
  rw [oldMap_eq_newMap c hxs ((c.coord 0).map_target ht), (c.coord 0).right_inv ht, inv_inv, hyv,
    hq]

end Cover

section Family

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {Q R : ℝ → Type}
  [∀ t, TopologicalSpace (Q t)] [∀ t, ChartedSpace ℂ (Q t)] [∀ t, TopologicalSpace (R t)]
  [∀ t, ChartedSpace ℂ (R t)] {c : BoundaryCoordinates S 1}
  {e₁ : ∀ t, OpenPartialHomeomorph (Q t) (R t)} {e₂ : ∀ t, OpenPartialHomeomorph T (R t)}
  {s : ∀ t, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q t} {ψ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {h : ∀ t, ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R t}

/-- **Connected sums with moving parameters** are a smooth family of surfaces, when they are marked
by a surface sewn to the torus through a smooth family of surfaces on the old piece and one map on
the torus. -/
theorem isSurfaceFamily_of_parts (hc : (c.coord 0).target = ball 0 4)
    (he₁ : ∀ t, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e₁ t) (e₁ t).source)
    (he₂ : ∀ t, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e₂ t) (e₂ t).source)
    (hs : IsSurfaceFamily univ s) (hψ : IsOrientationPreservingOn ψ univ)
    (ho : ∀ t, IsOrientationPreservingOn (h t) univ)
    (hold : ∀ t, ∀ x ∈ (oldMap c).source,
      s t x ∈ (e₁ t).source ∧ h t (oldMap c x) = e₁ t (s t x))
    (hnew : ∀ t, ∀ y, 3 / 4 < ‖centredLift y‖ →
      ψ y ∈ (e₂ t).source ∧ h t (newMap c y) = e₂ t (ψ y)) : IsSurfaceFamily univ h := by
  refine isSurfaceFamily_of_dependsSmoothly (fun t _ p => ho t p (mem_univ p)) ?_
  refine .of_forall (fun t _ q _ => ((h t).mfderivToContinuousLinearEquiv (by simp) q).injective)
    fun q _ => ?_
  simp only [univ_inter]
  -- near the points of a piece the structures are those of a family on this piece
  have key : ∀ {Z : Type} {Y : ℝ → Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]
      [∀ t, TopologicalSpace (Y t)] [∀ t, ChartedSpace ℂ (Y t)]
      (m : OpenPartialHomeomorph Z (ModelSurface c))
      (_ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω m m.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω m.symm m.target)
      {φ : ∀ t, Z ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y t} (_ : IsSurfaceFamily univ φ)
      {e : ∀ t, OpenPartialHomeomorph (Y t) (R t)}
      (_ : ∀ t, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e t) (e t).source) {O : Set Z} (_ : IsOpen O)
      (_ : O ⊆ m.source) (_ : ∀ t, ∀ x ∈ O, φ t x ∈ (e t).source ∧ h t (m x) = e t (φ t x)),
      ∀ x ∈ O, ∃ u ∈ 𝓝 (m x), DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := R) (fun t => h t)
        (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) univ u := by
    intro Z Y _ _ _ _ _ m hm φ hφ e he O hO hOm hφe x hx
    have hloc : ∀ x ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ m x := fun x hx =>
      Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn m (contMDiffOn_real hm.1)
        (contMDiffOn_real hm.2) (hOm hx)
    refine DependsSmoothly.exists_of_comp (hO.mem_nhds hx) (hloc x hx) (fun t _ y hy =>
      ((h t).mdifferentiable (by simp) _).comp y ((hloc y hy).mdifferentiableAt (by simp))) ?_
    refine dependsSmoothly_comp_of_mdifferentiableAt (F := fun t => φ t) (e := fun t => e t)
      (hφ.dependsSmoothly.mono subset_rfl (subset_univ O))
      (fun t _ y _ => (φ t).mdifferentiable (by simp) y)
      (fun t _ y hy => (he t).mdifferentiableAt ((e t).open_source.mem_nhds (hφe t y hy).1))
      fun t _ y hy => ?_
    filter_upwards [hO.mem_nhds hy] with y' hy'
    exact (hφe t y' hy').2
  rcases exists_oldMap_or_newMap hc q with ⟨x, hx, rfl⟩ | ⟨y, hy, hy1, rfl⟩
  · exact key (oldMap c) (contMDiffOn_oldMap c) hs he₁ (oldMap c).open_source subset_rfl hold x hx
  · have hO : IsOpen {y : AngleTorus | 3 / 4 < ‖centredLift y‖} := by
      simpa only [compl_ofPred, not_le] using
        (isClosed_norm_centredLift_le (by norm_num : (3 / 4 : ℝ) < 1)).isOpen_compl
    exact key (newMap c) (contMDiffOn_newMap c) ((MarkedSurface.isSurfaceFamily_refl univ).precomp
      (ψ := fun _ => ψ) (ψ.contMDiff.comp contMDiff_snd).contMDiffOn fun _ _ => hψ) he₂
      ((newMap c).open_source.inter hO) inter_subset_left (fun t y hy => hnew t y hy.2) y
      ⟨hy, lt_of_lt_of_le (by norm_num) hy1⟩

end Family

end FurtherProofs.FloerNaturality

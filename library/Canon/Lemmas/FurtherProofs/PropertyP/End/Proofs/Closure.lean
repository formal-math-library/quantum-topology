/-
Representations of the group of a knot on the graphs of odd functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.FieldChange
import Canon.Lemmas.FurtherProofs.PropertyP.End.FunctionBound
import Canon.Lemmas.FurtherProofs.PropertyP.End.NotVisible
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.ClosureTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ParallelFunctions
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Proofs.CriticalSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Complement
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Complexity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Visible
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.QuietNear

/-!
# Representations on graphs

If the fibre of the angle is visible in the closed manifold of a knot, then for every odd function
there is a representation of the group of the knot on its graph.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.exists_representation`
-/

open Set Filter Topology Canon Canon.Sutured GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Gauge
open InstantonFloer.Closed MeasureTheory
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- Regular critical connections are irreducible. -/
theorem SliceTerm.IsRegular.isIrreducibleOn {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N]
    [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {S : SliceTerm he q}
    {A : Fin 3 → N → ℍ[ℝ]} (h : S.IsRegular A) (hA : IsConnection (𝓡 3) q A) :
    IsIrreducibleOn (𝓡 3) e q A univ := fun f hf hfq hf0 hfA x _ =>
  congrFun (h.eq_zero_of_covDeriv_eq_zero hA (contMDiffOn_univ.1 hf) (fun x => hf0 x trivial)
    (fun g x => hfq g x trivial) fun i x => hfA i x trivial) x

variable {L : _root_.Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (T : _root_.Knot.Tube L) {n : Counting} {c : TwistedSpace → ℝ} {K : Canon.Knot}
  {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Sutured.Piece SphereThree} {φ : SphereThree → ℂ}

/-- The layer lies off the exterior of the knot. -/
theorem layerPoint_notMem_range_inl (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    layerPoint T t ∉ range (gluing T).inl := by
  have h1 := Real.cos_le_one (Real.pi * t.2 0)
  have h2 := Real.neg_one_le_cos (Real.pi * t.2 0)
  rw [layerPoint, side_of_mem T (squareInTorus_layer_mem_piece _ _ _)]
  refine inr_notMem_range_inl T (squareInTorus_notMem_openSquare (.inr
    (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_))) <;> nlinarith [Real.pi_pos]

/-- The fibre of the angle has a normal field. -/
theorem exists_isNormalField_closedAngle (o : Manifold.Orientation (𝓡 3) (Closed T))
    {e : Fin 3 → (x : Closed T) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hX : IsSurfaceExterior F τ E φ)
    (hX' : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {a b : Closed T → ℂ} (h : IsOddFibre a b (closedAngle T φ)) :
    ∃ v, IsNormalField e (closedAngle T φ) v := by
  have := connectedSpace_closed T hX hX'
  obtain ⟨k, hk, hk1⟩ := exists_hasDegree_closedAngle hX hX' (T := T)
  have hne := isPreconnected_ne_one h.contMDiff h.norm_eq_one h.mfderiv_ne_zero h.isConnected hk hk1
  obtain ⟨v, -, -, -, hv⟩ := IsCircleMap.exists_isNormalField o he ⟨h.contMDiff, h.norm_eq_one⟩
    h.mfderiv_ne_zero h.isConnected.isPreconnected isOpen_univ
    (by simpa using h.isConnected.nonempty)
    (by simpa [← compl_eq_univ_sdiff, compl_ofPred] using hne) contMDiff_const
    fun _ => unitI_mul_self
  exact ⟨_, hv⟩

/-- **Representations on graphs.** -/
theorem CountsSolutions.exists_representation (hn : CountsSolutions n c) (hi : IsInvariant n)
    {α : ℝ} (hα : 0 < α)
    (hV : IsVisibility fun N _ _ a b E => ∀ u ∈ ({1, a} : Set (N → ℂ)), IsVisible n α N u b E)
    (o : Manifold.Orientation (𝓡 3) (Closed T)) (hX : IsSurfaceExterior F τ E φ)
    (hX' : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {g : ℕ} (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g) (hpos : 0 < g)
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup L.complement (T.basePoint 0)))
    (a : ℕ →₀ ℝ) :
    ∃ (ρ : FundamentalGroup L.complement (T.basePoint 0) →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (s : ℝ),
      u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp s) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ =
          torusSU2 (Circle.exp (Real.pi + a.sum fun k b => b * Real.sin (k * s))) := by
  by_contra H
  have := connectedSpace_closed T hX hX'
  obtain ⟨r, hr⟩ := hV.isInductive.closedAngle T o hX hX' hg hF hpos
  obtain ⟨_, _, _, _, -, -, -, hO, -, -⟩ := exists_isContext_closed T hX hX' hg hF hpos
  let R : RootData (Fin 2) (Closed T) :=
    { toFun := ![narrowDual T r, waistDual T]
      continuous_toFun := Fin.forall_fin_two.2
        ⟨(contMDiff_narrowDual T r).continuous, (contMDiff_waistDual T).continuous⟩
      ne_zero := Fin.forall_fin_two.2 ⟨fun p => norm_ne_zero_iff.1
        ((norm_narrowDual T r p).trans_ne one_ne_zero), fun p => norm_ne_zero_iff.1
          ((norm_waistDual T p).trans_ne one_ne_zero)⟩ }
  have := pathConnectedSpace_cover T (a := R) (r := r) rfl rfl
  borelize R.Cover
  obtain ⟨e, o', f, ψ, D, C, b, W, ht, hl, hW, hf, hψ, hcr⟩ :=
    exists_loopLayer_closed hX hX' hT o (a := R) (r := r) rfl rfl
  obtain ⟨hcr, hreg⟩ := hcr a H
  let Λ := hl.loopLayer f.isFrame ht hW
  obtain ⟨P, π, hP, m, hm, x, hx, hsys⟩ := (Λ.isHolonomyGradient_oddTerm ht
    (fun _ hx => Λ.flow_one_of_pairTwist hx) a).exists_isRegularSystem hreg hcr
  obtain ⟨β, hβ⟩ := Λ.exists_abs_function_oddTerm_le ht a Real.two_pi_pos.ne'
  obtain ⟨v, hv⟩ := exists_isNormalField_closedAngle T o e.isFrame hX hX' hO
  refine hn.not_isVisible (L := R.proj ⁻¹' (range (gluing T).inl)ᶜ) hi
    (mul_pos hα (Int.cast_pos.2 (hO.complexity_pos o))) e.isFrame hv rfl rfl hf
    ((gluing T).isOpenEmbedding_inl.isOpen_range.isClosed_compl.preimage R.continuous_proj) ?_
    (fun g y hy => hy) ?_ (fun A hA => (hP A hA).symm) hβ (hsys.isQuietNear ht)
    (fun k => ⟨(hx k).1.closed, hsys.vectorField_eq k⟩) (fun k => (hx k).1)
    (fun k => (hreg _ (hx k)).isIrreducibleOn (hx k).1)
    ((Fintype.card_fin m).trans_le hm) (hr _ (.inr rfl))
  · obtain ⟨y, hy⟩ := R.isQuotientCoveringMap_proj.surjective ((gluing T).inl
      ⟨T 0 (0, 2), (apply_mem_exteriorInterior_iff T 0 2).2 (by simp)⟩)
    exact fun h => (h ▸ mem_univ y : y ∈ R.proj ⁻¹' (range (gluing T).inl)ᶜ) ⟨_, hy.symm⟩
  · intro Y b τ R' j ρ hj hρ hρc hρs
    obtain ⟨Q, hQ, hQs⟩ := hj.exists_slabTerm Y.isLocalFrameOn f.isFrame Y.isTwist ht hl hW a hρ
      hρc hρs
    refine ⟨Q, hQ, hQs.trans (image_mono (prod_mono_right ?_))⟩
    rintro _ ⟨g, t, -, rfl⟩
    exact ((hψ t).symm ▸ layerPoint_notMem_range_inl T t :
      R.proj (ψ t) ∉ range (gluing T).inl)

end FurtherProofs.PropertyP

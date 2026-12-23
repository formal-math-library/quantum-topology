import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.MiddleLevel

/-!
# A knot that keeps the order

The two ends of a knot and the middle end of its blow-up at the saddle are fillings of one
punctured singular level, along the two factors of a torus and along its diagonal.  If the ends
have the same finite order of first homology, the middle end has twice this order.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_positive_saddle`: a saddle with a
  positive chart.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Saddle.exists_highFilling`: the outgoing
  end as a filling.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsBlowUp.exists_keep`: the two knots change
  the order. -/

open Set Function Topology

open scoped Manifold ContDiff

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}

/-- **A positive saddle.**  A knot has a saddle whose chart is positive. -/
theorem exists_positive_saddle (h : HasTwoHandles W 1) :
    ∃ S : Saddle W, (Manifold.Orientation.euclidean 4).Preserves W.orientation
      (S.chart ∘ Kirby.toR4.symm) := by
  obtain ⟨S⟩ := nonempty_saddle h
  set e : EuclideanSpace ℝ (Fin 4) → W.carrier := S.chart ∘ Kirby.toR4.symm
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ e := fun x =>
    (Kirby.toR4.symm.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (S.isLocalDiffeomorph_chart _)
  have hsign : (Manifold.Orientation.euclidean 4).Preserves W.orientation e ∨
      (Manifold.Orientation.euclidean 4).Preserves (-W.orientation) e := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
      W.orientation ((hloc 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact Or.inl fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt hn isPreconnected_univ
        (fun y _ => hloc y) (mem_univ _) (mem_univ x)
    · exact Or.inr fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt hn isPreconnected_univ
        (fun y _ => hloc y) (mem_univ _) (mem_univ x)
  rcases hsign with hp | hm
  · exact ⟨S, hp⟩
  let L : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE
  have hL : ∀ z, L z = (z.1, starRingEnd ℂ z.2) := fun z => rfl
  let S' : Saddle W :=
    { fn := S.fn
      chart := S.chart ∘ L
      scale := S.scale
      scale_pos := S.scale_pos
      isLocalDiffeomorph_chart := fun z =>
        (L.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (S.isLocalDiffeomorph_chart _)
      injective_chart := S.injective_chart.comp L.injective
      fn_chart := fun z h₁ h₂ => by
        show S.fn.toFun (S.chart (L z)) = S.fn.toFun (S.chart (L 0)) + _
        rw [map_zero, S.fn_chart (L z) (by rwa [hL]) (by rwa [hL, Complex.norm_conj]), hL,
          Complex.norm_conj]
      eq_of_isCriticalPoint := fun x hx => by
        show x = S.chart (L 0)
        rw [map_zero]
        exact S.eq_of_isCriticalPoint x hx }
  refine ⟨S', ?_⟩
  set v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  have hv : v ≠ 0 := by simp [v]
  set R := (Submodule.span ℝ {v})ᗮ.reflection
  have hR : ∀ x, S'.chart (Kirby.toR4.symm x) = e (R x) := fun x => by
    show S.chart (L (Kirby.toR4.symm x)) = S.chart (Kirby.toR4.symm (R x))
    congr 1
    have hRx : R x = x - (2 * x 3) • v := by
      simp only [R, Submodule.reflection_orthogonal, Submodule.reflection_singleton_apply,
        LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg]
      simp [v, EuclideanSpace.inner_single_left, mul_smul, two_smul]
    rw [hL, hRx, Kirby.toR4_symm_apply, Kirby.toR4_symm_apply]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [v]
    ring
  have heR : (Manifold.Orientation.euclidean 4).Preserves W.orientation (e ∘ R) := fun x => by
    have h₁ : (-Manifold.Orientation.euclidean 4).Preserves W.orientation e :=
      Manifold.Orientation.neg_preserves_iff.2 hm
    exact (h₁ (R x)).comp (Manifold.Orientation.euclidean_reverses_reflection v hv x)
      ((hloc _).contMDiffAt.mdifferentiableAt (by simp))
      (R.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.contMDiffAt.mdifferentiableAt
        (n := ∞) (by simp))
  exact (show S'.chart ∘ Kirby.toR4.symm = e ∘ R from funext hR) ▸ heR

namespace Saddle

variable (S : Saddle W)

/-- **The outgoing end is a filling** of the punctured singular level. -/
theorem exists_highFilling [hN : ConnectedSpace N.carrier] :
    ∃ F : TubeFilling N.carrier S.Punctured, ∀ θ : Circle, (F.meridian θ).1 =
      S.chart (((1 / 4 : ℝ) : ℂ) * θ, ((1 / 4 : ℝ) : ℂ)) := by
  let S' : Saddle W.upsideDown :=
    { fn := S.fn.upsideDown
      chart := S.chart ∘ Prod.swap
      scale := S.scale
      scale_pos := S.scale_pos
      isLocalDiffeomorph_chart := fun z =>
        ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph z).comp _ _
          (S.isLocalDiffeomorph_chart _)
      injective_chart := S.injective_chart.comp Prod.swap_injective
      fn_chart := fun z h₁ h₂ => by
        show 1 - S.fn.toFun (S.chart (z.2, z.1)) = 1 - S.fn.toFun (S.chart (0, 0)) + _
        rw [S.fn_chart (z.2, z.1) h₂ h₁, show ((0, 0) : ℂ × ℂ) = 0 from rfl]
        ring
      eq_of_isCriticalPoint := fun x hx =>
        S.eq_of_isCriticalPoint x ((Manifold.isCriticalPoint_const_sub_iff 1).1 hx) }
  have : ConnectedSpace N.reverse.carrier := hN
  obtain ⟨F, hF⟩ := S'.exists_lowFilling
  have he : {x : W.carrier | S'.fn.toFun x = S'.value ∧ x ≠ S'.chart 0} =
      {x : W.carrier | S.fn.toFun x = S.value ∧ x ≠ S.chart 0} := by
    ext x
    show 1 - S.fn.toFun x = 1 - S.fn.toFun (S.chart 0) ∧ x ≠ S.chart 0 ↔ _
    rw [sub_right_inj]
    rfl
  exact ⟨F.map (Homeomorph.refl _) (Homeomorph.setCongr he), hF⟩

end Saddle

namespace IsBlowUp

variable {S : Saddle W} {U : BordismB M N} {π : U.carrier → W.carrier}
  {c₁ c₂ : ℂ × ℂ → U.carrier} (h : IsBlowUp S U π c₁ c₂)

include h

/-- **Two knots that change the order.**  A negative definite blow-up at the saddle of a knot
that keeps the order is cut into two negative definite knots that change it. -/
theorem exists_keep (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hU : IsNegativeDefinite U.orientation)
    (hord : Manifold3.firstHomologyOrder N.carrier = Manifold3.firstHomologyOrder M.carrier) :
    ∃ (M' : BordismB.ClosedOrientedManifold 3) (U₁ : BordismB M M') (U₂ : BordismB M' N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier ∧ HasSpinCuts U₁ U₂ U ∧
      IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧
      Manifold3.firstHomologyOrder M'.carrier ≠ Manifold3.firstHomologyOrder M.carrier ∧
      IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧
      Manifold3.firstHomologyOrder N.carrier ≠ Manifold3.firstHomologyOrder M'.carrier := by
  obtain ⟨L, U₁, U₂, hL, hcut, hn₁, ht₁, hn₂, ht₂, F, hF⟩ := h.exists_middle hM hN hU
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  obtain ⟨FM, hFM⟩ := S.exists_lowFilling
  obtain ⟨FN, hFN⟩ := S.exists_highFilling
  have : PathConnectedSpace S.Punctured := FM.pathConnectedSpace
  have : Infinite (SingularHomology.integralH1 S.Punctured) :=
    FM.infinite (exists_zsmul_eq_zero_homology_two hM)
  have hT : ∀ z : Circle × Circle,
      S.fn.toFun (S.chart (((1 / 4 : ℝ) : ℂ) * z.1, ((1 / 4 : ℝ) : ℂ) * z.2)) = S.value ∧
        S.chart (((1 / 4 : ℝ) : ℂ) * z.1, ((1 / 4 : ℝ) : ℂ) * z.2) ≠ S.chart 0 := fun z => by
    have hn : ∀ θ : Circle, ‖((1 / 4 : ℝ) : ℂ) * θ‖ = 1 / 4 := fun θ => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    refine ⟨(S.fn_chart_eq_value_iff ?_).2 ((hn _).trans (hn _).symm), fun e => ?_⟩
    · rw [Prod.norm_def]
      simp only [hn, max_self]
      norm_num
    · have h0 : ‖((1 / 4 : ℝ) : ℂ) * z.1‖ = ‖(0 : ℂ)‖ :=
        congrArg (fun w => ‖w.1‖) (S.injective_chart e)
      rw [hn, norm_zero] at h0
      norm_num at h0
  let T : C(Circle × Circle, S.Punctured) :=
    ⟨fun z => ⟨_, hT z⟩, (S.isOpenEmbedding_chart.continuous.comp (by fun_prop)).subtype_mk _⟩
  have e : F.meridianClass = FN.meridianClass + FM.meridianClass := by
    have e₁ : F.meridian = T.comp ⟨fun z => (z, z), by fun_prop⟩ :=
      ContinuousMap.ext fun θ => Subtype.ext (hF θ)
    have e₂ : FN.meridian = T.comp ⟨fun z => (z, 1), by fun_prop⟩ :=
      ContinuousMap.ext fun θ => Subtype.ext <| (hFN θ).trans <| by
        show _ = S.chart (((1 / 4 : ℝ) : ℂ) * θ, ((1 / 4 : ℝ) : ℂ) * ((1 : Circle) : ℂ))
        rw [Circle.coe_one, mul_one]
    have e₃ : FM.meridian = T.comp ⟨fun z => (1, z), by fun_prop⟩ :=
      ContinuousMap.ext fun θ => Subtype.ext <| (hFM θ).trans <| by
        show _ = S.chart (((1 / 4 : ℝ) : ℂ) * ((1 : Circle) : ℂ), ((1 / 4 : ℝ) : ℂ) * θ)
        rw [Circle.coe_one, mul_one]
    rw [TubeFilling.meridianClass, TubeFilling.meridianClass, TubeFilling.meridianClass, e₁, e₂,
      e₃]
    exact map_diagonal_generator T
  have hpos : ∀ {X : BordismB.ClosedOrientedManifold 3},
      Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier →
      Manifold3.firstHomologyOrder X.carrier ≠ 0 := fun {X} hX => by
    have := hX.2.2.2.2.2
    exact Nat.card_pos.ne'
  have h2 : Manifold3.firstHomologyOrder L.carrier = 2 * Manifold3.firstHomologyOrder N.carrier := by
    have hN0 := hpos hN
    have hL0 := hpos hL
    rw [F.firstHomologyOrder_eq_index, e] at hL0 ⊢
    rw [FN.firstHomologyOrder_eq_index] at hN0 ⊢
    refine index_zmultiples_add hN0 ?_ hL0
    rw [← FN.firstHomologyOrder_eq_index, ← FM.firstHomologyOrder_eq_index]
    exact hord.symm
  have hne : Manifold3.firstHomologyOrder L.carrier ≠ Manifold3.firstHomologyOrder N.carrier := by
    have := hpos hN
    omega
  exact ⟨L, U₁, U₂, hL, hcut, hn₁, ht₁, hord ▸ hne, hn₂, ht₂, hne.symm⟩

end IsBlowUp

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end

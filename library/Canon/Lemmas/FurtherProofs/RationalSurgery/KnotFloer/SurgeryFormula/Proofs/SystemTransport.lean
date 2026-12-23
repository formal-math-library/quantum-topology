/-
Fractional and twisted systems on a generic complex structure.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingFrameExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies

/-!
# Systems read on another complex structure

A diffeomorphism with positive Jacobian to another Riemann surface that lies over the same map to
the three-manifold carries a tube frame with the curves of a fractional or twisted system to such
a system there.  So the complex structure can be chosen after the curves, generic for any finite
set of their crossings: then no non-constant holomorphic sphere passes through a generator of two
families that cross only in that set.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.transport`,
  `KnotFloer.SurgeryFormula.IsFractionalSystem.transport`.
* `KnotFloer.SurgeryFormula.exists_generic_surface`: the structure with its diffeomorphism.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  {ι : S → Y} {ι' : S' → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
  (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)

/-- The translates with a curve carried along. -/
theorem fractionalFamily_transport (F : WindingFrame S (t + 1)) (γ : Circle → S) :
    fractionalFamily (F.transport e hpos) (e ∘ γ) = fun j => e ∘ fractionalFamily F γ j := by
  funext j
  by_cases hj : j = F.μ
  · subst hj
    rw [show fractionalFamily (F.transport e hpos) (e ∘ γ) F.μ = e ∘ γ from
      fractionalFamily_self (F := F.transport e hpos) (e ∘ γ), fractionalFamily_self]
  · have hj' : j ≠ (F.transport e hpos).μ := hj
    rw [fractionalFamily, update_of_ne hj', WindingFrame.longFamily, update_of_ne hj',
      fractionalFamily, update_of_ne hj, WindingFrame.longFamily, update_of_ne hj]
    rfl

/-- The waves with a curve carried along. -/
theorem shiftedFamily_transport (F : WindingFrame S (t + 1)) (φ : ℝ) (γ : Circle → S) :
    shiftedFamily (F.transport e hpos) φ (e ∘ γ) = fun j => e ∘ shiftedFamily F φ γ j := by
  funext j
  by_cases hj : j = F.μ
  · subst hj
    rw [show shiftedFamily (F.transport e hpos) φ (e ∘ γ) F.μ = e ∘ γ from
      shiftedFamily_self (F := F.transport e hpos) φ (e ∘ γ), shiftedFamily_self]
  · have hj' : j ≠ (F.transport e hpos).μ := hj
    rw [shiftedFamily, update_of_ne hj', shiftedFamily, update_of_ne hj]
    rfl

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The images of families that do not disconnect do not disconnect. -/
theorem isPreconnected_compl_transport {n : ℕ} {a : Fin n → Circle → S}
    (ha : IsPreconnected (circleSet a)ᶜ) : IsPreconnected (circleSet fun i => e ∘ a i)ᶜ := by
  rw [HS.circleSet_diffeomorph_comp, ← image_compl_eq (f := ⇑e) e.bijective]
  exact ha.image _ e.continuous.continuousOn

variable (he : ∀ x, ι' (e x) = ι x)

include he

/-- A parallel gap carried along. -/
theorem IsParallelGap.transport {η : ℝ} {P : ℝ × ℝ → S} (h : IsParallelGap T φT ι F σ η P) :
    IsParallelGap T φT ι' (F.transport e hpos) σ η (e ∘ P) where
  pos := h.pos
  parallel := h.parallel
  transition := h.transition
  level := h.level
  isBand := isBand_diffeomorph_comp e h.isBand
  level_parallel p hp := (he (P p)).trans (h.level_parallel p hp)
  transverse i v p hp hi := by
    have hi' : F.lower i v = P p := e.injective hi
    have hd : bandDeriv (e ∘ P) p (1, 0) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (P p) : ℂ →L[ℝ] ℂ) (bandDeriv P p (1, 0)) := by
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (e ∘ P) p ((1 : ℝ), (0 : ℝ)) = _
      rw [mfderiv_comp p (e.mdifferentiable (by simp) _)
        (h.isBand.contMDiff.mdifferentiableAt (by simp))]
      rfl
    show ((starRingEnd ℂ) (velocity (e ∘ F.lower i) v) * bandDeriv (e ∘ P) p (1, 0)).im ≠ 0
    rw [hd, MOV.velocity_comp (F.lower_isSmoothEmbedding i).contMDiff e.contMDiff, hi']
    exact (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (P p) : ℂ →L[ℝ] ℂ)
      (velocity (F.lower i) v) (bandDeriv P p (1, 0))).trans_ne
        (mul_ne_zero (MOV.det_mfderiv_ne_zero e _) (h.transverse i v p hp hi'))

/-- A family gap carried along. -/
theorem IsFamilyGap.transport {η : ℝ} (h : IsFamilyGap T φT ι F σ η) :
    IsFamilyGap T φT ι' (F.transport e hpos) σ η where
  pos := h.pos
  parallel := h.parallel
  transition := h.transition
  level := h.level
  band j hj p a c hp hc := by
    show ι' (e (F.band j p)) ≠ _
    rw [he]
    exact h.band j hj p a c hp hc
  exists_band := by
    obtain ⟨η', P, hle, hP⟩ := h.exists_band
    exact ⟨η', e ∘ P, hle, hP.transport e hpos he⟩

/-- A curve of fractional slope carried along. -/
theorem IsFractionalCurve.transport {q : ℕ} {N : ℤ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
    (h : IsFractionalCurve T ι a₀ δ₀ σ q N L γ) :
    IsFractionalCurve T ι' a₀ δ₀ σ q N L (e ∘ γ) :=
  ⟨h.isSmoothEmbedding.diffeomorph_comp e, fun u => (he (γ u)).trans (h.apply_eq u)⟩

/-- **A fractional system carried along.** -/
theorem IsFractionalSystem.transport {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ}
    {γ : Circle → S} (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ)
    (hι' : Injective ι') :
    IsFractionalSystem T φT ι' (F.transport e hpos) a₀ δ₀ σ q N ε b η L (e ∘ γ) where
  curve := D.curve.transport e he
  strands := D.strands
  frame := D.frame.transport e hpos (funext he)
  injective := hι'
  gap := D.gap.transport e hpos he
  slots := D.slots
  steep := D.steep
  free := D.free
  preconnected := by
    rw [fractionalFamily_transport]
    exact isPreconnected_compl_transport e D.preconnected

/-- **A twisted system carried along.** -/
theorem IsTwistedSystem.transport {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (hι' : Injective ι') :
    IsTwistedSystem T φT ι' (F.transport e hpos) a₀ δ₀ σ q n m a ε b c η φ (e ∘ γ) (e ∘ δ) where
  first := D.first.transport e hpos he hι'
  second := D.second.transport e hpos he hι'
  turns_lt := D.turns_lt
  slope_lt := D.slope_lt
  width_pos := D.width_pos
  width_le := D.width_le
  neg := D.neg
  neg_lt := D.neg_lt
  spread := D.spread
  radius_lt := D.radius_lt
  lt_gap := D.lt_gap
  lt_half := D.lt_half
  phase := ⟨D.phase.mem, D.phase.zero_off, D.phase.meet_off⟩
  preconnected := by
    rw [shiftedFamily_transport]
    exact isPreconnected_compl_transport e D.preconnected

omit he

section Generic

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {g : ℕ}

omit [RiemannSurface S'] in
/-- **A complex structure generic for finitely many points.**  A Riemann surface over an oriented
surface is diffeomorphic over it, with positive Jacobian, to one on which no non-constant
holomorphic sphere passes through a generator of two families that cross only in given finitely
many points. -/
theorem exists_generic_surface (hX : _root_.Surface.IsOfType X g 0 0)
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ₀ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ₀ : oS.Preserves oX Φ₀) {P : Set S} (hP : P.Finite) :
    ∃ (S₁ : Type) (_ : TopologicalSpace S₁) (_ : ChartedSpace ℂ S₁) (_ : RiemannSurface S₁)
      (_ : Nonempty S₁) (o₁ : Manifold.Orientation 𝓘(ℝ, ℂ) S₁)
      (Φ : S₁ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁),
      (∀ x, o₁.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      o₁.Preserves oX Φ ∧
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x, Φ (e x) = Φ₀ x) ∧
      ∀ a b : Fin g → Circle → S, Pairwise (Disjoint on (range ∘ a)) →
        (∀ i j, range (a i) ∩ range (b j) ⊆ P) →
        ∀ u v : ℂ → SymmetricProductSpace S₁ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) u →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
          u 0 ∈ torus (range ∘ fun i => e ∘ a i) ∩ torus (range ∘ fun j => e ∘ b j) →
            ∀ z, u z = u 0 := by
  obtain ⟨S₁, tS, cS, rS, _, nS, _, _, o₁, Φ, ho₁, -, hΦ, hgen⟩ :=
    exists_generic_complexStructure hX oX (hP.image Φ₀)
  set e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁ := Φ₀.trans Φ.symm with he'
  have hΦe : ∀ x, Φ (e x) = Φ₀ x := fun x => Φ.apply_symm_apply (Φ₀ x)
  refine ⟨S₁, tS, cS, rS, nS, o₁, Φ, e, ho₁, hΦ, fun x => det_mfderiv_pos_of_preserves hoS ho₁
    ((hΦ.diffeomorph_symm (Φ₀ x)).comp (hΦ₀ x)
      (Φ.symm.mdifferentiable (by simp) _) (Φ₀.mdifferentiable (by simp) _)), hΦe,
    fun a b ha hab => forall_eq_apply_zero_of_mem_torus_inter (fun i j hij => ?_)
      (Q := Φ ⁻¹' (Φ₀ '' P)) (fun i j x hx => ?_) fun p hp hpP => hgen p hp hpP⟩
  · simp only [onFun, comp_apply, range_comp]
    exact (disjoint_image_iff e.injective).2 (ha hij)
  · obtain ⟨⟨s, rfl⟩, u, hu⟩ := hx
    exact ⟨a i s, hab i j ⟨mem_range_self s, u, e.injective hu⟩, (hΦe (a i s)).symm⟩

end Generic

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

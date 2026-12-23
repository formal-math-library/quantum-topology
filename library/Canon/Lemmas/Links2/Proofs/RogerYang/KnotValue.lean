/-
The classical values of knots over a punctured surface are twisted traces.
-/
import Canon.Lemmas.Links2.SpinSign.BandSign
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroup
import Canon.Lemmas.Skein.RogerYang.Independence.DeckLoops
import Canon.Published2.TwistedTrace

/-!
# The classical values of knots are twisted traces

A spin group of a punctured surface, in the sense of the proofs (`IsSpinGroup`), gives every framed
knot over the surface a value (`knotValue`): a sign times the trace of the element of the group that
moves a lift of the knot. This is the twisted trace (`Published2.IsTwistedTrace`) of the knot for
the spin structure of the immersion of the surface and for the representation of the fundamental
group that the spin group gives.

## Main definitions

* `Published2.Links.RogerYang.spinRepresentation`: the representation of a spin group.

## Main statements

* `Published2.Links.RogerYang.isTwistedTrace_iff`: the twisted trace of a knot is its value.
-/

noncomputable section

open Set Manifold FundamentalGroup UpperHalfPlane Teichmuller TopologicalSpace
open scoped Manifold ContDiff MatrixGroups Topology

namespace Published2.Links.RogerYang

open Skein.FrameSign Skein.RogerYang.Classical FrameSign

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The restriction of a parallelization to an open subset. -/
def restrict (τ : TangentBundle I M → Fin 3 → ℝ) (U : Opens M) : TangentBundle I U → Fin 3 → ℝ :=
  fun v => τ (tangentMap I I Subtype.val v)

variable {τ : TangentBundle I M → Fin 3 → ℝ} (U : Opens M)

omit [IsManifold I ∞ M] in
theorem restrict_apply (x : U) (v : TangentSpace I x) : restrict τ U ⟨x, v⟩ = τ ⟨x, (v : E)⟩ :=
  congrArg (fun A : E →L[ℝ] E => τ ⟨x, A v⟩) (mfderiv_opens_subtype_val (I := I) U x)

/-- The restriction of a parallelization to an open subset is a parallelization. -/
theorem isParallelization_restrict (hτ : IsParallelization I τ) :
    IsParallelization I (restrict τ U) where
  continuous := hτ.continuous.comp (contMDiff_subtype_val.continuous_tangentMap le_rfl)
  map_add x v w := by
    simp only [restrict_apply]
    exact hτ.map_add x.1 v w
  map_smul x c v := by
    simp only [restrict_apply]
    exact hτ.map_smul x.1 c v
  injective x v hv := hτ.injective x.1 v (by rwa [restrict_apply] at hv)

omit [IsManifold I ∞ M] in
/-- The sign of the frames along a band is the same in an open subset. -/
theorem bandLoop_restrict {b : ℝ × ℝ → U} (hb : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I b) :
    bandLoop I (restrict τ U) b = bandLoop I τ fun y => (b y : M) := by
  have h : ∀ q a, restrict τ U ⟨b q, mfderiv 𝓘(ℝ, ℝ × ℝ) I b q a⟩ =
      τ ⟨b q, mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun y => (b y : M)) q a⟩ := fun q a => by
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) I (Subtype.val ∘ b) q = _ :=
      mfderiv_comp q ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) (hb q)
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] E => τ ⟨b q, A a⟩) hc.symm
  have h' : bandFrame I (restrict τ U) b = bandFrame I τ fun y => (b y : M) :=
    funext fun q => congrArg₂ flagFrame (h q (1, 0)) (h q (0, 1))
  rw [bandLoop, bandLoop, h']

end Restrict

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- A spin group acts freely with quotient the punctured surface. -/
theorem isQuotientCoveringMap (h : IsSpinGroup ι j N p Γ) : IsQuotientCoveringMap p Γ where
  __ := h.isUniformization.2.1
  continuous_const_smul g := continuous_const_smul (g : SL(2, ℝ))
  apply_eq_iff_mem_orbit {z w} := by
    rw [eq_comm, h.isUniformization.2.2.2]
    exact ⟨fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩, fun ⟨g, e⟩ => ⟨g, g.2, e⟩⟩
  disjoint z := by
    obtain ⟨e, hz, he⟩ := h.isUniformization.2.2.1 z
    refine ⟨e.source, e.open_source.mem_nhds hz, fun g ⟨w, ⟨w', hw', hww'⟩, hw⟩ => ?_⟩
    have e1 : p w = p w' := ((h.isUniformization.2.2.2 w' w).2 ⟨g, g.2, hww'⟩).symm
    have e2 : w = w' := e.injOn hw hw' (by rw [← he]; exact e1)
    exact Subtype.ext (h.eq_of_smul_eq g.2 Γ.one_mem ((hww'.trans e2).trans (one_smul _ w').symm))

/-- The representation of the fundamental group of an open part of the thickened punctured surface
that a spin group gives: a loop of the surface goes to its element of the group. -/
def spinRepresentation (h : IsSpinGroup ι j N p Γ) {U : Opens (Sbar × ℝ)} (q : C(U, S)) {x : U}
    (e : p ⁻¹' {q x}) : FundamentalGroup U x →* SL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ)).comp
    (Γ.subtype.comp (((isQuotientCoveringMap h).deckEquiv e).toMonoidHom.comp
      (FundamentalGroup.map q x)))

/-- The trace of the representation of a spin group on a loop is the trace of the element of the
group that moves a lift of the loop. -/
theorem trace_spinRepresentation (h : IsSpinGroup ι j N p Γ) {U : Opens (Sbar × ℝ)} (q : C(U, S))
    {x : U} (e : p ⁻¹' {q x}) {γ : FundamentalGroup U x} {κ : C(Circle, U)}
    (hγ : RepresentsLoop γ κ) {l : C(ℝ, ℍ)}
    (hl : ∀ t : ℝ, p (l t) = q (κ (Circle.exp (2 * Real.pi * t)))) {M : SL(2, ℝ)} (hM : M ∈ Γ)
    (hMl : M • l 0 = l 1) :
    (spinRepresentation h q e γ : Matrix (Fin 2) (Fin 2) ℂ).trace = ((M 0 0 + M 1 1 : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := isConj_iff.1
    ((isQuotientCoveringMap h).isConj_deckEquiv e (hγ.map q) hl (a := ⟨M, hM⟩) hMl)
  set k := (isQuotientCoveringMap h).deckEquiv e (FundamentalGroup.map q x γ)
  have h1 : (c : SL(2, ℝ)) * k * (c : SL(2, ℝ))⁻¹ = M⁻¹ := congrArg Subtype.val hc
  have h2 : (k : SL(2, ℝ)) 0 0 + (k : SL(2, ℝ)) 1 1 = M 0 0 + M 1 1 := by
    have h3 := congrArg (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ).trace) h1
    simp only [Matrix.SpecialLinearGroup.coe_mul] at h3
    rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two_of] at h3
    rw [h3, add_comm]
  rw [Matrix.trace_fin_two, ← h2, Complex.ofReal_add]
  rfl

/-- **The classical value of a knot is its twisted trace.**  The twisted trace of a framed knot in
an open part of the thickened punctured surface, for the spin structure of the immersion of the
closed surface and the representation of a spin group, is the value of the knot in the proofs. -/
theorem isTwistedTrace_iff [IsManifold (𝓡 2) ∞ Sbar] (h : IsSpinGroup ι j N p Γ)
    (hι : Function.Injective ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    {U : Opens (Sbar × ℝ)} [ConnectedSpace U] {o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) U}
    (p₀ : OrientedFrameBundle o) (h3 : 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
    (q : C(U, S)) (hq : ∀ u, ι (q u) = u.1.1) {x : U} (e : p ⁻¹' {q x}) (b : ℝ × ℝ → U) (c : ℂ) :
    IsTwistedTrace (parallelSpin (isParallelization_restrict U hτ) h3 p₀)
        (spinRepresentation h q e) b c ↔
      Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b) ∧
        c = knotValue ι j N p Γ fun y => (b y : Sbar × ℝ) := by
  have hcov := (isQuotientCoveringMap h).isCoveringMap
  have key : ∀ (κ : C(Circle, U)) (γ : FundamentalGroup U x), MDifferentiable 𝓘(ℝ, ℝ × ℝ)
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) b → (∀ t : ℝ, κ (Circle.exp (2 * Real.pi * t)) = b (t, 0)) →
      RepresentsLoop γ κ → -((bandSign ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (restrict (thickenedParallelization (𝓡 2) j N) U) b : ℤ) : ℂ) *
          (spinRepresentation h q e γ : Matrix (Fin 2) (Fin 2) ℂ).trace =
            knotValue ι j N p Γ fun y => (b y : Sbar × ℝ) := fun κ γ hb hκ hγ => by
    let f : C(ℝ, S) := ⟨fun t => q (κ (Circle.exp (2 * Real.pi * t))), by fun_prop⟩
    obtain ⟨z, hz⟩ := h.isUniformization.2.1.surjective (f 0)
    obtain ⟨l, ⟨-, hl⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f 0 z hz
    replace hl : ∀ t : ℝ, p (l t) = q (κ (Circle.exp (2 * Real.pi * t))) := congrFun hl
    obtain ⟨M, hM, hMl⟩ := (h.isUniformization.2.2.2 (l 0) (l 1)).1 (by simp [hl])
    rw [trace_spinRepresentation h q e hγ hl hM hMl, knotValue_eq h hι (fun t => ?_) hM hMl,
      bandSign, bandLoop_restrict U hb]
    · push_cast
      ring
    · rw [hl, hq, hκ]
  constructor
  · rintro ⟨ε, κ, γ, hε, hκ, hγ, rfl⟩
    obtain ⟨hb, rfl⟩ := (isSpinSign_bandSign_iff _ h3 p₀ b ε).1 hε
    exact ⟨hb, key κ γ ((hb.1 0).mdifferentiable (by simp)) hκ hγ⟩
  · rintro ⟨hb, rfl⟩
    have hper : Function.Periodic (fun t : ℝ => b (t, 0)) 1 := fun t => hb.2.1 0 t 0
    let T := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let κ : C(Circle, U) := ⟨hper.lift ∘ T.symm,
      (continuous_quot_lift _ ((hb.1 0).continuous.comp (by fun_prop))).comp T.symm.continuous⟩
    have hκ : ∀ t : ℝ, κ (Circle.exp (2 * Real.pi * t)) = b (t, 0) := fun t => by
      have hT : T t = Circle.exp (2 * Real.pi * t) := by
        rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
      rw [← hT]
      exact congrArg hper.lift (T.symm_apply_apply t)
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners ((𝓡 2).prod 𝓘(ℝ, ℝ)) U
    have : PathConnectedSpace U := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨γ, hγ⟩ := exists_representsLoop x κ
    exact ⟨_, κ, γ, (isSpinSign_bandSign_iff _ h3 p₀ b _).2 ⟨hb, rfl⟩, hκ, hγ,
      (key κ γ ((hb.1 0).mdifferentiable (by simp)) hκ hγ).symm⟩

end Published2.Links.RogerYang

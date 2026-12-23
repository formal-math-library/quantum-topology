/-
Closed manifolds are inserted into the side of a context.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CrossGluingCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Laws
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MirrorContext

/-!
# Insertion into the side

A closed three-manifold is cut along a surface and glued crosswise to another one.  Functions that
are constant next to the cut extend by the constant over the other manifold.  Maps to the circle
keep their fibres, and a context in whose side the cut lies gives a context: the other manifold
becomes part of the side.

## Main results

* `FurtherProofs.InstantonKnot.IsCrossGluing.exists_homeomorph_fibre`
* `FurtherProofs.InstantonKnot.IsCrossGluing.complexity_eq`
* `FurtherProofs.InstantonKnot.IsConnectedFibre.insert`: maps to the circle.
* `FurtherProofs.PropertyP.IsContext.insert`: contexts.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs

variable {S Y N Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- Functions that look like others in coordinates have their derivatives and turn like them. -/
private theorem exists_rates {g : Z → N} {z : Z} (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z) :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V} {f' : Z → V},
        ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → f' =ᶠ[𝓝 z] f ∘ g → ∀ v,
          mfderiv (𝓡 3) 𝓘(ℝ, V) f' z v = mfderiv (𝓡 3) 𝓘(ℝ, V) f (g z) (D v)) ∧
      ∀ {f : N → ℂ} {f' : Z → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → f' =ᶠ[𝓝 z] f ∘ g → ∀ v,
        turnRate (fun _ => v) f' z = turnRate (fun _ => D v) f (g z) := by
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V} {f' : Z → V},
        ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → f' =ᶠ[𝓝 z] f ∘ g → ∀ v,
          mfderiv (𝓡 3) 𝓘(ℝ, V) f' z v = mfderiv (𝓡 3) 𝓘(ℝ, V) f (g z) (D v) :=
    ⟨hg.mfderivToContinuousLinearEquiv (by simp), fun hf he v => by
      rw [he.mfderiv_eq]
      exact DFunLike.congr_fun (mfderiv_comp z (hf.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp))) v⟩
  refine ⟨D, hD, fun {f f'} hf he v => ?_⟩
  have h1 : rateAlong (fun _ => v) (fun y => (f' y).im) z = _ :=
    hD (Complex.imCLM.contDiff.contMDiff.comp hf) (he.fun_comp Complex.im) v
  have h2 : rateAlong (fun _ => v) (fun y => (f' y).re) z = _ :=
    hD (Complex.reCLM.contDiff.contMDiff.comp hf) (he.fun_comp Complex.re) v
  rw [turnRate, h1, h2, he.self_of_nhds]
  rfl

variable [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ Z]
  {o₁ : Manifold.Orientation (𝓡 3) Y} {o₂ : Manifold.Orientation (𝓡 3) N}
  {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y} {u₂ : S × ℝ → N} {v₁ v₂ : S × ℝ → Z}
  {Ψ : Y ⊕ N ≃ Z}

namespace InstantonKnot

open PropertyP

variable {θ : N → ℂ} {ζ : ℂ}

/-- A map that is constant on the cut keeps its other fibres. -/
theorem IsCrossGluing.exists_homeomorph_fibre [CompactSpace N] [T2Space Z]
    (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) (hθ : Continuous θ) (hu : ∀ p, θ (u₂ (p, 0)) = ζ)
    {ξ : ℂ} (hξ : ζ ≠ ξ) :
    ∃ e : {y | θ y = ξ} ≃ₜ {z | (Sum.elim (fun _ => ζ) θ ∘ Ψ.symm) z = ξ},
      ∀ y, (e y : Z) = Ψ (.inr y) := by
  have h1 : CompactSpace {y | θ y = ξ} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hθ continuous_const).isCompact
  have h2 : Continuous fun y : {y | θ y = ξ} => Ψ (.inr y) := continuous_iff_continuousAt.2
    fun y => (X.isLocalDiffeomorphAt_inr y fun ⟨p, hp⟩ => hξ ((hu p).symm.trans
      ((congrArg θ hp).trans y.2))).contMDiffAt.continuousAt.comp continuousAt_subtype_val
  have h3 : range (fun y : {y | θ y = ξ} => Ψ (.inr y)) =
      {z | (Sum.elim (fun _ => ζ) θ ∘ Ψ.symm) z = ξ} := by
    ext z
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z <;> simp [hξ]
  exact ⟨(h2.isClosedEmbedding (Ψ.injective.comp (Sum.inr_injective.comp
    Subtype.val_injective))).isEmbedding.toHomeomorph.trans (.setCongr h3), fun _ => rfl⟩

/-- A map that is constant on the cut keeps its complexity. -/
theorem IsCrossGluing.complexity_eq [CompactSpace N] [T2Space Z]
    (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) (hθ : Continuous θ) (hu : ∀ p, θ (u₂ (p, 0)) = ζ)
    (hζ : ζ ≠ 1) : complexity (Sum.elim (fun _ => ζ) θ ∘ Ψ.symm) = complexity θ := by
  obtain ⟨e, -⟩ := X.exists_homeomorph_fibre hθ hu hζ
  exact congrArg Neg.neg (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e).symm

/-- A map with a connected fibre, constant next to the cut, gives one of the new manifold. -/
theorem IsConnectedFibre.insert [CompactSpace N] [T2Space Z] (hθ : IsConnectedFibre θ)
    (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) (hu : ∀ p, ∀ᶠ y in 𝓝 (u₂ (p, 0)), θ y = ζ)
    (hn : ‖ζ‖ = 1) (hζ : ζ ≠ 1) : IsConnectedFibre (Sum.elim (fun _ => ζ) θ ∘ Ψ.symm) := by
  have hk : ∀ p, ∀ᶠ x in 𝓝 (p, (0 : ℝ)), ζ = θ (u₂ x) := fun p =>
    ((X.isLocalDiffeomorph_right _).contMDiffAt.continuousAt.eventually (hu p)).mono
      fun _ h => h.symm
  obtain ⟨e, he⟩ := X.exists_homeomorph_fibre hθ.contMDiff.continuous
    (fun p => (hu p).self_of_nhds) hζ
  refine ⟨(X.isCircleMap (θ₁ := fun _ => ζ) ⟨contMDiff_const, fun _ => hn⟩ hθ.toIsCircleMap hk).1,
    fun z hz h0 => ?_, ?_, hθ.hasDualCurves.of_homeomorph e⟩
  · obtain ⟨g, -, h1⟩ | ⟨g, hg, h1⟩ := X.exists_isLocalDiffeomorphAt (f₁ := fun _ => ζ) hk z
    · exact hζ (h1.self_of_nhds.symm.trans hz)
    · obtain ⟨D, hD, -⟩ := exists_rates hg
      exact hθ.mfderiv_ne_zero (g z) (h1.self_of_nhds.symm.trans hz) (ContinuousLinearMap.ext
        (D.surjective.forall.2 fun v =>
          (hD hθ.contMDiff h1 v).symm.trans (DFunLike.congr_fun h0 v)))
  · rw [isConnected_iff_connectedSpace]
    have := isConnected_iff_connectedSpace.1 hθ.isConnected
    exact e.surjective.connectedSpace e.continuous

end InstantonKnot

namespace PropertyP

open InstantonKnot

variable {h : N → ℝ} {a b E : N → ℂ}

/-- **A manifold is inserted into the side of a context** that is constant next to the cut. -/
theorem IsContext.insert [CompactSpace N] [T2Space Z] [CompactSpace Z]
    (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) (H : IsContext h a b E)
    (hu : ∀ p, ∀ᶠ y in 𝓝 (u₂ (p, 0)), h y = 1 ∧ E y = -1) :
    IsContext (Sum.elim (fun _ => 1) h ∘ Ψ.symm) (Sum.elim (fun _ => 1) a ∘ Ψ.symm)
      (Sum.elim (fun _ => 1) b ∘ Ψ.symm) (Sum.elim (fun _ => -1) E ∘ Ψ.symm) := by
  obtain ⟨c, β, hc, hc1, hc2, hc3, hβ, hβi, hβr, hβd⟩ := H.exists_dual
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have hC := IsConnectedFibre.insert ⟨⟨H.toTurnsOutside.contMDiff, H.toTurnsOutside.norm_eq_one⟩,
    H.mfderiv_ne_zero, H.isConnected, H.hasDualCurves⟩ X (fun p => (hu p).mono fun _ h => h.2)
    (by simp) hne
  have h0 : ∀ p, 0 ≤ h (u₂ (p, 0)) := fun p => by
    rw [(hu p).self_of_nhds.1]
    exact zero_le_one
  have hu₂ : ∀ p, ContinuousAt u₂ (p, 0) := fun p =>
    (X.isLocalDiffeomorph_right _).contMDiffAt.continuousAt
  have hcirc : ∀ {f : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → (∀ x, ‖f x‖ = 1) →
      (∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, f y = 1) → IsCircleMap (Sum.elim (fun _ => 1) f ∘ Ψ.symm) :=
    fun k1 k2 k3 => (X.isCircleMap (θ₁ := fun _ => 1) ⟨contMDiff_const, fun _ => norm_one⟩ ⟨k1, k2⟩
      fun p => ((hu₂ p).eventually (k3 _ (h0 p))).mono fun _ h => h.symm).1
  have ha := hcirc H.contMDiff_left H.norm_left fun x hx =>
    (H.eventually_eq_one x hx).mono fun _ h => h.1
  have hb := hcirc H.contMDiff_right H.norm_right fun x hx =>
    (H.eventually_eq_one x hx).mono fun _ h => h.2
  have hc' := hcirc hc hc1 hc2
  have hk : ∀ p, ∀ᶠ x in 𝓝 (p, (0 : ℝ)), ((1 : ℝ), (1 : ℂ), (1 : ℂ), (1 : ℂ), (-1 : ℂ)) =
      (h (u₂ x), a (u₂ x), b (u₂ x), c (u₂ x), E (u₂ x)) := fun p => by
    filter_upwards [(hu₂ p).eventually (hu p), (hu₂ p).eventually (H.eventually_eq_one _ (h0 p)),
      (hu₂ p).eventually (hc2 _ (h0 p))] with x k1 k2 k3
    rw [k1.1, k1.2, k2.1, k2.2, k3]
  generalize hh' : Sum.elim (fun _ => 1) h ∘ Ψ.symm = h'
  generalize ha' : Sum.elim (fun _ => 1) a ∘ Ψ.symm = a' at ha ⊢
  generalize hb' : Sum.elim (fun _ => 1) b ∘ Ψ.symm = b' at hb ⊢
  generalize hc'' : Sum.elim (fun _ => 1) c ∘ Ψ.symm = c' at hc'
  generalize hE' : Sum.elim (fun _ => -1) E ∘ Ψ.symm = E' at hC ⊢
  have hloc : ∀ z, (∀ᶠ x in 𝓝 z, h' x = 1 ∧ a' x = 1 ∧ b' x = 1 ∧ c' x = 1 ∧ E' x = -1) ∨
      ∃ g : Z → N, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧ h' =ᶠ[𝓝 z] h ∘ g ∧
        a' =ᶠ[𝓝 z] a ∘ g ∧ b' =ᶠ[𝓝 z] b ∘ g ∧ c' =ᶠ[𝓝 z] c ∘ g ∧ E' =ᶠ[𝓝 z] E ∘ g := fun z => by
    have h1 : ∀ x, (Sum.elim (fun _ => ((1 : ℝ), (1 : ℂ), (1 : ℂ), (1 : ℂ), (-1 : ℂ)))
        (fun y => (h y, a y, b y, c y, E y)) ∘ Ψ.symm) x = (h' x, a' x, b' x, c' x, E' x) :=
      fun x => by
        rw [← hh', ← ha', ← hb', ← hc'', ← hE']
        simp only [comp_apply]
        rcases Ψ.symm x <;> rfl
    rcases X.exists_isLocalDiffeomorphAt (f₁ := fun _ => ((1 : ℝ), (1 : ℂ), (1 : ℂ), (1 : ℂ),
      (-1 : ℂ))) (f₂ := fun y => (h y, a y, b y, c y, E y)) hk z with ⟨g, -, h2⟩ | ⟨g, hg, h2⟩
    · exact .inl (h2.mono fun x hx => by simpa [Prod.ext_iff] using (h1 x).symm.trans hx)
    · have h3 : ∀ᶠ x in 𝓝 z, h' x = h (g x) ∧ a' x = a (g x) ∧ b' x = b (g x) ∧ c' x = c (g x) ∧
          E' x = E (g x) :=
        h2.mono fun x hx => by simpa [Prod.ext_iff] using (h1 x).symm.trans hx
      exact .inr ⟨g, hg, h3.mono fun _ hx => hx.1, h3.mono fun _ hx => hx.2.1,
        h3.mono fun _ hx => hx.2.2.1, h3.mono fun _ hx => hx.2.2.2.1,
        h3.mono fun _ hx => hx.2.2.2.2⟩
  have hinl : ∀ y, h' (Ψ (.inl y)) = 1 ∧ a' (Ψ (.inl y)) = 1 ∧ b' (Ψ (.inl y)) = 1 ∧
      c' (Ψ (.inl y)) = 1 ∧ E' (Ψ (.inl y)) = -1 :=
    fun y => by simp [← hh', ← ha', ← hb', ← hc'', ← hE']
  obtain ⟨φ, hφ⟩ : ∃ φ : N → Z, φ = fun y => Ψ (.inr y) := ⟨_, rfl⟩
  have hφh : ∀ y, h' (φ y) = h y := fun y => by simp [← hh', hφ]
  have hφa : ∀ y, a' (φ y) = a y := fun y => by simp [← ha', hφ]
  have hφb : ∀ y, b' (φ y) = b y := fun y => by simp [← hb', hφ]
  have hφc : ∀ y, c' (φ y) = c y := fun y => by simp [← hc'', hφ]
  have hφE : ∀ y, E' (φ y) = E y := fun y => by simp [← hE', hφ]
  have hφi : Injective φ := hφ ▸ Ψ.injective.comp Sum.inr_injective
  have hφc' : ∀ y, h y < 0 → ContinuousAt φ y := fun y hy => by
    rw [hφ]
    refine (X.isLocalDiffeomorphAt_inr y ?_).contMDiffAt.continuousAt
    rintro ⟨p, rfl⟩
    rw [(hu p).self_of_nhds.1] at hy
    exact hy.not_gt one_pos
  have himage : ∀ {T : Set Z}, (∀ y, Ψ (.inl y) ∉ T) → T = φ '' (φ ⁻¹' T) := fun {T} hT => by
    refine (image_preimage_eq_of_subset fun z hz => ?_).symm
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z
    · exact absurd hz (hT y)
    · exact ⟨y, by rw [hφ]⟩
  have hneg : ∀ {f : N → ℂ} {y : N}, (∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, f y = 1) → f y = -1 → h y < 0 :=
    fun {f y} hf hy => not_le.1 fun h1 => hne (hy.symm.trans (hf y h1).self_of_nhds)
  have h2 : {z | h' z < 0 ∧ E' z = -1} = φ '' {y | h y < 0 ∧ E y = -1} := by
    refine (himage fun y hy => ?_).trans ?_
    · have := hy.1
      rw [(hinl y).1] at this
      exact this.not_gt one_pos
    · simp only [preimage_ofPred_eq, hφE, hφh]
  have h3 : {z | E' z = 1 ∧ a' z = -1 ∧ b' z = -1} = φ '' {y | E y = 1 ∧ a y = -1 ∧ b y = -1} := by
    refine (himage fun y hy => hne ((hinl y).2.2.2.2.symm.trans hy.1)).trans ?_
    simp only [preimage_ofPred_eq, hφE, hφa, hφb]
  have h4 : {z | E' z = -1 ∧ c' z = -1} = φ '' {y | E y = -1 ∧ c y = -1} := by
    refine (himage fun y hy => hne (hy.2.symm.trans (hinl y).2.2.2.1)).trans ?_
    simp only [preimage_ofPred_eq, hφE, hφc]
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' := fun z => by
    obtain h5 | ⟨g, hg, k1, -⟩ := hloc z
    exacts [contMDiffAt_const.congr_of_eventuallyEq (h5.mono fun x hx => hx.1),
      (H.isCompactSide.contMDiff.contMDiffAt.comp z hg.contMDiffAt).congr_of_eventuallyEq k1]
  have hout : ∀ z, E' z = 1 ∨ h' z ≤ 0 ∨ a' z = -1 ∨ c' z = -1 →
      ∃ g : Z → N, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧ h' =ᶠ[𝓝 z] h ∘ g ∧
        a' =ᶠ[𝓝 z] a ∘ g ∧ b' =ᶠ[𝓝 z] b ∘ g ∧ c' =ᶠ[𝓝 z] c ∘ g ∧ E' =ᶠ[𝓝 z] E ∘ g :=
    fun z hz => (hloc z).resolve_left fun h5 => by
      obtain ⟨k1, k2, k3, k4, k5⟩ := h5.self_of_nhds
      rw [k1, k2, k4, k5] at hz
      norm_num at hz
  have him : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      {f : M → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (f y).im :=
    fun hf => Complex.imCLM.contDiff.contMDiff.comp hf
  have hE := H.toTurnsOutside.contMDiff
  exact {
    isCompactSide := ⟨hsm, fun z hz h0 => by
      obtain ⟨g, hg, k1, -⟩ := hout z (.inr (.inl hz.le))
      obtain ⟨D, hD, -⟩ := exists_rates hg
      exact H.isCompactSide.regular (g z) (k1.self_of_nhds.symm.trans hz) (ContinuousLinearMap.ext
        (D.surjective.forall.2 fun v => (hD H.isCompactSide.contMDiff k1 v).symm.trans
          (DFunLike.congr_fun h0 v))), (isClosed_le continuous_const hsm.continuous).isCompact⟩
    contMDiff_left := ha.contMDiff
    contMDiff_right := hb.contMDiff
    contMDiff := hC.contMDiff
    norm_left := ha.norm_eq_one
    norm_right := hb.norm_eq_one
    norm_eq_one := hC.norm_eq_one
    re_neg := fun z hz => by
      obtain h5 | ⟨g, -, k1, -, -, -, k5⟩ := hloc z
      · rw [h5.self_of_nhds.2.2.2.2]
        norm_num
      · rw [k5.self_of_nhds]
        exact H.re_neg (g z) (hz.trans_eq k1.self_of_nhds)
    exists_turn := fun z hz => by
      obtain ⟨g, hg, k1, -, -, -, k5⟩ := hout z (.inr (.inl hz))
      obtain ⟨D, hD, hD'⟩ := exists_rates hg
      obtain ⟨v, hv, hvh⟩ := H.exists_turn (g z) (k1.self_of_nhds.symm.trans_le hz)
      obtain ⟨w, rfl⟩ := D.surjective v
      exact ⟨w, by rwa [hD' hE k5], fun h0 => (hD H.isCompactSide.contMDiff k1 w).trans
        ((hvh (k1.self_of_nhds.symm.trans h0)).trans (congrArg _ k5.self_of_nhds.symm))⟩
    mfderiv_ne_zero := hC.mfderiv_ne_zero
    isConnected := hC.isConnected
    hasDualCurves := hC.hasDualCurves
    surjective_mfderiv := fun z hz hza hzb => by
      obtain ⟨g, hg, -, k2, k3, -, k5⟩ := hout z (.inl hz)
      obtain ⟨D, hD, -⟩ := exists_rates hg
      have k6 := H.surjective_mfderiv (g z) (k5.self_of_nhds.symm.trans hz)
        (k2.self_of_nhds.symm.trans hza) (k3.self_of_nhds.symm.trans hzb)
      have k7 := hD (f' := fun y => ((a' y).im, (b' y).im, (E' y).im))
        ((him H.contMDiff_left).prodMk_space ((him H.contMDiff_right).prodMk_space (him hE)))
        (by filter_upwards [k2, k3, k5] with x l1 l2 l3; simp only [l1, l2, l3, comp_apply])
      exact fun y => (k6.comp D.surjective y).imp fun v hv => (k7 v).trans hv
    odd_ncard := by
      rw [h3, ncard_image_of_injective _ hφi]
      exact H.odd_ncard
    isPreconnected_level := h2 ▸ H.isPreconnected_level.image φ fun y hy =>
      (hφc' y hy.1).continuousWithinAt
    eventually_eq_one := fun z hz => by
      obtain h5 | ⟨g, hg, k1, k2, k3, -⟩ := hloc z
      · exact h5.mono fun x hx => ⟨hx.2.1, hx.2.2.1⟩
      · filter_upwards [k2, k3, hg.contMDiffAt.continuousAt.eventually (H.eventually_eq_one (g z)
          (hz.trans_eq k1.self_of_nhds))] with x l1 l2 l3 using ⟨l1.trans l3.1, l2.trans l3.2⟩
    surjective_turn := fun z hza hzb p => by
      obtain ⟨g, hg, -, k2, k3, -, k5⟩ := hout z (.inr (.inr (.inl hza)))
      obtain ⟨D, hD, hD'⟩ := exists_rates hg
      obtain ⟨w, hw⟩ := H.surjective_turn (g z) (k2.self_of_nhds.symm.trans hza)
        (k3.self_of_nhds.symm.trans hzb) p
      obtain ⟨v, rfl⟩ := D.surjective w
      obtain ⟨hw1, hw2⟩ := Prod.ext_iff.1 hw
      obtain ⟨hw2, hw3⟩ := Prod.ext_iff.1 hw2
      exact ⟨v, Prod.ext ((hD (him H.contMDiff_left) (k2.fun_comp Complex.im) v).trans hw1)
        (Prod.ext ((hD (him H.contMDiff_right) (k3.fun_comp Complex.im) v).trans hw2)
          ((hD' hE k5 v).trans hw3))⟩
    exists_dual := ⟨c', φ ∘ β, hc'.contMDiff, hc'.norm_eq_one, fun z hz => by
        obtain h5 | ⟨g, hg, k1, -, -, k4, -⟩ := hloc z
        · exact h5.mono fun x hx => hx.2.2.2.1
        · filter_upwards [k4, hg.contMDiffAt.continuousAt.eventually (hc2 (g z)
            (hz.trans_eq k1.self_of_nhds))] with x l1 l2 using l1.trans l2, fun z hz hzc => by
        obtain ⟨g, hg, -, -, -, k4, k5⟩ := hout z (.inr (.inr (.inr hzc)))
        obtain ⟨D, hD, -⟩ := exists_rates hg
        have k6 := hc3 (g z) (k5.self_of_nhds.symm.trans hz) (k4.self_of_nhds.symm.trans hzc)
        have k7 := hD (f' := fun y => ((E' y).im, (c' y).im)) ((him hE).prodMk_space (him hc))
          (by filter_upwards [k4, k5] with x l1 l2; simp only [l1, l2, comp_apply])
        exact fun y => (k6.comp D.surjective y).imp fun v hv => (k7 v).trans hv,
      ⟨continuous_iff_continuousAt.2 fun t => (hφc' _ (hneg hc2 (hβ.mem t).2)).comp
        hβ.continuous.continuousAt, fun t => congrArg φ (hβ.periodic t),
        fun t => h4 ▸ mem_image_of_mem φ (hβ.mem t)⟩, hφi.comp_injOn hβi, by
        rw [h4, range_comp, hβr], by
        obtain ⟨θ, hθ, hθ1, hθ2⟩ := hβd
        exact ⟨θ, hθ, hθ1, fun t => (hφb _).trans (hθ2 t)⟩⟩ }

end PropertyP

end FurtherProofs

end

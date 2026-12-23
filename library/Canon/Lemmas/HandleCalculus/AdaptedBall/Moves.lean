/-
Diffeomorphisms which keep the pieces of a trisection and match two charts at surface points.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Blocks
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Matching trisection charts

Let three subsets `T c` of a 4-manifold have a trisection chart at every point of their common
part, and let the common part be connected.  Then any two trisection charts which preserve the
orientation agree on a ball of any given radius after a diffeomorphism isotopic to the identity
which carries every `T c` to itself.

## Main results

* `HandleCalculus.IsPieceMove`: the diffeomorphisms.
* `HandleCalculus.IsTrisectionChart.exists_isPieceMove`: implanting a block family in a chart.
* `HandleCalculus.exists_isPieceMove_apply_eq`: homogeneity of the surface.
* `HandleCalculus.exists_isPieceMove_eqOn`: matching two charts on a ball.
-/

open Set Function Metric Filter Manifold Module Topology
open scoped Topology ContDiff Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
is an open condition on the parameter `t`. -/
private theorem Orientation.PreservesAt.eventually_parameter [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (h : o.PreservesAt o' (f t₀) x₀) : ∀ᶠ t in 𝓝 t₀, o.PreservesAt o' (f t) x₀ := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 : ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E') (o.toFun x₀)
      (o'.toFun (f t₀ x₀)) (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
    (by rw [_root_.Orientation.map_refl]; rfl) hB'o ht3 hDx

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_parameter [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  refine ((isPreconnected_univ (α := ℝ)).induction₂
    (fun a b => o.PreservesAt o' (f a) x₀ ↔ o.PreservesAt o' (f b) x₀)
    (fun s _ => ?_) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (Set.mem_univ t₀) (Set.mem_univ t)).1 h₀
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  rcases Manifold.Orientation.preservesAt_or_neg o o' (f := f s) (x := x₀) (hbij s) with h | h
  · filter_upwards [Orientation.PreservesAt.eventually_parameter (hf s) h] with r hr
    exact iff_of_true h hr
  · filter_upwards [Orientation.PreservesAt.eventually_parameter (hf s) h] with r hr
    exact iff_of_false (fun h' => h'.not_neg h) (fun h' => h'.not_neg hr)

end Manifold

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {T : Fin 3 → Set M}

/-- A diffeomorphism isotopic to the identity which keeps every piece and every orientation. -/
structure IsPieceMove (T : Fin 3 → Set M) (F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) : Prop where
  /-- Every piece is kept, with its complement. -/
  mem_iff : ∀ c x, F x ∈ T c ↔ x ∈ T c
  /-- Every orientation is preserved. -/
  preserves : ∀ o : Manifold.Orientation (𝓡 4) M, o.Preserves o F
  /-- The diffeomorphism is isotopic to the identity. -/
  isotopic : IsSmoothlyIsotopicRefl F

namespace IsPieceMove

variable {F G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M}

section

omit [T2Space M]

/-- The identity. -/
theorem refl (T : Fin 3 → Set M) : IsPieceMove T (Diffeomorph.refl (𝓡 4) M ∞) :=
  ⟨fun _ _ => Iff.rfl, fun o => Manifold.Orientation.preserves_diffeomorph_refl o,
    IsSmoothlyIsotopicRefl.refl⟩

/-- Inverses. -/
theorem symm (h : IsPieceMove T F) : IsPieceMove T F.symm :=
  ⟨fun c x => by rw [← h.mem_iff c, F.apply_symm_apply],
    fun o => (h.preserves o).of_inverse F.apply_symm_apply (F.contMDiff.mdifferentiable (by simp))
      (F.symm.contMDiff.mdifferentiable (by simp)),
    h.isotopic.symm⟩

/-- Composites. -/
theorem trans (h : IsPieceMove T F) (h' : IsPieceMove T G) : IsPieceMove T (F.trans G) :=
  ⟨fun c x => (h'.mem_iff c (F x)).trans (h.mem_iff c x),
    fun o => (h'.preserves o).comp (h.preserves o) (G.contMDiff.mdifferentiable (by simp))
      (F.contMDiff.mdifferentiable (by simp)),
    h.isotopic.trans h'.isotopic⟩

theorem image_eq (h : IsPieceMove T F) (c : Fin 3) : F '' T c = T c := by
  ext x
  refine ⟨fun ⟨y, hy, e⟩ => e ▸ (h.mem_iff c y).2 hy, fun hx => ⟨F.symm x, ?_, F.apply_symm_apply x⟩⟩
  rw [← h.mem_iff c, F.apply_symm_apply]
  exact hx

end

end IsPieceMove

namespace IsTrisectionChart

variable {φ : EuclideanSpace ℝ (Fin 4) → M}

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
theorem mem_iff (hφ : IsTrisectionChart T φ) (c : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    φ x ∈ T c ↔ x ∈ sectorBlock c := by
  rw [← hφ.2.2 c, mem_preimage]

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
theorem injective (hφ : IsTrisectionChart T φ) : Injective φ := hφ.1.injective

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The centre of a chart is on the surface. -/
theorem mem_iInter (hφ : IsTrisectionChart T φ) : φ 0 ∈ ⋂ c, T c :=
  Set.mem_iInter.2 fun c => (hφ.mem_iff c 0).2 (zero_mem_sectorBlock c)

omit [T2Space M] in
/-- A chart carried by a piece move is a chart. -/
theorem comp_isPieceMove (hφ : IsTrisectionChart T φ) {F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M}
    (hF : IsPieceMove T F) : IsTrisectionChart T (F ∘ φ) :=
  ⟨F.toHomeomorph.isOpenEmbedding.comp hφ.1,
    fun x => IsLocalDiffeomorphAt.comp _ _ (hφ.2.1 x) (F.isLocalDiffeomorph _),
    fun c => by ext x; exact (hF.mem_iff c (φ x)).trans (hφ.mem_iff c x)⟩

/-- **Implanting.**  A block family acts on the manifold through a chart, by a piece move. -/
theorem exists_isPieceMove (hφ : IsTrisectionChart T φ) {O : Set (EuclideanSpace ℝ (Fin 4))}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hΘ : IsBlockFamily O Θ) :
    ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsPieceMove T F ∧ (∀ z, F (φ z) = φ (Θ 1 z)) ∧
      ∀ x ∉ φ '' O, F x = x := by
  obtain ⟨⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hid⟩, hk⟩ := hΘ
  have hcm : ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ (uncurry Ψ) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => Ψ p.1 p.2 :=
    fun Ψ hΨ => hΨ.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞout⟩ := exists_diffeomorph_family_implant (I := 𝓡 4) (J := 𝓡 4)
    hφ.injective hφ.2.1 hC (hcm Θ h1) (hcm Θ' h3) (fun t x => (h4 t x).2) (fun t x => (h4 t x).1)
    h2 hid
  have hmem : ∀ t c x, Ξ t x ∈ T c ↔ x ∈ T c := fun t c x => by
    by_cases hx : x ∈ φ '' C
    · obtain ⟨z, -, rfl⟩ := hx
      rw [hΞq, hφ.mem_iff, hφ.mem_iff, hk]
    · rw [hΞout t x hx]
  refine ⟨Ξ 1, ⟨hmem 1, fun o x => ?_, IsSmoothlyIsotopicRefl.of_family hΞ hΞ0 fun _ => rfl⟩,
    hΞq 1, fun x hx => hΞout 1 x fun h => hx (image_mono hCO h)⟩
  refine Manifold.Orientation.PreservesAt.of_parameter (f := fun s => Ξ s) (t₀ := 0)
    (fun s => (hΞ.of_le (by simp)).contMDiffAt)
    (fun s => (((Ξ s).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective)
    ?_ 1
  exact (o.preservesAt_id x).congr_of_eventuallyEq (Eventually.of_forall fun y => (hΞ0 y).symm)

/-- The point of the chart on the surface with coordinates `v` is reached from the centre by a
piece move, when `v` is small. -/
theorem eventually_exists_isPieceMove (hφ : IsTrisectionChart T φ) :
    ∀ᶠ y in 𝓝[⋂ c, T c] φ 0, ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsPieceMove T F ∧ F (φ 0) = y := by
  obtain ⟨δ, hδ, hmove⟩ := exists_blockFamily_translate
  have hN : φ '' {z | ‖(splitPlane z).1‖ ≤ δ} ∈ 𝓝 (φ 0) := by
    refine hφ.1.isOpenMap.image_mem_nhds ?_
    have hc : Continuous fun z => ‖(splitPlane z).1‖ := by fun_prop
    exact hc.continuousAt.eventually (eventually_le_nhds (by simpa using hδ))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with y hy hys
  obtain ⟨z, hz, rfl⟩ := hy
  have hz2 : (splitPlane z).2 = 0 := forall_mem_sectorBlock_iff.1 fun c =>
    (hφ.mem_iff c z).1 (Set.mem_iInter.1 hys c)
  obtain ⟨Θ, hΘ, he⟩ := hmove _ hz
  obtain ⟨F, hF, hFq, -⟩ := hφ.exists_isPieceMove hΘ
  refine ⟨F, hF, ?_⟩
  rw [hFq, he, ← hz2, Prod.mk.eta, splitPlane.symm_apply_apply]

end IsTrisectionChart

/-- **Homogeneity of the surface.** -/
theorem exists_isPieceMove_apply_eq
    (hchart : ∀ x ∈ ⋂ c, T c, ∃ φ, IsTrisectionChart T φ ∧ φ 0 = x)
    (hconn : IsPreconnected (⋂ c, T c)) {a b : M} (ha : a ∈ ⋂ c, T c) (hb : b ∈ ⋂ c, T c) :
    ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsPieceMove T F ∧ F a = b := by
  refine hconn.induction₂' (fun x y => ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsPieceMove T F ∧ F x = y)
    (fun x hx => ?_) ?_ ha hb
  · obtain ⟨φ, hφ, rfl⟩ := hchart x hx
    filter_upwards [hφ.eventually_exists_isPieceMove] with y hy
    obtain ⟨F, hF, e⟩ := hy
    exact ⟨⟨F, hF, e⟩, F.symm, hF.symm, by rw [← e, F.symm_apply_apply]⟩
  · rintro x y z - - - ⟨F, hF, eF⟩ ⟨G, hG, eG⟩
    exact ⟨F.trans G, hF.trans hG, (congrArg G eF).trans eG⟩

/-- Two charts with one centre which preserve the orientation are matched on a ball by a move. -/
theorem exists_isPieceMove_eqOn_of_eq {o : Manifold.Orientation (𝓡 4) M}
    {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {φ φ' : EuclideanSpace ℝ (Fin 4) → M} (hφ : IsTrisectionChart T φ)
    (hφ' : IsTrisectionChart T φ') (ho : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ)
    (ho' : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ') (h0 : φ 0 = φ' 0) (a : ℝ) :
    ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsPieceMove T F ∧ EqOn (F ∘ φ) φ' (closedBall 0 a) := by
  let W : Set (EuclideanSpace ℝ (Fin 4)) := φ' ⁻¹' range φ
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun z => invFunOn φ univ (φ' z)
  have hW : IsOpen W := hφ.1.isOpen_range.preimage hφ'.1.continuous
  have hW0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ W := ⟨0, h0⟩
  have hφf : ∀ z ∈ W, φ (f z) = φ' z := fun z hz =>
    invFunOn_eq (let ⟨w, hw⟩ := hz; ⟨w, mem_univ w, hw⟩)
  have hsmooth : ContDiffOn ℝ ∞ f W := by
    intro z hz
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invFunOn φ univ) (φ' z) := by
      rw [← hφf z hz]
      exact (isLocalDiffeomorphAt_invFunOn isOpen_univ hφ.injective.injOn (mem_univ _)
        (hφ.2.1 _)).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 (h1.comp z (hφ'.2.1 z).contMDiffAt)).contDiffWithinAt
  have hf0 : f 0 = 0 := hφ.injective (by rw [hφf 0 hW0, h0])
  have hd : ContDiffAt ℝ ∞ f 0 := hsmooth.contDiffAt (hW.mem_nhds hW0)
  have heq : φ ∘ f =ᶠ[𝓝 0] φ' := eventually_of_mem (hW.mem_nhds hW0) hφf
  have hdet : 0 < (fderiv ℝ f 0).det := by
    refine det_pos_of_preservesAt_ofModel (oE := oE) ?_
    have h1 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f 0 := by
      have h2 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (invFunOn φ univ) (φ' 0) := by
        rw [← h0]
        exact isLocalDiffeomorphAt_invFunOn isOpen_univ hφ.injective.injOn (mem_univ _) (hφ.2.1 _)
      exact IsLocalDiffeomorphAt.comp _ _ (hφ'.2.1 0) h2
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel (𝓡 4) oE)
        (Manifold.Orientation.ofModel (𝓡 4) oE) (f := f) (x := 0)
        ((h1.mfderivToContinuousLinearEquiv (by simp)).bijective) with h | h
    · exact h
    · exfalso
      have h2 : (Manifold.Orientation.ofModel (𝓡 4) oE).PreservesAt (-o) φ' 0 := by
        refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ heq
        have hneg : (-Manifold.Orientation.ofModel (𝓡 4) oE).PreservesAt (-o) φ (f 0) :=
          Manifold.Orientation.preservesAt_neg_neg_iff.2 (ho (f 0))
        exact hneg.comp h ((hφ.2.1 _).contMDiffAt.mdifferentiableAt (by simp))
          (h1.contMDiffAt.mdifferentiableAt (by simp))
      exact (ho' 0).not_neg h2
  obtain ⟨Θ, hΘ, e⟩ := exists_blockFamily_germ hW hW0 hsmooth hf0
    (fun z hz c => by rw [← hφ.mem_iff, hφf z hz, hφ'.mem_iff]) hdet
  obtain ⟨G, hG, hGq, -⟩ := hφ.exists_isPieceMove hΘ
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (e.and (hW.mem_nhds hW0 : ∀ᶠ z in 𝓝 0, z ∈ W))
  obtain ⟨ε, hε, hεa⟩ : ∃ ε > 0, ε * a < ρ := by
    refine ⟨ρ / (2 * (|a| + 1)), by positivity, ?_⟩
    calc ρ / (2 * (|a| + 1)) * a ≤ ρ / (2 * (|a| + 1)) * (|a| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self a]) (by positivity)
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  obtain ⟨S, hS, hSe⟩ := exists_blockFamily_smul a hε
  obtain ⟨A, hA, hAq, -⟩ := hφ.exists_isPieceMove hS
  obtain ⟨B, hB, hBq, -⟩ := hφ'.exists_isPieceMove hS
  refine ⟨(A.trans G).trans B.symm, (hA.trans hG).trans hB.symm, fun z hz => ?_⟩
  have hmem : ε • z ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hε.le).trans_lt hεa
  show B.symm (G (A (φ z))) = φ' z
  rw [hAq, hSe z hz, hGq, (hball _ hmem).1, hφf _ (hball _ hmem).2, ← hSe z hz, ← hBq,
    B.symm_apply_apply]

/-- **Matching charts.**  Two orientation-preserving charts at any points of the connected surface
are matched on a ball of any radius by a piece move. -/
theorem exists_isPieceMove_eqOn (hchart : ∀ x ∈ ⋂ c, T c, ∃ φ, IsTrisectionChart T φ ∧ φ 0 = x)
    (hconn : IsPreconnected (⋂ c, T c)) {o : Manifold.Orientation (𝓡 4) M}
    {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {φ φ' : EuclideanSpace ℝ (Fin 4) → M} (hφ : IsTrisectionChart T φ)
    (hφ' : IsTrisectionChart T φ') (ho : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ)
    (ho' : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ') (a : ℝ) :
    ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsPieceMove T F ∧ EqOn (F ∘ φ) φ' (closedBall 0 a) := by
  obtain ⟨F, hF, hF0⟩ := exists_isPieceMove_apply_eq hchart hconn hφ.mem_iInter hφ'.mem_iInter
  obtain ⟨G, hG, hGe⟩ := exists_isPieceMove_eqOn_of_eq (hφ.comp_isPieceMove hF) hφ'
    ((hF.preserves o).comp ho (F.contMDiff.mdifferentiable (by simp))
      (hφ.2.1.contMDiff.mdifferentiable (by simp))) ho' hF0 a
  exact ⟨F.trans G, hF.trans hG, hGe⟩

end HandleCalculus

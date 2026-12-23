/-
The 0-traces of a knot and the 2-handlebodies of a framed link up to homeomorphisms.
-/
import Canon.Lemmas.Kirby.KnotTraceData
import Canon.Lemmas.Kirby.TwoHandlebodyTransfer
import Canon.Lemmas.Lasagna.TwoHandle.SameTube

/-!
# 0-traces and 2-handlebodies up to homeomorphisms that are smooth off the corners

The relations `Kirby.IsZeroTrace` and `Kirby.IsTwoHandlebody` ask of the corners of the handles
only that they are rounded continuously.  Let one manifold be given in which the handles are
attached along a framed link, for example with the corners rounded smoothly.  The other manifolds
with the relation to this link are the smooth oriented manifolds that are homeomorphic to it by a
map which is an orientation preserving local diffeomorphism off the tori where the corners are.

## Main results

* `Kirby.isTwoHandlebody_iff_homeomorph`: this for the handlebodies of a framed link.
* `Kirby.isZeroTrace_iff_homeomorph`: this for the 0-traces of a knot.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

/-- A local diffeomorphism up to the boundary of a region stays one after a local
diffeomorphism. -/
theorem IsLocalDiffeomorphWithinAt.comp_isLocalDiffeomorphAt {V E E' H H' W W' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace W]
    [ChartedSpace H W] [TopologicalSpace W'] [ChartedSpace H' W'] {g : V → W} {s : Set V} {p : V}
    {Ψ : W → W'} (h : IsLocalDiffeomorphWithinAt I g s p)
    (hΨ : IsLocalDiffeomorphAt I I' ∞ Ψ (g p)) : IsLocalDiffeomorphWithinAt I' (Ψ ∘ g) s p := by
  obtain ⟨hsm, A, hA, hb⟩ := h
  refine ⟨hΨ.contMDiffAt.comp_contMDiffWithinAt p hsm, _,
    (hΨ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt p hA, ?_⟩
  exact (hΨ.mfderivToContinuousLinearEquiv (by simp)).bijective.comp hb

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {o : Manifold.Orientation (𝓡∂ 4) X}
  {g : EuclideanSpace ℝ (Fin 4) → X}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o' : Manifold.Orientation (𝓡∂ 4) W}

section Links

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {φ : Trace (attachingMap T) ≃ₜ X} {η : Fin n → ℂ × ℂ → X}

/-- The maps of a 2-handlebody are carried along a homeomorphism that is an orientation
preserving local diffeomorphism off the corners. -/
theorem IsTwoHandlebodyData.comp_homeomorph (h : IsTwoHandlebodyData o T φ g η) (Ψ : X ≃ₜ W)
    (hΨ : ∀ x ∉ g '' ⋃ j, Subtype.val '' T.boundaryTorus j,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x ∧ o.PreservesAt o' Ψ x) :
    IsTwoHandlebodyData o' T (φ.trans Ψ) (Ψ ∘ g) fun i => Ψ ∘ η i := by
  have hm : Lasagna.IsHandleMaps o T g η := ⟨φ, h⟩
  obtain ⟨hg, hη, hgd, hηd, ho⟩ := h
  set C : Set (EuclideanSpace ℝ (Fin 4)) := ⋃ j, Subtype.val '' T.boundaryTorus j with hC
  have h1 : ∀ p ∈ C, ‖p‖ = 1 := fun p hp => Lasagna.IsHandleMaps.norm_of_mem_tori hp
  have hgC : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ C, g p ∉ g '' C := by
    rintro p hp ⟨p', hp', e⟩
    exact hp.2 (hm.injOn_ball (mem_closedBall_zero_iff.2 (h1 p' hp').le) hp.1 e ▸ hp')
  refine ⟨fun p => congrArg Ψ (hg p), fun i q => congrArg Ψ (hη i q), fun p hp =>
    (hgd p hp).comp_isLocalDiffeomorphAt (hΨ _ (hgC p hp)).1, fun i q hq =>
    (hηd i q hq).comp_isLocalDiffeomorphAt (hΨ _ ?_).1, fun p hp => ?_⟩
  · rintro ⟨p, hp, e⟩
    obtain ⟨hq1, rfl⟩ := (hm.ball_eq_handle_iff (h1 p hp).le hq.1).1 e
    exact Lasagna.IsHandleMaps.tube_notMem_tori (T := T) i _
      ((mem_closedBall_zero_iff.1 hq.1.2).lt_of_ne fun h2 =>
        hq.2 ⟨mem_sphere_zero_iff_norm.2 hq1, mem_sphere_zero_iff_norm.2 h2⟩) hp
  · have hpC : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ C :=
      ⟨ball_subset_closedBall hp, fun hpC => (mem_ball_zero_iff.1 hp).ne (h1 p hpC)⟩
    obtain ⟨hl, hor⟩ := hΨ _ (hgC p hpC)
    exact hor.comp (ho p hp) (hl.contMDiffAt.mdifferentiableAt (by simp))
      (((hgd p hpC).1.contMDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hp)
        ball_subset_closedBall)).mdifferentiableAt (by simp))

/-- **Two 2-handlebodies of a framed link** are homeomorphic by a map that is an orientation
preserving local diffeomorphism off the tori where the corners are rounded. -/
theorem IsTwoHandlebodyData.exists_homeomorph (h : IsTwoHandlebodyData o T φ g η)
    {T' : Knot.Tube L} {φ' : Trace (attachingMap T') ≃ₜ W} {g' : EuclideanSpace ℝ (Fin 4) → W}
    {η' : Fin n → ℂ × ℂ → W} (h' : IsTwoHandlebodyData o' T' φ' g' η')
    (hlk : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 =
      (T'.corePair i).sphereLinkingNumber 0 1) :
    ∃ Ψ : X ≃ₜ W, ∀ x ∉ g '' ⋃ j, Subtype.val '' T.boundaryTorus j,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x ∧ o.PreservesAt o' Ψ x := by
  obtain ⟨φ₁, g₁, η₁, h₁⟩ := h'.exists_of_isotopicB T (Equiv.refl _) (fun _ => false)
    (Knot.Link.IsotopicB.refl L) hlk
  obtain ⟨Ψ, -, hΨ⟩ := Lasagna.IsHandleMaps.exists_homeomorph ⟨φ, h⟩ ⟨φ₁, h₁⟩
  exact ⟨Ψ, hΨ⟩

end Links

/-- **The 2-handlebodies of a framed link.**  Let `X` be the ball with 2-handles attached along the
framed link `L`, by maps `g` and `η i` of the ball and of the handles.  A smooth oriented manifold
is a 2-handlebody of `L` exactly if it is homeomorphic to `X` by a map that is an orientation
preserving local diffeomorphism off the tori where the corners are rounded. -/
theorem isTwoHandlebody_iff_homeomorph
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L.toLink} (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    {φ : Trace (attachingMap T) ≃ₜ X} {η : Fin n → ℂ × ℂ → X}
    (h : IsTwoHandlebodyData o T φ g η) :
    IsTwoHandlebody L W o' ↔ ∃ Ψ : X ≃ₜ W, ∀ x ∉ g '' ⋃ j, Subtype.val '' T.boundaryTorus j,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x ∧ o.PreservesAt o' Ψ x := by
  constructor
  · rintro ⟨-, T', hT', φ', g', η', h'⟩
    exact h.exists_homeomorph h' fun i => (hT i).trans (hT' i).symm
  · rintro ⟨Ψ, hΨ⟩
    exact ⟨inferInstance, T, hT, _, _, _, h.comp_homeomorph Ψ hΨ⟩

/-- **The 0-traces of a knot.**  Let `X` be the ball with a 2-handle attached along the tube `T` of
the knot `K`, whose parallels do not link `K`, by maps `g` and `η` of the ball and of the handle.  A
smooth oriented manifold is a 0-trace of `K` exactly if it is homeomorphic to `X` by a map that is
an orientation preserving local diffeomorphism off the torus where the corner is rounded. -/
theorem isZeroTrace_iff_homeomorph
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = 0) {φ : Trace (attachingMap T) ≃ₜ X}
    {η : ℂ × ℂ → X} (h : IsZeroTraceData o T φ g η) :
    IsZeroTrace K W o' ↔ ∃ Ψ : X ≃ₜ W, ∀ x ∉ g '' (Subtype.val '' T.boundaryTorus 0),
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x ∧ o.PreservesAt o' Ψ x := by
  have hU : (⋃ i, Subtype.val '' T.boundaryTorus i : Set (EuclideanSpace ℝ (Fin 4))) =
      Subtype.val '' T.boundaryTorus 0 := by
    ext x
    simp [Fin.exists_fin_one]
  have h₀ := (isTwoHandlebodyData_fin_one T φ g fun _ => η).2 h
  constructor
  · rintro ⟨-, T', hT', φ', g', η', h'⟩
    obtain ⟨Ψ, hΨ⟩ := h₀.exists_homeomorph ((isTwoHandlebodyData_fin_one T' φ' g' fun _ => η').2 h')
      (Fin.forall_fin_one.2 (hT.trans hT'.symm))
    exact ⟨Ψ, hU ▸ hΨ⟩
  · rintro ⟨Ψ, hΨ⟩
    exact ⟨inferInstance, T, hT, _, _, _,
      (isTwoHandlebodyData_fin_one T _ _ fun _ => Ψ ∘ η).1 (h₀.comp_homeomorph Ψ (hU ▸ hΨ))⟩

end Kirby

end

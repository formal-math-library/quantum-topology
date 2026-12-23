/-
One orbifold of a link with instanton homology is enough.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.WebHomology.BifoldMetric
import Canon.Lemmas.FurtherProofs.WebHomology.ConeBifold
import Canon.Lemmas.FurtherProofs.WebHomology.HopfMap
import Canon.Lemmas.FurtherProofs.WebHomology.LinkIsotopy
import Canon.Lemmas.FurtherProofs.WebHomology.Marked

/-!
# One orbifold of a link is enough

A link is visible if each of its orbifolds has a bundle with instanton homology.  Two orbifolds of a
link differ by a diffeomorphism which is isotopic to the identity.  So the bundle over one of them
is carried to the other ones.

## Main results

* `FurtherProofs.WebHomology.IsVisibleAt.of_isBifold`: links with homology for one orbifold.
-/

open scoped Manifold ContDiff Quaternion
open Set
open TopologicalSpace (Opens)

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (hopfLink)

section Carried

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace Space N] [hX : OrbifoldSpace (𝓡 3) N]
  [TopologicalSpace N'] [ChartedSpace Space N'] [OrbifoldSpace (𝓡 3) N']
  {g : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N'} {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}
  {T' : MetricFrame (𝓡 3) N' 3} {F' : QuaternionBundle T'}

/-- Diffeomorphisms which carry local equations to local equations lift to the double covers. -/
private theorem exists_isLift [IsManifold (𝓡 3) ∞ N'] {K : Set N} {K' : Set N'}
    (h : IsBifold K ∅) (h' : IsBifold K' ∅) {C : ConeStructure (𝓡 3) N}
    {C' : ConeStructure (𝓡 3) N'} (hC : ∀ y : Cover (𝓡 3) N, C.IsCoverAt (𝓡 3) proj y)
    (hC' : ∀ y : Cover (𝓡 3) N', C'.IsCoverAt (𝓡 3) proj y) (hK : ∀ x, g x ∈ K' ↔ x ∈ K)
    (hc : ∀ k l x, x ∈ C.source k → g x ∈ C'.source l →
      Manifold.IsConformalAt (𝓡 3) (C'.equation l ∘ g) (C.equation k) x) (x : N) :
    ∃ e : OpenPartialHomeomorph (Cover (𝓡 3) N) (Cover (𝓡 3) N'),
      OrbifoldSpace.IsLift g.toHomeomorph.toOpenPartialHomeomorph x e := by
  obtain ⟨k, hk⟩ := C.exists_mem_source x
  obtain ⟨l, hl⟩ := C'.exists_mem_source (g x)
  have h1 : proj (lift x : Cover (𝓡 3) N) = x := proj_lift x
  obtain ⟨e, h2, h3, h4, h5, h6⟩ := ((hC (lift x)).postcomp (D' := C') (ψ := g)
    (g.isLocalDiffeomorph _) (h1.symm ▸ hk) (h1.symm ▸ hl)
      (h1.symm ▸ hc k l x hk hl)).exists_openPartialHomeomorph (hC' (lift (g x)))
        (by rw [Function.comp_apply, proj_lift, proj_lift]) rfl rfl
  exact ⟨e, h4, h5, h2, h3, fun _ => mem_univ _, fun hy => h6 _ hy, fun {y} hy => by
    rw [h.mem_regular_iff, h'.mem_regular_iff, h6 y hy]
    exact not_congr (hK _)⟩

/-- The functions of a Hopf link are carried along with the bundle. -/
private theorem exists_isHopfBy
    (h : F.AgreesAlong F'.toMetricBundle g.toHomeomorph.toOpenPartialHomeomorph) {B : Opens N}
    {B' : Opens N'} (hB : ∀ x, g x ∈ B' ↔ x ∈ B) {ψ : B → ℂ × ℂ} (hψ : IsHopfMap (𝓡 3) ψ)
    {U : B → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : (F.onPart B).IsHopfBy ψ U) :
    ∃ (ψ' : B' → ℂ × ℂ) (U' : B' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsHopfMap (𝓡 3) ψ' ∧
      (F'.onPart B').IsHopfBy ψ' U' ∧ ∀ (x : B) (y : B'), g x = y → ψ' y = ψ x := by
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (V := B') (U := B)
    (fun x _ => g.symm.isLocalDiffeomorph x) g.symm.injective.injOn (by
      ext x
      refine ⟨?_, fun hx => ⟨g x, (hB x).2 hx, g.symm_apply_apply x⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact (hB _).1 (by rwa [g.apply_symm_apply]))
  have h1 : (F'.onPart B').AgreesAlong (F.onPart B).toMetricBundle
      Φ.toHomeomorph.toOpenPartialHomeomorph := .of_forall fun x _ => by
    let i := B.openPartialHomeomorphSubtypeCoe ⟨Φ x⟩
    let i' := B'.openPartialHomeomorphSubtypeCoe ⟨x⟩
    have hi := (F.isIdentification_onPart (O := B) (j := i) fun _ _ => rfl).agreesAlong
    have hi' := (F'.isIdentification_onPart (O := B') (j := i') fun _ _ => rfl).agreesAlong
    have h2 (y : B') : i.symm (g.symm y) = Φ y := (congrArg i.symm (hΦ y).symm).trans
      (i.left_inv (mem_univ (Φ y)))
    exact ⟨(i'.trans g.symm.toHomeomorph.toOpenPartialHomeomorph).trans i.symm,
      ⟨⟨mem_univ _, mem_univ _⟩, Φ x, mem_univ _, hΦ x⟩, .of_forall h2,
      (hi'.trans h.symm).trans hi.symm⟩
  exact ⟨_, _, hψ.comp Φ.isLocalDiffeomorph, hU.comp (fun _ _ _ => rfl) h1.isCovered rfl,
    fun x y hy => congrArg ψ (Subtype.ext ((hΦ y).trans (hy ▸ g.symm_apply_apply x.1)))⟩

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ N'] {o : Manifold.Orientation (𝓡 3) N}
  {o' : Manifold.Orientation (𝓡 3) N'}

/-- A bundle is carried along an isomorphism of orbifolds which keeps the orientation. -/
private theorem exists_carried (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ (proj : Cover (𝓡 3) N → N))
    (hp' : ContMDiff (𝓡 3) (𝓡 3) ∞ (proj : Cover (𝓡 3) N' → N')) (hg : o.Preserves o' g)
    (hl : ∀ x, ∃ e : OpenPartialHomeomorph (Cover (𝓡 3) N) (Cover (𝓡 3) N'),
      OrbifoldSpace.IsLift g.toHomeomorph.toOpenPartialHomeomorph x e) (F : QuaternionBundle T)
    (hT : T.IsOver o) (hT' : T'.IsOver o') :
    ∃ (T₁ : MetricFrame (𝓡 3) N' 3) (F₁ : QuaternionBundle T₁), T₁.IsOver o' ∧
      F.AgreesAlong F₁.toMetricBundle g.toHomeomorph.toOpenPartialHomeomorph := by
  obtain ⟨T₁, F₁, hT₁, hF⟩ := F.exists_carried (j := g.toHomeomorph.toOpenPartialHomeomorph)
    (MetricFrame.IsOver.isPositive_of_isLift hT hT'
      (fun y _ => hp.mdifferentiable (by simp) y) (fun y _ => hp'.mdifferentiable (by simp) y)
      (fun y _ _ => ⟨g.mdifferentiable (by simp) _, hg _⟩) fun x _ => hl x) rfl
  exact ⟨T₁, F₁, MetricFrame.IsOver.comp hT' hp' hp' hT₁.isPositive contMDiffOn_id rfl
    (Manifold.Orientation.Preserves.id o'), hF⟩

/-- A bundle with homology is carried to another orbifold of the link. -/
private theorem exists_isMarked [T2Space N'] [CompactSpace N'] {K : Set N} {L' : Set N'}
    {φ : OpenPartialHomeomorph N Space} {φ' : OpenPartialHomeomorph N' Space}
    (hφ' : IsHopfBall o' L' φ') (h : IsBifold K ∅) (h' : IsBifold (L' ∪ φ'.symm '' hopfLink 1) ∅)
    {C : ConeStructure (𝓡 3) N} {C' : ConeStructure (𝓡 3) N'}
    (hC : ∀ y : Cover (𝓡 3) N, C.IsCoverAt (𝓡 3) proj y)
    (hC' : ∀ y : Cover (𝓡 3) N', C'.IsCoverAt (𝓡 3) proj y) (hg : o.Preserves o' g)
    (hK : ∀ x, g x ∈ L' ∪ φ'.symm '' hopfLink 1 ↔ x ∈ K)
    (hc : ∀ k l x, x ∈ C.source k → g x ∈ C'.source l →
      Manifold.IsConformalAt (𝓡 3) (C'.equation l ∘ g) (C.equation k) x)
    (hB : ∀ x, g x ∈ unitPart φ' ↔ x ∈ unitPart φ)
    (hz : ∀ x ∈ unitPart φ, ((hopfFunctions (φ x)).1 = 0 ↔ (hopfFunctions (φ' (g x))).1 = 0) ∧
      ((hopfFunctions (φ x)).2 = 0 ↔ (hopfFunctions (φ' (g x))).2 = 0)) (hT : T.IsOver o)
    (hF : ∀ x, g x ∈ L' → F.toMetricBundle.IsTwistedAt x) (hm : IsMarked F φ)
    (hF' : HasHomology F) : ∃ (T' : MetricFrame (𝓡 3) N' 3) (F' : QuaternionBundle T'),
      T'.IsOver o' ∧ (∀ x ∈ L', F'.toMetricBundle.IsTwistedAt x) ∧ IsMarked F' φ' ∧
        HasHomology F' := by
  obtain ⟨T₀, hT₀⟩ := h'.exists_isOver o'
  obtain ⟨T', F', hT', h1⟩ := exists_carried (fun y => h.contMDiffAt_proj (notMem_empty _))
    (fun y => h'.contMDiffAt_proj (notMem_empty _)) hg (exists_isLift h h' hC hC' hK hc) F hT hT₀
  refine ⟨T', F', hT', fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := g.surjective x
    exact (hF y hx).imp fun v hv f hf =>
      hv (f ∘ g) (h1.isCovered.isFibreMap.isSmoothAt (mem_univ _) hf)
  · obtain ⟨ψ₀, hψ₀, hn₀, U₀, hU₀⟩ := hm
    obtain ⟨ψ₁, U₁, hψ₁, hU₁, h2⟩ := exists_isHopfBy h1 hB hψ₀ hU₀
    obtain ⟨ψ, hψ, hψ', hn, -⟩ := h'.exists_hopfMap hφ' (empty_subset _)
    refine ⟨ψ, hψ, hn, exists_isHopfBy_unitPart hφ'.closedBall_subset hU₁ hψ₁ hψ hψ' (fun x => ?_)
      fun x => ⟨eq_zero_iff (hn.1 x), eq_zero_iff (hn.2 x)⟩⟩
    obtain ⟨y, hy⟩ := g.surjective x
    have hy' := (hB y).1 (hy ▸ x.2)
    rw [h2 ⟨y, hy'⟩ x hy, ← hy]
    exact ⟨(eq_zero_iff (hn₀.1 ⟨y, hy'⟩)).trans (hz y hy').1,
      (eq_zero_iff (hn₀.2 ⟨y, hy'⟩)).trans (hz y hy').2⟩
  · obtain ⟨Y, j, hj, hj', hY, hY'⟩ := hF'
    exact ⟨Y, j.trans g.toHomeomorph.toOpenPartialHomeomorph, by simp [hj], by simp [hj'],
      hY.trans h1, hY'⟩

end Carried

/-- **Links have homology if one orbifold has it**, since all their orbifolds are isotopic. -/
theorem IsVisibleAt.of_isBifold {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {L : Set N}
    (hw : IsWeb L ∅) {φ : OpenPartialHomeomorph N Space} (hφ : IsHopfBall o L φ)
    [OrbifoldSpace (𝓡 3) N] (h : IsBifold (L ∪ φ.symm '' hopfLink 1) ∅) {T : MetricFrame (𝓡 3) N 3}
    {F : QuaternionBundle T} (hT : T.IsOver o) (hF : ∀ x ∈ L, F.toMetricBundle.IsTwistedAt x)
    (hm : IsMarked F φ) (hF' : HasHomology F) : IsVisibleAt o L ∅ φ := by
  obtain ⟨C, hC, hC'⟩ := h.exists_coneStructure
  intro X h'
  obtain ⟨D, hD, hD'⟩ := h'.exists_coneStructure
  obtain ⟨g, hg, hz, hB, hc⟩ := hφ.exists_diffeomorph_cone hw (hC.trans (union_comm _ _))
    (hD.trans hC.symm)
  rw [hC] at hz
  have h1 (x) : g x ∈ L ∪ φ.symm '' hopfLink 1 ↔ x ∈ L ∪ φ.symm '' hopfLink 1 :=
    ⟨fun hx => g.injective (hz _ hx) ▸ hx, fun hx => (hz x hx).symm ▸ hx⟩
  have h2 {f : Space → ℂ} (hf : ∀ v, f v = 0 → v ∈ hopfLink 1) {x : N} (hx : x ∈ unitPart φ) :
      f (φ x) = 0 ↔ f (φ (g x)) = 0 := by
    have h3 {y} (hy : y ∈ unitPart φ) (h0 : f (φ y) = 0) : g y = y :=
      hz y (.inr ⟨φ y, hf _ h0, φ.left_inv hy.1⟩)
    exact ⟨fun h0 => (h3 hx h0).symm ▸ h0, fun h0 => g.injective (h3 ((hB x).2 hx) h0) ▸ h0⟩
  rw [sdiff_empty]
  exact exists_isMarked (hX := _) hφ h h' hC' hD' hg h1 hc hB (fun x hx =>
    ⟨h2 (fun v hv => mem_hopfLink_iff.2 (.inl hv)) hx,
      h2 (fun v hv => mem_hopfLink_iff.2 (.inr hv)) hx⟩) hT
    (fun x hx => hF x (g.injective (hz _ (.inl hx)) ▸ hx)) hm hF'

end FurtherProofs.WebHomology

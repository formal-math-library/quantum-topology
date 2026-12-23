/-
Labels of generators under diffeomorphisms of the surface.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FarTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles

/-!
# Labels under diffeomorphisms

An orientation preserving diffeomorphism of surfaces carries the points with the label of a pulled
back class to the points with the label of the class.

## Main results

* `FurtherProofs.FloerNaturality.hasLabel_pushforward_iff`: the image diagram.
* `FurtherProofs.FloerNaturality.mem_chernTuples_pushforward_iff`: families on the image surface.
* `FurtherProofs.FloerNaturality.markedPoint_mem_labelGenerators_iff`: marked surfaces.
-/

open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open FurtherTheory.FloerNaturality (MarkedSurface)
open FloerTheory.AbsoluteGrading (circleSum)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The value of a pulled back class along turns round circles. -/
theorem circleSum_pullback {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {d : ℕ}
    {a : Fin d → Circle → S} (ha : ∀ k, Continuous (a k)) (h : C(S, T)) (p : Fin d → ℤ)
    (κ : H1 T) : circleSum a ha p (pullback h κ) =
      circleSum (fun k => h ∘ a k) (fun k => h.continuous.comp (ha k)) p κ := by
  obtain ⟨u, rfl⟩ := cls_surjective κ
  rw [pullback_cls, FloerTheory.AbsoluteGrading.circleSum_cls,
    FloerTheory.AbsoluteGrading.circleSum_cls]
  rfl

/-- **Turns are read back** by a diffeomorphism that preserves the orientation. -/
theorem HasTurns.comp_diffeomorph {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {d : ℕ}
    {a b : Fin d → Circle → S} {h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
    (hh : IsOrientationPreservingOn h univ) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hsm : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k)) {f : T → ℤ}
    (hf : ∀ u ∈ offCurves (range ∘ fun k => h ∘ a k) (range ∘ fun k => h ∘ b k),
      ∀ v ∈ connectedComponentIn (offCurves (range ∘ fun k => h ∘ a k)
        (range ∘ fun k => h ∘ b k)) u, f v = f u) {p : Fin d → ℤ}
    (hp : HasTurns (fun k => h ∘ a k) (fun k => h ∘ b k) f p) : HasTurns a b (f ∘ h) p := by
  intro k t ht
  have hcl : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ k, IsClosed (range (c k)) :=
    fun hc k => (isCompact_range (hc.continuous k)).isClosed
  have e : (h '' ((⋃ k, range (a k)) ∪ ⋃ k, range (b k)))ᶜ =
      offCurves (range ∘ fun k => h ∘ a k) (range ∘ fun k => h ∘ b k) := by
    rw [image_union, image_iUnion, image_iUnion]
    simp only [← range_comp]
    rfl
  refine HS.hasJump_comp_diffeomorph h (C := (⋃ k, range (a k)) ∪ ⋃ k, range (b k))
    ((isClosed_iUnion_of_finite (hcl ha)).union (isClosed_iUnion_of_finite (hcl hb)))
    (e ▸ hf) (hsm k) (ha.velocity_ne_zero k) (hh _ (mem_univ _)) ?_
    (hp k t fun j ⟨s, hs⟩ => ht j ⟨s, h.injective hs⟩)
  have h₁ : ∀ᶠ y in 𝓝 (a k (Circle.exp t)), ∀ j ≠ k, y ∉ range (a j) :=
    eventually_all.2 fun j => by
      by_cases hj : j = k
      · exact Eventually.of_forall fun _ h => absurd hj h
      · filter_upwards [(hcl ha j).isOpen_compl.mem_nhds
          fun hm => disjoint_left.1 (ha.disjoint hj) hm (mem_range_self _)] with y hy _ using hy
  have h₂ : ∀ᶠ y in 𝓝 (a k (Circle.exp t)), ∀ j, y ∉ range (b j) :=
    eventually_all.2 fun j => (hcl hb j).isOpen_compl.mem_nhds (ht j)
  filter_upwards [h₁, h₂] with y h₁ h₂ hy
  rcases hy with hy | hy <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  · by_contra hk
    exact h₁ j (fun e => hk (e ▸ hj)) hj
  · exact absurd hj (h₂ j)

variable {D : PointedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
  (hh : IsOrientationPreservingOn h univ) {x y : SymmetricProductSpace D.Surface D.d}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y} {f : T → ℤ}
include h hh

/-- **Domains are read back.** -/
theorem isDomain_of_pushClass
    (hf : IsDomain (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
      (D.pushClass h hh x y φ) f) :
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (f ∘ h) := fun w hw n => by
  refine (D.isClassMultiplicity_pushClass_iff h hh x y φ w n).symm.trans (hf (h w) ?_ n)
  rintro (hm | hm) <;> obtain ⟨k, s, hs⟩ := mem_iUnion.1 hm
  exacts [hw (.inl (mem_iUnion.2 ⟨k, s, h.injective hs⟩)),
    hw (.inr (mem_iUnion.2 ⟨k, s, h.injective hs⟩))]

/-- Turns of domains are read back. -/
theorem hasTurns_of_pushClass
    (hf : IsDomain (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
      (D.pushClass h hh x y φ) f) {p : Fin D.d → ℤ}
    (hp : HasTurns (D.pushforward h hh).lower (D.pushforward h hh).upper f p) :
    HasTurns D.lower D.upper (f ∘ h) p :=
  .comp_diffeomorph hh D.isCurveFamily_lower D.isCurveFamily_upper D.lower_isSmoothEmbedding
    (fun _ hu _ hv => hf.eq_of_mem_connectedComponentIn
      (fun k => (isCompact_range ((D.pushforward h hh).isCurveFamily_lower.continuous k)).isClosed)
      (fun k => (isCompact_range ((D.pushforward h hh).isCurveFamily_upper.continuous k)).isClosed)
      hu hv) hp

/-- **Labels are carried by diffeomorphisms**: the image of a point has the label `κ` when the point
has the label that `κ` induces. -/
theorem hasLabel_pushforward_iff (m : Fin D.k) (κ : H1 T) (x : D.Generator) :
    HasLabel κ (D.pushforward h hh).lower (D.pushforward h hh).upper ((D.pushforward h hh).w m)
        (D.pushGenerator h hh x).1 ↔
      HasLabel (pullback (h.toHomeomorph : C(D.Surface, T)) κ) D.lower D.upper (D.w m) x.1 := by
  set E := D.pushforward h hh
  constructor
  · intro H φ μ f p ha hμ hf hp
    have hf' : IsDomain (range ∘ E.lower) (range ∘ E.upper) (D.pushClass h hh x.1 x.1 φ)
        (f ∘ h.symm) := fun w hw n => by
      obtain ⟨w, rfl⟩ : ∃ w', h w' = w := ⟨h.symm w, h.apply_symm_apply w⟩
      refine (D.isClassMultiplicity_pushClass_iff h hh x.1 x.1 φ w n).trans ?_
      rw [show (f ∘ h.symm) (h w) = f w from congrArg f (h.symm_apply_apply w)]
      refine hf w (fun hm => hw ?_) n
      rcases hm with hm | hm <;> obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hm
      exacts [.inl (mem_iUnion.2 ⟨k, s, rfl⟩), .inr (mem_iUnion.2 ⟨k, s, rfl⟩)]
    obtain ⟨p', -, hp', -⟩ := exists_hasTurns E.isCurveFamily_lower E.isCurveFamily_upper hf'
    have hfh : (f ∘ h.symm) ∘ h = f := funext fun w => congrArg f (h.symm_apply_apply w)
    obtain rfl := (hfh ▸ hasTurns_of_pushClass h hh hf' hp').unique D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses hp
    have key := H _ μ _ p' E.isCurveFamily_lower.continuous
      ((D.isMaslovIndex_pushClass_iff h hh x x φ μ).2 hμ) hf' hp'
    rw [circleSum_pullback]
    exact (congrArg (fun n => μ - 2 * f n) (h.symm_apply_apply _).symm).trans key
  · intro H φ' μ f' p ha hμ hf hp
    obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 x.1).surjective φ'
    have key := H φ μ (f' ∘ h) p D.isCurveFamily_lower.continuous
      ((D.isMaslovIndex_pushClass_iff h hh x x φ μ).1 hμ) (isDomain_of_pushClass h hh hf)
      (hasTurns_of_pushClass h hh hf hp)
    rw [circleSum_pullback] at key
    exact key

/-- **The tuples with a label** on the image surface. -/
theorem mem_chernTuples_pushforward_iff {a b : CircleFamily D} (ha : Isotopy.IsDiagramFamily D a)
    (hb : Isotopy.IsDiagramFamily D b) (hab : Crosses a b) (m : Fin D.k) (κ : H1 T)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    SymFamily.symmetricHomeomorph h x ∈ chernTuples (E := D.pushforward h hh) m κ
        (fun k => h ∘ a k) (fun k => h ∘ b k) ↔
      x ∈ chernTuples m (pullback (h.toHomeomorph : C(D.Surface, T)) κ) a b :=
  hasLabel_pushforward_iff (D := Isotopy.withCircles ha hb hab) h hh m κ ⟨x, hx⟩

omit h hh in
/-- **The generators with a label** on a marked surface. -/
theorem markedPoint_mem_labelGenerators_iff {N : ℕ} {M : MultiDiagram N} {i j : Fin N} (hij : i ≠ j)
    (X : MarkedSurface M.Surface) (m : Fin M.k) (κ : H1 X.Carrier) {x : M.Generator i j} :
    markedPoint M X i j x ∈ labelGenerators (markedMulti M X) m κ i j ↔
      x ∈ labelGenerators M m (pullback (X.map.toHomeomorph : C(M.Surface, X.Carrier)) κ) i j :=
  hasLabel_pushforward_iff (D := M.pair i j hij) X.map X.isOrientationPreservingOn m κ x

end FurtherProofs.FloerNaturality

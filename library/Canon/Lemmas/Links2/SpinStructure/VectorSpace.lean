/-
An oriented vector space has exactly one spin structure.
-/
import Canon.Lemmas.Links2.SpinStructure.FramingClass
import Mathlib.Analysis.Convex.Contractible

/-!
# The spin structure of a vector space

A basis of an oriented vector space is a frame at every point, and this framing gives a spin
structure.  There is only one, as a vector space is contractible.

## Main results

* `Published2.SpinStructure.existsUnique_of_simplyConnectedSpace`: a framed simply connected
  manifold has one spin structure.
* `Published2.SpinStructure.existsUnique_vectorSpace`: the spin structure.
* `Published2.SpinStructure.apply_constantFraming`: its value on frames with constant vectors.
-/

open scoped Manifold
open Module Manifold

noncomputable section

namespace Published2.SpinStructure

section SimplyConnected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  [SimplyConnectedSpace M] {o : Manifold.Orientation I M} {s : C(M, OrientedFrameBundle o)}
  (hs : ∀ x, OrientedFrameBundle.proj (s x) = x)
include hs

/-- A framed simply connected manifold has exactly one spin structure. -/
theorem existsUnique_of_simplyConnectedSpace (p₀ : OrientedFrameBundle o) :
    ∃! _σ : SpinStructureB o p₀, True := by
  obtain ⟨σ, -, -⟩ := existsUnique_framing s hs p₀
  have : Subsingleton (Abelianization (FundamentalGroup M (OrientedFrameBundle.proj p₀))) :=
    QuotientGroup.mk_surjective.subsingleton
  have := SpinStructureB.subsingleton_of_subsingleton_abelianization (p₀ := p₀)
  exact ⟨σ, trivial, fun τ _ => Subsingleton.elim _ _⟩

/-- The spin structure of a framed simply connected manifold is `1` on the frames of every
framing. -/
theorem apply_framing_of_simplyConnectedSpace {p₀ : OrientedFrameBundle o}
    (σ : SpinStructureB o p₀) (γ : C(Circle, M)) {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g (s.comp γ)) : σ.1 g = 1 := by
  obtain ⟨τ, hτ, -⟩ := existsUnique_framing s hs p₀
  rw [(existsUnique_of_simplyConnectedSpace hs p₀).unique trivial trivial (y₁ := σ) (y₂ := τ)]
  exact hτ γ g hg

end SimplyConnected

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vectors of a frame of an oriented vector space, at every point. -/
def constantFraming {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)) :
    C(V, OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)) where
  toFun x := ⟨(x, fun i => ⟨x, q.vec i⟩), by
    obtain ⟨b, hb, hv⟩ := q.2
    have h : ∀ i, (q.vec i : V) = b i := fun i =>
      congrArg (fun v : TangentBundle 𝓘(ℝ, V) V => (v.2 : V)) (hv i)
    exact ⟨(show Basis _ ℝ V from b), hb, fun i =>
      congrArg (fun v : V => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) V)) (h i)⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_id.prodMk (continuous_pi fun i => ?_)) _
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)

/-- An oriented vector space has exactly one spin structure. -/
theorem existsUnique_vectorSpace {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)) :
    ∃! _σ : SpinStructureB (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) q, True :=
  existsUnique_of_simplyConnectedSpace (s := constantFraming q) (fun _ => rfl) q

/-- The spin structures of an oriented vector space are `1` on every loop of frames with constant
vectors. -/
theorem apply_constantFraming {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    {q q' : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)}
    (σ : SpinStructureB (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) q) (γ : C(Circle, V))
    {g : FundamentalGroup (OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)) q}
    (hg : FundamentalGroup.RepresentsLoop g ((constantFraming q').comp γ)) : σ.1 g = 1 :=
  apply_framing_of_simplyConnectedSpace (fun _ => rfl) σ γ hg

end Published2.SpinStructure

import Canon.Bordism.FundamentalChain
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.Links3.Proofs.Bordism.Translation
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Other.Proofs.TQFT.FiniteGauge.BoundaryField

/-!
# Fundamental chains of oriented bordisms

A chain of a bordism that represents its fundamental class, with a given boundary, is used in the
proofs and officially to evaluate cocycles on the bordism.  The official bordism on the same points
has the orientation of sign `(-1) ^ d`, where `d` is the dimension of the ends, so the chains agree
up to this sign.

## Main results

* `inEnd_official`, `outEnd_official`: the inclusions of the ends are the same.
* `exists_fundamentalChain_iff`: the chains that represent the fundamental class and have a given
  boundary are the same, up to the sign `(-1) ^ d`.
-/

open AlgebraicTopology Module
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold)
open Canon.FiniteGauge (inInclusion outInclusion)

noncomputable section

namespace Published3.Links.OrientedBordism

section Push

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- An orientation-preserving diffeomorphism between manifolds over two models carries fundamental
cycles to fundamental cycles. -/
theorem isFundamentalCycle_push {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {n : ℕ} {z : singularChain M n} (hz : Manifold.IsFundamentalCycle o z) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) (hE : finrank ℝ E' = finrank ℝ E) :
    Manifold.IsFundamentalCycle o' (singularChainPush n ⟨ψ, ψ.continuous⟩ z) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hE.trans hz.1, ?_, fun x' hx' => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _
      (fun x hx => ((ψ.isLocalDiffeomorph x).isBoundaryPoint_iff h0).1 hx) hz.2.1
  · obtain ⟨x, rfl⟩ := ψ.surjective x'
    have hx : I.IsInteriorPoint x := ((ψ.isLocalDiffeomorph x).isInteriorPoint_iff h0).2 hx'
    exact Manifold.IsLocalCycleAt.push hz.1 ⟨ψ, ψ.continuous⟩ hx hx' (ψ.mdifferentiable h0 x)
      (hψ x) (fun y hy => ψ.injective hy) (hz.2.2 x hx)

/-- A chain is a fundamental cycle for the orientation of sign `(-1) ^ d` exactly when the chain of
sign `(-1) ^ d` is one for the orientation itself. -/
theorem isFundamentalCycle_twist_iff (d : ℕ) {o : Manifold.Orientation I M} {n : ℕ}
    {z : singularChain M n} :
    Manifold.IsFundamentalCycle (twist d o) z ↔
      Manifold.IsFundamentalCycle o ((-1 : ℤ) ^ d • z) := by
  rcases Nat.even_or_odd d with h | h
  · rw [twist_of_even h, h.neg_one_pow, one_smul]
  · rw [twist_of_odd h, h.neg_one_pow, neg_one_smul]
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have h' := hz.neg
      rwa [neg_neg_orientation] at h'
    · have h' := hz.neg
      rwa [neg_neg] at h'

end Push

variable {d : ℕ} {X Y : Canon.ClosedOrientedManifold d} (V : Canon.Bordism X Y)

/-- The singular chains of a bordism of the proofs are those of the official bordism on the same
points. -/
def bordismChainEquiv (n : ℕ) :
    singularChain (official V).carrier n ≃+ Canon.singularChains V.carrier n :=
  otherChainEquiv V.carrier n

/-- A chain of the official bordism represents its fundamental class exactly when the same chain
with the sign `(-1) ^ d` represents that of the bordism of the proofs. -/
theorem isFundamentalCycle_bordismChainEquiv_iff (w : singularChain (official V).carrier (d + 1)) :
    Canon.IsFundamentalCycle V.orientation ((-1 : ℤ) ^ d • bordismChainEquiv V (d + 1) w) ↔
      Manifold.IsFundamentalCycle (official V).orientation w := by
  have key (w₀ : singularChain V.carrier (d + 1)) :
      Canon.IsFundamentalCycle V.orientation ((-1 : ℤ) ^ d • otherChainEquiv V.carrier (d + 1) w₀) ↔
        Manifold.IsFundamentalCycle (twist d (Manifold.Orientation.ofOther V.orientation)) w₀ := by
    rw [isFundamentalCycle_twist_iff, Manifold.isFundamentalCycle_iff_other,
      Manifold.Orientation.toOther_ofOther, map_zsmul]
    exact (and_iff_right (by simp)).symm
  refine (key w).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact (congrArg _ (singularChainPush_id (X := V.carrier) (d + 1) w)).mp
      (isFundamentalCycle_push h (officialDiffeomorph V) (preserves_officialDiffeomorph V)
        (by simp))
  · exact (congrArg _ (singularChainPush_id (X := V.carrier) (d + 1) w)).mp
      (isFundamentalCycle_push h (officialDiffeomorph V).symm
        (preserves_officialDiffeomorph V).diffeomorph_symm (by simp))

/-- The origin of the half line is the point with the coordinate `0`. -/
theorem halfLineMk_zero : Manifold.halfLineMk 0 = 0 :=
  Subtype.ext (by ext i; simp [Manifold.halfLineMk, Fin.fin_one_eq_zero i]; rfl)

/-- The incoming end of the official bordism is that of the bordism of the proofs. -/
theorem inEnd_official (x : X.carrier) :
    (official V).inEnd x = officialDiffeomorph V (inInclusion V x) :=
  congrArg (fun t => officialDiffeomorph V (V.inCollar (x, t))) halfLineMk_zero

/-- The outgoing end of the official bordism is that of the bordism of the proofs. -/
theorem outEnd_official (y : Y.carrier) :
    (official V).outEnd y = officialDiffeomorph V (outInclusion V y) :=
  congrArg (fun t => officialDiffeomorph V (V.outCollar (y, t))) halfLineMk_zero

/-- The boundary of a chain is the outgoing cycle minus the incoming one exactly when this holds, up
to the sign `(-1) ^ d`, for the same chain of the bordism of the proofs. -/
theorem boundary_bordismChainEquiv_iff (y : BordismB.FundamentalCycle (.ofOther X))
    (y' : BordismB.FundamentalCycle (.ofOther Y)) (w : singularChain (official V).carrier (d + 1)) :
    Canon.singularBoundary V.carrier d ((-1 : ℤ) ^ d • bordismChainEquiv V (d + 1) w) =
        (-1 : ℤ) ^ d • (Canon.pushChain (outInclusion V) d (otherChainEquiv Y.carrier d y'.chain) -
          Canon.pushChain (inInclusion V) d (otherChainEquiv X.carrier d y.chain)) ↔
      singularChainBoundary (official V).carrier (d + 1) w =
        y'.push (official V).outEnd - y.push (official V).inEnd := by
  have hin : (official V).inEnd = inInclusion V := ContinuousMap.ext (inEnd_official V)
  have hout : (official V).outEnd = outInclusion V := ContinuousMap.ext (outEnd_official V)
  have key (w₀ : singularChain V.carrier (d + 1)) :
      Canon.singularBoundary V.carrier d ((-1 : ℤ) ^ d • otherChainEquiv V.carrier (d + 1) w₀) =
          (-1 : ℤ) ^ d •
            (Canon.pushChain (outInclusion V) d (otherChainEquiv Y.carrier d y'.chain) -
              Canon.pushChain (inInclusion V) d (otherChainEquiv X.carrier d y.chain)) ↔
        singularChainBoundary V.carrier (d + 1) w₀ =
          y'.push (outInclusion V) - y.push (inInclusion V) := by
    have h : IsUnit ((-1 : ℤ) ^ d) := isUnit_neg_one.pow d
    rw [map_zsmul, ← otherChainEquiv_boundary, h.smul_left_cancel, ← otherChainEquiv_mapDomain,
      ← otherChainEquiv_mapDomain]
    exact (Eq.congr_right (map_sub (otherChainEquiv V.carrier d) _ _).symm).trans
      (otherChainEquiv V.carrier d).injective.eq_iff
  rw [hin, hout]
  exact key w

/-- **Fundamental chains with a given boundary.**  The chains of the proofs that represent the
fundamental class of a bordism, and have as boundary the outgoing cycle minus the incoming one, with
the sign `(-1) ^ d`, are the official fundamental chains with the sign `(-1) ^ d`. -/
theorem exists_fundamentalChain_iff (y : BordismB.FundamentalCycle (.ofOther X))
    (y' : BordismB.FundamentalCycle (.ofOther Y)) (c : Canon.singularChains V.carrier (d + 1)) :
    (∃ w : (official V).FundamentalChain y y',
        c = (-1 : ℤ) ^ d • bordismChainEquiv V (d + 1) w.chain) ↔
      Canon.IsFundamentalCycle V.orientation c ∧ Canon.singularBoundary V.carrier d c =
        (-1 : ℤ) ^ d • (Canon.pushChain (outInclusion V) d (otherChainEquiv Y.carrier d y'.chain) -
          Canon.pushChain (inInclusion V) d (otherChainEquiv X.carrier d y.chain)) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(isFundamentalCycle_bordismChainEquiv_iff V _).2 w.isFundamentalCycle,
      (boundary_bordismChainEquiv_iff V y y' _).2 w.boundary_eq⟩
  · rintro ⟨h, hb⟩
    obtain ⟨w, hw⟩ := (bordismChainEquiv V (d + 1)).surjective ((-1 : ℤ) ^ d • c)
    obtain rfl : c = (-1 : ℤ) ^ d • bordismChainEquiv V (d + 1) w := by
      rw [hw, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    exact ⟨⟨⟨w, (boundary_bordismChainEquiv_iff V y y' w).1 hb⟩,
      (isFundamentalCycle_bordismChainEquiv_iff V w).1 h⟩, rfl⟩

end Published3.Links.OrientedBordism

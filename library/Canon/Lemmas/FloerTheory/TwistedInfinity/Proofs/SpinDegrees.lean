/-
Lemmas only: the degrees of a generator over itself depend only on its Spin^c structure.
-/
import Canon.Lemmas.FloerTheory.Invariance.Differences.Proofs.TamedTorsor
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfDegrees
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.BendStage
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing

/-!
# Degrees over a structure

The degree of a generator over itself along a periodic domain is the value of the first Chern
class of its structure on the domain, and every class of surfaces comes from a periodic domain on
every diagram.  So two generators of one structure, on any two diagrams of the manifold, have the
same degrees over themselves (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Proposition 7.5).

## Main results

* `FloerTheory.TwistedInfinity.exists_hasChernPairing_iff_of_mem_spinSet`: the value on a domain.
* `FloerTheory.TwistedInfinity.hasDegreeDifference_self_of_mem_spinSet`: two diagrams.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.MOV
open FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **The value of the first Chern class** of the structure of a generator on a periodic domain is
the index of the domain at the generator. -/
theorem exists_hasChernPairing_iff_of_mem_spinSet (hA : IsSide A.side)
    {x : A.diagram.Generator} (hx : x ∈ A.spinSet s) {Q : A.diagram.Surface → ℤ}
    (hQ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet A.diagram.lower)
      (Manifold3.circleSet A.diagram.upper) (range A.diagram.w) Q) :
    ∃ K : ℤ, (∀ k, HasChernPairing (_root_.Manifold.Orientation.ofOther M.orientation)
        (closure A.side) A.sideᶜ (fun i => A.map ∘ A.diagram.lower i)
        (fun i => A.map ∘ A.diagram.upper i) (extend A.map Q 0) s k ↔ k = K) ∧
      (K : ℚ) = periodicIndex A.diagram Q x := by
  have hD := A.isComplexHeegaardDiagram hA
  have : ConnectedSpace M.carrier := hD.isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨D, hk, U, hU, ι, hpl⟩ := A
  obtain ⟨g, k, d, hd₁, hd, S, hS, a, b, w, hla, hua, hld, hud, htr, hwi, hwn, hlc, huc⟩ := D
  obtain rfl : k = 1 := hk
  obtain rfl : g = d := by omega
  let D : PointedDiagram :=
    ⟨g, 1, g, hd₁, hd, S, hS, a, b, w, hla, hua, hld, hud, htr, hwi, hwn, hlc, huc⟩
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame
    (_root_.Manifold.Orientation.ofOther M.orientation)
  have hι := hD.complexStructure
  have hw : range w = {w 0} := by
    rw [← range_const (ι := Fin 1)]
    exact congrArg range (funext fun i => congrArg w (Subsingleton.elim i 0))
  obtain ⟨p, hpu, hp⟩ := hx
  obtain ⟨⟨a', ha', hau⟩, b', hb', hbu⟩ := x.2
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a' p).1 (hau.trans hpu.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b' a').1 (hbu.trans hau.symm)
  have ha'' : a' = p ∘ π.symm := funext fun k => by simp [hπ]
  have hp' : IsGeneratorSpinClass (closure U) Uᶜ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι (w 0))
      (ι ∘ a') s := by
    rw [ha'']
    exact SpinClass.isGeneratorSpinClass_comp_perm π.symm hp
  obtain ⟨W, hW, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp'
  obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple (n := g) (z := w 0)
    (a := a) (b := b)
    ((funext fun i => congrArg (ι ∘ w) (Subsingleton.elim i 0) : ι ∘ w = fun _ => ι (w 0)) ▸
      hD.isPointed) he ho
    hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper hW τ ha'
    (fun k => by simpa [hτ] using hb' (τ k)) hv hball (hw ▸ hQ)
  rw [hvs] at hK
  refine ⟨K, fun k => ⟨fun h => SpinAdmissible.hasChernPairing_unique hD.isPointed h hK,
    fun h => h ▸ hK⟩, hKe.trans ?_⟩
  rw [periodicIndex, ← hau]
  exact congrArg (fun r => _ + 2 * r) (IND.pointMeasure_mk _ _ _ _).symm

/-- **Two generators of one structure**, on any two diagrams of the manifold, have the same degrees
over themselves. -/
theorem hasDegreeDifference_self_of_mem_spinSet (hA : IsSide A.side) (hB : IsSide B.side)
    {x : A.diagram.Generator} (hx : x ∈ A.spinSet s) {y : B.diagram.Generator}
    (hy : y ∈ B.spinSet s) {m : ℤ} (h : A.diagram.HasDegreeDifference x x m) :
    B.diagram.HasDegreeDifference y y m := by
  obtain ⟨Q, hQ, hm⟩ := (hasDegreeDifference_self_iff A.k_eq_one x m).1 h
  obtain ⟨K, hK, hKe⟩ := exists_hasChernPairing_iff_of_mem_spinSet hA hx hQ
  obtain rfl : K = m := by exact_mod_cast hKe.trans hm.symm
  obtain ⟨e, he, u, hu, θ, ho, hus, hu', hθ, hθ1, -, hk⟩ := (hK K).2 rfl
  have hB' := B.isComplexHeegaardDiagram hB
  have hrange : range B.map = closure B.side ∩ B.sideᶜ := hB'.complexStructure.range_eq
  have hinj := B.placed.isEmbedding.injective
  obtain ⟨T, hT, hTw, hd⟩ := (Differences.exists_dualDomains
    (_root_.Manifold.Orientation.ofOther M.orientation) B.k_eq_one B.diagram.genus_add_k_sub_one
    B.placed.isEmbedding hrange hB'.isPointed).1
      ⟨fun q => ⟨θ q, mem_sphere_zero_iff_norm.2 (hθ1 q)⟩, hθ.continuous.subtype_mk _⟩
  refine (hasDegreeDifference_self_iff B.k_eq_one y K).2 ⟨T ∘ B.map, ⟨hT.1, ?_, hT.2.2⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hTw i
  obtain ⟨L, hL, hLe⟩ := exists_hasChernPairing_iff_of_mem_spinSet hB hy (Q := T ∘ B.map)
    ⟨hT.1, by rintro _ ⟨i, rfl⟩; exact hTw i, hT.2.2⟩
  rw [← hLe, ← (hL K).1 ⟨e, he, u, hu, θ, ho, hus, hu', hθ, hθ1, Orientation.isDual_congr hd
    fun q hq => ?_, hk⟩]
  obtain ⟨p, rfl⟩ := hrange.ge hq.1
  exact hinj.extend_apply _ _ _

end FloerTheory.TwistedInfinity

end

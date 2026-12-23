/-
Isomorphisms of the underlying manifolds of labelled complexes.
-/
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FurtherNotions.DefectData.SphereSpace

/-!
# Underlying manifolds and decorated spheres

An isomorphism of labelled complexes is one of the underlying oriented manifolds.  So a complex that
is equivalent to a decorated sphere is a decorated sphere.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.underlying`: the isomorphism of the underlying manifolds.
* `FurtherNotions.DefectData.isDefectSphere_of_equivalent`: decorated spheres up to equivalence.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherNotions.DefectData

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- The underlying manifold has the same points on every simplex. -/
theorem support_underlying (w : ℕ → ℝ) : P.underlying.support w = P.support w := by
  have hf : P.underlying.faces = P.faces := by
    ext s
    simp [mem_faces, underlying]
  have hv : P.underlying.vertexFinset = P.vertexFinset := by
    ext v
    simp [vertexFinset, vertices, hf]
  simp [support, hv]

/-- Its top simplices are top in their stratum, with the same signs. -/
theorem isTop_underlying {s : Finset ℕ} (h : P.underlying.IsTop s) :
    P.IsTop s ∧ P.underlying.orient s = P.orient s := by
  obtain ⟨x, hx, hc⟩ := h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  have h₁ := P.card_le hy
  have h₂ := y.1.is_le
  simp only [Fin.val_last] at hc
  exact ⟨⟨y, hy, by omega⟩, if_pos ⟨_, hx, hc⟩⟩

/-- The same homeomorphism of the underlying manifolds. -/
def Iso.underlying (e : Iso P Q) : Iso P.underlying Q.underlying where
  toHomeomorph := (Homeomorph.setCongr (points_underlying P)).trans
    (e.toHomeomorph.trans (Homeomorph.setCongr (points_underlying Q)).symm)
  isPL x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL (Homeomorph.setCongr (points_underlying P) x)
    exact ⟨_, (Homeomorph.setCongr (points_underlying P)).continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  isPL_symm x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL_symm (Homeomorph.setCongr (points_underlying Q) x)
    exact ⟨_, (Homeomorph.setCongr (points_underlying Q)).continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  labelAt_eq x := by
    have h := e.labelAt_eq (Homeomorph.setCongr (points_underlying P) x)
    simp only [labelAt, support_underlying] at h ⊢
    exact congrArg (Option.map fun _ => _) h
  orientation_eq s t k hs ht p hsT htT hps hpt ha h0 h0' := by
    obtain ⟨hsT, hso⟩ := isTop_underlying hsT
    obtain ⟨htT, hto⟩ := isTop_underlying htT
    rw [hso, hto]
    refine e.orientation_eq s t k hs ht (fun a => Homeomorph.setCongr (points_underlying P) (p a))
      hsT htT (fun a => (support_underlying _).symm.trans_subset (hps a))
      (fun a => (support_underlying _).symm.trans_subset (hpt a)) (fun w hw => ?_) h0 h0'
    obtain ⟨x, hx, hx'⟩ := ha w hw
    exact ⟨Homeomorph.setCongr (points_underlying P) x, hx, hx'⟩

end DefectTQFT.StratifiedComplex

namespace FurtherNotions.DefectData

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {i : Fin n}
  {S T : StratifiedComplex D.Label (i + 1)}

/-- A complex that is equivalent to a decorated sphere is a decorated sphere. -/
theorem isDefectSphere_of_equivalent (h : Equivalent S T) (hS : IsDefectSphere D.adjacency S) :
    IsDefectSphere D.adjacency T := by
  have h' := equivalence_equivalent.symm h
  exact ⟨(FurtherTheory.PointDefects.hasInvariantModels D _).of_equivalent h' hS.1,
    hS.2.imp fun _ => equivalence_equivalent.trans (h'.map Iso.underlying)⟩

end FurtherNotions.DefectData

end

import Canon.Lemmas.Links2.VertexModel.Vector
import Canon.Lemmas.YangBaxter.VectorRep

/-!
# The braiding data of the vector representations

The proofs describe the vector representations of the orthogonal and symplectic quantum groups by
braiding data `BMW.Datum`, which consist of the coordinates of the braiding, of the cup and of the
cap. They are the weights of the official vertex models of these representations.

## Main results

* `Published2.Links.BMW.isVector_iff`: the data of the vector representations are those with the
  weights of the official model.
* `Published2.Links.BMW.vectorRepresentation_eq_orthDatum`: the data of the orthogonal series.
-/

namespace Published2.Links.BMW

open _root_.BMW VertexModel

variable {K : Type*} [Field K] {q : K} {N : ℕ}

/-- A braiding datum whose parameter `q`, braiding, cup and cap are those of a vector representation
has its twist parameter and its charges as well. -/
theorem isVector_of_eq {ε : ℤˣ} [NeZero N] {d d' : Datum K K (Fin N)} (h : IsVector ε N q d')
    (hq : d.q = q) (hX : d.X = d'.X) (hC : d.C = d'.C) (hD : d.D = d'.D) : IsVector ε N q d := by
  have ha : d.a = d'.a := by
    have h := (d.capXcup 0 0).symm.trans ((by rw [hX, hC, hD]) : _ = _) |>.trans (d'.capXcup 0 0)
    simpa using h
  have hμ : d.μ = d'.μ := funext fun i => by
    have h := (d.charge i i).symm.trans ((by rw [hC, hD]) : _ = _) |>.trans (d'.charge i i)
    simpa using h
  exact ⟨hq, ha ▸ h.a_eq, hX ▸ h.X_eq, hC ▸ h.C_eq, hD ▸ h.D_eq, hμ ▸ h.μ_eq⟩

/-- **The data of the vector representations.** A braiding datum with parameter `q` is that of the
vector representation in the proofs exactly when its coordinates are the weights of the official
vertex model. -/
theorem isVector_iff {ε : ℤˣ} [NeZero N] (hε : ε = 1 ∨ 2 ∣ N) {d : Datum K K (Fin N)} :
    IsVector ε N q d ↔
      d.q = q ∧ vectorRepresentation ε N q = ofWeights d.D d.C d.X (datumInv d) := by
  refine ⟨fun h => ⟨h.q_eq, vectorRepresentation_eq_ofWeights h⟩, fun ⟨hq, h⟩ => ?_⟩
  obtain ⟨d', hd'⟩ := exists_isVector ε N q (hq ▸ d.hq) (hq ▸ d.hz) hε
  rw [vectorRepresentation_eq_ofWeights hd'] at h
  refine isVector_of_eq hd' hq (funext₂ fun a b => funext₂ fun c e => ?_) (funext₂ fun a b => ?_)
    (funext₂ fun a b => ?_)
  · exact congrArg (fun M => M.weight .crossPos ![a, b] ![c, e]) h.symm
  · exact congrArg (fun M => M.weight .min ![a, b] ![]) h.symm
  · exact congrArg (fun M => M.weight .max ![] ![a, b]) h.symm

/-- **The orthogonal series.** The braiding datum of the vector representation of the quantum group
of `so_N` in the proofs has the weights of the official vertex model. -/
theorem vectorRepresentation_eq_orthDatum (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    vectorRepresentation 1 N q = ofWeights (orthDatum K q hq hz N).D (orthDatum K q hq hz N).C
      (orthDatum K q hq hz N).X (datumInv (orthDatum K q hq hz N)) :=
  vectorRepresentation_eq_ofWeights (orthDatum_isVector K q hq hz N)

end Published2.Links.BMW

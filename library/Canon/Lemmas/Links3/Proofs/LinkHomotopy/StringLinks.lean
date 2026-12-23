/-
Closure, deletion of strings, moves and polygon codes of configurations and of string links.
-/
import Canon.Knot.PolygonCode
import Canon.Lemmas.LinkHomotopy.Decide.GridStep
import Canon.Lemmas.LinkHomotopy.Decide.MoveBridge
import Canon.Lemmas.LinkHomotopy.Markov.Closure

/-!
# Configurations and string links

A configuration of `Canon.Lemmas.LinkHomotopy` is a continuous string link whose different
strands are disjoint.  A smooth string link is one, and `LinkHomotopy.classEquiv` is the isomorphism
of the two groups of classes up to link homotopy.  Here the operations on configurations are
compared with those on string links.

## Main results

* `Published3.Links.configClosure_eq_closure`,
  `Published3.Links.exists_linkHomotopic_configClosure`: the closure.
* `Published3.Links.restrictHom_eq_sublinkHom`: keeping some of the strands.
* `Published3.Links.isMove_iff_exists_mem_moveSet`: the moves.
* `Published3.Links.gridCurve_eq_curve`: polygons whose vertices have natural coordinates.
-/

open DiscStringLink (openDisc centres HomotopyClass)
open LinkHomotopy

noncomputable section

namespace Published3.Links

variable {n m : ℕ}

/-- The closure of the configuration of a string link is the closure of the string link. -/
theorem configClosure_eq_closure {p : Fin n ↪ openDisc} (γ : DiscStringLink p) :
    (Config.ofDisc γ).closure = γ.closure :=
  Config.closure_ofDisc γ

/-- The closure of every configuration is link homotopic to the closure of each string link with
the same class, and there is such a string link. -/
theorem exists_linkHomotopic_configClosure {p : Fin n ↪ openDisc} (c : Config (centres p)) :
    (∃ γ : DiscStringLink p, classEquiv p (.mk γ) = .mk c) ∧
      ∀ γ : DiscStringLink p, classEquiv p (.mk γ) = .mk c →
        Knot.LinkHomotopic c.closure γ.closure := by
  refine ⟨?_, fun γ h => ?_⟩
  · obtain ⟨x, hx⟩ := (classEquiv p).surjective (.mk c)
    obtain ⟨γ, rfl⟩ := x.exists_mk_eq
    exact ⟨γ, hx⟩
  · rw [classEquiv_mk] at h
    rw [← configClosure_eq_closure]
    exact Config.linkHomotopic_closure (ConfigClass.mk_eq_mk_iff.1 h.symm)

/-- Keeping the strands picked out by an injection is the same homomorphism on classes of
configurations and on classes of string links. -/
theorem restrictHom_eq_sublinkHom {p : Fin n ↪ openDisc} (f : Fin m ↪ Fin n) :
    restrictHom f = ((classEquiv (f.trans p)).toMonoidHom.comp (HomotopyClass.sublinkHom f)).comp
      (classEquiv p).symm.toMonoidHom := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (classEquiv p).surjective x
  simp [restrictHom_classEquiv]

/-- For points on the circle of radius one half, one class of string links comes from another by a
move along the radial arcs exactly when a permutation of `moveSet` carries the one to the other. -/
theorem isMove_iff_exists_mem_moveSet {p : Fin (n + 1) ↪ openDisc} (hp : OnCircle p)
    (x x' : HomotopyClass p) :
    HomotopyClass.IsMove (fun i => radialArc (centres p i)) x x' ↔
      ∃ π ∈ moveSet hp, π (classEquiv p x) = classEquiv p x' :=
  isMove_iff hp x x'

/-- The code of a vertex with natural coordinates. -/
def vertexCode (v : Vertex) : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) := ((v.1, 0), (v.2.1, 0), (v.2.2, 0))

/-- The closed polygon through vertices with natural coordinates is the curve of their codes. -/
theorem gridCurve_eq_curve (c : List Vertex) :
    gridCurve c = Knot.PolygonCode.curve (c.map vertexCode) := by
  funext θ
  have h : ∀ k, Knot.PolygonCode.vertex (c.map vertexCode) k = vec (c.getD (k % c.length) 0) := by
    intro k
    rw [Knot.PolygonCode.vertex, List.length_map]
    rw [show (((0, 0), (0, 0), 0, 0) : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) = vertexCode 0 from rfl,
      List.getD_map]
    simp [vertexCode, Knot.PolygonCode.point, vec]
  simp only [gridCurve, closedPoly, Knot.PolygonCode.curve, h, List.length_map]

end Published3.Links

end

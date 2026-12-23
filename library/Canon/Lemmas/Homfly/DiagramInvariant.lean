/-
From a HOMFLY-PT function on oriented diagrams to a function on oriented links.
-/
import Canon.Diagram.LinkSkein
import Canon.Knot.Standard
import Canon.LinkPoly.Homfly
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.Reidemeister.Assembly

/-!
# From diagrams to links

A function on oriented diagrams that satisfies the HOMFLY-PT relations (`LinkPoly.IsHomflyPT`) is
invariant under the Reidemeister moves.  By Reidemeister's theorem its value on a diagram of a
link of the 3-sphere depends on the link only.  This file studies the resulting function on links:
it is an invariant, it is `1` on the unknot, and it satisfies the skein relation on the triples of
links which have diagrams that form a skein triple of diagrams (`Diagram.IsLinkSkeinTriple`).

## Main results

* `Diagram.PD.IsDiagramOfSphere.planarChain`: Reidemeister's theorem for oriented links of the
  3-sphere: two diagrams of equivalent oriented links are joined by relabellings and oriented
  Reidemeister moves through planar codes.
* `Homfly.exists_linkFunction_of_isHomflyPT`: a HOMFLY-PT function on diagrams gives a function
  on links whose value on a link is the value on each of its diagrams.
* `Homfly.linkSkein_of_isHomflyPT`: that function satisfies the skein relation on skein triples of
  links through diagrams.
-/

open scoped Manifold

namespace Diagram

namespace PD

/-- **Reidemeister's theorem for oriented links of the 3-sphere.**  Two oriented codes that are
diagrams of equivalent oriented links of the 3-sphere are related by a finite sequence of
relabellings and oriented Reidemeister moves, all codes of the sequence being planar. -/
theorem IsDiagramOfSphere.planarChain {k : ℕ} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (h' : P'.IsDiagramOfSphere o' K') (hK : K.Equivalent K') :
    PlanarChain ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨L, hL, hPL⟩ := h.of_equivalent hK
  exact hPL.planarChain (h'.isDiagramOf hL)

end PD

end Diagram

namespace Homfly

variable {R : Type*} [CommRing R]

/-- A function on oriented diagrams that satisfies the HOMFLY-PT relations takes the same value
on any two diagrams of equivalent oriented links of the 3-sphere. -/
theorem eq_of_isDiagramOfSphere {a : Rˣ} {z : R}
    {F : (Σ D : Diagram.PD, D.Orientation) → R} (hF : LinkPoly.IsHomflyPT a z F) {k : ℕ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {D D' : Σ D : Diagram.PD, D.Orientation} (h : D.1.IsDiagramOfSphere D.2 K)
    (h' : D'.1.IsDiagramOfSphere D'.2 K') (hK : K.Equivalent K') : F D = F D' :=
  hF.eq_of_planarChain (h.planarChain h' hK)

/-- **A HOMFLY-PT function on diagrams gives a function on links.**  If a function `F` on
oriented diagrams satisfies the HOMFLY-PT relations, then there is a function on the oriented
links of the 3-sphere with at least one component whose value on a link is the value of `F` on
each diagram of the link. -/
theorem exists_linkFunction_of_isHomflyPT {a : Rˣ} {z : R}
    {F : (Σ D : Diagram.PD, D.Orientation) → R} (hF : LinkPoly.IsHomflyPT a z F) :
    ∃ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R,
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
        (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D := by
  classical
  have hex : ∀ (n : ℕ)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      ∃ D : Σ D : Diagram.PD, D.Orientation, D.1.IsDiagramOfSphere D.2 K := fun n K => by
    obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
    exact ⟨⟨D, o⟩, hD⟩
  choose E hE using hex
  exact ⟨fun n K => F (E n K), fun n K D hD =>
    eq_of_isDiagramOfSphere hF (hE n K) hD (Knot.Link.Equivalent.refl K)⟩

/-- A function on links whose value on each link is the value, on every diagram of the link, of
one function on oriented diagrams takes the same value on equivalent links: equivalent links have
the same diagrams. -/
theorem apply_eq_of_equivalent_of_forall_isDiagramOfSphere {S : Type*}
    {F : (Σ D : Diagram.PD, D.Orientation) → S}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → S}
    (hP : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
      (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D)
    {n : ℕ} {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (hK : K.Equivalent K') : P n K = P n K' := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  rw [hP n K ⟨D, o⟩ hD, hP n K' ⟨D, o⟩ (hD.of_equivalent hK)]

section LinkFunction

variable {a : Rˣ} {z : R} {F : (Σ D : Diagram.PD, D.Orientation) → R}
  {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}

/-- The function on links whose value on each link is the value, on every diagram of the link, of
a function on oriented diagrams that satisfies the HOMFLY-PT relations, is `1` on the unknot. -/
theorem apply_unknot_of_isHomflyPT (hF : LinkPoly.IsHomflyPT a z F)
    (hP : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
      (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D) :
    P 0 Knot.unknot.toSphere = 1 := by
  let D : Diagram.PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun d => d.1.elim0, fun c => c.elim0, 1⟩
  let o : D.Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  have hD : D.IsDiagramOfSphere o (Knot.unlink 1).toSphere :=
    Diagram.PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero D o rfl
  rw [Knot.unlink_one_eq_unknot] at hD
  rw [hP 0 _ ⟨D, o⟩ hD]
  exact hF.unknot ⟨D, o⟩ rfl rfl

/-- **The skein relation through diagrams.**  The function on links whose value on each link is
the value, on every diagram of the link, of a function on oriented diagrams that satisfies the
HOMFLY-PT relations with the parameters `a` and `z`, satisfies
`a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` whenever the links `L₊`, `L₋`, `L₀` have diagrams that form a
skein triple of diagrams. -/
theorem linkSkein_of_isHomflyPT (hF : LinkPoly.IsHomflyPT a z F)
    (hP : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
      (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D)
    {n m : ℕ} {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (hT : Diagram.IsLinkSkeinTriple Kp Km K0) :
    (a : R) * P n Kp - ((a⁻¹ : Rˣ) : R) * P n Km = z * P m K0 := by
  obtain ⟨X, M, Z, hXMZ, h1, h2, h3⟩ := hT
  rw [hP n Kp X h1, hP n Km M h2, hP m K0 Z h3]
  exact hF.skein X M Z Fact.out hXMZ

/-- The value on the trivial link with `k + 1` components of the function on links given by a
function on oriented diagrams that satisfies the HOMFLY-PT relations with the parameters `a` and
`z = 1` is `(a - a⁻¹) ^ k`. -/
theorem apply_unlink_of_isHomflyPT {F : (Σ D : Diagram.PD, D.Orientation) → R}
    (hF : LinkPoly.IsHomflyPT a 1 F)
    (hP : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
      (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D) (k : ℕ) :
    P k (Knot.unlink (k + 1)).toSphere = ((a : R) - ((a⁻¹ : Rˣ) : R)) ^ k := by
  induction k with
  | zero => rw [pow_zero, Knot.unlink_one_eq_unknot, apply_unknot_of_isHomflyPT hF hP]
  | succ k ih =>
    have e := linkSkein_of_isHomflyPT hF hP (n := k) (m := k + 1)
      (Kp := (Knot.unlink (k + 1)).toSphere) (Km := (Knot.unlink (k + 1)).toSphere)
      (K0 := (Knot.unlink (k + 2)).toSphere) (Diagram.exists_isSkeinTriple_unlink k)
    rw [ih, one_mul] at e
    rw [← e, pow_succ]
    ring

end LinkFunction

end Homfly

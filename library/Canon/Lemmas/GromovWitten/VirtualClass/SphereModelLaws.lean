/-
The charts at the vertices of a fixed map without a stable curve describe all polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexExists
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexIso
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexStable
import Canon.Lemmas.GromovWitten.VirtualClass.VertexBranch
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModel
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints

/-!
# The polar maps of the charts without moduli

At the end of one cover and at a node between two covers, the vectors of the chart correspond to the
stable polar maps with root vectors.

## Main results

* `GromovWitten.VertexModel.isComplete_cover`: polynomials.
* `GromovWitten.VertexModel.isComplete_node`: sums of polynomials on the curves `z w = b`.
-/

open Function Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

namespace VertexChart

open CurveBundle

variable {ι : Type} {w : ι → ℕ}

/-- Over the one sphere with three marked points the vectors are given by their coordinates. -/
theorem bijective_trivialCoord {g n : ℕ} (hg : g = 0) (hn : n = 3) :
    Bijective (trivialCoord (g := g) (n := n) (w := w)) := by
  subst hg hn
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · obtain ⟨C, v, rfl⟩ := x.exists_mk
    obtain ⟨D, v', rfl⟩ := y.exists_mk
    obtain rfl : v = v' := h
    obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (subsingleton_moduli_zero_three.elim (.mk C) (.mk D))
    exact Total.mk_eq_mk_iff.2 ⟨e, he, rfl⟩
  · obtain ⟨C, -⟩ := exists_threePointedSphere
    exact ⟨.mk (C := C) y, rfl⟩

end VertexChart

namespace VertexModel

open VertexChart

variable {g n m r k l : ℕ}

/-- **The polynomials are all polar maps** with one pole on a sphere. -/
theorem isComplete_cover {μ : Fin 1 → ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m) (hk : k * μ 0 = m)
    (hr : r = μ 0 - 1) : (cover hg hn hm hk hr).IsComplete := by
  have hμ : 0 < μ 0 := Nat.pos_of_mul_pos_left (hk ▸ hm)
  subst hg
  refine ⟨fun x _ => ?_, fun {x P t} _ => ⟨x.proj, rfl⟩, fun ⟨j, h⟩ => h.isStable, fun ⟨j, h⟩ =>
    h.isRootVector (monic_centredPolynomial _) (natDegree_centredPolynomial _), fun hP ht => ?_,
    fun ⟨j, h⟩ ⟨j', h'⟩ => (bijective_trivialCoord rfl hn).1.eq_iff.symm.trans
      (h.exists_iso_iff h').symm, fun ⟨j, h⟩ => h.branchPoints_eq ?_⟩
  · exact exists_isPointMap (natDegree_centredPolynomial (trivialCoord x)) hμ
  · obtain ⟨a, h⟩ := exists_isPointMap_of_isStable hP ht
    obtain ⟨x : (cover rfl hn hm hk hr).bundle.Total, rfl⟩ := (bijective_trivialCoord rfl hn).2 a
    exact ⟨x, h⟩
  · rwa [natDegree_centredPolynomial]

/-- **The sums of polynomials on the curves `z w = b` are all polar maps** with two poles on spheres
with at most one node. -/
theorem isComplete_node {μ : Fin 2 → ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m) (hk : k * μ 0 = m)
    (hl : l * μ 1 = m) (hr : r = μ 0 + μ 1) : (node hg hn hm hk hl hr).IsComplete := by
  have hμ : ∀ i, 0 < μ i := Fin.forall_fin_two.2
    ⟨Nat.pos_of_mul_pos_left (hk ▸ hm), Nat.pos_of_mul_pos_left (hl ▸ hm)⟩
  subst hg
  have hb := bijective_trivialCoord (w := (ofNode rfl hn hm hk hl hr).weight) rfl hn
  refine ⟨fun x _ => ?_, fun {x P t} _ => ⟨x.proj, rfl⟩, fun ⟨j, h⟩ => h.isStable, fun ⟨j, h⟩ =>
    h.isRootVector (monic_polarPolynomial _) (natDegree_polarPolynomial _) (monic_polarPolynomial _)
      (natDegree_polarPolynomial _), fun hP ht => ?_, fun ⟨j, h⟩ ⟨j', h'⟩ =>
      hb.1.eq_iff.symm.trans (Iff.trans ⟨fun h => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
        (h.exists_iso_iff h').symm), fun ⟨j, h⟩ => h.branchPoints_eq (monic_polarPolynomial _) ?_
          (monic_polarPolynomial _) ?_⟩
  · exact exists_isNodeMap (natDegree_polarPolynomial _) (natDegree_polarPolynomial _) hμ
      (eval_zero_polarPolynomial (hμ 0) _) (eval_zero_polarPolynomial (hμ 1) _) _ _
  · obtain ⟨a, q, b, c, h⟩ := exists_isNodeMap_of_isStable hP ht
    obtain ⟨x, hx⟩ := hb.2 (Sum.elim a (Sum.elim q (Sum.elim (fun _ => b) fun _ => c)))
    refine ⟨x, ?_⟩
    simpa only [node, hx, Sum.elim_inl, Sum.elim_inr] using h
  · simp [h]
  · exact funext (Sum.rec (congrFun h1) (Sum.rec (congrFun h2) (Sum.rec (fun _ => h3) fun _ => h4)))
  · rw [natDegree_polarPolynomial]
    exact hμ 0
  · rw [natDegree_polarPolynomial]
    exact hμ 1

end VertexModel

end GromovWitten

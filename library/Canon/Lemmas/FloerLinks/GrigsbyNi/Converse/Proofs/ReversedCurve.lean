/-
Lemmas only: a lattice curve run backwards gives the reversed link.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.KnotEnd

/-!
# The lattice curve run backwards

A lattice curve `next` run backwards is the lattice curve `next⁻¹`; its chain changes its sign,
and it lies in the class of the reversed link, both in space and in the sphere.

## Main results

* `Diagram.polygonLoop_comp_neg`: the closed path through the vertices in the opposite order.
* `Grid.Cubical.IsCurve.inv`, `Grid.Cubical.IsCurve.curveChain_inv`.
* `FloerLinks.Detection.HasCurveClass.reverse`.
* `FloerLinks.Lattice.IsCurveOf.reverse`.
-/

open scoped Manifold InnerProductSpace
open Grid.Cubical PolyLink
open Metric (sphere)

namespace Diagram

variable {n : ℕ}

/-- The closed path through the vertices in the opposite order is the path run backwards. -/
theorem polygonRun_comp_neg (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    polygonRun (fun r => w (-r)) t = polygonRun w (-t) := by
  have hs : ⌊((-⌊t⌋ - 1 : ℤ) : ℝ)⌋ = -⌊t⌋ - 1 := Int.floor_intCast _
  have he : polygonEdgeAt n ((-⌊t⌋ - 1 : ℤ) : ℝ) + 1 = -polygonEdgeAt n t := by
    rw [← polygonEdgeAt_add_one]
    refine eq_neg_of_add_eq_zero_left (Fin.ext ?_)
    rw [Fin.val_add, ← Int.natCast_inj, Int.natCast_mod, Nat.cast_add, polygonEdgeAt_coe,
      polygonEdgeAt_coe, Int.floor_add_one, hs]
    simp
  rw [polygonRun_of_floor_le w ((-⌊t⌋ - 1 : ℤ) : ℝ) (x := -t), polygonRun_eq, hs, he,
    eq_sub_of_add_eq he, ← AffineMap.lineMap_apply_one_sub, neg_add']
  · congr 1
    push_cast [Int.fract]
    ring
  all_goals
    rw [hs]
    push_cast
    linarith [Int.floor_le t, Int.lt_floor_add_one t]

/-- The closed path of period `2π` through the vertices in the opposite order is the path run
backwards. -/
theorem polygonLoop_comp_neg (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    polygonLoop (fun r => w (-r)) = fun θ => polygonLoop w (-θ) := funext fun θ => by
  rw [polygonLoop, polygonRun_comp_neg, polygonLoop, neg_mul, neg_div]

end Diagram

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Paths and curves near them stay near when run backwards. -/
theorem IsNear.comp_neg {p g : Fin n → ℝ → F} {ρ ε : ℝ} (h : IsNear p ρ ε g) :
    IsNear (fun i t => p i (-t)) ρ ε fun i t => g i (-t) := by
  refine ⟨fun i t => h.1 i (-t), fun i x w m hm hw => ?_⟩
  have hback : MonoRate (p i) (-w) m (-x - ρ) (-x + ρ) := fun a b ha hab hb => by
    have := hw (-b) (-a) (by linarith) (by linarith) (by linarith)
    simp only [neg_neg] at this
    rw [inner_neg_right, ← inner_neg_left, neg_sub]
    linarith
  have := h.2 i (-x) (-w) m hm hback
  rwa [inner_neg_right, ← inner_neg_left, ← deriv_comp_neg] at this

/-- The reversed link is the class of the base path run backwards. -/
theorem NearIso.reverse {p : Fin n → ℝ → F} {L : Link 𝓘(ℝ, F) F n} (h : NearIso p L) :
    NearIso (fun i t => p i (-t)) L.reverse := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := h
  refine ⟨ρ, hρ, ε, hε, fun L' hL' => ?_⟩
  have hnear : IsNear p ρ ε L'.reverse := by
    have hg : (fun i t => L' i (-t)) = ⇑L'.reverse :=
      funext₂ fun i t => by simp [Link.reverse, Link.flip]
    have := hL'.comp_neg
    simp only [neg_neg] at this
    rwa [hg] at this
  simpa using (H _ hnear).reverse

end Knot

namespace Grid.Cubical

variable {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- The curve run backwards is a curve. -/
theorem IsCurve.inv (h : IsCurve S next) : IsCurve S next⁻¹ where
  mem v := by simpa using (h.mem (next⁻¹ v)).symm
  adjacent v hv := by
    simpa using (h.adjacent (next⁻¹ v) ((h.mem (next⁻¹ v)).2 (by simpa using hv))).symm
  not_back v hv e := h.not_back v hv <| by
    conv_lhs => rw [← e]
    simp

/-- The chain of the curve run backwards has the opposite sign. -/
theorem IsCurve.curveChain_inv (h : IsCurve S next) (u v : Vertex) :
    curveChain S next⁻¹ u v = -curveChain S next u v := by
  have key : ∀ a b, (a ∈ S ∧ next⁻¹ a = b) ↔ b ∈ S ∧ next b = a := fun a b => by
    rw [Equiv.Perm.inv_eq_iff_eq, eq_comm, and_congr_left_iff]
    rintro rfl
    exact (h.mem b).symm
  simp only [curveChain, key, neg_sub]

end Grid.Cubical

namespace FloerLinks.Detection

variable {l : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {L : Knot.Link 𝓘(ℝ, R3) R3 l}

/-- The curve run backwards is in the class of the reversed link. -/
theorem HasCurveClass.reverse (h : HasCurveClass S next L) :
    HasCurveClass S next⁻¹ L.reverse := by
  obtain ⟨m, u, hu, hinj, hadj, hm, hS, hnext, hL⟩ := h.exists_nearIso
  refine hasCurveClass_of_nearIso (u := fun i r => u i (-r))
    (fun i j r r' => hu i j (-r) (-r')) (fun i => (hinj i).comp neg_injective)
    (fun i r => ?_) hm (fun v => ?_) (fun i r => ?_) ?_
  · simpa using (hadj i (-(r + 1))).symm
  · exact (hS v).trans (exists_congr fun i => (Equiv.neg _).exists_congr_left.trans (by simp))
  · rw [Equiv.Perm.inv_eq_iff_eq, hnext]
    simp
  · simp only [Diagram.polygonLoop_comp_neg fun r => latticePoint (u _ r)]
    exact hL.reverse

end FloerLinks.Detection

namespace FloerLinks.Lattice

/-- The curve run backwards is a curve of the reversed link. -/
theorem IsCurveOf.reverse {l : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {S : Finset Vertex}
    {next : Equiv.Perm Vertex} (h : IsCurveOf K S next) : IsCurveOf K.reverse S next⁻¹ := by
  obtain ⟨L₀, hiso, hclass⟩ := h
  exact ⟨L₀.reverse, Knot.Link.toSphere_reverse L₀ ▸ hiso.reverse, hclass.reverse⟩

end FloerLinks.Lattice

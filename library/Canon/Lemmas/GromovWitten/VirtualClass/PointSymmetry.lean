/-
Symmetries of the charts at the vertices without moduli.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.VertexSymmetry

/-!
# Symmetries of the vertices without moduli

At the end of one cover the polar maps are polynomials, and at a node between two covers they are
sums of two polynomials on the curve `z w = b`.  When the coordinates of the spheres are multiplied
by roots of unity, so are the root vectors, and the polynomials get other coefficients.  At a node
the two covers can be exchanged.

## Main results

* `GromovWitten.VertexModel.hasSymmetry_cover`: the end of one cover.
* `GromovWitten.VertexModel.hasSymmetry_node`: a node between two covers.
-/

open Function Set OnePoint Manifold StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint Polynomial
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

/-- A polynomial whose roots are multiplied by a root of unity. -/
theorem eval_scaleRoots {Q : ℂ[X]} {c : Circle} (h : c ^ Q.natDegree = 1) (z : ℂ) :
    (Q.scaleRoots c).eval z = Q.eval (((c⁻¹ : Circle) : ℂ) * z) := by
  have := scaleRoots_eval_mul Q (((c⁻¹ : Circle) : ℂ) * z) c
  rwa [← Circle.coe_pow, h, Circle.coe_one, one_mul, Circle.coe_inv,
    mul_inv_cancel_left₀ c.coe_ne_zero] at this

/-- **A root of unity at the end of a cover** multiplies the roots of the polynomial and the root
vector. -/
theorem IsPointMap.turn {μ : Fin 1 → ℕ} {Q : ℂ[X]} {P : PolarMap μ} {t : Fin 1 → ℂ}
    {j : OnePoint ℂ → P.curve.carrier} (h : IsPointMap Q P t j) {c : Circle}
    (hc : c ^ Q.natDegree = 1) :
    IsPointMap (Q.scaleRoots c) P (fun k => c * t k) (j ∘ FixedMaps.turn c⁻¹) where
  mdifferentiable := h.mdifferentiable.comp (mdifferentiable_turn _)
  bijective := h.bijective.comp (bijective_turn _)
  nodes := h.nodes
  toFun_apply z := by rw [comp_apply, turn_coe, h.toFun_apply, eval_scaleRoots hc]
  mark := h.mark
  vector := (congrArg _ h.vector).trans (curveDeriv_turn_inv_sphereInv h.mdifferentiable c).symm

variable {μ μ' : Fin 2 → ℕ} {p q : ℂ[X]} {b c : ℂ} {P : PolarMap μ} {t : Fin 2 → ℂ}
  {j : Fin 2 → OnePoint ℂ → P.curve.carrier}

/-- **Roots of unity at a node between two covers** multiply the roots of the polynomials, the
number `b` and the root vectors. -/
theorem IsNodeMap.turn (h : IsNodeMap p q b c P t j) {ζ : Fin 2 → Circle}
    (hp : ζ 0 ^ p.natDegree = 1) (hq : ζ 1 ^ q.natDegree = 1) :
    IsNodeMap (p.scaleRoots (ζ 0)) (q.scaleRoots (ζ 1)) (ζ 0 * ζ 1 * b) c P (fun k => ζ k * t k)
      fun k => j k ∘ FixedMaps.turn (ζ k)⁻¹ where
  mdifferentiable k := (h.mdifferentiable k).comp (mdifferentiable_turn _)
  injective k := (h.injective k).comp (bijective_turn _).injective
  exists_apply_eq y := by
    obtain ⟨k, x, rfl⟩ := h.exists_apply_eq y
    exact ⟨k, FixedMaps.turn (ζ k) x, congrArg (j k) (turn_inv_turn _ x)⟩
  apply_eq_iff x y := by
    have h1 : FixedMaps.turn (ζ 0) (OnePoint.map (b * ·) (sphereInv (FixedMaps.turn (ζ 1)⁻¹ y))) =
        OnePoint.map (ζ 0 * ζ 1 * b * ·) (sphereInv y) := by
      rw [← turn_inv_sphereInv, inv_inv]
      induction sphereInv y using OnePoint.rec with
      | infty => rfl
      | coe w =>
        rw [turn_coe, OnePoint.map_some, turn_coe, OnePoint.map_some]
        ring_nf
    refine (h.apply_eq_iff _ _).trans (and_congr (by simp) ?_)
    rw [← h1, ← (bijective_turn (ζ 0)).injective.eq_iff, turn_turn_inv]
  mem_nodePairs e := by
    refine (h.mem_nodePairs e).trans (and_congr (by simp) ?_)
    simp
  toFun_left z hz := by
    rw [comp_apply, turn_coe, h.toFun_left _ fun hb => mul_ne_zero (Circle.coe_ne_zero _)
      (hz (by simpa using hb)), eval_scaleRoots hp, eval_scaleRoots hq]
    have h0 := (ζ 0).coe_ne_zero
    have h1 := (ζ 1).coe_ne_zero
    rw [Circle.coe_inv, Circle.coe_inv]
    congr 3
    field_simp
  toFun_right w hw := by
    rw [comp_apply, turn_coe, h.toFun_right _ fun hb => mul_ne_zero (Circle.coe_ne_zero _)
      (hw (by simpa using hb)), eval_scaleRoots hp, eval_scaleRoots hq]
    have h0 := (ζ 0).coe_ne_zero
    have h1 := (ζ 1).coe_ne_zero
    rw [Circle.coe_inv, Circle.coe_inv]
    congr 3
    field_simp
  mark k := h.mark k
  vector k := (congrArg _ (h.vector k)).trans
    (curveDeriv_turn_inv_sphereInv (h.mdifferentiable k) _).symm

/-- **The exchange of the two covers** at a node. -/
theorem IsNodeMap.swap (h : IsNodeMap p q b c P t j) (hμ : ∀ i, μ' (Equiv.swap 0 1 i) = μ i) :
    IsNodeMap q p b c (P.relabel hμ) (fun k => t (Equiv.swap 0 1 k)) fun k =>
      j (Equiv.swap 0 1 k) where
  mdifferentiable k := h.mdifferentiable _
  injective k := h.injective _
  exists_apply_eq y := by
    obtain ⟨k, x, rfl⟩ := h.exists_apply_eq y
    exact ⟨Equiv.swap 0 1 k, x, by rw [Equiv.swap_apply_self]⟩
  apply_eq_iff x y := by
    have key : b ≠ 0 → ∀ {x y : OnePoint ℂ}, x = OnePoint.map (b * ·) (sphereInv y) →
        y = OnePoint.map (b * ·) (sphereInv x) := by
      rintro hb x y rfl
      induction y using OnePoint.rec with
      | infty => simp
      | coe w =>
        rcases eq_or_ne w 0 with rfl | hw
        · simp
        · simp [sphereInv_coe_of_ne, hw, hb, mul_left_comm b]
    exact eq_comm.trans ((h.apply_eq_iff y x).trans (and_congr_right fun hb => ⟨key hb, key hb⟩))
  mem_nodePairs e := (h.mem_nodePairs e).trans (and_congr_right' (Eq.congr_right Sym2.eq_swap))
  toFun_left z hz := by
    rw [Equiv.swap_apply_left, add_comm (q.eval z)]
    exact h.toFun_right z hz
  toFun_right w hw := by
    rw [Equiv.swap_apply_right, add_comm (q.eval _)]
    exact h.toFun_left w hw
  mark k := h.mark _
  vector k := h.vector _

/-- The vectors of a trivial bundle with given coordinates, continuously in these. -/
theorem VertexChart.exists_trivialCoord_eq {g n : ℕ} (hg : 2 < 2 * g + n) {ι : Type} (w : ι → ℕ) :
    ∃ s : C(ι → ℂ, (CurveBundle.trivial g n w).Total), ∀ y, trivialCoord (s y) = y := by
  obtain ⟨C, -⟩ := exists_mk_eq (nonempty_moduli hg).some
  obtain ⟨F, f, P, r, hN, -⟩ := exists_coverDiscs C 0
  have hF : ∃ f P r, F.Normalises f P r := ⟨f, P, r, hN⟩
  exact ⟨⟨fun y => CurveBundle.Total.ofFrame _ F hF (0, y),
    (CurveBundle.Total.continuousOn_ofFrame F hF).comp_continuous (by fun_prop) fun y =>
      ⟨⟨mem_univ _, by simp⟩, mem_univ _⟩⟩, fun y => rfl⟩

namespace VertexModel

variable {g n r g' n' r' m k k' l l' : ℕ} {hg : g = 0} {hn : n = 3} {hm : 0 < m} {hg' : g' = 0}
  {hn' : n' = 3} {hm' : 0 < m}

/-- **The symmetries at the end of one cover.** -/
theorem hasSymmetry_cover {μ μ' : Fin 1 → ℕ} {hk : k * μ 0 = m} {hr : r = μ 0 - 1}
    {hk' : k' * μ' 0 = m} {hr' : r' = μ' 0 - 1} {σ : Fin 1 ≃ Fin 1} (hσ : ∀ i, μ' (σ i) = μ i)
    {ζ : Fin 1 → Circle} (hζ : ∀ i, ζ i ^ μ i = 1) : (cover hg hn hm hk hr).HasSymmetry
      (cover hg' hn' hm' hk' hr') hσ fun i => ζ i := by
  obtain rfl : μ = μ' := funext fun i => by rw [← hσ, Subsingleton.elim (σ i) i]
  obtain rfl : σ = .refl _ := Subsingleton.elim _ _
  obtain ⟨s, hs⟩ := VertexChart.exists_trivialCoord_eq (g := g') (n := n') (by omega)
    fun j : Fin (μ 0 - 1) => k' * (μ 0 - j)
  refine ⟨s.comp ((⟨fun a j => (ζ 0 : ℂ) ^ (μ 0 - j) * a j, by fun_prop⟩ :
    C(Fin (μ 0 - 1) → ℂ, Fin (μ 0 - 1) → ℂ)).comp VertexChart.trivialCoord),
      fun {x P t} ⟨j, h⟩ => ⟨j ∘ turn (ζ 0)⁻¹, ?_⟩⟩
  have h1 := h.turn (c := ζ 0) (by rw [natDegree_centredPolynomial, hζ])
  rw [scaleRoots_centredPolynomial] at h1
  exact (congrArg₂ (fun a u => IsPointMap (centredPolynomial (μ 0) a) P u _) (hs _)
    (funext fun i => by rw [Subsingleton.elim i 0] : (fun i => (ζ i : ℂ) * t i) = _)).mpr h1

/-- The polar maps of a vector with given coordinates. -/
theorem isMap_node {μ : Fin 2 → ℕ} {hk : k * μ 0 = m} {hl : l * μ 1 = m} {hr : r = μ 0 + μ 1} {P t}
    {x : (node hg hn hm hk hl hr).bundle.Total}
    {y : Fin (μ 0 - 1) ⊕ Fin (μ 1 - 1) ⊕ Unit ⊕ Unit → ℂ}
    (hx : VertexChart.trivialCoord x = y)
    (h : ∃ j, IsNodeMap (polarPolynomial (μ 0) fun i => y (.inl i))
      (polarPolynomial (μ 1) fun i => y (.inr (.inl i))) (y (.inr (.inr (.inl ()))))
      (y (.inr (.inr (.inr ())))) P t j) : (node hg hn hm hk hl hr).IsMap x P t := by
  subst hx
  exact h

/-- **The symmetries at a node between two covers.** -/
theorem hasSymmetry_node {μ μ' : Fin 2 → ℕ} {hk : k * μ 0 = m} {hl : l * μ 1 = m}
    {hr : r = μ 0 + μ 1} {hk' : k' * μ' 0 = m} {hl' : l' * μ' 1 = m} {hr' : r' = μ' 0 + μ' 1}
    {σ : Fin 2 ≃ Fin 2} (hσ : ∀ i, μ' (σ i) = μ i) {ζ : Fin 2 → Circle}
    (hζ : ∀ i, ζ i ^ μ i = 1) : (node hg hn hm hk hl hr).HasSymmetry
      (node hg' hn' hm' hk' hl' hr') hσ fun i => ζ i := by
  obtain ⟨s, hs⟩ := VertexChart.exists_trivialCoord_eq (g := g') (n := n') (by omega)
    (VertexChart.nodeWeight m (μ' 0) (μ' 1) k' l')
  have hσ' : ∀ σ : Fin 2 ≃ Fin 2, σ = .refl _ ∨ σ = .swap 0 1 := by decide
  obtain rfl | rfl := hσ' σ
  · obtain rfl : μ = μ' := funext fun i => (hσ i).symm
    let A : C(Fin (μ 0 - 1) ⊕ Fin (μ 1 - 1) ⊕ Unit ⊕ Unit → ℂ,
        Fin (μ 0 - 1) ⊕ Fin (μ 1 - 1) ⊕ Unit ⊕ Unit → ℂ) :=
      ⟨fun y => Sum.elim (fun j => (ζ 0 : ℂ) ^ (μ 0 - (j.1 + 1)) * y (.inl j)) (Sum.elim
        (fun j => (ζ 1 : ℂ) ^ (μ 1 - (j.1 + 1)) * y (.inr (.inl j)))
        (Sum.elim (fun _ => ζ 0 * ζ 1 * y (.inr (.inr (.inl ())))) fun _ =>
          y (.inr (.inr (.inr ()))))), continuous_pi <| by
            rintro (j | j | j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop⟩
    refine ⟨s.comp (A.comp VertexChart.trivialCoord), fun {x P t} ⟨j, h⟩ => isMap_node (hs _) ?_⟩
    have h1 := h.turn (ζ := ζ) (by rw [natDegree_polarPolynomial, hζ])
      (by rw [natDegree_polarPolynomial, hζ])
    rw [scaleRoots_polarPolynomial, scaleRoots_polarPolynomial] at h1
    exact ⟨_, h1⟩
  · obtain rfl : μ' = ![μ 1, μ 0] := funext (Fin.forall_fin_two.2 ⟨hσ 1, hσ 0⟩)
    let A : C(Fin (μ 0 - 1) ⊕ Fin (μ 1 - 1) ⊕ Unit ⊕ Unit → ℂ,
        Fin (μ 1 - 1) ⊕ Fin (μ 0 - 1) ⊕ Unit ⊕ Unit → ℂ) :=
      ⟨fun y => Sum.elim (fun j => (ζ 1 : ℂ) ^ (μ 1 - (j.1 + 1)) * y (.inr (.inl j))) (Sum.elim
        (fun j => (ζ 0 : ℂ) ^ (μ 0 - (j.1 + 1)) * y (.inl j))
        (Sum.elim (fun _ => ζ 0 * ζ 1 * y (.inr (.inr (.inl ())))) fun _ =>
          y (.inr (.inr (.inr ()))))), continuous_pi <| by
            rintro (j | j | j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop⟩
    refine ⟨s.comp (A.comp VertexChart.trivialCoord), fun {x P t} ⟨j, h⟩ => isMap_node (hs _) ?_⟩
    have h1 := (h.turn (ζ := ζ) (by rw [natDegree_polarPolynomial, hζ])
      (by rw [natDegree_polarPolynomial, hζ])).swap hσ
    rw [scaleRoots_polarPolynomial, scaleRoots_polarPolynomial] at h1
    exact ⟨_, h1⟩

end VertexModel

end GromovWitten

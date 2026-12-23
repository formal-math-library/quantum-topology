/-
Quasiconvex free subgroups of the groups of closed hyperbolic 3-manifolds, and largeness.
-/
import Canon.GroupTheory.LargeGroup
import Canon.GroupTheory.VirtualRetract
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.IndependentPair
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# A quasiconvex free subgroup of rank two

High powers of two loxodromic elements with different ends play ping-pong: the path of orbit
points of a reduced word is a chain with long steps and small turns, hence a quasi-geodesic, and
the free subgroup that they generate is quasiconvex.

## Main results

* `Hyperbolic.exists_free_subgroup_segments`: the free subgroup with a nearly convex orbit.
* `Hyperbolic.CompleteStructure.exists_free_quasiconvex_subgroup`: a closed hyperbolic 3-manifold
  group has a quasiconvex free subgroup of rank two.
* `Hyperbolic.CompleteStructure.isLarge_of_isVirtualRetract`: if its quasiconvex subgroups are
  virtual retracts, the group is large.
-/

open Metric.FourPoint Set

namespace Hyperbolic

variable {G : Type*} [Group G] (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace}

/-- The Gromov product at an orbit point of two translates by group elements. -/
theorem product_orbit_eq (p u v : G) :
    product (φ p o) (φ (p * u) o) (φ (p * v) o) = product o (φ u o) (φ v o) := by
  have h : ∀ q : G, φ (p * q) o = φ p (φ q o) := fun q => by
    rw [map_mul, IsometryEquiv.mul_apply]
  simp only [product, h, IsometryEquiv.dist_eq]

/-- Letters that move `o` far, with bounded turns between letters that do not cancel, generate a
free group whose orbit is nearly convex. -/
theorem exists_free_subgroup_segments_of_letters (w : Fin 2 → G) {E : ℝ} (hE : 0 ≤ E)
    (hlong : ∀ x : Fin 2 × Bool, 2 * E + 7 ≤ dist o (φ (cond x.2 (w x.1) (w x.1)⁻¹) o))
    (hturn : ∀ x y : Fin 2 × Bool, x ≠ y → product o (φ (cond x.2 (w x.1) (w x.1)⁻¹) o)
      (φ (cond y.2 (w y.1) (w y.1)⁻¹) o) ≤ E) :
    Function.Injective (FreeGroup.lift w) ∧ ∃ K : ℝ, ∀ a ∈ (FreeGroup.lift w).range,
      ∀ b ∈ (FreeGroup.lift w).range, ∀ f : ℝ → UpperHalfSpace, f 0 = φ a o →
        f (dist (φ a o) (φ b o)) = φ b o →
        (∀ s ∈ Icc 0 (dist (φ a o) (φ b o)), ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)),
          dist (f s) (f t) = |s - t|) →
        ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)), ∃ h ∈ (FreeGroup.lift w).range,
          dist (f t) (φ h o) ≤ K := by
  -- the orbit chain of a word
  let ℓ : Fin 2 × Bool → G := fun x => cond x.2 (w x.1) (w x.1)⁻¹
  let pre : List (Fin 2 × Bool) → ℕ → G := fun L i => ((L.take i).map ℓ).prod
  have hpre : ∀ L i, pre L i ∈ (FreeGroup.lift w).range := fun L i =>
    ⟨FreeGroup.mk (L.take i), FreeGroup.lift_mk⟩
  have hstepeq : ∀ (L : List (Fin 2 × Bool)) (i : ℕ) (hi : i < L.length),
      pre L (i + 1) = pre L i * ℓ (L[i]) := fun L i hi => by
    simp only [pre]
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.prod_append]
    simp
  have hstep : ∀ (L : List (Fin 2 × Bool)) (c : G) (i : ℕ) (hi : i < L.length),
      dist (φ (c * pre L i) o) (φ (c * pre L (i + 1)) o) = dist o (φ (ℓ L[i]) o) := by
    intro L c i hi
    rw [Group.dist_orbit_eq, hstepeq L i hi]
    congr 3
    group
  have hchain : ∀ (L : List (Fin 2 × Bool)), FreeGroup.IsReduced L → ∀ (c : G) (i j : ℕ),
      i ≤ j → j ≤ L.length →
      ((j - i : ℕ) : ℝ) ≤ dist (φ (c * pre L i) o) (φ (c * pre L j) o) := by
    intro L hL c i j hij hj
    refine le_dist_of_long_steps dist_add_dist_le_max (by norm_num) (M := 2 * E + 7) (E := E)
      (by linarith) hE (c := fun i => φ (c * pre L i) o) (n := L.length) (fun i hi => ?_)
      (fun i hi => ?_) hij hj
    · rw [hstep L c i hi]
      exact hlong _
    · have hne : ((L[i]).1, !(L[i]).2) ≠ L[i + 1] := by
        have h := List.isChain_iff_getElem.1 hL i hi
        intro heq
        rcases hi' : L[i + 1] with ⟨y, t⟩
        rw [hi'] at heq h
        simp only [Prod.mk.injEq] at heq
        have := h heq.1
        simp [this] at heq
      have e1 : cond (!(L[i]).2) (w (L[i]).1) (w (L[i]).1)⁻¹ = (ℓ L[i])⁻¹ := by
        simp only [ℓ]
        cases (L[i]).2 <;> simp
      have h := hturn _ _ hne
      rw [e1, ← product_orbit_eq φ (c * pre L (i + 1))] at h
      have e3 : c * pre L (i + 1) * (ℓ L[i])⁻¹ = c * pre L i := by
        rw [hstepeq L i (by omega)]; group
      have e4 : c * pre L (i + 1) * ℓ L[i + 1] = c * pre L (i + 2) := by
        rw [hstepeq L (i + 1) hi, mul_assoc]
      rw [e3, e4] at h
      exact h
  have hlift : ∀ x : FreeGroup (Fin 2), FreeGroup.lift w x = pre x.toWord x.toWord.length := by
    intro x
    conv_lhs => rw [← FreeGroup.mk_toWord (x := x), FreeGroup.lift_mk]
    simp only [pre, ℓ, List.take_length]
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, ?_⟩
  · have h := hchain x.toWord FreeGroup.isReduced_toWord 1 0 x.toWord.length (Nat.zero_le _) le_rfl
    rw [← hlift, hx] at h
    simp [pre] at h
    exact h
  obtain ⟨S, hS⟩ := (Set.finite_range fun x => dist o (φ (ℓ x) o)).bddAbove
  obtain ⟨R, hR⟩ := exists_segment_near_chain dist_add_dist_le_max (by norm_num : (0 : ℝ) ≤ 6)
    (fun a b => (exists_segment a b).imp fun f hf =>
      ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩) S (L := 1) (C := 0) zero_le_one
  refine ⟨R, ?_⟩
  rintro a ha b hb f hf0 hf1 hf t ht
  obtain ⟨x, hx⟩ := mul_mem (inv_mem ha) hb
  set L := x.toWord with hL
  have e0 : a * pre L 0 = a := by simp [pre]
  have e1 : a * pre L L.length = b := by rw [hL, ← hlift, hx, mul_inv_cancel_left]
  obtain ⟨i, -, hi⟩ := hR L.length (fun i => φ (a * pre L i) o)
    (fun i hi => (hstep L a i hi).trans_le (hS ⟨L[i], rfl⟩))
    (fun i j hij hj => by simpa using hchain L FreeGroup.isReduced_toWord a i j hij hj)
    f (by simp [e0, hf0]) (by simp [e0, e1, hf1]) (by simpa [e0, e1] using hf) t
    (by simpa [e0, e1] using ht)
  exact ⟨a * pre L i, mul_mem ha (hpre L i), hi⟩

/-- A cobounded free discrete group has a free subgroup of rank two with a nearly convex
orbit. -/
theorem exists_free_subgroup_segments {D : ℝ} (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) :
    ∃ w : Fin 2 → G, Function.Injective (FreeGroup.lift w) ∧
      ∃ K : ℝ, ∀ a ∈ (FreeGroup.lift w).range, ∀ b ∈ (FreeGroup.lift w).range,
        ∀ f : ℝ → UpperHalfSpace, f 0 = φ a o → f (dist (φ a o) (φ b o)) = φ b o →
        (∀ s ∈ Icc 0 (dist (φ a o) (φ b o)), ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)),
          dist (f s) (f t) = |s - t|) →
        ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)), ∃ h ∈ (FreeGroup.lift w).range,
          dist (f t) (φ h o) ≤ K := by
  obtain ⟨a, b, E, hE, h⟩ := exists_independent_pair φ hD hfin hfree
  obtain ⟨n, hlong, hturn⟩ := h (2 * E + 7)
  exact ⟨fun i => ![a, b] i ^ n,
    exists_free_subgroup_segments_of_letters φ _ hE hlong hturn⟩

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (S : CompleteStructure X)

/-- The group of a closed hyperbolic 3-manifold has a free subgroup of rank two that is
quasiconvex for every finite generating set. -/
theorem exists_free_quasiconvex_subgroup {G : Type*} [Group G] (e : G ≃* S.Γ) :
    ∃ H : Subgroup G, Nonempty (FreeGroup (Fin 2) ≃* H) ∧
      ∀ T : Set G, T.Finite → Subgroup.closure T = ⊤ → H.IsQuasiconvex T := by
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le o
  obtain ⟨w, hinj, K, hK⟩ := exists_free_subgroup_segments (S.Γ.subtype.comp e.toMonoidHom)
    (o := o) (D := D)
    (fun p => let ⟨g, hg⟩ := hD p; ⟨e.symm g, by simpa using hg⟩)
    (fun r => ((S.finite_dist_orbit_le o r).preimage e.injective.injOn).subset fun g hg => hg)
    (fun g p h => e.injective ((Subtype.ext (S.free _ (e g).2 p h)).trans (map_one e).symm))
  exact ⟨_, ⟨MonoidHom.ofInjective hinj⟩, fun T hT hgen =>
    S.isQuasiconvex_of_orbit e hT hgen (o := o) (K := K) hK⟩

include S in
/-- If each quasiconvex subgroup of the fundamental group of a closed hyperbolic 3-manifold is a
virtual retract, the group is large. -/
theorem isLarge_of_isVirtualRetract (x : X) {T : Set (FundamentalGroup X x)} (hT : T.Finite)
    (hgen : Subgroup.closure T = ⊤)
    (hret : ∀ H : Subgroup (FundamentalGroup X x), H.IsQuasiconvex T → H.IsVirtualRetract) :
    Group.IsLarge (FundamentalGroup X x) := by
  obtain ⟨e⟩ := S.nonempty_mulEquiv_fundamentalGroup x
  obtain ⟨H, ⟨i⟩, hH⟩ := S.exists_free_quasiconvex_subgroup e
  obtain ⟨K, hA, r, hfi, hr⟩ := hret H (hH T hT hgen)
  refine ⟨K, i.symm.toMonoidHom.comp r, hfi, fun y => ⟨Subgroup.inclusion hA (i y), ?_⟩⟩
  simp [hr]

end CompleteStructure

end Hyperbolic

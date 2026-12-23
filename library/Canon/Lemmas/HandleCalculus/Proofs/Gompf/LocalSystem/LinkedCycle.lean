/-
Minimal cycles of triangles on which two given cochains are odd.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.LinkCochain

/-!
# Minimal cycles of triangles in a connected region

Let a connected open set of a closed four-manifold be given, and a triangulation which is fine in
comparison with it.  Any two triangles there lie on a minimal cycle of triangles close to the set.
Hence, if each of two cochains is odd on some cycle there, then some minimal cycle is odd on both.
This is applied to a cochain `o` of triangles and to the cup product of two integral cocycles.

## Main definitions

* `HandleCalculus.Gompf.trianglesIn`: the cycles of triangles in a set.

## Main results

* `HandleCalculus.Gompf.exists_isMinimalCycle_linked`: a minimal cycle on which both are odd.
-/

open Finsupp Set Filter Topology
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open HandleCalculus.Wall (ClosedFour)
open SpineCalculus.Singular (ofSimplices)
open Canon (SingularSimplex TwistedChains EdgeTwist chainBoundary twistedWithin)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Gompf

section

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- The boundary of a tetrahedron is a cycle. -/
theorem boundary_vecMul_incidence (τ : T.Simplex 3) :
    (fun s : T.Simplex 2 => if s.1 ⊆ τ.1 then (1 : ZMod 2) else 0) ᵥ* incidence T = 0 := by
  have h : ⇑((constantSystem X).simplexBdry T 2 (single τ 1)) =
      fun s : T.Simplex 2 => if s.1 ⊆ τ.1 then (1 : ZMod 2) else 0 :=
    funext fun s => simplexBdry_single_apply τ 1 s
  rw [← h, ← simplexBdry_constantSystem, SpineCalculus.Singular.LocalSystem.simplexBdry_simplexBdry]
  rfl

/-- Simplices with a common vertex meet. -/
theorem simplex_inter_nonempty [Nonempty X] {s t : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    (h : (t ∩ s).Nonempty) : (T.simplex t ∩ T.simplex s).Nonempty := by
  obtain ⟨x, hx⟩ := EulerVect.exists_carrier_eq
    ((T.complex.isRelLowerSet_faces hs).2 Finset.inter_subset_right h)
  exact ⟨x, mem_simplex_iff_carrier_subset.2 (hx.trans_subset Finset.inter_subset_left),
    mem_simplex_iff_carrier_subset.2 (hx.trans_subset Finset.inter_subset_right)⟩

/-- The cycles modulo two of triangles in a given set. -/
def trianglesIn (T : TriangulationB X) (W : Set X) :
    Submodule (ZMod 2) (T.Simplex 2 → ZMod 2) where
  carrier := {x | x ᵥ* incidence T = 0 ∧ ∀ s, x s ≠ 0 → T.simplex s.1 ⊆ W}
  zero_mem' := ⟨Matrix.zero_vecMul _, fun s h => absurd rfl h⟩
  add_mem' {x y} hx hy := ⟨by rw [Matrix.add_vecMul, hx.1, hy.1, add_zero], fun s h => by
    by_cases hs : x s = 0
    · exact hy.2 s fun hs' => h (by rw [Pi.add_apply, hs, hs', add_zero])
    · exact hx.2 s hs⟩
  smul_mem' u x hx := ⟨by rw [Matrix.smul_vecMul, hx.1, smul_zero],
    fun s h => hx.2 s fun hs => h (by rw [Pi.smul_apply, hs, smul_zero])⟩

end

variable {N : ClosedFour} {T : TriangulationB N.carrier}

/-- **A minimal cycle on which two cochains are odd.**  Let `C`, `A`, `W` and `R` be sets of a
four-manifold such that each simplex which meets one of them lies in the next one, and let `A` be
connected and open.  Let `ξ` and `η` be integral cocycles on `R` whose cup product is odd on a
singular cycle in `C`, and let the cochain `o` be odd on a cycle of triangles in `A`.  Then there is
a minimal cycle of triangles with closed star in `R` on which both are odd. -/
theorem exists_isMinimalCycle_linked [Nonempty N.carrier] (hT : T.IsOfClass (𝓡∂ 4) ∞)
    {C A W R : Set N.carrier} (hA : IsOpen A) (hAc : IsPreconnected A)
    (h1 : ∀ t ∈ T.faces, (T.simplex t ∩ C).Nonempty → T.simplex t ⊆ A)
    (h2 : ∀ t ∈ T.faces, (T.simplex t ∩ A).Nonempty → T.simplex t ⊆ W)
    (h3 : ∀ t ∈ T.faces, (T.simplex t ∩ W).Nonempty → T.simplex t ⊆ R)
    {ξ η : SingularSimplex N.carrier 1 → ℤ} (hξ : ∀ σ : SingularSimplex N.carrier 2,
      range σ ⊆ R → ξ (σ.face 1) = ξ (σ.face 2) + ξ (σ.face 0))
    (hη : ∀ σ : SingularSimplex N.carrier 2,
      range σ ⊆ R → η (σ.face 1) = η (σ.face 2) + η (σ.face 0))
    {a : TwistedChains N.carrier (ZMod 2) 2} (ha : chainBoundary N.carrier (ZMod 2) 1 a = 0)
    (haC : a ∈ twistedWithin (ZMod 2) C 2) (ha1 : linearCombination (ZMod 2) (cupTwo ξ η) a = 1)
    {o y : T.Simplex 2 → ZMod 2} (hy : y ᵥ* incidence T = 0)
    (hyA : ∀ s, y s ≠ 0 → T.simplex s.1 ⊆ A) (ho : y ⬝ᵥ o ≠ 0) :
    ∃ z, IsMinimalCycle (LinearMap.ker (Matrix.vecMulLinear (incidence T))) z ∧ z ⬝ᵥ o = 1 ∧
      closedStar T (cycleBody z) ⊆ R ∧ ∑ s, z s * cupTwo ξ η s.toSingular = 1 := by
  have hAW : ∀ s : T.Simplex 2, T.simplex s.1 ⊆ A → T.simplex s.1 ⊆ W ∧
      (T.simplex s.1 ∩ A).Nonempty := fun s hs => by
    obtain ⟨x, hx⟩ := EulerVect.exists_carrier_eq (T := T) s.2.1
    have hxs := mem_simplex_iff_carrier_subset.2 hx.subset
    exact ⟨h2 _ s.2.1 ⟨x, hxs, hs hxs⟩, x, hxs, hs hxs⟩
  -- the triangles of the singular cycle
  have hsub : ∀ {s t : Finset (Fin T.numVertices)}, s ⊆ t → T.simplex s ⊆ T.simplex t :=
    fun hst x hx =>
      mem_simplex_iff_carrier_subset.2 ((mem_simplex_iff_carrier_subset.1 hx).trans hst)
  have hCA : ∀ p ∈ C, T.simplex (carrier T p) ⊆ A := fun p hp =>
    h1 _ (EulerVect.carrier_mem_faces p) ⟨p, mem_simplex_iff_carrier_subset.2 subset_rfl, hp⟩
  have hCR : closedStar T C ⊆ R := by
    rintro x ⟨t, ht, hxt, p, hp, htp⟩
    obtain ⟨q, hqt, hqp⟩ := simplex_inter_nonempty (EulerVect.carrier_mem_faces p) htp
    exact h3 t ht ⟨q, hqt, h2 t ht ⟨q, hqt, hCA p hp hqp⟩ hqt⟩
      (mem_simplex_iff_carrier_subset.2 hxt)
  obtain ⟨c, hc, hcC, w, hw, rfl⟩ := exists_eq_ofSimplices_add (T := T) (B := C) ha
    (Canon.twistedWithin_mono subset_nearNhd haC)
  have hcA : ∀ s, c s ≠ 0 → T.simplex s.1 ⊆ A := fun s hs => by
    obtain ⟨p, hp, hsp⟩ := hcC s hs
    exact (hsub hsp).trans (hCA p hp)
  rw [map_add, linearCombination_cupTwo_boundary hξ hη (Canon.twistedWithin_mono hCR hw), add_zero,
    linearCombination_ofSimplices] at ha1
  -- the minimal cycle
  have hcZ : ⇑c ∈ trianglesIn T W := ⟨(simplexBdry_constantSystem c).symm.trans (by rw [hc]; rfl),
      fun s hs => (hAW s (hcA s hs)).1⟩
  have hyZ : y ∈ trianglesIn T W := ⟨hy, fun s hs => (hAW s (hyA s hs)).1⟩
  have key : ∀ e f, y e ≠ 0 → c f ≠ 0 → ∃ x, IsMinimalCycle (trianglesIn T W) x ∧ x e ≠ 0 ∧
      x f ≠ 0 := fun e f he hf => exists_isMinimalCycle_of_isPreconnected (Z := trianglesIn T W) hT
      hA hAc (fun z hz => hz.1) (fun τ hτ => ⟨boundary_vecMul_incidence τ, fun s hs => (hsub
        (by_contra fun h => hs (if_neg h))).trans (h2 _ τ.2.1 hτ)⟩) (hAW e (hyA e he)).2
        (hAW f (hcA f hf)).2
  let oL : trianglesIn T W →ₗ[ZMod 2] ZMod 2 :=
    Fintype.linearCombination (ZMod 2) o ∘ₗ (trianglesIn T W).subtype
  let bL : trianglesIn T W →ₗ[ZMod 2] ZMod 2 :=
    Fintype.linearCombination (ZMod 2) (fun s => cupTwo ξ η s.toSingular) ∘ₗ
      (trianglesIn T W).subtype
  have hoL : oL ⟨y, hyZ⟩ ≠ 0 := ho
  have hbL : bL ⟨c, hcZ⟩ ≠ 0 := ne_of_eq_of_ne ha1 one_ne_zero
  obtain ⟨x, hx, hxo, hxb⟩ := exists_isMinimalCycle_forall_eq_one hoL hbL key
  have hx1 : IsMinimalCycle (LinearMap.ker (Matrix.vecMulLinear (incidence T))) x.1 := by
    refine ⟨LinearMap.mem_ker.2 x.2.1, hx.2.1, fun z hz hz0 hzx => hx.2.2 z ⟨?_, ?_⟩ hz0 hzx⟩
    · exact LinearMap.mem_ker.1 hz
    · exact fun s hs => x.2.2 s (hzx hs)
  refine ⟨x.1, hx1, hxo, ?_, hxb⟩
  rintro q ⟨t, ht, hqt, p, ⟨s, hs, hps⟩, htp⟩
  obtain ⟨r, hrt, hrp⟩ := simplex_inter_nonempty (EulerVect.carrier_mem_faces p) htp
  exact h3 t ht ⟨r, hrt, x.2.2 s hs (hsub hps hrp)⟩ (mem_simplex_iff_carrier_subset.2 hqt)

end HandleCalculus.Gompf

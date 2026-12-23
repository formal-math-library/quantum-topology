/-
Isometries that fix the boundary of a disc of the sphere at infinity.
-/
import Canon.Lemmas.Kleinian.Deformation.Reversing
import Canon.Lemmas.Kleinian.Gluing.CylinderPeriod
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere

/-!
# Rigidity on the boundary of a disc

An isometry of hyperbolic space, orientation-reversing or not, whose extension to the sphere at
infinity fixes the boundary of a disc pointwise and preserves the disc is the identity.

## Main results

* `Kleinian.Gluing.eq_one_of_fixes_frontier`: an isometry fixing a boundary curve and its side is
  trivial.
-/

noncomputable section

open Function Hyperbolic Set Topology
open Kleinian.Deformation
open scoped MatrixGroups ComplexConjugate OnePoint

namespace Kleinian.Gluing

/-- Three points on the boundary of a Jordan disc. -/
theorem IsJordanDisc.exists_three_mem_frontier {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) :
    ∃ a b c, a ∈ frontier U ∧ b ∈ frontier U ∧ c ∈ frontier U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨ψ, rfl⟩ := hU
  have hmem : ∀ x : ℝ, ψ ((x : ℂ) : OnePoint ℂ) ∈
      frontier (ψ '' ((↑) '' {z : ℂ | 0 < z.im})) := fun x => by
    rw [← ψ.image_frontier, Uniformisation.frontier_coe_upper]
    exact mem_image_of_mem _ (.inr ⟨_, Complex.ofReal_im x, rfl⟩)
  refine ⟨_, _, _, hmem 0, hmem 1, hmem 2, ?_, ?_, ?_⟩ <;>
    exact ψ.injective.ne (by norm_num)

/-- A Jordan disc is the interior of its closure and is not empty. -/
theorem IsJordanDisc.interior_closure {U : Set (OnePoint ℂ)} (h : IsJordanDisc U) :
    interior (closure U) = U ∧ U.Nonempty := by
  obtain ⟨ψ, rfl⟩ := h
  refine ⟨?_, ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (show (0 : ℝ) < Complex.I.im by simp))⟩⟩
  set A : Set (OnePoint ℂ) := (↑) '' {z : ℂ | 0 < z.im}
  set B : Set (OnePoint ℂ) := (↑) '' {z : ℂ | z.im < 0}
  rw [← ψ.image_closure, ← ψ.image_interior]
  congr 1
  have hA : IsOpen A :=
    OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_const Complex.continuous_im)
  have hB : IsOpen B :=
    OnePoint.isOpen_image_coe.2 (isOpen_lt Complex.continuous_im continuous_const)
  refine Subset.antisymm (fun w hw => ?_) (interior_maximal subset_closure hA)
  by_contra hwA
  have hwB : w ∈ closure B := by
    induction w using OnePoint.rec with
    | infty =>
      refine (mem_closure_iff_nhds_basis OnePoint.hasBasis_nhds_infty).2 fun s hs => ?_
      obtain ⟨R, hR⟩ := hs.2.isBounded.exists_norm_le
      let z : ℂ := ⟨0, -(|R| + 1)⟩
      refine ⟨z, mem_image_of_mem _ (show z.im < 0 by simp only [z]; linarith [abs_nonneg R]),
        Or.inl (mem_image_of_mem _ fun hz => ?_)⟩
      have := (Complex.abs_im_le_norm z).trans (hR z hz)
      simp only [z, abs_neg, abs_of_pos (show 0 < |R| + 1 by positivity)] at this
      linarith [le_abs_self R]
    | coe z =>
      have hz : z.im ≤ 0 := not_lt.1 fun h => hwA (mem_image_of_mem _ h)
      exact image_closure_subset_closure_image OnePoint.continuous_coe
        (mem_image_of_mem _ (by rwa [Complex.closure_setOfPred_im_lt]))
  obtain ⟨b, hbi, hb⟩ := mem_closure_iff.1 hwB _ isOpen_interior hw
  obtain ⟨a, haB, haA⟩ := mem_closure_iff.1 (interior_subset hbi) _ hB hb
  obtain ⟨u, hu, rfl⟩ := haA
  obtain ⟨v, hv, huv⟩ := haB
  rw [OnePoint.coe_eq_coe] at huv
  subst huv
  exact lt_asymm (show (0 : ℝ) < v.im from hu) hv

/-- A Jordan disc is not dense. -/
theorem IsJordanDisc.exterior_nonempty {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) :
    (closure U)ᶜ.Nonempty := by
  obtain ⟨ψ, rfl⟩ := hU
  refine ⟨ψ ((-Complex.I : ℂ) : OnePoint ℂ), ?_⟩
  rw [mem_compl_iff, ← ψ.image_closure, ψ.injective.mem_set_image,
    Uniformisation.closure_coe_upper]
  rintro (h | ⟨z, hz, h⟩)
  · exact OnePoint.coe_ne_infty _ h
  · rw [OnePoint.coe_injective h] at hz
    norm_num at hz

/-- A transformation that fixes three points is the identity. -/
theorem moebius_eq_one_of_fixes_three {A : SL(2, ℂ)} {a b c : OnePoint ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : moebiusAtInfinity A a = a) (hb : moebiusAtInfinity A b = b)
    (hc : moebiusAtInfinity A c = c) : moebius A = 1 := by
  obtain ⟨g, g0, g1, gi⟩ := exists_moebiusAtInfinity_three hab hac hbc
  have key : ∀ p q, moebiusAtInfinity g p = q → moebiusAtInfinity A p = p →
      moebiusAtInfinity (g * A * g⁻¹) q = q := fun p q hpq hp => by
    rw [← hpq, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hp]
  have h : moebius (g * A * g⁻¹) = 1 := by
    rcases eq_or_eq_neg_one_of_fixed (key _ _ g0 ha) (key _ _ g1 hb) (key _ _ gi hc) with e | e
    · rw [e, map_one]
    · rw [e, moebius_neg_one]
  rwa [map_mul, map_mul, map_inv, conj_eq_one_iff] at h

/-- Complex conjugation fixes only real finite points. -/
theorem im_eq_zero_of_map_conj {z : ℂ} (h : (z : OnePoint ℂ).map conj = z) : z.im = 0 := by
  rw [OnePoint.map_some, OnePoint.coe_eq_coe] at h
  exact Complex.conj_eq_iff_im.1 h

/-- Complex conjugation cannot fix the boundary of a set that it preserves, the set being open,
nonempty and not dense. -/
theorem not_reflection_fixes {V : Set (OnePoint ℂ)} (hV : IsOpen V) (hne : V.Nonempty)
    (hext : (closure V)ᶜ.Nonempty) (hmap : ∀ x ∈ V, x.map conj ∈ V)
    (hfix : ∀ x ∈ frontier V, x.map conj = x) : False := by
  have hcc : ∀ x : OnePoint ℂ, (x.map conj).map conj = x := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => simp
  have hclo : ∀ x ∈ closure V, x.map conj ∈ closure V := fun x hx => by
    have hc : Continuous fun y : OnePoint ℂ => y.map conj :=
      Complex.conjLIE.toHomeomorph.onePointCongr.continuous
    exact closure_mono (image_subset_iff.2 hmap) (image_closure_subset_closure_image hc
      (mem_image_of_mem _ hx))
  set P : Set (OnePoint ℂ) := (↑) '' {z : ℂ | 0 < z.im}
  -- an open nonempty set invariant under conjugation meets the upper half-plane
  have hupper : ∀ W : Set (OnePoint ℂ), IsOpen W → W.Nonempty → (∀ x ∈ W, x.map conj ∈ W) →
      (P ∩ W).Nonempty := fun W hWo hW hWmap => by
    have hd : Dense ((↑) '' {z : ℂ | z.im ≠ 0} : Set (OnePoint ℂ)) := by
      refine OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe (fun z => ?_)
      rw [show {z : ℂ | z.im ≠ 0} = (Complex.im ⁻¹' {0})ᶜ from rfl, closure_compl,
        Complex.interior_preimage_im, interior_singleton, preimage_empty, compl_empty]
      trivial
    obtain ⟨_, hzW, z, hz, rfl⟩ := hd.inter_open_nonempty W hWo hW
    rcases lt_or_gt_of_ne hz with h | h
    · refine ⟨_, ⟨conj z, by simpa using h, rfl⟩, ?_⟩
      simpa using hWmap _ hzW
    · exact ⟨_, ⟨z, h, rfl⟩, hzW⟩
  have hP : IsPreconnected P := (convex_halfSpace_im_gt 0).isPreconnected.image _
    OnePoint.continuous_coe.continuousOn
  have hcov : P ⊆ V ∪ (closure V)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    rw [mem_union, not_or, mem_compl_iff, not_not] at h
    have := im_eq_zero_of_map_conj (hfix _ (by rw [hV.frontier_eq]; exact ⟨h.2, h.1⟩))
    exact (ne_of_gt hz) this
  obtain ⟨x, -, hx, hx'⟩ := hP V (closure V)ᶜ hV isClosed_closure.isOpen_compl hcov
    (hupper V hV hne hmap) (hupper _ isClosed_closure.isOpen_compl hext fun x hx h =>
      hx (hcc x ▸ hclo _ h))
  exact hx' (subset_closure hx)

/-- **An isometry fixing a boundary curve and its side is trivial.**  If the extension of an
isometry maps a nonempty, not dense open set of the sphere onto itself and fixes its boundary
pointwise, and the boundary has three points, the isometry is the identity. -/
theorem eq_one_of_fixes_frontier {e : UpperHalfSpace ≃ᵢ UpperHalfSpace} {V : Set (OnePoint ℂ)}
    (hV : IsOpen V) (hne : V.Nonempty) (hext : (closure V)ᶜ.Nonempty)
    (h3 : ∃ a b c, a ∈ frontier V ∧ b ∈ frontier V ∧ c ∈ frontier V ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hfix : ∀ x ∈ frontier V, sphereMap e x = x) (himg : sphereMap e '' V = V) : e = 1 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h3
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection e
  · simp only [sphereMap_moebius] at hfix
    exact moebius_eq_one_of_fixes_three hab hac hbc (hfix a ha) (hfix b hb) (hfix c hc)
  exfalso
  obtain ⟨g, g0, g1, gi⟩ := exists_moebiusAtInfinity_three hab hac hbc
  set γ := sphereHomeomorph (moebius g)
  -- the conjugated isometry
  obtain ⟨B, hB⟩ : ∃ B, moebius g * (moebius A * reflection) * (moebius g)⁻¹ =
      moebius B * reflection := by
    obtain ⟨B, hB | hB⟩ := exists_moebius_eq_or_eq_mul_reflection
      (moebius g * (moebius A * reflection) * (moebius g)⁻¹)
    · have : moebius A * reflection ∈ orientationPreserving := by
        rw [show moebius A * reflection = (moebius g)⁻¹ * (moebius B) * moebius g by
          rw [← hB]; group]
        exact mul_mem (mul_mem (inv_mem ⟨g, rfl⟩) ⟨B, rfl⟩) ⟨g, rfl⟩
      exact absurd ((Subgroup.mul_mem_cancel_left orientationPreserving ⟨A, rfl⟩).1 this)
        reflection_notMem_orientationPreserving
    · exact ⟨B, hB⟩
  have hγ : ∀ x, sphereMap (moebius B * reflection) (γ x) =
      γ (sphereMap (moebius A * reflection) x) := fun x => by
    rw [← hB]
    show sphereMap _ (sphereMap (moebius g) x) = sphereMap (moebius g) _
    rw [sphereMap_mul, sphereMap_inv_apply, sphereMap_mul]
  have hfix' : ∀ x ∈ frontier (γ '' V), sphereMap (moebius B * reflection) x = x := by
    rw [← γ.image_frontier]
    rintro _ ⟨x, hx, rfl⟩
    rw [hγ, hfix x hx]
  have hB1 : moebius B = 1 := by
    have hat : ∀ {p : OnePoint ℂ} {q : OnePoint ℂ}, p ∈ frontier V →
        moebiusAtInfinity g p = q → moebiusAtInfinity B (q.map conj) = q := fun {p q} hp hq => by
      have hγp : γ p = q := (sphereMap_moebius g p).trans hq
      simpa [sphereMap_mul, sphereMap_moebius, sphereMap_reflection, hγp] using
        hfix' (γ p) (γ.image_frontier V ▸ mem_image_of_mem γ hp)
    refine moebius_eq_one_of_fixes_three (a := ((0 : ℂ) : OnePoint ℂ)) (b := ((1 : ℂ) : OnePoint ℂ))
      (c := ∞) (by simp) (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) ?_ ?_ ?_
    · simpa using hat ha g0
    · simpa using hat hb g1
    · simpa using hat hc gi
  refine not_reflection_fixes (γ.isOpenMap _ hV) (hne.image γ) ?_ ?_ fun x hx => ?_
  · rw [← γ.image_closure, ← Set.image_compl_eq γ.bijective]
    exact hext.image γ
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨sphereMap (moebius A * reflection) x, himg ▸ mem_image_of_mem _ hx, ?_⟩
    rw [← hγ, hB1, one_mul, sphereMap_reflection]
  · simpa [hB1, sphereMap_reflection] using hfix' x hx

end Kleinian.Gluing

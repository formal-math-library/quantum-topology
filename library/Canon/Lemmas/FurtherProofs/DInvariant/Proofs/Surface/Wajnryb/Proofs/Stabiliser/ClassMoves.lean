import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.CarryCurve
import Canon.Surface.Wajnryb.Proofs.Push.Swap
import Canon.Surface.Wajnryb.Proofs.Stabiliser.CurveAction

/-!
# Twists on the classes of the chain

A twist fixes the classes of its curve and of the curves disjoint from it, and the product of the
twists about two curves crossing once carries the class of the first to that of the second.  So
the half twist of the first three curves exchanges the first and the third and fixes the system of
the odd curves.

## Main results

* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.smul_mk_self`,
  `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.smul_mk_of_disjoint`,
  `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.mul_smul_mk_of_crossOnce`
* `FurtherProofs.DInvariant.Surface.Wajnryb.swapWord_smul_one`,
  `FurtherProofs.DInvariant.Surface.Wajnryb.swapWord_smul_three`,
  `FurtherProofs.DInvariant.Surface.Wajnryb.swapWord_smul_system`
* `FurtherProofs.DInvariant.Surface.Wajnryb.twist_smul_system`,
  `FurtherProofs.DInvariant.Surface.Wajnryb.twist_even_smul_system`
* `FurtherProofs.DInvariant.Surface.Wajnryb.skipMover_smul_three` -/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
  {Sg : ClosedOriented S g}

/-- A twist fixes the class of its curve. -/
theorem IsLeftDehnTwist.smul_mk_self {c : Set S} {φ : HomeoMod Sg.orientation (∅ : Set S)}
    (h : IsLeftDehnTwist Sg.orientation c φ) (hc : IsSimpleClosedCurve c) :
    φ • CurveClass.mk c hc = CurveClass.mk c hc := by
  obtain ⟨F, rfl, hF⟩ := h.exists_rep_image_eq_self
  rw [CurveClass.mk_smul_mk]
  congr 1

/-- A twist fixes the class of a curve disjoint from its own. -/
theorem IsLeftDehnTwist.smul_mk_of_disjoint {c a : Set S}
    {φ : HomeoMod Sg.orientation (∅ : Set S)} (h : IsLeftDehnTwist Sg.orientation c φ)
    (ha : IsSimpleClosedCurve a) (hca : Disjoint c a) :
    φ • CurveClass.mk a ha = CurveClass.mk a ha := by
  obtain ⟨F, rfl, hF⟩ := h.exists_rep_image_eq_of_disjoint ha hca
  rw [CurveClass.mk_smul_mk]
  congr 1

/-- The product of the twists about curves crossing once carries the class of the first to that
of the second. -/
theorem IsLeftDehnTwist.mul_smul_mk_of_crossOnce {c d : Set S}
    {φ ψ : HomeoMod Sg.orientation (∅ : Set S)} (hφ : IsLeftDehnTwist Sg.orientation c φ)
    (hψ : IsLeftDehnTwist Sg.orientation d ψ) (hc : IsSimpleClosedCurve c)
    (hd : IsSimpleClosedCurve d) (h : CrossOnce c d) :
    φ • ψ • CurveClass.mk c hc = CurveClass.mk d hd := by
  obtain ⟨F, hF, hiso⟩ := hφ.exists_image_isotopic hψ hc hd h
  rw [← mul_smul, ← hF, CurveClass.mk_smul_mk]
  exact CurveClass.mk_eq_mk_iff.2 hiso

namespace Wajnryb

open _root_.Surface.Wajnryb

variable {c : ℕ → Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
  {T : ℕ → HomeoMod Sg.orientation (∅ : Set S)}
  (hT : ∀ i, 1 ≤ i → i ≤ 2 * g → IsLeftDehnTwist Sg.orientation (c i) (T i))

include hc hT

/-- A twist of the chain fixes the classes of the members that are not its neighbours. -/
theorem twist_smul_of_ne {i k : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2 * g) (hk : 1 ≤ k) (hk' : k ≤ 2 * g)
    (h : i + 1 ≠ k ∧ k + 1 ≠ i) (h' : IsSimpleClosedCurve (c k)) :
    T i • CurveClass.mk (c k) h' = CurveClass.mk (c k) h' := by
  rcases eq_or_ne i k with rfl | hne
  · exact (hT i hi hi').smul_mk_self h'
  · exact (hT i hi hi').smul_mk_of_disjoint h' (disjoint_chain hc hi hi' hk hk' (by omega))

/-- The twists about two neighbours carry the class of the first to that of the second. -/
theorem twist_smul_twist_succ {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g)
    (h : IsSimpleClosedCurve (c i)) (h' : IsSimpleClosedCurve (c (i + 1))) :
    T i • T (i + 1) • CurveClass.mk (c i) h = CurveClass.mk (c (i + 1)) h' :=
  (hT i hi (by omega)).mul_smul_mk_of_crossOnce (hT (i + 1) (by omega) hi') h h'
    (crossOnce_chain hc hi hi')

/-- The twists about two neighbours in the other order carry the second back to the first. -/
theorem twist_succ_smul_twist {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g)
    (h : IsSimpleClosedCurve (c i)) (h' : IsSimpleClosedCurve (c (i + 1))) :
    T (i + 1) • T i • CurveClass.mk (c (i + 1)) h' = CurveClass.mk (c i) h :=
  (hT (i + 1) (by omega) hi').mul_smul_mk_of_crossOnce (hT i hi (by omega)) h' h
    (crossOnce_chain hc hi hi').symm

/-- The swap carries the first curve to the third. -/
theorem swapWord_smul_one (hg : 2 ≤ g) (h1 : IsSimpleClosedCurve (c 1))
    (h3 : IsSimpleClosedCurve (c 3)) :
    swapWord T • CurveClass.mk (c 1) h1 = CurveClass.mk (c 3) h3 := by
  have h2 := isSimpleClosedCurve_chain hc (i := 2) (by omega) (by omega)
  simp only [swapWord, mul_smul]
  rw [twist_smul_of_ne hc hT le_rfl (by omega) le_rfl (by omega) (by omega),
    twist_smul_twist_succ hc hT (i := 1) le_rfl (by omega) h1 h2,
    twist_smul_twist_succ hc hT (i := 2) (by omega) (by omega) h2 h3,
    twist_smul_of_ne hc hT le_rfl (by omega) (by omega) (by omega) (by omega)]

/-- The swap carries the third curve to the first. -/
theorem swapWord_smul_three (hg : 2 ≤ g) (h1 : IsSimpleClosedCurve (c 1))
    (h3 : IsSimpleClosedCurve (c 3)) :
    swapWord T • CurveClass.mk (c 3) h3 = CurveClass.mk (c 1) h1 := by
  have h2 := isSimpleClosedCurve_chain hc (i := 2) (by omega) (by omega)
  have hcomm : Commute (T 1) (T 3) := (hT 1 le_rfl (by omega)).commute (hT 3 (by omega) (by omega))
    h3 (disjoint_chain hc le_rfl (by omega) (by omega) (by omega) (by omega))
  have key : swapWord T = T 1 * T 2 * T 1 * T 3 * T 2 * T 1 := by
    simp only [swapWord, mul_assoc, ← hcomm.left_comm]
  rw [key]
  simp only [mul_smul]
  rw [twist_smul_of_ne hc hT le_rfl (by omega) (by omega) (by omega) (by omega),
    twist_succ_smul_twist hc hT (i := 2) (by omega) (by omega) h2 h3,
    twist_succ_smul_twist hc hT (i := 1) le_rfl (by omega) h1 h2,
    twist_smul_of_ne hc hT le_rfl (by omega) le_rfl (by omega) (by omega)]

/-- The swap fixes the odd curves from the fifth on. -/
theorem swapWord_smul_of_five_le (hg : 2 ≤ g) {k : ℕ} (hk : 5 ≤ k) (hk' : k ≤ 2 * g)
    (h : IsSimpleClosedCurve (c k)) :
    swapWord T • CurveClass.mk (c k) h = CurveClass.mk (c k) h := by
  simp only [swapWord, mul_smul]
  iterate 6 rw [twist_smul_of_ne hc hT (by omega) (by omega) (by omega) hk' (by omega)]

omit hT in
/-- A mapping class fixing every member of a system of the chain fixes the system. -/
theorem smul_alternateSystem_eq (hg : 2 ≤ g) {j : ℕ} (hj : j ≤ g)
    {m : HomeoMod Sg.orientation (∅ : Set S)}
    (h : ∀ i, IsAlternate g j i → ∀ hi : IsSimpleClosedCurve (c i),
      m • CurveClass.mk (c i) hi = CurveClass.mk (c i) hi) :
    m • alternateSystem Sg hg hc hj = alternateSystem Sg hg hc hj := by
  refine CutSystem.ext ?_
  rw [CutSystem.curves_smul]
  refine (EqOn.image_eq fun a ha => ?_).trans (image_id _)
  obtain ⟨i, hi, hij, rfl⟩ := mem_alternateSystem.1 ha
  exact h i hij hi

/-- The swap fixes the system of the odd curves. -/
theorem swapWord_smul_system (hg : 2 ≤ g) :
    swapWord T • alternateSystem Sg hg hc (le_refl g) = alternateSystem Sg hg hc (le_refl g) := by
  have h1 := isSimpleClosedCurve_chain hc (i := 1) le_rfl (by omega)
  have h3 := isSimpleClosedCurve_chain hc (i := 3) (by omega) (by omega)
  have hmem : ∀ (i : ℕ) (hi : IsSimpleClosedCurve (c i)), IsAlternate g g i →
      CurveClass.mk (c i) hi ∈ (alternateSystem Sg hg hc (le_refl g)).curves := fun i hi hij =>
    mem_alternateSystem.2 ⟨i, hi, hij, rfl⟩
  have a1 := hmem 1 h1 ⟨le_rfl, by omega, .inl ⟨by omega, 0, rfl⟩⟩
  have a3 := hmem 3 h3 ⟨by omega, by omega, .inl ⟨by omega, 1, rfl⟩⟩
  have key : ∀ a ∈ (alternateSystem Sg hg hc (le_refl g)).curves,
      swapWord T • a ∈ (alternateSystem Sg hg hc (le_refl g)).curves := by
    intro a ha
    obtain ⟨i, hi, hij, rfl⟩ := mem_alternateSystem.1 ha
    obtain ⟨hi1, hi', ⟨-, r, rfl⟩ | ⟨h, -⟩⟩ := id hij
    · match r with
      | 0 => exact (swapWord_smul_one hc hT hg hi h3).symm ▸ a3
      | 1 => exact (swapWord_smul_three hc hT hg h1 hi).symm ▸ a1
      | r + 2 =>
        rw [swapWord_smul_of_five_le hc hT hg (by omega) hi' hi]
        exact ha
    · omega
  refine CutSystem.ext (eq_of_subset_of_ncard_le ?_ ?_ (CutSystem.finite_curves _))
  · rw [CutSystem.curves_smul]
    rintro _ ⟨a, ha, rfl⟩
    exact key a ha
  · rw [CutSystem.ncard_curves, CutSystem.ncard_curves]

/-- A twist about a curve of odd label fixes the system of the odd curves. -/
theorem twist_smul_system (hg : 2 ≤ g) {i : ℕ} (hi' : i ≤ 2 * g) (hodd : Odd i) :
    T i • alternateSystem Sg hg hc (le_refl g) = alternateSystem Sg hg hc (le_refl g) := by
  obtain ⟨r, rfl⟩ := hodd
  refine smul_alternateSystem_eq hc hg le_rfl ?_
  rintro i ⟨hi1, hi2, ⟨-, s, rfl⟩ | ⟨h, -⟩⟩ hi
  · exact twist_smul_of_ne hc hT (by omega) hi' hi1 hi2 (by omega) hi
  · omega

/-- The twist about the curve of label `2 k` fixes the system of the odd curves before it and the
even ones from it on. -/
theorem twist_even_smul_system (hg : 2 ≤ g) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ g) :
    T (2 * k) • alternateSystem Sg hg hc (j := k - 1) (by omega) =
      alternateSystem Sg hg hc (j := k - 1) (by omega) := by
  refine smul_alternateSystem_eq hc hg (by omega) ?_
  rintro i ⟨hi1, hi2, ⟨hle, s, rfl⟩ | ⟨hlt, s, rfl⟩⟩ hi <;>
    exact twist_smul_of_ne hc hT (by omega) (by omega) hi1 hi2 (by omega) hi

omit hT in
/-- A twist about a curve disjoint from the odd members fixes their system. -/
theorem twist_smul_system_of_disjoint (hg : 2 ≤ g) {d : Set S}
    {φ : HomeoMod Sg.orientation (∅ : Set S)} (h : IsLeftDehnTwist Sg.orientation d φ)
    (hd : ∀ i, Odd i → i ≤ 2 * g → Disjoint d (c i)) :
    φ • alternateSystem Sg hg hc (le_refl g) = alternateSystem Sg hg hc (le_refl g) := by
  refine smul_alternateSystem_eq hc hg le_rfl ?_
  rintro i ⟨-, hi2, ⟨-, hodd⟩ | ⟨hlt, -⟩⟩ hi
  · exact h.smul_mk_of_disjoint hi (hd i hodd hi2)
  · omega

/-- The mover carries the third curve to the fifth. -/
theorem skipMover_smul_three (hg : 3 ≤ g) (h3 : IsSimpleClosedCurve (c 3))
    (h5 : IsSimpleClosedCurve (c 5)) :
    skipMover T • CurveClass.mk (c 3) h3 = CurveClass.mk (c 5) h5 := by
  have h4 := isSimpleClosedCurve_chain hc (i := 4) (by omega) (by omega)
  simp only [skipMover, mul_smul]
  rw [twist_smul_twist_succ hc hT (i := 3) (by omega) (by omega) h3 h4,
    twist_smul_twist_succ hc hT (i := 4) (by omega) (by omega) h4 h5]

end Wajnryb

end FurtherProofs.DInvariant.Surface

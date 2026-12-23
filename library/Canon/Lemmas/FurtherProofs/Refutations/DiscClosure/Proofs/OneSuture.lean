/-
The Euler characteristic of the competitors of a piece with one suture.
-/
import Canon.Lemmas.Links2.Proofs.Surface.SurfaceType
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.RootParity
import Canon.Lemmas.Surface.BoundaryGenus

/-!
# Pieces with one suture

Let a piece have one suture, and a map to a surface of genus `k` with one boundary circle that takes
the suture to this circle.  A competitor has one component with boundary, whose genus is at least
`k`.  So its Euler characteristic is at most `1 - 2 k`.

## Main results

* `FurtherProofs.DiscClosure.eulerCharacteristic_le`
-/

noncomputable section

open Set Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.DiscClosure

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}
  {φ : N → ℝ}

/-- The zero set of a competitor is compact. -/
theorem isCompact_level (hφ : P.IsCompetitor φ) : IsCompact (P.side ∩ φ ⁻¹' {0}) :=
  P.isCompactSide.isCompact.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)

/-- The sutures lie in the zero set of a competitor. -/
theorem mem_level (hφ : P.IsCompetitor φ) {x : N} (hx : x ∈ P.sutures) :
    x ∈ P.side ∩ φ ⁻¹' {0} :=
  ⟨hx.1.ge, (hφ.zero_iff x hx.1).2 hx.2⟩

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A component of a competitor has an Euler characteristic of at most `1 - 2 k` if it has the
suture as its boundary, and otherwise one that is not positive. -/
theorem exists_hasEulerChar_component (hN : IsOrientableManifold 3 N) (hφ : P.IsCompetitor φ)
    {b : C(Circle, N)} (hb : Injective b) (hbr : range b = P.sutures) {T : Type*}
    [TopologicalSpace T] {k : ℕ} (hT : Surface.IsOfType T k 1 0) {r : N → T}
    (hr : ContinuousOn r P.side) (hri : InjOn r P.sutures)
    (hrb : ∀ x ∈ P.sutures, ¬ Surface.IsPlanarAt (r x)) (x : ↥(P.side ∩ φ ⁻¹' {0})) :
    ∃ χ, HasEulerChar (connectedComponent x) χ ∧
      ((∀ y ∈ connectedComponent x, (y : N) ∉ P.sutures) → χ ≤ 0) ∧
      ((∃ y ∈ connectedComponent x, (y : N) ∈ P.sutures) → χ ≤ 1 - 2 * k) := by
  have hL : P.side ∩ φ ⁻¹' {0} = {y | y ∈ univ ∧ 0 ≤ P.height y ∧ φ y = 0} := by
    simp only [mem_univ, true_and]
    rfl
  have hreg (y) (hy : y ∈ P.side ∩ φ ⁻¹' {0}) := hφ.regular y hy.1 hy.2
  have htr (y) (hy : y ∈ P.side ∩ φ ⁻¹' {0}) (h0 : P.height y = 0) :=
    surjective_mfderiv_swap_pair (hφ.contMDiff.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hφ.transverse y h0 hy.2)
  obtain ⟨χ, hχ, -, -, h0⟩ := exists_hasEulerChar_component_levelPart hN P.isCompactSide
    hφ.contMDiff isOpen_univ hL (isCompact_level hφ) hreg htr x
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_levelPart P.isCompactSide
    hφ.contMDiff isOpen_univ hL (isCompact_level hφ) hreg htr
  have := isCompact_iff_compactSpace.1 (isCompact_level hφ)
  have := hM.locallyPathConnectedSpace
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := x)).isCompact
  have := Subtype.connectedSpace (isConnected_connectedComponent (x := x))
  have hCo := (isOpen_connectedComponent (x := x)).isOpenEmbedding_subtypeVal
  have hC := (isOrientableManifold_levelPart hN P.isCompactSide hφ.contMDiff isOpen_univ hL
    (isCompact_level hφ) hreg htr ⟨x.1, x.2⟩).of_isOpenEmbedding hCo
  have hbd (y : connectedComponent x) : y ∈ manifoldBoundary 2 (connectedComponent x) ↔
      ((y : ↥(P.side ∩ φ ⁻¹' {0})) : N) ∈ P.sutures := by
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hCo, hB]
    exact ⟨fun h => ⟨h, (hφ.zero_iff _ h).1 y.1.2.2⟩, fun h => h.1⟩
  refine ⟨χ, hχ, fun h => h0 (fun y hy hy0 => h y hy ⟨hy0, (hφ.zero_iff _ hy0).1 y.2.2⟩)
    ⟨fun e => ?_⟩, fun ⟨y, hy, hys⟩ => ?_⟩
  · exact (hφ.not_sphere x x.2).false
      (((Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
        (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).symm).trans e)
  · have hbs (z) : b z ∈ P.sutures := hbr.le (mem_range_self z)
    let b₁ : C(Circle, ↥(P.side ∩ φ ⁻¹' {0})) :=
      ⟨fun z => ⟨b z, mem_level hφ (hbs z)⟩, b.continuous.subtype_mk _⟩
    have h1 (z) : b₁ z ∈ connectedComponent x := by
      obtain ⟨w, hw⟩ := hbr.ge hys
      have h2 : b₁ w = y := Subtype.ext hw
      rw [connectedComponent_eq hy, ← h2]
      exact (isPreconnected_range b₁.continuous).subset_connectedComponent (mem_range_self w)
        (mem_range_self z)
    let b₂ : C(Circle, connectedComponent x) := ⟨fun z => ⟨b₁ z, h1 z⟩, b₁.continuous.subtype_mk _⟩
    have h2 : range b₂ = manifoldBoundary 2 (connectedComponent x) := by
      ext y
      rw [hbd, ← hbr]
      exact ⟨fun ⟨z, hz⟩ => ⟨z, hz ▸ rfl⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext (Subtype.ext hz)⟩⟩
    obtain ⟨l, c, hc, -, -⟩ := hC.exists_isSurfaceOfType ⟨x, mem_connectedComponent⟩
    obtain ⟨σ⟩ := hc.boundaryComponents
    obtain rfl : c = 1 := by
      have := isConnected_iff_connectedSpace.1 (h2 ▸ isConnected_range b₂.continuous)
      rw [← Nat.card_fin c, ← Nat.card_congr σ]
      exact Nat.card_unique
    have h3 : k ≤ l := (Published2.Links.Surface.isSurfaceOfType_iff_isOfType.1 hc).genus_le hT
      ⟨fun y => r y.1, hr.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun y => y.1.2.1⟩ (b := b₂)
      (fun z w h => hb (congrArg (fun y => (y.1 : N)) h)) (fun z => h2.le (mem_range_self z))
      (fun z w h => hb (hri (hbs z) (hbs w) h)) fun z => hrb _ (hbs z)
    rw [hχ.unique (hc.hasEulerChar one_pos), surfaceEulerChar]
    omega

/-- **Competitors for one suture.**  If a map of the piece to a surface of genus `k` with one
boundary circle takes its only suture to this circle, no competitor has an Euler characteristic
greater than that of the surface. -/
theorem eulerCharacteristic_le (hN : IsOrientableManifold 3 N) (hφ : P.IsCompetitor φ)
    {b : C(Circle, N)} (hb : Injective b) (hbr : range b = P.sutures) {T : Type*}
    [TopologicalSpace T] {k : ℕ} (hT : Surface.IsOfType T k 1 0) {r : N → T}
    (hr : ContinuousOn r P.side) (hri : InjOn r P.sutures)
    (hrb : ∀ x ∈ P.sutures, ¬ Surface.IsPlanarAt (r x)) :
    eulerCharacteristic ↥(P.side ∩ φ ⁻¹' {0}) ≤ 1 - 2 * k := by
  classical
  let b₁ : C(Circle, ↥(P.side ∩ φ ⁻¹' {0})) := ⟨fun z => ⟨b z, mem_level hφ
    (hbr.le (mem_range_self z))⟩, b.continuous.subtype_mk _⟩
  let C₀ := connectedComponent (b₁ 1)
  have hC₀ (x) : connectedComponent x = C₀ ↔ ∃ y ∈ connectedComponent x, (y : N) ∈ P.sutures := by
    refine ⟨fun h => ⟨b₁ 1, h ▸ mem_connectedComponent, hbr.le (mem_range_self 1)⟩, ?_⟩
    rintro ⟨y, hy, hys⟩
    obtain ⟨w, hw⟩ := hbr.ge hys
    obtain rfl : b₁ w = y := Subtype.ext hw
    rw [connectedComponent_eq hy]
    exact connectedComponent_eq ((isPreconnected_range b₁.continuous).subset_connectedComponent
      (mem_range_self w) (mem_range_self 1))
  let w : Set ↥(P.side ∩ φ ⁻¹' {0}) → ℤ := fun C => if C = C₀ then 1 - 2 * k else 0
  have hχ (x) : ∃ χ, HasEulerChar (connectedComponent x) χ ∧ χ ≤ w (connectedComponent x) := by
    obtain ⟨χ, hχ, h0, h1⟩ := exists_hasEulerChar_component hN hφ hb hbr hT hr hri hrb x
    refine ⟨χ, hχ, ?_⟩
    by_cases h : connectedComponent x = C₀
    · simp only [w, if_pos h]
      exact h1 ((hC₀ x).1 h)
    · simp only [w, if_neg h]
      exact h0 fun y hy hys => h ((hC₀ x).2 ⟨y, hy, hys⟩)
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hφ.contMDiff isOpen_univ
    (show P.side ∩ φ ⁻¹' {0} = {x | x ∈ univ ∧ 0 ≤ P.height x ∧ φ x = 0} from
      Set.ext fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
    (isCompact_level hφ) (fun x hx => hφ.regular x hx.1 hx.2)
    fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hφ.transverse x h0 hx.2)
  obtain ⟨χ, hχ, hle⟩ := exists_hasEulerChar_of_components hfin w hχ
  rw [hχ.eulerCharacteristic_eq]
  refine hle.trans ?_
  rw [← Finset.add_sum_erase _ w (hfin.mem_toFinset.2 (mem_range_self _) : C₀ ∈ _)]
  refine (add_le_of_nonpos_right (Finset.sum_nonpos fun C hC => ?_)).trans (if_pos rfl).le
  exact (if_neg (Finset.ne_of_mem_erase hC)).le

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

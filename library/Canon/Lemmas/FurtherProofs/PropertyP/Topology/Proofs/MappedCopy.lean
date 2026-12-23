/-
Copies of pieces in the side outside which a map to the circle turns.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ComponentFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context

/-!
# Copies of pieces

Copies of pieces in a side are components of it.  A copy restricts to every open set that holds its
part of the side, follows diffeomorphisms, and only depends on the side and the signs on the edge.

## Main results

* `FurtherProofs.PropertyP.IsMappedCopy.connectedComponentIn_eq`: copies are components.
* `FurtherProofs.PropertyP.IsMappedCopy.exists_comp_eq`: functions on the piece are carried over.
* `FurtherProofs.PropertyP.IsMappedCopy.exists_congr`: copies for another height and another map.
* `FurtherProofs.PropertyP.IsMappedCopy.comp_diffeomorph`: copies follow diffeomorphisms.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- A real number with the sign of another is a positive multiple of it. -/
theorem exists_pos_mul_iff {s t : ℝ} :
    (∃ r > 0, s = r * t) ↔ (0 < s ↔ 0 < t) ∧ (s = 0 ↔ t = 0) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨mul_pos_iff_of_pos_left hr, by simp [hr.ne']⟩
  intro h
  rcases lt_trichotomy t 0 with h1 | h1 | h1
  · have h2 : s < 0 := (not_lt.1 fun h3 => (h.1.1 h3).not_gt h1).lt_of_ne fun h3 => h1.ne (h.2.1 h3)
    exact ⟨s / t, div_pos_of_neg_of_neg h2 h1, (div_mul_cancel₀ _ h1.ne).symm⟩
  · exact ⟨1, one_pos, by rw [h1, mul_zero, h.2.2 h1]⟩
  · exact ⟨s / t, div_pos (h.1.2 h1) h1, (div_mul_cancel₀ _ h1.ne').symm⟩

variable {M M' N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h h₁ : N → ℝ} {E E₁ : N → ℂ} {P : Piece M}
  {P' : Piece M'} {W : TopologicalSpace.Opens M} {W' : TopologicalSpace.Opens M'} {j : W → N}
  {j' : W' → N} {a a' : ℝ}

namespace IsMappedCopy

/-- The piece is compact in the open set. -/
theorem isCompact (H : IsMappedCopy P W j a h E) :
    IsCompact {x : W | (x : M) ∈ P.side} :=
  (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
    (by simpa using H.side_subset)).2 P.isCompactSide.isCompact

/-- The copy is the part of the side in the range. -/
theorem image_eq (H : IsMappedCopy P W j a h E) :
    j '' {x : W | (x : M) ∈ P.side} = {y | 0 ≤ h y} ∩ range j := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(H.nonneg_iff x).2 hx, mem_range_self x⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, (H.nonneg_iff x).1 hy, rfl⟩

/-- The range of a copy is open. -/
theorem isOpen_range (H : IsMappedCopy P W j a h E) : IsOpen (range j) :=
  H.isLocalDiffeomorph.isOpenMap.isOpen_range

/-- A copy is closed. -/
theorem isClosed [T2Space N] (H : IsMappedCopy P W j a h E) :
    IsClosed ({y | 0 ≤ h y} ∩ range j) := by
  rw [← H.image_eq]
  exact (H.isCompact.image H.isLocalDiffeomorph.contMDiff.continuous).isClosed

/-- **Copies are components of the side.** -/
theorem connectedComponentIn_eq [T2Space N] (H : IsMappedCopy P W j a h E) {y : N} (hy : 0 ≤ h y)
    (hj : y ∈ range j) :
    connectedComponentIn {y | 0 ≤ h y} y = {y | 0 ≤ h y} ∩ range j := by
  have hc : IsPreconnected ({y | 0 ≤ h y} ∩ range j) := by
    rw [← H.image_eq]
    refine IsPreconnected.image ?_ j H.isLocalDiffeomorph.contMDiff.continuous.continuousOn
    have e : (Subtype.val : W → M) '' {x : W | (x : M) ∈ P.side} = P.side :=
      Set.ext fun x => ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨⟨x, H.side_subset hx⟩, hx, rfl⟩⟩
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    exact e.symm ▸ P.isConnected.isPreconnected
  have hsub := connectedComponentIn_subset {y | 0 ≤ h y} y
  have hmem : y ∈ connectedComponentIn {y | 0 ≤ h y} y := mem_connectedComponentIn hy
  refine Subset.antisymm (subset_inter hsub ?_)
    (hc.subset_connectedComponentIn ⟨hy, hj⟩ inter_subset_left)
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn (range j)
    ({y | 0 ≤ h y} ∩ range j)ᶜ H.isOpen_range H.isClosed.isOpen_compl
    (fun z _ => (em (z ∈ range j)).imp id fun h1 h2 => h1 h2.2)
    (eq_empty_of_forall_notMem fun z hz => hz.2.2 ⟨hsub hz.1, hz.2.1⟩) with h1 | h1
  · exact h1
  · exact absurd ⟨hy, hj⟩ (h1 hmem)

/-- Two copies with a common point agree. -/
theorem subset_range [T2Space N] (H : IsMappedCopy P W j a h E) (H' : IsMappedCopy P' W' j' a' h E)
    {y : N} (hy : 0 ≤ h y) (hj : y ∈ range j) (hj' : y ∈ range j') :
    {y | 0 ≤ h y} ∩ range j ⊆ range j' := by
  rw [← H.connectedComponentIn_eq hy hj, H'.connectedComponentIn_eq hy hj']
  exact inter_subset_right

/-- A smooth function on the piece is carried to a copy by a smooth function. -/
theorem exists_comp_eq [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (H : IsMappedCopy P W j a h E)
    {f : M → F} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f) :
    ∃ g : N → F, ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g ∧
      ∀ x : W, (x : M) ∈ P.side → g (j x) = f x := by
  have hext : ∀ x : W, extend j (fun x : W => f x) 0 (j x) = f x := fun x =>
    H.injective.extend_apply _ _ x
  obtain ⟨g, hg, hgf, -⟩ := exists_contMDiff_eqOn (I := 𝓡 3) H.isClosed univ_mem
    (f := extend j (fun x : W => f x) 0) (by
      rintro _ ⟨-, x, rfl⟩
      obtain ⟨Φ, hx, hΦ⟩ := H.isLocalDiffeomorph x
      refine ⟨Φ.target, Φ.open_target.mem_nhds (hΦ hx ▸ Φ.map_source hx),
        fun y => f (Φ.symm y : W),
        (hf.comp contMDiff_subtype_val).comp_contMDiffOn Φ.symm.contMDiffOn, fun y hy => ?_⟩
      have h1 := Φ.map_target hy.2
      rw [← Φ.right_inv hy.2, ← hΦ h1, hext, hΦ h1]
      exact congrArg (fun z : W => f z) (Φ.left_inv h1))
  exact ⟨g, hg, fun x hx => (hgf ⟨(H.nonneg_iff x).2 hx, mem_range_self x⟩).trans (hext x)⟩

/-- The edge of the piece is mapped to the edge of the side. -/
theorem height_eq_zero (H : IsMappedCopy P W j a h E) (hh : Continuous h) {x : W}
    (hx : (x : M) ∈ P.edge) : h (j x) = 0 := by
  refine le_antisymm (not_lt.1 fun h1 => ?_) ((H.nonneg_iff x).2 (show 0 ≤ P.height x from hx.ge))
  have hO : IsOpen (Subtype.val '' {z : W | 0 < h (j z)}) := W.isOpen.isOpenMap_subtype_val _
    (isOpen_lt continuous_const (hh.comp H.isLocalDiffeomorph.contMDiff.continuous))
  obtain ⟨_, ⟨z, hz, rfl⟩, hz0⟩ := mem_closure_iff.1 (mem_closure_neg P.isCompactSide.contMDiff hx
    (P.isCompactSide.regular x hx)) _ hO (mem_image_of_mem _ h1)
  exact ((H.nonneg_iff z).1 (le_of_lt hz)).not_gt (show P.height z < 0 from hz0)

/-- The signs of a copy for a map whose imaginary part is a positive multiple. -/
private theorem sign_congr {s i i₁ : ℝ} (h : (0 < s ↔ a * i < 0) ∧ (s = 0 ↔ i = 0))
    (hi : ∃ r > 0, i₁ = r * i) : (0 < s ↔ a * i₁ < 0) ∧ (s = 0 ↔ i₁ = 0) := by
  obtain ⟨r, hr, rfl⟩ := hi
  refine ⟨h.1.trans ?_, h.2.trans (by simp [hr.ne'])⟩
  rw [mul_left_comm, ← neg_pos, ← neg_pos (a := r * (a * i)), ← mul_neg r,
    mul_pos_iff_of_pos_left hr]

/-- **Copies for another height and another map.** A copy restricts to an open set that holds its
part of the side, and is one for any height with the same side and any map with the same signs on
the edge there. -/
theorem exists_congr (H : IsMappedCopy P W j a h E) (hh : Continuous h) {O : Set N} (hO : IsOpen O)
    (hsub : ∀ y ∈ range j, 0 ≤ h y → y ∈ O) (hh₁ : ∀ y ∈ O, 0 ≤ h₁ y ↔ 0 ≤ h y)
    (hs : ∀ y ∈ O, h y = 0 → ∃ r > 0, (E₁ y).im = r * (E y).im) :
    ∃ (W₁ : TopologicalSpace.Opens M) (j₁ : W₁ → N), IsMappedCopy P W₁ j₁ a h₁ E₁ ∧
      range j₁ = range j ∩ O := by
  have hjc := H.isLocalDiffeomorph.contMDiff.continuous
  let W₁ : TopologicalSpace.Opens M :=
    ⟨Subtype.val '' (j ⁻¹' O), W.isOpen.isOpenMap_subtype_val _ (hO.preimage hjc)⟩
  have hW : ∀ x : W₁, ∃ hx : (x : M) ∈ W, j ⟨x, hx⟩ ∈ O := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  let ι : W₁ → W := fun x => ⟨x, (hW x).1⟩
  have hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι := fun x =>
    IsLocalDiffeomorphAt.of_comp_left (continuous_subtype_val.subtype_mk _).continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val W (ι x))
      (Manifold.isLocalDiffeomorph_subtype_val W₁ x)
  refine ⟨W₁, j ∘ ι, ⟨fun x hx => ?_, fun x => (hι x).comp (𝓡 3) N (H.isLocalDiffeomorph (ι x)),
    H.injective.comp fun x y hxy => Subtype.ext (congrArg (fun z : W => (z : M)) hxy),
    H.sq_eq_one, fun x => (hh₁ _ (hW x).2).trans (H.nonneg_iff (ι x)), fun x hx =>
    sign_congr (H.sign_iff (ι x) hx) (hs _ (hW x).2 (H.height_eq_zero hh (x := ι x) hx))⟩, ?_⟩
  · exact ⟨⟨x, H.side_subset hx⟩, hsub _ (mem_range_self _) ((H.nonneg_iff _).2 hx), rfl⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨mem_range_self _, (hW x).2⟩
    · rintro ⟨⟨x, rfl⟩, hy⟩
      exact ⟨⟨x, x, hy, rfl⟩, rfl⟩

/-- **Copies follow diffeomorphisms** that carry the side and the signs on the edge to others. -/
theorem comp_diffeomorph (H : IsMappedCopy P W j a h E) (hh : Continuous h)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hside : ∀ x, 0 ≤ h₁ (e x) ↔ 0 ≤ h x)
    (hs : ∀ x, h x = 0 → ∃ r > 0, (E₁ (e x)).im = r * (E x).im) :
    IsMappedCopy P W (e ∘ j) a h₁ E₁ where
  side_subset := H.side_subset
  isLocalDiffeomorph x := (H.isLocalDiffeomorph x).comp (𝓡 3) N (e.isLocalDiffeomorph (j x))
  injective := e.injective.comp H.injective
  sq_eq_one := H.sq_eq_one
  nonneg_iff x := (hside (j x)).trans (H.nonneg_iff x)
  sign_iff x hx := sign_congr (H.sign_iff x hx) (hs _ (H.height_eq_zero hh hx))

end IsMappedCopy

end FurtherProofs.PropertyP

end

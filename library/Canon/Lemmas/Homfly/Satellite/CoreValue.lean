/-
Satellites by the core circle: the framed link itself.
-/
import Canon.Homfly.AnnulusClosureMap
import Canon.Homfly.AistonMorton
import Canon.Homfly.Satellite
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Homfly.Satellite.CoreSqueeze
import Canon.Lemmas.Homfly.Satellite.CoreLink
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.Annulus.CoreCircle
import Canon.Lemmas.Homfly.Annulus.CoreNotTrivial
import Canon.Lemmas.Homfly.Annulus.LinkingMap
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.EmbeddingPath
import Canon.Lemmas.Homfly.PlaneCircle

/-!
# Satellites by the core circle

The element of a single cell is the trivial braid on one strand, which closes to the core circle,
and the satellite of a framed link by core circles is the link itself.

## Main results

* `Homfly.Annulus.closure_aistonMortonElement_of_card_eq_one`: the closure of a single cell;
* `Homfly.pushMap_core_eq_mk`: the satellite by core circles.
-/

noncomputable section

namespace Homfly

open Set
open Braid.ClosedBraid (cyl)

variable {R : Type*} [CommRing R]

/-- The element of a single cell is the unit. -/
theorem aistonMortonElement_of_card_eq_one (x s : Rˣ) (μ : YoungDiagram) (h : μ.cells.card = 1) :
    aistonMortonElement x s μ = 1 := by
  classical
  have hB : Subsingleton (Braid.BraidGroup μ.cells.card) :=
    Braid.BraidGroup.subsingleton_of_le_one h.le
  have hP : Subsingleton (Equiv.Perm (Fin μ.cells.card)) := by
    rw [h]; infer_instance
  have hr : ∀ (c : R) (ν : YoungDiagram) (hν : ν.cells.card = μ.cells.card),
      rowSum c ν hν = 1 := by
    intro c ν hν
    rw [rowSum, Finset.sum_eq_single (1 : Equiv.Perm (Fin μ.cells.card))
      (fun π _ hπ => absurd (Subsingleton.elim π 1) hπ)
      (fun h1 => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem _⟩) h1)]
    rw [Subsingleton.elim (Hecke.positivePermBraid _) 1, Garside.Perm.invCount_one, pow_zero,
      MonoidAlgebra.one_def]
  rw [aistonMortonElement, aistonMortonSum, hr, hr,
    Subsingleton.elim (Hecke.positivePermBraid (μ.transposeReading rfl)) 1, inv_one,
    ← MonoidAlgebra.one_def, one_mul, one_mul, one_mul, map_one]
  rfl

/-- The closure of the element of a single cell is the closed trivial braid on one strand. -/
theorem Annulus.closure_aistonMortonElement_of_card_eq_one (x v s : Rˣ) (μ : YoungDiagram)
    (h : μ.cells.card = 1) :
    Annulus.closure x v ((s : R) - ↑s⁻¹) μ.cells.card (aistonMortonElement x s μ) =
      Annulus.braidClosure x v _ (1 : Braid.BraidGroup 1) := by
  rw [aistonMortonElement_of_card_eq_one x s μ h,
    ← map_one (SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹)), Annulus.closure_ofBraid,
    Annulus.braidClosure_one_of_eq x v _ h]

/-- The framed points of the core circle. -/
theorem Annulus.points_coreCircle :
    Annulus.coreCircle.1.points =
      framedPointsOn (cyl (3 / 2, 0)) (fun _ => vertical) univ := by
  show (⋃ i : Fin 0, _) ∪ (⋃ _ : Fin 1,
    framedPointsOn (fun t => cyl (3 / 2, 0) (2 * Real.pi * t)) (fun _ => vertical) univ) = _
  rw [iUnion_of_empty, empty_union, iUnion_const]
  exact AnnulusLoop.framedPointsOn_comp_mul (cyl (3 / 2, 0)) (fun _ => vertical) Real.two_pi_pos

/-- A field that is a positive multiple of another plus a multiple of the velocity gives the
same framed points. -/
theorem framedPointsOn_eq_of_field (γ f g : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : ∀ t, ∃ e b : ℝ, 0 < e ∧ g t = e • f t + b • deriv γ t) :
    framedPointsOn γ g univ = framedPointsOn γ f univ := by
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    obtain ⟨e', b', he', hg⟩ := h t
    refine ⟨t, ht, a, e * e', e * b' + b, ha, mul_pos he he', ?_⟩
    simp only [hg, smul_add, smul_smul, add_smul, add_assoc]
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    obtain ⟨e', b', he', hg⟩ := h t
    refine ⟨t, ht, a, e / e', b - e / e' * b', ha, div_pos he he', ?_⟩
    simp only [hg, smul_add, smul_smul, div_mul_cancel₀ _ he'.ne', add_assoc, ← add_smul,
      add_sub_cancel]

/-- **The satellite by core circles is the link itself.** -/
theorem pushMap_core_eq_mk (x v : Rˣ) (z : R) {k : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : IsTubularFamily L E)
    (K : ClosedLink (univ : Set ℂ))
    (hK : K.1.points = ⋃ i, framedPointsOn (L.toFun i) (L.framing i) univ) :
    ClosedSkein.pushMap hE.isEmbeddingFamily x v z
        (fun _ => Annulus.braidClosure x v z (1 : Braid.BraidGroup 1)) =
      ClosedSkein.mk x v z K := by
  have hc : ∀ t, cyl (3 / 2, 0) t ∈ thickening Annulus.region := fun t =>
    mem_thickening_core t
  have hd : Differentiable ℝ (fun t => cyl (3 / 2, 0) t) := fun t => by
    simpa using (hasDerivAt_core 1 t).differentiableAt
  simp only [Annulus.braidClosure_one_strand]
  rw [ClosedSkein.pushMap_mk]
  refine ClosedSkein.mk_congr (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
  show (pushUnion E fun i => Annulus.coreCircle.1).points = _
  rw [hE.isEmbeddingFamily.points_pushUnion fun _ => Annulus.coreCircle.2, hK]
  refine iUnion_congr fun i => ?_
  rw [Annulus.points_coreCircle, ← hE.isEmbeddingFamily.framedPointsOn_comp i hd hc univ,
    show (fun t => E i (cyl (3 / 2, 0) t)) = L.toFun i from funext fun t => (hE.2 i t).1]
  exact framedPointsOn_eq_of_field _ _ _ fun t => (hE.2 i t).2

/-- The diagram with a single cell: one row, of length `1`. -/
theorem exists_singleCell :
    ∃ μ : YoungDiagram, μ.colLen 0 = 1 ∧ μ.cells.card = 1 ∧
      ∀ i, μ.rowLen i = if i = 0 then 1 else 0 := by
  let μ : YoungDiagram := ⟨{(0, 0)}, fun a b hb ha => by
    simp only [Finset.coe_singleton, mem_singleton_iff] at ha ⊢
    subst ha
    exact le_antisymm hb (by simp [Prod.le_def])⟩
  have hmem : ∀ c : ℕ × ℕ, c ∈ μ ↔ c = (0, 0) := fun c => Finset.mem_singleton
  refine ⟨μ, ?_, Finset.card_singleton _, fun i => ?_⟩
  · refine le_antisymm ?_ (YoungDiagram.mem_iff_lt_colLen.1 ((hmem _).2 rfl))
    by_contra hc
    simpa using (hmem _).1 (YoungDiagram.mem_iff_lt_colLen.2
      (show 1 < μ.colLen 0 by omega))
  · split_ifs with hi
    · subst hi
      refine le_antisymm ?_ (YoungDiagram.mem_iff_lt_rowLen.1 ((hmem _).2 rfl))
      by_contra hc
      simpa using (hmem _).1 (YoungDiagram.mem_iff_lt_rowLen.2
        (show 1 < μ.rowLen 0 by omega))
    · by_contra hc
      simpa [hi] using (hmem _).1 (YoungDiagram.mem_iff_lt_rowLen.2
        (show 0 < μ.rowLen i by omega))

/-- A link with the framed points of the trivial circle is `(v⁻¹ - v) / z` times the empty link,
cleared of the denominator. -/
theorem z_smul_mk_eq_of_points_eq (x v : Rˣ) (z : R) (O : ClosedLink (univ : Set ℂ))
    (hO : O.1.points = trivialCircle) :
    z • ClosedSkein.mk x v z O =
      ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
  have he : (ClosedLink.empty (univ : Set ℂ)).1.points = ∅ :=
    (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩
  have hmem : Finsupp.single (Quot.mk _ (ClosedLink.empty univ)) ((↑v⁻¹ : R) - v) -
      Finsupp.single (Quot.mk _ O) z ∈ circleRelators (univ : Set ℂ) v z := by
    refine ⟨id, _, _, ⟨Skein.isOrientedBall_id, fun p _ => by simp [thickening]⟩, ?_, ?_, ?_, rfl⟩
    · show _ ∩ _ = _
      rw [he]
      simp
    · show _ ∩ _ = _
      rw [hO]
      simp
    · show _ \ _ = _ \ _
      rw [he, hO]
      ext q
      simpa using fun hq => PlaneCircle.mem_standardBall_of_mem_points
        (PlaneCircle.points_circle.symm ▸ hq)
  symm
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ?_))
  simpa [Finsupp.smul_single] using hmem

end Homfly

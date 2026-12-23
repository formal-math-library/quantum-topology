/-
Minimal cut systems of compact surfaces.
-/
import Canon.Lemmas.FurtherNotions.CutComplex.CurveFamilies
import Canon.Lemmas.FurtherNotions.CutComplex.Families
import Canon.Lemmas.FurtherNotions.CutComplex.Homeomorph

/-!
# Minimal cut systems of compact surfaces

On a compact connected surface the minimal cut systems are the families of disjoint curves in the
interior, as many as the genus, that together do not separate.  So a sphere with holes, such as an
annulus, has one minimal cut system, without cuts.  A minimal cut system is given by the isotopy
classes of its cuts.

## Main results

* `FurtherNotions.CutComplex.exists_eq_range_of_isMinimal`, `FurtherNotions.CutComplex.isMinimal_range`:
  minimal cut systems and curves that together do not separate.
* `FurtherNotions.CutComplex.mk_eq_mk_of_isMinimal`: minimal cut systems with cuts in the same isotopy
  classes are equal.
* `FurtherNotions.CutComplex.isCutSystem_empty`,
  `FurtherNotions.CutComplex.isMinimal_iff_of_isCutSystem_empty`: spheres with holes.
-/

open Set Function
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

open Surface FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

section General

variable {X : ESurface I S} {C D : Set (Set S)}

/-- Minimality may be seen on any family of cuts. -/
theorem isMinimal_mk (hC : X.IsCutSystem C) :
    (ESurface.CutSystem.mk C hC).IsMinimal ↔ ∀ c, ¬ X.IsRemovableCut C c := by
  refine ⟨fun ⟨D, hD, he, hmin⟩ c hc => ?_, fun h => ⟨C, hC, rfl, h⟩⟩
  obtain ⟨k, -, rfl⟩ := exists_homeomorph_of_mk_eq he.symm
  exact hmin (k '' c) ⟨mem_image_of_mem _ hc.1, mapFamily_sdiff (f := k) ▸ isCutSystem_map X hc.2⟩

/-- If some cuts of a cut system are a cut system, then so are any cuts that contain them. -/
theorem isCutSystem_between {B : Set (Set S)} (hB : X.IsCutSystem B) (hBD : B ⊆ D)
    (hC : X.IsCutSystem C) (hDC : D ⊆ C) : X.IsCutSystem D where
  finite := hC.finite.subset hDC
  isSimpleClosedCurve d hd := hC.isSimpleClosedCurve d (hDC hd)
  disjoint_boundary d hd := hC.disjoint_boundary d (hDC hd)
  pairwise_disjoint := hC.pairwise_disjoint.mono hDC
  planar x hx :=
    have h : (⋃₀ D)ᶜ ⊆ (⋃₀ B)ᶜ := compl_subset_compl.2 (sUnion_mono hBD)
    exists_isEmbedding_sphere_mono (connectedComponentIn_mono x h) (hB.planar x (h hx))

/-- An e-surface that needs no cuts has one minimal cut system, without cuts. -/
theorem isMinimal_iff_of_isCutSystem_empty (h : X.IsCutSystem ∅) {s : X.CutSystem} :
    s.IsMinimal ↔ s = ESurface.CutSystem.mk ∅ h := by
  refine ⟨?_, by rintro rfl; exact (isMinimal_mk h).2 fun c hc => hc.1.elim⟩
  rintro ⟨C, hC, rfl, hmin⟩
  obtain rfl | ⟨c, hc⟩ := C.eq_empty_or_nonempty
  · rfl
  · exact (hmin c ⟨hc, isCutSystem_between h (empty_subset _) hC sdiff_subset⟩).elim

/-- A sphere with holes, such as an annulus, needs no cuts. -/
theorem isCutSystem_empty (X : ESurface I S) {n p : ℕ} (hS : IsOfType S 0 n p) : X.IsCutSystem ∅ :=
  ⟨finite_empty, by simp, by simp, pairwise_empty _, fun x _ => by
    obtain ⟨f, hf⟩ := hS.exists_isEmbedding_sphere
    exact ⟨fun p => f p.1, hf.comp Topology.IsEmbedding.subtypeVal⟩⟩

end General

section Compact

variable (X : ESurface I S) {g n : ℕ} {C D : Set (Set S)} {c : Fin g → Set S}

/-- The cuts of a cut system consist of planar points. -/
theorem isPlanarAt_of_mem_cut {X : ESurface I S} (hC : X.IsCutSystem C) {c : Set S} (hc : c ∈ C)
    {x : S} (hx : x ∈ c) : IsPlanarAt x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  have h := disjoint_left.1 (hC.disjoint_boundary c hc) hx
  rwa [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two, mem_ofPred_eq, not_not] at h

/-- Disjoint curves in the interior of a compact surface that together do not separate, as many as
the genus, are a cut system. -/
theorem isCutSystem_range_of_isPlanarAt (hS : IsOfType S g n 0)
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hci : ∀ i, ∀ x ∈ c i, IsPlanarAt x)
    (hd : Pairwise (Disjoint on c)) (hconn : IsConnected (⋃ i, c i)ᶜ) :
    X.IsCutSystem (range c) where
  finite := finite_range c
  isSimpleClosedCurve := forall_mem_range.2 hc
  disjoint_boundary := forall_mem_range.2 fun i => by
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
    rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
    exact disjoint_left.2 fun x hx h => h (hci i x hx)
  pairwise_disjoint := hd.range_pairwise
  planar x _ := exists_isEmbedding_sphere_mono (connectedComponentIn_subset _ _) (by
    rw [sUnion_range]
    exact exists_isEmbedding_compl_iUnion hS hc hci hd (Fintype.card_fin g) hconn)

/-- Disjoint curves of a closed surface that together do not separate, as many as the genus, are a
cut system. -/
theorem isCutSystem_range (hS : IsOfType S g 0 0) (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) (hconn : IsConnected (⋃ i, c i)ᶜ) : X.IsCutSystem (range c) :=
  isCutSystem_range_of_isPlanarAt X hS hc (fun _ x _ => hS.isPlanarAt_of_closed x) hd hconn

variable {X} (hS : IsOfType S g n 0)

include hS

/-- Among the cuts of a compact surface there are as many as the genus that together do not
separate. -/
theorem exists_range_subset (hC : X.IsCutSystem C) :
    ∃ c : Fin g → Set S, range c ⊆ C ∧ Injective c ∧ IsConnected (⋃ i, c i)ᶜ := by
  have := hC.finite.fintype
  let e := Fintype.equivFin C
  have hU : (⋃ i, (e.symm i : Set S)) = ⋃₀ C := by
    rw [sUnion_eq_iUnion]
    exact e.symm.surjective.iUnion_comp fun c : C => (c : Set S)
  obtain ⟨T, hT, hconn⟩ := exists_isConnected_compl_of_planar hS
    (fun i => hC.isSimpleClosedCurve _ (e.symm i).2)
    (fun i x hx => isPlanarAt_of_mem_cut hC (e.symm i).2 hx)
    (fun i j hij => hC.pairwise_disjoint (e.symm i).2 (e.symm j).2
      ((Subtype.val_injective.comp e.symm.injective).ne hij)) (hU ▸ hC.planar)
  let t := (T.equivFinOfCardEq hT).symm
  refine ⟨fun k => e.symm (t k), by rintro _ ⟨k, rfl⟩; exact (e.symm (t k)).2,
    Subtype.val_injective.comp (e.symm.injective.comp (Subtype.val_injective.comp t.injective)), ?_⟩
  convert hconn using 2
  rw [t.surjective.iUnion_comp fun i : T => (e.symm i : Set S), iUnion_subtype]

/-- A minimal cut system of a compact surface has as many cuts as the genus, and together they do
not separate. -/
theorem exists_eq_range_of_isMinimal (hC : X.IsCutSystem C)
    (hmin : (ESurface.CutSystem.mk C hC).IsMinimal) :
    ∃ c : Fin g → Set S, C = range c ∧ Pairwise (Disjoint on c) ∧ IsConnected (⋃ i, c i)ᶜ := by
  obtain ⟨c, hcC, hci, hconn⟩ := exists_range_subset hS hC
  have hd : Pairwise (Disjoint on c) := fun i j hij =>
    hC.pairwise_disjoint (hcC (mem_range_self i)) (hcC (mem_range_self j)) (hci.ne hij)
  refine ⟨c, hcC.antisymm' fun d hdC => by_contra fun hdc => ?_, hd, hconn⟩
  have h := isCutSystem_range_of_isPlanarAt X hS
    (fun i => hC.isSimpleClosedCurve _ (hcC (mem_range_self i)))
    (fun i x hx => isPlanarAt_of_mem_cut hC (hcC (mem_range_self i)) hx) hd hconn
  exact (isMinimal_mk hC).1 hmin d ⟨hdC, isCutSystem_between h
    (fun x hx => ⟨hcC hx, fun e => hdc (e ▸ hx)⟩) hC sdiff_subset⟩

/-- A cut system of a compact surface with no more cuts than the genus is minimal. -/
theorem isMinimal_range (hC : X.IsCutSystem (range c)) :
    (ESurface.CutSystem.mk _ hC).IsMinimal := by
  refine (isMinimal_mk hC).2 fun d hd => ?_
  obtain ⟨e, he, hei, -⟩ := exists_range_subset hS hd.2
  have h1 := ncard_le_ncard he hd.2.finite
  have h2 := ncard_sdiff_singleton_lt_of_mem hd.1 (finite_range c)
  have h3 := ncard_image_le (f := c) finite_univ
  rw [← image_univ, ncard_image_of_injective _ hei] at h1
  rw [image_univ] at h3
  omega

/-- **A minimal cut system is given by the isotopy classes of its cuts.** -/
theorem mk_eq_mk_of_isMinimal (hC : X.IsCutSystem C) (hD : X.IsCutSystem D)
    (hCm : (ESurface.CutSystem.mk C hC).IsMinimal) (hDm : (ESurface.CutSystem.mk D hD).IsMinimal)
    (h : ∀ c ∈ C, ∃ d ∈ D, IsotopicWithCompactSupport c d) :
    ESurface.CutSystem.mk C hC = .mk D hD := by
  obtain ⟨c, rfl, hcd, hconn⟩ := exists_eq_range_of_isMinimal hS hC hCm
  obtain ⟨d, rfl, hdd, -⟩ := exists_eq_range_of_isMinimal hS hD hDm
  have hc : ∀ i, IsSimpleClosedCurve (c i) := fun i => hC.isSimpleClosedCurve _ (mem_range_self i)
  have hci : ∀ i, ∀ x ∈ c i, IsPlanarAt x := fun i x => isPlanarAt_of_mem_cut hC (mem_range_self i)
  have hf : ∀ i, ∃ k, IsotopicWithCompactSupport (c i) (d k) := fun i => by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h _ (mem_range_self i)
    exact ⟨k, hk⟩
  choose f hf using hf
  have hfi : Injective f := fun i k hik => curveClass_injective hS hc hci hcd hconn
    (CurveClass.mk_eq_mk_iff.2 ((hf i).trans (hik ▸ (hf k).symm)))
  refine Quotient.sound (?_ : IsotopicWithCompactSupport (⋃₀ range c) (⋃₀ range d))
  rw [sUnion_range, sUnion_range, ← (Finite.injective_iff_surjective.1 hfi).iUnion_comp d]
  exact isotopicWithCompactSupport_iUnion_of_isConnected hS hc hci hcd hconn
    (fun i => hD.isSimpleClosedCurve _ (mem_range_self _))
    (fun i x => isPlanarAt_of_mem_cut hD (mem_range_self _)) (fun i k hik => hdd (hfi.ne hik)) hf

end Compact

end FurtherNotions.CutComplex

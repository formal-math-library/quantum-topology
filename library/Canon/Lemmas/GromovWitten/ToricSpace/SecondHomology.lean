import Canon.Lemmas.GromovWitten.ToricSpace.PieceHomology
import Canon.Lemmas.SingularHomology.RelativeHomotopy

/-!
# The second homology of the toric threefold of a triangulation

The discs of the vertices are a basis of the second homology of the toric threefold relative to its
torus. Their boundaries are the rays, so the second homology is the group of the relations among the
rays, and the coefficient at a vertex is the intersection number with its divisor.

## Main results

* `GromovWitten.ToricTriangulation.exists_secondHomology_equiv`: the second homology.
-/

open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The unit circles of discs are related as their vertices. -/
theorem sum_smul_discLoop_eq_zero_iff (σ : Fin X.numTriangles) (c : X.Vertex → ℤ) :
    ∑ p, c p • circleClass (discLoop p) = 0 ↔ ∀ i, ∑ p, c p * X.bary σ i p.1 = 0 := by
  obtain ⟨w, hw, hloop, -⟩ := exists_winding_torus σ
  rw [← map_eq_zero_iff w hw, funext_iff]
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, hloop, smul_eq_mul, Pi.zero_apply]

/-! ### The homology relative to the torus -/

/-- The discs of all vertices are a basis of the second homology relative to the torus. -/
theorem exists_basis_discClass : ∃ b : Module.Basis X.Vertex ℤ
    (relativeHomology ℤ univ (X.piece ∅) (subset_univ _) 2),
    ∀ p, b p = discClass p (subset_univ _) (subset_univ _) subset_rfl := by
  have hW : X.piece univ = univ := eq_univ_of_forall fun x => by
    obtain ⟨z, rfl⟩ := point_surjective x
    exact point_mem_piece.2 fun p hp => (hp trivial).elim
  obtain ⟨h1, h2⟩ := basis_discClass (S := univ) (A := univ) (fun _ => Iff.rfl) hW.symm
    (subset_univ _) fun _ => subset_univ _
  exact ⟨(Module.Basis.mk h1 h2).reindex (Equiv.Set.univ _), fun p => by
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    rfl⟩

/-- Relative to the complement of its divisor, no multiple of the disc of a vertex is zero. -/
theorem eq_zero_of_smul_discClass {p : X.Vertex} {n : ℤ}
    (h : n • discClass p (subset_univ (X.piece {p.1}ᶜ)) (subset_univ _) (torus_subset_piece _) =
      0) : n = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_discClass (X := X)
  have h1 := torus_subset_piece (X := X) {p.1}ᶜ
  have hid (A B : Set X.ComplexPoints) (h : A ⊆ B) : MapsTo (ContinuousMap.id _) A B := h
  have h2 : (relativeHomology.map ℤ (ContinuousMap.id _) (h1.trans (subset_univ _)) (subset_univ _)
      (hid univ univ subset_rfl) (hid _ _ h1) 2).hom (n • b p) = 0 := by
    rw [hb, map_zsmul, map_id_discClass, h]
  -- the multiple comes from the complement of the divisor, where the other discs span
  obtain ⟨z, hz⟩ := relativeHomology.exists_map_eq_of_map_eq_zero ℤ (subset_univ _) h1 h2
  have h3 : (b.coord p).comp (relativeHomology.map ℤ (ContinuousMap.id _) h1 (subset_univ _)
      (hid _ _ (subset_univ _)) (hid _ _ subset_rfl) 2).hom = 0 := by
    refine LinearMap.ext_on_range (top_le_iff.1 (basis_discClass (S := {p}ᶜ) (A := {p.1}ᶜ)
      (fun q => Subtype.ext_iff.not) rfl h1 fun q => piece_mono (singleton_subset_iff.2 fun h =>
        q.2 (Subtype.ext h))).2) fun q => ?_
    rw [LinearMap.comp_apply, map_id_discClass, ← hb, Module.Basis.coord_apply,
      Module.Basis.repr_self, LinearMap.zero_apply]
    exact Finsupp.single_eq_of_ne fun hq => q.2 hq.symm
  have h4 : b.coord p (n • b p) = 0 := hz ▸ LinearMap.congr_fun h3 z
  rwa [map_zsmul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h4

/-- Relations among the rays, in the coordinates of a triangle. -/
theorem mapDomain_mem_secondHomology_iff (σ : Fin X.numTriangles) (f : X.Vertex →₀ ℤ) :
    f.mapDomain Subtype.val ∈ X.secondHomology ↔ ∀ i, ∑ p, f p * X.bary σ i p.1 = 0 := by
  have h1 : Finsupp.linearCombination ℤ (fun p : ℤ × ℤ => (p, (1 : ℤ))) (f.mapDomain Subtype.val) =
      ((∑ p, f p * p.1.1, ∑ p, f p * p.1.2), ∑ p, f p) := by
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype f _ (by simp)]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have h2 (p : ℤ × ℤ) (hp : ∀ σ i, X.vertex σ i ≠ p) : f.mapDomain Subtype.val p = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ =>
      have ⟨σ, i, h⟩ := q.2
      hp σ i (h.trans hq)
  refine (and_iff_right h2).trans ?_
  rw [h1]
  constructor
  · intro h i
    obtain ⟨h3, h4, h5⟩ : ∑ p, f p * p.1.1 = 0 ∧ ∑ p, f p * p.1.2 = 0 ∧ ∑ p, f p = 0 := by
      simpa [Prod.ext_iff, and_assoc] using h
    calc ∑ p, f p * X.bary σ i p.1
        = ((X.vertex σ (i + 1)).2 - (X.vertex σ (i + 2)).2) * (∑ p, f p * p.1.1) +
          ((X.vertex σ (i + 2)).1 - (X.vertex σ (i + 1)).1) * (∑ p, f p * p.1.2) +
          planeDet (X.vertex σ (i + 1)) (X.vertex σ (i + 2)) * ∑ p, f p := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [bary, planeDet, Prod.fst_sub, Prod.snd_sub]
          ring
      _ = 0 := by rw [h3, h4, h5, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  · intro h
    have h3 (a b c : ℤ) : ∑ p, f p * (a * p.1.1 + b * p.1.2 + c) = 0 := by
      have h4 (p : X.Vertex) : f p * (a * p.1.1 + b * p.1.2 + c) = ∑ i, f p * X.bary σ i p.1 *
          (a * (X.vertex σ i).1 + b * (X.vertex σ i).2 + c) := by
        rw [← sum_bary σ p.1 a b c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      rw [Finset.sum_congr rfl fun p _ => h4 p, Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, h i, zero_mul]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simpa using h3 1 0 0
    · simpa using h3 0 1 0
    · simpa using h3 0 0 1

/-- A relation among the rays in the coordinates of a triangle. -/
theorem sum_mul_bary_eq_zero {g : ℤ × ℤ →₀ ℤ} (hg : g ∈ X.secondHomology) (σ : Fin X.numTriangles)
    (i : Fin 3) : ∑ p : X.Vertex, g p.1 * X.bary σ i p.1 = 0 := by
  have h := Finsupp.mapDomain_comapDomain _ (Subtype.val_injective (p := fun p => ∃ σ i,
    X.vertex σ i = p)) g fun p hp => by
      by_contra h
      exact Finsupp.mem_support_iff.1 hp (hg.1 p fun σ i hi => h ⟨⟨p, σ, i, hi⟩, rfl⟩)
  exact (mapDomain_mem_secondHomology_iff σ _).1 (h.symm ▸ hg) i

/-! ### The second homology -/

/-- The torus lies in a contractible chart, so its second homology vanishes in the threefold. -/
theorem injective_toRelative_torus :
    Function.Injective (ZeroSetChart.toRelative ℤ (X.piece ∅) 2).hom := by
  let U := X.piece (range (X.vertex ⟨0, X.numTriangles_pos⟩))
  have hU : ContractibleSpace U :=
    ((isOpenEmbedding_chartMap _).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_chartMap _))).symm.contractibleSpace
  have h0 := subsingleton_homology_of_contractibleSpace (X := U) two_ne_zero
  have h1 : inclusionHomologyMap ℤ univ (X.piece ∅) (subset_univ _) 2 =
      inclusionHomologyMap ℤ U (X.piece ∅) (torus_subset_piece _) 2 ≫
        inclusionHomologyMap ℤ univ U (subset_univ _) 2 := by
    rw [inclusionHomologyMap, inclusionHomologyMap, inclusionHomologyMap,
      ← HomologicalComplex.homologyMap_comp, inclusionChainMap, inclusionChainMap,
      inclusionChainMap, ← singularChainMap_comp]
    rfl
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨y, hy⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ univ (X.piece ∅) _ 2 _).1 hc
  refine (bijective_toUniv X.ComplexPoints 2).1 (hy.symm.trans ?_)
  rw [h1, map_zero, ModuleCat.comp_apply, Subsingleton.elim ((inclusionHomologyMap ℤ U _ _ 2) y) 0,
    map_zero]

/-- The classes relative to the torus that come from absolute classes are the relations among the
rays. -/
theorem exists_toRelative_eq_iff (σ : Fin X.numTriangles) (f : X.Vertex → ℤ) :
    (∃ c, (ZeroSetChart.toRelative ℤ (X.piece ∅) 2).hom c =
      ∑ p, f p • discClass p (subset_univ _) (subset_univ _) subset_rfl) ↔
      ∀ i, ∑ p, f p * X.bary σ i p.1 = 0 := by
  rw [← sum_smul_discLoop_eq_zero_iff]
  have h := relativeHomology.boundary_eq_zero_iff ℤ univ (X.piece ∅) (subset_univ _) 1
    (∑ p, f p • discClass p (subset_univ _) (subset_univ _) subset_rfl)
  simp only [map_sum, map_zsmul, boundary_discClass] at h
  refine Iff.trans ?_ h.symm
  exact ((bijective_toUniv X.ComplexPoints 2).2.exists (p := fun x =>
    (relativeHomology.fromAbsolute ℤ univ (X.piece ∅) (subset_univ _) 2).hom x = _)).symm

/-- **The second homology of the toric threefold** is the group of the relations among the rays. The
coefficient of a class at a vertex is its intersection number with the divisor of the vertex: near
the divisor the class is that multiple of the transverse disc. -/
theorem exists_equiv_toRelative (X : ToricTriangulation) :
    ∃ Φ : (singularChainComplexB ℤ X.ComplexPoints).homology 2 ≃ₗ[ℤ] X.secondHomology,
      ∀ c (p : X.Vertex), (ZeroSetChart.toRelative ℤ (X.piece {p.1}ᶜ) 2).hom c =
        (Φ c).1 p.1 • discClass p (subset_univ _) (subset_univ _) (torus_subset_piece _) := by
  obtain ⟨b, hb⟩ := exists_basis_discClass (X := X)
  let σ : Fin X.numTriangles := ⟨0, X.numTriangles_pos⟩
  let J := (ZeroSetChart.toRelative ℤ (X.piece ∅) 2).hom
  have hsum (f : X.Vertex →₀ ℤ) : b.repr.symm f =
      ∑ p, f p • discClass p (subset_univ _) (subset_univ _) subset_rfl := by
    apply b.repr.injective
    simp only [← hb, map_sum, map_zsmul, LinearEquiv.apply_symm_apply, Module.Basis.repr_self]
    ext p
    simp
  have hJ (f : X.Vertex →₀ ℤ) : (∃ c, J c = b.repr.symm f) ↔
      f.mapDomain Subtype.val ∈ X.secondHomology := by
    rw [mapDomain_mem_secondHomology_iff σ, ← exists_toRelative_eq_iff σ, hsum]
  let L : (singularChainComplexB ℤ X.ComplexPoints).homology 2 →ₗ[ℤ] (ℤ × ℤ →₀ ℤ) :=
    (Finsupp.lmapDomain ℤ ℤ Subtype.val).comp (b.repr.toLinearMap.comp J)
  have hL (c) : L c ∈ X.secondHomology :=
    (hJ (b.repr (J c))).1 ⟨c, (b.repr.symm_apply_apply _).symm⟩
  refine ⟨LinearEquiv.ofBijective (L.codRestrict _ hL) ⟨fun c c' h => ?_, fun g => ?_⟩,
    fun c p => ?_⟩
  · have h1 : L c = L c' := congrArg Subtype.val h
    exact injective_toRelative_torus (b.repr.injective
      (Finsupp.mapDomain_injective Subtype.val_injective h1))
  · have hg := Finsupp.mapDomain_comapDomain _ (Subtype.val_injective (p := fun p => ∃ σ i,
      X.vertex σ i = p)) g.1 fun p hp => by
        by_contra h
        exact Finsupp.mem_support_iff.1 hp (g.2.1 p fun σ i hi => h ⟨⟨p, σ, i, hi⟩, rfl⟩)
    obtain ⟨c, hc⟩ := (hJ _).2 (hg.symm ▸ g.2)
    refine ⟨c, Subtype.ext (Eq.trans ?_ hg)⟩
    change Finsupp.mapDomain Subtype.val (b.repr (J c)) = _
    rw [hc, LinearEquiv.apply_symm_apply]
  · have hid : MapsTo (ContinuousMap.id X.ComplexPoints) (X.piece ∅) (X.piece {p.1}ᶜ) :=
      torus_subset_piece _
    have h1 : (ZeroSetChart.toRelative ℤ (X.piece {p.1}ᶜ) 2).hom c =
        (relativeHomology.map ℤ (ContinuousMap.id _) (subset_univ _) (subset_univ _)
          (mapsTo_univ _ _) hid 2).hom (J c) := by
      have h := ZeroSetChart.toRelative_naturality ℤ (ContinuousMap.id X.ComplexPoints) (X.piece ∅)
        (X.piece {p.1}ᶜ) hid 2
      rw [singularChainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp] at h
      exact congrArg (fun f => f.hom c) h.symm
    have h2 : J c = ∑ q, b.repr (J c) q •
        discClass q (subset_univ _) (subset_univ _) subset_rfl := by
      rw [← hsum, LinearEquiv.symm_apply_apply]
    have h3 : (L c) p.1 = b.repr (J c) p := Finsupp.mapDomain_apply Subtype.val_injective _ _
    change _ = (L c) p.1 • _
    refine h1.trans ((congrArg _ h2).trans ?_)
    rw [h3, map_sum, Finset.sum_eq_single p]
    · rw [map_zsmul, map_id_discClass]
    · intro q _ hq
      rw [map_zsmul, map_id_discClass, discClass_eq_zero, zsmul_zero]
      exact piece_mono (singleton_subset_iff.2 fun h => hq (Subtype.ext h))
    · simp

/-! ### The invariant curves -/

namespace InteriorSide

variable (e : X.InteriorSide)

/-- The class of the invariant curve of a side. -/
def lineHomology : (singularChainComplexB ℤ X.ComplexPoints).homology 2 :=
  (HomologicalComplex.homologyMap (singularChainMap ℤ e.line) 2).hom lineClass

/-- The class of the invariant curve relative to an open subset, from a part of the line. -/
theorem toRelative_lineHomology_eq {B : Set (OnePoint ℂ)} {S : Set X.ComplexPoints}
    (h : MapsTo e.line B S) :
    (ZeroSetChart.toRelative ℤ S 2).hom e.lineHomology =
      (relativeHomology.map ℤ e.line (subset_univ _) (subset_univ _) (mapsTo_univ _ _) h 2).hom
        ((ZeroSetChart.toRelative ℤ B 2).hom lineClass) :=
  congrArg (fun f => f.hom lineClass) (ZeroSetChart.toRelative_naturality ℤ e.line B S h 2).symm

/-- The invariant curve misses the divisors of the other vertices. -/
theorem toRelative_lineHomology_eq_zero {p : X.Vertex} (h₁ : p.1 ∉ range (X.vertex e.source.1))
    (h₂ : p.1 ∉ range (X.vertex e.target.1)) :
    (ZeroSetChart.toRelative ℤ (X.piece {p.1}ᶜ) 2).hom e.lineHomology = 0 := by
  have h : MapsTo e.line univ (X.piece {p.1}ᶜ) := fun x _ => by
    cases x with
    | infty => exact chartMap_mem_piece.2 fun i hi => (h₂ ⟨i, not_not.1 hi⟩).elim
    | coe u => exact chartMap_mem_piece.2 fun i hi => (h₁ ⟨i, not_not.1 hi⟩).elim
  have := relativeHomology.subsingleton_of_subset ℤ (subset_univ (univ : Set (OnePoint ℂ)))
    subset_rfl 2
  rw [e.toRelative_lineHomology_eq h,
    Subsingleton.elim ((ZeroSetChart.toRelative ℤ univ 2).hom _) 0, map_zero]

/-- The invariant curve meets the divisor of the third vertex of the first triangle once. -/
theorem toRelative_lineHomology {p : X.Vertex} (hp : X.apex e.source = p.1) :
    (ZeroSetChart.toRelative ℤ (X.piece {p.1}ᶜ) 2).hom e.lineHomology =
      discClass p (subset_univ _) (subset_univ _) (torus_subset_piece _) := by
  have hv {i : Fin 3} : X.vertex e.source.1 i = p.1 ↔ i = e.source.2 + 2 := by
    rw [← hp, apex, (X.vertex_injective _).eq_iff]
  have h : MapsTo e.line {((0 : ℂ) : OnePoint ℂ)}ᶜ (X.piece {p.1}ᶜ) := fun x hx => by
    cases x with
    | infty => exact chartMap_mem_piece.2 fun i hi => (e.apex_source_notMem
        ⟨i, (not_not.1 hi).trans hp.symm⟩).elim
    | coe u =>
      refine chartMap_mem_piece.2 fun i hi => ?_
      rw [hv.1 (not_not.1 hi), Pi.single_eq_same]
      exact fun hu => hx (congrArg _ hu)
  rw [e.toRelative_lineHomology_eq h, toRelative_lineClass]
  -- the line is moved to the disc
  let H : C(ℂ × unitInterval, X.ComplexPoints) :=
    ⟨fun x => X.chartMap e.source.1 (Function.update (fun _ => (x.2 : ℂ)) (e.source.2 + 2) x.1),
      (isOpenEmbedding_chartMap _).continuous.comp
        (Continuous.update (by fun_prop) _ (by fun_prop))⟩
  have h2 : MapsTo (e.line.comp planeToLine) ({0}ᶜ : Set ℂ) (X.piece {p.1}ᶜ) :=
    h.comp mapsTo_planeToLine
  have h3 := relativeHomology.map_eq_of_homotopy ℤ h2
    ((mapsTo_disc_compl p).mono_right (torus_subset_piece {p.1}ᶜ)) H (fun u => ?_) (fun u => ?_)
    (fun u hu s => ?_) 2
  · rw [discClass, ← h3]
    exact congrArg (fun f => f.hom planeClass) (relativeHomology.map_comp_eq_map ℤ
      (f := planeToLine) (g := e.line) rfl (subset_univ _) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) mapsTo_planeToLine (mapsTo_univ _ _) h (mapsTo_univ _ _) h2 2)
  · exact congrArg (X.chartMap _)
      (congrArg (Function.update · _ u) (funext fun _ => Complex.ofReal_zero))
  · refine Eq.trans (congrArg (X.chartMap _) (funext fun i => ?_))
      (disc_eq_chartMap (Or.inr ⟨_, hp⟩)).symm
    rw [← hp, apex, bary_vertex]
    by_cases hi : i = e.source.2 + 2
    · rw [if_pos hi, zpow_one, hi, Function.update_self]
    · rw [if_neg hi, zpow_zero, Function.update_of_ne hi]
      exact Complex.ofReal_one
  · refine chartMap_mem_piece.2 fun i hi => ?_
    rw [hv.1 (not_not.1 hi), Function.update_self]
    exact hu

end InteriorSide

/-- **The second homology of the toric threefold.** It is the group of the relations among the rays.
The coefficient of a class at a vertex is its intersection number with the divisor of the vertex:
near the divisor the class is that multiple of the transverse disc. The fundamental classes of the
compact invariant curves are the curve classes. -/
theorem exists_secondHomology_equiv (X : ToricTriangulation) :
    ∃ Φ : (singularChainComplexB ℤ X.ComplexPoints).homology 2 ≃ₗ[ℤ] X.secondHomology,
      (∀ c (p : X.Vertex), (ZeroSetChart.toRelative ℤ (X.piece {p.1}ᶜ) 2).hom c =
        (Φ c).1 p.1 • discClass p (subset_univ _) (subset_univ _) (torus_subset_piece _)) ∧
      ∀ e : X.InteriorSide, (Φ e.lineHomology).1 = curveClass e := by
  obtain ⟨Φ, hΦ⟩ := X.exists_equiv_toRelative
  refine ⟨Φ, hΦ, fun e => ?_⟩
  set c := (Φ e.lineHomology).1 with hc
  -- the coefficient at the third vertex of the first triangle
  have h1 : c (X.apex e.source) = 1 := by
    have h := (hΦ e.lineHomology ⟨X.apex e.source, _, _, rfl⟩).symm.trans
      (e.toRelative_lineHomology rfl)
    refine sub_eq_zero.1 (eq_zero_of_smul_discClass (p := ⟨X.apex e.source, _, _, rfl⟩) ?_)
    rw [sub_zsmul, one_zsmul, ← sub_eq_add_neg]
    exact sub_eq_zero.2 h
  -- the coefficients outside the two triangles
  have h2 (p : ℤ × ℤ) (h₁ : p ∉ range (X.vertex e.source.1))
      (h₂ : p ∉ range (X.vertex e.target.1)) : c p = 0 := by
    by_cases hp : ∃ σ i, X.vertex σ i = p
    · exact eq_zero_of_smul_discClass (p := ⟨p, hp⟩) ((hΦ e.lineHomology ⟨p, hp⟩).symm.trans
        (e.toRelative_lineHomology_eq_zero (p := ⟨p, hp⟩) h₁ h₂))
    · exact (Φ e.lineHomology).2.1 p fun σ i h => hp ⟨σ, i, h⟩
  have h3 (p : ℤ × ℤ) (hp : p ∉ range (X.vertex e.target.1)) (hr : X.apex e.source ≠ p) :
      c p = 0 := by
    refine h2 p (fun ⟨i, hi⟩ => ?_) hp
    have hcases (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by decide +revert
    obtain rfl | rfl | rfl := hcases e.source.2 i
    · exact hp ⟨_, e.vertex_target_succ.trans hi⟩
    · exact hp ⟨_, e.vertex_target.trans hi⟩
    · exact hr hi
  -- the relation gives the coefficients at the vertices of the second triangle
  have h4 (k : Fin 3) : c (X.vertex e.target.1 k) = -X.bary e.target.1 k (X.apex e.source) := by
    have h := sum_mul_bary_eq_zero (Φ e.lineHomology).2 e.target.1 k
    rw [← hc, Fintype.sum_eq_add (⟨X.vertex e.target.1 k, _, _, rfl⟩ : X.Vertex)
      ⟨X.apex e.source, _, _, rfl⟩ (fun h => e.apex_source_notMem ⟨k, congrArg Subtype.val h⟩)
      fun p hp => ?_] at h
    · rw [bary_vertex, if_pos rfl, h1, mul_one, one_mul] at h
      exact eq_neg_of_add_eq_zero_left h
    · by_cases hp' : p.1 ∈ range (X.vertex e.target.1)
      · obtain ⟨l, hl⟩ := hp'
        have hkl : k ≠ l := fun h => hp.1 (Subtype.ext (by rw [h]; exact hl.symm))
        rw [← hl, bary_vertex, if_neg hkl, mul_zero]
      · rw [h3 _ hp' fun h => hp.2 (Subtype.ext h.symm), zero_mul]
  ext q
  by_cases hq : q ∈ range (X.vertex e.target.1)
  · obtain ⟨k, rfl⟩ := hq
    rw [h4, e.curveClass_vertex_target]
  · rw [e.curveClass_of_notMem hq]
    split_ifs with h
    · rw [← h, h1]
    · exact h3 q hq h

end GromovWitten.ToricTriangulation

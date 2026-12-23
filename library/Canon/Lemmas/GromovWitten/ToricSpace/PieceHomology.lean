import Canon.Lemmas.GromovWitten.ToricSpace.Curves
import Canon.Lemmas.SingularHomology.HomotopicChainMap
import Canon.Lemmas.SingularHomology.PairUnion
import Canon.Lemmas.SingularHomology.TorusWinding

/-!
# The homology of the toric threefold relative to its torus

The discs of the vertices are a basis of the second homology of the toric threefold relative to its
torus, and the homology in lower degrees vanishes. This holds for each union of affine pieces.

## Main results

* `GromovWitten.ToricTriangulation.basis_discClass`: the homology of a union of affine pieces
  relative to the torus.
-/

open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The torus lies in every piece. -/
theorem torus_subset_piece (A : Set (ℤ × ℤ)) : X.piece ∅ ⊆ X.piece A := piece_mono (empty_subset A)

theorem mapsTo_disc_univ (p : X.Vertex) : MapsTo (disc p) univ (X.piece {p.1}) :=
  fun _ _ => disc_mem_piece (Or.inr rfl)

theorem mapsTo_disc_compl (p : X.Vertex) : MapsTo (disc p) ({0}ᶜ : Set ℂ) (X.piece ∅) :=
  fun _ hu => disc_mem_piece (Or.inl hu)

/-! ### Discs -/

/-- The class of the disc of a vertex, relative to a subset that contains the torus. -/
def discClass (p : X.Vertex) {W S : Set X.ComplexPoints} (h : S ⊆ W) (hW : X.piece {p.1} ⊆ W)
    (hS : X.piece ∅ ⊆ S) : relativeHomology ℤ W S h 2 :=
  (relativeHomology.map ℤ (disc p) (subset_univ _) h
    ((mapsTo_disc_univ p).mono_right hW) ((mapsTo_disc_compl p).mono_right hS) 2).hom planeClass

section Discs

variable {p : X.Vertex} {W S W' S' : Set X.ComplexPoints} {h : S ⊆ W} {h' : S' ⊆ W'}
  {hW : X.piece {p.1} ⊆ W} {hS : X.piece ∅ ⊆ S}

/-- Inclusions carry discs to discs. -/
theorem map_id_discClass (hA : MapsTo (ContinuousMap.id _) W W')
    (hB : MapsTo (ContinuousMap.id _) S S') :
    (relativeHomology.map ℤ (ContinuousMap.id _) h h' hA hB 2).hom (discClass p h hW hS) =
      discClass p h' (hW.trans hA) (hS.trans hB) :=
  congrArg (fun f => f.hom planeClass) (relativeHomology.map_comp_eq_map ℤ
    (ContinuousMap.id_comp (disc p)) (subset_univ _) h h' _ _ hA hB _ _ 2)

/-- The disc of a vertex is zero relative to a subset that contains it. -/
theorem discClass_eq_zero (hp : X.piece {p.1} ⊆ S) : discClass p h hW hS = 0 :=
  congrArg (fun f => f.hom planeClass) (relativeHomology.map_eq_zero_of_mapsTo ℤ (disc p)
    (subset_univ _) h _ _ ((mapsTo_disc_univ p).mono_right hp) 2)

/-- The boundary of the disc of a vertex is its unit circle. -/
theorem boundary_discClass :
    (relativeHomology.boundary ℤ W S h 1).hom (discClass p h hW hS) =
      circleClass ((restrictPair (disc p) ((mapsTo_disc_compl p).mono_right hS)).comp
        puncturedCircle) := by
  rw [← map_circleClass, ← boundary_planeClass]
  exact (congrArg (fun f => f.hom planeClass) (relativeHomology.boundary_naturality ℤ (disc p)
    (subset_univ _) h _ _ 1)).symm

end Discs

/-! ### The torus -/

/-- The unit circle of the disc of a vertex. -/
def discLoop (p : X.Vertex) : C(Circle, X.piece ∅) :=
  (restrictPair (disc p) (mapsTo_disc_compl p)).comp puncturedCircle

section Chart

variable (σ : Fin X.numTriangles) {A : Set (ℤ × ℤ)} (hA : A ⊆ range (X.vertex σ))

/-- The coordinates of the chart of a triangle on a piece. -/
def chartCoordinate : C(X.piece A, Fin 3 → ℂ) where
  toFun x := (isOpenEmbedding_chartMap σ).isEmbedding.toHomeomorph.symm
    ⟨x.1, (range_chartMap σ).symm ▸ piece_mono hA x.2⟩
  continuous_toFun := (Homeomorph.continuous _).comp (continuous_subtype_val.subtype_mk _)

theorem chartMap_chartCoordinate (x : X.piece A) : X.chartMap σ (chartCoordinate σ hA x) = x.1 :=
  congrArg Subtype.val ((isOpenEmbedding_chartMap σ).isEmbedding.toHomeomorph.apply_symm_apply _)

theorem chartCoordinate_ne_zero (x : X.piece A) {i : Fin 3} (hi : X.vertex σ i ∉ A) :
    chartCoordinate σ hA x i ≠ 0 :=
  chartMap_mem_piece.1 ((chartMap_chartCoordinate σ hA x).symm ▸ x.2) i hi

theorem chartCoordinate_eq {x : X.piece A} {u : Fin 3 → ℂ} (h : x.1 = X.chartMap σ u) :
    chartCoordinate σ hA x = u :=
  (isOpenEmbedding_chartMap σ).injective ((chartMap_chartCoordinate σ hA x).trans h)

/-- A coordinate that is not zero on a piece. -/
def unitCoordinate {i : Fin 3} (hi : X.vertex σ i ∉ A) : C(X.piece A, ({0}ᶜ : Set ℂ)) :=
  ⟨fun x => ⟨chartCoordinate σ hA x i, chartCoordinate_ne_zero σ hA x hi⟩,
    ((continuous_apply i).comp (chartCoordinate σ hA).continuous).subtype_mk _⟩

open Classical in
include hA in
/-- The piece is deformed into the torus. -/
theorem exists_homotopic_id : ∃ s : C(X.piece A, X.piece ∅),
    ((restrictPair (ContinuousMap.id _) fun _ h => torus_subset_piece A h).comp s).Homotopic
      (ContinuousMap.id (X.piece A)) := by
  let f (t : unitInterval) (x : X.piece A) (i : Fin 3) : ℂ :=
    if X.vertex σ i ∈ A then (1 - t) + t * chartCoordinate σ hA x i else chartCoordinate σ hA x i
  have hf : Continuous fun x : unitInterval × X.piece A => X.chartMap σ (f x.1 x.2) := by
    refine (isOpenEmbedding_chartMap σ).continuous.comp (continuous_pi fun i => ?_)
    have h := (continuous_apply i).comp (chartCoordinate σ hA).continuous
    by_cases hi : X.vertex σ i ∈ A
    · simp only [f, if_pos hi]
      exact (continuous_const.sub (by fun_prop)).add (.mul (by fun_prop) (h.comp continuous_snd))
    · simp only [f, if_neg hi]
      exact h.comp continuous_snd
  have hA' (t x) : X.chartMap σ (f t x) ∈ X.piece A := chartMap_mem_piece.2 fun i hi => by
    simp only [f, if_neg hi]
    exact chartCoordinate_ne_zero σ hA x hi
  have h0 (x) : X.chartMap σ (f 0 x) ∈ X.piece ∅ := chartMap_mem_piece.2 fun i _ => by
    by_cases hi : X.vertex σ i ∈ A
    · simp [f, hi]
    · simp only [f, if_neg hi]
      exact chartCoordinate_ne_zero σ hA x hi
  refine ⟨⟨fun x => ⟨_, h0 x⟩, (hf.comp (by fun_prop : Continuous fun x : X.piece A =>
    ((0 : unitInterval), x))).subtype_mk _⟩, ⟨⟨⟨fun x => ⟨_, hA' x.1 x.2⟩, hf.subtype_mk _⟩,
      fun x => rfl, fun x => Subtype.ext ?_⟩⟩⟩
  refine (congrArg (X.chartMap σ) (funext fun i => ?_)).trans (chartMap_chartCoordinate σ hA x)
  simp [f]

include hA in
/-- The homology of a piece comes from the torus. -/
theorem surjective_inclusionHomologyMap_piece (n : ℕ) : Function.Surjective
    (inclusionHomologyMap ℤ (X.piece A) (X.piece ∅) (torus_subset_piece A) n).hom := by
  obtain ⟨s, hs⟩ := exists_homotopic_id σ hA
  refine fun c => ⟨(HomologicalComplex.homologyMap (singularChainMap ℤ s) n).hom c, ?_⟩
  have h := homologyMap_singularChainMap_eq_of_homotopic ℤ hs n
  rw [singularChainMap_comp, HomologicalComplex.homologyMap_comp, singularChainMap_id,
    HomologicalComplex.homologyMap_id] at h
  exact congrArg (fun f => f.hom c) h

end Chart

/-- In the chart of a triangle the torus is the complex torus. -/
theorem image_chartMap_complexTorus (σ : Fin X.numTriangles) :
    X.chartMap σ '' complexTorus (Fin 3) = X.piece ∅ := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact chartMap_mem_piece.2 fun i _ => hu i
  · obtain ⟨u, rfl⟩ := (range_chartMap σ).symm ▸ torus_subset_piece (range (X.vertex σ)) hx
    exact ⟨u, fun i => chartMap_mem_piece.1 hx i (notMem_empty _), rfl⟩

/-- The torus in the chart of a triangle. -/
def torusChart (σ : Fin X.numTriangles) : complexTorus (Fin 3) ≃ₜ X.piece ∅ :=
  ((isOpenEmbedding_chartMap σ).isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (image_chartMap_complexTorus σ))

theorem unitCoordinate_comp_torusChart (σ : Fin X.numTriangles) (i : Fin 3) :
    (unitCoordinate σ (empty_subset _) (notMem_empty (X.vertex σ i))).comp
      (torusChart σ : C(complexTorus (Fin 3), X.piece ∅)) = torusCoordinate i :=
  ContinuousMap.ext fun u => Subtype.ext
    (congrFun (chartCoordinate_eq σ (empty_subset _) (x := torusChart σ u) (u := u.1) rfl) i)

theorem unitCoordinate_comp_discLoop (σ : Fin X.numTriangles) (i : Fin 3) (p : X.Vertex) :
    (unitCoordinate σ (empty_subset _) (notMem_empty (X.vertex σ i))).comp (discLoop p) =
      powerCircle (X.bary σ i p.1) :=
  ContinuousMap.ext fun z => Subtype.ext
    ((congrFun (chartCoordinate_eq σ (empty_subset _) (x := discLoop p z)
      (disc_eq_chartMap (Or.inl z.coe_ne_zero))) i).trans (Circle.coe_zpow z _).symm)

/-- Winding numbers in the coordinates of a triangle. -/
theorem exists_winding_torus (σ : Fin X.numTriangles) :
    ∃ w : (singularChainComplexB ℤ (X.piece ∅)).homology 1 →ₗ[ℤ] (Fin 3 → ℤ),
      Function.Injective w ∧ (∀ p i, w (circleClass (discLoop p)) i = X.bary σ i p.1) ∧
        ∀ A ⊆ range (X.vertex σ), ∀ i, X.vertex σ i ∉ A → ∀ c,
          (inclusionHomologyMap ℤ (X.piece A) (X.piece ∅) (torus_subset_piece A) 1).hom c = 0 →
            w c i = 0 := by
  obtain ⟨w, hw⟩ := exists_winding
  let f (i : Fin 3) := unitCoordinate σ (empty_subset _) (notMem_empty (X.vertex σ i))
  refine ⟨LinearMap.pi fun i => w.toLinearMap.comp
    (HomologicalComplex.homologyMap (singularChainMap ℤ (f i)) 1).hom, ?_, fun p i => ?_,
      fun A hA i hi c hc => ?_⟩
  · have h (c : (singularChainComplexB ℤ (complexTorus (Fin 3))).homology 1) (i : Fin 3) :
        (HomologicalComplex.homologyMap (singularChainMap ℤ (torusCoordinate i)) 1).hom c =
          (HomologicalComplex.homologyMap (singularChainMap ℤ (f i)) 1).hom
            ((HomologicalComplex.homologyMap (singularChainMap ℤ
              (torusChart σ : C(complexTorus (Fin 3), X.piece ∅))) 1).hom c) := by
      rw [← unitCoordinate_comp_torusChart σ i, singularChainMap_comp,
        HomologicalComplex.homologyMap_comp]
      rfl
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (singularHomologyIsoOfHomeomorph
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (torusChart σ)).hom).2 c
    exact (congrArg _ ((bijective_torusCoordinate (Fin 3)).1 (a₂ := 0) (funext fun i =>
      (h c i).trans ((w.injective ((congrFun hc i).trans (map_zero w).symm)).trans
        (map_zero _).symm)))).trans (map_zero _)
  · change w _ = _
    rw [map_circleClass, unitCoordinate_comp_discLoop, hw]
  · change w _ = 0
    have h : f i = (unitCoordinate σ hA hi).comp
        (restrictPair (ContinuousMap.id _) fun _ h => torus_subset_piece A h) :=
      ContinuousMap.ext fun x => Subtype.ext (congrFun (chartCoordinate_eq σ (empty_subset _)
        (chartMap_chartCoordinate σ hA ⟨x.1, torus_subset_piece A x.2⟩).symm) i)
    rw [h, singularChainMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]
    exact (congrArg (fun y => w ((HomologicalComplex.homologyMap (singularChainMap ℤ
      (unitCoordinate σ hA hi)) 1).hom y)) hc).trans (by rw [map_zero, map_zero])

/-! ### One affine piece -/

/-- The zeroth homology of a path-connected subset embeds. -/
theorem injective_inclusionHomologyMap_zero {Y : Type} [TopologicalSpace Y] {A B : Set Y}
    (h : B ⊆ A) [PathConnectedSpace B] :
    Function.Injective (inclusionHomologyMap ℤ A B h 0).hom := by
  obtain ⟨εA, εB, hε, hB⟩ : ∃ (εA : (singularChainComplexB ℤ A).homology 0 ⟶ .of ℤ (ULift.{0} ℤ))
      (εB : (singularChainComplexB ℤ B).homology 0 ⟶ .of ℤ (ULift.{0} ℤ)),
      (∀ b, εA.hom ((inclusionHomologyMap ℤ A B h 0).hom b) = εB.hom b) ∧
        Function.Injective εB.hom :=
    ⟨(TopCat.of A).singularHomology₀ε _, (TopCat.of B).singularHomology₀ε _, fun b =>
      congrArg (fun f => f.hom b) (singularHomologyFunctor_map_singularHomology₀ε
        (C := ModuleCat.{0} ℤ) (TopCat.ofHom (restrictPair (ContinuousMap.id Y) fun _ hx => h hx))
          _), (ConcreteCategory.bijective_of_isIso ((TopCat.of B).singularHomology₀ε _)).1⟩
  exact fun a b hab => hB ((hε a).symm.trans ((congrArg _ hab).trans (hε b)))

section Piece

variable (σ : Fin X.numTriangles) {A : Set (ℤ × ℤ)} (hA : A ⊆ range (X.vertex σ))

include hA in
/-- The homology of an affine piece relative to the torus is the kernel of the map that kills the
divisors. -/
theorem injective_boundary_piece (n : ℕ) : Function.Injective
    (relativeHomology.boundary ℤ (X.piece A) (X.piece ∅) (torus_subset_piece A) n).hom := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨x, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ _ n z).1 hz
  exact (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ _ _ x).2
    (surjective_inclusionHomologyMap_piece σ hA _ x)

include hA in
theorem subsingleton_relativeHomology_piece {n : ℕ} (hn : n < 2) :
    Subsingleton (relativeHomology ℤ (X.piece A) (X.piece ∅) (torus_subset_piece A) n) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (pairShortComplex_shortExact ℤ (X.piece A) (X.piece ∅)
        (torus_subset_piece A)).epi_homologyMap_g_zero z
    exact (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ _ _ x).2
      (surjective_inclusionHomologyMap_piece σ hA _ x)
  · refine injective_boundary_piece σ hA 0 (Eq.trans ?_ (map_zero _).symm)
    have : PathConnectedSpace (X.piece ∅) :=
      (torusChart σ).surjective.pathConnectedSpace (torusChart σ).continuous
    exact injective_inclusionHomologyMap_zero (torus_subset_piece A) (Eq.trans
      ((relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ _ 0 _).2 ⟨z, rfl⟩)
        (map_zero _).symm)

include hA in
/-- The discs are a basis of the second homology of an affine piece relative to the torus. -/
theorem basis_discClass_affine {S : Set X.Vertex} (hS : ∀ p : X.Vertex, p ∈ S ↔ p.1 ∈ A)
    (hT : X.piece ∅ ⊆ X.piece A) (hD : ∀ p : S, X.piece {p.1.1} ⊆ X.piece A) :
    LinearIndependent ℤ (fun p : S => discClass p.1 hT (hD p) subset_rfl) ∧
      ⊤ ≤ Submodule.span ℤ (range fun p : S => discClass p.1 hT (hD p) subset_rfl) := by
  obtain ⟨w, hw, hloop, hzero⟩ := exists_winding_torus σ
  let D : relativeHomology ℤ (X.piece A) (X.piece ∅) hT 2 →ₗ[ℤ] Fin 3 → ℤ :=
    w.comp (relativeHomology.boundary ℤ _ _ _ 1).hom
  have hD' : Function.Injective D := hw.comp (injective_boundary_piece σ hA 1)
  have hdisc (p : S) (i : Fin 3) (hi : X.vertex σ i = p.1.1) :
      D (discClass p.1 hT (hD p) subset_rfl) = Pi.single i 1 := by
    funext j
    refine (congrArg (fun c => w c j) boundary_discClass).trans ((hloop p.1 j).trans ?_)
    rw [← hi, bary_vertex, Pi.single_apply]
  choose i hi using fun p : S => hA ((hS p).1 p.2)
  constructor
  · refine LinearIndependent.of_comp D ?_
    have h : Function.Injective i := fun p q h =>
      Subtype.ext (Subtype.ext ((hi p).symm.trans ((congrArg _ h).trans (hi q))))
    exact (funext fun p => (hdisc p _ (hi p)).trans (Pi.basisFun_apply ..).symm :
      D ∘ _ = Pi.basisFun ℤ (Fin 3) ∘ i) ▸ (Pi.basisFun ℤ (Fin 3)).linearIndependent.comp i h
  · intro z _
    have h (j : Fin 3) : ∃ y ∈ Submodule.span ℤ (range fun p : S =>
        discClass p.1 hT (hD p) subset_rfl), D y = Pi.single j (D z j) := by
      by_cases hj : X.vertex σ j ∈ A
      · let p : S := ⟨⟨_, σ, j, rfl⟩, (hS _).2 hj⟩
        refine ⟨D z j • discClass p.1 hT (hD p) subset_rfl,
          zsmul_mem (Submodule.subset_span (mem_range_self p)) _, ?_⟩
        rw [map_zsmul, hdisc p j rfl, ← Pi.single_smul, smul_eq_mul, mul_one]
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [map_zero, show D z j = 0 from hzero A hA j hj _
          ((relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ _ 1 _).2 ⟨z, rfl⟩),
          Pi.single_zero]
    choose y hy hDy using h
    rw [show z = ∑ j, y j from hD' (by simp only [map_sum, hDy, Finset.univ_sum_single])]
    exact Submodule.sum_mem _ fun j _ => hy j

end Piece

/-- **The homology relative to the torus.** The discs of the vertices of a set are a basis of the
second homology of the complement of the divisors of the other vertices. -/
theorem basis_discClass {A : Set (ℤ × ℤ)} {S : Set X.Vertex} (hS : ∀ p : X.Vertex, p ∈ S ↔ p.1 ∈ A)
    {W : Set X.ComplexPoints} (hW : W = X.piece A) (hT : X.piece ∅ ⊆ W)
    (hD : ∀ p : S, X.piece {p.1.1} ⊆ W) :
    LinearIndependent ℤ (fun p : S => discClass p.1 hT (hD p) subset_rfl) ∧
      ⊤ ≤ Submodule.span ℤ (range fun p : S => discClass p.1 hT (hD p) subset_rfl) := by
  have hmem (B : Set X.Vertex) (p : X.Vertex) : p ∈ B ↔ p.1 ∈ Subtype.val '' B :=
    Subtype.val_injective.mem_set_image.symm
  have hsub {B : Set X.Vertex} {σ : Fin X.numTriangles} (h : ∀ p ∈ B, p.1 ∈ range (X.vertex σ)) :
      Subtype.val '' B ⊆ range (X.vertex σ) := image_subset_iff.2 h
  have hB (B : Set X.Vertex) (p : B) : X.piece {p.1.1} ⊆ X.piece (Subtype.val '' B) :=
    piece_mono (singleton_subset_iff.2 (mem_image_of_mem _ p.2))
  refine (relativeHomology.linearIndependent_and_span_biUnion ℤ (subset_univ ({0}ᶜ : Set ℂ)) disc
    mapsTo_disc_compl planeClass (𝒜 := {B | ∃ σ, ∀ p ∈ B, p.1 ∈ range (X.vertex σ)})
    (U := fun B => X.piece (Subtype.val '' B)) ?_ (fun _ _ => isOpen_piece _)
    (fun _ _ => torus_subset_piece _)
    (fun B _ p hp => (mapsTo_disc_univ p).mono_right (hB B ⟨p, hp⟩))
    (fun B ⟨σ, h⟩ i hi => subsingleton_relativeHomology_piece σ (hsub h) (Nat.lt_succ_of_le hi))
    (fun B ⟨σ, h⟩ => (basis_discClass_affine σ (hsub h) (hmem B) (torus_subset_piece _) (hB B)).1)
    (fun B ⟨σ, h⟩ => (basis_discClass_affine σ (hsub h) (hmem B) (torus_subset_piece _) (hB B)).2)
    (t := Finset.univ) ⟨⟨0, X.numTriangles_pos⟩, Finset.mem_univ _⟩
    (A := fun σ => {p | p ∈ S ∧ p.1 ∈ range (X.vertex σ)}) (fun σ _ => ⟨σ, fun p hp => hp.2⟩)
    ?_ ?_ hT fun p hp => (mapsTo_disc_univ p).mono_right (hD ⟨p, hp⟩)).2
  · rintro B ⟨σ, h⟩ B' -
    exact ⟨⟨σ, fun p hp => h p hp.1⟩, by rw [image_inter Subtype.val_injective, piece_inter]⟩
  · have h (σ : Fin X.numTriangles) :
        Subtype.val '' {p : X.Vertex | p ∈ S ∧ p.1 ∈ range (X.vertex σ)} =
          range (X.vertex σ) ∩ A := by
      ext q
      refine ⟨?_, fun ⟨⟨i, hi⟩, hq⟩ => ⟨⟨q, σ, i, hi⟩, ⟨(hS _).2 hq, i, hi⟩, rfl⟩⟩
      rintro ⟨p, ⟨hp, hσ⟩, rfl⟩
      exact ⟨hσ, (hS p).1 hp⟩
    simp only [h, ← piece_inter, Finset.mem_univ, iUnion_true]
    rw [← iUnion_inter, iUnion_piece, univ_inter, hW]
  · ext p
    obtain ⟨σ, i, hi⟩ := p.2
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨fun hp => ⟨σ, hp, i, hi⟩, fun ⟨_, hp, _⟩ => hp⟩

end GromovWitten.ToricTriangulation

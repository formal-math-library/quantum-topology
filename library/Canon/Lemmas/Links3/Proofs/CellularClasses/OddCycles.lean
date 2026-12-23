import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CellularHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The cycles of the elements are odd

The fundamental chain of an element is not twice a chain, and so the chain of the realisation that
it gives is not zero modulo two, boundaries and the lower skeleton.
-/

noncomputable section

open Set
open Canon Canon.LinkHomology Canon.LinkHomology.RealizationCohomology Canon.ElementComplex

namespace Published3.Links.CellularClasses

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : Canon.LinkHomology.SpatialRefinement F k)

/-- A combination that is zero when doubled is zero. -/
theorem finsupp_eq_zero_of_two_smul {ι : Type} {x : ι →₀ ℤ} (h : (2 : ℤ) • x = 0) : x = 0 :=
  (smul_eq_zero_iff_right two_ne_zero).1 h

/-- The fundamental chain below an object is not twice a chain. -/
theorem two_smul_ne_fund {a : CubePlus n} {m : ℕ} (hm : m = weight a) (t : Chain a m →₀ ℤ) :
    (2 : ℤ) • t ≠ fund m a := fun h => by
  have hc : (chainComplex a).IsCycle t := by
    cases m with
    | zero => exact isCycle_degree_zero _
    | succ m =>
      refine isCycle_ofBasis_succ.2 (finsupp_eq_zero_of_two_smul ?_)
      rw [← map_zsmul, h, faceSum_fund hm.symm]
  obtain ⟨s, -, b, hb⟩ := (hasFundamentalClass a).surj _ t hc
  subst hm
  have := (hasFundamentalClass a).inj (1 - 2 * s) ⟨(2 : ℤ) • b, by
    rw [map_zsmul, hb, smul_sub, h, smul_smul, sub_smul, one_smul]⟩
  omega

/-- A chain that lies in a set when doubled lies in it. -/
theorem mem_chainsWithin_of_two_smul {X : Type} [TopologicalSpace X] {A : Set X} {m : ℕ}
    {c : singularChains X m} (h : (2 : ℤ) • c ∈ chainsWithin A m) : c ∈ chainsWithin A m := by
  let φ : singularChains X m →+ (SingularSimplex X m →₀ ℤ) := evalChain fun σ => .single σ 1
  have hφ : ∀ c, ofValues SingularSimplex.toChain (φ c) = c := fun c =>
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := (ofValues SingularSimplex.toChain).comp φ) (g := AddMonoidHom.id _) fun σ => by
        simp [φ, evalChain_toChain, ofValues_single]) c
  have h0 : φ (c - chainProjection A m c) = 0 := finsupp_eq_zero_of_two_smul (by
    rw [← map_zsmul, zsmul_sub, ← map_zsmul, chainProjection_eq_self h, sub_self, map_zero])
  have h1 : c = chainProjection A m c := by
    rw [← sub_eq_zero, ← hφ (c - chainProjection A m c), h0, map_zero]
  rw [h1]
  exact chainsWithin_mono inter_subset_left
    (chainProjection_mem (B := univ) (by rw [chainsWithin_univ]; trivial))

/-- The chain of a combination of cubes lies in the skeleton of its degree. -/
theorem cellChain_mem_skeleton {q : ℕ} (y : CubeIndex F k q →₀ ℤ) :
    cellChain r q y ∈ chainsWithin (skeleton r (q + 1)) q :=
  map_mem_of_mem_supportedOn (P := fun _ => True) _ (fun z _ => by
    rw [cellChain_single]
    exact pushChain_mem _ (cubeMap_mem_skeleton r z) _) fun _ h => absurd trivial h

/-- The boundary of the chain of a combination of cubes lies in the skeleton below. -/
theorem singularBoundary_cellChain_mem {q : ℕ} (y : CubeIndex F k (q + 1) →₀ ℤ) :
    singularBoundary r.Realization q (cellChain r (q + 1) y) ∈
      chainsWithin (skeleton r (q + 1)) q :=
  map_mem_of_mem_supportedOn (P := fun _ => True)
    ((singularBoundary r.Realization q).comp (cellChain r (q + 1))) (fun z _ => by
      rw [AddMonoidHom.comp_apply, cellChain_single]
      exact boundary_pushChain_cubeChain_mem (q := q + 1) _
        fun _ _ => cubeMap_mem_skeleton_of_boundary r z) fun _ h => absurd trivial h

/-- The chain of an element is not zero modulo two, boundaries and the lower skeleton. -/
theorem cellChain_fundMap_notMem (hk : 0 < k) {q : ℕ} (z : VertexIndex F k (q + 1)) :
    cellChain r (q + 1) (fundMap F k (q + 1) (Finsupp.single z 1)) ∉
      chainsWithin (skeleton r (q + 1)) (q + 1) ⊔
        (chainsWithin (skeleton r (q + 2)) (q + 2)).map (singularBoundary r.Realization (q + 1)) ⊔
          (zsmulAddGroupHom (α := singularChains r.Realization (q + 1)) 2).range := by
  intro h
  obtain ⟨c, hc, d, ⟨u, rfl⟩, h⟩ := AddSubgroup.mem_sup.1 h
  obtain ⟨s, hs, d, ⟨e, he, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hc
  have h2 : (2 : ℤ) • u = cellChain r (q + 1) (fundMap F k (q + 1) (Finsupp.single z 1)) -
    (s + singularBoundary r.Realization (q + 1) e) := eq_sub_of_add_eq' h
  have hu : u ∈ chainsWithin (skeleton r (q + 2)) (q + 1) := mem_chainsWithin_of_two_smul <| by
    rw [h2]
    exact sub_mem (cellChain_mem_skeleton r _) (add_mem (chainsWithin_mono
      (skeleton_mono r (q + 1).le_succ) hs) (singularBoundary_mem_chainsWithin he))
  have hd : singularBoundary r.Realization q u ∈ chainsWithin (skeleton r (q + 1)) q :=
    mem_chainsWithin_of_two_smul <| by
      rw [← map_zsmul, h2, map_sub, map_add, singularBoundary_boundary, add_zero]
      exact sub_mem (singularBoundary_cellChain_mem r _) (singularBoundary_mem_chainsWithin hs)
  obtain ⟨t, w, hw, ht⟩ := exists_sub_cubes_mem r q.succ_pos hu hd
  have h0 := eq_zero_of_cellChain_mem r hk
    (fundMap F k (q + 1) (Finsupp.single z 1) - (2 : ℤ) • t)
    (add_mem he (zsmul_mem hw 2)) (by
      convert add_mem hs (zsmul_mem ht 2) using 1
      rw [map_sub, map_zsmul, map_add, map_zsmul, zsmul_sub, zsmul_sub, h2]
      abel)
  refine two_smul_ne_fund (a := CubePlus.vertex z.1.1) (m := (vertexState z.1.1).card) rfl
    (cubesPart z.1.2 z.2 t) ?_
  rw [← map_zsmul, ← sub_eq_zero.1 h0, fundMap_part, Finsupp.single_eq_same, one_smul]

/-- There is a relative cocycle modulo two of two consecutive skeleta with the value one on the
chain of a given element. -/
theorem exists_functional (hk : 0 < k) {q : ℕ} (z : VertexIndex F k (q + 1)) :
    ∃ φ : singularChains r.Realization (q + 1) →+ ZMod 2,
      (∀ c ∈ chainsWithin (skeleton r (q + 1)) (q + 1), φ c = 0) ∧
      (∀ e ∈ chainsWithin (skeleton r (q + 2)) (q + 2),
        φ (singularBoundary r.Realization (q + 1) e) = 0) ∧
      φ (cellChain r (q + 1) (fundMap F k (q + 1) (Finsupp.single z 1))) = 1 := by
  let N := chainsWithin (skeleton r (q + 1)) (q + 1) ⊔
    (chainsWithin (skeleton r (q + 2)) (q + 2)).map (singularBoundary r.Realization (q + 1)) ⊔
      (zsmulAddGroupHom (α := singularChains r.Realization (q + 1)) 2).range
  let : Module (ZMod 2) (singularChains r.Realization (q + 1) ⧸ N) :=
    QuotientAddGroup.zmodModule fun c => AddSubgroup.mem_sup_right ⟨c, two_zsmul c |>.trans
      (two_nsmul c).symm⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2)
    (mt (QuotientAddGroup.eq_zero_iff (N := N) _).1 (cellChain_fundMap_notMem r hk z))
  refine ⟨φ.toAddMonoidHom.comp (QuotientAddGroup.mk' N), fun c hc => ?_, fun e he => ?_, ?_⟩
  · exact (congrArg φ ((QuotientAddGroup.eq_zero_iff c).2
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left hc)))).trans (map_zero φ)
  · exact (congrArg φ ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_left
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_map_of_mem _ he))))).trans (map_zero φ)
  · exact hφ

end Published3.Links.CellularClasses

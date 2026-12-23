import Canon.Lemmas.SingularHomology.ChainIndex
import Canon.Published2.SingularHomology.LocalDegree

/-!
# The local degree at the origin of three-space

The proofs use the functional on the local homology of `ℝ³` at zero which is one on the chains
representing the standard orientation. On the class of a chain it is the official local degree of
the chain at zero.

## Main results

* `Published2.Links.SpaceDegree.localDegree_eq`
* `Published2.Links.SpaceDegree.exists_relChainClass_push_eq`: every class is of this form.
-/

noncomputable section

namespace Published2.Links.SpaceDegree

open AlgebraicTopology Module Published2.SingularHomology Set
open scoped Manifold Topology

/-- Euclidean three-space as the space of triples. -/
def triples : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph

/-- The image of a chain of three-space in the space of triples. -/
abbrev push (z : singularChain (EuclideanSpace ℝ (Fin 3)) 3) : singularChain (Fin 3 → ℝ) 3 :=
  singularChainPush 3 (triples : C(EuclideanSpace ℝ (Fin 3), Fin 3 → ℝ)) z

/-- The origin goes to the origin. -/
theorem triples_zero : triples 0 = 0 :=
  map_zero (EuclideanSpace.equiv (Fin 3) ℝ)

/-- The chain of the affine simplex around the origin. -/
def around : singularChain (EuclideanSpace ℝ (Fin 3)) 3 :=
  SingularHomology.simplexAround 0

/-- The vertices of the simplex around the origin. -/
def corner : Fin 4 → Fin 3 → ℝ :=
  Fin.cons (fun _ => -(1 / 4)) fun k i => (if k = i then 1 else 0) - 1 / 4

/-- A point of the simplex around the origin. -/
theorem affine_corner (t : stdSimplex ℝ (Fin 4)) (i : Fin 3) :
    SingularSimplex.affine corner t i = t i.succ - 1 / 4 := by
  have hs : t 0 + ∑ k : Fin 3, t k.succ = 1 := by rw [← Fin.sum_univ_succ]; exact t.2.2
  rw [SingularSimplex.affine_apply, Finset.sum_apply, Fin.sum_univ_succ]
  simp only [corner, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Finset.sum_mul]
  linear_combination -(1 / 4 : ℝ) * hs

/-- The simplex around the origin in the space of triples. -/
theorem push_around : push around = Finsupp.single
    (affineSimplexOn (X := Fin 3 → ℝ) (g := id) continuousOn_id corner fun _ => mem_univ _) 1 := by
  refine (singularChainPush_single _ _ _ _).trans
    (congrArg (Finsupp.single · 1) (SingularSimplex.ext_toMap fun t => funext fun i => ?_))
  refine Eq.trans ?_ (affine_corner t i).symm
  change (0 : ℝ) + (t i.succ - 1 / (((3 : ℕ) : ℝ) + 1)) = _
  norm_num

/-- The simplex around the origin represents the standard orientation. -/
theorem isLocalCycleAt_push_around :
    Manifold.IsLocalCycleAt stdOrientation (push around) (0 : Fin 3 → ℝ) := by
  let b : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by positivity, by simp⟩
  have hb : ∀ k, 0 < b k := fun k => show (0 : ℝ) < 1 / 4 by positivity
  let e := (Pi.basisFun ℝ (Fin 3)).reindex (finCongr (finrank_fin_fun ℝ).symm)
  rw [push_around]
  exact Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := stdOrientation) (g := id)
    (finrank_fin_fun ℝ) continuousOn_id Filter.univ_mem rfl BoundarylessManifold.isInteriorPoint
    (fun q _ h => h) (ContinuousLinearEquiv.refl ℝ _)
    (by rw [extChartAt_model_space_eq_id]; exact hasFDerivAt_id (0 : Fin 3 → ℝ)) corner
    (fun t => mem_univ _) b hb (funext fun i => (affine_corner b i).trans (sub_self _)) e
    (fun i k hk => by
      obtain rfl : k = (finCongr (finrank_fin_fun ℝ) i).succ := Fin.ext (by simpa using hk)
      have he : e i = Pi.single (finCongr (finrank_fin_fun ℝ) i) 1 := by
        rw [Basis.reindex_apply, Pi.basisFun_apply]
        rfl
      refine he.trans (funext fun j => ?_)
      simp [corner, Pi.single_apply, eq_comm])
    1 (Or.inl ⟨rfl, rfl⟩)

/-- The boundary of the simplex around the origin misses the origin. -/
theorem boundary_push_around_mem : singularChainBoundary (Fin 3 → ℝ) 3 (push around) ∈
    singularChainsIn (Fin 3 → ℝ) {0}ᶜ 2 := by
  rw [push_around]
  refine singularChainBoundary_single_affineSimplexOn_mem (X := Fin 3 → ℝ) (g := id)
    continuousOn_id corner (fun t => mem_univ _) 1 fun t ⟨k, hk⟩ h0 => ?_
  have h1 : ∀ i : Fin 3, t i.succ = 1 / 4 := fun i => by
    have := (affine_corner t i).symm.trans (congrFun (h0 : SingularSimplex.affine corner t = 0) i)
    exact sub_eq_zero.1 this
  have hs : t 0 + ∑ k : Fin 3, t k.succ = 1 := by rw [← Fin.sum_univ_succ]; exact t.2.2
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
  refine Fin.cases (fun hk => ?_) (fun i hk => ?_) k hk
  · rw [hk] at hs
    norm_num at hs
  · rw [h1] at hk
    norm_num at hk

/-- A homeomorphism takes chains whose boundaries miss a point to such chains. -/
theorem boundary_push_mem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y)
    {p : X} {q : Y} (hf : f p = q) {z : singularChain X 3}
    (hz : singularChainBoundary X 3 z ∈ singularChainsIn X {p}ᶜ 2) :
    singularChainBoundary Y 3 (singularChainPush 3 (f : C(X, Y)) z) ∈
      singularChainsIn Y {q}ᶜ 2 := by
  subst hf
  rw [singularChainBoundary_singularChainPush]
  exact singularChainPush_mem_singularChainsIn 2 _ (S := {p}ᶜ) (T := {f p}ᶜ)
    (fun x hx h => hx (f.injective h)) hz

/-- Homologous chains have homologous images. -/
theorem homologousRel_push {z z' : singularChain (EuclideanSpace ℝ (Fin 3)) 3}
    (h : HomologousRel {0}ᶜ z z') : HomologousRel {0}ᶜ (push z) (push z') := by
  have h1 := h.singularChainPush_compl (K := {0})
    (f := (triples : C(EuclideanSpace ℝ (Fin 3), Fin 3 → ℝ))) triples.injective
  rw [image_singleton] at h1
  exact (congrArg (fun p => HomologousRel {p}ᶜ (push z) (push z')) triples_zero).mp h1

/-- The functional of the proofs on a multiple of the simplex around the origin. -/
theorem localDegree_of_homologousRel {z : singularChain (EuclideanSpace ℝ (Fin 3)) 3} {d : ℤ}
    (hz : singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 3 z ∈
      singularChainsIn (EuclideanSpace ℝ (Fin 3)) {0}ᶜ 2)
    (h : HomologousRel {0}ᶜ z (d • around)) :
    AlgebraicTopology.localDegree (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3 (push z)) = d := by
  have h1 : HomologousRel {0}ᶜ (push z) (d • push around) :=
    (homologousRel_push h).trans (by rw [push, map_smul]; exact HomologousRel.refl _ _)
  have h2 := relChainClass_eq_of_homologousRel (n := 3) (z := push z)
    (boundary_push_mem triples triples_zero hz) h1
  have h3 := relChainClass_zsmul (n := 3) (z := push around) boundary_push_around_mem d
  have h4 := map_zsmul AlgebraicTopology.localDegree d (relChainClass {0}ᶜ 3 (push around))
  rw [localDegree_relChainClass isLocalCycleAt_push_around, smul_eq_mul, mul_one] at h4
  exact (congrArg AlgebraicTopology.localDegree (h2.trans h3)).trans h4

/-- **The functional of the proofs takes the class of a chain to its official local degree.** -/
theorem localDegree_eq (z : relativeCycles ℤ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 3) :
    AlgebraicTopology.localDegree (relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3 (push z.1)) =
      SingularHomology.localDegree 0 z :=
  localDegree_of_homologousRel ((mem_relativeCycles_int (n := 3) (z := z.1)).1 z.2)
    (sub_mem_relativeBoundaries_int.1
      (existsUnique_sub_zsmul_simplexAround_mem 0 z).choose_spec.1)

/-- Every class of the local homology at the origin is the class of a chain of three-space. -/
theorem exists_relChainClass_push_eq (κ : relativeHomology ℤ (univ : Set (Fin 3 → ℝ)) {0}ᶜ
    (subset_univ _) 3) :
    ∃ z : relativeCycles ℤ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 3,
      relChainClass ({0}ᶜ : Set (Fin 3 → ℝ)) 3 (push z.1) = κ := by
  obtain ⟨z, hz, rfl⟩ := exists_relChainClass_eq ({0}ᶜ : Set (Fin 3 → ℝ)) 2 κ
  refine ⟨⟨singularChainPush 3 (triples.symm : C(Fin 3 → ℝ, EuclideanSpace ℝ (Fin 3))) z,
    mem_relativeCycles_int.2 (boundary_push_mem triples.symm
      (triples.symm_apply_eq.2 triples_zero.symm) hz)⟩, congrArg _ ?_⟩
  refine (singularChainPush_comp 3 _ _ z).symm.trans ?_
  have h : singularSimplexMap 3 ((triples : C(EuclideanSpace ℝ (Fin 3), Fin 3 → ℝ)).comp
      (triples.symm : C(Fin 3 → ℝ, EuclideanSpace ℝ (Fin 3)))) = id :=
    funext fun s => SingularSimplex.ext_toMap fun t => triples.apply_symm_apply _
  rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]

end Published2.Links.SpaceDegree

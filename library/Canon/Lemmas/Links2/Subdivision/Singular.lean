/-
First properties of the barycentric subdivision of singular chains.
-/
import Canon.Lemmas.Links2.Subdivision.LinearChain
import Canon.Published2.Subdivision.Singular

/-!
# Barycentric subdivision of singular chains: boundary and naturality

The singular chain of a linear chain is compatible with the boundary, with subdivision and with the
operator `T`; so subdivision is a chain map and `T` a chain homotopy.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite Simplicial Finsupp

namespace Published2

namespace SingularChain

variable (R : Type v) [CommRing R]

/-- The boundary of a singular simplex, with coefficients in a ring. -/
theorem d_single (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    (((TopCat.singularChainComplexOver R).obj X).d (n + 1) n).hom (single s 1 :
        (TopCat.toSSet.obj X) _⦋n + 1⦌ →₀ R) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • single ((TopCat.toSSet.obj X).δ i s) 1 :
        (TopCat.toSSet.obj X) _⦋n⦌ →₀ R) := by
  have h : ((TopCat.singularChainComplexOver R).obj X).d (n + 1) n =
      AlgebraicTopology.AlternatingFaceMapComplex.objD
        (TopCat.toSSet.obj X ⋙ TopCat.freeModuleFunctor R) n :=
    ChainComplex.of_d (fun n => (TopCat.toSSet.obj X ⋙ TopCat.freeModuleFunctor R) _⦋n⦌)
      (AlgebraicTopology.AlternatingFaceMapComplex.objD
        (TopCat.toSSet.obj X ⋙ TopCat.freeModuleFunctor R)) n
  rw [h]
  change (AlgebraicTopology.AlternatingFaceMapComplex.objD
    (TopCat.toSSet.obj X ⋙ TopCat.freeModuleFunctor R) n).hom (single s 1) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [ModuleCat.hom_zsmul]
  change (-1 : ℤ) ^ (i : ℕ) • lmapDomain R R _ (single s 1) = _
  rw [lmapDomain_apply, mapDomain_single]
  rfl

end SingularChain

namespace LinearChain

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E} {n m : ℕ}

/-- In the standard simplex, linear simplices are the affine maps of the lemmas on tuples. -/
theorem simplex_eq_affine (w : Fin (m + 1) → stdSimplex ℝ (Fin (n + 1))) :
    simplex (convex_stdSimplex ℝ (Fin (n + 1))) w = SingularSubdivision.affine w := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  change ∑ i, t i • (w i : Fin (n + 1) → ℝ) = fun l => ∑ i, t i * w i l
  funext l
  rw [Finset.sum_apply]
  rfl

/-- A linear simplex carries a linear simplex of the standard simplex to the one on the images of
the vertices. -/
theorem simplex_comp_simplex (hY : Convex ℝ Y) (w : Fin (n + 1) → Y)
    (v : Fin (m + 1) → stdSimplex ℝ (Fin (n + 1))) :
    (simplex hY w).comp (simplex (convex_stdSimplex ℝ _) v) = simplex hY (simplex hY w ∘ v) := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  change ∑ i, (∑ j, t j • (v j : Fin (n + 1) → ℝ)) i • (w i : E) =
    ∑ j, t j • ∑ i, (v j : Fin (n + 1) → ℝ) i • (w i : E)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  exact Finset.sum_comm

/-- A linear simplex carries barycentres to barycentres. -/
theorem simplex_barycentre (hY : Convex ℝ Y) (w : Fin (n + 1) → Y)
    (v : Fin (m + 1) → stdSimplex ℝ (Fin (n + 1))) :
    simplex hY w (barycentre (convex_stdSimplex ℝ _) v) = barycentre hY (simplex hY w ∘ v) := by
  refine Subtype.ext ?_
  change ∑ i, (∑ j, ((m : ℝ) + 1)⁻¹ • (v j : Fin (n + 1) → ℝ)) i • (w i : E) =
    ∑ j, ((m : ℝ) + 1)⁻¹ • ∑ i, (v j : Fin (n + 1) → ℝ) i • (w i : E)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  exact Finset.sum_comm

/-- The faces of a linear simplex. -/
theorem simplex_comp_face (hY : Convex ℝ Y) (w : Fin (n + 2) → Y) (i : Fin (n + 2)) :
    (simplex hY w).comp (SingularSubdivision.face n i) = simplex hY (i.removeNth w) := by
  rw [SingularSubdivision.face_eq_affine, ← simplex_eq_affine, simplex_comp_simplex]
  congr 1
  funext j
  exact simplex_vertex hY w _

variable (R : Type v) [CommRing R] {X : Type w} [TopologicalSpace X]

/-- The singular chain of a linear simplex. -/
theorem pushforward_single (hY : Convex ℝ Y) (f : C(Y, X)) (w : Fin (n + 1) → Y) :
    pushforward R hY f n (single w 1) =
      (single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm (f.comp (simplex hY w))) 1 :
        (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) :=
  (linearCombination_single (M := (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) ℤ 1 w).trans
    (one_smul ℤ _)

/-- The singular chain of a linear chain commutes with the boundary. -/
theorem d_pushforward (hY : Convex ℝ Y) (f : C(Y, X)) (c : LinearChain Y (n + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom
        (pushforward R hY f (n + 1) c) = pushforward R hY f n (boundary Y n c) := by
  suffices h : (((TopCat.singularChainComplexOver R).obj
      (TopCat.of X)).d (n + 1) n).hom.restrictScalars ℤ ∘ₗ pushforward R hY f (n + 1) =
      pushforward R hY f n ∘ₗ boundary Y n from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pushforward_single, boundary_single, map_sum]
  refine (SingularChain.d_single R _ n _).trans (Finset.sum_congr rfl fun i _ => ?_)
  have h1 : (single (i.removeNth w) ((-1) ^ (i : ℕ)) : LinearChain Y n) =
      (-1 : ℤ) ^ (i : ℕ) • single (i.removeNth w) 1 := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, pushforward_single, ← simplex_comp_face]
  rfl

/-- The singular chain of a linear chain of the standard simplex along a linear simplex. -/
theorem pushforward_comp_simplex (hY : Convex ℝ Y) (f : C(Y, X)) (w : Fin (n + 1) → Y)
    (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) m) :
    pushforward R (convex_stdSimplex ℝ _) (f.comp (simplex hY w)) m c =
      pushforward R hY f m (map (simplex hY w) m c) := by
  suffices h : pushforward R (convex_stdSimplex ℝ _) (f.comp (simplex hY w)) m =
      pushforward R hY f m ∘ₗ map (simplex hY w) m from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun v => ?_
  rw [LinearMap.comp_apply, map_single, pushforward_single, pushforward_single,
    ContinuousMap.comp_assoc, simplex_comp_simplex]

/-- The singular chain of a linear chain is natural in the map to the space. -/
theorem map_pushforward {Z : Type w} [TopologicalSpace Z] (hY : Convex ℝ Y) (f : C(Y, X))
    (g : C(X, Z)) (c : LinearChain Y n) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom (pushforward R hY f n c) =
      pushforward R hY (g.comp f) n c := by
  suffices h : ((((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom.restrictScalars
      ℤ) ∘ₗ pushforward R hY f n = pushforward R hY (g.comp f) n from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  rw [LinearMap.comp_apply, pushforward_single, pushforward_single]
  exact mapDomain_single

/-- A linear simplex is the image of the identity simplex. -/
theorem map_simplex_identity (hY : Convex ℝ Y) (w : Fin (n + 1) → Y) :
    map (simplex hY w) n (identity n) = single w 1 := by
  rw [identity, map_single]
  congr 1
  exact funext fun i => simplex_vertex hY w i

end LinearChain

namespace SingularChain

open LinearChain

variable (R : Type v) [CommRing R] {X : Type w} [TopologicalSpace X] {n : ℕ}

/-- Subdivision of a singular simplex. -/
theorem subdivision_single (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    subdivision R X n (single s 1 : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) =
      pushforward R (convex_stdSimplex ℝ _) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) n
        (LinearChain.subdivision (convex_stdSimplex ℝ _) n (identity n)) :=
  (linearCombination_single (M := (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) R 1 s).trans
    (one_smul R _)

/-- The operator `T` on a singular simplex. -/
theorem subdivisionHomotopy_single (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    subdivisionHomotopy R X n (single s 1 : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) =
      pushforward R (convex_stdSimplex ℝ _) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) (n + 1)
        (LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) n (identity n)) :=
  (linearCombination_single (M := (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ R) R 1 s).trans
    (one_smul R _)

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E}

/-- The subdivision of the singular chain of a linear chain is that of the subdivided linear chain.
-/
theorem subdivision_pushforward (hY : Convex ℝ Y) (f : C(Y, X)) (c : LinearChain Y n) :
    subdivision R X n (pushforward R hY f n c) =
      pushforward R hY f n (LinearChain.subdivision hY n c) := by
  suffices h : (subdivision R X n).restrictScalars ℤ ∘ₗ pushforward R hY f n =
      pushforward R hY f n ∘ₗ LinearChain.subdivision hY n from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pushforward_single]
  refine (subdivision_single R _).trans ?_
  rw [Equiv.apply_symm_apply, pushforward_comp_simplex, LinearChain.subdivision_eq_sd,
    LinearChain.subdivision_eq_sd, ← map_simplex_identity hY w]
  exact congrArg _ (TupleComplex.map_sd _ _ _ (fun k v => simplex_barycentre hY w v) _ _)

/-- The operator `T` on the singular chain of a linear chain. -/
theorem subdivisionHomotopy_pushforward (hY : Convex ℝ Y) (f : C(Y, X)) (c : LinearChain Y n) :
    subdivisionHomotopy R X n (pushforward R hY f n c) =
      pushforward R hY f (n + 1) (LinearChain.subdivisionHomotopy hY n c) := by
  suffices h : (subdivisionHomotopy R X n).restrictScalars ℤ ∘ₗ pushforward R hY f n =
      pushforward R hY f (n + 1) ∘ₗ LinearChain.subdivisionHomotopy hY n from
    LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pushforward_single]
  refine (subdivisionHomotopy_single R _).trans ?_
  rw [Equiv.apply_symm_apply, pushforward_comp_simplex, LinearChain.subdivisionHomotopy_eq_hty,
    LinearChain.subdivisionHomotopy_eq_hty, ← map_simplex_identity hY w]
  exact congrArg _ (TupleComplex.map_hty _ _ _ (fun k v => simplex_barycentre hY w v) _ _)

/-- A singular simplex is the singular chain of the identity simplex. -/
theorem pushforward_identity (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    pushforward R (convex_stdSimplex ℝ _) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) n (identity n) =
      (single s 1 : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) := by
  refine (pushforward_single R _ _ _).trans ?_
  have h : simplex (convex_stdSimplex ℝ (Fin (n + 1))) (fun i => stdSimplex.vertex i) =
      ContinuousMap.id _ := by
    rw [simplex_eq_affine]
    exact ContinuousMap.ext fun t => SingularSubdivision.affine_vertices t
  rw [h, ContinuousMap.comp_id, Equiv.symm_apply_apply]

/-- Linear maps out of the singular chains agree if they agree on the singular simplices, each
written as the singular chain of the identity simplex. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n →ₗ[R] M}
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X),
      f (pushforward R (convex_stdSimplex ℝ _) σ n (identity n)) =
        g (pushforward R (convex_stdSimplex ℝ _) σ n (identity n))) : f = g := by
  refine Finsupp.lhom_ext' (M := R) (α := (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    fun s => LinearMap.ext_ring ?_
  have h1 := h ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s)
  rwa [pushforward_identity] at h1

/-- Subdivision is a chain map. -/
theorem d_subdivision (c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X (n + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom
        (subdivision R X (n + 1) c) =
      subdivision R X n
        ((((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom c) := by
  suffices h : (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom ∘ₗ
      subdivision R X (n + 1) = subdivision R X n ∘ₗ
        (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom from
    LinearMap.congr_fun h c
  refine hom_ext R fun σ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, subdivision_pushforward,
    d_pushforward, d_pushforward, subdivision_pushforward, boundary_subdivision]

/-- The identity `∂T + T∂ = 1 - S` in positive dimensions. -/
theorem d_subdivisionHomotopy
    (c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X (n + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 2) (n + 1)).hom
        (subdivisionHomotopy R X (n + 1) c) +
      subdivisionHomotopy R X n
        ((((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom c) =
      c - subdivision R X (n + 1) c := by
  suffices h : (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 2) (n + 1)).hom ∘ₗ
      subdivisionHomotopy R X (n + 1) + subdivisionHomotopy R X n ∘ₗ
        (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom =
      LinearMap.id - subdivision R X (n + 1) from LinearMap.congr_fun h c
  refine hom_ext R fun σ => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, subdivisionHomotopy_pushforward, d_pushforward,
    d_pushforward, subdivisionHomotopy_pushforward, subdivision_pushforward, ← map_add, ← map_sub,
    boundary_subdivisionHomotopy]

/-- The identity `∂T = 1 - S` in dimension zero. -/
theorem d_subdivisionHomotopy_zero
    (c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X 0) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d 1 0).hom
        (subdivisionHomotopy R X 0 c) =
      c - subdivision R X 0 c := by
  suffices h : (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d 1 0).hom ∘ₗ
      subdivisionHomotopy R X 0 = LinearMap.id - subdivision R X 0 from LinearMap.congr_fun h c
  refine hom_ext R fun σ => ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    subdivisionHomotopy_pushforward, d_pushforward, subdivision_pushforward, ← map_sub,
    boundary_subdivisionHomotopy_zero]

variable {Z : Type w} [TopologicalSpace Z]

/-- Subdivision is natural for continuous maps. -/
theorem map_subdivision (g : C(X, Z))
    (c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom (subdivision R X n c) =
      subdivision R Z n
        ((((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom c) := by
  suffices h : (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom ∘ₗ
      subdivision R X n = subdivision R Z n ∘ₗ
        (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom from
    LinearMap.congr_fun h c
  refine hom_ext R fun σ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, subdivision_pushforward, map_pushforward,
    map_pushforward, subdivision_pushforward]

/-- The operator `T` is natural for continuous maps. -/
theorem map_subdivisionHomotopy (g : C(X, Z))
    (c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f (n + 1)).hom
        (subdivisionHomotopy R X n c) =
      subdivisionHomotopy R Z n
        ((((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom c) := by
  suffices h : (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f (n + 1)).hom ∘ₗ
      subdivisionHomotopy R X n = subdivisionHomotopy R Z n ∘ₗ
        (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom from
    LinearMap.congr_fun h c
  refine hom_ext R fun σ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, subdivisionHomotopy_pushforward, map_pushforward,
    map_pushforward, subdivisionHomotopy_pushforward]

end SingularChain

end Published2

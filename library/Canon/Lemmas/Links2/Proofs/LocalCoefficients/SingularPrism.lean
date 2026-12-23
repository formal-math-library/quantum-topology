import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Embedding
import Canon.Lemmas.Links2.LocalCoefficients.Homotopy
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.SingularLocalSystem
import Canon.Lemmas.Links2.Proofs.Prism.ConePrism

/-!
# The prism operators with coefficients in a local system

In the proof that the one-loop torsion is invariant, a prism over each singular simplex of `X` gives
an operator on singular chains, made of cones. If the prisms come from a homotopy of maps from `X`
to `X`, there is also the official prism operator, made of the standard triangulation of the prism.

## Main results

* `Published2.Links.LocalCoefficients.mapEnd_system`: the maps at the end of the homotopy agree.
* `Published2.Links.LocalCoefficients.prism_sub_prismOperator`: the prism operators agree up to a
  homotopy of homotopies.
-/

noncomputable section

open CategoryTheory SingularSubdivision

universe u v w

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients SpineCalculus.Singular

variable {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] {X : Type u}
  [TopologicalSpace X] (ℒ : SpineCalculus.Singular.LocalSystem R V X) (K : C(unitInterval × X, X))

/-- The prisms over the singular simplices of `X` that a homotopy of maps from `X` to `X` gives. -/
def homotopyPrism (k : ℕ) (σ : C(Splx k, X)) : C(prismSet k, X) :=
  (K.comp ((ContinuousMap.id unitInterval).prodMap σ)).comp
    (ContinuousMap.prodSwap.comp (prismCoords k))

/-- The singular chains with a coefficient in `V` on each simplex are the official singular chains
with coefficients in the pullback of the system. -/
def pullbackChainEquiv (f : C(X, X)) (k : ℕ) :
    Chains X V k ≃ₗ[R] Chain (pullback f (system ℒ)) k := by
  classical exact finsuppLequivDFinsupp R

open scoped Classical in
/-- The chain of a single simplex with a coefficient. -/
theorem pullbackChainEquiv_single (f : C(X, X)) {k : ℕ} (σ : C(Splx k, X)) (a : V) :
    pullbackChainEquiv ℒ f k (Finsupp.single σ a) = DFinsupp.single σ a :=
  Finsupp.toDFinsupp_single σ a

/-- The track of a point of a simplex is a straight edge of the prism over the simplex. -/
theorem pathEdge_evalAt (k : ℕ) (σ : C(Splx k, X)) (p : Splx k) :
    pathEdge ((endsHomotopy K).evalAt (σ p)) = (homotopyPrism K k σ).comp
      (affineIn (convex_prismSet k) ![level k 0 p, level k 1 p]) := by
  refine ContinuousMap.ext fun t => ?_
  have h : prismCoords k (affineIn (convex_prismSet k) ![level k 0 p, level k 1 p] t) =
      (p, stdSimplexHomeomorphUnitInterval t) := by
    have ht := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_two] at ht
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (∑ i, t i • (![level k 0 p, level k 1 p] i).1).1 = _
      rw [Fin.sum_univ_two]
      show t 0 • p.1 + t 1 • p.1 = p.1
      rw [← add_smul, ht, one_smul]
    · show (∑ i, t i • (![level k 0 p, level k 1 p] i).1).2 = _
      rw [Fin.sum_univ_two]
      show t 0 • (0 : ℝ) + t 1 • (1 : ℝ) = t 1
      simp
  exact congrArg (fun q : Splx k × unitInterval => K (q.2, σ q.1)) h.symm

/-- **The end of a homotopy.**  For the prisms of a homotopy the operator `LocalSystem.prismEnd` is
the official map of chains at the end of the homotopy. -/
theorem mapEnd_system (k : ℕ) (c : Chains X V k) :
    mapEnd (endsHomotopy K) (system ℒ) k (pullbackChainEquiv ℒ (K.curry 0) k c) =
      singularChainEquiv ℒ k (ℒ.prismEnd (homotopyPrism K) k c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ u =>
    rw [pullbackChainEquiv_single, SpineCalculus.Singular.LocalSystem.prismEnd_single,
      singularChainEquiv_single]
    refine (map_single _ (homotopyIso (endsHomotopy K) (system ℒ)).hom σ u).trans ?_
    exact congrArg (fun τ => (DFinsupp.single ((K.curry 1).comp σ) (ℒ.val τ u) :
      Chain (system ℒ) k)) (pathEdge_evalAt K k σ (vertices k 0))

/-- The vertices of the prism over the standard simplex. -/
def corner (k : ℕ) (q : Fin 2 × Fin (k + 1)) : prismSet k :=
  level k (if q.1 = 0 then 0 else 1) (vertices k q.2)

/-- The affine simplices with the same vertices in the two versions of the prism. -/
theorem prodSwap_prismCoords_affineIn {k m : ℕ} (t : Fin (m + 1) → Fin 2 × Fin (k + 1)) :
    (ContinuousMap.prodSwap.comp (prismCoords k)).comp (affineIn (convex_prismSet k)
      (corner k ∘ t)) = Published2.SingularHomology.prismSimplex t := by
  refine ContinuousMap.ext fun s => Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun l => ?_))
  · show (∑ i, s i • (corner k (t i)).1).2 = (stdSimplex.map (Prod.fst ∘ t) s : Fin 2 → ℝ) 1
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show s i • ((if (t i).1 = 0 then 0 else 1 : unitInterval) : ℝ) = _
    obtain h | h : (t i).1 = 0 ∨ (t i).1 = 1 := by omega
    all_goals simp [h]
  · show (∑ i, s i • (corner k (t i)).1).1 l = (stdSimplex.map (Prod.snd ∘ t) s : Fin _ → ℝ) l
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Prod.fst_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show s i • (vertices k (t i).2 : Fin _ → ℝ) l = _
    simp [vertices, Pi.single_apply, eq_comm]

/-- The transport between the fibres over equal points is the identity. -/
theorem map_eqToHom_system {x y : FundamentalGroupoid X} (h : x = y) (u : V) :
    ((system ℒ).map (eqToHom h)).hom u = u := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- The official prism operator realises the triangulated prism. -/
theorem prismOperator_system_single (k : ℕ) (σ : C(Splx k, X)) (u : V) :
    prismOperator (endsHomotopy K) (system ℒ) k
        (pullbackChainEquiv ℒ (K.curry 0) k (Finsupp.single σ u)) =
      singularChainEquiv ℒ (k + 1) (ℒ.realize (convex_prismSet k) (homotopyPrism K k σ)
        (level k 0 (vertices k 0)) (k + 1) (Prism.standardPrism k) u) := by
  classical
  rw [pullbackChainEquiv_single, Prism.standardPrism, Published2.Prism.operator, map_sum,
    LinearMap.sum_apply, map_sum]
  refine (prismOperator_single (system ℒ) K σ u).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, LinearMap.smul_apply, map_zsmul]
  refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
  have hw : Published2.Prism.vertices (level k 0 ∘ vertices k) (level k 1 ∘ vertices k) i =
      corner k ∘ Published2.Prism.vertices (fun j => (0, j)) (fun j => (1, j)) i :=
    (Prism.comp_vertices (corner k) (fun j => (0, j)) (fun j => (1, j)) i).symm
  have h0 : Published2.Prism.vertices (level k 0 ∘ vertices k) (level k 1 ∘ vertices k) i 0 =
      level k 0 (vertices k 0) := by
    simp [Published2.Prism.vertices]
  rw [SpineCalculus.Singular.LocalSystem.realize_single, singularChainEquiv_single, h0,
    SpineCalculus.Singular.LocalSystem.segment_self, hw, homotopyPrism, ContinuousMap.comp_assoc,
    prodSwap_prismCoords_affineIn]
  refine congrArg (fun a => (DFinsupp.single _ a : Chain (system ℒ) (k + 1))) ?_
  have h := (SingularHomology.prismSimplex_vertices_vertex_zero i).symm
  exact (LinearMap.congr_fun (modelTransport_of_eq (system ℒ) _ h
    (congrArg (fun p => FundamentalGroupoid.mk (K (p.1, σ p.2))) h)) u).trans
      (map_eqToHom_system ℒ _ u)

/-- The chains whose boundaries are the differences between the two prism operators of a homotopy,
up to the same chains over the boundary. -/
def prismOperatorDifference (k : ℕ) : Chains X V k →ₗ[R] Chains X V (k + 2) :=
  Finsupp.lsum R fun σ => ℒ.realize (convex_prismSet k) (homotopyPrism K k σ)
    (level k 0 (vertices k 0)) (k + 2) (Prism.prismDifference k)

/-- The difference of the prism operators over a face of a simplex. -/
theorem prismOperatorDifference_face (k : ℕ) (σ : C(Splx (k + 1), X)) (i : Fin (k + 2)) (u : V) :
    prismOperatorDifference ℒ K k (Finsupp.single (σ.comp (face k i))
      ((ℒ.comap (K.curry 0)).segment (convex_splx (k + 1)) σ (vertices (k + 1) 0)
        (vertices (k + 1) (i.succAbove 0)) u)) =
      ℒ.realize (convex_prismSet (k + 1)) (homotopyPrism K (k + 1) σ)
        (level (k + 1) 0 (vertices (k + 1) 0)) (k + 2)
          (TupleComplex.map (sideMap k i) (k + 3) (Prism.prismDifference k)) u := by
  have hface : homotopyPrism K k (σ.comp (face k i)) =
      (homotopyPrism K (k + 1) σ).comp (sideMap k i) := rfl
  have h := ℒ.segment_comp (convex_splx (k + 1)) (hs' := convex_prismSet (k + 1))
    (isAffineBetween_level 0) (homotopyPrism K (k + 1) σ) (vertices (k + 1) 0)
    (vertices (k + 1) (i.succAbove 0))
  rw [prismOperatorDifference, Finsupp.lsum_single, hface, ← ℒ.realize_comp (convex_prismSet k)
    (isAffineBetween_sideMap i) (homotopyPrism K (k + 1) σ)
    (level (k + 1) 0 (vertices (k + 1) 0)) (level k 0 (vertices k 0)) (Prism.prismDifference k) u]
  congr 1
  refine (LinearEquiv.congr_fun h u).trans ?_
  congr 2
  show level (k + 1) 0 (vertices (k + 1) (i.succAbove 0)) =
    level (k + 1) 0 (face k i (vertices k 0))
  rw [face_eq_affine, show affine (vertices (k + 1) ∘ i.succAbove) (vertices k 0) =
    (vertices (k + 1) ∘ i.succAbove) 0 from affine_vertex _ 0]
  rfl

/-- **The prism operators in degree zero.**  They differ by a boundary. -/
theorem prism_sub_prismOperator_zero (c : Chains X V 0) :
    singularChainEquiv ℒ 1 (ℒ.prism (homotopyPrism K) 0 c) -
      prismOperator (endsHomotopy K) (system ℒ) 0 (pullbackChainEquiv ℒ (K.curry 0) 0 c) =
    singularChainEquiv ℒ 1 (ℒ.bdry 1 (prismOperatorDifference ℒ K 0 c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_sub_add_comm, hx, hy]
  | single σ u =>
    rw [prismOperator_system_single, ← map_sub, SpineCalculus.Singular.LocalSystem.prism,
      Finsupp.lsum_single, ← LinearMap.sub_apply, ← map_sub, Prism.prismChain_zero.2,
      prismOperatorDifference, Finsupp.lsum_single,
      SpineCalculus.Singular.LocalSystem.bdry_realize]

/-- **The prism operators.**  For the prisms of a homotopy of maps from `X` to `X` the operator
`LocalSystem.prism` and the official prism operator agree up to a homotopy of homotopies. -/
theorem prism_sub_prismOperator (k : ℕ) (c : Chains X V (k + 1)) :
    singularChainEquiv ℒ (k + 2) (ℒ.prism (homotopyPrism K) (k + 1) c) -
      prismOperator (endsHomotopy K) (system ℒ) (k + 1)
        (pullbackChainEquiv ℒ (K.curry 0) (k + 1) c) =
    singularChainEquiv ℒ (k + 2) (ℒ.bdry (k + 2) (prismOperatorDifference ℒ K (k + 1) c) -
      prismOperatorDifference ℒ K k ((ℒ.comap (K.curry 0)).bdry k c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, map_sub] at hx hy ⊢
    rw [add_sub_add_comm, hx, hy]
    abel
  | single σ u =>
    rw [prismOperator_system_single, ← map_sub, SpineCalculus.Singular.LocalSystem.prism,
      Finsupp.lsum_single, ← LinearMap.sub_apply, ← map_sub, Prism.prismChain_succ,
      prismOperatorDifference, Finsupp.lsum_single,
      SpineCalculus.Singular.LocalSystem.bdry_realize,
      SpineCalculus.Singular.LocalSystem.bdry_single, map_sub, LinearMap.sub_apply]
    congr 2
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
      prismOperatorDifference_face]

end Published2.Links.LocalCoefficients

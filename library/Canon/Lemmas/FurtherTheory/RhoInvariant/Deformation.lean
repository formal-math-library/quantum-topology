/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SingularHomology.DoubledPrism
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.GaugePull

/-!
# Twisted cocycles along a deformation

A deformation of the identity does not change the class of a twisted cocycle: the prisms over the
simplices, lifted to the sheets of the coefficient system, give the homotopy.  So a cocycle that
vanishes on a subspace into which the space can be deformed is a coboundary.

## Main results

* `FurtherTheory.RhoInvariant.equivariantCoboundary_prismPull`: the cocycle pulled back along the
  deformation is cohomologous to the cocycle.
* `FurtherTheory.RhoInvariant.exists_coboundary_eq_of_deformation`: cocycles that vanish on the end
  of the deformation.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSubdivision
open TopManifold TopManifold.IsEquivariantL2Signature SingularSimplex TopologicalFour
open TopologicalFour.InfiniteRank TopologicalFour.Twisted Finsupp

noncomputable section

namespace FurtherTheory.RhoInvariant

section Lift

variable {X : Type} [TopologicalSpace X] {G : Type} [Group G] {Z Z' : Type} [TopologicalSpace Z]
  [TopologicalSpace Z'] {S : Straightening Z} {S' : Straightening Z'} {a : Simplex X 1 → G}
  {k : ℕ}

omit [Group G] in
/-- Lifting tuples through a map that carries straight simplices to straight simplices. -/
theorem lift_comp (F : C(Z, X)) (g : C(Z', Z))
    (hg : ∀ {j : ℕ} (w : Fin (j + 1) → Z'), g.comp (S'.aff w) = S.aff (g ∘ w)) (z : Z')
    (c : TupleComplex.Chain Z' (k + 1)) :
    lift S' a (F.comp g) z k c = lift S a F (g z) k (TupleComplex.map g (k + 1) c) := by
  have himage : ∀ {j : ℕ} (w : Fin (j + 1) → Z'), image S' (F.comp g) w = image S F (g ∘ w) :=
    fun w => by rw [image, image, ContinuousMap.comp_assoc, hg]
  suffices h : lift S' a (F.comp g) z k = lift S a F (g z) k ∘ₗ TupleComplex.map g (k + 1) from
    LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  rw [LinearMap.comp_apply, TupleComplex.map_single, lift_single, lift_single, himage, label,
    himage, label]
  refine congrArg (fun u => single (_, a (image S F u)) 1) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Lifting tuples from another base point. -/
theorem translate_lift (ha : IsCocycle a) (F : C(Z, X)) (z z' : Z)
    (c : TupleComplex.Chain Z (k + 1)) :
    translate (label S a F z z') k (lift S a F z' k c) = lift S a F z k c := by
  suffices h : translate (label S a F z z') k ∘ₗ lift S a F z' k = lift S a F z k from
    LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  rw [LinearMap.comp_apply, lift_single, lift_single, translate_single, label_mul S ha]

end Lift

/-- The straight simplices of the prism over a standard simplex. -/
def prismStraightening (n : ℕ) : Straightening (Splx n × ℝ) where
  aff v := (affine fun i => (v i).1).prodMk ⟨fun t => ∑ i, t i * (v i).2,
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).mul_const _⟩
  aff_vertex v i := Prod.ext (affine_vertex _ i) <| by
    show ∑ j, (stdSimplex.vertex i) j * (v j).2 = _
    simp [stdSimplex.vertex, Pi.single_apply]
  aff_comp v w := ContinuousMap.ext fun t => Prod.ext (affine_affine _ _ t) <| by
    show ∑ i, affine w t i * (v i).2 = ∑ j, t j * ∑ i, w j i * (v i).2
    simp only [SingularSubdivision.affine_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {n : ℕ}

/-- The track of a simplex under a deformation. -/
def simplexTrack (H : C(ℝ × X, X)) (σ : Simplex X n) : C(Splx n × ℝ, X) :=
  H.comp ⟨fun p => (p.2, toMap σ p.1), by fun_prop⟩

/-- The bottom and the top of the prism. -/
def prismEnd (n : ℕ) : Splx n ⊕ Splx n → Splx n × ℝ :=
  Sum.elim (fun p => (p, 0)) fun p => (p, 1)

/-- A twisted cochain on the prism over a simplex. -/
def prismPull (a : singularCochain X Γ 1) (H : C(ℝ × X, X))
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)) : singularCochain X (MonoidAlgebra ℂ Γ) n :=
  fun σ => ev (groupAlgebraAct Γ) φ (lift (prismStraightening n) a (simplexTrack H σ)
    (stdSimplex.vertex 0, 0) (n + 1) (TupleComplex.map (prismEnd n) (n + 2)
      (TupleComplex.double (n + 1) (single (vertices n) 1))))

/-- The total mass of a point of a standard simplex is one. -/
theorem sum_splx (t : Splx n) : ∑ i, t i = 1 := t.2.2

/-- The top of the prism is the end of the deformation. -/
theorem image_top (H : C(ℝ × X, X)) (σ : Simplex X n) :
    image (prismStraightening n) (simplexTrack H σ) (fun i => (vertices n i, 1)) =
      (TopCat.toSSet.map (TopCat.ofHom (deformationEnd H))).app (op ⦋n⦌) σ :=
  ext_toMap fun t => by
    rw [toMap_image]
    show H (∑ i, t i * 1, toMap σ (affine (vertices n) t)) = H (1, toMap σ t)
    rw [show affine (vertices n) t = t from affine_vertices t]
    simp only [mul_one, sum_splx]

/-- The bottom of the prism is its start. -/
theorem image_bottom {H : C(ℝ × X, X)} (h0 : ∀ x, H (0, x) = x) (σ : Simplex X n) :
    image (prismStraightening n) (simplexTrack H σ) (fun i => (vertices n i, 0)) = σ :=
  ext_toMap fun t => by
    rw [toMap_image]
    show H (∑ i, t i * 0, toMap σ (affine (vertices n) t)) = toMap σ t
    rw [show affine (vertices n) t = t from affine_vertices t]
    simp only [mul_zero, Finset.sum_const_zero, h0]

omit [Group Γ] in
/-- The edge from the bottom to the top is the track of the vertex. -/
theorem label_track (H : C(ℝ × X, X)) (σ : Simplex X n) (p : Splx n) :
    label (prismStraightening n) a (simplexTrack H σ) (p, 0) (p, 1) =
      trackValue a H (toMap σ p) := by
  refine congrArg a (ext_toMap fun t => ?_)
  have hp : affine (fun i => (![(p, (0 : ℝ)), (p, 1)] i).1) t = p := stdSimplex.ext <| funext
    fun l => by
      rw [SingularSubdivision.affine_apply, Fin.sum_univ_two]
      show t 0 * p l + t 1 * p l = p l
      rw [← add_mul, ← Fin.sum_univ_two (f := fun i => t i), sum_splx, one_mul]
  rw [toMap_image]
  show H (∑ i, t i * (![(p, (0 : ℝ)), (p, 1)] i).2,
    toMap σ (affine (fun i => (![(p, (0 : ℝ)), (p, 1)] i).1) t)) = _
  rw [hp]
  simp [seg, affineSimplex, Fin.sum_univ_two, affine_pair]

omit [Group Γ] in
/-- The edges of the bottom are those of the simplex. -/
theorem label_bottom {H : C(ℝ × X, X)} (h0 : ∀ x, H (0, x) = x) (σ : Simplex X n) (p q : Splx n) :
    label (prismStraightening n) a (simplexTrack H σ) (p, 0) (q, 0) =
      label (.stdSimplex n) a (toMap σ) p q := by
  refine congrArg a (ext_toMap fun t => ?_)
  rw [toMap_image, toMap_image]
  show H (∑ i, t i * (![(p, (0 : ℝ)), (q, 0)] i).2,
    toMap σ (affine (fun i => (![(p, (0 : ℝ)), (q, 0)] i).1) t)) = toMap σ (affine ![p, q] t)
  rw [show (fun i => (![(p, (0 : ℝ)), (q, 0)] i).1) = ![p, q] by funext i; fin_cases i <;> rfl]
  simp [Fin.sum_univ_two, h0]

/-- **The homotopy formula** for a cocycle. -/
theorem equivariantCoboundary_prismPull (ha : IsGroupCocycle a) {H : C(ℝ × X, X)}
    (h0 : ∀ x, H (0, x) = x) {φ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)}
    (hφ : equivariantCoboundary a φ = 0) :
    equivariantCoboundary a (prismPull a H φ) = gaugePull a H φ - φ := by
  have ha' := isCocycle_of_isGroupCocycle ha
  funext σ
  set F := simplexTrack H σ
  set z : Splx (n + 1) × ℝ := (stdSimplex.vertex 0, 0)
  have hd := congrArg (fun c => ev (groupAlgebraAct Γ) φ
    (lift (prismStraightening (n + 1)) a F z (n + 1) (TupleComplex.map (prismEnd (n + 1)) (n + 2) c)))
    (TupleComplex.bdry_double (n + 1) (single (vertices (n + 1)) 1))
  simp only [map_add, map_sub] at hd
  rw [TupleComplex.map_bdry, ← bdry_lift _ ha', ← ev_cobdry, ← equivariantCoboundary_eq_cobdry ha,
    hφ] at hd
  -- the top and the bottom of the prism
  have htop : ev (groupAlgebraAct Γ) φ (lift (prismStraightening (n + 1)) a F z (n + 1)
      (TupleComplex.map (prismEnd (n + 1)) (n + 2) (TupleComplex.map Sum.inr (n + 2)
        (single (vertices (n + 1)) 1)))) = gaugePull a H φ σ := by
    rw [TupleComplex.map_single, TupleComplex.map_single, lift_single, ev_single,
      groupAlgebraAct_apply]
    exact congrArg₂ (fun g τ => MonoidAlgebra.single g 1 * φ τ) (label_track H σ _) (image_top H σ)
  have hbot : ev (groupAlgebraAct Γ) φ (lift (prismStraightening (n + 1)) a F z (n + 1)
      (TupleComplex.map (prismEnd (n + 1)) (n + 2) (TupleComplex.map Sum.inl (n + 2)
        (single (vertices (n + 1)) 1)))) = φ σ := by
    rw [TupleComplex.map_single, TupleComplex.map_single, lift_single, ev_single,
      groupAlgebraAct_apply]
    refine (congrArg₂ (fun g τ => MonoidAlgebra.single g 1 * φ τ) (label_self _ ha' F z)
      (image_bottom h0 σ)).trans ?_
    rw [← MonoidAlgebra.one_def, one_mul]
  -- the sides
  have hside : ev (groupAlgebraAct Γ) φ (lift (prismStraightening (n + 1)) a F z (n + 1)
      (TupleComplex.map (prismEnd (n + 1)) (n + 2) (TupleComplex.double (n + 1)
        (TupleComplex.bdry (Splx (n + 1)) (n + 1) (single (vertices (n + 1)) 1))))) =
      equivariantCoboundary a (prismPull a H φ) σ := by
    rw [equivariantCoboundary_eq_cobdry ha, cobdry, bdryOne, TupleComplex.bdry_single]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    let v : Fin (n + 1) → Splx (n + 1) := vertices (n + 1) ∘ i.succAbove
    let g : C(Splx n × ℝ, Splx (n + 1) × ℝ) := (affine v).prodMap (.id ℝ)
    have hg : ∀ {j : ℕ} (w : Fin (j + 1) → Splx n × ℝ),
        g.comp ((prismStraightening n).aff w) = (prismStraightening (n + 1)).aff (g ∘ w) :=
      fun w => ContinuousMap.ext fun t => Prod.ext (affine_affine _ _ t) rfl
    have hF : simplexTrack H ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = F.comp g :=
      ContinuousMap.ext fun p => congrArg (fun x => H (p.2, x)) <| by
        refine (congrArg (fun τ => toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) p.1)
          (image_vertices σ).symm).trans ?_
        rw [δ_image, toMap_image]
        rfl
    have hv : affine v ∘ vertices n = v := funext fun j => affine_vertex _ j
    have hend : g ∘ prismEnd n = prismEnd (n + 1) ∘ Sum.map (affine v) (affine v) :=
      funext fun x => by cases x <;> rfl
    have hl : label (.stdSimplex (n + 1)) a (toMap σ) (stdSimplex.vertex 0)
        (stdSimplex.vertex (i.succAbove 0)) =
        label (prismStraightening (n + 1)) a F z (g (stdSimplex.vertex 0, 0)) := by
      rw [show g (stdSimplex.vertex 0, 0) = (stdSimplex.vertex (i.succAbove 0), 0) from
        Prod.ext (affine_vertex v 0) rfl]
      exact (label_bottom h0 σ _ _).symm
    rw [ev_single, prismPull, hF, lift_comp F g hg, ← ev_translate, hl, translate_lift ha',
      TupleComplex.map_map, hend, ← TupleComplex.map_map, TupleComplex.map_double,
      TupleComplex.map_single, hv]
  rw [htop, hbot, hside] at hd
  rw [Pi.sub_apply, ← hd, right_eq_add]
  simp [ev, linearCombination_apply]

/-- On a simplex that the deformation keeps where a cochain vanishes the prism has value zero. -/
theorem prismPull_mem_vanishingCochains {H : C(ℝ × X, X)} {S T : Set X}
    (hT : ∀ x ∈ T, ∀ t, H (t, x) ∈ S) {φ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)}
    (hφ : φ ∈ vanishingCochains S (n + 1)) : prismPull a H φ ∈ vanishingCochains T n := by
  refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
  rw [prismPull]
  generalize TupleComplex.map (prismEnd n) (n + 2)
    (TupleComplex.double (n + 1) (single (vertices n) 1)) = c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single w m =>
    rw [← smul_single_one, map_smul, map_smul, lift_single, ev_single,
      mem_relativeCochains_iff_forall.1 hφ _ fun t => ?_, map_zero, smul_zero]
    rw [toMap_image]
    exact hT _ (hσ _) _

/-- **A cocycle that vanishes where the space can be deformed to is a coboundary**, of a cochain
that vanishes on the part that the deformation keeps there. -/
theorem exists_coboundary_eq_of_deformation (ha : IsGroupCocycle a) {H : C(ℝ × X, X)}
    (h0 : ∀ x, H (0, x) = x) {S T : Set X} (h1 : ∀ x, H (1, x) ∈ S)
    (hT : ∀ x ∈ T, ∀ t, H (t, x) ∈ S) {φ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)}
    (hφ : equivariantCoboundary a φ = 0) (hφS : φ ∈ vanishingCochains S (n + 1)) :
    ∃ w ∈ vanishingCochains T n, equivariantCoboundary a w = φ := by
  refine ⟨-prismPull a H φ, (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) T n).neg_mem
    (prismPull_mem_vanishingCochains hT hφS), ?_⟩
  have hg : gaugePull a H φ = 0 := funext fun σ => by
    have h : ∀ t, toMap ((TopCat.toSSet.map (TopCat.ofHom (deformationEnd H))).app
      (op ⦋n + 1⦌) σ) t ∈ S := fun t => h1 (toMap σ t)
    rw [gaugePull, pullCochain, mem_relativeCochains_iff_forall.1 hφS _ h, mul_zero]
    rfl
  rw [← twistedCoboundary_apply, map_neg, twistedCoboundary_apply,
    equivariantCoboundary_prismPull ha h0 hφ, hg, zero_sub, neg_neg]

end FurtherTheory.RhoInvariant

end

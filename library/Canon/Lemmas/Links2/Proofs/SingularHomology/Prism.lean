import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainsOver
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SkeletalDeformation
import Canon.Published2.SingularHomology.Prism

/-!
# Prisms over singular chains

The proofs use the prism of height `h` over a chain, a chain of `X × ℝ`, and the chain swept out by
a homotopy of a singular simplex, with integral coefficients and with coefficients in a ring.  All
of them are values of the official prism operator of a homotopy.

## Main results

* `Published2.Links.SingularHomology.prismChain_eq_prismOperator`
* `Published2.Links.SingularHomology.sweptSimplexChain_eq_prismOperator`
* `Published2.Links.SingularHomology.sweptChain_eq_prismOperator`
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace Published2.Links.SingularHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {n : ℕ}

/-- The vertex lists of the simplices of a prism in the proofs are the official ones. -/
theorem prismVertices_eq {α : Type*} (a b : Fin (n + 1) → α) (i : Fin (n + 1)) :
    Canon.FiniteGauge.prismVertices a b i = Published2.Prism.vertices a b i := by
  funext j
  unfold Canon.FiniteGauge.prismVertices Published2.Prism.vertices
  by_cases h : (j : ℕ) ≤ i
  · have h' : j ≤ i.castSucc := h
    rw [dif_pos h, if_pos h', Fin.predAbove_of_le_castSucc _ _ h']
    rfl
  · have h' : i.castSucc < j := not_le.1 h
    rw [dif_neg h, if_neg (not_le.2 h'), Fin.predAbove_of_castSucc_lt _ _ h']
    rfl

/-- The `i`-th simplex of the official subdivision of the prism over the standard simplex. -/
abbrev prismPiece (n : ℕ) (i : Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (n + 2)), unitInterval × stdSimplex ℝ (Fin (n + 1))) :=
  Published2.SingularHomology.prismSimplex
    (Published2.Prism.vertices (fun k => (0, k)) (fun k => (1, k)) i)

/-- The prism operator on a simplex. -/
theorem prismOperator_overSimplex {f g : C(X, Y)} (F : f.Homotopy g) (σ : Canon.SingularSimplex X n) :
    Published2.SingularHomology.prismOperator R F n (overSimplex R σ) =
      ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) • overSimplex R (F.toContinuousMap.comp
        (((ContinuousMap.id unitInterval).prodMap σ).comp (prismPiece n i))) := by
  have key : ∀ {A B : Type} (v : A → B →₀ R) (a : A),
      Finsupp.linearCombination R v (Finsupp.single a 1) = v a := fun v a => by
    rw [Finsupp.linearCombination_single, one_smul]
  refine (key _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Equiv.apply_symm_apply, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

/-- The simplices of the prism of height `h` over a singular simplex. -/
theorem prismSimplex_apply (h : ℝ) (τ : Canon.SingularSimplex X n) (i : Fin (n + 1))
    (s : Canon.ClosedSimplex (n + 1)) :
    Canon.prismSimplex τ (Canon.FiniteGauge.prismVertices (Canon.levelVertices 0 n)
        (Canon.levelVertices h n) i) s =
      (τ (prismPiece n i s).2, (prismPiece n i s).1 * h) := by
  rw [prismVertices_eq]
  refine Prod.ext (congrArg τ ?_) ?_
  · refine Eq.trans ?_ (Canon.map_eq_affineSimplex _ s).symm
    congr 2
    funext j
    simp only [Function.comp_apply, Published2.Prism.vertices]
    split_ifs <;> rfl
  · refine (Canon.straightSimplex_apply _ s).trans ?_
    have h1 : ((prismPiece n i s).1 : ℝ) =
        ∑ j, s j * Published2.Prism.vertices (fun _ => (0 : ℝ)) (fun _ => 1) i j := by
      change (stdSimplex.map _ s) 1 = _
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, Published2.Prism.vertices]
      split_ifs <;> simp_all
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Published2.Prism.vertices, smul_eq_mul]
    split_ifs <;> simp [Canon.levelVertices]

/-- The homotopy in `X × ℝ` that lifts the copy of `X` at height `0` to the one at height `h`. -/
def levelHomotopy (X : Type) [TopologicalSpace X] (h : ℝ) :
    ((ContinuousMap.id X).prodMk (ContinuousMap.const X (0 : ℝ))).Homotopy
      ((ContinuousMap.id X).prodMk (ContinuousMap.const X h)) where
  toFun p := (p.2, p.1 * h)
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- **The prism over a chain.**  For every height and every integral singular chain, the prism of
the proofs is the value of the official prism operator of the homotopy that lifts the space to that
height. -/
theorem prismChain_eq_prismOperator (h : ℝ) (c : Canon.singularChains X n) :
    intEquiv (X × ℝ) (n + 1) (Canon.prismChain X h n c) =
      Published2.SingularHomology.prismOperator ℤ (levelHomotopy X h) n (intEquiv X n c) := by
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (intEquiv (X × ℝ) (n + 1)).toAddMonoidHom.comp (Canon.prismChain X h n))
    (g := (Published2.SingularHomology.prismOperator ℤ (levelHomotopy X h) n).toAddMonoidHom.comp
      (intEquiv X n).toAddMonoidHom) fun σ => ?_) c
  refine Eq.trans ?_ ((congrArg _ (intEquiv_toChain σ)).trans
    (prismOperator_overSimplex (levelHomotopy X h) σ)).symm
  simp only [AddMonoidHom.comp_apply, Canon.prismChain_toChain, Canon.FiniteGauge.prismSum, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (int_smul_eq_zsmul _ _ _).symm
  refine congrArg _ ((intEquiv_toChain _).trans (congrArg _ (ContinuousMap.ext fun s => ?_)))
  exact prismSimplex_apply h σ i s

/-- A homotopy of a singular simplex, with the time as first factor. -/
def simplexHomotopy (G : C(Canon.ClosedSimplex n × unitInterval, X)) :
    (G.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))).Homotopy
      (Canon.endSimplex G) where
  toFun p := G (p.2, p.1)
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- **The chain swept out by a homotopy of a singular simplex**, with coefficients in a ring, is the
value of the official prism operator of the homotopy at the identical simplex. -/
theorem sweptChain_eq_prismOperator (G : C(Canon.ClosedSimplex n × unitInterval, X)) :
    overEquiv X R (n + 1) (Canon.sweptChain R G) =
      Published2.SingularHomology.prismOperator R (simplexHomotopy G) n
        (overSimplex R (ContinuousMap.id (Canon.ClosedSimplex n))) := by
  rw [prismOperator_overSimplex, Canon.sweptChain, Canon.prismChain_toChain]
  simp only [Canon.FiniteGauge.prismSum, map_sum, map_zsmul, Canon.pushChain_toChain,
    Canon.scalarChain_toChain, overEquiv_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  refine congrArg _ (congrArg _ (ContinuousMap.ext fun s => ?_))
  have h := prismSimplex_apply 1 (ContinuousMap.id (Canon.ClosedSimplex n)) i s
  refine (congrArg (fun q : Canon.ClosedSimplex n × ℝ =>
    G (q.1, Set.projIcc 0 1 zero_le_one q.2)) h).trans (congrArg G (Prod.ext rfl ?_))
  simp

/-- **The chain swept out by a homotopy of a singular simplex**, with integral coefficients, is the
value of the official prism operator of the homotopy at the identical simplex. -/
theorem sweptSimplexChain_eq_prismOperator (G : C(Canon.ClosedSimplex n × unitInterval, X)) :
    intEquiv X (n + 1) (Canon.sweptSimplexChain G) =
      Published2.SingularHomology.prismOperator ℤ (simplexHomotopy G) n
        (overSimplex ℤ (ContinuousMap.id (Canon.ClosedSimplex n))) := by
  rw [← overEquiv_scalarChain]
  exact sweptChain_eq_prismOperator G

end Published2.Links.SingularHomology

end

import Canon.Lemmas.Links2.Shuffle.Boundary
import Canon.Lemmas.Links2.SingularHomology.ChainBoundary
import Canon.Published2.SingularHomology.CrossProduct

/-!
# The cross product of singular chains: the Leibniz rule

Chains of ordered simplices of `Δᵖ × Δ^q` are read as chains of `X × Y` through a singular simplex
of `X` and one of `Y`.  Reading respects boundaries, so the Leibniz rule of the cross product of
ordered simplices gives that of singular chains.

## Main results

* `Published2.SingularHomology.crossProduct_single`: the cross product of two simplices.
* `Published2.SingularHomology.bd_crossTo`: the Leibniz rule.
-/

open CategoryTheory Opposite Simplicial

universe v u

noncomputable section

namespace Published2.SingularHomology

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {p q n : ℕ}

/-- The simplex of `Δᵖ × Δ^q` with the vertices `t`, read through two singular simplices. -/
def productFace (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (t : Fin (n + 1) → Fin (p + 1) × Fin (q + 1)) :
    (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋n⦌ :=
  ((TopCat.of (X × Y)).toSSetObjEquiv (op ⦋n⦌)).symm
    ((((TopCat.of X).toSSetObjEquiv (op ⦋p⦌) σ).prodMap
      ((TopCat.of Y).toSSetObjEquiv (op ⦋q⦌) τ)).comp (productSimplex t))

/-- Chains of ordered simplices of `Δᵖ × Δ^q`, read through two singular simplices. -/
def readProduct (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (n : ℕ) :
    ((Fin (n + 1) → Fin (p + 1) × Fin (q + 1)) →₀ ℤ) →ₗ[ℤ]
      ((TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋n⦌ →₀ R) :=
  Finsupp.linearCombination ℤ fun t => Finsupp.single (productFace σ τ t) 1

/-- One ordered simplex, read through two singular simplices. -/
theorem readProduct_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (t : Fin (n + 1) → Fin (p + 1) × Fin (q + 1))
    (c : ℤ) : readProduct R σ τ n (Finsupp.single t c) =
      Finsupp.single (productFace σ τ t) (c : R) := by
  rw [readProduct, Finsupp.linearCombination_single, Finsupp.smul_single, zsmul_one]

/-- The cross product of two simplices. -/
theorem crossProduct_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (r s : R) :
    crossProduct R p q (Finsupp.single σ r) (Finsupp.single τ s) =
      (r * s) • readProduct R σ τ (p + q) (Shuffle.crossProduct id id) := by
  have h : readProduct R σ τ (p + q) (Shuffle.crossProduct id id) =
      ∑ s : Shuffle p q, Finsupp.single (productFace σ τ s.1) (s.sign : R) := by
    rw [Shuffle.crossProduct, map_sum]
    exact Finset.sum_congr rfl fun s _ => readProduct_single R σ τ _ _
  rw [h, mul_smul]
  refine (congrArg (fun f : ((TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌ →₀ R) →ₗ[R]
    ((TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋p + q⦌ →₀ R) => f (Finsupp.single τ s))
    (Finsupp.linearCombination_single R r σ)).trans ?_
  exact congrArg (fun c : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋p + q⦌ →₀ R => r • c)
    (Finsupp.linearCombination_single R s τ)

/-- A face of a singular simplex, as a map. -/
theorem toSSetObjEquiv_δ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (i : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) :
    (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) z =
      (TopCat.of X).toSSetObjEquiv (op ⦋n + 1⦌) σ (stdSimplex.map i.succAbove z) :=
  rfl

/-- A face of a simplex of the product. -/
theorem δ_productFace (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌)
    (t : Fin (n + 2) → Fin (p + 1) × Fin (q + 1)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of (X × Y))).δ i (productFace σ τ t) =
      productFace σ τ (t ∘ i.succAbove) := by
  refine ((TopCat.of (X × Y)).toSSetObjEquiv (op ⦋n⦌)).injective (ContinuousMap.ext fun z => ?_)
  exact Prod.ext
    (congrArg ((TopCat.of X).toSSetObjEquiv (op ⦋p⦌) σ) (stdSimplex.map_comp_apply _ _ z))
    (congrArg ((TopCat.of Y).toSSetObjEquiv (op ⦋q⦌) τ) (stdSimplex.map_comp_apply _ _ z))

/-- Reading through a face of the first simplex. -/
theorem productFace_δ_left (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌)
    (t : Fin (n + 1) → Fin (p + 1) × Fin (q + 1)) (i : Fin (p + 2)) :
    productFace ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) τ t =
      productFace σ τ (Prod.map i.succAbove id ∘ t) := by
  refine congrArg ((TopCat.of (X × Y)).toSSetObjEquiv (op ⦋n⦌)).symm (ContinuousMap.ext fun z => ?_)
  exact Prod.ext (congrArg ((TopCat.of X).toSSetObjEquiv (op ⦋p + 1⦌) σ)
    (stdSimplex.map_comp_apply _ _ z)) rfl

/-- Reading through a face of the second simplex. -/
theorem productFace_δ_right (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q + 1⦌)
    (t : Fin (n + 1) → Fin (p + 1) × Fin (q + 1)) (i : Fin (q + 2)) :
    productFace σ ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ) t =
      productFace σ τ (Prod.map id i.succAbove ∘ t) := by
  refine congrArg ((TopCat.of (X × Y)).toSSetObjEquiv (op ⦋n⦌)).symm (ContinuousMap.ext fun z => ?_)
  exact Prod.ext rfl (congrArg ((TopCat.of Y).toSSetObjEquiv (op ⦋q + 1⦌) τ)
    (stdSimplex.map_comp_apply _ _ z))

/-- Reading through two singular simplices respects boundaries. -/
theorem d_readProduct (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌)
    (c : (Fin (n + 2) → Fin (p + 1) × Fin (q + 1)) →₀ ℤ) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of (X × Y))).d (n + 1) n).hom
        (readProduct R σ τ (n + 1) c) = readProduct R σ τ n (Shuffle.boundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact map_zero _
  | add c c' h h' =>
    rw [map_add, map_add, map_add, ← h, ← h']
    exact map_add _ _ _
  | single t c =>
    rw [readProduct_single, d_single, Shuffle.boundary_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [δ_productFace, map_zsmul, readProduct_single, Finsupp.smul_single, zsmul_eq_mul]
    push_cast
    rfl

/-- The cross product of images of two ordered simplices. -/
theorem cross_comp {V W V' W' : Type*} (h : p + q = n) (a : Fin (p + 1) → V) (b : Fin (q + 1) → W)
    (f : V → V') (g : W → W') :
    Shuffle.cross h (f ∘ a) (g ∘ b) =
      (Shuffle.cross h a b).mapDomain fun s => Prod.map f g ∘ s := by
  rw [Shuffle.cross, Shuffle.cross, ← Finsupp.mapDomain_comp, Shuffle.crossProduct,
    Shuffle.crossProduct, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rfl

/-- Reading the cross product of the vertices of `Δᵖ` and `Δ^q` through a face of the first
simplex. -/
theorem readProduct_δ_left (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (h : p + q = n) (i : Fin (p + 2)) :
    readProduct R ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) τ n (Shuffle.cross h id id) =
      readProduct R σ τ n (Shuffle.cross h i.succAbove id) := by
  have h1 := cross_comp h id id i.succAbove (id : Fin (q + 1) → _)
  rw [Function.comp_id, Function.comp_id] at h1
  rw [h1, readProduct, readProduct, Finsupp.linearCombination_mapDomain]
  simp only [productFace_δ_left]
  rfl

/-- Reading the cross product of the vertices of `Δᵖ` and `Δ^q` through a face of the second
simplex. -/
theorem readProduct_δ_right (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q + 1⦌) (h : p + q = n) (i : Fin (q + 2)) :
    readProduct R σ ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ) n (Shuffle.cross h id id) =
      readProduct R σ τ n (Shuffle.cross h id i.succAbove) := by
  have h1 := cross_comp h id id (id : Fin (p + 1) → _) i.succAbove
  rw [Function.comp_id, Function.comp_id] at h1
  rw [h1, readProduct, readProduct, Finsupp.linearCombination_mapDomain]
  simp only [productFace_δ_right]
  rfl

/-- The cross product of two simplices, with its dimension `p + q` called `n`. -/
theorem XIsoOfEq_crossProduct_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (r s : R) (h : p + q = n) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of (X × Y))).XIsoOfEq h).hom.hom
        (crossProduct R p q (Finsupp.single σ r) (Finsupp.single τ s)) =
      (r * s) • readProduct R σ τ n (Shuffle.cross h id id) := by
  subst h
  rw [Shuffle.cross_rfl]
  exact crossProduct_single R σ τ r s

variable (X) in
/-- The boundary of singular chains, between the modules of finitely supported functions on the
singular simplices. -/
def bd (n : ℕ) : ((TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ R) →ₗ[R]
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) :=
  (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom

variable (X Y) in
/-- The cross product of singular chains, with its dimension `p + q` called `n`, between the modules
of finitely supported functions on the singular simplices. -/
def crossTo (h : p + q = n) : ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ R) →ₗ[R]
    ((TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌ →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋n⦌ →₀ R) :=
  (crossProduct R p q).compr₂
    (((TopCat.singularChainComplexOver R).obj (TopCat.of (X × Y))).XIsoOfEq h).hom.hom

/-- The cross product of two simplices. -/
theorem crossTo_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (r s : R) (h : p + q = n) :
    crossTo R X Y h (Finsupp.single σ r) (Finsupp.single τ s) =
      (r * s) • readProduct R σ τ n (Shuffle.cross h id id) :=
  XIsoOfEq_crossProduct_single R σ τ r s h

/-- The Leibniz rule for two simplices. -/
theorem bd_crossTo_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q + 1⦌) (r s : R) (h : p + 1 + (q + 1) = n + 1) :
    bd R (X × Y) n (crossTo R X Y h (Finsupp.single σ r) (Finsupp.single τ s)) =
      crossTo R X Y (show p + (q + 1) = n by omega) (bd R X p (Finsupp.single σ r))
          (Finsupp.single τ s) +
        (-1 : R) ^ (p + 1) • crossTo R X Y (show p + 1 + q = n by omega) (Finsupp.single σ r)
          (bd R Y q (Finsupp.single τ s)) := by
  have e1 : bd R (X × Y) n (readProduct R σ τ (n + 1) (Shuffle.cross h id id)) =
      readProduct R σ τ n (Shuffle.boundary n (Shuffle.cross h id id)) := d_readProduct R σ τ _
  have e2 : bd R X p (Finsupp.single σ r) = ∑ m : Fin (p + 2),
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ m σ) ((-1 : R) ^ (m : ℕ) * r) :=
    d_single R σ r
  have e3 : bd R Y q (Finsupp.single τ s) = ∑ m : Fin (q + 2),
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of Y)).δ m τ) ((-1 : R) ^ (m : ℕ) * s) :=
    d_single R τ s
  have e4 (m : ℕ) (c : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋n⦌ →₀ R) :
      (-1 : ℤ) ^ m • c = (-1 : R) ^ m • c := by
    rw [← Int.cast_smul_eq_zsmul R]
    push_cast
    rfl
  rw [crossTo_single, map_smul, e1, Shuffle.boundary_cross, map_add, smul_add, e2, e3, map_sum,
    map_sum, LinearMap.sum_apply, map_smul, map_sum, Finset.smul_sum, map_sum, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [crossTo_single, readProduct_δ_left, map_smul, e4, smul_smul]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [crossTo_single, readProduct_δ_right, map_smul, e4, e4, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- **The Leibniz rule** `∂(a × b) = ∂a × b + (-1)^(p+1) a × ∂b` for a chain `a` of dimension
`p + 1` and a chain `b` of dimension `q + 1`. -/
theorem bd_crossTo (h : p + 1 + (q + 1) = n + 1)
    (a : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌ →₀ R)
    (b : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q + 1⦌ →₀ R) :
    bd R (X × Y) n (crossTo R X Y h a b) =
      crossTo R X Y (show p + (q + 1) = n by omega) (bd R X p a) b +
        (-1 : R) ^ (p + 1) • crossTo R X Y (show p + 1 + q = n by omega) a (bd R Y q b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha', smul_add]
    abel
  | single σ r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' hb hb' =>
      simp only [map_add, hb, hb', smul_add]
      abel
    | single τ s => exact bd_crossTo_single R σ τ r s h

/-- The map of singular chains that a continuous map induces, between the modules of finitely
supported functions on the singular simplices. -/
def push {X' : Type u} [TopologicalSpace X'] (f : C(X, X')) (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of X')) _⦋n⦌ →₀ R) :=
  Finsupp.lmapDomain R R ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌))

/-- **Naturality** of the cross product. -/
theorem push_crossTo {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y'] (h : p + q = n)
    (f : C(X, X')) (g : C(Y, Y')) (a : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ R)
    (b : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌ →₀ R) :
    push R (f.prodMap g) n (crossTo R X Y h a b) = crossTo R X' Y' h (push R f p a) (push R g q b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | single σ r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | single τ s =>
      simp only [push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, crossTo_single]
      rw [Finsupp.mapDomain_smul]
      congr 1
      generalize Shuffle.cross h id id = c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c c' hc hc' => simp only [map_add, Finsupp.mapDomain_add, hc, hc']
      | single t c =>
        rw [readProduct_single, readProduct_single, Finsupp.mapDomain_single]
        rfl

end Published2.SingularHomology

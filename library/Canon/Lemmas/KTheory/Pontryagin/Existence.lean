/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PontryaginExists
import Canon.Lemmas.KTheory.Pontryagin.Basic
import Canon.Lemmas.KTheory.PushForward.Unroll
import Canon.Lemmas.KTheory.Spinors.ComplexAdjoint

/-!
# Pontryagin products in the degree of a representation exist

The tubular neighbourhoods of small radius of the multiplication are isotopic, so the push-forwards
along them agree.  By the Thom isomorphism two classes therefore have exactly one product in the
degree of each representation with the dimension of the group.

## Main results

* `KTheory.ConjugationTwisting.existsUnique_isPontryaginProductIn`: existence and uniqueness.
* `KTheory.ConjugationTwisting.exists_existsUnique_isPontryaginProductIn_adjoint`: every compact
  group of unitary matrices has this product in the degree of its adjoint representation.
-/

noncomputable section

open Set Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

/-- A family of maps that is an open embedding remains one if further coordinates are kept. -/
theorem isOpenEmbedding_family_of_prod {A B K T Y Z : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace T] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : Y ≃ₜ A × K) (e' : Z ≃ₜ B × K) {m : T → A → B} {j : T → Y → Z}
    (h : ∀ t y, e' (j t y) = (m t (e y).1, (e y).2))
    (hm : IsOpenEmbedding fun p : A × T => (m p.2 p.1, p.2)) :
    IsOpenEmbedding fun p : Y × T => (j p.2 p.1, p.2) := by
  let r : Y × T ≃ₜ (A × T) × K :=
    { toFun p := (((e p.1).1, p.2), (e p.1).2)
      invFun p := (e.symm (p.1.1, p.2), p.1.2)
      left_inv p := by simp
      right_inv p := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let r' : (B × T) × K ≃ₜ Z × T :=
    { toFun p := (e'.symm (p.1.1, p.2), p.1.2)
      invFun p := (((e' p.1).1, p.2), (e' p.1).2)
      left_inv p := by simp
      right_inv p := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  convert r'.isOpenEmbedding.comp ((hm.prodMap .id).comp r.isOpenEmbedding) using 2 with p
  exact Prod.ext (e'.eq_symm_apply.2 (h p.2 p.1)) rfl

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

variable {G V W X Y Y' H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
  [MulAction G W] [ContinuousSMul G W] {r : W → ℝ} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (f : EquivariantMap G Y X) (S : SpinorModule G V q) (T : SpinorModule G W r)
  {a : EquivariantMap G Y' X} {j : ℝ → EquivariantMap G Y' ((Y × V) × W)}
  (hab : ∀ δ y, (compFst (V := W) (compFst (V := V) f)).1 ((j δ).1 y) = a.1 y)

/-- Exactly one class has a push-forward as its image under two Thom homomorphisms, if the open
embeddings of small radius are isotopic. -/
theorem existsUnique_pushOpen_eq_thomHom {δ₀ : ℝ} (h₀ : 0 < δ₀)
    (hj : ∀ δ δ', 0 < δ → δ ≤ δ₀ → 0 < δ' → δ' ≤ δ₀ → IsOpenEmbedding fun p : Y' × Icc (0 : ℝ) 1 =>
      ((j ((1 - p.2) * δ + p.2 * δ')).1 p.1, p.2))
    (x : (τ.pullback a).twistedK) : ∃! y : (τ.pullback f).twistedK, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ hδ : IsOpenEmbedding (j δ).1,
        τ.pushOpen a (compFst (V := W) (compFst (V := V) f)) (j δ) (hab δ) hδ x.1 =
          (τ.thomHom (compFst (V := V) f) T (τ.thomHom f S y)).1 := by
  have h₁ (δ : ℝ) (hδ : δ ∈ Ioc 0 δ₀) : IsOpenEmbedding (j δ).1 := by
    have h := HalfPlanes.isOpenEmbedding_of_family (j := fun t : Icc (0 : ℝ) 1 =>
      (j ((1 - t) * δ + t * δ₀)).1) (hj δ δ₀ hδ.1 hδ.2 h₀ le_rfl) 0
    simpa using h
  have h₂ (δ : ℝ) (hδ : δ ∈ Ioc 0 δ₀) :
      τ.pushOpen a (compFst (V := W) (compFst (V := V) f)) (j δ) (hab δ) (h₁ δ hδ) x.1 =
        τ.pushOpen a (compFst (V := W) (compFst (V := V) f)) (j δ₀) (hab δ₀) (h₁ δ₀ ⟨h₀, le_rfl⟩)
          x.1 := by
    have h := τ.pushOpen_eq_of_isotopy a (compFst (V := W) (compFst (V := V) f))
      (fun t : Icc (0 : ℝ) 1 => j ((1 - t) * δ + t * δ₀)) (fun t => hab _)
      (HalfPlanes.isOpenEmbedding_of_family (hj δ δ₀ hδ.1 hδ.2 h₀ le_rfl))
      (hj δ δ₀ hδ.1 hδ.2 h₀ le_rfl) x.2 0 1
    exact (τ.pushOpen_congr _ _ (fun y => by simp) _ _ _ _ _).trans
      (h.trans (τ.pushOpen_congr _ _ (fun y => by simp) _ _ _ _ _))
  let z : (τ.pullback (compFst (V := W) (compFst (V := V) f))).twistedK :=
    ⟨_, τ.pushOpen_mem_twistedK a _ (j δ₀) (hab δ₀) (h₁ δ₀ ⟨h₀, le_rfl⟩) x.2⟩
  obtain ⟨u, hu⟩ := (τ.thomHom_bijective (compFst (V := V) f) T).2 z
  obtain ⟨y, rfl⟩ := (τ.thomHom_bijective f S).2 u
  refine ⟨y, ?_, fun y' hy' => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT h₀] with δ hδ
    exact ⟨h₁ δ hδ, (h₂ δ hδ).trans (congrArg Subtype.val hu).symm⟩
  · obtain ⟨δ, ⟨hδ, h⟩, hδ'⟩ := (hy'.and (Ioc_mem_nhdsGT h₀)).exists
    refine (τ.thomHom_bijective f S).1
      ((τ.thomHom_bijective (compFst (V := V) f) T).1 (Subtype.ext ?_))
    exact h.symm.trans ((h₂ δ hδ').trans (congrArg Subtype.val hu).symm)

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle

-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  (W : Type*) [TopologicalSpace W] [MulAction G W] [CompactSpace G]

/-- The tubes of small radius form isotopies. -/
theorem exists_isOpenEmbedding_repTube : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ δ', 0 < δ → δ ≤ δ₀ → 0 < δ' →
    δ' ≤ δ₀ → IsOpenEmbedding fun p :
      (((Conjugation G × W) × (Conjugation G × W)) × MatrixConj G) × Icc (0 : ℝ) 1 =>
        ((repTube G W ((1 - p.2) * δ + p.2 * δ')).1 p.1, p.2) := by
  obtain ⟨δ₀, h₀, hm⟩ :=
    FurtherNotions.PontryaginProduct.exists_isOpenEmbedding_mulTube (G := G) (d := 0)
  refine ⟨δ₀, h₀, fun δ δ' hδ hδ₀ hδ' hδ₀' => ?_⟩
  have hpi : ∀ t : ℝ, (fun A : MatrixConj G =>
      (1 - t) • lieProjection G A + t • lieProjection G A) = lieProjection G := fun t =>
    funext fun A => by rw [← add_smul, sub_add_cancel, one_smul]
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * δ + t * δ' ∈ Ioc 0 δ₀ := fun t ht =>
    convex_Ioc 0 δ₀ ⟨hδ, hδ₀⟩ ⟨hδ', hδ₀'⟩ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hΦ : Continuous fun x : ℝ × Matrix n n ℂ =>
      (((1 - x.1) * δ + x.1 * δ') / (1 + ‖x.2‖)) • x.2 := by
    have h (x : ℝ × Matrix n n ℂ) : 1 + ‖x.2‖ ≠ 0 := by positivity
    fun_prop (disch := exact h _)
  obtain ⟨hJ, -⟩ := isOpenEmbedding_tubeMap (d := 0) (lieProjection G) (lieProjection G) hΦ
    fun t h => by
      simp only [hpi]
      exact (hm _ (ht t h).1 (ht t h).2).injective
  simp only [hpi] at hJ
  let o : WithTrivialAction G (EuclideanSpace ℝ (Fin 0)) := .mk 0
  let e : ((Conjugation G × W) × (Conjugation G × W)) × MatrixConj G ≃ₜ
      (PairSpace G 0 × MatrixConj G) × (W × W) :=
    { toFun q := ((((q.1.1.1, o), (q.1.2.1, o)), q.2), (q.1.1.2, q.1.2.2))
      invFun p := (((p.1.1.1.1, p.2.1), (p.1.1.2.1, p.2.2)), p.1.2)
      left_inv _ := rfl
      right_inv _ := Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
        (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e' : ((Conjugation G × W) × MatrixConj G) × (AdjointSpace G × W) ≃ₜ
      ((Suspended G (Conjugation G) 0 × MatrixConj G) × ThomSpace G 0) × (W × W) :=
    { toFun q := ((((q.1.1.1, o), q.1.2), (q.2.1, o)), (q.1.1.2, q.2.2))
      invFun p := (((p.1.1.1.1, p.2.1), p.1.1.2), (p.1.2.1, p.2.2))
      left_inv _ := rfl
      right_inv _ := Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl)
        (Prod.ext rfl (Subsingleton.elim _ _))) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isOpenEmbedding_family_of_prod e e'
    (m := fun t : Icc (0 : ℝ) 1 => (mulTube (G := G) (d := 0) ((1 - t) * δ + t * δ')).1)
    (j := fun t : Icc (0 : ℝ) 1 => (repTube G W ((1 - t) * δ + t * δ')).1) (fun _ _ => rfl) hJ

variable {G W} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [ContinuousSMul G W]
  {τ : CompactOperatorBundle G (Conjugation G) H P} [T2Space W] [AddCommGroup W] [Module ℝ W]
  {q : AdjointSpace G × W → ℝ}

/-- **Two classes have exactly one product** in the degree of `W`. -/
theorem existsUnique_isPontryaginProductIn {μ : MultiplicationIso τ} (hμ : μ.IsAssociative)
    (hW : Module.finrank ℝ W = Module.finrank ℝ (AdjointSpace G))
    (S : SpinorModule G (AdjointSpace G × W) q)
    (M : SpinorModule G (MatrixConj G) MatrixConj.form) (a b : TwistedKRep τ W) :
    ∃! y, IsPontryaginProductIn μ S M a b y :=
  have h := exists_isOpenEmbedding_repTube G W
  (existsUnique_congr fun _ => ⟨fun h => h.2.2, fun h => ⟨hμ, hW, h⟩⟩).2
    (τ.existsUnique_pushOpen_eq_thomHom (EquivariantMap.fst :
      EquivariantMap G (Conjugation G × W) (Conjugation G)) M S (j := repTube G W)
      (a := repSource G W) (fun _ _ => rfl) h.choose_spec.1 h.choose_spec.2
      (τ.thomHom (repMul G W) M ((repSquare μ W).exteriorProduct IsHomeomorph.id a b)))

/-- **Every compact group has the product in the degree of its adjoint representation**: the
spinors it takes exist, and with them two classes have exactly one product. -/
theorem exists_existsUnique_isPontryaginProductIn_adjoint {μ : MultiplicationIso τ}
    (hμ : μ.IsAssociative) :
    ∃ (S : SpinorModule G (AdjointSpace G × AdjointSpace G) fun v =>
        MatrixConj.form v.1.out + MatrixConj.form v.2.out)
      (M : SpinorModule G (MatrixConj G) MatrixConj.form),
      ∀ a b : TwistedKRep τ (AdjointSpace G), ∃! y, IsPontryaginProductIn μ S M a b y :=
  let ⟨S⟩ := Spinors.nonempty_spinorModule_adjoint_prod (G := G)
  let ⟨M⟩ := Spinors.nonempty_spinorModule_matrices (G := G)
  ⟨S, M, existsUnique_isPontryaginProductIn hμ rfl S M⟩

end ConjugationTwisting

end KTheory

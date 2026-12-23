import Canon.Bordism.Higher.StructureGroup.Proofs.AssociatedBundle
import Canon.Lemmas.Links2.Proofs.HigherBordism.Structured
import Canon.Lemmas.Topology.EquivariantMap
import Canon.Topology.AssociatedFrameBundle

/-!
# The spaces of bordisms with a structure group

Let `χ : G → O(n)` be a continuous homomorphism and let `P` be a principal `G`-bundle over `X`. The
space `Canon.PBordGroupStructured χ P` of the proofs is made of `n`-dimensional bordisms with, at
each point, a class of points of `(P × O(n)) / G` and bases of the vertical tangent space. It is the
official space `HigherBord.PBordStrGamma F E n n` of bordisms with an `(X, E)`-structure, for the
vector bundle `E` associated to `P` and `χ`: the natural map is a bijection on the bordisms without
parameters, and a weak equivalence at every level.

## Main results

* `Published2.Links.HigherBordism.exists_groupComparison`: the comparison of the two spaces.
* `Published2.Links.HigherBordism.exists_bundle_groupComparison`: the vector bundle exists.
-/

open Set CategoryTheory Opposite Simplicial Bundle Canon Canon.Bordism HigherBord CobordismLow

noncomputable section

namespace Published2.Links.HigherBordism

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The natural map from the official bordisms structured by a vector bundle to those of the proofs
keeps the structure: when the official structure of a tuple `p` takes, at a point `q`, the vectors
`v` to those of the frame `u`, the structure of the proofs at this point is the class of `u` and
`v`. -/
theorem cls_structuredComparison {m : HigherCat.SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K).obj L) :
    let σ : StructuredFamily (tangentialStructure (Canon.OrthonormalFrame n E)) m
      (fun i => (K.unop i).len) L.unop := (((structuredComparison E).app m).app K).app L p
    ∀ (q : σ.family.total) (u : OrthonormalFrameB n E) (v : Fin n → Canon.Bordism.Ambient n),
      IsRepAt p (q.1.1, stdToExt q.1.2) (u, v) →
        (σ.str : TangentialStructure _ σ.family.total).cls q =
          Quotient.mk _ (frameHomeomorph E u, v) := by
  have := isIso_ofTangentialStructure (n := n) (P := OrthonormalFrameB n E)
  let o := ofTangentialStructure n (OrthonormalFrameB n E)
  let x := (((strComparison E).app m).app K).app L p
  let y : StructuredFamily (tangentialStructure (OrthonormalFrameB n E)) m
    (fun i => (K.unop i).len) L.unop := ((inv o).app (⟨m⟩, K)).app L x
  have hy : (o.app (⟨m⟩, K)).app L y = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (IsIso.inv_hom_id o)
      (⟨m⟩, K)) L) x
  have key : ∀ (y : StructuredFamily (tangentialStructure (OrthonormalFrameB n E)) m
      (fun i => (K.unop i).len) L.unop), (o.app (⟨m⟩, K)).app L y = x →
      ∀ (q : y.family.total) (u : OrthonormalFrameB n E) (v : Fin n → Canon.Bordism.Ambient n),
        IsRepAt p (q.1.1, stdToExt q.1.2) (u, v) →
          (y.str : TangentialStructure _ y.family.total).cls q = Quotient.mk _ (u, v) := by
    rintro ⟨F, ψ⟩ h q u v hq
    obtain rfl : F = _ := congrArg Sigma.fst h
    have h' := congrArg TangentField.value (eq_of_heq (Sigma.ext_iff.1 h).2)
    exact (congrFun h' q).trans (classAt_eq_of_isRepAt (p := p)
      ⟨(q.1.1, stdToExt q.1.2), FramedParamFamily.mem_total_of_mem_pull (g := stdIncl _) q.2⟩ hq)
  intro σ q u v h
  exact congrArg (classMap _ (frameHomeomorph_smul E)) (key y hy q u v h)

section Group

variable {G P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace P]
  [MulAction G P] {pr : P → X} (hpr : IsPrincipalBundle G pr)
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The frame space `(P × O(n)) / G` of the proofs, for a principal bundle `P`, is the total space
of the official associated principal bundle. -/
def associatedHomeomorph :
    Manifold.frameAndAssociatedBundle.AssociatedSpace χ ⟨P, pr, hpr⟩ ≃ₜ
      AssociatedFrame (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) P where
  toFun := Quot.lift (fun a => AssociatedFrame.mk (a.1, a.2⁻¹)) (by
    rintro a _ ⟨h, rfl⟩
    refine (Quotient.sound (s := associatedFrameSetoid (X := P)
      (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ)) ?_).symm
    exact ⟨h, rfl, by simp⟩)
  invFun := Quotient.lift (fun a => .mk χ ⟨P, pr, hpr⟩ (a.1, a.2⁻¹)) (by
    rintro a b ⟨h, h₁, h₂⟩
    refine (Quot.sound ⟨h, ?_⟩).symm
    rw [← h₂, h₁]
    simp)
  left_inv := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (Prod.ext rfl (inv_inv a.2))
  right_inv a := by
    induction a using Quotient.inductionOn with | _ a =>
    exact congrArg (Quotient.mk _) (Prod.ext rfl (inv_inv a.2))
  continuous_toFun := continuous_quot_lift _ (continuous_quotient_mk'.comp
    (continuous_fst.prodMk continuous_snd.inv))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_fst.prodMk continuous_snd.inv))

/-- The two actions of the orthogonal group on the associated bundle agree. -/
theorem associatedHomeomorph_smul (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (a : Manifold.frameAndAssociatedBundle.AssociatedSpace χ ⟨P, pr, hpr⟩) :
    associatedHomeomorph hpr χ (g • a) = g • associatedHomeomorph hpr χ a := by
  obtain ⟨a⟩ := a
  refine congrArg (Quotient.mk _) (Prod.ext rfl ?_)
  change (a.2 * g⁻¹)⁻¹ = g * a.2⁻¹
  rw [mul_inv_rev, inv_inv]

include hpr in
/-- The frame space `(P × O(n)) / G` of the proofs is the space of orthonormal frames of the vector
bundle `E` when `E` is associated to the principal bundle `P`: a map `φ` of `P` to the frames of `E`
over the base, equivariant along `χ`, gives the homeomorphism which sends the class of `(p, g)` to
`g • φ p`. -/
theorem exists_homeomorph_associatedFrame {φ : P → OrthonormalFrameB n E} (hφ : Continuous φ)
    (hφpr : ∀ p, (φ p).proj = pr p) (hφχ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p) :
    ∃ e : OrthonormalFrameB n E ≃ₜ AssociatedFrame (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) P,
      (∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u, e (g • u) = g • e u) ∧
        ∀ p, e (φ p) = AssociatedFrame.mk (p, 1) := by
  let f : C(Manifold.frameAndAssociatedBundle.AssociatedSpace χ ⟨P, pr, hpr⟩,
      OrthonormalFrameB n E) :=
    ⟨Quot.lift (fun a => a.2⁻¹ • φ a.1) (by
      rintro a _ ⟨h, rfl⟩
      change a.2⁻¹ • φ a.1 = (χ h * a.2)⁻¹ • φ (h • a.1)
      rw [hφχ, mul_inv_rev, mul_smul, inv_smul_smul]),
      continuous_quot_lift _ (continuous_snd.inv.smul (hφ.comp continuous_fst))⟩
  obtain ⟨Φ, -, hΦ, hΦ'⟩ := IsPrincipalBundle.exists_homeomorph_of_apply_proj_eq
    Manifold.frameAndAssociatedBundle.AssociatedSpace.isPrincipalBundle_proj
    OrthonormalFrameB.isPrincipalBundle_proj OrthonormalFrameB.isPrincipalBundle_proj f
    (ContinuousMap.id (OrthonormalFrameB n E)) (by
      rintro g ⟨a⟩
      change (a.2 * g⁻¹)⁻¹ • φ a.1 = g • a.2⁻¹ • φ a.1
      rw [mul_inv_rev, inv_inv, mul_smul]) (fun _ _ => rfl) (γ := id) (by
      rintro ⟨a⟩
      exact hφpr a.1) (fun _ => rfl)
  refine ⟨Φ.symm.trans (associatedHomeomorph hpr χ), fun g u => ?_, fun p => ?_⟩
  · have h : Φ.symm (g • u) = g • Φ.symm u := Φ.injective (by
      rw [hΦ', Φ.apply_symm_apply, Φ.apply_symm_apply])
    exact (congrArg _ h).trans (associatedHomeomorph_smul hpr χ g _)
  · have h : Φ.symm (φ p) = .mk χ ⟨P, pr, hpr⟩ (p, 1) := Φ.injective (by
      refine (Φ.apply_symm_apply _).trans (Eq.trans ?_ (hΦ _).symm)
      change φ p = (1 : Matrix.orthogonalGroup (Fin n) ℝ)⁻¹ • φ p
      rw [inv_one, one_smul])
    refine (congrArg (associatedHomeomorph hpr χ) h).trans ?_
    exact congrArg (Quotient.mk _) (Prod.ext rfl inv_one)

include hpr in
/-- **Bordisms with a structure group.** Let `P` be a principal `G`-bundle over `X`, let
`χ : G → O(n)` be continuous and let `E` be the vector bundle associated to them, which means that
`P` maps to the orthonormal frames of `E` over `X`, equivariantly along `χ`. Then there is a natural
map from the official space of bordisms with an `(X, E)`-structure to the space of the proofs for
`P` and `χ` which is at every level a bijection on vertices, the bordisms without parameters, and a
weak equivalence. It keeps the structure: where the official one takes the vectors `v` to the frame
of a point `x` of `P`, that of the proofs is the class of `x` and `v`. -/
theorem exists_groupComparison {φ : P → OrthonormalFrameB n E} (hφ : Continuous φ)
    (hφpr : ∀ p, (φ p).proj = pr p) (hφχ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p) :
    ∃ c : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ HigherCat.Bridge.ofGammaSpace
        (PBordGroupStructured (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) P),
      ∀ (m : HigherCat.SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
        (Function.Bijective (((c.app m).app K).app (op ⦋0⦌)) ∧
          HigherCat.IsWeakEquivalence ((c.app m).app K)) ∧
        ∀ (L : SimplexCategoryᵒᵖ)
          (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K).obj L),
          let σ : StructuredFamily (tangentialStructure
              (AssociatedFrame (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) P)) m
              (fun i => (K.unop i).len) L.unop := ((c.app m).app K).app L p
          ∀ (q : σ.family.total) (x : P) (v : Fin n → Canon.Bordism.Ambient n),
            IsRepAt p (q.1.1, stdToExt q.1.2) (φ x, v) →
              (σ.str : TangentialStructure _ σ.family.total).cls q =
                Quotient.mk _ (AssociatedFrame.mk (x, 1), v) := by
  obtain ⟨e, he, h⟩ := exists_homeomorph_associatedFrame hpr χ hφ hφpr hφχ
  have he' : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u,
      (frameHomeomorph E).symm.trans e (g • u) = g • (frameHomeomorph E).symm.trans e u :=
      fun g u => by
    have h' : (frameHomeomorph E).symm (g • u) = g • (frameHomeomorph E).symm u :=
      (frameHomeomorph E).injective (by
        rw [frameHomeomorph_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
    exact (congrArg e h').trans (he g _)
  let i := pBordStructuredIso _ he'
  refine ⟨structuredComparison E ≫ Functor.whiskerLeft HigherCat.Bridge.toCanonGamma
    (Functor.curry.map i.hom), fun m K => ⟨⟨?_, ?_⟩, fun L p q x v hv => ?_⟩⟩
  · exact ((isIso_iff_bijective ((i.app (⟨m⟩, K)).hom.app (op ⦋0⦌))).1 inferInstance).comp
      (structuredComparison_agrees E m K).1
  · exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (((HigherCat.Bridge.isWeakEquivalence_iff _).2 (structuredComparison_agrees E m K).2).comp
        (Canon.IsWeakEquivalence.of_isIso (i.app (⟨m⟩, K)).hom))
  · refine (congrArg (classMap _ he') (cls_structuredComparison p q (φ x) v hv)).trans ?_
    refine congrArg (Quotient.mk _) (Prod.ext ?_ rfl)
    exact (congrArg e ((frameHomeomorph E).symm_apply_apply _)).trans (h x)

end Group

/-- For every principal bundle `P` of a topological group `G` and every continuous homomorphism
`χ : G → O(n)` the vector bundle `E` of `exists_groupComparison` exists. So the space of bordisms of
the proofs for `P` and `χ` is always an official one, up to the natural weak equivalence. -/
theorem exists_bundle_groupComparison {G P : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace P] [MulAction G P] {pr : P → X}
    (hpr : IsPrincipalBundle G pr) (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
      (c : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ HigherCat.Bridge.ofGammaSpace
        (PBordGroupStructured (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) P)),
      ∀ (m : HigherCat.SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
        Function.Bijective (((c.app m).app K).app (op ⦋0⦌)) ∧
          HigherCat.IsWeakEquivalence ((c.app m).app K) := by
  obtain ⟨E, _, _, _, _, _, _, φ, hφ, hφpr, hφχ⟩ :=
    CobordismGeneral.StructureGroup.exists_frameMap hpr χ
  obtain ⟨c, hc⟩ := exists_groupComparison (φ := φ) hpr χ hφ hφpr hφχ
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, c,
    fun m K => (hc m K).1⟩

end Published2.Links.HigherBordism

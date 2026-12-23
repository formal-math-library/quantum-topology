/-
Families of homeomorphisms of the interval can be made to act by evaluation.
-/
import Canon.Lemmas.FurtherNotions.BlobComplex.CylinderHomeos
import Canon.Lemmas.StatementNotions.AInfinityCategory.Families
import Canon.Lemmas.StatementNotions.ChainPairing.Extension

/-!
# Actions of families by evaluation

The homeomorphisms of the cylinder `Y × [0, 1]` that are products on the boundary act on its blob
complex by an evaluation map, if those that fix the boundary do and if single homeomorphisms of the
interval act by maps homotopic to the identity.  Then an action of the families of embeddings of the
interval, in which single homeomorphisms act as their products with `Y`, can be changed by a
homotopy so that the families of homeomorphisms act by evaluation.

## Main results

* `FurtherNotions.BlobComplex.exists_isEvaluationMap`: evaluation maps exist.
* `FurtherNotions.BlobComplex.IsEvaluationMap.extendsHomeoAction`: their restriction to the
  homeomorphisms that fix the boundary.
* `FurtherNotions.BlobComplex.IsEvaluationMap.nonempty_homotopy_trivialAction`: by all of them products
  act trivially, up to homotopy.
* `FurtherNotions.BlobComplex.isEvaluationMap_of_extendsHomeoAction`: the evaluation maps of the source.
* `FurtherNotions.BlobComplex.ActsByEvaluation.nonempty_homotopy_evaluation`,
  `FurtherNotions.BlobComplex.ActsByEvaluation.nonempty_homotopy`: every evaluation map serves, and the
  action is unique up to homotopy.
* `FurtherNotions.BlobComplex.exists_homotopy_pairing_eq`,
  `FurtherNotions.BlobComplex.exists_actsByEvaluation`: the change of the action.
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial
open ChainFactorization PLBlob LocalRelations StatementNotions.SimplicialMonoid
open StatementNotions.ChainPairing FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace FurtherNotions.BlobComplex

open cylinderHomeos

variable {K : Type w} [CommRing K]

section

variable {L L' : SSet.{w}} {X Z : ChainComplex (ModuleCat.{w} K) ℕ} (i : L ⟶ L')
  (g : L'.chainComplex (ModuleCat.of K K) ⊗ X ⟶ Z)

/-- A vertex acts through a map of simplicial sets as its image. -/
theorem unitHom_chainComplexMap (v : L _⦋0⦌) :
    unitHom (simplexChain K v) ▷ X ≫ SSet.chainComplexMap i (ModuleCat.of K K) ▷ X ≫ g =
      unitHom (simplexChain K (i.app (op ⦋0⦌) v)) ▷ X ≫ g := by
  rw [← comp_whiskerRight_assoc, unitHom_comp, chainComplexMap_simplexChain]

/-- A simplex acts through a map of simplicial sets as its image. -/
theorem pairing_chainComplexMap {m q n : ℕ} (h : m + q = n) (σ : L _⦋m⦌) (x : X.X q) :
    pairing (SSet.chainComplexMap i (ModuleCat.of K K) ▷ X ≫ g) h (simplexChain K σ) x =
      pairing g h (simplexChain K (i.app (op ⦋m⦌) σ)) x := by
  rw [← tensorHom_id, pairing_tensorHom, chainComplexMap_simplexChain]
  rfl

end

variable {k : ℕ} {Y : Manifold k} {S : SystemOfFields (k + 1)} {U : LocalRelations S K}
  {C : Set (S.Field (Y.cylinder .unit).boundary)}

section EvaluationMap

variable {e : cylinderHomeoChains K Y ⊗ U.blobComplex C ⟶ U.blobComplex C}
  (he : IsEvaluationMap (Y := Y) U e)
include he

/-- A single homeomorphism acts by an evaluation map. -/
theorem IsEvaluationMap.unitHom_comp {f : (Y.cylinder .unit).Homeo (Y.cylinder .unit)}
    {τ : (cylinderHomeos Y : SSet) _⦋0⦌} (hτ : ∀ t, eval τ t = f) (hC) :
    unitHom (simplexChain K ⟨τ⟩ : (cylinderHomeoChains K Y).X 0) ▷ _ ≫ e =
      (λ_ _).hom ≫ U.push (.homeo f) hC :=
  (Iso.inv_comp_eq _).1 ((U.existsUnique_isPushMap _ hC).unique (he f τ hτ) (U.isPushMap_push _ hC))

/-- An evaluation map restricts to an action of the chains on the homeomorphisms that fix the
boundary. -/
theorem IsEvaluationMap.extendsHomeoAction : ExtendsHomeoAction (X := Y.cylinder .unit) U
    (SSet.chainComplexMap (SSet.uliftFunctor.{w}.map (SSet.Subcomplex.homOfLE homeoSimplices_le))
      (ModuleCat.of K K) ▷ _ ≫ e) := by
  intro f hf
  let σ : (homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 : SSet) _⦋0⦌ := homeoSimplices.mk
    (fun _ => f) f.isPL.isPLFamily (fun _ => EquivLike.bijective f) fun _ => hf
  have h := unitHom_chainComplexMap (SSet.uliftFunctor.{w}.map
    (SSet.Subcomplex.homOfLE (homeoSimplices_le (Y := Y)))) e ⟨σ⟩
  exact (congrArg (fun g => (λ_ _).inv ≫ g) h) ▸ he f ⟨σ.1, homeoSimplices_le _ σ.2⟩ fun t => rfl

end EvaluationMap

/-- **Existence of evaluation maps**: the chains on the homeomorphisms of the cylinder that are
products on the boundary act, if those on the homeomorphisms that fix the boundary do and the
products of `Y` with homeomorphisms of the interval act by maps homotopic to the identity. -/
theorem exists_isEvaluationMap
    (hU : ∃ e, ExtendsHomeoAction (X := Y.cylinder .unit) U (C := C) e)
    (h : ∀ f : OneBall.unit ⟶ OneBall.unit, ∃ hf, Nonempty (Homotopy
      (U.push (.homeo (Y.cylinderHomeo f)) hf : U.blobComplex C ⟶ U.blobComplex C) (𝟙 _))) :
    ∃ e, IsEvaluationMap (Y := Y) U (C := C) e := by
  obtain ⟨e, he⟩ := hU
  obtain ⟨r, hr⟩ := exists_retraction Y
  choose f hf using fun τ : (SSet.uliftFunctor.{w}.obj (cylinderHomeos Y : SSet)) _⦋0⦌ =>
    hr τ.down default
  choose hC H using h
  let g (τ : (SSet.uliftFunctor.{w}.obj (cylinderHomeos Y : SSet)) _⦋0⦌) :=
    homeoGroup.vertexEquiv (Y.cylinder .unit) (r.app (op ⦋0⦌) τ.down)
  let e₀ := SSet.chainComplexMap (SSet.uliftFunctor.{w}.map r) (ModuleCat.of K K) ▷ _ ≫ e
  have hg τ : BlobAction.restrictLeft e₀ (simplexChain K τ) = U.homeoAction C (g τ) := by
    refine (restrictLeft_eq_iff _ _ _).2 (Eq.trans ?_ (extendsHomeoAction_iff.1 he (g τ)))
    refine (unitHom_chainComplexMap _ e τ).trans ?_
    exact congrArg (fun σ => unitHom (simplexChain K (K := SSet.uliftFunctor.{w}.obj
      (homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1)) (n := 0) ⟨σ⟩) ▷ _ ≫ e)
        ((homeoGroup.vertexEquiv (Y.cylinder .unit)).symm_apply_apply _).symm
  obtain ⟨e', -, he'⟩ := BlobAction.exists_homotopy_restrictLeft_eq e₀
    (fun τ => (U.homeoAction C (g τ) : U.blobComplex C ⟶ U.blobComplex C) ≫
      U.push (.homeo (Y.cylinderHomeo (f τ))) (hC (f τ)))
    fun τ => ⟨(((H (f τ)).some.compLeft _).trans (Homotopy.ofEq (Category.comp_id _))).trans
      (Homotopy.ofEq (hg τ).symm)⟩
  refine ⟨e', fun Φ τ hΦ => ?_⟩
  have hτ : ⇑Φ = Y.cylinderHomeo (f ⟨τ⟩) ∘ (g ⟨τ⟩).1 :=
    (hΦ default).symm.trans (funext (hf ⟨τ⟩))
  rw [(restrictLeft_eq_iff _ _ _).1 (he' ⟨τ⟩), Iso.inv_hom_id_assoc]
  have hCg x (hx : S.bd x ∈ C) : ∃ w, S.Splits (.homeo (g ⟨τ⟩).1) w x ∧ S.bd w ∈ C :=
    ⟨S.map (g ⟨τ⟩).1 x, S.restricts_map _ x, S.bd_map (g ⟨τ⟩).1 x ▸
      (fixingSubgroup_le_stabilizer C (g ⟨τ⟩).2).subset (Set.smul_mem_smul_set hx)⟩
  have hCΦ x (hx : S.bd x ∈ C) : ∃ w, S.Splits (.homeo Φ) w x ∧ S.bd w ∈ C :=
    let ⟨w, hw, hwC⟩ := hCg x hx
    let ⟨z, hz, hzC⟩ := hC (f ⟨τ⟩) w hwC
    ⟨z, (hτ ▸ S.restricts_comp hz hw : S.Restricts Φ z x), hzC⟩
  exact push_comp_push (U := U) (C := C) (C' := C) (C'' := C) (h := .homeo (g ⟨τ⟩).1)
    (h' := .homeo (Y.cylinderHomeo (f ⟨τ⟩))) (h'' := .homeo Φ) hτ hCg (hC (f ⟨τ⟩)) hCΦ ▸
      U.isPushMap_push _ hCΦ

/-- The families of homeomorphisms of the interval, among the families of embeddings. -/
def homeosToEmbeddings : simplices.{0, w}.obj (embeddings {0, 1}) ⟶
    simplices.obj (embeddings ∅) where
  app _ := TypeCat.ofHom fun σ => ⟨σ.down.1, σ.down.2.1, σ.down.2.2.1, fun _ _ h => h.elim⟩

variable (Y) in
/-- The products of `Y` with the families of homeomorphisms of the interval. -/
def homeosToProducts : simplices.{0, w}.obj (embeddings {0, 1}) ⟶
    SSet.uliftFunctor.{w}.obj (cylinderHomeos Y) where
  app _ := TypeCat.ofHom fun σ => ⟨product σ.down⟩

/-- A product of `Y` with a family of homeomorphisms of the interval comes from this family. -/
theorem exists_eq_of_isProductFamily {m : ℕ} {σ : (embeddings ∅) _⦋m⦌}
    {τ : (cylinderHomeos Y : SSet) _⦋m⦌} (h : IsProductFamily σ τ) :
    ∃ p : (simplices.{0, w}.obj (embeddings {0, 1})) _⦋m⦌,
      homeosToEmbeddings.app _ p = ⟨σ⟩ ∧ (homeosToProducts Y).app _ p = ⟨τ⟩ := by
  obtain ⟨σ', hσ⟩ := exists_eq_of_surjective fun t => (h t).1
  exact ⟨⟨σ'⟩, ULift.ext _ _ (Subtype.ext hσ), ULift.ext _ _ (IsProductFamily.unique
    (fun t => ⟨(h t).1, fun q => ⟨rfl, congrFun₂ hσ t _⟩⟩) h)⟩

/-- By every evaluation map the products of `Y` with families of homeomorphisms of the interval act
trivially, up to homotopy. -/
theorem IsEvaluationMap.nonempty_homotopy_trivialAction
    {e : cylinderHomeoChains K Y ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (he : IsEvaluationMap (Y := Y) U e) :
    Nonempty (Homotopy (SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e)
      (trivialAction _ _)) := by
  have h := homotopyOfVertex (embeddingsContraction {0, 1}) (𝟙 _)
    (SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e) (g := 𝟙 _) (by
      refine (unitHom_chainComplexMap _ _ _).trans ((he.unitHom_comp (f := .refl _) (τ := product 1)
        (fun t => funext fun q => Subtype.ext (Fin.cons_self_tail _))
          fun x hx => ⟨x, S.restricts_id x, hx⟩).trans ?_)
      rw [push_eq_id rfl])
  exact ⟨(Homotopy.ofEq (by simp)).trans (h.trans (Homotopy.ofEq (by simp; rfl)))⟩

/-- If `Y` has no boundary, then an action of the chains on the homeomorphisms of the cylinder that
fix the boundary, as in the source, is an evaluation map. -/
theorem isEvaluationMap_of_extendsHomeoAction [IsEmpty Y.bdry]
    {e : homeoChains K (Y.cylinder .unit) (Y.cylinder .unit) 1 ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (he : ExtendsHomeoAction (X := Y.cylinder .unit) U e) : IsEvaluationMap (Y := Y) U
      (SSet.chainComplexMap (SSet.uliftFunctor.{w}.map (SSet.Subcomplex.homOfLE
        (homeoSimplices_eq (Y := Y)).ge)) (ModuleCat.of K K) ▷ _ ≫ e) := by
  intro f τ hτ
  have hf x : f (Manifold.incl _ x) = Manifold.incl _ x := by
    obtain ⟨g, hg⟩ := exists_eval_incl τ default
    rw [hτ] at hg
    exact (hg x).trans (cylinderHomeo_incl g x)
  have h := unitHom_chainComplexMap (SSet.uliftFunctor.{w}.map (SSet.Subcomplex.homOfLE
    (homeoSimplices_eq (Y := Y)).ge)) e ⟨τ⟩
  have hσ : τ = ⟨(homeoSimplices.mk (φ := 1) (fun _ => f) f.isPL.isPLFamily
      (fun _ => EquivLike.bijective f) fun _ => hf :
        (homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 : SSet) _⦋0⦌).1,
      homeoSimplices_le _ (Subtype.property _)⟩ :=
    cylinderHomeos.ext (funext fun t => (hτ t).trans rfl)
  subst hσ
  exact (congrArg (fun g => (λ_ _).inv ≫ g) h) ▸ he f hf

/-- The chain action of the families of homeomorphisms of the interval that act by evaluation. -/
theorem ActsByEvaluation.exists_eq {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : ActsByEvaluation U a) : ∃ e, IsEvaluationMap (Y := Y) U e ∧
      SSet.chainComplexMap homeosToEmbeddings (ModuleCat.of K K) ▷ _ ≫ a =
        SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e := by
  obtain ⟨e, he, h⟩ := ha
  refine ⟨e, he, pairing_ext fun {p q n} hn x b => ?_⟩
  subst hn
  refine LinearMap.congr_fun (chain_ext K
    (f := (pairing (SSet.chainComplexMap homeosToEmbeddings (ModuleCat.of K K) ▷ _ ≫ a) rfl).flip b)
    (g := (pairing (SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e)
      rfl).flip b) fun σ => ?_) x
  refine (pairing_chainComplexMap homeosToEmbeddings a rfl σ b).trans
    ((h _ (product σ.down) (fun t => ⟨?_, fun q => ⟨rfl, rfl⟩⟩) b).trans
      (pairing_chainComplexMap (homeosToProducts Y) e rfl σ b).symm)
  obtain ⟨f, hf⟩ := exists_hom σ.down t
  show Function.Surjective (σ.down.1 t)
  rw [← hf]
  exact EquivLike.surjective f.1

/-- **Every evaluation map serves.**  If the families of homeomorphisms of the interval act by
evaluation, then for every evaluation map `e` they act, up to homotopy, as `e` lets their products
with `Y` act. -/
theorem ActsByEvaluation.nonempty_homotopy_evaluation
    {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C} (ha : ActsByEvaluation U a)
    {e : cylinderHomeoChains K Y ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (he : IsEvaluationMap (Y := Y) U e) :
    Nonempty (Homotopy (SSet.chainComplexMap homeosToEmbeddings (ModuleCat.of K K) ▷ _ ≫ a)
      (SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e)) := by
  obtain ⟨e', he', h⟩ := ha.exists_eq
  obtain ⟨h₁⟩ := he'.nonempty_homotopy_trivialAction
  obtain ⟨h₂⟩ := he.nonempty_homotopy_trivialAction
  exact ⟨(Homotopy.ofEq h).trans (h₁.trans h₂.symm)⟩

/-- **Uniqueness.**  Any two actions of the families of embeddings of the interval by which the
families of homeomorphisms act by evaluation are homotopic, also on the embeddings that are not
onto. -/
theorem ActsByEvaluation.nonempty_homotopy
    {a a' : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C} (ha : ActsByEvaluation U a)
    (ha' : ActsByEvaluation U a') : Nonempty (Homotopy a a') := by
  have key {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
      (ha : ActsByEvaluation U a) : vertexChain K 1 ▷ U.blobComplex C ≫ a = (λ_ _).hom := by
    obtain ⟨e, he, h⟩ := ha.exists_eq
    have h₁ := unitHom_chainComplexMap homeosToEmbeddings a
      (⟨1⟩ : (simplices.{0, w}.obj (embeddings {0, 1})) _⦋0⦌)
    have h₂ := unitHom_chainComplexMap (homeosToProducts Y) e
      (⟨1⟩ : (simplices.{0, w}.obj (embeddings {0, 1})) _⦋0⦌)
    have h₃ := he.unitHom_comp (f := .refl _) (τ := product 1)
      (fun t => funext fun q => Subtype.ext (Fin.cons_self_tail _))
      fun x hx => ⟨x, S.restricts_id x, hx⟩
    rw [push_eq_id rfl, Category.comp_id] at h₃
    exact (h₁.symm.trans ((congrArg (_ ≫ ·) h).trans h₂)).trans h₃
  have h₁ := homotopyOfVertex (embeddingsContraction ∅) (𝟙 _) a (g := 𝟙 _)
    ((key ha).trans (Category.comp_id _).symm)
  have h₂ := homotopyOfVertex (embeddingsContraction ∅) (𝟙 _) a' (g := 𝟙 _)
    ((key ha').trans (Category.comp_id _).symm)
  exact ⟨(Homotopy.ofEq (by simp; exact (Category.id_comp a).symm)).trans
    (h₁.trans (h₂.symm.trans (Homotopy.ofEq (by simp; exact Category.id_comp a'))))⟩

/-- Let the families of embeddings of the unit interval act on the blob complex of a cylinder so
that single homeomorphisms act as their products with `Y`.  For every evaluation map `e` the action
can be changed by a homotopy, without changing it on single embeddings, so that each family of
homeomorphisms acts as `e` lets its product with `Y` act. -/
theorem exists_homotopy_pairing_eq
    {e : cylinderHomeoChains K Y ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (he : IsEvaluationMap (Y := Y) U e)
    {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : vertexChain K 1 ▷ U.blobComplex C ≫ a = (λ_ _).hom)
    (h : ∀ (f : OneBall.unit ⟶ OneBall.unit) (φ : (embeddings ∅) _⦋0⦌), (∀ t x, φ.1 t x = f.1 x) →
      ∃ hf, vertexChain K φ ▷ _ ≫ a = (λ_ _).hom ≫ U.push (.homeo (Y.cylinderHomeo f)) hf) :
    ∃ a', Nonempty (Homotopy a' a) ∧
      (∀ φ, vertexChain K φ ▷ _ ≫ a' = vertexChain K φ ▷ _ ≫ a) ∧
        ∀ {m q : ℕ} σ τ (_ : IsProductFamily (m := m) σ τ) (b : (U.blobComplex C).X q),
          pairing a' rfl (simplexChain K ⟨σ⟩) b = pairing e rfl (simplexChain K ⟨τ⟩) b := by
  have h1 := homotopyOfVertex (embeddingsContraction ∅) homeosToEmbeddings a (g := 𝟙 _)
    (ha.trans (Category.comp_id _).symm)
  obtain ⟨h2⟩ := he.nonempty_homotopy_trivialAction
  obtain ⟨a', ha', h3, h4⟩ := exists_homotopy_chainComplexMap_eq (i := homeosToEmbeddings.{w})
    (fun n σ σ' h => ULift.ext _ _ (Subtype.ext congr(($h).down.1))) a
    (h2.trans ((Homotopy.ofEq (by simp; rfl)).trans h1.symm))
  refine ⟨a', ha', fun φ => ?_, fun {m q} σ τ hστ b => ?_⟩
  · by_cases hφ : (⟨φ⟩ : (simplices.{0, w}.obj (embeddings ∅)) _⦋0⦌) ∈
      range (homeosToEmbeddings.{w}.app (op ⦋0⦌))
    · obtain ⟨p, hp⟩ := hφ
      obtain rfl : (homeosToEmbeddings.{w}.app (op ⦋0⦌) p).down = φ := congrArg ULift.down hp
      obtain ⟨f, hf⟩ := exists_hom p.down default
      have hf (t) : ⇑f.1 = p.down.1 t := Subsingleton.elim default t ▸ hf
      obtain ⟨h', h⟩ := h f (homeosToEmbeddings.app (op ⦋0⦌) p).down fun t x =>
        (congrFun (hf t) x).symm
      refine Eq.trans ?_ ((he.unitHom_comp (f := Y.cylinderHomeo f) (τ := product p.down)
        (fun t => funext fun q => Manifold.cylinder_ext (congrFun (hf t) _).symm rfl) h').trans
          h.symm)
      exact (unitHom_chainComplexMap homeosToEmbeddings a' p).symm.trans
        ((congrArg (_ ≫ ·) h3).trans (unitHom_chainComplexMap (homeosToProducts Y) e p))
    · exact h4 _ hφ
  · obtain ⟨p, hp, hp'⟩ := exists_eq_of_isProductFamily.{w} hστ
    have h5 := pairing_chainComplexMap homeosToEmbeddings a' (q := q) rfl p b
    have h6 := pairing_chainComplexMap (homeosToProducts Y) e (q := q) rfl p b
    rw [hp] at h5
    rw [hp'] at h6
    exact h5.symm.trans ((congrArg (fun g => pairing g rfl (simplexChain K p) b) h3).trans h6)

/-- If the chains on the homeomorphisms that fix the boundary act, then the action of the families
of embeddings can be changed by a homotopy, without changing it on single embeddings, so that the
families of homeomorphisms act by evaluation. -/
theorem exists_actsByEvaluation
    (hU : ∃ e, ExtendsHomeoAction (X := Y.cylinder .unit) U (C := C) e)
    {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : vertexChain K 1 ▷ U.blobComplex C ≫ a = (λ_ _).hom)
    (h : ∀ (f : OneBall.unit ⟶ OneBall.unit) (φ : (embeddings ∅) _⦋0⦌), (∀ t x, φ.1 t x = f.1 x) →
      ∃ hf, vertexChain K φ ▷ _ ≫ a = (λ_ _).hom ≫ U.push (.homeo (Y.cylinderHomeo f)) hf) :
    ∃ a', Nonempty (Homotopy a' a) ∧
      (∀ φ, vertexChain K φ ▷ _ ≫ a' = vertexChain K φ ▷ _ ≫ a) ∧ ActsByEvaluation U a' := by
  obtain ⟨e, he⟩ := exists_isEvaluationMap hU fun f =>
    (h f ⟨fun _ x => f.1 x, f.1.isPL.isPLFamily, fun _ =>
      f.2.strictMono_of_injective (EquivLike.injective f.1), fun _ _ h => h.elim⟩
        fun _ _ => rfl).imp fun _ => nonempty_homotopy_of_vertex ha
  obtain ⟨a', h₁, h₂, h₃⟩ := exists_homotopy_pairing_eq he ha h
  exact ⟨a', h₁, h₂, e, he, h₃⟩

end FurtherNotions.BlobComplex

end

/-
The values of a cocone at morphisms of half planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Elementary
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.HalfPlaneMorphisms
import Canon.Published2.EmbeddingCategory.Value

/-!
# Values at morphisms of half planes

A cocone on the diagram of disc embeddings of a balanced category `A` gives for every embedding of
discs in the half plane a functor of the objects that label the discs.  The proofs extend this to
the morphisms from `m` to `n` half planes, which give functors from `m`-tuples to `n`-tuples
(`FactorizationHomology.Bridge.HalfPlane.Val`).  This is the official extension of the operations of
an algebra over an operad to its category of operators, for the operad of the embeddings of discs
that preserve the orientation.

## Main definitions and results

* `Published2.Links.HalfPlane.operations`: the operations of a cocone.
* `Published2.Links.HalfPlane.val_eq_value`: the extensions agree.
-/

universe w v u vE uE

open CategoryTheory FactorizationHomology.Bridge.HalfPlane InfinityCat
open Published2.Links.EmbeddingSpace

noncomputable section

namespace Published2.Links.HalfPlane

/-- A commutative square of spaces gives one of fundamental groupoids. -/
theorem map_comp_map {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {f : C(X, Y)} {g : C(Y, W)} {f' : C(X, Z)}
    {g' : C(Z, W)} (h : ∀ x, g (f x) = g' (f' x)) :
    FundamentalGroupoid.map f ⋙ FundamentalGroupoid.map g =
      FundamentalGroupoid.map f' ⋙ FundamentalGroupoid.map g' := by
  rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp,
    show g.comp f = g'.comp f' from ContinuousMap.ext h]

section

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {D : Type*} [Category* D]

/-- Functors on the fundamental groupoid of a disjoint union that agree on all the spaces are
equal. -/
theorem functor_sigma_ext {G G' : FundamentalGroupoid (Σ i, X i) ⥤ D}
    (h : ∀ i, FundamentalGroupoid.map ⟨Sigma.mk i, continuous_sigmaMk⟩ ⋙ G =
      FundamentalGroupoid.map ⟨Sigma.mk i, continuous_sigmaMk⟩ ⋙ G') : G = G' := by
  have key {x y : Σ i, FundamentalGroupoid (X i)} (f : x ⟶ y) :
      HEq (G.map (FundamentalGroupoid.ofSigma.map f))
        (G'.map (FundamentalGroupoid.ofSigma.map f)) := by
    obtain ⟨f⟩ := f
    exact Functor.hcongr_hom (h _) f
  refine Functor.hext (fun x => Functor.congr_obj (h x.as.1) ⟨x.as.2⟩) fun x y f => ?_
  obtain ⟨f, rfl⟩ := (FundamentalGroupoid.ofSigma (X := X)).map_surjective
    (X := (⟨x.as.1, ⟨x.as.2⟩⟩ : Σ i, FundamentalGroupoid (X i)))
    (Y := (⟨y.as.1, ⟨y.as.2⟩⟩ : Σ i, FundamentalGroupoid (X i))) f
  exact key f

end

section

variable {A : Type*} [Category* A] {E : Type*} [Category* E]

/-- The functors into tuples with given components, for every object of `C`. -/
def tuple {C B : Type*} [Category* C] [Category* B] {n : ℕ} (c : Fin n → C ⥤ B ⥤ E) :
    C ⥤ B ⥤ (Fin n → E) where
  obj e := Functor.pi' fun j => (c j).obj e
  map γ := NatTrans.pi' fun j => (c j).map γ
  map_id e := by
    ext X j
    exact NatTrans.congr_app ((c j).map_id e) X
  map_comp γ δ := by
    ext X j
    exact NatTrans.congr_app ((c j).map_comp γ δ) X

theorem map_sigmaMk_value (F : ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
      FundamentalGroupoid (EmbeddingSpace S discOrientation discOrientation) ⥤ (S → A) ⥤ E)
    {m n : FinPtd.{0}} (α : m ⟶ n) :
    FundamentalGroupoid.map ⟨Sigma.mk α, continuous_sigmaMk⟩ ⋙ EmbeddingCategory.value F m n =
      tuple fun j => FundamentalGroupoid.map ⟨fun e => e j, continuous_apply j⟩ ⋙
        F {i : Fin m.card // α i = some j} ⋙
          (Functor.whiskeringLeft _ _ E).obj (Pi.comap (fun _ : Fin m.card => A) Subtype.val) :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq
    (FundamentalGroupoid.toSigma_comp_desc_map (X := fun α : m ⟶ n => ∀ j : Fin n.card,
      EmbeddingSpace {i : Fin m.card // α i = some j} discOrientation discOrientation)
        (i := α) _ f)

end

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [Canon.BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : Canon.DiscCocone k A E orientation)

/-- The operations of a cocone: the values at embeddings of discs, numbered by a finite set. -/
def operations (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S] :
    FundamentalGroupoid (EmbeddingSpace S discOrientation discOrientation) ⥤ (S → A) ⥤ E :=
  FundamentalGroupoid.map ⟨(halfPlaneHomeomorph S).symm, (halfPlaneHomeomorph S).symm.continuous⟩ ⋙
    value σ S

theorem map_halfPlaneHomeomorph_operations (S : Type) [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] :
    FundamentalGroupoid.map ⟨halfPlaneHomeomorph S, (halfPlaneHomeomorph S).continuous⟩ ⋙
      operations σ S = value σ S := by
  have h : (⟨(halfPlaneHomeomorph S).symm, (halfPlaneHomeomorph S).symm.continuous⟩ : C(_, _)).comp
      ⟨halfPlaneHomeomorph S, (halfPlaneHomeomorph S).continuous⟩ = .id (Emb S) :=
    ContinuousMap.ext (halfPlaneHomeomorph S).symm_apply_apply
  rw [operations, ← Functor.assoc, ← FundamentalGroupoid.map_comp, h, FundamentalGroupoid.map_id,
    Functor.id_comp]

variable {m n : ℕ} (p : Fin m → Option (Fin n))

theorem map_sigmaMk_val :
    FundamentalGroupoid.map ⟨Sigma.mk p, continuous_sigmaMk⟩ ⋙ Val σ m n =
      tuple (fibreValue σ p) :=
  Functor.hext (fun _ => rfl) fun F G f => heq_of_eq <| by
    obtain ⟨P⟩ := f
    exact Val_map_mk σ P

/-- The discs in the half planes of the target, as embeddings of discs in a disc. -/
def fibreMap : C(∀ j, Emb (Fibre p j),
    ∀ j, EmbeddingSpace (Fibre p j) discOrientation discOrientation) :=
  ⟨fun F j => halfPlaneHomeomorph (Fibre p j) (F j), continuous_pi fun j =>
    (halfPlaneHomeomorph _).continuous.comp (continuous_apply j)⟩

theorem map_fibreMap_component (j : Fin n) :
    FundamentalGroupoid.map (fibreMap p) ⋙ FundamentalGroupoid.map ⟨fun e => e j,
      continuous_apply j⟩ ⋙ operations σ (Fibre p j) ⋙
        (Functor.whiskeringLeft _ _ E).obj (Pi.comap (fun _ : Fin m => A) Subtype.val) =
      fibreValue σ p j := by
  have h : FundamentalGroupoid.map (fibreMap p) ⋙ FundamentalGroupoid.map ⟨fun e => e j,
      continuous_apply j⟩ = FundamentalGroupoid.map ⟨fun F => F j, continuous_apply j⟩ ⋙
        FundamentalGroupoid.map ⟨halfPlaneHomeomorph (Fibre p j),
          (halfPlaneHomeomorph _).continuous⟩ :=
    map_comp_map fun _ => rfl
  rw [← Functor.assoc, h, Functor.assoc, ← Functor.assoc _ (operations σ (Fibre p j)),
    map_halfPlaneHomeomorph_operations]
  rfl

/-- The inclusion of the morphisms over a map of pointed sets. -/
def inclusion : C(∀ j, EmbeddingSpace (Fibre p j) discOrientation discOrientation,
    Σ p : FinPtd.of.{0} m ⟶ FinPtd.of.{0} n, ∀ j : Fin n,
      EmbeddingSpace {i : Fin m // p i = some j} discOrientation discOrientation) where
  toFun F := ⟨p, F⟩
  continuous_toFun := continuous_sigmaMk (σ := fun p : Fin m → Option (Fin n) =>
    ∀ j : Fin n, EmbeddingSpace (Fibre p j) discOrientation discOrientation)

/-- **Values at morphisms of half planes.**  Let a cocone on the diagram of disc embeddings of a
balanced category `A` have the values `E`.  Then the functors from `m`-tuples to `n`-tuples that the
proofs assign to the morphisms from `m` to `n` half planes, and the isomorphisms that they assign to
paths of morphisms, are those of the official extension of the operations of the cocone, once the
half planes are seen as discs. -/
theorem val_eq_value (m n : ℕ) :
    Val σ m n =
      FundamentalGroupoid.map ⟨homeomorph m n, (homeomorph m n).continuous⟩ ⋙
        EmbeddingCategory.value (operations σ) (FinPtd.of.{0} m) (FinPtd.of n) :=
  functor_sigma_ext fun p => by
    have h : FundamentalGroupoid.map ⟨Sigma.mk p, continuous_sigmaMk⟩ ⋙
        FundamentalGroupoid.map ⟨homeomorph m n, (homeomorph m n).continuous⟩ =
          FundamentalGroupoid.map (fibreMap p) ⋙ FundamentalGroupoid.map (inclusion p) :=
      map_comp_map fun _ => rfl
    refine (map_sigmaMk_val σ p).trans (Eq.symm ?_)
    refine (congrArg (· ⋙ EmbeddingCategory.value (operations σ) (FinPtd.of.{0} m)
      (FinPtd.of n)) h).trans ?_
    refine (congrArg (FundamentalGroupoid.map (fibreMap p) ⋙ ·)
      (map_sigmaMk_value (operations σ) (m := FinPtd.of m) (n := FinPtd.of n) p)).trans ?_
    exact congrArg tuple (funext fun j => map_fibreMap_component σ p j)

end Published2.Links.HalfPlane

end

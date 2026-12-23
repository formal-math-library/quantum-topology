/-
The homology of the complex of a sequence under a functor to modules.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.SlotColumns
import Canon.Lemmas.Homology.SequenceComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The homology of the complex of a sequence

An additive functor to modules turns the complex of a sequence `X 0 ⟶ X 1 ⟶ ⋯` into a complex of
modules, whose homology is found from the images of two neighbouring maps.

## Main results

* `FurtherTheory.ColouredCircle.nonempty_homology_linearEquiv`: a criterion for the homology of a
  short complex of modules.
* `FurtherTheory.ColouredCircle.nonempty_homology_sequenceComplex`: the homology in the degree
  `-(k + 1)`.
* `FurtherTheory.ColouredCircle.nonempty_homology_sequenceComplex_zero`: the homology in the degree
  `0`.
-/

open CategoryTheory Limits BarNatan

namespace FurtherTheory.ColouredCircle

universe v u

/-- **Homology by a test map**: if a linear map on the middle module is onto on the kernel and
vanishes in the kernel exactly on the image, it identifies the homology. -/
theorem nonempty_homology_linearEquiv {R : Type u} [CommRing R]
    (S : ShortComplex (ModuleCat.{v} R)) {M : Type*} [AddCommGroup M] [Module R M]
    (π : S.X₂ →ₗ[R] M) (hs : ∀ m, ∃ x, S.g x = 0 ∧ π x = m)
    (hk : ∀ x, S.g x = 0 → π x = 0 → ∃ y, S.f y = x) (hf : ∀ y, π (S.f y) = 0) :
    Nonempty (S.homology ≃ₗ[R] M) := by
  let π' : LinearMap.ker S.g.hom →ₗ[R] M := π ∘ₗ (LinearMap.ker S.g.hom).subtype
  have hsurj : Function.Surjective π' := fun m => by
    obtain ⟨x, hx, rfl⟩ := hs m
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : LinearMap.range S.moduleCatToCycles = LinearMap.ker π' := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨y, hy⟩
      have : S.f y = x := congrArg Subtype.val hy
      subst this
      exact hf y
    · intro h
      obtain ⟨y, hy⟩ := hk x hx h
      exact ⟨y, Subtype.ext hy⟩
  exact ⟨S.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hker) ≪≫ₗ π'.quotKerEquivOfSurjective hsurj⟩

section Sequence

attribute [local instance] Mat_.sequenceIndexFintype

variable {V : Type (v + 1)} [Category.{v} V] [Preadditive V] (X : ℕ → V) (δ : ∀ k, X k ⟶ X (k + 1))

/-- The one position in the degree `-k`. -/
def positionEquiv (k : ℕ) {p : ℤ} (h : (k : ℤ) = -p) :
    ((Mat_.embedding V).obj (X k)).ι ≃ (Mat_.sequenceObj X p).ι where
  toFun _ := (⟨k, h⟩ : Mat_.SequenceIndex p)
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim (α := Mat_.SequenceIndex p) _ _

/-- The formal sum in the degree `-k` has the one summand `X k`. -/
noncomputable def embeddingIso (k : ℕ) {p : ℤ} (h : (k : ℤ) = -p) :
    (Mat_.embedding V).obj (X k) ≅ Mat_.sequenceObj X p :=
  matIsoOfEquiv (positionEquiv X k h) fun _ => Iso.refl (X k)

/-- The differential between these summands. -/
theorem embeddingIso_comp_d (k : ℕ) {p q : ℤ} (h : (k : ℤ) = -p) (h' : ((k + 1 : ℕ) : ℤ) = -q) :
    (embeddingIso X k h).hom ≫ Mat_.sequenceD X δ p q =
      (Mat_.embedding V).map (δ k) ≫ (embeddingIso X (k + 1) h').hom := by
  funext a b
  obtain ⟨b, rfl⟩ := (positionEquiv X (k + 1) h').surjective b
  refine (matIsoOfEquiv_hom_comp_apply _ _ _ _ _).trans (Eq.trans ?_
    (comp_matIsoOfEquiv_hom_apply (positionEquiv X (k + 1) h') (fun _ => Iso.refl (X (k + 1)))
      ((Mat_.embedding V).map (δ k)) a b).symm)
  exact (Category.id_comp _).trans ((Mat_.sequenceD_apply X δ ⟨k, h⟩ h').trans
    (Category.comp_id _).symm)

/-- A functor carries the complex of a sequence to that of an isomorphic sequence. -/
theorem nonempty_map_sequenceComplex_iso {W : Type*} [Category.{v} W] [Preadditive W] (F : V ⥤ W)
    [F.Additive] [F.mapMat_.PreservesZeroMorphisms] (hδ : ∀ k, δ k ≫ δ (k + 1) = 0) (Y : ℕ → W)
    (ε : ∀ k, Y k ⟶ Y (k + 1)) (hε : ∀ k, ε k ≫ ε (k + 1) = 0) (u : ∀ k, F.obj (X k) ≅ Y k)
    (h : ∀ k, F.map (δ k) ≫ (u (k + 1)).hom = (u k).hom ≫ ε k) :
    Nonempty ((F.mapMat_.mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (Mat_.sequenceComplex X δ hδ) ≅ Mat_.sequenceComplex Y ε hε) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun p => matIsoOfEquiv
    (M := F.mapMat_.obj (Mat_.sequenceObj X p)) (N := Mat_.sequenceObj Y p)
    (Equiv.refl (Mat_.SequenceIndex p)) fun k => u k.1) fun p q hpq => ?_⟩
  funext a b
  refine (matIsoOfEquiv_hom_comp_apply _ _ _ _ _).trans (Eq.trans ?_
    (comp_matIsoOfEquiv_hom_apply (M := F.mapMat_.obj (Mat_.sequenceObj X q))
      (N := Mat_.sequenceObj Y q) (Equiv.refl (Mat_.SequenceIndex q)) (fun k => u k.1) _ a b).symm)
  obtain ⟨k, hk⟩ := a
  obtain ⟨l, hl⟩ := b
  have hpq' : q + 1 = p := hpq
  obtain rfl : l = k + 1 := by omega
  have h₁ : Mat_.sequenceD Y ε p q ⟨k, hk⟩ ⟨k + 1, hl⟩ = ε k := Mat_.sequenceD_apply Y ε ⟨k, hk⟩ hl
  have h₂ : Mat_.sequenceD X δ p q ⟨k, hk⟩ ⟨k + 1, hl⟩ = δ k := Mat_.sequenceD_apply X δ ⟨k, hk⟩ hl
  exact (congrArg ((u k).hom ≫ ·) h₁).trans ((h k).symm.trans
    (congrArg (fun f => F.map f ≫ (u (k + 1)).hom) h₂.symm))

variable {R : Type v} [CommRing R] (G : V ⥤ ModuleCat.{v} R) [G.Additive]
  [HasFiniteBiproducts (ModuleCat.{v} R)]

/-- The module in the degree `-k`. -/
noncomputable def moduleIso (k : ℕ) {p : ℤ} (h : (k : ℤ) = -p) :
    (Mat_.lift G).obj (Mat_.sequenceObj X p) ≅ G.obj (X k) :=
  (Mat_.lift G).mapIso (embeddingIso X k h).symm ≪≫ (Mat_.embeddingLiftIso G).app (X k)

/-- The differential between these modules. -/
theorem map_d_comp_moduleIso (k : ℕ) {p q : ℤ} (h : (k : ℤ) = -p)
    (h' : ((k + 1 : ℕ) : ℤ) = -q) :
    (Mat_.lift G).map (Mat_.sequenceD X δ p q) ≫ (moduleIso X G (k + 1) h').hom =
      (moduleIso X G k h).hom ≫ G.map (δ k) := by
  have h1 := embeddingIso_comp_d X δ k h h'
  have h2 := (Mat_.embeddingLiftIso G).hom.naturality (δ k)
  have h3 : Mat_.sequenceD X δ p q ≫ (embeddingIso X (k + 1) h').inv =
      (embeddingIso X k h).inv ≫ (Mat_.embedding V).map (δ k) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h1, Iso.inv_hom_id_assoc]
  simp only [moduleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.app_hom, ← h2, Functor.comp_map]
  rw [← Functor.map_comp_assoc, h3, Functor.map_comp_assoc]

variable (hδ : ∀ k, δ k ≫ δ (k + 1) = 0)

/-- The image of the complex of the sequence. -/
noncomputable abbrev moduleComplex : ChainComplex (ModuleCat.{v} R) ℤ :=
  ((Mat_.lift G).mapHomologicalComplex (ComplexShape.down ℤ)).obj (Mat_.sequenceComplex X δ hδ)

/-- The images of two neighbouring maps. -/
noncomputable abbrev neighbours (k : ℕ) : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (G.map (δ k)) (G.map (δ (k + 1))) (by rw [← G.map_comp, hδ, G.map_zero])

/-- **The homology in the degree `-(k + 1)`** is that of two neighbouring maps. -/
theorem nonempty_homology_sequenceComplex (k : ℕ) {r : ℤ} (hr : ((k + 1 : ℕ) : ℤ) = -r) :
    Nonempty ((moduleComplex X δ G hδ).homology r ≅ (neighbours X δ G hδ k).homology) := by
  have h₀ : (k : ℤ) = -(r + 1) := by push_cast at hr; omega
  have h₂ : ((k + 1 + 1 : ℕ) : ℤ) = -(r - 1) := by push_cast at hr ⊢; omega
  exact ⟨ShortComplex.homologyMapIso
    ((moduleComplex X δ G hδ).isoSc' (r + 1) r (r - 1) (ChainComplex.prev ℤ r)
      (ChainComplex.next ℤ r) ≪≫
    ShortComplex.isoMk (S₂ := neighbours X δ G hδ k) (moduleIso X G k h₀)
      (moduleIso X G (k + 1) hr) (moduleIso X G (k + 2) h₂)
      (map_d_comp_moduleIso X δ G k h₀ hr).symm
      (map_d_comp_moduleIso X δ G (k + 1) hr h₂).symm)⟩

/-- **The homology in the degree `0`** is that of the first map. -/
theorem nonempty_homology_sequenceComplex_zero {Z : ModuleCat.{v} R} (hZ : IsZero Z) :
    Nonempty ((moduleComplex X δ G hδ).homology 0 ≅
      (ShortComplex.mk (0 : Z ⟶ G.obj (X 0)) (G.map (δ 0)) zero_comp).homology) := by
  have h₀ : ((0 : ℕ) : ℤ) = -0 := by simp
  have h₁ : ((0 + 1 : ℕ) : ℤ) = -(0 - 1) := by simp
  have hz : IsZero ((moduleComplex X δ G hδ).X (0 + 1)) := by
    refine (Mat_.lift G).map_isZero ?_
    have : IsEmpty (Mat_.sequenceObj X (0 + 1)).ι := ⟨fun (k : Mat_.SequenceIndex (0 + 1)) => by
      have := k.2
      omega⟩
    exact isZero_mat_of_isEmpty (Mat_.sequenceObj X (0 + 1))
  exact ⟨ShortComplex.homologyMapIso
    ((moduleComplex X δ G hδ).isoSc' (0 + 1) 0 (0 - 1) (ChainComplex.prev ℤ 0)
      (ChainComplex.next ℤ 0) ≪≫
    ShortComplex.isoMk (S₂ := ShortComplex.mk (0 : Z ⟶ G.obj (X 0)) (G.map (δ 0)) zero_comp)
      (hz.iso hZ) (moduleIso X G 0 h₀) (moduleIso X G 1 h₁)
      (hz.eq_of_src _ _) (map_d_comp_moduleIso X δ G 0 h₀ h₁).symm)⟩

end Sequence

end FurtherTheory.ColouredCircle

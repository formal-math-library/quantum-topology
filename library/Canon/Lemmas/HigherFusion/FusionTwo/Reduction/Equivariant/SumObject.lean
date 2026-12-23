/-
Sums of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.SumData
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Transfer

/-!
# Sums of equivariant objects

A normalised decomposition of an object into the underlying objects of a finite family of
equivariant objects makes it equivariant: the 1-morphisms into the images are the diagonal sums,
and the merging cells are pinned down by the inclusions, which become equivariant 1-morphisms.

* `HigherFusion.Reduction.MergeData.Equivariant.sumObject`,
  `HigherFusion.Reduction.MergeData.Equivariant.sumIncl`: the object and the inclusions.
-/

universe w w' v u

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable (k : Type w) [Field k] {M : Type u} [Bicategory.{w', v} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

include k in
omit [LocallyLinear k M] in
/-- A linear pseudofunctor keeps zero 1-morphisms. -/
theorem isZero_map (P : M ⥤ᵖ M) [P.IsLinear k] {x y : M} {f : x ⟶ y} (hf : IsZero f) :
    IsZero (P.map f) := by
  have := Pseudofunctor.IsLinear.additive (k := k) (F := P) x y
  exact (P.mapFunctor x y).map_isZero hf

include k in
omit [LocallyLinear k M] in
/-- A linear pseudofunctor keeps biproducts of 1-morphisms. -/
theorem nonempty_map_biproduct (P : M ⥤ᵖ M) [P.IsLinear k] {x y : M} {n : ℕ}
    (f : Fin n → (x ⟶ y)) [HasFiniteBiproducts (x ⟶ y)]
    [HasFiniteBiproducts (P.obj x ⟶ P.obj y)] :
    Nonempty (P.map (⨁ f) ≅ ⨁ fun i ↦ P.map (f i)) := by
  have := Pseudofunctor.IsLinear.additive (k := k) (F := P) x y
  exact ⟨(P.mapFunctor x y).mapBiproduct f⟩

/-- A composite of three isomorphisms, the last inverted, followed by the last. -/
theorem trans_trans_symm_hom_comp {C : Type*} [Category C] {a b c d : C} (e : a ≅ b) (e' : b ≅ c)
    (f : d ≅ c) : (e ≪≫ e' ≪≫ f.symm).hom ≫ f.hom = e.hom ≫ e'.hom := by
  simp

namespace MergeData.Equivariant

variable {k} {K : Type} [Mul K] {D : MergeData K M} [∀ g, (D.T g).IsLinear k]
  [∀ a b : M, HasFiniteBiproducts (a ⟶ b)] {n : ℕ} (c : Fin n → D.Equivariant) {X : M}
  (E : SumData (fun i ↦ (c i).obj) X)

/-- The diagonal 1-morphism of the sum into its image. -/
def sumPt (g : K) : X ⟶ (D.T g).obj X :=
  ⨁ fun i ↦ (E.π i ≫ (c i).pt g) ≫ (D.T g).map (E.ι i)

include k in
omit [∀ g, (D.T g).IsLinear k] in
/-- The diagonal 1-morphism at an inclusion. -/
theorem nonempty_sumSq (i : Fin n) (g : K) :
    Nonempty (E.ι i ≫ sumPt c E g ≅ (c i).pt g ≫ (D.T g).map (E.ι i)) := by
  have := precomp_additive (k := k) ((D.T g).obj X) (E.ι i)
  let F := fun j ↦ (E.π j ≫ (c j).pt g) ≫ (D.T g).map (E.ι j)
  have h : ∀ j, j ≠ i → IsZero (((precomp ((D.T g).obj X) (E.ι i)).obj ∘ F) j) := fun j hj ↦
    (isZero_comp_left k (isZero_comp_left k (E.orth hj.symm) ((c j).pt g))
      ((D.T g).map (E.ι j))).of_iso ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _).symm _)
  exact ⟨(precomp ((D.T g).obj X) (E.ι i)).mapBiproduct F ≪≫
    (nonempty_biproduct_iso _ i h).some ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (E.unit i) _ ≪≫ λ_ _) _⟩

/-- The inclusions with their squares. -/
def sumInclPointed (i : Fin n) : (c i).toPointed ⟶ ⟨X, sumPt c E⟩ :=
  ⟨E.ι i, fun g ↦ (nonempty_sumSq (k := k) c E i g).some⟩

include k in
/-- The diagonal 1-morphisms are equivalences. -/
theorem isEquivalence_sumPt (g : K) : Bicategory.IsEquivalence (sumPt c E g) := by
  choose v hv hv' using fun i ↦ (c i).pt_isEquivalence g
  let ι' := fun i ↦ (D.T g).map (E.ι i)
  let π' := fun i ↦ (D.T g).map (E.π i)
  have hunit : ∀ i, Nonempty (ι' i ≫ π' i ≅ 𝟙 _) := fun i ↦
    ⟨((D.T g).mapComp _ _).symm ≪≫ (D.T g).map₂Iso (E.unit i) ≪≫ (D.T g).mapId _⟩
  have horth : ∀ i j, i ≠ j → IsZero (ι' i ≫ π' j) := fun i j hij ↦
    (isZero_map k (D.T g) (E.orth hij)).of_iso ((D.T g).mapComp _ _).symm
  obtain ⟨e⟩ := E.nonempty_biproduct_iso_id (k := k)
  obtain ⟨m⟩ := nonempty_map_biproduct k (D.T g) fun i ↦ E.π i ≫ E.ι i
  obtain ⟨d⟩ := nonempty_diagonal (k := k) E.π (fun i ↦ (c i).pt g) ι' π' v E.ι hunit horth
  obtain ⟨d'⟩ := nonempty_diagonal (k := k) π' v E.ι E.π (fun i ↦ (c i).pt g) ι'
    (fun i ↦ ⟨E.unit i⟩) fun i j hij ↦ E.orth hij
  refine ⟨⨁ fun i ↦ π' i ≫ (v i ≫ E.ι i), ⟨e.symm ≪≫ biproduct.mapIso (fun i ↦ ?_) ≪≫ d.symm⟩,
    ⟨whiskerRightIso (biproduct.mapIso fun i ↦ (α_ _ _ _).symm) _ ≪≫
      whiskerLeftIso _ (biproduct.mapIso fun i ↦ α_ _ _ _) ≪≫ d' ≪≫
      biproduct.mapIso (fun i ↦ ?_) ≪≫ m.symm ≪≫ (D.T g).map₂Iso e ≪≫ (D.T g).mapId X⟩⟩
  · exact whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (hv i).some _)
  · exact whiskerLeftIso _ (whiskerRightIso (hv' i).some _ ≪≫ λ_ _) ≪≫
      ((D.T g).mapComp _ _).symm

omit [∀ g, (D.T g).IsLinear k] in
/-- The merging cells of the sum. -/
theorem exists_sumCell {g h u : K} (p : g * h = u) :
    ∃ μ : D.prodPath ⟨X, sumPt c E⟩ p ≅ sumPt c E u, ∀ i,
      SquareComm (D.prodSquare p (sumInclPointed (k := k) c E i))
        ((sumInclPointed (k := k) c E i).sq u) ((c i).μ p).hom μ.hom := by
  obtain ⟨μ, hμ⟩ := E.exists_iso_whiskerLeft_eq (k := k) fun i ↦
    D.prodSquare p (sumInclPointed (k := k) c E i) ≪≫
      whiskerRightIso ((c i).μ p) _ ≪≫ ((sumInclPointed (k := k) c E i).sq u).symm
  refine ⟨μ, fun i ↦ ?_⟩
  change E.ι i ◁ μ.hom ≫ _ = _
  rw [hμ]
  exact trans_trans_symm_hom_comp _ _ _

/-- The sum as an equivariant object. -/
def sumObject : D.Equivariant where
  toPointed := ⟨X, sumPt c E⟩
  pt_isEquivalence := isEquivalence_sumPt (k := k) c E
  μ p := (exists_sumCell (k := k) c E p).choose
  coherence p q r s := by
    refine Iso.ext (E.whiskerLeft_injective (k := k) fun i ↦ ?_)
    obtain ⟨σ, h₁, h₂⟩ := squareComm_ways (sumInclPointed (k := k) c E i) (fun p ↦ (c i).μ p)
      (fun p ↦ (exists_sumCell (k := k) c E p).choose)
      (fun p ↦ (exists_sumCell (k := k) c E p).choose_spec i) p q r s
    rw [← (c i).coherence p q r s] at h₂
    exact (cancel_mono ((sumInclPointed (k := k) c E i).sq _).hom).1 (h₁.trans h₂.symm)

/-- The equivariant inclusions. -/
def sumIncl (i : Fin n) : c i ⟶ sumObject (k := k) c E :=
  ⟨sumInclPointed (k := k) c E i,
    fun _ _ _ p ↦ (exists_sumCell (k := k) c E p).choose_spec i⟩

end MergeData.Equivariant

end HigherFusion.Reduction

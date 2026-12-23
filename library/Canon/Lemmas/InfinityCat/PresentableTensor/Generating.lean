import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding

/-!
# Maps out of a quasicategory determined on a generating part

Let `i : J ⟶ X` be a map and `P` a class of maps `X ⟶ E`.  The maps in `P` are determined on `J`
when restriction along `i` is a full embedding; its image consists of the maps that extend along
`i` to one in `P`.  A map `b : X ⟶ T` is universal for two such classes as soon as both are
determined on one part and have the same extendable maps there: restriction along `b` is then an
equivalence.

This replaces the comparison of two functors corepresented on `Pr^L` in the proof of Lurie,
*Higher algebra*, Proposition 4.8.1.17.

## Main definitions

* `InfinityCat.extendableMaps i P`: the maps that extend along `i` to a map in `P`.
* `InfinityCat.IsDeterminedOn i P`: restriction along `i` of the maps in `P` is a full embedding.

## Main results

* `InfinityCat.natEquiv_pre`: naturally equivalent maps give naturally equivalent restrictions.
* `InfinityCat.IsDeterminedOn.exists_isEquivalence_restriction`: the criterion of universality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {E J T X : SSet.{u}}

/-- Naturally equivalent maps give naturally equivalent restrictions of maps. -/
theorem natEquiv_pre {f g : J ⟶ X} (h : NatEquiv f g) (E : SSet.{u}) :
    NatEquiv ((pre f).app E) ((pre g).app E) := by
  have key : ∀ k : J ⟶ X,
      (pre k).app E = swapVariables (k ≫ swapVariables (𝟙 ((ihom X).obj E))) := fun k => by
    rw [← swapVariables_comp_pre, swapVariables_swapVariables, Category.id_comp]
  rw [key, key]
  exact natEquiv_swapVariables (natEquiv_comp_right h _)

/-- Restriction along `i` of the maps in `P`. -/
def restrictionOn (i : J ⟶ X) (P : Set (((ihom X).obj E) _⦋0⦌)) :
    (fullSubcomplex ((ihom X).obj E) P : SSet.{u}) ⟶ (ihom J).obj E :=
  (fullSubcomplex _ P).ι ≫ (pre i).app E

/-- The maps `J ⟶ E` that extend along `i : J ⟶ X` to a map in `P`, up to natural equivalence. -/
def extendableMaps (i : J ⟶ X) (P : Set (((ihom X).obj E) _⦋0⦌)) :
    Set (((ihom J).obj E) _⦋0⦌) :=
  imageClosure (restrictionOn i P)

/-- A map extends to `P` when it is naturally equivalent to the restriction of a map in `P`. -/
theorem mem_extendableMaps_iff {i : J ⟶ X} {P : Set (((ihom X).obj E) _⦋0⦌)}
    {v : ((ihom J).obj E) _⦋0⦌} :
    v ∈ extendableMaps i P ↔ ∃ x ∈ P, NatEquiv (i ≫ homOfVertex x) (homOfVertex v) := by
  have e : ∀ x, NatEquiv (i ≫ homOfVertex x) (homOfVertex v) ↔
      ((ihom J).obj E).VertexIso (((pre i).app E).app _ x) v := fun x => by
    rw [natEquiv_iff_vertexIso, ← pre_app_diagramVertex, diagramVertex_homOfVertex_eq,
      diagramVertex_homOfVertex_eq]
  refine ⟨fun ⟨x, hx⟩ => ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2, (e _).2 hx⟩, ?_⟩
  rintro ⟨x, hx, hv⟩
  exact ⟨⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, (e x).1 hv⟩

/-- The maps in `P` are determined on `J` when restriction along `i : J ⟶ X` is an equivalence of
them with the maps that extend along `i`. -/
def IsDeterminedOn (i : J ⟶ X) (P : Set (((ihom X).obj E) _⦋0⦌)) : Prop :=
  IsFullEmbedding (restrictionOn i P)

/-- **Universality from a common generating part.**  Let `b : X ⟶ T` carry the class `P` of maps
out of `T` into the class `R` of maps out of `X`, and let `k : J ⟶ T` be naturally equivalent to
`i ≫ b`.  If both classes are determined on `J` and every map extendable to `R` extends to `P`,
restriction along `b` is an equivalence from `P` to `R`. -/
theorem IsDeterminedOn.exists_isEquivalence_restriction [Quasicategory E] {i : J ⟶ X}
    {b : X ⟶ T} {k : J ⟶ T} (hk : NatEquiv k (i ≫ b)) {P : Set (((ihom T).obj E) _⦋0⦌)}
    {R : Set (((ihom X).obj E) _⦋0⦌)} (hP : IsDeterminedOn k P) (hR : IsDeterminedOn i R)
    (hb : ∀ x ∈ P, ((pre b).app E).app _ x ∈ R) (hle : extendableMaps i R ⊆ extendableMaps k P) :
    ∃ r : (fullSubcomplex _ P : SSet.{u}) ⟶ (fullSubcomplex _ R : SSet.{u}),
      r ≫ (fullSubcomplex _ R).ι = (fullSubcomplex _ P).ι ≫ (pre b).app E ∧
        IsEquivalence r := by
  let r : (fullSubcomplex _ P : SSet.{u}) ⟶ (fullSubcomplex _ R : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex _ P).ι ≫ (pre b).app E) (range_le_fullSubcomplex _ fun x =>
      hb _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hr : r ≫ (fullSubcomplex _ R).ι = (fullSubcomplex _ P).ι ≫ (pre b).app E :=
    Subcomplex.lift_ι _ _
  have hpre : NatEquiv ((pre k).app E) ((pre b).app E ≫ (pre i).app E) := by
    rw [← NatTrans.comp_app, ← pre_map]
    exact natEquiv_pre hk E
  refine ⟨r, hr, IsFullEmbedding.isEquivalence_of_le hP hR ?_ hle⟩
  rw [restrictionOn, restrictionOn, reassoc_of% hr]
  exact natEquiv_comp_left _ hpre

end InfinityCat

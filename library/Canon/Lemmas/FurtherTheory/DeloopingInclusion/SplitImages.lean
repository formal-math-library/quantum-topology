import Canon.Lemmas.TopologicalTheories.Fusion.SplittingUnique

/-!
# Objects split off an image

Let `F : B ⥤ᵖ D` be a pseudofunctor and let an object `c` of `D` be split off the image of an
object of `B`. If `F` is an equivalence on the 1-morphisms, the monad that `c` splits is itself an
image. Two pseudofunctors out of `D` that agree on `B` then agree on `c`.

## Main results

* `FurtherTheory.DeloopingInclusion.exists_splitsThrough_map`: the monad is an image.
* `FurtherTheory.DeloopingInclusion.nonempty_equivalence_of_comp`: the values at `c` agree.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherTheory.DeloopingInclusion

variable {B D E : Type*} [Bicategory B] [Bicategory D] [Bicategory E]

/-- A monad on an image is the image of a monad, for a pseudofunctor that is an equivalence on the
1-morphisms. -/
theorem exists_splitsThrough_map (F : B ⥤ᵖ D) {a : B} [(F.mapFunctor a a).IsEquivalence] {c : D}
    {t : F.obj a ⟶ F.obj a} {m : t ≫ t ⟶ t} (h : SplitsThrough t m c) :
    ∃ (q : a ⟶ a) (n : q ≫ q ⟶ q), SplitsThrough (F.map q) (mapMul F n) c := by
  let q := (F.mapFunctor a a).objPreimage t
  let φ : F.map q ≅ t := (F.mapFunctor a a).objObjPreimageIso t
  let n' : F.map q ≫ F.map q ⟶ F.map q := φ.hom ▷ F.map q ≫ t ◁ φ.hom ≫ m ≫ φ.inv
  obtain ⟨n, hn⟩ := (F.mapFunctor a a).map_surjective (X := q ≫ q) (Y := q)
    ((F.mapComp q q).hom ≫ n')
  have hn' : mapMul F n = n' := (Iso.inv_comp_eq _).2 hn
  refine ⟨q, n, h.of_iso φ.symm ?_⟩
  rw [hn', Iso.symm_hom, whisker_exchange_assoc φ.hom φ.inv]
  simp

/-- Two pseudofunctors that agree on `B` agree on every object that is split off an image, if
idempotent 2-morphisms of the target split. -/
theorem nonempty_equivalence_of_comp [∀ a b : E, IsIdempotentComplete (a ⟶ b)] (F : B ⥤ᵖ D)
    (G G' : D ⥤ᵖ E) (e : Bicategory.Equivalence (F.comp G) (F.comp G')) {a : B} {q : a ⟶ a}
    {n : q ≫ q ⟶ q} {c : D} (h : SplitsThrough (F.map q) (mapMul F n) c) :
    Nonempty (Bicategory.Equivalence (G.obj c) (G'.obj c)) := by
  have h₁ := h.map G
  have h₂ := h.map G'
  rw [← mapMul_comp] at h₁ h₂
  exact FarTopology.Fusion.SplitsThrough.nonempty_equivalence_of_idempotentComplete h₁
    (SplitsThrough.of_trans e.hom (isEquivalence_app e a).1 h₂)

end FurtherTheory.DeloopingInclusion

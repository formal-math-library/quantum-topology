/-
Disjoint unions of framed manifolds over the link of a linear subspace.
-/
import Canon.FurtherTheory.OverLink
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Disjoint unions of framed manifolds over the link

A union of framed manifolds with the maps to the link of its parts is their disjoint union among the
framed manifolds over the link.

## Main results

* `FurtherTheory.LinkManifold.Hom.ofStrict_comp`: embeddings with constant homotopies.
* `FurtherTheory.LinkManifold.isDisjointUnion_ofStrict`: disjoint unions.
-/

open CategoryTheory Topology InfinityCat FactorizationHomology
open scoped NNReal

noncomputable section

namespace FurtherTheory.LinkManifold

variable {d n : ℕ}

namespace Hom

variable {M N P : LinkManifold d n}

/-- After an embedding with the constant homotopy, the homotopy of the composite is that of the
second morphism, taken along the embedding. -/
theorem ofStrict_comp_path (e : Emb1 M.piece N.piece) (h) (g : Hom N P) (t : ℝ≥0)
    (p : M.piece.pts) : ((ofStrict e h).comp g).path (t, p) = g.path (t, e.map p) :=
  (compFun_of_le _ _ zero_le).trans (congrArg (fun s => g.path (s, e.map p)) (tsub_zero t))

/-- After an embedding with the constant homotopy, the length of the composite is that of the second
morphism, taken along the embedding. -/
theorem ofStrict_comp_length (e : Emb1 M.piece N.piece) (h) (g : Hom N P) (p : M.piece.pts) :
    ((ofStrict e h).comp g).length p = g.length (e.map p) :=
  zero_add _

/-- Embeddings with constant homotopies are composed as embeddings. -/
theorem ofStrict_comp (e : Emb1 M.piece N.piece) (h) (e' : Emb1 N.piece P.piece) (h') :
    (ofStrict e h).comp (ofStrict e' h') =
      ofStrict (e'.comp e) fun p => (h' (e.map p)).trans (h p) :=
  Hom.ext rfl (zero_add _) (ContinuousMap.ext fun ⟨t, p⟩ =>
    (ofStrict_comp_path e h _ t p).trans (h p))

end Hom

section Union

variable {ι : Type} {M : ι → LinkManifold d n} {S : LinkManifold d n}
  {e : ∀ i, Emb1 (M i).piece S.piece} (he : Emb1.IsUnion e)
include he

/-- A map on a union with a parameter is continuous if it is so on the parts. -/
theorem continuous_of_isUnion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X × S.piece.pts → Y} (hF : ∀ i, Continuous fun q : X × (M i).piece.pts =>
      F (q.1, (e i).map q.2)) : Continuous F := by
  refine ((he.continuous_homeomorph_symm_prod (fun i q => F (q.2, (e i).map q.1)) fun i =>
    (hF i).comp continuous_swap).comp continuous_swap).congr fun q => ?_
  exact congrArg (fun z => F (q.1, z)) (he.homeomorph.apply_symm_apply q.2)

variable {Z : LinkManifold d n}

/-- The lengths of morphisms out of the parts of a union, as a function on the union. -/
def unionLength (f : ∀ i, M i ⟶ Z) (q : S.piece.pts) : ℝ≥0 :=
  Hom.length (f (he.homeomorph.symm q).1) (he.homeomorph.symm q).2

/-- The homotopies of morphisms out of the parts of a union, as a map on the union. -/
def unionPath (f : ∀ i, M i ⟶ Z) (q : ℝ≥0 × S.piece.pts) : Link d n :=
  Hom.path (f (he.homeomorph.symm q.2).1) (q.1, (he.homeomorph.symm q.2).2)

/-- On each part the common length is that of the morphism on this part. -/
theorem unionLength_map (f : ∀ i, M i ⟶ Z) (i : ι) (p : (M i).piece.pts) :
    unionLength he f ((e i).map p) = Hom.length (f i) p :=
  congrArg (fun z : Σ i, (M i).piece.pts => Hom.length (f z.1) z.2) (he.homeomorph_symm_map i p)

/-- On each part the common homotopy is that of the morphism on this part. -/
theorem unionPath_map (f : ∀ i, M i ⟶ Z) (i : ι) (t : ℝ≥0) (p : (M i).piece.pts) :
    unionPath he f (t, (e i).map p) = Hom.path (f i) (t, p) :=
  congrArg (fun z : Σ i, (M i).piece.pts => Hom.path (f z.1) (t, z.2)) (he.homeomorph_symm_map i p)

/-- The common length is continuous when the morphisms vary continuously with a parameter. -/
theorem continuous_unionLength {X : Type*} [TopologicalSpace X] {f : X → ∀ i, M i ⟶ Z}
    (hf : ∀ i, Continuous fun x => f x i) :
    Continuous fun q : X × S.piece.pts => unionLength he (f q.1) q.2 := by
  refine continuous_of_isUnion he fun i => ?_
  simp only [unionLength_map]
  exact continuous_eval.comp ((((continuous_fst.comp continuous_snd).comp
    continuous_subtype_val).comp ((hf i).comp continuous_fst)).prodMk continuous_snd)

/-- The common homotopy is continuous when the morphisms vary continuously with a parameter. -/
theorem continuous_unionPath {X : Type*} [TopologicalSpace X] {f : X → ∀ i, M i ⟶ Z}
    (hf : ∀ i, Continuous fun x => f x i) :
    Continuous fun q : X × (ℝ≥0 × S.piece.pts) => unionPath he (f q.1) q.2 := by
  have h := continuous_of_isUnion he (X := X × ℝ≥0)
    (F := fun q => unionPath he (f q.1.1) (q.1.2, q.2)) fun i => by
      simp only [unionPath_map]
      exact continuous_eval.comp ((((continuous_snd.comp continuous_snd).comp
        continuous_subtype_val).comp ((hf i).comp continuous_fst.fst)).prodMk
          (continuous_fst.snd.prodMk continuous_snd))
  exact h.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

variable (h : ∀ i p, S.toLink ((e i).map p) = (M i).toLink p)

include h

/-- Morphisms out of the parts of a union with disjoint images, as a morphism out of the union. -/
def unionHom [Finite ι] (f : ∀ i, M i ⟶ Z)
    (hd : ∀ i j, i ≠ j → Disjoint (Set.range (Hom.emb (f i)).map) (Set.range (Hom.emb (f j)).map)) :
    S ⟶ Z :=
  ⟨(he.glue (fun i => Hom.emb (f i)) hd,
      ⟨unionLength he f, (continuous_unionLength he (X := Unit) (f := fun _ => f) fun _ =>
        continuous_const).comp (.prodMk_right ())⟩,
      ⟨unionPath he f, (continuous_unionPath he (X := Unit) (f := fun _ => f) fun _ =>
        continuous_const).comp (.prodMk_right ())⟩), fun q => by
    obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    exact (unionPath_map he f i 0 p).trans ((Hom.path_zero (f i) p).trans (h i p).symm),
    fun t q ht => by
    obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    refine (unionPath_map he f i t p).trans ((Hom.path_of_le (f i) t p ?_).trans
      (congrArg Z.toLink (he.glueMap_map (fun i => Hom.emb (f i)) i p).symm))
    exact (unionLength_map he f i p).symm.trans_le ht⟩

/-- On each part the common morphism is the given one. -/
theorem ofStrict_comp_unionHom [Finite ι] (f : ∀ i, M i ⟶ Z) (hd) (i : ι) :
    (Hom.ofStrict (e i) (h i) : M i ⟶ S) ≫ unionHom he h f hd = f i := by
  refine Hom.ext (he.glue_comp _ hd i) (ContinuousMap.ext fun p => ?_)
    (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  · exact (Hom.ofStrict_comp_length _ _ _ p).trans (unionLength_map he f i p)
  · exact (Hom.ofStrict_comp_path _ _ _ t p).trans (unionPath_map he f i t p)

/-- A morphism out of the union is the common morphism of its restrictions to the parts. -/
theorem eq_unionHom [Finite ι] (g : S ⟶ Z) (hd) :
    unionHom he h (fun i => (Hom.ofStrict (e i) (h i) : M i ⟶ S) ≫ g) hd = g := by
  refine Hom.ext (he.eq_glue _ hd _ fun i => rfl).symm (ContinuousMap.ext fun q => ?_)
    (ContinuousMap.ext fun ⟨t, q⟩ => ?_)
  · obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    exact (unionLength_map he (fun i => (Hom.ofStrict (e i) (h i)).comp g) i p).trans
      (Hom.ofStrict_comp_length (e i) (h i) g p)
  · obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    exact (unionPath_map he (fun i => (Hom.ofStrict (e i) (h i)).comp g) i t p).trans
      (Hom.ofStrict_comp_path (e i) (h i) g t p)

/-- The space of morphisms out of the union is embedded, by restriction to the parts, in the product
of the spaces of morphisms out of the parts. -/
theorem isEmbedding_ofStrict_comp [Finite ι] (Z : LinkManifold d n) :
    IsEmbedding fun (g : S ⟶ Z) i => (Hom.ofStrict (e i) (h i) : M i ⟶ S) ≫ g := by
  let T := {f : ∀ i, M i ⟶ Z // ∀ i j, i ≠ j →
    Disjoint (Set.range (Hom.emb (f i)).map) (Set.range (Hom.emb (f j)).map)}
  have hd : ∀ (g : S ⟶ Z) i j, i ≠ j → Disjoint
      (Set.range (Hom.emb ((Hom.ofStrict (e i) (h i) : M i ⟶ S) ≫ g)).map)
      (Set.range (Hom.emb ((Hom.ofStrict (e j) (h j) : M j ⟶ S) ≫ g)).map) := fun g i j hij => by
    have h' := Set.disjoint_image_of_injective (Hom.emb g).injective_map (he.disjoint i j hij)
    rwa [← Set.range_comp, ← Set.range_comp] at h'
  have hc : Continuous fun (g : S ⟶ Z) i => (Hom.ofStrict (e i) (h i) : M i ⟶ S) ≫ g :=
    continuous_pi fun i => (continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)
  have hf : ∀ i, Continuous fun f : T => f.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hg : Continuous fun f : T => unionHom he h f.1 f.2 := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
    · exact he.continuous_glue _ _ fun i => (continuous_fst.comp continuous_subtype_val).comp (hf i)
    · exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_unionLength he hf)
    · exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_unionPath he hf)
  exact IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding
    (f := fun f : T => unionHom he h f.1 f.2) (g := fun g => ⟨_, hd g⟩)
      (fun g => eq_unionHom he h g _) hg (hc.subtype_mk _))

/-- A union of the parts with the maps to the link of the parts is a disjoint union. -/
theorem isDisjointUnion_ofStrict [Finite ι] :
    IsDisjointUnion (points d n) M S fun i => Hom.ofStrict (e i) (h i) := by
  refine ⟨fun i => (e i).injective_map, fun i j hij => he.disjoint i j hij,
    Set.eq_univ_of_forall fun q => ?_, isEmbedding_ofStrict_comp he h, fun Z f _ hd =>
      ⟨unionHom he h f fun i j hij => hd hij, ofStrict_comp_unionHom he h f _⟩⟩
  obtain ⟨i, p, hp⟩ := he.exists_map_eq q
  exact Set.mem_iUnion.2 ⟨i, p, hp⟩

end Union

end FurtherTheory.LinkManifold

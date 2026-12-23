import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FurtherNotions.GluedExcision.FamiliesIso
import Canon.Lemmas.FurtherNotions.GluedExcision.Preimage

/-!
# The preimages in a collar

Let `f` be a real function on a manifold that is, over the open interval `(-1, 1)`, the projection
of a product `Y × (-1, 1)`.  An increasing bijection of the line with `(-1, 1)` identifies the
preimages in `Y × ℝ` of the disc-like open subsets of the line with the preimages under `f` of
their images.

## Main definitions

* `FurtherNotions.GluedExcision.imageFunctor ψ`: the images of the disc-like open subsets of the line.
* `FurtherNotions.GluedExcision.preimagesIso`: the identification of preimages that an embedding gives.

## Main results

* `FurtherNotions.GluedExcision.exists_isEmbedding_prod`: the collar as an embedding of `Y × ℝ`.
* `FurtherNotions.GluedExcision.areNaturallyEquivalentOver_preimageMap`: the maps of the preimages in
  `Y × ℝ` and in the manifold are naturally equivalent.
-/

universe u

open CategoryTheory Simplicial Set Topology InfinityCat
open FactorizationHomology (IntervalOp)
open FurtherTheory.GluedHomology

noncomputable section

namespace FurtherNotions.GluedExcision

open FactorizationHomology.IntervalOp (Disc IsDiscLike)

/-- The functor that sends a disc-like open subset of the line to its image under an increasing
bijection with `(-1, 1)`. -/
def imageFunctor (ψ : ℝ ≃o Ioo (-1 : ℝ) 1) : Disc.{u} univ ⥤ Disc.{u} (Icc (-1 : ℝ) 1) where
  obj U := ⟨(fun x => (ψ x : ℝ)) '' U.down.1, U.down.2.image_orderIso ψ⟩
  map a := ⟨⟨image_mono a.down.down⟩⟩

/-- Over an increasing bijection of the line with `(-1, 1)`, a product structure of the collar of
a function gives an embedding of a product with the line that identifies the preimages. -/
theorem exists_isEmbedding_prod {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    {f : C(M, ℝ)} (e : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × Ioo (-1 : ℝ) 1)
    (he : ∀ x, ((e x).2 : ℝ) = f x) (ψ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    ∃ j : C(Y × ℝ, M), IsEmbedding j ∧
      ∀ U : Set ℝ, j '' (Prod.snd ⁻¹' U) = f ⁻¹' ((fun x => (ψ x : ℝ)) '' U) := by
  let E : Y × ℝ ≃ₜ (f ⁻¹' Ioo (-1 : ℝ) 1) :=
    ((Homeomorph.refl Y).prodCongr ψ.toHomeomorph).trans e.symm
  have hE : ∀ q, f (E q) = ψ q.2 := fun q => by
    rw [← he]
    exact congrArg (fun r : Y × Ioo (-1 : ℝ) 1 => (r.2 : ℝ)) (e.apply_symm_apply _)
  refine ⟨⟨fun q => E q, by fun_prop⟩, IsEmbedding.subtypeVal.comp E.isEmbedding, fun U => ?_⟩
  refine Subset.antisymm ?_ fun x ⟨t, ht, htx⟩ => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.2, hq, (hE q).symm⟩
  · have hx : f x ∈ Ioo (-1 : ℝ) 1 := htx ▸ (ψ t).2
    have h : ψ (E.symm ⟨x, hx⟩).2 = ψ t := Subtype.ext (by
      rw [← hE, E.apply_symm_apply]
      exact htx.symm)
    exact ⟨E.symm ⟨x, hx⟩, mem_preimage.2 (ψ.injective h ▸ ht),
      congrArg Subtype.val (E.apply_symm_apply _)⟩

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- A homeomorphism between manifolds of the class is an isomorphism. -/
def isoOfHomeomorph {M N : Mfld P} (h : M ≃ₜ N) : M ≅ N where
  hom := ⟨h, h.isEmbedding⟩
  inv := ⟨⟨h.symm, h.symm.continuous⟩, h.symm.isEmbedding⟩
  hom_inv_id := Mfld.Hom.ext h.symm_apply_apply
  inv_hom_id := Mfld.Hom.ext h.apply_symm_apply

variable {M N : Mfld P} {J J' : Set ℝ} {p : C(N, ℝ)} {f : C(M, ℝ)}
  {hp : ∀ U, IsDiscLike J U → P.Mem (p ⁻¹' U)} {hf : ∀ U, IsDiscLike J' U → P.Mem (f ⁻¹' U)}

/-- An embedding of manifolds that takes the preimage of each disc-like open subset to the
preimage of another one identifies these preimages naturally. -/
def preimagesIso (j : N ⟶ M) (G : Disc.{u} J ⥤ Disc.{u} J')
    (h : ∀ U : Disc.{u} J, j.1 '' (p ⁻¹' U.down.1) = f ⁻¹' (G.obj U).down.1) :
    preimages p hp ≅ G ⋙ preimages f hf :=
  NatIso.ofComponents
    (fun U => isoOfHomeomorph ((j.2.homeomorphImage _).trans (Homeomorph.setCongr (h U))))
    fun _ => rfl

variable {ψ : ℝ ≃o Ioo (-1 : ℝ) 1} {p : C(N, ℝ)} {hp : ∀ U, IsDiscLike univ U → P.Mem (p ⁻¹' U)}
  {hf : ∀ U, IsDiscLike (Icc (-1 : ℝ) 1) U → P.Mem (f ⁻¹' U)}

/-- The values of a functor on the preimages of the disc-like open subsets of the line are
naturally equivalent, over the nerve of pointed finite sets, to those on the preimages of their
images under an increasing bijection with `(-1, 1)`, if an embedding identifies the preimages. -/
theorem areNaturallyEquivalentOver_preimageMap {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [SSet.InnerFibration q] {F : MfldOp P ⟶ V} (hF : F ≫ q = MfldOp.proj P) (j : N ⟶ M)
    (h : ∀ U : Set ℝ, j.1 '' (p ⁻¹' U) = f ⁻¹' ((fun x => (ψ x : ℝ)) '' U)) :
    AreNaturallyEquivalentOver q (preimageMap p hp ≫ F)
      (IntervalOp.reparam ψ ≫ preimageMap f hf ≫ F) :=
  areNaturallyEquivalentOver_onFamilies (keepsDisjoint_preimages p hp)
    (G' := imageFunctor ψ ⋙ preimages f hf)
    ⟨fun _ => Mfld.injective_forget_map _, fun a a' hd =>
      (keepsDisjoint_preimages f hf).disjoint ((imageFunctor ψ).map a) ((imageFunctor ψ).map a')
        ((disjoint_image_iff (IntervalOp.isOpenEmbedding_coe_orderIso ψ).injective).2 hd)⟩
    hF (preimagesIso j (imageFunctor ψ) fun U => h U.down.1)

end FurtherNotions.GluedExcision

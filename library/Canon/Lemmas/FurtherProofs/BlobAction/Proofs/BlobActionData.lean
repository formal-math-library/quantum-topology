/-
The data for the action of homeomorphisms on the blob complex.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.ActionNaturality
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.SmallClasses
import Canon.Lemmas.FurtherProofs.BlobAction.RegionHomeos
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Gluing

/-!
# The action of homeomorphisms on the blob complex

## Main definitions

* `FurtherProofs.BlobAction.actionData U C`: the blob diagrams in the regions of a manifold, with
  the action of the homeomorphisms that fix the boundary.
* `FurtherProofs.BlobAction.actionDataHom U g hC`: their maps under a gluing.
-/

open CategoryTheory Opposite Simplicial PLBlob PLBlob.SystemOfFields PLBlob.LocalRelations

universe w

noncomputable section

namespace FurtherProofs.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X Z : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (C : Set (S.Field X.boundary))

/-- The blob diagrams in the regions of a manifold, with the action of the homeomorphisms that fix
the boundary. -/
def actionData : ActionData.{0, w} K (homeoGroup X) where
  Region := WithTop (Region S X)
  top := ⊤
  le_top _ := le_top
  proper := regionsIn C
  move := Region.move S X
  move_mem _ := glue_mem_regionsIn (exists_splits_vertex _)
  B := regionChains U C
  actB := chainsAction U C
  L := regionClasses U C
  actL := regionAction U C
  supp_top _ := supportedIn_univ
  quot := toRegionClasses U C
  quot_push _ _ _ _ _ _ := rfl
  isRetractionAt := by
    rintro _ ⟨r, -, rfl⟩
    exact isRetractionAt_toRegionClasses U C r
  contractsBelow := contractsBelow_regionChains U C ⊤
  homotopy_rest := homotopy_strictModel_regionClasses U C interiorHom_move (regionAction U C)
    (fun _ _ => rfl) _ fun _ => glue_mem_regionsIn (exists_splits_vertex _)

variable {C} {C' : Set (S.Field Z.boundary)} (g : Gluing X Z)
  (hC : ∀ x, S.bd x ∈ C → ∃ z, S.Splits (.glue g (.homeo (.refl _))) z x ∧ S.bd z ∈ C')

theorem toHomeo_comp_proj (f : (homeoGroup X) _⦋0⦌) (x : X) :
    homeoGroup.toHomeo (g.homeoGroupMap.app _ f) (g.proj x) =
      g.proj (homeoGroup.toHomeo f x) :=
  g.member_glueSimplex f default x

theorem glue_move (f : (homeoGroup X) _⦋0⦌) (a : WithTop (Region S X)) :
    Region.move S Z (g.homeoGroupMap.app _ f) (Region.glue (.glue g (.homeo (.refl _))) a) =
      Region.glue (.glue g (.homeo (.refl _))) (Region.move S X f a) := by
  set h : GluingSequence X Z := .glue g (.homeo (.refl _))
  let e := homeoGroup.toHomeo f
  let e' := homeoGroup.toHomeo (g.homeoGroupMap.app _ f)
  induction a using WithTop.recTopCoe with
  | top => rfl
  | coe v =>
    have hbd : S.bd (S.map e v.field) = S.bd v.field := by
      rw [S.bd_map, homeoGroup.boundary_toHomeo, S.map_refl]
    by_cases hw : ∃ w, S.Splits h w v.field
    · obtain ⟨w, hw⟩ := hw
      obtain ⟨z, hz, -⟩ := S.exists_splits h hw hbd.symm
      have he : e' ∘ h.proj = h.proj ∘ e := funext (toHomeo_comp_proj g f)
      have hz' : S.map e' w = z := S.eq_of_restricts_surjective
        ((EquivLike.surjective e').comp h.proj_surjective)
        (S.restricts_comp (S.restricts_map e' w) hw.restricts_proj)
        (he ▸ S.restricts_comp hz.restricts_proj (S.restricts_map e v.field))
      exact Region.glue_glue_eq (h' := .homeo e') (k := .homeo e) he hw (S.splits_homeo e' w)
        (S.splits_homeo e v.field) (hz' ▸ hz)
    · refine (congrArg _ (Region.glue_coe_eq_top hw)).trans (.symm ?_)
      refine (congrArg _ (Region.glue_coe (S.splits_homeo e v.field))).trans
        (Region.glue_coe_eq_top fun ⟨z, hz⟩ => hw ?_)
      exact (S.exists_splits h hz hbd).imp fun _ => And.left

theorem vertexChains_pushChains (f : (homeoGroup X) _⦋0⦌) (m : ℕ)
    (y : SignedTuples.Chains (U.labels C) m) :
    vertexChains U C' (g.homeoGroupMap.app _ f) m (pushChains U _ hC m y) =
      pushChains U _ hC m (vertexChains U C f m y) :=
  congr(ModuleCat.Hom.hom ($(push_comp_push_eq (U := U) (h' := .homeo _) (k := .homeo _)
    (funext (toHomeo_comp_proj g f)) hC (exists_splits_vertex _) (exists_splits_vertex f)
      hC).f m) y)

/-- The maps of the blob diagrams in regions given by a gluing. -/
def actionDataHom : (actionData U C).Hom (actionData U C') g.homeoGroupMap where
  region := Region.glue (.glue g (.homeo (.refl _)))
  region_mem := glue_mem_regionsIn hC
  move_region f a := (glue_move g f a).le
  app_mem_supp {m f a} hf t z hz := by
    obtain ⟨x, rfl⟩ := g.proj_surjective z
    exact (g.member_glueSimplex f t x).trans (congrArg g.proj (hf t x fun hx =>
      hz (Region.image_interiorHom_subset a ⟨x, hx, rfl⟩)))
  mapB := glueChains U _ hC
  mapL := glueClasses U _ hC
  quot_mapB _ _ _ := rfl
  push_mapL m f a b h h' x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine congrArg (Submodule.Quotient.mk) (regionIncl_injective U C' m _ ?_)
    exact (regionIncl_pushVertex U C' m h' _).trans ((vertexChains_pushChains U g hC f m _).trans
      (congrArg _ (regionIncl_pushVertex U C m h y).symm))

end FurtherProofs.BlobAction

end

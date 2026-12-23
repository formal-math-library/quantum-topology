/-
The action of homeomorphisms on the blob diagrams of regions.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.InnerHomeomorphisms
import Canon.Lemmas.FurtherProofs.BlobAction.LeastRegions
import Canon.Lemmas.FurtherProofs.BlobAction.PushedChains
import Canon.Lemmas.StatementNotions.PLBlobMaps.Functoriality
import Canon.StatementNotions.PLBlobAction

/-!
# The action of homeomorphisms on the blob diagrams of regions

## Main definitions

* `PLBlob.Region.move S X`: the homeomorphisms that fix the boundary act on regions.
* `FurtherProofs.BlobAction.chainsAction U C`: they act on the blob diagrams of the regions.
* `FurtherProofs.BlobAction.classesAction U C`: the induced action modulo degenerate diagrams.
* `FurtherProofs.BlobAction.regionAction U C`: there, families that are the identity outside a
  region do not matter.
-/

open CategoryTheory Opposite Simplicial PLBlob PLBlob.SystemOfFields PLBlob.LocalRelations
  PLBlob.SignedTuples

universe w

noncomputable section

theorem PLBlob.SystemOfFields.splits_homeo {n : ℕ} (S : SystemOfFields n) {X W : Manifold n}
    (e : X.Homeo W) (x : S.Field X) : S.Splits (.homeo e) (S.map e x) x :=
  S.restricts_map e x

namespace PLBlob.Region

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X W Z : Manifold (n + 1)}

/-- Regions are mapped in the same way along two gluings with the same composite. -/
theorem glue_glue_eq {W' : Manifold (n + 1)} {h : GluingSequence X W} {h' : GluingSequence W Z}
    {k : GluingSequence X W'} {k' : GluingSequence W' Z} (e : h'.proj ∘ h.proj = k'.proj ∘ k.proj)
    {v : Region S X} {w z u} (hw : S.Splits h w v.field) (hz : S.Splits h' z w)
    (hu : S.Splits k u v.field) (hz' : S.Splits k' z u) :
    glue h' (glue (S := S) h v) = glue k' (glue k v) := by
  rw [glue_coe hw, glue_coe (v := v.push hw) hz, glue_coe hu, glue_coe (v := v.push hu) hz']
  refine congrArg _ (eq_of_blobs_eq ?_ rfl)
  rw [blobs_push_push, blobs_push_push]
  congr

theorem glue_homeo_refl (p : WithTop (Region S X)) : glue (.homeo (.refl _)) p = p := by
  induction p using WithTop.recTopCoe with
  | top => rfl
  | coe v =>
    have h : S.Splits (.homeo (.refl X.carrier)) v.field v.field := S.restricts_id _
    have hp : pushEmb (.homeo (.refl X.carrier)) = .refl _ :=
      DFunLike.ext _ _ fun b => (Blob.push_eq_iff (GluingSequence.isPart_proj _)).2 ⟨.refl _, rfl⟩
    exact (glue_coe h).trans (congrArg _ (eq_of_blobs_eq
      ((congrArg v.blobs.map hp).trans Finset.map_refl) rfl))

theorem glue_homeo_trans (e : X.Homeo W) (e' : W.Homeo Z) (p : WithTop (Region S X)) :
    glue (.homeo (e.trans e')) p = glue (.homeo e') (glue (.homeo e) p) := by
  induction p using WithTop.recTopCoe with
  | top => rfl
  | coe v => exact ((glue_glue_eq (h' := .homeo e') (k := .homeo (e.trans e'))
      (k' := .homeo (.refl Z.carrier)) rfl (S.splits_homeo e v.field) (S.splits_homeo e' _)
        (S.map_trans e e' v.field ▸ S.splits_homeo (e.trans e') v.field)
          (S.restricts_id _)).trans (glue_homeo_refl _)).symm

/-- The image of a region under a homeomorphism that fixes the boundary. -/
def glueVertex (f : (homeoGroup X) _⦋0⦌) : WithTop (Region S X) →o WithTop (Region S X) :=
  glue (.homeo (homeoGroup.toHomeo f))

theorem glueVertex_one (p : WithTop (Region S X)) : glueVertex 1 p = p :=
  glue_homeo_refl p

theorem glueVertex_mul (f g : (homeoGroup X) _⦋0⦌) (p : WithTop (Region S X)) :
    glueVertex (f * g) p = glueVertex f (glueVertex g p) :=
  glue_homeo_trans (homeoGroup.toHomeo g) (homeoGroup.toHomeo f) p

variable (S X) in
/-- The homeomorphisms that fix the boundary act on regions. -/
def move : (homeoGroup X) _⦋0⦌ →* (WithTop (Region S X) ≃o WithTop (Region S X)) where
  toFun f := Equiv.toOrderIso ⟨glueVertex f, glueVertex f⁻¹,
    fun p => (glueVertex_mul f⁻¹ f p).symm.trans (inv_mul_cancel f ▸ glueVertex_one p),
    fun p => (glueVertex_mul f f⁻¹ p).symm.trans (mul_inv_cancel f ▸ glueVertex_one p)⟩
    (glueVertex f).monotone (glueVertex f⁻¹).monotone
  map_one' := RelIso.ext glueVertex_one
  map_mul' f g := RelIso.ext (glueVertex_mul f g)

end PLBlob.Region

namespace FurtherProofs.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (C : Set (S.Field X.boundary))

variable {C} in
theorem exists_splits_vertex (f : (homeoGroup X) _⦋0⦌) (x : S.Field X) (hx : S.bd x ∈ C) :
    ∃ w, S.Splits (.homeo (homeoGroup.toHomeo f)) w x ∧ S.bd w ∈ C :=
  ⟨_, S.restricts_map _ x, by rwa [S.bd_map, homeoGroup.boundary_toHomeo, S.map_refl]⟩

/-- A homeomorphism that fixes the boundary acts on the chains of the blob complex. -/
def vertexChains (f : (homeoGroup X) _⦋0⦌) (m : ℕ) :
    Chains (U.labels C) m →ₗ[K] Chains (U.labels C) m :=
  pushChains U (.homeo (homeoGroup.toHomeo f)) (exists_splits_vertex f) m

theorem vertexChains_one (m : ℕ) (y : Chains (U.labels C) m) : vertexChains U C 1 m y = y :=
  congr(ModuleCat.Hom.hom ($(push_eq_id (U := U) (C := C) (h := .homeo (homeoGroup.toHomeo 1))
    rfl (exists_splits_vertex 1)).f m) y)

theorem vertexChains_mul (f g : (homeoGroup X) _⦋0⦌) (m : ℕ) (y : Chains (U.labels C) m) :
    vertexChains U C (f * g) m y = vertexChains U C f m (vertexChains U C g m y) :=
  congr(ModuleCat.Hom.hom ($(push_comp_push (U := U) (C := C) (C' := C) (C'' := C)
    (h := .homeo (homeoGroup.toHomeo g)) (h' := .homeo (homeoGroup.toHomeo f))
    (h'' := .homeo (homeoGroup.toHomeo (f * g))) rfl (exists_splits_vertex g)
      (exists_splits_vertex f) (exists_splits_vertex (f * g))).f m) y).symm

/-- The blob diagrams in a region, as blob diagrams. -/
def regionIncl (m : ℕ) (p : WithTop (Region S X)) :
    (regionChains U C).X m p →ₗ[K] Chains (U.labels C) m :=
  tupleIncl labelsBelow_mono res_mem_labelsBelow m p

theorem regionIncl_injective (m : ℕ) (p : WithTop (Region S X)) :
    Function.Injective (regionIncl U C m p) :=
  tupleIncl_injective _ _ m p

theorem regionIncl_res (m : ℕ) {p q : WithTop (Region S X)} (h : p ≤ q)
    (x : (regionChains U C).X m p) :
    regionIncl U C m q ((regionChains U C).res m h x) = regionIncl U C m p x :=
  tupleIncl_res _ _ m h x

/-- The image of the blob diagrams in a region under a homeomorphism that fixes the boundary. -/
def pushVertex (m : ℕ) {f : (homeoGroup X) _⦋0⦌} {a b : WithTop (Region S X)}
    (h : Region.move S X f a ≤ b) : (regionChains U C).X m a →ₗ[K] (regionChains U C).X m b :=
  (regionChains U C).res m h ∘ₗ
    (glueChains U (.homeo (homeoGroup.toHomeo f)) (exists_splits_vertex f)).app m a

theorem regionIncl_pushVertex (m : ℕ) {f : (homeoGroup X) _⦋0⦌} {a b : WithTop (Region S X)}
    (h : Region.move S X f a ≤ b) (x : (regionChains U C).X m a) :
    regionIncl U C m b (pushVertex U C m h x) = vertexChains U C f m (regionIncl U C m a x) :=
  regionIncl_res U C m h _

/-- The homeomorphisms that fix the boundary act on the blob diagrams of the regions. -/
def chainsAction : (regionChains U C).Action (Region.move S X) where
  push := pushVertex U C
  push_one m a b h h' x := regionIncl_injective U C m b <| by
    rw [regionIncl_pushVertex, vertexChains_one, regionIncl_res]
  push_push m f g a b c h h' h'' x := regionIncl_injective U C m c <| by
    rw [regionIncl_pushVertex, regionIncl_pushVertex, regionIncl_pushVertex, vertexChains_mul]
  d_push m f a b h x := ((regionChains U C).d_res m h _).trans (congrArg _
    ((glueChains U (.homeo (homeoGroup.toHomeo f)) (exists_splits_vertex f)).d_app m a x))

/-- The induced action on the blob diagrams modulo degenerate ones. -/
def classesAction : (regionClasses U C).Action (Region.move S X) :=
  (chainsAction U C).quotient fun m _ _ _ h _ hx => degenerateChains_mono U C h m
    (pushChains_mem_degenerate (exists_splits_vertex _) _ m _ hx)

variable {C} in
theorem glue_mem_regionsIn {W : Manifold (n + 1)} {h : GluingSequence X W}
    {C' : Set (S.Field W.boundary)} (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C') :
    ∀ a ∈ regionsIn C, Region.glue h a ∈ regionsIn C' := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, hw, hwC⟩ := hC v.field hv
  exact ⟨v.push hw, hwC, (Region.glue_coe hw).symm⟩

theorem interiorHom_move (f : (homeoGroup X) _⦋0⦌) (a : WithTop (Region S X)) :
    Region.interiorHom S X (Region.move S X f a) =
      homeoGroup.member f default '' Region.interiorHom S X a := by
  induction a using WithTop.recTopCoe with
  | top => exact ((homeoGroup.member f default).surjective.range_eq ▸ Set.image_univ).symm
  | coe v =>
    exact (congrArg _ (Region.glue_coe (S.splits_homeo _ _))).trans (Region.interior_push _)

section Inner

variable {r : Region S X} {g : X.Homeo X} {e : ∀ b : Blob X, b.ball.Homeo b.ball}
  (h : r.IsInner g e)
include h

theorem push_of_isInner {b : Blob X} (hb : b ∈ r.blobs) :
    b.push (GluingSequence.homeo g).isPart_proj = b :=
  (Blob.push_eq_iff _).2 ⟨e b, funext (h.map_apply b hb)⟩

theorem push_le_of_isInner : r.push (S.splits_homeo g r.field) ≤ r := by
  have hr : (r.push (S.splits_homeo g r.field)).blobs = r.blobs := by
    ext c
    refine Finset.mem_map.trans ⟨?_, fun hc => ⟨c, hc, push_of_isInner h hc⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact Eq.subst (motive := (· ∈ r.blobs)) (push_of_isInner h hb).symm hb
  change r.IsInside (r.push (S.splits_homeo g r.field)).blobs (S.map g r.field)
  rw [hr]
  exact h.isInside (le_refl r) subset_rfl

end Inner

section Inner

variable {r : Region S X} {f : (homeoGroup X) _⦋1⦌} (hf : f ∈ supportedIn (op ⦋1⦌) r.interior)
  (h0 : vertex (n := op ⦋1⦌) 0 f = 1)
include hf h0

/-- A homeomorphism inside a region maps the region to itself. -/
theorem move_le_of_mem_supportedIn :
    Region.move S X (vertex (n := op ⦋1⦌) 1 f) r ≤ r := by
  obtain ⟨e, h⟩ := Region.exists_isInner (g := homeoGroup.toHomeo (vertex (n := op ⦋1⦌) 1 f))
    hf h0 (vertex_apply 1 f default)
  exact (Region.glue_coe (S.splits_homeo _ _)).trans_le
    (WithTop.coe_le_coe.2 (push_le_of_isInner h))

/-- A homeomorphism inside a region acts trivially on the diagrams in the region modulo degenerate
ones. -/
theorem push_of_mem_supportedIn (m : ℕ)
    (h : Region.move S X (vertex (n := op ⦋1⦌) 1 f) r ≤ r) (x : (regionClasses U C).X m r) :
    (classesAction U C).push m h x = x := by
  obtain ⟨e, h'⟩ := Region.exists_isInner (g := homeoGroup.toHomeo (vertex (n := op ⦋1⦌) 1 f))
    hf h0 (vertex_apply 1 f default)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (Submodule.Quotient.eq _).2 (neg_mem_iff.1 ?_)
  rw [neg_sub]
  refine sub_mem_degenerateChains h' (T := vertexChains U C (vertex (n := op ⦋1⦌) 1 f) m)
    (fun z hz => degenerateChains_mono U C h m
      (pushChains_mem_degenerate (exists_splits_vertex _) _ m z hz)) (fun B x v hB hx => ?_) y.2
  have hB' : B.trans (pushEmb (.homeo (homeoGroup.toHomeo (vertex (n := op ⦋1⦌) 1 f)))) = B :=
    DFunLike.ext _ _ fun i => push_of_isInner h' (hB (Finset.mem_map_of_mem B (Finset.mem_univ i)))
  refine (pushChains_gen (exists_splits_vertex _) hx (S.splits_homeo _ x)).trans ?_
  rw [hB']
  rfl

end Inner

/-- The homeomorphisms that fix the boundary act on the blob diagrams of the regions modulo
degenerate ones; the families that are the identity outside a region do not matter there. -/
def regionAction : RegionAction (Region.move S X) (regionClasses U C) :=
  homeoAction (Region.interiorHom S X) interiorHom_move (classesAction U C)
    (fun {b f} hf h0 => by
      induction b using WithTop.recTopCoe with
      | top => exact le_top
      | coe r => exact move_le_of_mem_supportedIn hf h0)
    (fun m b f hf h0 h x => by
      induction b using WithTop.recTopCoe with
      | top =>
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact (Submodule.Quotient.eq _).2 trivial
      | coe r => exact push_of_mem_supportedIn U C hf h0 m h x)

end FurtherProofs.BlobAction

end

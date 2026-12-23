/-
The images of regions under homeomorphisms and gluings.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.RegionInteriors
import Canon.Lemmas.StatementNotions.PLBlobs.Push
import Mathlib.Order.WithBot

/-!
# The images of regions under gluings

A region of `X` gives a region of every manifold `W` that is obtained from `X` by gluing, if its
field can be glued.

## Main definitions

* `PLBlob.Region.push v hw`: the image of the region `v`, with the glued field.
* `PLBlob.Region.glue h`: the map of the preorders of regions; regions whose fields cannot be glued
  are sent to the largest element.
-/

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X W Z : Manifold (n + 1)} {h : GluingSequence X W}

namespace SystemOfFields

variable {V : Finset (Blob X)} {x y : S.Field X} {w w' : S.Field W}

theorem IsCut.push_map (hx : S.IsCut V x) (hw : S.Splits h w x) :
    S.IsCut (V.map (Blob.pushEmb h.isPart_proj).toEmbedding) w :=
  hx.push hw fun _ hb => Finset.mem_map.1 hb

theorem IsChange.push (hxy : S.IsChange V x y) (hV : IsAntichain (· ≤ ·) (V : Set (Blob X)))
    (hw : S.Splits h w x) (hw' : S.Splits h w' y) :
    S.IsChange (V.map (Blob.pushEmb h.isPart_proj).toEmbedding) w w' := by
  induction hxy generalizing w' with
  | refl => exact hw.eq hw' ▸ .refl
  | @tail y z _ hyz ih =>
    obtain ⟨hy, a, ha, e, rfl⟩ := hyz
    obtain ⟨u, hu, -⟩ := S.exists_splits h hw' (bd_replace a e y)
    exact (ih hu).tail ⟨hy.push_map hu, _, Finset.mem_map_of_mem _ ha, _,
      (replace_push h.isPart_proj hy ⟨ha, fun _ hb hba => (hV.eq hb ha hba).ge⟩ e (hy.push_map hu)
        (Finset.mem_map_of_mem _ ha) (hu.sameOutside hw' (bd_replace a e y).symm)
          hu.restricts_proj hw'.restricts_proj).symm⟩

end SystemOfFields

namespace Region

variable {v v' : Region S X} {Q : Finset (Blob X)} {x : S.Field X} {w w' y : S.Field W}

theorem eq_of_blobs_eq (h : v.blobs = v'.blobs) (h' : v.field = v'.field) : v = v' := by
  cases v
  cases v'
  cases h
  cases h'
  rfl

/-- The image of a region under a gluing, with the glued field. -/
def push (v : Region S X) (hw : S.Splits h w v.field) : Region S W where
  blobs := v.blobs.map (Blob.pushEmb h.isPart_proj).toEmbedding
  isAntichain := by
    rw [Finset.coe_map]
    exact v.isAntichain.image_relEmbedding (Blob.pushEmb h.isPart_proj)
  field := w
  isCut := v.isCut.push_map hw

theorem IsInside.push (hx : v.IsInside Q x) (hw : S.Splits h w v.field) (hy : S.Splits h y x) :
    (v.push hw).IsInside (Q.map (Blob.pushEmb h.isPart_proj).toEmbedding) y := by
  classical
  refine ⟨fun b hb => ?_, ?_, hx.2.2.push v.isAntichain hy hw⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    obtain ⟨d, hd, had⟩ := hx.1 a ha
    exact ⟨_, Finset.mem_map_of_mem _ hd, (Blob.pushEmb _).monotone had⟩
  · have := hx.2.1.push_map hy
    rwa [Finset.map_union] at this

theorem blobs_push_push {h' : GluingSequence W Z} {z : S.Field Z} (hw : S.Splits h w v.field)
    (hz : S.Splits h' z w) : ((v.push hw).push hz).blobs =
      v.blobs.map (Blob.pushEmb (h'.isPart_proj.comp h.isPart_proj)).toEmbedding :=
  (Finset.map_map _ _ _).trans (congrArg v.blobs.map (DFunLike.ext _ _
    (Blob.push_push h'.isPart_proj h.isPart_proj)))

variable (h) in
open Classical in
/-- The image of a region under a gluing, or the largest element if its field cannot be glued. -/
def glueAux (v : Region S X) : WithTop (Region S W) :=
  if hv : ∃ w, S.Splits h w v.field then (v.push hv.choose_spec : Region S W) else ⊤

theorem glueAux_eq (hw : S.Splits h w v.field) : glueAux h v = (v.push hw : Region S W) := by
  have hv : ∃ w, S.Splits h w v.field := ⟨w, hw⟩
  obtain rfl := hv.choose_spec.eq hw
  exact dif_pos hv

theorem glueAux_eq_top (hv : ¬∃ w, S.Splits h w v.field) : glueAux h v = ⊤ := dif_neg hv

variable (h) in
/-- The images of regions under a gluing; the largest element stands for `X`, and for the regions
whose fields cannot be glued. -/
def glue : WithTop (Region S X) →o WithTop (Region S W) where
  toFun := WithTop.recTopCoe ⊤ (glueAux h)
  monotone' p q hpq := by
    induction q using WithTop.recTopCoe with
    | top => exact le_top
    | coe v' =>
      induction p using WithTop.recTopCoe with
      | top => exact absurd hpq (WithTop.not_top_le_coe v')
      | coe v =>
        have hv : v ≤ v' := WithTop.coe_le_coe.1 hpq
        change glueAux h v ≤ glueAux h v'
        by_cases hw : ∃ w, S.Splits h w v'.field
        · obtain ⟨w, hw⟩ := hw
          obtain ⟨w', hw', -⟩ := S.exists_splits h hw (IsInside.bd_eq hv).symm
          rw [glueAux_eq hw, glueAux_eq hw', WithTop.coe_le_coe]
          exact IsInside.push hv hw hw'
        · rw [glueAux_eq_top hw]
          exact le_top

theorem glue_coe (hw : S.Splits h w v.field) : glue (S := S) h v = v.push hw := glueAux_eq hw

theorem glue_coe_eq_top (hv : ¬∃ w, S.Splits h w v.field) : glue (S := S) h v = ⊤ :=
  glueAux_eq_top hv

theorem interior_push (hw : S.Splits h w v.field) :
    (v.push hw).interior = h.proj '' v.interior := by
  have key (b : Blob X) : (b.push h.isPart_proj).map '' (b.push h.isPart_proj).ball.rimᶜ =
      h.proj '' (b.map '' b.ball.rimᶜ) := by
    let e := b.pushHomeo h.isPart_proj
    have he : e '' b.ball.rimᶜ = (b.push h.isPart_proj).ball.rimᶜ := by
      ext x
      refine ⟨?_, fun hx => ⟨e.symm x, fun h' => hx (Manifold.mem_rim_of_homeo e.symm h'),
        e.apply_symm_apply x⟩⟩
      rintro ⟨x, hx, rfl⟩ h'
      exact hx (Manifold.mem_rim_of_homeo e h')
    rw [← he, ← Set.image_comp, ← Set.image_comp]
    exact congrArg (· '' _) (b.map_comp_pushHomeo h.isPart_proj)
  simp only [interior, push, Set.image_iUnion₂, ← key, Finset.mem_map, Set.iUnion_exists,
    Set.biUnion_and', Set.iUnion_iUnion_eq_right]
  rfl

/-- Gluing maps the interior of a region into that of its image. -/
theorem image_interiorHom_subset (p : WithTop (Region S X)) :
    h.proj '' interiorHom S X p ⊆ interiorHom S W (glue h p) := by
  induction p using WithTop.recTopCoe with
  | top => exact Set.subset_univ _
  | coe v =>
    by_cases hw : ∃ w, S.Splits h w v.field
    · obtain ⟨w, hw⟩ := hw
      rw [glue_coe hw]
      exact (interior_push hw).ge
    · rw [glue_coe_eq_top hw]
      exact Set.subset_univ _

end Region

end PLBlob

end

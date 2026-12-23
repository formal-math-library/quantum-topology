import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.GluingSquare
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.TrivialisedGluing
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Torsors glue along gluing squares

A torsor under a flat affine group scheme is a flat affine scheme with an action.  So along a gluing
square over an affine scheme torsors and their maps glue: the action and the division map are glued
from those over the two pieces.

## Main results

* `FurtherNotions.TorsorGluing.IsGluingSquare.glues`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace FurtherNotions.TorsorGluing

variable {B : Scheme.{u}} {Y U D D' : Over B} {j : U ⟶ Y} {i : D ⟶ Y} {v : D' ⟶ U} {l : D' ⟶ D}
  (h : IsGluingSquare v.left l.left j.left i.left)

include h in
/-- Functions glue, for schemes over a base. -/
theorem IsGluingSquare.isPullback_appTop_left {N P Q M : Over B} {n : N ⟶ Y} {a : P ⟶ U}
    {b : Q ⟶ D} {m : M ⟶ D'} {p : P ⟶ N} {q : Q ⟶ N} {m₁ : M ⟶ P} {m₂ : M ⟶ Q} [Flat n.left]
    [IsAffineHom n.left] (hp : IsPullback p a n j) (hq : IsPullback q b n i)
    (hm : IsPullback m₂ m b l) (w : m₁ ≫ p = m₂ ≫ q) :
    IsPullback p.left.appTop q.left.appTop m₁.left.appTop m₂.left.appTop :=
  h.isPullback_appTop (n := n.left) (hp.map (Over.forget B)) (hq.map (Over.forget B))
    (hm.map (Over.forget B)) congr(($w).left)

variable {G : Over B} [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]

omit [GrpObj G] [Flat G.hom] in
theorem isAffineHom_fst (X : Over B) : IsAffineHom (fst X G).left :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom G.hom).flip ‹_›

omit [GrpObj G] [IsAffineHom G.hom] in
theorem flat_fst (X : Over B) : Flat (fst X G).left :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom G.hom).flip ‹_›

attribute [local instance] isAffineHom_fst flat_fst

omit [GrpObj G] [IsAffineHom G.hom] [Flat G.hom] in
/-- Multiplying by the group keeps a square over the base cartesian. -/
theorem isPullback_whiskerRight {N P : Over B} {p : P ⟶ N} {a : P ⟶ U} {n : N ⟶ Y}
    (hp : IsPullback p a n j) : IsPullback (p ▷ G) (fst P G ≫ a) (fst N G ≫ n) j := by
  have h := (isPullback_map_fst p G).paste_vert hp
  rwa [show lift (fst P G ≫ p) (snd P G) = p ▷ G from
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)] at h

omit [IsAffineHom G.hom] [Flat G.hom] in
/-- Maps of torsors are equivariant. -/
theorem act_hom_whiskerRight {f : U ⟶ Y} {P : SchemeTorsor G U} {N : SchemeTorsor G Y}
    (a : MapOver f P N) : P.act ≫ a.hom = a.hom ▷ G ≫ N.act := by
  rw [a.act_hom, show lift (fst P.tot G ≫ a.hom) (snd P.tot G) = a.hom ▷ G from
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]

omit [IsAffineHom G.hom] [Flat G.hom] in
/-- The graph of the action of a torsor is the inverse image of the fibre square. -/
theorem isPullback_shear {P : SchemeTorsor G U} {N : Over B} {p : P.tot ⟶ N} {n : N ⟶ Y}
    (hp : IsPullback p P.proj n j) {s : P.tot ⊗ G ⟶ Limits.pullback n n}
    (h₁ : s ≫ pullback.fst n n = P.act ≫ p) (h₂ : s ≫ pullback.snd n n = fst P.tot G ≫ p) :
    IsPullback s (fst P.tot G ≫ P.proj) (pullback.snd n n ≫ n) j :=
  (IsPullback.of_right (by rw [h₁, hp.w]; exact P.isPullback.paste_horiz hp) h₂
    (IsPullback.of_hasPullback n n)).paste_vert hp

variable [IsAffine Y.left]
include h

/-- Maps of torsors over the two pieces that agree on the common part glue. -/
theorem IsGluingSquare.existsUnique_hom {P : SchemeTorsor G U} {Q : SchemeTorsor G D}
    {M : SchemeTorsor G D'} (eP : MapOver v M P) (eQ : MapOver l M Q) {N₁ N₂ : SchemeTorsor G Y}
    (a₁ : MapOver j P N₁) (b₁ : MapOver i Q N₁) (h₁ : eP.hom ≫ a₁.hom = eQ.hom ≫ b₁.hom)
    (a₂ : MapOver j P N₂) (b₂ : MapOver i Q N₂) (h₂ : eP.hom ≫ a₂.hom = eQ.hom ≫ b₂.hom) :
    ∃! m : N₁ ⟶ N₂, a₁.hom ≫ m.hom = a₂.hom ∧ b₁.hom ≫ m.hom = b₂.hom := by
  have := N₁.flat
  have := N₁.isAffineHom_proj
  have := N₂.isAffineHom_proj
  have : IsAffine N₂.tot.left := isAffine_of_isAffineHom N₂.proj.left
  have H := h.isPullback_appTop_left a₁.isPullback b₁.isPullback eQ.isPullback h₁
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_hom_of_isPullback_appTop H (z := N₂.proj) (n := N₁.proj) h₂
    (by rw [a₂.isPullback.w, a₁.isPullback.w]) (by rw [b₂.isPullback.w, b₁.isPullback.w])
  have : Flat (fst N₁.tot G ≫ N₁.proj).left := by rw [Over.comp_left]; infer_instance
  have : IsAffineHom (fst N₁.tot G ≫ N₁.proj).left := by rw [Over.comp_left]; infer_instance
  refine ⟨⟨r, hr, ?_⟩, ⟨hr₁, hr₂⟩, fun m hm => SchemeTorsor.hom_ext
    (hom_ext_of_isPullback_appTop H (hm.1.trans hr₁.symm) (hm.2.trans hr₂.symm))⟩
  rw [show lift (fst N₁.tot G ≫ r) (snd N₁.tot G) = r ▷ G by
    apply CartesianMonoidalCategory.hom_ext <;> simp]
  refine hom_ext_of_isPullback_appTop (h.isPullback_appTop_left
    (isPullback_whiskerRight a₁.isPullback) (isPullback_whiskerRight b₁.isPullback)
      (isPullback_whiskerRight eQ.isPullback) (m₁ := eP.hom ▷ G) ?_) ?_ ?_
  · rw [← comp_whiskerRight, h₁, comp_whiskerRight]
  · rw [← reassoc_of% act_hom_whiskerRight a₁, hr₁, act_hom_whiskerRight, ← comp_whiskerRight_assoc,
      hr₁]
  · rw [← reassoc_of% act_hom_whiskerRight b₁, hr₂, act_hom_whiskerRight, ← comp_whiskerRight_assoc,
      hr₂]

/-- Torsors over the two pieces with one restriction to the common part glue. -/
theorem IsGluingSquare.exists_torsor [LocallyOfFinitePresentation G.hom] {P : SchemeTorsor G U}
    {Q : SchemeTorsor G D} {M : SchemeTorsor G D'} (eP : MapOver v M P) (eQ : MapOver l M Q) :
    ∃ (N : SchemeTorsor G Y) (a : MapOver j P N) (b : MapOver i Q N),
      eP.hom ≫ a.hom = eQ.hom ≫ b.hom := by
  have := P.flat
  have := P.isAffineHom_proj
  have := Q.flat
  have := Q.isAffineHom_proj
  obtain ⟨N₀, n₀, p₀, q₀, hn, hn', hp₀, hq₀, w₀⟩ := h.exists_isPullback (a := P.proj.left)
    (b := Q.proj.left) (eP.isPullback.map (Over.forget B)) (eQ.isPullback.map (Over.forget B))
  let N : Over B := Over.mk (n₀ ≫ Y.hom)
  let n : N ⟶ Y := Over.homMk n₀
  let p : P.tot ⟶ N := Over.homMk p₀ (by
    change p₀ ≫ n₀ ≫ Y.hom = _
    rw [reassoc_of% hp₀.w, Over.w, Over.w])
  let q : Q.tot ⟶ N := Over.homMk q₀ (by
    change q₀ ≫ n₀ ≫ Y.hom = _
    rw [reassoc_of% hq₀.w, Over.w, Over.w])
  have w : eP.hom ≫ p = eQ.hom ≫ q := Over.OverMorphism.ext w₀
  have hp : IsPullback p P.proj n j := .of_map (Over.forget B) (Over.OverMorphism.ext hp₀.w) hp₀
  have hq : IsPullback q Q.proj n i := .of_map (Over.forget B) (Over.OverMorphism.ext hq₀.w) hq₀
  have : Flat n.left := hn
  have : IsAffineHom n.left := hn'
  have : IsAffine N.left := isAffine_of_isAffineHom n.left
  have : Flat (fst N G ≫ n).left := by rw [Over.comp_left]; infer_instance
  have : IsAffineHom (fst N G ≫ n).left := by rw [Over.comp_left]; infer_instance
  have HG := h.isPullback_appTop_left (isPullback_whiskerRight hp) (isPullback_whiskerRight hq)
    (isPullback_whiskerRight eQ.isPullback) (m₁ := eP.hom ▷ G) (by
      rw [← comp_whiskerRight, w, comp_whiskerRight])
  obtain ⟨act, hact, hactP, hactQ⟩ := exists_hom_of_isPullback_appTop HG (z := n)
    (n := fst N G ≫ n) (c := P.act ≫ p) (d := Q.act ≫ q) (by
      rw [← reassoc_of% act_hom_whiskerRight eP, w, reassoc_of% act_hom_whiskerRight eQ])
    (by rw [Category.assoc, hp.w, reassoc_of% P.act_proj, whiskerRight_fst_assoc, hp.w])
    (by rw [Category.assoc, hq.w, reassoc_of% Q.act_proj, whiskerRight_fst_assoc, hq.w])
  have H := h.isPullback_appTop_left hp hq eQ.isPullback w
  have : Flat (fst (N ⊗ G) G ≫ fst N G ≫ n).left := by rw [Over.comp_left]; infer_instance
  have : IsAffineHom (fst (N ⊗ G) G ≫ fst N G ≫ n).left := by
    rw [Over.comp_left]
    infer_instance
  have HGG := h.isPullback_appTop_left (isPullback_whiskerRight (isPullback_whiskerRight hp))
    (isPullback_whiskerRight (isPullback_whiskerRight hq))
    (isPullback_whiskerRight (isPullback_whiskerRight eQ.isPullback)) (m₁ := eP.hom ▷ G ▷ G) (by
      rw [← comp_whiskerRight, ← comp_whiskerRight, w, comp_whiskerRight, comp_whiskerRight])
  let action : GrpObj.RightAction G N :=
    { act
      assoc := by
        refine hom_ext_of_isPullback_appTop HGG ?_ ?_
        · rw [← comp_whiskerRight_assoc, hactP, comp_whiskerRight_assoc, hactP,
            reassoc_of% P.action.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
            hactP]
        · rw [← comp_whiskerRight_assoc, hactQ, comp_whiskerRight_assoc, hactQ,
            reassoc_of% Q.action.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
            hactQ]
      unit := by
        refine hom_ext_of_isPullback_appTop H ?_ ?_
        · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hactP,
            reassoc_of% P.action.unit, Category.comp_id]
        · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hactQ,
            reassoc_of% Q.action.unit, Category.comp_id] }
  let s : N ⊗ G ⟶ Limits.pullback n n := pullback.lift act (fst N G) hact
  have hs₁ : s ≫ pullback.fst n n = act := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd n n = fst N G := pullback.lift_snd _ _ _
  have hW := (IsPullback.of_hasPullback n n).map (Over.forget B)
  have : Flat (pullback.snd n n).left := MorphismProperty.of_isPullback hW hn
  have : IsAffineHom (pullback.snd n n).left := MorphismProperty.of_isPullback hW hn'
  have : Flat (pullback.snd n n ≫ n).left := by rw [Over.comp_left]; infer_instance
  have : IsAffineHom (pullback.snd n n ≫ n).left := by rw [Over.comp_left]; infer_instance
  have HW := h.isPullback_appTop_left (isPullback_shear hp (s := p ▷ G ≫ s)
    (by rw [Category.assoc, hs₁, hactP]) (by rw [Category.assoc, hs₂, whiskerRight_fst]))
    (isPullback_shear hq (s := q ▷ G ≫ s) (by rw [Category.assoc, hs₁, hactQ])
      (by rw [Category.assoc, hs₂, whiskerRight_fst]))
    (isPullback_whiskerRight eQ.isPullback) (m₁ := eP.hom ▷ G) (by
      rw [← comp_whiskerRight_assoc, w, comp_whiskerRight_assoc])
  have : IsAffine (N ⊗ G).left := isAffine_of_isAffineHom (fst N G).left
  have : IsAffine (Limits.pullback n n).left := isAffine_of_isAffineHom (pullback.snd n n).left
  obtain ⟨r, -, hrP, hrQ⟩ := exists_hom_of_isPullback_appTop HW (z := fst N G ≫ n)
    (n := pullback.snd n n ≫ n) (c := p ▷ G) (d := q ▷ G) (by
      rw [← comp_whiskerRight, w, comp_whiskerRight]) (by rw [Category.assoc, reassoc_of% hs₂])
    (by rw [Category.assoc, reassoc_of% hs₂])
  have hsr : s ≫ r = 𝟙 _ := hom_ext_of_isPullback_appTop HG
    (by rw [← Category.assoc, hrP, Category.comp_id])
    (by rw [← Category.assoc, hrQ, Category.comp_id])
  have hrs : r ≫ s = 𝟙 _ := hom_ext_of_isPullback_appTop HW
    (by rw [← Category.assoc _ r s, hrP, Category.comp_id])
    (by rw [← Category.assoc _ r s, hrQ, Category.comp_id])
  have hpb : IsPullback act (fst N G) n n :=
    .of_iso_pullback ⟨hact⟩ ⟨s, r, hsr, hrs⟩ hs₁ hs₂
  have hsurj : Surjective n.left := ⟨fun y => by
    obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := h.mem_range y
    · obtain ⟨x, rfl⟩ := P.surjective.surj u
      exact ⟨p.left x, congr($(hp₀.w) x)⟩
    · obtain ⟨x, rfl⟩ := Q.surjective.surj u
      exact ⟨q.left x, congr($(hq₀.w) x)⟩⟩
  have hlfp : LocallyOfFinitePresentation n.left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFinitePresentation)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (hpb.map (Over.forget B)).flip
      ⟨⟨hsurj, hn⟩, inferInstanceAs (QuasiCompact n.left)⟩
      (show LocallyOfFinitePresentation (fst N G).left by rw [Over.fst_left]; infer_instance)
  refine ⟨⟨N, n, action, hact, hpb, hn, hsurj, hlfp⟩, ⟨p, hp, ?_⟩, ⟨q, hq, ?_⟩, w⟩
  · exact hactP.symm.trans (congrArg (· ≫ act)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
  · exact hactQ.symm.trans (congrArg (· ≫ act)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))

/-- **Torsors under a flat affine group scheme glue along gluing squares of affine schemes.** -/
theorem IsGluingSquare.glues [LocallyOfFinitePresentation G.hom] : Glues G v l j i :=
  ⟨fun eP eQ => h.exists_torsor eP eQ, fun eP eQ _ _ a₁ b₁ h₁ a₂ b₂ h₂ =>
    h.existsUnique_hom eP eQ a₁ b₁ h₁ a₂ b₂ h₂⟩

end FurtherNotions.TorsorGluing

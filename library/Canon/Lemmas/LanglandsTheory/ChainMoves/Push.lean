import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic

/-!
# Moves along morphisms of chains

A morphism of chains to a part pulls a section at a node of the lifted node to a section at the
node of the part, and the move between two sections to the move between their inverse images. So
the loops of the steps of a chain are those of the chains of one step to which it maps.

## Main results

* `LanglandsTheory.ChainMoves.pushSection`: the inverse image of a section along a morphism.
* `LanglandsTheory.ChainMoves.IsMove.push`: moves go to moves.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement
open scoped MonObj

namespace LanglandsTheory.ChainMoves

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : ChainPoint.{u, w} X G}
  (f : ChainPoint.Hom A B) {n m N : ChainNode B.operation}

/-- The map of the disc of a node of the part to that of its lift. -/
abbrev pushMap (n : ChainNode B.operation) : Disc B n ⟶ Disc A (n.lift f.operation) :=
  functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n)

/-- Restriction commutes with the maps to lifts. -/
theorem discMap_pushMap (h : n ≤ N) :
    discMap h ≫ pushMap f n = pushMap f N ≫ discMap (ChainNode.lift_monotone f.operation h) :=
  (ChainPoint.functionsTestHom_comp
      (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) (ChainNode.discHom B.disjoint h)
      (ChainNode.discHom A.disjoint (ChainNode.lift_monotone f.operation h) ≫
        ChainPoint.liftDiscHom f.operation f.map f.points_eq N)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
    (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm

variable {s : Disc A (n.lift f.operation) ⟶ (A.torsor (n.lift f.operation)).tot}
  (hs : s ≫ (A.torsor (n.lift f.operation)).proj = 𝟙 _)

/-- The inverse image of a section at a lifted node. -/
def pushSection : Disc B n ⟶ (B.torsor n).tot :=
  (f.torsor n).isPullback.lift (pushMap f n ≫ s) (𝟙 _)
    (by rw [Category.id_comp, Category.assoc, hs]; exact Category.comp_id _)

/-- It is a section. -/
theorem pushSection_proj : pushSection f hs ≫ (B.torsor n).proj = 𝟙 _ :=
  (f.torsor n).isPullback.lift_snd _ _ _

/-- It goes to the section. -/
theorem pushSection_torsor : pushSection f hs ≫ (f.torsor n).hom = pushMap f n ≫ s :=
  (f.torsor n).isPullback.lift_fst _ _ _

/-- Reading a section on a smaller disc commutes with inverse images. -/
theorem sectionAt_pushSection (h : n ≤ N) :
    sectionAt h (pushSection f hs) (pushSection_proj f hs) ≫ (f.torsor N).hom =
      pushMap f N ≫ sectionAt (ChainNode.lift_monotone f.operation h) s hs := by
  apply (A.restrict (ChainNode.lift_monotone f.operation h)).isPullback.hom_ext
  · rw [Category.assoc, ← f.naturality h, ← Category.assoc, sectionAt_restrict, Category.assoc,
      pushSection_torsor, ← Category.assoc, discMap_pushMap, Category.assoc, Category.assoc,
      sectionAt_restrict]
  · rw [Category.assoc, (f.torsor N).isPullback.w, ← Category.assoc, sectionAt_proj,
      Category.id_comp, Category.assoc, sectionAt_proj]
    exact (Category.comp_id _).symm

variable {t : Disc A (m.lift f.operation) ⟶ (A.torsor (m.lift f.operation)).tot}
  {ht : t ≫ (A.torsor (m.lift f.operation)).proj = 𝟙 _} {hn : n ≤ N} {hm : m ≤ N}
  {b : Disc A (N.lift f.operation) ⟶ G}

/-- **Moves go to moves along morphisms of chains.** -/
theorem IsMove.push
    (h : IsMove (ChainNode.lift_monotone f.operation hn) (ChainNode.lift_monotone f.operation hm)
      hs ht b) :
    IsMove hn hm (pushSection_proj f hs) (pushSection_proj f ht) (pushMap f N ≫ b) := by
  rw [IsMove] at h ⊢
  apply (f.torsor N).isPullback.hom_ext
  · rw [Category.assoc, (f.torsor N).act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
      sectionAt_pushSection, sectionAt_pushSection, ← comp_lift_assoc, h]
  · rw [act_proj_eq_id N (sectionAt_proj _ _ _), sectionAt_proj]

end LanglandsTheory.ChainMoves

end

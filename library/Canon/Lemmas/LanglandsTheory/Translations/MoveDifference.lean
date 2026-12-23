import Canon.Lemmas.LanglandsTheory.ChainMoves.Push
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures

/-!
# Moves of two chains with one image

Inverse images of sections along composites are inverse images of inverse images, and they
determine the sections when the discs correspond.  Two chains over one chain whose sections at one
node have one inverse image have moves to another node that differ by a point on the disc of that
node: so loops of chains with isomorphic images differ by arcs.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.Translations.comp_section`: sections along a composite.
* `LanglandsTheory.Translations.eq_of_pushSection_eq`: sections from their inverse images.
* `LanglandsTheory.Translations.exists_moves_differ`: the moves differ by a point on the disc.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement
open LanglandsTheory.ChainMoves
open scoped MonObj

namespace LanglandsTheory.Translations

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A A' B C : ChainPoint.{u, w} X G}

/-- **Sections along a composite**: through the intermediate chain. -/
theorem comp_section (f : A ⟶ B) (g : B ⟶ C) {n : ChainNode C.operation}
    {t : Disc C n ⟶ (C.torsor n).tot}
    {s : Disc B (n.lift g.operation) ⟶ (B.torsor (n.lift g.operation)).tot}
    {s₀ : Disc A ((n.lift g.operation).lift f.operation) ⟶
      (A.torsor ((n.lift g.operation).lift f.operation)).tot}
    {s₁ : Disc A (n.lift (f ≫ g).operation) ⟶ (A.torsor (n.lift (f ≫ g).operation)).tot}
    (hg : t ≫ (g.torsor n).hom = pushMap g n ≫ s)
    (hf : s ≫ (f.torsor (n.lift g.operation)).hom = pushMap f (n.lift g.operation) ≫ s₀)
    (le : n.lift (f ≫ g).operation ≤ (n.lift g.operation).lift f.operation)
    (hA : s₀ ≫ (A.restrict le).hom = discMap le ≫ s₁) :
    t ≫ ((f ≫ g).torsor n).hom = pushMap (f ≫ g) n ≫ s₁ := by
  have e : (pushMap g n ≫ pushMap f (n.lift g.operation)) ≫ discMap le = pushMap (f ≫ g) n :=
    (congrArg (· ≫ discMap le) (ChainPoint.functionsTestHom_comp _ _
      (ChainPoint.liftDiscHom f.operation f.map f.points_eq _ ≫
        ChainPoint.liftDiscHom g.operation g.map g.points_eq n) rfl)).trans
      (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))
  change t ≫ ((g.torsor n).hom ≫ (f.torsor (n.lift g.operation)).hom) ≫ (A.restrict le).hom = _
  refine (Eq.trans ?_ (congrArg (· ≫ s₁) e))
  rw [← Category.assoc, ← Category.assoc, hg, Category.assoc (pushMap g n), hf, Category.assoc,
    Category.assoc]
  exact (congrArg (fun z => pushMap g n ≫ pushMap f (n.lift g.operation) ≫ z) hA).trans
    (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm)

/-- **Inverse images determine sections** when the discs correspond. -/
theorem eq_of_pushSection_eq (f : ChainPoint.Hom A B) {n : ChainNode B.operation}
    (d : n.disc B.points ⟶ (n.lift f.operation).disc A.points) (hd : f.map ≫ d.map = 𝟙 _)
    {s s' : Disc A (n.lift f.operation) ⟶ (A.torsor (n.lift f.operation)).tot}
    (hs : s ≫ (A.torsor (n.lift f.operation)).proj = 𝟙 _)
    (hs' : s' ≫ (A.torsor (n.lift f.operation)).proj = 𝟙 _)
    (h : pushSection f hs = pushSection f hs') : s = s' := by
  have hinv : functionsTestHom X d ≫ pushMap f n = 𝟙 _ :=
    (ChainPoint.functionsTestHom_comp (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) d
      (𝟙 _) hd).trans (by
        rw [functionsTestHom, CategoryTheory.Functor.map_id]
        exact PuncturedDiscData.testHom_id _)
  have h' := congrArg (fun σ => functionsTestHom X d ≫ σ ≫ (f.torsor n).hom) h
  simp only [pushSection_torsor, ← Category.assoc] at h'
  simpa [hinv] using h'

variable (F : ChainPoint.Hom A C) (F' : ChainPoint.Hom A' C) {n m N : ChainNode C.operation}
  {hn : n ≤ N} {hm : m ≤ N}
  {s : Disc A (n.lift F.operation) ⟶ (A.torsor (n.lift F.operation)).tot}
  {hs : s ≫ (A.torsor (n.lift F.operation)).proj = 𝟙 _}
  {t : Disc A (m.lift F.operation) ⟶ (A.torsor (m.lift F.operation)).tot}
  {ht : t ≫ (A.torsor (m.lift F.operation)).proj = 𝟙 _}
  {s' : Disc A' (n.lift F'.operation) ⟶ (A'.torsor (n.lift F'.operation)).tot}
  {hs' : s' ≫ (A'.torsor (n.lift F'.operation)).proj = 𝟙 _}
  {t' : Disc A' (m.lift F'.operation) ⟶ (A'.torsor (m.lift F'.operation)).tot}
  {ht' : t' ≫ (A'.torsor (m.lift F'.operation)).proj = 𝟙 _}
  {b : Disc A (N.lift F.operation) ⟶ G} {b' : Disc A' (N.lift F'.operation) ⟶ G}

/-- **The moves of two chains with one image differ by a point on the disc.** -/
theorem exists_moves_differ (hstart : pushSection F hs = pushSection F' hs')
    (h : IsMove (ChainNode.lift_monotone F.operation hn) (ChainNode.lift_monotone F.operation hm)
      hs ht b)
    (h' : IsMove (ChainNode.lift_monotone F'.operation hn)
      (ChainNode.lift_monotone F'.operation hm) hs' ht' b') :
    ∃ a : Disc C m ⟶ G,
      pushMap F N ≫ b = (pushMap F' N ≫ b') * (discMap hm ≫ a) := by
  obtain ⟨a, ha, -⟩ := existsUnique_isMove (le_refl m) (le_refl m) (pushSection_proj F' ht')
    (pushSection_proj F ht)
  have key : ∀ (q : Disc C m ⟶ (C.torsor m).tot) (hq : q ≫ (C.torsor m).proj = 𝟙 _),
      sectionAt (le_refl m) q hq = q := fun q hq => (eq_sectionAt _ _ _ hq (by
    rw [show (C.restrict (le_refl m)).hom = 𝟙 _ from C.restrict_refl m, Category.comp_id,
      discMap, ChainPoint.Sanity.functionsTestHom_eq_id _ rfl, Category.id_comp])).symm
  rw [IsMove, key, key] at ha
  have h₁ := (h'.push F' (hn := hn) (hm := hm)).act_right a
  have h₂ := h.push F (hn := hn) (hm := hm)
  refine ⟨a, ?_⟩
  obtain ⟨c, -, hc⟩ := existsUnique_isMove hn hm (pushSection_proj F hs) (pushSection_proj F ht)
  refine (hc _ h₂).trans (hc _ ?_).symm
  simp only [IsMove] at h₁ ⊢
  simp only [ha] at h₁
  simp only [hstart]
  exact h₁

end LanglandsTheory.Translations

end

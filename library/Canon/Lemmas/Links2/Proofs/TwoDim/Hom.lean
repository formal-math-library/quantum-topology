import Canon.Lemmas.Links2.Proofs.TwoDim.Pieces

/-!
# The classes of the discs and the pairs of pants

The bordism category of the proofs is equivalent to the official one. The equivalence sends the
classes of the discs and of the pairs of pants to the official classes, once the circle of the
proofs is identified with the official circle and two circles with two official circles.

## Main results

* `Published2.Links.TwoDim.circleIso`: the identification of the circles.
* `Published2.Links.TwoDim.circleIso_comp_map_pantsMulHom`, `circleIso_comp_map_pantsComulHom`: the
  two pairs of pants.
* `Published2.Links.TwoDim.circleIso_comp_map_discToHom`, `ε_comp_map_discFromHom`: the two discs.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff
open BordismB.ClosedOrientedManifold (ofOther isoOfDiffeo)

noncomputable section

namespace Published2.Links.TwoDim

open Bordism

/-- The official circle is the circle of the proofs in the official bordism category. -/
def circleIso : BordismB.circle ≅ (toOfficial 1).obj Canon.Bord.circle :=
  isoOfDiffeo circleRefl preserves_circleRefl

/-- Renaming the two ends of a bordism changes its class by the classes of the two renamings. -/
theorem isoOfDiffeo_comp_mk_renameEnds {X Y : Canon.ClosedOrientedManifold 1}
    {M N : BordismB.ClosedOrientedManifold 1}
    {f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (ofOther X).carrier}
    (hf : M.orientation.Preserves (ofOther X).orientation f)
    {g : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (ofOther Y).carrier}
    (hg : N.orientation.Preserves (ofOther Y).orientation g) (W : BordismB M N) :
    (isoOfDiffeo f hf).hom ≫ (BordismB.Hom.mk (renameEnds f hf g hg W) : ofOther X ⟶ ofOther Y) =
      (BordismB.Hom.mk W : M ⟶ N) ≫ (isoOfDiffeo g hg).hom := by
  have h : (BordismB.Hom.mk (renameEnds f hf g hg W) : ofOther X ⟶ ofOther Y) =
      ((isoOfDiffeo f hf).inv ≫ (BordismB.Hom.mk W : M ⟶ N)) ≫ (isoOfDiffeo g hg).hom :=
    (BordismB.Hom.mk_comp_ofDiffeo _ g hg).symm.trans (congrArg (fun k => BordismB.Hom.comp k _)
      (BordismB.Hom.ofDiffeo_comp_mk W f.symm hf.diffeomorph_symm).symm)
  rw [h, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The disc** from the circle to the empty manifold has the official class. -/
theorem circleIso_comp_map_discToHom :
    circleIso.hom ≫ (toOfficial 1).map Canon.TQFT.discToHom =
      BordismB.Hom.mk BordismB.cap ≫ ε (toOfficial 1) :=
  (congrArg (circleIso.hom ≫ ·) (BordismB.Hom.mk_eq_mk official_discTo_equiv)).trans
    (isoOfDiffeo_comp_mk_renameEnds preserves_circleRefl preserves_emptyRefl BordismB.cap)

/-- **The disc** from the empty manifold to the circle has the official class. -/
theorem ε_comp_map_discFromHom :
    ε (toOfficial 1) ≫ (toOfficial 1).map Canon.TQFT.discFromHom =
      BordismB.Hom.mk BordismB.disc ≫ circleIso.hom :=
  (congrArg (ε (toOfficial 1) ≫ ·) (BordismB.Hom.mk_eq_mk official_discFrom_equiv)).trans
    (isoOfDiffeo_comp_mk_renameEnds preserves_emptyRefl preserves_circleRefl BordismB.disc)

/-- The two identifications of a pair of circles agree. -/
theorem circleIso_tensor_comp_μ :
    (circleIso.hom ⊗ₘ circleIso.hom) ≫ μ (toOfficial 1) Canon.Bord.circle Canon.Bord.circle =
      (isoOfDiffeo circlesRefl preserves_circlesRefl).hom := by
  refine (congrArg (· ≫ μ (toOfficial 1) Canon.Bord.circle Canon.Bord.circle)
    (BordismB.Hom.ofDiffeo_tensor_ofDiffeo circleRefl preserves_circleRefl circleRefl
      preserves_circleRefl)).trans ((BordismB.Hom.ofDiffeo_comp_ofDiffeo _ _ _ _).trans ?_)
  refine BordismB.Hom.ofDiffeo_congr _ _ ?_
  rintro (x | x) <;> rfl

/-- **The pair of pants** from two circles to one has the official class. -/
theorem circleIso_comp_map_pantsMulHom :
    (circleIso.hom ⊗ₘ circleIso.hom) ≫ μ (toOfficial 1) Canon.Bord.circle Canon.Bord.circle ≫
        (toOfficial 1).map Canon.TQFT.pantsMulHom =
      BordismB.Hom.mk BordismB.pants ≫ circleIso.hom := by
  rw [← Category.assoc, circleIso_tensor_comp_μ]
  exact (congrArg ((isoOfDiffeo circlesRefl preserves_circlesRefl).hom ≫ ·)
    (BordismB.Hom.mk_eq_mk official_pantsMul_equiv)).trans
    (isoOfDiffeo_comp_mk_renameEnds preserves_circlesRefl preserves_circleRefl BordismB.pants)

/-- **The pair of pants** from one circle to two has the official class. -/
theorem circleIso_comp_map_pantsComulHom :
    circleIso.hom ≫ (toOfficial 1).map Canon.TQFT.pantsComulHom =
      BordismB.Hom.mk BordismB.copants ≫ (circleIso.hom ⊗ₘ circleIso.hom) ≫
        μ (toOfficial 1) Canon.Bord.circle Canon.Bord.circle := by
  rw [circleIso_tensor_comp_μ]
  exact (congrArg (circleIso.hom ≫ ·) (BordismB.Hom.mk_eq_mk official_pantsComul_equiv)).trans
    (isoOfDiffeo_comp_mk_renameEnds preserves_circleRefl preserves_circlesRefl BordismB.copants)

end Published2.Links.TwoDim

import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Shift
import Canon.Published2.Decalage.Projection
import Canon.Published2.GammaSpace.Bar

/-!
# The bar construction of a Γ-space

The proofs on invertible field theories use the bar construction of a Γ-space `G`, its path object
with the projection to it, and the maps of the slices `G⟨1⟩ × Δ[1]` to its diagonal.  They agree
with the official bar construction, its décalage at the last vertex and the official map of the
suspension to the classifying space, for all Γ-spaces.

## Main results

* `Published2.Links.GammaSpace.bar_eq`: the bar construction.
* `Published2.Links.GammaSpace.pathObject_eq`, `Published2.Links.GammaSpace.proj_eq`: the path
  object and its projection.
* `Published2.Links.GammaSpace.slice_eq`: the slice maps.
-/

open CategoryTheory CobordismProgram HigherCat

namespace Published2.Links.GammaSpace

variable (G : SegalGamma ⥤ SSet.{0})

/-- The bar construction of the proofs is the official one. -/
theorem bar_eq : Segal.bar G = GammaSpace.bar G := rfl

/-- Adding a last vertex to a simplex in the sense of the proofs is the official shift functor. -/
theorem shift_eq_shiftLast : Segal.shift = Decalage.shiftLast := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun m n f => ?_
  refine Segal.shift_hom_ext (fun i => ?_) ?_
  · refine (Segal.shiftHom_castSucc f i).trans ?_
    change _ = Fin.rev ((Decalage.shift.map (SimplexCategory.rev.map f)).toOrderHom i.castSucc.rev)
    rw [Fin.rev_castSucc]
    change _ = Fin.rev (Fin.rev (f.toOrderHom i.rev.rev)).succ
    rw [Fin.rev_succ, Fin.rev_rev, Fin.rev_rev]
  · refine (Segal.shiftHom_last f).trans ?_
    change _ = Fin.rev
      ((Decalage.shift.map (SimplexCategory.rev.map f)).toOrderHom (Fin.last _).rev)
    rw [Fin.rev_last]
    exact (Fin.rev_zero _).symm

/-- The path object of the bar construction is its décalage at the last vertex. -/
theorem pathObject_eq :
    Segal.pathObject G = (Decalage.decLast _).obj (GammaSpace.bar G) :=
  congrArg (fun F => F.op ⋙ GammaSpace.bar G) shift_eq_shiftLast

/-- The projection of the path object is that of the décalage. -/
theorem proj_eq : Segal.proj G =
    eqToHom (pathObject_eq G) ≫ (Decalage.projLast _).app (GammaSpace.bar G) := by
  refine NatTrans.ext (funext fun n => ?_)
  rw [NatTrans.comp_app, eqToHom_app]
  refine Eq.trans (congrArg (fun g => (GammaSpace.bar G).map (Quiver.Hom.op g)) ?_)
    (Category.id_comp (((Decalage.projLast _).app (GammaSpace.bar G)).app n)).symm
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    (Fin.succAbove_last_apply i).symm))

/-- The slice maps of the proofs are the official map of the suspension of `G⟨1⟩` to the classifying
space, on the cylinder of which the suspension is a quotient. -/
theorem slice_eq : Segal.slice G = Limits.pushout.inl _ _ ≫ GammaSpace.suspension G :=
  (Limits.pushout.inl_desc _ _ _).symm

end Published2.Links.GammaSpace

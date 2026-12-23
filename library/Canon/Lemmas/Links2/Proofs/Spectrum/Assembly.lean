/-
The assembly map of an infinite loop space in the proofs and the official one.
-/
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Map
import Canon.Lemmas.Links2.Proofs.Spectrum.SphereLevels
import Canon.Published2.Spectrum.Assembly

/-!
# The assembly map

Both assembly maps go from the spectrum of the Γ-space of an infinite loop space to the spectrum of
the infinite loop spaces of the smash products with spheres.  In the proofs the spheres are cubes
modulo their boundaries, officially they are smash powers of the circle.  The isomorphism of the two
spectra of infinite loop spaces carries the official assembly map to that of the proofs.

## Main results

* `Published2.Links.SphereLevels.smashIso_pointAt`: the points of the two smash products.
* `Published2.Links.SphereLevels.assembly_comp_spectrumIso`: the assembly maps.
-/

open CategoryTheory Limits CobordismProgram CobordismProgram.Assembly SequentialSpectrum
open Published2.SpherePoints Published2.SpectrumFamilies

noncomputable section

namespace Published2.Links.SphereLevels

variable (E : SequentialSpectrum.{0})

/-- The isomorphism of the two smash products keeps the point that an element of the simplicial
sphere makes of a point of the spectrum and a point of the simplex. -/
theorem smashIso_pointAt : ∀ (n : ℕ) {k : SimplexCategoryᵒᵖ}
    (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)) (t : Simplex k) {q : ℕ} (x : E.space q),
    Hom.app (smashIso n E).hom q (pointAt E n a t x) = assembly.pointFun E n q k t (x, a)
  | 0, k, a, t, q, x => by
    induction a using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg (sphereMk E 0 q x) (Subsingleton.elim _ _)
  | n + 1, k, a, t, q, x => by
    let a : Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1) := a
    refine (congrArg (Hom.app (smashIso (n + 1) E).hom q) (pointAt_succ a)).trans ?_
    show SphereSmash.joinFun E n q (Hom.app (smashIso n E).hom q (pointAt E n (indexPair a).1 t x),
      indexTime (indexPair a).2 t) = assembly.pointFun E (n + 1) q k t (x, a)
    rw [smashIso_pointAt n]
    by_cases h : a = 0
    · have h' := (indexPair_eq_zero_iff a).1.1 h
      rw [assembly.pointFun, if_pos h', assembly.pointFun, if_pos (by exact h)]
      exact SphereSmash.joinFun_eq_base E n (Or.inl rfl)
    · have h' := mt (indexPair_eq_zero_iff a).1.2 h
      rw [assembly.pointFun, if_neg h', assembly.pointFun, if_neg (by exact h)]
      rfl

/-- **The assembly maps agree**: the isomorphism of the two spectra of infinite loop spaces carries
the official assembly map to that of the proofs. -/
theorem assembly_comp_spectrumIso :
    Published2.Spectrum.assembly E ≫ (spectrumIso E).hom = CobordismProgram.assembly E := by
  refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
  ext k ⟨a⟩
  cases a with
  | none => exact congrArg (fun f => f.app k PUnit.unit) ((spectrumIso E).hom.base n)
  | some y =>
    obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
    change (infiniteLoop.map (smashIso n E).hom).app k (diagonal _ k
        ((infiniteLoop.map (points E n k)).app k ((colimit.ι (loopSystem _) q).app k x))) =
      assembly.levelFun E n k ((colimit.ι (loopSystem (assembly.wedge E n k)) q).app k x)
    rw [infiniteLoop_map_ι, diagonal_ι, infiniteLoop_map_ι, assembly.levelFun_ι]
    refine congrArg ((colimit.ι (loopSystem (CobordismProgram.sphereSmash E n)) q).app k) ?_
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    refine GenLoop.ext _ _ fun v => ?_
    obtain ⟨⟨y, a⟩, h⟩ := Quot.exists_rep ((TopCat.toSSetObjEquiv _ k x z).1 v)
    change Hom.app (smashIso n E).hom q (value (Simplex k) _ q
        (Hom.app (points E n k) q ((TopCat.toSSetObjEquiv _ k x z).1 v), z)) =
      assembly.point E n q k (z, (TopCat.toSSetObjEquiv _ k x z).1 v)
    rw [← h]
    exact smashIso_pointAt E n a z y

end Published2.Links.SphereLevels

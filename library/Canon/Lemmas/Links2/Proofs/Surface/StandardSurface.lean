import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.AdmissibleRepresents
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Lemmas.Links2.Proofs.Handlebody.ReferenceBody
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.RoundedRegion
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Published2.StandardSurface

/-!
# The standard closed oriented surface of genus `g`

The proofs use the boundary of a rounded handlebody of genus `g`, the surface
`Canon.HandlebodyProfile.Surface g`, oriented by its collar in the standard handlebody,
`Canon.StandardCollar.surface g`.  An orientation-preserving diffeomorphism carries the official
standard surface to it, and extends to the handlebodies which the two surfaces bound.

## Main results

* `Published2.Links.Surface.exists_homeomorph_handlebody`: the surfaces with their handlebodies.
* `Published2.Links.Surface.exists_diffeomorph_standardSurface`: the oriented surfaces.
-/

open Set
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.Surface

open BordismB.ClosedOrientedManifold (ofOther)
open Canon.HandlebodyProfile (roundedRegion)
open Canon.RegularFunction (incl isEmbedding_incl toFun_incl)
open Manifold3 (smoothHandlebody)
open _root_.Surface (standard)

/-- The standard surface lies in the smooth standard handlebody. -/
theorem standard_subset (g : ℕ) : standard g ⊆ smoothHandlebody g := fun _ h => le_of_eq h

/-- **The standard surfaces with the handlebodies that they bound**: a homeomorphism of the smooth
standard handlebody of genus `g` onto the rounded handlebody of the proofs restricts to a
homeomorphism of the standard surface onto the surface of the proofs. -/
theorem exists_homeomorph_handlebody (g : ℕ) :
    ∃ (E : smoothHandlebody g ≃ₜ roundedRegion g)
      (e : standard g ≃ₜ Canon.HandlebodyProfile.Surface g),
      ∀ x, (E (inclusion (standard_subset g) x) : EuclideanSpace ℝ (Fin 3)) = incl (e x) := by
  obtain ⟨a, -⟩ := Manifold3.exists_homeomorph_smoothHandlebody_handlebody g
  obtain ⟨b⟩ := Bridge.nonempty_handlebody_homeomorph_standardHandlebody g
  obtain ⟨c⟩ := Canon.HandlebodyProfile.nonempty_homeomorph_standardHandlebody g
  let E := (a.trans b).trans c.symm
  have hE : ∀ x : smoothHandlebody g, (x : EuclideanSpace ℝ (Fin 3)) ∈ standard g ↔
      Canon.HandlebodyProfile.rounded g (E x) = 0 := fun x => by
    have h := Handlebody.mem_frontier_iff (Manifold3.isCompact_smoothHandlebody g).isClosed
      (Canon.HandlebodyProfile.isClosed_roundedRegion g) E x
    rwa [Manifold3.frontier_smoothHandlebody, Canon.HandlebodyProfile.frontier_roundedRegion] at h
  refine ⟨E,
    { toFun := fun x => ⟨E (inclusion (standard_subset g) x), (hE _).1 x.2⟩
      invFun := fun y => ⟨E.symm ⟨incl y, (toFun_incl y).ge⟩,
        (hE _).2 (by rw [E.apply_symm_apply]; exact toFun_incl y)⟩
      left_inv := fun x => Subtype.ext
        (congrArg Subtype.val (E.symm_apply_apply (inclusion (standard_subset g) x)) :)
      right_inv := fun y =>
        isEmbedding_incl.injective (congrArg Subtype.val (E.apply_symm_apply ⟨incl y, _⟩) :)
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun x => rfl⟩
  · exact isEmbedding_incl.continuous_iff.2
      (continuous_subtype_val.comp
        (E.continuous.comp (continuous_inclusion (standard_subset g))) :)
  · exact (continuous_subtype_val.comp (E.symm.continuous.comp
      (isEmbedding_incl.continuous.subtype_mk _))).subtype_mk _

/-- Let `E` be a homeomorphism of the handlebodies which restricts to `e` on the surfaces.  A
homeomorphism of the surfaces which is isotopic to `e` extends to the handlebodies too. -/
theorem exists_homeomorph_handlebody_of_isotopic {g : ℕ}
    {E : smoothHandlebody g ≃ₜ roundedRegion g}
    {e f : standard g ≃ₜ Canon.HandlebodyProfile.Surface g}
    (hE : ∀ x, (E (inclusion (standard_subset g) x) : EuclideanSpace ℝ (Fin 3)) = incl (e x))
    (hef : e.IsotopicB f) :
    ∃ F : smoothHandlebody g ≃ₜ roundedRegion g,
      ∀ x, (F (inclusion (standard_subset g) x) : EuclideanSpace ℝ (Fin 3)) = incl (f x) := by
  obtain ⟨h, hh, h0, h1⟩ := Canon.exists_family_of_isotopicB hef
  obtain ⟨a, ha⟩ := Manifold3.exists_homeomorph_smoothHandlebody_handlebody g
  let S : Set (smoothHandlebody g) := Subtype.val ⁻¹' standard g
  let j : S ≃ₜ standard g :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨inclusion (standard_subset g) x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨ψ, hψ, -⟩ := BorderedFloer.exists_homeomorph_extend_handlebody a (S := S)
    (fun x => by rw [← ha, Manifold3.frontier_smoothHandlebody]; rfl)
    (fun t => ((j.trans (h t)).trans e.symm).trans j.symm)
    (j.symm.continuous.comp (e.symm.continuous.comp
      (hh.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd)))))
    (fun x => by simp [h0])
  refine ⟨ψ.trans E, fun x => ?_⟩
  have hx : ψ (inclusion (standard_subset g) x) =
      inclusion (standard_subset g) (e.symm (h 1 x)) := hψ (j.symm x)
  rw [Homeomorph.trans_apply, hx, hE, e.apply_symm_apply, h1]

/-- **The standard surfaces of genus `g` agree**: an orientation-preserving diffeomorphism carries
the official standard surface of genus `g` to the closed oriented surface of the proofs, and extends
to a homeomorphism of the handlebodies that they bound. -/
theorem exists_diffeomorph_standardSurface (g : ℕ) :
    ∃ (e : (standardSurface g).carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯
        (ofOther (Canon.StandardCollar.surface g)).carrier)
      (E : smoothHandlebody g ≃ₜ roundedRegion g),
      (standardSurface g).orientation.Preserves
        (ofOther (Canon.StandardCollar.surface g)).orientation e ∧
      ∀ x, (E (inclusion (standard_subset g) x) : EuclideanSpace ℝ (Fin 3)) = incl (e x) := by
  obtain ⟨E₀, e₀, h₀⟩ := exists_homeomorph_handlebody g
  have : CompactSpace (standard g) :=
    isCompact_iff_compactSpace.1 (_root_.Surface.isCompact_standard g)
  obtain ⟨e, he⟩ := Canon.exists_diffeomorph_areIsotopic e₀
  obtain ⟨E, hE⟩ := exists_homeomorph_handlebody_of_isotopic h₀ he.isotopicB
  have : ConnectedSpace (standard g) := isConnected_iff_connectedSpace.1
    (_root_.Surface.StandardModel.isPathConnected_carrier g).isConnected
  let o := _root_.Surface.standardOrientation g
  let o' := Manifold.Orientation.ofOther (Canon.StandardCollar.orientation g)
  rcases o.preserves_or_neg_of_diffeomorph o' e with ho | ho
  · exact ⟨e, E, ho, hE⟩
  -- otherwise start with the reflection which exchanges the two sheets of the surface
  have hR : ∀ q, q ∈ smoothHandlebody g ↔
      _root_.Surface.coordFlip ![false, false, true] q ∈ smoothHandlebody g := fun q =>
    sub_nonpos.symm.trans ((iff_of_eq (congrArg (· ≤ 0)
      (_root_.Surface.defect_coordFlip g rfl q).symm)).trans sub_nonpos)
  let m : standard g ≃ₘ⟮𝓡 2, 𝓡 2⟯ standard g :=
    ⟨(_root_.Surface.standardMirror g).toEquiv, _root_.Surface.contMDiff_standardMirror g,
      _root_.Surface.contMDiff_standardMirror_symm g⟩
  have hm : o.Preserves (-o) m := _root_.Surface.reverses_standardMirror g
  have ho' : (-o).Preserves o' e :=
    Manifold.Orientation.preserves_neg_neg_iff.1 (by rwa [Manifold.Orientation.neg_neg])
  exact ⟨m.trans e, ((_root_.Surface.coordFlip ![false, false, true]).toHomeomorph.subtype
    hR).trans E, ho'.comp hm (e.mdifferentiable (by simp)) (m.mdifferentiable (by simp)),
    fun x => hE (m x)⟩

end Published2.Links.Surface

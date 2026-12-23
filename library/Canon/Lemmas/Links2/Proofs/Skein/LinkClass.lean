/-
The isotopy classes of framed links given by curves with vector fields and by annuli.
-/
import Canon.Bridge.Proofs.Skein.ClassEquiv
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.InteriorExtension
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorTriples

/-!
# Isotopy classes of framed links

In the proofs a framed link consists of closed curves with vector fields along them, and it may
touch the boundary of the manifold; officially it is a union of closed annuli in the interior.  In
every oriented three-manifold, with or without boundary and corners, the isotopy classes of the two
kinds of framed links are in bijection: a link in the interior goes to the annuli that thicken it
along its vector fields, and annuli go to their core curves with the vectors across them.

## Main definitions and results

* `Published2.Links.LinkClass.linkClassEquiv`: the bijection of the isotopy classes.
* `Published2.Links.LinkClass.linkClassEquiv_mk`: it thickens the links in the interior.
* `Published2.Links.LinkClass.exists_isIsotopic_isInterior`: there is such a link in every class.
* `Published2.Links.LinkClass.linkClassEquiv_symm_mk`: its inverse takes cores and widths.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.LinkClass

open Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The class of the thickening of a framed link does not change along an isotopy through the
interior. -/
theorem isInteriorInvariant_linkClass :
    Canon.FramedLink.IsInteriorInvariant
      (Skein.OtherBridge.linkClass : Canon.FramedLink I M → Skein.LinkClass I M) :=
  fun _ _ e r Φ hΦ hint h0 h1 =>
    linkClass_eq_of_family e r Φ hΦ.1 (fun u _ => hΦ.2 u) (fun i u _ t => hint i (u, t)) h0 h1

/-- Every framed link is isotopic to one that does not meet the boundary. -/
theorem exists_isIsotopic_isInterior (L : Canon.FramedLink I M) :
    ∃ L' : Canon.FramedLink I M, L.IsIsotopic L' ∧ IsInterior L' := by
  obtain ⟨g, hg, hint⟩ := Canon.exists_inward_family (I := I) L.isCompact_image
  refine ⟨_, hg.isIsotopic_map L, fun x hx => ?_⟩
  rw [Canon.FramedLink.image_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hint 1 one_ne_zero y hy

/-- The official class of a class of curves with vector fields: that of the thickening of the links
of the class that lie in the interior. -/
def thickenClass : Canon.LinkClass I M → Skein.LinkClass I M :=
  Quotient.lift isInteriorInvariant_linkClass.exists_extension.choose
    isInteriorInvariant_linkClass.exists_extension.choose_spec.1

/-- For a framed link in the interior it is the class of the thickening. -/
theorem thickenClass_mk {L : Canon.FramedLink I M} (hL : IsInterior L) :
    thickenClass (Canon.LinkClass.mk L) = linkClass L :=
  isInteriorInvariant_linkClass.exists_extension.choose_spec.2 L fun i t =>
    hL _ (L.proj_band_mem_image i t)

/-- In an oriented three-manifold the class of cores and widths of the thickening of a link in the
interior is the class of the link. -/
theorem otherClass_linkClass_of_isInterior (o : Canon.ManifoldOrientation I M)
    (hE : Module.finrank ℝ E = 3) {L : Canon.FramedLink I M} (hL : IsInterior L) :
    otherClass o hE (linkClass L) = Canon.LinkClass.mk L := by
  obtain ⟨b, hb⟩ := exists_isGermOf hL
  rw [linkClass_eq_germClass hb, otherClass_germClass o hE hb.1]
  exact Quotient.sound (.rel _ _ (Canon.FramedLink.IsotopyStep.of_band_eq (Equiv.refl _)
    (fun _ => false) fun i t => (hb.2 i t).symm))

/-- **The isotopy classes of framed links.**  In every oriented three-manifold, with or without
boundary and corners, the isotopy classes of framed links given by closed curves with vector fields
correspond to the official isotopy classes, of unions of annuli in the interior. -/
def linkClassEquiv (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) :
    Canon.LinkClass I M ≃ Skein.LinkClass I M where
  toFun := thickenClass
  invFun := otherClass o.toOther hE
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h L =>
      obtain ⟨L', h, hL'⟩ := exists_isIsotopic_isInterior L
      have e : Quotient.mk _ L = Canon.LinkClass.mk L' := Quotient.sound h
      rw [e, thickenClass_mk hL', otherClass_linkClass_of_isInterior o.toOther hE hL']
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h K =>
      obtain ⟨n, b, hb, hK⟩ := K.exists_bands
      obtain ⟨h, hg⟩ := exists_isGermOf_of_isBandGerm hb.isBandGerm
      have e : linkClass ⟨n, _, h⟩ = Quotient.mk (Skein.FramedLink.isotopySetoid I M) K :=
        (linkClass_eq_germClass hg).trans (germClass_eq_of_isBandFamily hb K hK)
      rw [← e, otherClass_linkClass_of_isInterior o.toOther hE hg.isInterior,
        thickenClass_mk hg.isInterior]

variable (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)

/-- The bijection sends the class of a framed link in the interior to the class of the annuli that
thicken it along its vector fields. -/
theorem linkClassEquiv_mk {L : Canon.FramedLink I M} (hL : IsInterior L) :
    linkClassEquiv o hE (Canon.LinkClass.mk L) = linkClass L :=
  thickenClass_mk hL

/-- The inverse of the bijection sends the class of a union of annuli to the class of their core
curves, framed by the vectors across the annuli. -/
theorem linkClassEquiv_symm_mk {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b)
    (K : Skein.FramedLink I M) (hK : (K : Set M) = Skein.bandSet b) :
    (linkClassEquiv o hE).symm (Quotient.mk (Skein.FramedLink.isotopySetoid I M) K) =
      Canon.LinkClass.mk (bandLink hb.isBandGerm) :=
  otherClass_mk o.toOther hE hb K hK

end Published2.Links.LinkClass

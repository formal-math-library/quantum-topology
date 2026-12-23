import Canon.Bridge.Proofs.Export.TQFT.ClassModTwo
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Lemmas.Links2.Proofs.Topology.LoopRepresents
import Canon.Lemmas.Skein.ModTwoGrading
import Canon.Published2.ModTwoHomology.LinkClass

/-!
# The class modulo two of a framed link

The proofs write the first homology group modulo two as the largest quotient of exponent two of the
fundamental group, `Canon.Skein.SquareQuotient`, and officially it is the image
`Skein.ModTwoClass` of the fundamental group in the functions on its characters to the signs. These
groups are isomorphic, and the isomorphism carries the degree `Canon.Skein.modTwoDegree` of a framed
link to the official class `Published2.ModTwoHomology.linkClass`.

## Main results

* `Published2.Links.FramedLink.squareQuotientEquiv`: the isomorphism of the two groups.
* `Published2.Links.FramedLink.squareQuotientEquiv_modTwoDegree`: the classes of a framed link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open Canon.Skein (SquareQuotient squareClass squareClass_surjective modTwoDegree)
open _root_.Skein (ModTwoClass)

variable {M : Type*} [TopologicalSpace M] (x : M)

/-- The homomorphism from the largest quotient of exponent two of the fundamental group to the
official first homology group modulo two. -/
def squareQuotientHom : SquareQuotient (FundamentalGroup M x) →* ModTwoClass M x :=
  squareClass.liftOfSurjective squareClass_surjective
    ⟨ModTwoClass.of, Canon.Skein.squareClass_ker_le fun _ => MonoidHom.mem_ker.2
      ((map_mul _ _ _).trans (_root_.Skein.ModTwoClass.mul_self _))⟩

/-- The homomorphism sends classes of loops to classes of loops. -/
theorem squareQuotientHom_squareClass (g : FundamentalGroup M x) :
    squareQuotientHom x (squareClass g) = ModTwoClass.of g :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g

/-- The largest quotient of exponent two of the fundamental group is the official first homology
group modulo two. -/
def squareQuotientEquiv : SquareQuotient (FundamentalGroup M x) ≃* ModTwoClass M x :=
  MulEquiv.ofBijective (squareQuotientHom x) <| by
    constructor
    · intro a b h
      obtain ⟨g, rfl⟩ := squareClass_surjective a
      obtain ⟨g', rfl⟩ := squareClass_surjective b
      rw [squareQuotientHom_squareClass, squareQuotientHom_squareClass] at h
      exact Export.eq_of_forall_character Canon.Skein.squareQuotient_mul_self fun β =>
        congrFun (congrArg Subtype.val h) (β.comp squareClass)
    · rintro ⟨_, g, rfl⟩
      exact ⟨squareClass g, squareQuotientHom_squareClass x g⟩

/-- The isomorphism sends classes of loops to classes of loops. -/
theorem squareQuotientEquiv_squareClass (g : FundamentalGroup M x) :
    squareQuotientEquiv x (squareClass g) = ModTwoClass.of g :=
  squareQuotientHom_squareClass x g

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PathConnectedSpace M]

/-- **The classes modulo two agree**: if annuli thicken a framed link, then the official class of
the annuli corresponds to the degree of the link in the proofs. -/
theorem squareQuotientEquiv_modTwoDegree {K : _root_.Skein.FramedLink I M}
    {L : Canon.FramedLink I M} (h : Thickens K L) :
    squareQuotientEquiv x (modTwoDegree x L) = Published2.ModTwoHomology.linkClass x K := by
  obtain ⟨b, hb, hK, hL⟩ := h
  obtain ⟨g, hg⟩ := Canon.Skein.exists_loopRepresents_curve L x
  have hc : ∀ i s, hb.coreLoop i (Circle.exp (2 * Real.pi * s)) = L.curve i s := fun i s =>
    (hb.coreLoop_exp i s).trans (congrArg Bundle.TotalSpace.proj (hL i s))
  have hg' : ∀ i, FundamentalGroup.RepresentsLoop (g i) (hb.coreLoop i) := fun i =>
    (Topology.loopRepresents_iff_representsLoop (hc i)).1 (hg i)
  have hcores := _root_.Skein.FramedLink.hasCores_coreLoop hb hK
  obtain ⟨n, c, γ, hc', hγ, h⟩ := Classical.choose_spec (p := fun v => ∃ (n : ℕ)
    (c : Fin n → C(Circle, M)) (γ : Fin n → FundamentalGroup M x), K.HasCores c ∧
      (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) ∧ ∏ i, ModTwoClass.of (γ i) = v)
    ⟨_, _, _, g, hcores, hg', rfl⟩
  rw [Canon.Skein.modTwoDegree_eq_prod L g hg, map_prod]
  simp only [squareQuotientEquiv_squareClass]
  exact (_root_.Skein.SkeinModule.prod_modTwoClassOf_eq x hcores hg').trans
    ((_root_.Skein.SkeinModule.prod_modTwoClassOf_eq x hc' hγ).symm.trans h)

end Published2.Links.FramedLink

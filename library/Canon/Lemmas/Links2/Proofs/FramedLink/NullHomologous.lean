import Canon.Lemmas.Skein.LinkingSign.Bridge
import Canon.Lemmas.Skein.LinkingSign.Class
import Canon.Lemmas.Skein.LinkingSign.ClassTransport
import Canon.Lemmas.Skein.ModTwoGrading
import Canon.Published2.ModTwoHomology.LinkClass

/-!
# Framed links that are null-homologous modulo two

The proofs call a framed link null-homologous modulo two, `Skein.FramedLink.IsNull`, if every
transport of paths with values in `{1, -1}` has the product `1` over the centre lines of the bands
that sweep out the link. This says that the official class `Published2.ModTwoHomology.linkClass` of
the link is trivial.

## Main results

* `Published2.Links.FramedLink.linkClass_eq_modTwoClass`: the official class is the class that
  grades the skein module.
* `Published2.Links.FramedLink.isNull_iff`: a framed link is null-homologous modulo two exactly when
  its official class is trivial.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open _root_.Skein (ModTwoClass)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]

/-- The official class modulo two of a framed link is the class that grades the skein module. -/
theorem linkClass_eq_modTwoClass (x : M) (L : _root_.Skein.FramedLink I M) :
    Published2.ModTwoHomology.linkClass x L = L.modTwoClass x := by
  obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
  obtain ⟨_, _, _, hc', hγ', h⟩ := Classical.choose_spec (p := fun v => ∃ (n : ℕ)
    (c : Fin n → C(Circle, M)) (γ : Fin n → FundamentalGroup M x), L.HasCores c ∧
      (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) ∧ ∏ i, ModTwoClass.of (γ i) = v)
    ⟨_, n, c, γ, hc, hγ, rfl⟩
  exact h.symm.trans (_root_.Skein.SkeinModule.prod_modTwoClassOf_eq x hc' hγ')

/-- **Null-homologous framed links**: a framed link in a connected manifold is null-homologous
modulo two in the sense of the proofs exactly when its official class modulo two is trivial. -/
theorem isNull_iff (x : M) (L : _root_.Skein.FramedLink I M) :
    L.IsNull ↔ Published2.ModTwoHomology.linkClass x L = 1 := by
  rw [linkClass_eq_modTwoClass, L.modTwoClass_eq_one_iff_isNull]

end Published2.Links.FramedLink

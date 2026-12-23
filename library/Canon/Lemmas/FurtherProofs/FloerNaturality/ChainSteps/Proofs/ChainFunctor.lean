/-
The functor of steps of the Floer complexes of a based manifold.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.ComplexSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.Functor

/-!
# The functor of steps of the Floer complexes

When the Floer complexes over each side of a based manifold are identified, they are those of a
functor of steps to the homotopy category: diffeomorphisms act by the tautological isomorphisms, and
bends by the isomorphisms of a class which is natural under diffeomorphisms and has a member for
every bend off the basepoint.

## Main definitions

* `FurtherProofs.FloerNaturality.IsChainBendClass`: the classes of isomorphisms for bends.
* `FurtherProofs.FloerNaturality.ComplexSystem.steps`: the functor of steps.
* `FurtherProofs.FloerNaturality.ComplexSystem.vertexIso`: the complex at a vertex is that of its
  side.

## Main results

* `FurtherProofs.FloerNaturality.ComplexSystem.isLocal_steps`: diffeomorphisms at rest near the
  boundary of a side act trivially.
* `FurtherProofs.FloerNaturality.ComplexSystem.isNatural_steps`: the functor is natural.
-/

open CategoryTheory Metric Set FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The isomorphisms `m` with `E B n n' m`, each attached to a set `B` of the manifold, are natural
under diffeomorphisms isotopic to the identity, and for every bend off the basepoint there is one
attached to its ball, from a vertex over the old side to one over the new side up to a
diffeomorphism at rest off the ball. -/
structure IsChainBendClass (E : Set X.carrier → ∀ n n' : FloerVertex X f s,
    (vertexComplex n ≅ vertexComplex n') → Prop) : Prop where
  push {B : Set X.carrier} {n n' : FloerVertex X f s} {m : vertexComplex n ≅ vertexComplex n'}
    {d : BasedDiffeomorphism X X} (hs : d.PushesForward s s) : d.IsIsotopicToId → E B n n' m →
      E (d.toDiffeomorph '' B) (n.push d hs) (n'.push d hs) (pushComplexIso hs m)
  exists_of_isBendIn {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3} :
    IsBendIn ψ U.carrier V.carrier → X.basepoint ∉ ψ.source →
      ∃ (n n' : FloerVertex X f s) (m : vertexComplex n ≅ vertexComplex n')
        (d : BasedDiffeomorphism X X), n.side = U ∧ n'.side.image d = V ∧
        E (ψ.symm '' closedBall 0 128) n n' m ∧ d.IsIsotopicToId ∧
        ∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, d y = y

namespace ComplexSystem

variable (S : ComplexSystem X f s) {E : Set X.carrier → ∀ n n' : FloerVertex X f s,
  (vertexComplex n ≅ vertexComplex n') → Prop} (hE : IsChainBendClass E)

/-- **The functor of steps of the Floer complexes.** -/
def steps : SideFunctor X (VariableComplex.{0, 0} (ZMod 2)) where
  obj U := vertexComplex (vertexOver f s U)
  carry {U V} d hd h := S.carry (pushesForward_of_isIsotopicToId hd s) (image_side_vertexOver h)
  carry_trans {U V W} d e c hd he hc hU hV h hW := S.carry_trans _ _ _ h (image_side_vertexOver hU)
    (image_side_vertexOver hV) (image_side_vertexOver hW)
  IsBend {U V} ψ φ := ∃ (n n' : FloerVertex X f s) (m : vertexComplex n ≅ vertexComplex n')
    (d : BasedDiffeomorphism X X) (hs : d.PushesForward s s) (hU : n.side = U)
    (hV : n'.side.image d = V),
      E (ψ.symm '' closedBall 0 128) n n' m ∧ d.IsIsotopicToId ∧
      (∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, d y = y) ∧
      φ = (S.iso _ n ((side_vertexOver U).trans hU.symm) ≪≫ m) ≪≫
        S.carry hs (hV.trans (side_vertexOver V).symm)
  exists_isBend {U V ψ} hψ hw := by
    obtain ⟨n, n', m, d, hU, hV, hm, hd, hr⟩ := hE.exists_of_isBendIn hψ hw
    exact ⟨_, n, n', m, d, pushesForward_of_isIsotopicToId hd s, hU, hV, hm, hd, hr, rfl⟩

/-- The complex at a vertex is that of its side. -/
def vertexIso (n : FloerVertex X f s) : vertexComplex n ≅ (S.steps hE).obj n.side :=
  S.iso _ _ (side_vertexOver n.side).symm

/-- Diffeomorphisms at rest near the boundary of a side act trivially. -/
theorem isLocal_steps : (S.steps hE).IsLocal where
  carry_of_germ d hd U h hU := by
    have hs := pushesForward_of_isIsotopicToId hd s
    set n := vertexOver f s U
    have hn : n.side = U := side_vertexOver U
    have hfix : ∀ p, d (n.diagram.inclusion p) = n.diagram.inclusion p := fun p =>
      (hU _ (hn ▸ range_inclusion_eq_frontier n ▸ mem_range_self p)).self_of_nhds
    have hlow : d.toDiffeomorph '' n.diagram.lowerBody = n.diagram.lowerBody := by
      rw [← closure_side, hn]
      exact (d.toDiffeomorph.toHomeomorph.image_closure _).trans (congrArg closure h)
    have himg : n.IsImage (BasedDiffeomorphism.id X) (n.push d hs) :=
      isImage_congr hlow (image_id _) hfix (n.isImage_push hs)
    have hside : n.side = (n.push d hs).side := by
      rw [side_push, hn]
      exact BasedSide.ext h.symm
    have h₁ : pushComplex n hs = S.iso n (n.push d hs) hside := by
      rw [pushComplex_eq, ← S.tautologicalIso_eq n (n.push d hs) (IsSideIsotopy.id _) himg hside]
      exact tautologicalIso_congr _ _ _ _ hfix
    have h₂ : S.carry hs ((side_push n d hs).symm.trans hside.symm) = Iso.refl _ := by
      rw [carry, h₁, S.iso_trans, S.iso_self]
    exact h₂

/-- **Diffeomorphisms joined to the identity by diffeomorphisms that keep a side** act trivially on
it. -/
theorem carry_steps_of_keep {U : BasedSide X} {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.carrier => Ψ q.1 q.2)
    (h0 : ∀ x, Ψ 0 x = x) (hU : ∀ t, (Ψ t).toDiffeomorph '' U.carrier = U.carrier)
    (hd : (Ψ 1).IsIsotopicToId) : (S.steps hE).carry (Ψ 1) hd (hU 1) = Iso.refl _ := by
  set n := vertexOver f s U
  have hn : n.side = U := side_vertexOver U
  have hiso : IsSideIsotopy n.diagram.lowerBody Ψ := ⟨hΨ, h0, fun t => by
    rw [← closure_side, hn]
    exact ((Ψ t).toDiffeomorph.toHomeomorph.image_closure _).trans (congrArg closure (hU t))⟩
  exact (S.carry_eq_iso hiso (pushesForward_of_isIsotopicToId hd s)
    (image_side_vertexOver (hU 1)) rfl).trans (S.iso_self n)

/-- **The isomorphisms of a bend are conjugate** to those of the carried bend. -/
theorem isBend_steps_carry {U V U' V' : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}
    {φ : (S.steps hE).obj U ≅ (S.steps hE).obj V} (hφ : (S.steps hE).IsBend ψ φ)
    (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (hU : d.toDiffeomorph '' U'.carrier = U.carrier)
    (hV : d.toDiffeomorph '' V'.carrier = V.carrier) :
    (S.steps hE).IsBend (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ)
      ((S.steps hE).carry d hd hU ≪≫ φ ≪≫ ((S.steps hE).carry d hd hV).symm) := by
  obtain ⟨n, n', m, e, hs, hnU, hnV, hm, he, her, rfl⟩ := hφ
  have hds := pushesForward_of_isIsotopicToId hd s
  have hi := isIsotopicToId_inv hd
  have his := pushesForward_of_isIsotopicToId hi s
  have hdi : ∀ x, d (d.inv x) = x := d.apply_inv_apply
  have hid : ∀ x, d.inv (d x) = x := d.inv_apply_apply
  have hback : ∀ k : FloerVertex X f s, (k.push d.inv his).side.image d = k.side := fun k => by
    rw [side_push, ← side_image_comp]
    exact BasedSide.ext ((image_congr fun x _ => hdi x).trans (image_id _))
  have hU' : (n.push d.inv his).side = U' := by
    rw [side_push, hnU]
    refine BasedSide.ext ?_
    show d.inv.toDiffeomorph '' U.carrier = _
    rw [← hU, image_image]
    exact (image_congr fun x _ => hid x).trans (image_id _)
  set c := d.inv.comp (e.comp d.inv.inv) with hc
  have hcs : c.PushesForward s s := pushesForward_of_isIsotopicToId (he.conj d.inv) s
  have hV' : (n'.push d.inv his).side.image c = V' := by
    have h1 : (n'.push d.inv his).side.image c = V.image d.inv := by
      rw [hc, side_image_comp, side_image_comp, show d.inv.inv = d from
        BasedDiffeomorphism.ext fun _ => rfl, hback, hnV]
    rw [h1]
    refine BasedSide.ext ?_
    show d.inv.toDiffeomorph '' V.carrier = _
    rw [← hV, image_image]
    exact (image_congr fun x _ => hid x).trans (image_id _)
  have hball : (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ).symm ''
      closedBall 0 128 = d.inv.toDiffeomorph '' (ψ.symm '' closedBall 0 128) :=
    image_comp d.inv.toDiffeomorph ψ.symm _
  refine ⟨n.push d.inv his, n'.push d.inv his, pushComplexIso his m, c, hcs, hU', hV',
    hball ▸ hE.push his hi hm, he.conj d.inv, fun x hx => ?_, ?_⟩
  · have hx' : d x ∉ ψ.symm '' closedBall 0 128 := fun h =>
      hx (hball ▸ ⟨d x, h, hid x⟩)
    filter_upwards [(d.toDiffeomorph.contMDiff.continuous.tendsto x).eventually (her _ hx')]
      with y hy
    exact (congrArg d.inv hy).trans (hid y)
  · exact trans_trans_symm_eq (S.carry_trans_conj his hds hdi hs hcs (fun x => hdi _) m
      (image_side_vertexOver hU) (image_side_vertexOver hV) ((side_vertexOver U).trans hnU.symm)
      (hnV.trans (side_vertexOver V).symm) ((side_vertexOver U').trans hU'.symm)
      (hV'.trans (side_vertexOver V').symm) (hback n) (hback n'))

/-- **The functor of steps is natural.** -/
theorem isNatural_steps : (S.steps hE).IsNatural where
  carry_of_keep hΨ h0 hU hd := S.carry_steps_of_keep hE hΨ h0 hU hd
  isBend_restr _ _ hφ _ _ _ := hφ
  isBend_carry _ _ hφ d hd hU hV := S.isBend_steps_carry hE hφ d hd hU hV

end ComplexSystem

end FurtherProofs.FloerNaturality

end

/-
The functor of steps of the Floer groups of a based manifold.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Isotopies
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.Continuity.SurfaceRelation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.NaturalFunctor
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.SideSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.SideVertex.Proofs.VertexOfSide
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The functor of steps of the Floer groups

When the Floer groups over each side of a based manifold are identified, the groups are those of a
functor of steps: diffeomorphisms act by the tautological maps, and bends by the isomorphisms of a
class which is natural under diffeomorphisms and has a member for every bend off the basepoint.

## Main definitions

* `FurtherProofs.FloerNaturality.IsBendClass`: the classes of isomorphisms for bends.
* `FurtherProofs.FloerNaturality.SideSystem.steps`: the functor of steps.
* `FurtherProofs.FloerNaturality.SideSystem.vertexIso`: the group of a vertex is that of its side.

## Main results

* `FurtherProofs.FloerNaturality.SideSystem.isLocal_steps`: diffeomorphisms at rest near the
  boundary of a side act trivially.
* `FurtherProofs.FloerNaturality.SideSystem.isNatural_steps`: the functor is natural.
-/

open CategoryTheory Metric Set FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Polynomial Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The isomorphisms `m` with `E B n n' m`, each attached to a set `B` of the manifold, are natural
under diffeomorphisms isotopic to the identity, and for every bend off the basepoint there is one
attached to its ball, from a vertex over the old side to one over the new side up to a diffeomorphism
at rest off the ball. -/
structure IsBendClass (E : Set X.carrier → ∀ n n' : FloerVertex X f s,
    (n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop) : Prop where
  push {B : Set X.carrier} {n n' : FloerVertex X f s}
    {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup} {d : BasedDiffeomorphism X X}
    (hs : d.PushesForward s s) : d.IsIsotopicToId → E B n n' m →
      E (d.toDiffeomorph '' B) (n.push d hs) (n'.push d hs) (FloerVertex.pushIso hs m)
  exists_of_isBendIn {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3} :
    IsBendIn ψ U.carrier V.carrier → X.basepoint ∉ ψ.source →
      ∃ (n n' : FloerVertex X f s) (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
        (d : BasedDiffeomorphism X X), n.side = U ∧ n'.side.image d = V ∧
        E (ψ.symm '' closedBall 0 128) n n' m ∧ d.IsIsotopicToId ∧
        ∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, d y = y

/-- An isomorphism is brought to the other side of an equation. -/
theorem trans_trans_symm_eq {C : Type*} [Category C] {A B D E : C} {a : A ≅ B} {b : B ≅ D}
    {c : E ≅ D} {x : A ≅ E} (h : a ≪≫ b = x ≪≫ c) : a ≪≫ b ≪≫ c.symm = x := by
  rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- A composite in the category of modules. -/
theorem toModuleIso_trans {R : Type*} [Ring R] {A B D : ModuleCat.{0} R} (a : A ≃ₗ[R] B)
    (b : B ≃ₗ[R] D) : LinearEquiv.toModuleIso (X₁ := A) (X₂ := D) (a.trans b) =
      LinearEquiv.toModuleIso (X₁ := A) (X₂ := B) a ≪≫ LinearEquiv.toModuleIso (X₁ := B) (X₂ := D) b :=
  rfl

/-- An equation between composites, in the category of modules. -/
theorem toModuleIso_trans_eq {R : Type*} [Ring R] {A B D E : ModuleCat.{0} R} {a : A ≃ₗ[R] B}
    {b : B ≃ₗ[R] D} {c : E ≃ₗ[R] D} {x : A ≃ₗ[R] E} (h : a.trans b = x.trans c) :
    LinearEquiv.toModuleIso (X₁ := A) (X₂ := B) a ≪≫ LinearEquiv.toModuleIso (X₁ := B) (X₂ := D) b =
      LinearEquiv.toModuleIso (X₁ := A) (X₂ := E) x ≪≫
        LinearEquiv.toModuleIso (X₁ := E) (X₂ := D) c :=
  congrArg (LinearEquiv.toModuleIso (X₁ := A) (X₂ := D)) h

variable (f s) in
/-- A vertex over a side. -/
def vertexOver (U : BasedSide X) : FloerVertex X f s :=
  (FloerVertex.exists_side_eq U f s).choose

/-- The side of the vertex over a side. -/
theorem side_vertexOver (U : BasedSide X) : (vertexOver f s U).side = U :=
  (FloerVertex.exists_side_eq U f s).choose_spec

/-- A diffeomorphism from one side to another leads from the side of the vertex over the first to that
of the vertex over the second. -/
theorem image_side_vertexOver {U V : BasedSide X} {d : BasedDiffeomorphism X X}
    (h : d.toDiffeomorph '' U.carrier = V.carrier) :
    (vertexOver f s U).side.image d = (vertexOver f s V).side := by
  rw [side_vertexOver, side_vertexOver]
  exact BasedSide.ext h

namespace SideSystem

variable (S : SideSystem X f s) {E : Set X.carrier → ∀ n n' : FloerVertex X f s,
  (n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop} (hE : IsBendClass E)

/-- **The functor of steps of the Floer groups.** -/
def steps : SideFunctor X (ModuleCat.{0} (ZMod 2)[X]) where
  obj U := (vertexOver f s U).floerGroup
  carry {U V} d hd h := LinearEquiv.toModuleIso (X₁ := (vertexOver f s U).floerGroup)
    (X₂ := (vertexOver f s V).floerGroup)
    (S.carry (pushesForward_of_isIsotopicToId hd s) (image_side_vertexOver h))
  carry_trans {U V W} d e c hd he hc hU hV h hW :=
    congrArg (LinearEquiv.toModuleIso (X₁ := (vertexOver f s U).floerGroup)
      (X₂ := (vertexOver f s W).floerGroup)) (S.carry_trans _ _ _ h (image_side_vertexOver hU)
        (image_side_vertexOver hV) (image_side_vertexOver hW))
  IsBend {U V} ψ φ := ∃ (n n' : FloerVertex X f s)
    (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (d : BasedDiffeomorphism X X)
    (hs : d.PushesForward s s) (hU : n.side = U) (hV : n'.side.image d = V),
      E (ψ.symm '' closedBall 0 128) n n' m ∧ d.IsIsotopicToId ∧
      (∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, d y = y) ∧
      φ = LinearEquiv.toModuleIso (X₁ := (vertexOver f s U).floerGroup)
        (X₂ := (vertexOver f s V).floerGroup)
        (((S.iso _ n ((side_vertexOver U).trans hU.symm)).trans m).trans
          (S.carry hs (hV.trans (side_vertexOver V).symm)))
  exists_isBend {U V ψ} hψ hw := by
    obtain ⟨n, n', m, d, hU, hV, hm, hd, hr⟩ := hE.exists_of_isBendIn hψ hw
    exact ⟨_, n, n', m, d, pushesForward_of_isIsotopicToId hd s, hU, hV, hm, hd, hr, rfl⟩

/-- The group of a vertex is that of its side. -/
def vertexIso (n : FloerVertex X f s) : n.floerGroup ≅ (S.steps hE).obj n.side :=
  LinearEquiv.toModuleIso (X₁ := n.floerGroup) (X₂ := (vertexOver f s n.side).floerGroup)
    (S.iso _ _ (side_vertexOver n.side).symm)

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
    have h₁ := S.eq_iso n (n.push d hs) (IsSideIsotopy.id _) (isTautologicalMap_congr
      (BasedDiffeomorphism.pushesForward_id s) hfix (n.isTautologicalMap_pushEquiv hs) himg) hside
    have h₂ : S.carry hs ((side_push n d hs).symm.trans hside.symm) = LinearEquiv.refl _ _ := by
      refine LinearEquiv.ext fun x => ?_
      refine (congrArg (S.iso (n.push d hs) n _) (LinearMap.congr_fun h₁ x)).trans ?_
      exact LinearEquiv.congr_fun ((S.iso_trans n (n.push d hs) n hside _).trans (S.iso_self n)) x
    exact congrArg (LinearEquiv.toModuleIso (X₁ := n.floerGroup) (X₂ := n.floerGroup)) h₂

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
  have h := (S.carry_eq_iso hiso (pushesForward_of_isIsotopicToId hd s)
    (image_side_vertexOver (hU 1)) rfl).trans (S.iso_self n)
  exact congrArg (LinearEquiv.toModuleIso (X₁ := n.floerGroup) (X₂ := n.floerGroup)) h

/-- The isomorphisms of a bend are those of the bend in a smaller chart. -/
theorem isBend_steps_restr {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}
    {φ : (S.steps hE).obj U ≅ (S.steps hE).obj V} (hφ : (S.steps hE).IsBend ψ φ) (O : Set X.carrier) :
    (S.steps hE).IsBend (ψ.restr O) φ :=
  hφ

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
      rw [hc, side_image_comp, side_image_comp, show d.inv.inv = d from BasedDiffeomorphism.ext fun _ => rfl,
        hback, hnV]
    rw [h1]
    refine BasedSide.ext ?_
    show d.inv.toDiffeomorph '' V.carrier = _
    rw [← hV, image_image]
    exact (image_congr fun x _ => hid x).trans (image_id _)
  have hball : (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ).symm '' closedBall 0 128 =
      d.inv.toDiffeomorph '' (ψ.symm '' closedBall 0 128) :=
    image_comp d.inv.toDiffeomorph ψ.symm _
  refine ⟨n.push d.inv his, n'.push d.inv his, FloerVertex.pushIso his m, c, hcs, hU', hV',
    hball ▸ hE.push his hi hm, he.conj d.inv, fun x hx => ?_, ?_⟩
  · have hx' : d x ∉ ψ.symm '' closedBall 0 128 := fun h =>
      hx (hball ▸ ⟨d x, h, hid x⟩)
    filter_upwards [(d.toDiffeomorph.contMDiff.continuous.tendsto x).eventually (her _ hx')]
      with y hy
    exact (congrArg d.inv hy).trans (hid y)
  · have key := S.carry_trans_conj his hds hdi hs hcs (fun x => hdi _) m
      (image_side_vertexOver hU) (image_side_vertexOver hV) ((side_vertexOver U).trans hnU.symm)
      (hnV.trans (side_vertexOver V).symm) ((side_vertexOver U').trans hU'.symm)
      (hV'.trans (side_vertexOver V').symm) (hback n) (hback n')
    exact trans_trans_symm_eq (toModuleIso_trans_eq key)

/-- **The functor of steps is natural.** -/
theorem isNatural_steps : (S.steps hE).IsNatural where
  carry_of_keep hΨ h0 hU hd := S.carry_steps_of_keep hE hΨ h0 hU hd
  isBend_restr _ _ hφ _ _ _ := S.isBend_steps_restr hE hφ _
  isBend_carry _ _ hφ d hd hU hV := S.isBend_steps_carry hE hφ d hd hU hV

end SideSystem

end FurtherProofs.FloerNaturality

end

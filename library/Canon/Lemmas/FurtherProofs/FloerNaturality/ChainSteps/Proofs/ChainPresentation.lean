/-
The chain maps of the moves between vertices as composites of steps between their sides.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.ChainFunctor
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.EdgeBall

/-!
# Chain maps of moves as composites of steps

Read on the functor of steps of the Floer complexes, the tautological isomorphisms are those of
diffeomorphisms, and the isomorphisms attached to the ball of a bend are those of the bend followed
by a diffeomorphism.

## Main results

* `FurtherProofs.FloerNaturality.ComplexSystem.exists_isCompositeOff_carry`: diffeomorphisms.
* `FurtherProofs.FloerNaturality.ComplexSystem.exists_isCompositeOff_bend`: bends.
-/

open CategoryTheory Metric Set FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

namespace ComplexSystem

variable (S : ComplexSystem X f s) {E : Set X.carrier → ∀ n n' : FloerVertex X f s,
  (vertexComplex n ≅ vertexComplex n') → Prop} (hE : IsChainBendClass E) {n n' : FloerVertex X f s}

/-- An isomorphism between the complexes at two vertices, read between those of their sides. -/
theorem eq_vertexIso_trans (m : vertexComplex n ≅ vertexComplex n')
    (c : (S.steps hE).obj n.side ≅ (S.steps hE).obj n'.side)
    (h : m ≪≫ S.vertexIso hE n' = S.vertexIso hE n ≪≫ c) :
    m = S.vertexIso hE n ≪≫ c ≪≫ (S.vertexIso hE n').symm :=
  (trans_trans_symm_eq h.symm).symm

/-- **Isomorphisms over one side** are those of no step. -/
theorem exists_isCompositeOff_iso (h : n.side = n'.side) :
    ∃ c, (S.steps hE).IsCompositeOff (fun _ => True) ∅ c ∧
      S.iso n n' h = S.vertexIso hE n ≪≫ c ≪≫ (S.vertexIso hE n').symm := by
  have h' : (BasedDiffeomorphism.id X).toDiffeomorph '' n.side.carrier = n'.side.carrier :=
    (image_id _).trans (congrArg BasedSide.carrier h)
  have hi := BasedDiffeomorphism.isIsotopicToId_id X
  refine ⟨_, .carry _ hi trivial trivial h' fun _ hx => hx.elim, S.eq_vertexIso_trans hE _ _ ?_⟩
  have h1 := S.carry_id (pushesForward_of_isIsotopicToId hi s) (image_side_vertexOver h')
    (by rw [side_vertexOver, side_vertexOver, h])
  exact (S.iso_trans _ _ _ _ _).trans ((S.iso_trans _ _ _ _ _).symm.trans
    (congrArg (S.vertexIso hE n ≪≫ ·) h1.symm))

/-- **Isomorphisms along diffeomorphisms** are those of steps. -/
theorem exists_isCompositeOff_carry {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    (hs : d.PushesForward s s) (h : n.side.image d = n'.side) :
    ∃ c, (S.steps hE).IsCompositeOff (fun _ => True) ∅ c ∧
      S.carry hs h = S.vertexIso hE n ≪≫ c ≪≫ (S.vertexIso hE n').symm := by
  have h' : d.toDiffeomorph '' n.side.carrier = n'.side.carrier := congrArg BasedSide.carrier h
  refine ⟨_, .carry d hd trivial trivial h' fun _ hx => hx.elim, S.eq_vertexIso_trans hE _ _ ?_⟩
  exact (S.carry_trans_iso hs h _).trans
    (S.iso_trans_carry hs (side_vertexOver n.side).symm (image_side_vertexOver h')).symm

/-- **Isomorphisms attached to the ball of a bend** are those of the bend, followed by one of a
diffeomorphism. -/
theorem exists_isCompositeOff_bend {V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}
    {m : vertexComplex n ≅ vertexComplex n'} {d : BasedDiffeomorphism X X}
    (hψ : IsBendIn ψ n.side.carrier V.carrier) (hw : X.basepoint ∉ ψ.source)
    (hm : E (ψ.symm '' closedBall 0 128) n n' m) (hd : d.IsIsotopicToId)
    (hr : ∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, d y = y) (hV : n'.side.image d = V) :
    ∃ c, (S.steps hE).IsCompositeOff (fun _ => True) ∅ c ∧
      m = S.vertexIso hE n ≪≫ c ≪≫ (S.vertexIso hE n').symm := by
  have hs := pushesForward_of_isIsotopicToId hd s
  have hi := isIsotopicToId_inv hd
  have his := pushesForward_of_isIsotopicToId hi s
  have hV' : V.image d.inv = n'.side := by
    rw [← hV, ← side_image_comp]
    exact BasedSide.ext ((image_congr fun x _ => d.inv_apply_apply x).trans (image_id _))
  have h' : d.inv.toDiffeomorph '' V.carrier = n'.side.carrier := congrArg BasedSide.carrier hV'
  have hn' : (vertexOver f s V).side.image d.inv = (vertexOver f s n'.side).side :=
    image_side_vertexOver h'
  have hid := BasedDiffeomorphism.pushesForward_id s
  have hside : n'.side = (vertexOver f s n'.side).side := (side_vertexOver n'.side).symm
  have h₁ := S.carry_trans hs his hid (fun x => (d.inv_apply_apply x).symm)
    (hV.trans (side_vertexOver V).symm) hn' ((BasedSide.ext (image_id _)).trans hside)
  rw [S.carry_id hid _ hside] at h₁
  set b := (S.iso (vertexOver f s n.side) n (side_vertexOver n.side) ≪≫ m) ≪≫
    S.carry hs (hV.trans (side_vertexOver V).symm) with hb
  have key : m ≪≫ S.iso _ _ hside =
      S.iso _ _ (side_vertexOver n.side).symm ≪≫ b ≪≫ S.carry his hn' := by
    rw [hb, Iso.trans_assoc, h₁, ← Iso.trans_assoc, ← Iso.trans_assoc, S.iso_trans, S.iso_self,
      Iso.refl_trans]
  have hφ : (S.steps hE).IsBend ψ b := ⟨n, n', m, d, hs, rfl, hV, hm, hd, hr, rfl⟩
  have hc : (S.steps hE).IsCompositeOff (fun _ => True) ∅ ((S.steps hE).carry d.inv hi h') :=
    .carry d.inv hi trivial trivial h' fun _ hx => hx.elim
  exact ⟨_, .trans (.bend trivial trivial hψ hw (disjoint_empty _) hφ) hc,
    S.eq_vertexIso_trans hE m _ key⟩

end ComplexSystem

end FurtherProofs.FloerNaturality

end

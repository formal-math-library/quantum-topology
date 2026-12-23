/-
Isomorphisms between the Floer groups of the vertices over one side of a based manifold.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Composites
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.Continuity.SideIsotopy
import Canon.Lemmas.FloerAnalysis.Naturality.PushMoves
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.Sides

/-!
# Systems over the sides

When the Floer groups of the vertices over each side of a based manifold are identified, naturally
under based diffeomorphisms, every diffeomorphism from one side to another gives isomorphisms from the
groups over the first to those over the second.

## Main definitions

* `FurtherProofs.FloerNaturality.SideSystem`: natural identifications over the sides.
* `FurtherProofs.FloerNaturality.SideSystem.carry`: the isomorphisms along diffeomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.SideSystem.carry_trans`: they compose.
* `FurtherProofs.FloerNaturality.SideSystem.eq_carry`: tautological maps are among them.
-/

open FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The side of a carried vertex is the image of the side. -/
theorem side_push (n : FloerVertex X f s) (d : BasedDiffeomorphism X X)
    (hs : d.PushesForward s s) : (n.push d hs).side = n.side.image d :=
  BasedSide.ext (d.toDiffeomorph.toHomeomorph.image_interior n.diagram.lowerBody).symm

/-- The image of a side under a composite. -/
theorem side_image_comp (U : BasedSide X) (d e : BasedDiffeomorphism X X) :
    U.image (e.comp d) = (U.image d).image e :=
  BasedSide.ext (Set.image_image e.toDiffeomorph d.toDiffeomorph U.carrier).symm

/-- The surface of a vertex is the boundary of its side. -/
theorem range_inclusion_eq_frontier (n : FloerVertex X f s) :
    Set.range n.diagram.inclusion = frontier n.side.carrier := by
  have hc := n.diagram.isDiagram.complexStructure
  rw [frontier, closure_side, show n.side.carrier = interior n.diagram.lowerBody from rfl,
    interior_interior, MOV.interior_fst_eq hc.isHeegaardSplitting, hc.range_eq, Set.sdiff_eq,
    compl_compl]

/-- A tautological map of one diffeomorphism is that of every other one which has the same values on
the surface. -/
theorem isTautologicalMap_congr {n n' : FloerVertex X f s} {d d' : BasedDiffeomorphism X X}
    (hs : d'.PushesForward s s) (h : ∀ p, d (n.diagram.inclusion p) = d' (n.diagram.inclusion p))
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsTautologicalMap d f s s n.diagram n.path n'.diagram n'.path m) (hn : n.IsImage d' n') :
    IsTautologicalMap d' f s s n.diagram n.path n'.diagram n'.path m := by
  obtain ⟨-, k, hk, hi⟩ := hm
  obtain ⟨k', hk'⟩ := hn
  obtain rfl : k = k' := Homeomorph.ext fun p =>
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hk.1.2.2.2.1 p).trans ((h p).trans (congrFun hk'.1.2.2.2.1 p).symm))
  exact ⟨hs, k, hk', hi⟩

variable (X f s) in
/-- Isomorphisms between the Floer groups of any two vertices over one side, which compose, are
natural under based diffeomorphisms, and are the tautological maps of the isotopies that keep the
side. -/
structure SideSystem where
  /-- The isomorphism. -/
  iso (n n' : FloerVertex X f s) (h : n.side = n'.side) :
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup
  iso_trans (n n' n'' : FloerVertex X f s) (h : n.side = n'.side) (h' : n'.side = n''.side) :
    (iso n n' h).trans (iso n' n'' h') = iso n n'' (h.trans h')
  iso_push {d : BasedDiffeomorphism X X} (hs : d.PushesForward s s) (n n' : FloerVertex X f s)
    (h : n.side = n'.side) (h' : (n.push d hs).side = (n'.push d hs).side) :
    FloerVertex.pushIso hs (iso n n' h) = iso (n.push d hs) (n'.push d hs) h'
  eq_iso {Ψ : ℝ → BasedDiffeomorphism X X} (n n' : FloerVertex X f s)
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsTautologicalMap (Ψ 1) f s s n.diagram n.path n'.diagram n'.path m)
    (h : n.side = n'.side) : m = (iso n n' h).toLinearMap

namespace SideSystem

variable (S : SideSystem X f s) {n n' n'' : FloerVertex X f s} {d e : BasedDiffeomorphism X X}

/-- The isomorphism of a vertex with itself is the identity. -/
theorem iso_self (n : FloerVertex X f s) : S.iso n n rfl = LinearEquiv.refl _ _ := by
  have h := S.iso_trans n n n rfl rfl
  refine LinearEquiv.ext fun x => (S.iso n n rfl).injective ?_
  exact LinearEquiv.congr_fun h x

/-- The isomorphism back. -/
theorem iso_symm (h : n.side = n'.side) : (S.iso n n' h).symm = S.iso n' n h.symm := by
  have e := (S.iso_trans n n' n h h.symm).trans (S.iso_self n)
  refine LinearEquiv.ext fun x => (S.iso n n' h).injective ?_
  have e' := (S.iso_trans n' n n' h.symm h).trans (S.iso_self n')
  exact ((S.iso n n' h).apply_symm_apply x).trans (LinearEquiv.congr_fun e' x).symm

/-- The isomorphism along a diffeomorphism from the side of `n` to that of `n'`. -/
def carry (hs : d.PushesForward s s) (h : n.side.image d = n'.side) :
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup :=
  (n.pushEquiv hs).trans (S.iso (n.push d hs) n' ((side_push n d hs).trans h))

/-- **Tautological maps** are the isomorphisms along their diffeomorphisms. -/
theorem eq_carry (hs : d.PushesForward s s) {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsTautologicalMap d f s s n.diagram n.path n'.diagram n'.path m)
    (h : n.side.image d = n'.side) : m = (S.carry hs h).toLinearMap := by
  obtain ⟨-, k, hk, -⟩ := id hm
  obtain ⟨m₁, hm₁, -⟩ := exists_isTautologicalMap_id ((FloerVertex.isImage_push_iff hs).2
    (show n.IsImage ((BasedDiffeomorphism.id X).comp d) n' by
      rw [BasedDiffeomorphism.id_comp]
      exact ⟨k, hk⟩))
  have h₁ := S.eq_iso (n.push d hs) n' (IsSideIsotopy.id _) hm₁ ((side_push n d hs).trans h)
  have h₂ := IsTautologicalMap.comp_pushEquiv hs hm₁
  rw [BasedDiffeomorphism.id_comp] at h₂
  rw [hm.unique h₂, h₁]
  rfl

/-- The isomorphisms along diffeomorphisms are compatible with those over one side. -/
theorem iso_trans_carry (hs : d.PushesForward s s) (h : n.side = n'.side)
    (h' : n'.side.image d = n''.side) :
    (S.iso n n' h).trans (S.carry hs h') = S.carry hs (h ▸ h') := by
  refine LinearEquiv.ext fun x => ?_
  have e := S.iso_push hs n n' h (by rw [side_push, side_push, h])
  show S.iso (n'.push d hs) n'' _ (n'.pushEquiv hs (S.iso n n' h x)) = _
  rw [← FloerVertex.pushIso_pushEquiv, e]
  exact LinearEquiv.congr_fun (S.iso_trans (n.push d hs) (n'.push d hs) n'' _ _) _

/-- The isomorphisms along diffeomorphisms are compatible with those over one side. -/
theorem carry_trans_iso (hs : d.PushesForward s s) (h : n.side.image d = n'.side)
    (h' : n'.side = n''.side) :
    (S.carry hs h).trans (S.iso n' n'' h') = S.carry hs (h.trans h') := by
  refine LinearEquiv.ext fun x => ?_
  exact LinearEquiv.congr_fun (S.iso_trans (n.push d hs) n' n'' _ h') _

/-- **The isomorphisms along diffeomorphisms compose.** -/
theorem carry_trans (hd : d.PushesForward s s) (he : e.PushesForward s s)
    {c : BasedDiffeomorphism X X} (hc : c.PushesForward s s) (hced : ∀ x, c x = e (d x))
    (h : n.side.image d = n'.side) (h' : n'.side.image e = n''.side)
    (h'' : n.side.image c = n''.side) :
    (S.carry hd h).trans (S.carry he h') = S.carry hc h'' := by
  obtain rfl : c = e.comp d := BasedDiffeomorphism.ext hced
  have hp : (n.push d hd).side.image e = n''.side := by rw [side_push, h, h']
  have h₁ : (S.carry hd h).trans (S.carry he h') = (n.pushEquiv hd).trans (S.carry he hp) := by
    refine LinearEquiv.ext fun x => ?_
    exact LinearEquiv.congr_fun (S.iso_trans_carry he ((side_push n d hd).trans h) h') _
  rw [h₁]
  -- both are the tautological map to the vertex carried twice, followed by the same isomorphism
  have h₂ := IsTautologicalMap.comp_pushEquiv hd ((n.push d hd).isTautologicalMap_pushEquiv he)
  have h₃ := S.eq_carry hc h₂ (n' := (n.push d hd).push e he) (by
    rw [side_push, side_push, side_image_comp])
  have h₄ := S.carry_trans_iso hc (n := n) (n' := (n.push d hd).push e he) (n'' := n'') (by
    rw [side_push, side_push, side_image_comp]) (by rw [side_push, hp])
  rw [← h₄]
  refine LinearEquiv.ext fun x => ?_
  exact congrArg (S.iso ((n.push d hd).push e he) n'' _) (LinearMap.congr_fun h₃ x)

/-- An isotopy that keeps the side acts as the identification over the side. -/
theorem carry_eq_iso {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) (hs : (Ψ 1).PushesForward s s)
    (h : n.side.image (Ψ 1) = n'.side) (h' : n.side = n'.side) :
    S.carry hs h = S.iso n n' h' := by
  have hp : n.side = (n.push (Ψ 1) hs).side := h'.trans (h.symm.trans (side_push _ _ hs).symm)
  have h₁ := S.eq_iso n (n.push (Ψ 1) hs) hΨ (n.isTautologicalMap_pushEquiv hs) hp
  refine LinearEquiv.ext fun x => ?_
  refine (congrArg (S.iso (n.push (Ψ 1) hs) n' _) (LinearMap.congr_fun h₁ x)).trans ?_
  exact LinearEquiv.congr_fun (S.iso_trans n (n.push (Ψ 1) hs) n' hp _) x

/-- The isomorphism along the identity. -/
theorem carry_id (hs : (BasedDiffeomorphism.id X).PushesForward s s)
    (h : n.side.image (BasedDiffeomorphism.id X) = n'.side) (h' : n.side = n'.side) :
    S.carry hs h = S.iso n n' h' :=
  S.carry_eq_iso (IsSideIsotopy.id _) hs h h'

/-- The isomorphism to a carried vertex. -/
theorem carry_push (hs : d.PushesForward s s) :
    S.carry hs (side_push n d hs).symm = n.pushEquiv hs := by
  refine LinearEquiv.ext fun x => ?_
  exact LinearEquiv.congr_fun (S.iso_self (n.push d hs)) _

/-- The isomorphism from a carried vertex back. -/
theorem carry_pushEquiv (he : e.PushesForward s s) (hd : d.PushesForward s s)
    (hde : ∀ x, d (e x) = x) (h : (n.push e he).side.image d = n.side) (x : n.floerGroup) :
    S.carry hd h (n.pushEquiv he x) = x := by
  have hi := BasedDiffeomorphism.pushesForward_id s
  have h' : n.side.image (BasedDiffeomorphism.id X) = n.side := BasedSide.ext (Set.image_id _)
  have h₁ := S.carry_trans he hd hi (fun y => (hde y).symm) (side_push n e he).symm h h'
  rw [S.carry_push, S.carry_id hi h' rfl, S.iso_self] at h₁
  exact LinearEquiv.congr_fun h₁ x

/-- **A carried isomorphism** is conjugate to the isomorphism. -/
theorem carry_pushIso (he : e.PushesForward s s) (hd : d.PushesForward s s)
    (hde : ∀ x, d (e x) = x) (h : (n.push e he).side.image d = n.side)
    (h' : (n'.push e he).side.image d = n'.side)
    (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) :
    (FloerVertex.pushIso he m).trans (S.carry hd h') = (S.carry hd h).trans m := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (n.pushEquiv he).surjective x
  show S.carry hd h' (FloerVertex.pushIso he m (n.pushEquiv he y)) =
    m (S.carry hd h (n.pushEquiv he y))
  rw [FloerVertex.pushIso_pushEquiv, S.carry_pushEquiv he hd hde, S.carry_pushEquiv he hd hde]

/-- **Conjugation.** The isomorphism between the groups over two sides that is given by one between
vertices over them, up to a diffeomorphism `e` at the end, is conjugate to the one given by the
carried vertices. -/
theorem carry_trans_conj {v w v' w' : FloerVertex X f s} {c : BasedDiffeomorphism X X}
    (he : e.PushesForward s s) (hd : d.PushesForward s s) (hde : ∀ x, d (e x) = x)
    {a : BasedDiffeomorphism X X} (ha : a.PushesForward s s) (hc : c.PushesForward s s)
    (hac : ∀ x, d (c x) = a (d x)) (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
    (hv : v'.side.image d = v.side) (hw : w'.side.image d = w.side) (hvn : v.side = n.side)
    (hnw : n'.side.image a = w.side) (hvn' : v'.side = (n.push e he).side)
    (hnw' : (n'.push e he).side.image c = w'.side) (h : (n.push e he).side.image d = n.side)
    (h' : (n'.push e he).side.image d = n'.side) :
    (S.carry hd hv).trans (((S.iso v n hvn).trans m).trans (S.carry ha hnw)) =
      (((S.iso v' (n.push e he) hvn').trans (FloerVertex.pushIso he m)).trans
        (S.carry hc hnw')).trans (S.carry hd hw) := by
  have hac' : (a.comp d).PushesForward s s := hd.comp ha
  have hw₁ : (n'.push e he).side.image (a.comp d) = w.side := by rw [side_image_comp, h', hnw]
  have h₁ := S.carry_trans hc hd hac' (fun x => (hac x).symm) hnw' hw hw₁
  have h₂ := S.carry_trans hd ha hac' (fun _ => rfl) h' hnw hw₁
  have h₃ := S.carry_trans_iso hd hv hvn
  have h₄ := S.iso_trans_carry hd hvn' h
  refine LinearEquiv.ext fun x => ?_
  have e₁ := LinearEquiv.congr_fun (h₁.trans h₂.symm)
    (FloerVertex.pushIso he m (S.iso v' (n.push e he) hvn' x))
  have e₂ := LinearEquiv.congr_fun (S.carry_pushIso he hd hde h h' m)
    (S.iso v' (n.push e he) hvn' x)
  have e₃ := LinearEquiv.congr_fun (h₃.trans h₄.symm) x
  refine Eq.trans ?_ e₁.symm
  refine congrArg (S.carry ha hnw) (Eq.trans (congrArg m e₃) e₂.symm)

end SideSystem

end FurtherProofs.FloerNaturality

end

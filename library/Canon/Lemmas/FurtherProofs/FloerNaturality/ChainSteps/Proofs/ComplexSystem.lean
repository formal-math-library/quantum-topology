/-
Isomorphisms between the Floer complexes at the vertices over one side of a based manifold.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.TautologicalIso
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.SideSystem

/-!
# Systems of complexes over the sides

When the Floer complexes at the vertices over each side of a based manifold are identified,
naturally under based diffeomorphisms, every diffeomorphism from one side to another gives
isomorphisms from the complexes over the first to those over the second.

## Main definitions

* `FurtherProofs.FloerNaturality.ComplexSystem`: natural identifications over the sides.
* `FurtherProofs.FloerNaturality.ComplexSystem.carry`: the isomorphisms along diffeomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.ComplexSystem.carry_trans`: they compose.
* `FurtherProofs.FloerNaturality.ComplexSystem.tautologicalIso_eq_carry`: tautological
  isomorphisms are among them.
-/

open CategoryTheory FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

variable (X f s) in
/-- Isomorphisms between the Floer complexes at any two vertices over one side, which compose, are
natural under based diffeomorphisms, and are the tautological ones of the isotopies that keep the
side. -/
structure ComplexSystem where
  /-- The isomorphism. -/
  iso (n n' : FloerVertex X f s) (h : n.side = n'.side) : vertexComplex n ≅ vertexComplex n'
  iso_trans (n n' n'' : FloerVertex X f s) (h : n.side = n'.side) (h' : n'.side = n''.side) :
    iso n n' h ≪≫ iso n' n'' h' = iso n n'' (h.trans h')
  iso_push {d : BasedDiffeomorphism X X} (hs : d.PushesForward s s) (n n' : FloerVertex X f s)
    (h : n.side = n'.side) (h' : (n.push d hs).side = (n'.push d hs).side) :
    pushComplexIso hs (iso n n' h) = iso (n.push d hs) (n'.push d hs) h'
  tautologicalIso_eq {Ψ : ℝ → BasedDiffeomorphism X X} (n n' : FloerVertex X f s)
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) (h : n.IsImage (Ψ 1) n') (h' : n.side = n'.side) :
    tautologicalIso (hΨ.pushesForward s) h = iso n n' h'

namespace ComplexSystem

variable (S : ComplexSystem X f s) {n n' n'' : FloerVertex X f s} {d e : BasedDiffeomorphism X X}

/-- The isomorphism of a vertex with itself is the identity. -/
theorem iso_self (n : FloerVertex X f s) : S.iso n n rfl = Iso.refl _ := by
  rw [← Iso.self_symm_id (S.iso n n rfl)]
  nth_rw 2 [← S.iso_trans n n n rfl rfl]
  rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- The isomorphism back. -/
theorem iso_symm (h : n.side = n'.side) : (S.iso n n' h).symm = S.iso n' n h.symm := by
  rw [← Iso.trans_refl (S.iso n n' h).symm, ← S.iso_self n, ← S.iso_trans n n' n h h.symm,
    Iso.symm_self_id_assoc]

/-- The isomorphism along a diffeomorphism from the side of `n` to that of `n'`. -/
def carry (hs : d.PushesForward s s) (h : n.side.image d = n'.side) :
    vertexComplex n ≅ vertexComplex n' :=
  pushComplex n hs ≪≫ S.iso (n.push d hs) n' ((side_push n d hs).trans h)

/-- **Tautological isomorphisms** are those along their diffeomorphisms. -/
theorem tautologicalIso_eq_carry (hs : d.PushesForward s s) (hn : n.IsImage d n')
    (h : n.side.image d = n'.side) : tautologicalIso hs hn = S.carry hs h := by
  have hn' : (n.push d hs).IsImage (BasedDiffeomorphism.id X) n' :=
    (FloerVertex.isImage_push_iff hs).2 (by rwa [BasedDiffeomorphism.id_comp])
  rw [carry, ← S.tautologicalIso_eq (n.push d hs) n' (IsSideIsotopy.id _) hn',
    pushComplex_trans_tautologicalIso]
  exact tautologicalIso_congr _ _ _ _ fun _ => rfl

/-- The isomorphisms along diffeomorphisms are compatible with those over one side. -/
theorem iso_trans_carry (hs : d.PushesForward s s) (h : n.side = n'.side)
    (h' : n'.side.image d = n''.side) :
    S.iso n n' h ≪≫ S.carry hs h' = S.carry hs (h ▸ h') := by
  have h1 : (n.push d hs).side = (n'.push d hs).side := by rw [side_push, side_push, h]
  rw [carry, carry, ← Iso.trans_assoc, ← pushComplex_trans_pushComplexIso, S.iso_push hs n n' h h1,
    Iso.trans_assoc, S.iso_trans]

/-- The isomorphisms along diffeomorphisms are compatible with those over one side. -/
theorem carry_trans_iso (hs : d.PushesForward s s) (h : n.side.image d = n'.side)
    (h' : n'.side = n''.side) : S.carry hs h ≪≫ S.iso n' n'' h' = S.carry hs (h.trans h') := by
  rw [carry, carry, Iso.trans_assoc, S.iso_trans]

/-- The isomorphism to a carried vertex. -/
theorem carry_push (hs : d.PushesForward s s) :
    S.carry hs (side_push n d hs).symm = pushComplex n hs := by
  rw [carry, S.iso_self, Iso.trans_refl]

/-- **The isomorphisms along diffeomorphisms compose.** -/
theorem carry_trans (hd : d.PushesForward s s) (he : e.PushesForward s s)
    {c : BasedDiffeomorphism X X} (hc : c.PushesForward s s) (hced : ∀ x, c x = e (d x))
    (h : n.side.image d = n'.side) (h' : n'.side.image e = n''.side)
    (h'' : n.side.image c = n''.side) : S.carry hd h ≪≫ S.carry he h' = S.carry hc h'' := by
  obtain rfl : c = e.comp d := BasedDiffeomorphism.ext hced
  have hp : (n.push d hd).side.image e = n''.side := by rw [side_push, h, h']
  have h1 : n.side.image (e.comp d) = ((n.push d hd).push e he).side := by
    rw [side_push, side_push, side_image_comp]
  -- both are the tautological isomorphism to the vertex carried twice, followed by the same one
  have h2 := (pushComplex_trans_tautologicalIso hd he ((n.push d hd).isImage_push he)).trans
    (S.tautologicalIso_eq_carry hc _ h1)
  rw [← pushComplex_eq] at h2
  rw [← S.carry_trans_iso hc h1 (by rw [side_push, hp]), ← h2, carry, Iso.trans_assoc,
    Iso.trans_assoc, S.iso_trans_carry he _ h', carry]

/-- An isotopy that keeps the side acts as the identification over the side. -/
theorem carry_eq_iso {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) (hs : (Ψ 1).PushesForward s s)
    (h : n.side.image (Ψ 1) = n'.side) (h' : n.side = n'.side) : S.carry hs h = S.iso n n' h' := by
  have hp : n.side = (n.push (Ψ 1) hs).side := h'.trans (h.symm.trans (side_push _ _ hs).symm)
  rw [carry, pushComplex_eq, S.tautologicalIso_eq n (n.push (Ψ 1) hs) hΨ (n.isImage_push hs) hp,
    S.iso_trans]

/-- The isomorphism along the identity. -/
theorem carry_id (hs : (BasedDiffeomorphism.id X).PushesForward s s)
    (h : n.side.image (BasedDiffeomorphism.id X) = n'.side) (h' : n.side = n'.side) :
    S.carry hs h = S.iso n n' h' :=
  S.carry_eq_iso (IsSideIsotopy.id _) hs h h'

/-- The isomorphism from a carried vertex back. -/
theorem pushComplex_trans_carry (he : e.PushesForward s s) (hd : d.PushesForward s s)
    (hde : ∀ x, d (e x) = x) (h : (n.push e he).side.image d = n.side) :
    pushComplex n he ≪≫ S.carry hd h = Iso.refl _ := by
  have hi := BasedDiffeomorphism.pushesForward_id s
  have h' : n.side.image (BasedDiffeomorphism.id X) = n.side := BasedSide.ext (Set.image_id _)
  rw [← S.carry_push he,
    S.carry_trans he hd hi (fun y => (hde y).symm) (side_push n e he).symm h h',
    S.carry_id hi h' rfl, S.iso_self]

/-- **A carried isomorphism** is conjugate to the isomorphism. -/
theorem pushComplexIso_trans_carry (he : e.PushesForward s s) (hd : d.PushesForward s s)
    (hde : ∀ x, d (e x) = x) (h : (n.push e he).side.image d = n.side)
    (h' : (n'.push e he).side.image d = n'.side) (m : vertexComplex n ≅ vertexComplex n') :
    pushComplexIso he m ≪≫ S.carry hd h' = S.carry hd h ≪≫ m := by
  have h1 : S.carry hd h = (pushComplex n he).symm := by
    rw [← Iso.trans_refl (pushComplex n he).symm, ← S.pushComplex_trans_carry he hd hde h,
      Iso.symm_self_id_assoc]
  rw [pushComplexIso, Iso.trans_assoc, Iso.trans_assoc, S.pushComplex_trans_carry he hd hde h',
    Iso.trans_refl, h1]

/-- **Conjugation.** The isomorphism between the complexes over two sides that is given by one
between vertices over them, up to a diffeomorphism at the end, is conjugate to the one given by the
carried vertices. -/
theorem carry_trans_conj {v w v' w' : FloerVertex X f s} {c : BasedDiffeomorphism X X}
    (he : e.PushesForward s s) (hd : d.PushesForward s s) (hde : ∀ x, d (e x) = x)
    {a : BasedDiffeomorphism X X} (ha : a.PushesForward s s) (hc : c.PushesForward s s)
    (hac : ∀ x, d (c x) = a (d x)) (m : vertexComplex n ≅ vertexComplex n')
    (hv : v'.side.image d = v.side) (hw : w'.side.image d = w.side) (hvn : v.side = n.side)
    (hnw : n'.side.image a = w.side) (hvn' : v'.side = (n.push e he).side)
    (hnw' : (n'.push e he).side.image c = w'.side) (h : (n.push e he).side.image d = n.side)
    (h' : (n'.push e he).side.image d = n'.side) :
    S.carry hd hv ≪≫ (S.iso v n hvn ≪≫ m) ≪≫ S.carry ha hnw =
      ((S.iso v' (n.push e he) hvn' ≪≫ pushComplexIso he m) ≪≫ S.carry hc hnw') ≪≫
        S.carry hd hw := by
  have hac' : (a.comp d).PushesForward s s := hd.comp ha
  have hw₁ : (n'.push e he).side.image (a.comp d) = w.side := by rw [side_image_comp, h', hnw]
  have h₁ := S.carry_trans hc hd hac' (fun x => (hac x).symm) hnw' hw hw₁
  have h₂ := S.carry_trans hd ha hac' (fun _ => rfl) h' hnw hw₁
  have h₃ := S.carry_trans_iso hd hv hvn
  have h₄ := S.iso_trans_carry hd hvn' h
  rw [Iso.trans_assoc (S.iso v' (n.push e he) hvn' ≪≫ pushComplexIso he m), h₁, ← h₂,
    Iso.trans_assoc (S.iso v' (n.push e he) hvn'), ← Iso.trans_assoc (pushComplexIso he m),
    S.pushComplexIso_trans_carry he hd hde h h' m, Iso.trans_assoc (S.carry hd h),
    ← Iso.trans_assoc (S.iso v' (n.push e he) hvn'), h₄, ← h₃, Iso.trans_assoc, Iso.trans_assoc]

end ComplexSystem

end FurtherProofs.FloerNaturality

end

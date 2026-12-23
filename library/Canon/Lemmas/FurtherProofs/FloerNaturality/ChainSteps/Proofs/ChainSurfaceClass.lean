/-
Classes of isomorphisms between the Floer complexes at the vertices on one surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.ComplexSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.Functor
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.OfClass

/-!
# Continuity over one surface, for complexes

Consider isomorphisms, up to homotopy, between the Floer complexes of a based manifold that compose,
are carried by diffeomorphisms, contain the maps of changes through regular choices and join all
vertices on one surface. They contain the tautological isomorphisms of the isotopies that keep the
surface. When there is at most one for each pair of vertices, they form a system over the sides.

## Main definitions

* `FurtherProofs.FloerNaturality.IsChainSurfaceClass`: such classes of isomorphisms.
* `FurtherProofs.FloerNaturality.IsChainSurfaceClass.system`: the system of such a class.

## Main results

* `FurtherProofs.FloerNaturality.IsChainSurfaceClass.of_isSideIsotopy`: the tautological
  isomorphisms.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The isomorphisms of the class `C` between the complexes at the vertices compose, are carried by
diffeomorphisms, contain the maps of changes through regular choices and of changes of the data, and
join all vertices on one surface. -/
structure IsChainSurfaceClass (C : ∀ n n' : FloerVertex X f s,
    (vertexComplex n ≅ vertexComplex n') → Prop) : Prop where
  symm : ∀ {n n' m}, C n n' m → C n' n m.symm
  trans : ∀ {n n' n'' m m'}, C n n' m → C n' n'' m' → C n n'' (m ≪≫ m')
  push : ∀ {n n' m} {d : BasedDiffeomorphism X X} (hs : d.PushesForward s s), C n n' m →
    C (n.push d hs) (n'.push d hs) (pushComplexIso hs m)
  of_joined : ∀ {n n' m} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface},
    AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path →
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h →
    (∃ hc, m.hom = VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n')
      (sameGenerators f s h) hc) → C n n' m
  tautologicalIso_id : ∀ {n n'} (h : n.IsImage (BasedDiffeomorphism.id X) n'),
    C n n' (tautologicalIso (BasedDiffeomorphism.pushesForward_id s) h)
  exists_of_lowerBody_eq : ∀ n n', n.diagram.lowerBody = n'.diagram.lowerBody → ∃ m, C n n' m

namespace IsChainSurfaceClass

variable {C : ∀ n n' : FloerVertex X f s, (vertexComplex n ≅ vertexComplex n') → Prop}
  (hC : IsChainSurfaceClass C) {n n' n'' : FloerVertex X f s} {d e : BasedDiffeomorphism X X}
include hC

/-- A tautological isomorphism belongs to the class when that to the carried vertex does. -/
theorem mem_iff (hs : d.PushesForward s s) (h : n.IsImage d n') :
    C n n' (tautologicalIso hs h) ↔ C n (n.push d hs) (pushComplex n hs) := by
  have h' : (n.push d hs).IsImage (BasedDiffeomorphism.id X) n' :=
    (FloerVertex.isImage_push_iff hs).2 (by rwa [BasedDiffeomorphism.id_comp])
  have ha := hC.tautologicalIso_id h'
  have h1 := pushComplex_trans_tautologicalIso hs (BasedDiffeomorphism.pushesForward_id s) h'
  have h2 : tautologicalIso hs h = pushComplex n hs ≪≫
      tautologicalIso (BasedDiffeomorphism.pushesForward_id s) h' :=
    (tautologicalIso_congr _ _ _ _ fun _ => rfl).trans h1.symm
  refine ⟨fun h3 => ?_, fun h3 => h2 ▸ hC.trans h3 ha⟩
  have h4 := hC.trans h3 (hC.symm ha)
  rwa [h2, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at h4

/-- The isomorphism to the carried vertex belongs to the class when that of another vertex on the
surface does. -/
theorem pushComplex_of_lowerBody_eq (hs : d.PushesForward s s)
    (h : n.diagram.lowerBody = n'.diagram.lowerBody) (hn : C n (n.push d hs) (pushComplex n hs)) :
    C n' (n'.push d hs) (pushComplex n' hs) := by
  obtain ⟨c, hc⟩ := hC.exists_of_lowerBody_eq n n' h
  have h1 : pushComplex n' hs = c.symm ≪≫ pushComplex n hs ≪≫ pushComplexIso hs c := by
    rw [pushComplex_trans_pushComplexIso, Iso.symm_self_id_assoc]
  rw [h1]
  exact hC.trans (hC.symm hc) (hC.trans hn (hC.push hs hc))

/-- The tautological isomorphisms in the class are a relation along surfaces. -/
theorem isSurfaceRelation : IsSurfaceRelation fun d (n n' : FloerVertex X f s) =>
    ∃ (hs : d.PushesForward s s) (h : n.IsImage d n'), C n n' (tautologicalIso hs h) where
  comp {d e n} hs hs' := by
    rintro ⟨_, h, hm⟩ ⟨_, h', hm'⟩
    refine ⟨hs.comp hs', (FloerVertex.isImage_push_iff hs).1 h', ?_⟩
    rw [← pushComplex_trans_tautologicalIso hs hs' h']
    exact hC.trans ((hC.mem_iff hs h).1 hm) hm'
  congr {d d' n n'} _ hd' h h' hdd := by
    rintro ⟨hs, _, hm⟩
    have hs' := pushesForward_of_isIsotopicToId hd' s
    exact ⟨hs', h', tautologicalIso_congr hs hs' h h' hdd ▸ hm⟩
  transfer {d n n' m m'} _ hmn _ h h' := by
    rintro ⟨hs, _, hm⟩
    exact ⟨hs, h, (hC.mem_iff hs h).2
      (hC.pushComplex_of_lowerBody_eq hs hmn ((hC.mem_iff hs h').1 hm))⟩

/-- **Continuity over one surface.**  The class contains the tautological isomorphisms of the
isotopies that keep the surface. -/
theorem of_isSideIsotopy {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) (h : n.IsImage (Ψ 1) n') :
    C n n' (tautologicalIso (hΨ.pushesForward s) h) := by
  have hbase : ∀ (m : FloerVertex X f s) (Ψ : ℝ → BasedDiffeomorphism X X),
      m.diagram.IsAdmissibleFor .minus s → IsSideIsotopy m.diagram.lowerBody Ψ →
      (∃ O, IsOpen O ∧ (∀ i, range (m.diagram.inclusion ∘ m.diagram.lower i) ⊆ O) ∧
        (∀ i, range (m.diagram.inclusion ∘ m.diagram.upper i) ⊆ O) ∧
        ∀ t p, m.diagram.inclusion p ∈ O → Ψ t (m.diagram.inclusion p) = m.diagram.inclusion p) →
      ∃ m', m.IsImage (Ψ 1) m' ∧ ∃ (hs : (Ψ 1).PushesForward s s) (h : m.IsImage (Ψ 1) m'),
        C m m' (tautologicalIso hs h) := by
    rintro m Ψ hadm hΨ ⟨O, hO, hl, hu, hfix⟩
    obtain ⟨l, l', hlm, hp, k, h, hk, hh, hkh⟩ :=
      exists_joined_of_atRest m hadm hΨ hO hl hu hfix
    have hs := hΨ.pushesForward s
    have hkh' : matchingMap l l' k = sameGenerators f s h :=
      congrArg (fun r => levelMap (pointCoefficient r) f.levels)
        (funext fun x => funext fun y => propext (hkh x y))
    refine ⟨m.push (Ψ 1) hs, m.isImage_push _, hC.isSurfaceRelation.transfer hΨ.isIsotopicToId hlm
      (hΨ.image_eq 1) (m.isImage_push _) ⟨k, hk⟩ ⟨hs, ⟨k, hk⟩, hC.of_joined hp hh ?_⟩⟩
    have h1 := isEquivariantChainMap_matchingMap hs hk
    have h2 := (tautologicalIso_hom hs hk).trans ((VariableComplex.homMk_eq_iff _ (hkh' ▸ h1)).2
      (hkh' ▸ h1.homotopic))
    exact ⟨_, h2⟩
  rcases Nat.eq_zero_or_pos n.diagram.genus with hg | hg
  · have hS := n.diagram.isDiagram.complexStructure
    have : ConnectedSpace n.diagram.Surface :=
      (hS.isHeegaardSplitting.isOfType_inter.of_homeomorph ((hS.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hS.range_eq)).symm)).connectedSpace
    have h0 : ∀ i : Fin (n.diagram.genus + 1 - 1), False := fun i =>
      (Fin.cast (by rw [hg]) i : Fin 0).elim0
    obtain ⟨m', him, h'⟩ := hbase n Ψ (SphereVertices.isAdmissibleFor_of_genus_eq_zero _ hg _ s) hΨ
      ⟨∅, isOpen_empty, fun i => (h0 i).elim, fun i => (h0 i).elim, fun _ _ h => h.elim⟩
    exact (hC.isSurfaceRelation.transfer hΨ.isIsotopicToId rfl (hΨ.image_eq 1) h him h').2.2
  · exact (hC.isSurfaceRelation.of_isSideIsotopy (fun m Ψ _ => hbase m Ψ) hg hΨ h).2.2

variable (hu : ∀ {n n' m m'}, C n n' m → C n n' m' → m = m')

/-- **The system of a class** with at most one isomorphism for each pair of vertices. -/
def system : ComplexSystem X f s where
  iso n n' h := (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose
  iso_trans n n' n'' h h' := hu
    (hC.trans (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose_spec
      (hC.exists_of_lowerBody_eq n' n'' (lowerBody_eq_of_side_eq h')).choose_spec)
    (hC.exists_of_lowerBody_eq n n'' (lowerBody_eq_of_side_eq (h.trans h'))).choose_spec
  iso_push hs n n' h h' := hu
    (hC.push hs (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose_spec)
    (hC.exists_of_lowerBody_eq _ _ (lowerBody_eq_of_side_eq h')).choose_spec
  tautologicalIso_eq n n' hΨ h h' := hu (hC.of_isSideIsotopy hΨ h)
    (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h')).choose_spec

/-- The isomorphisms of the system are the members of the class. -/
theorem eq_iso_system {m : vertexComplex n ≅ vertexComplex n'} (hm : C n n' m)
    (h : n.side = n'.side) : m = (hC.system hu).iso n n' h :=
  hu hm (hC.exists_of_lowerBody_eq n n' (lowerBody_eq_of_side_eq h)).choose_spec

end IsChainSurfaceClass

end FurtherProofs.FloerNaturality

end

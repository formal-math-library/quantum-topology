/-
Isotopies that keep the surface of a vertex act by the isomorphisms over this surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.Continuity.SurfaceRelation
import Canon.Lemmas.FloerAnalysis.Naturality.PushMoves
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso
import Canon.Lemmas.FurtherProofs.FloerNaturality.AtRest.Proofs.MovedVertex

/-!
# Continuity over one surface

Consider isomorphisms between the Floer groups of a based manifold that compose, are carried by
diffeomorphisms, contain the maps of changes through regular choices and join all vertices on one
surface.  They contain the tautological maps of the isotopies that keep the surface.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSurfaceClass`: such classes of isomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceClass.of_isSideIsotopy`: the tautological maps.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The isomorphisms of the class `C` between the groups of the vertices compose, are carried by
diffeomorphisms, contain the maps of changes through regular choices and of changes of the data, and
join all vertices on one surface. -/
structure IsSurfaceClass (C : ∀ n n' : FloerVertex X f s,
    (n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop) : Prop where
  symm : ∀ {n n' m}, C n n' m → C n' n m.symm
  trans : ∀ {n n' n'' m m'}, C n n' m → C n' n'' m' → C n n'' (m.trans m')
  push : ∀ {n n' m} {d : BasedDiffeomorphism X X} (hs : d.PushesForward s s), C n n' m →
    C (n.push d hs) (n'.push d hs) (FloerVertex.pushIso hs m)
  of_sameGenerators : ∀ {n n' m} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface},
    AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path →
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h →
    InducesOnHomology (sameGenerators f s h) m.toLinearMap → C n n' m
  of_isTautologicalMap : ∀ {n n' m}, IsTautologicalMap (BasedDiffeomorphism.id X) f s s n.diagram
    n.path n'.diagram n'.path m.toLinearMap → C n n' m
  exists_of_lowerBody_eq : ∀ n n', n.diagram.lowerBody = n'.diagram.lowerBody → ∃ m, C n n' m

namespace IsSurfaceClass

variable {C : ∀ n n' : FloerVertex X f s, (n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop}
  (hC : IsSurfaceClass C) {n n' n'' : FloerVertex X f s} {d e : BasedDiffeomorphism X X}
include hC

/-- A tautological map is that to the carried vertex, followed by an isomorphism of the class. -/
theorem exists_comp_pushEquiv (hs : d.PushesForward s s)
    {t : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (ht : IsTautologicalMap d f s s n.diagram n.path n'.diagram n'.path t) :
    ∃ a : (n.push d hs).floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, C (n.push d hs) n' a ∧
      t = a.toLinearMap ∘ₗ (n.pushEquiv hs).toLinearMap := by
  obtain ⟨-, k, hk, -⟩ := id ht
  obtain ⟨i, hi, hb⟩ := exists_isTautologicalMap_id ((FloerVertex.isImage_push_iff hs).2
    (show n.IsImage ((BasedDiffeomorphism.id X).comp d) n' by
      rw [BasedDiffeomorphism.id_comp]
      exact ⟨k, hk⟩))
  have h1 := hi.comp_pushEquiv hs
  rw [BasedDiffeomorphism.id_comp] at h1
  exact ⟨LinearEquiv.ofBijective i hb, hC.of_isTautologicalMap hi, ht.unique h1⟩

/-- A tautological map belongs to the class when that to the carried vertex does. -/
theorem mem_iff (hs : d.PushesForward s s) {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsTautologicalMap d f s s n.diagram n.path n'.diagram n'.path m.toLinearMap) :
    C n n' m ↔ C n (n.push d hs) (n.pushEquiv hs) := by
  obtain ⟨a, ha, h⟩ := hC.exists_comp_pushEquiv hs hm
  have h1 : m = (n.pushEquiv hs).trans a := LinearEquiv.ext fun x => LinearMap.congr_fun h x
  refine ⟨fun h => ?_, fun h => h1 ▸ hC.trans h ha⟩
  rw [show n.pushEquiv hs = m.trans a.symm from LinearEquiv.ext fun x => by rw [h1]; simp]
  exact hC.trans h (hC.symm ha)

/-- The isomorphism to the carried vertex belongs to the class when that of another vertex on the
surface does. -/
theorem pushEquiv_of_lowerBody_eq (hs : d.PushesForward s s)
    (h : n.diagram.lowerBody = n'.diagram.lowerBody) (hn : C n (n.push d hs) (n.pushEquiv hs)) :
    C n' (n'.push d hs) (n'.pushEquiv hs) := by
  obtain ⟨c, hc⟩ := hC.exists_of_lowerBody_eq n n' h
  have h1 : n'.pushEquiv hs = c.symm.trans ((n.pushEquiv hs).trans (FloerVertex.pushIso hs c)) :=
    LinearEquiv.ext fun x => by simp [FloerVertex.pushIso_pushEquiv]
  rw [h1]
  exact hC.trans (hC.symm hc) (hC.trans hn (hC.push hs hc))

/-- The tautological maps in the class are a relation along surfaces. -/
theorem isSurfaceRelation : IsSurfaceRelation fun d (n n' : FloerVertex X f s) =>
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsTautologicalMap d f s s n.diagram n.path n'.diagram n'.path m.toLinearMap ∧ C n n' m where
  comp {d e n} hs hs' := by
    rintro ⟨m, hm, h⟩ ⟨m', hm', h'⟩
    refine ⟨(n.pushEquiv hs).trans ((n.push d hs).pushEquiv hs'), ?_, ?_⟩
    · exact IsTautologicalMap.comp_pushEquiv hs ((n.push d hs).isTautologicalMap_pushEquiv hs')
    · exact hC.trans ((hC.mem_iff hs hm).1 h) ((hC.mem_iff hs' hm').1 h')
  congr {d d' n n'} _ hd' _ := by
    rintro ⟨k, hk⟩ hdd ⟨m, ⟨-, h, hh, hi⟩, hmC⟩
    obtain ⟨i, hi', hiso⟩ := hd'
    obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi'
    obtain rfl : h = k := Homeomorph.ext fun p =>
      n'.diagram.isDiagram.complexStructure.isEmbedding.injective
        ((congrFun hh.1.2.2.2.1 p).trans ((hdd p).trans (congrFun hk.1.2.2.2.1 p).symm))
    exact ⟨m, ⟨hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s), h, hk, hi⟩, hmC⟩
  transfer {d n n' m m'} _ hmn _ him _ := by
    rintro ⟨t, ht, htC⟩
    obtain ⟨i, hi, hb⟩ := exists_isTautologicalMap ht.1 him
    exact ⟨LinearEquiv.ofBijective i hb, hi, (hC.mem_iff ht.1 hi).2
      (hC.pushEquiv_of_lowerBody_eq ht.1 hmn ((hC.mem_iff ht.1 ht).1 htC))⟩

/-- **Continuity over one surface.**  The class contains the tautological maps of the isotopies that
keep the surface. -/
theorem of_isSideIsotopy {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy n.diagram.lowerBody Ψ) {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsTautologicalMap (Ψ 1) f s s n.diagram n.path n'.diagram n'.path m.toLinearMap) :
    C n n' m := by
  have hs := hm.1
  obtain ⟨-, k, hk, -⟩ := id hm
  have hbase : ∀ (m : FloerVertex X f s) (Ψ : ℝ → BasedDiffeomorphism X X),
      m.diagram.IsAdmissibleFor .minus s → IsSideIsotopy m.diagram.lowerBody Ψ →
      (∃ O, IsOpen O ∧ (∀ i, range (m.diagram.inclusion ∘ m.diagram.lower i) ⊆ O) ∧
        (∀ i, range (m.diagram.inclusion ∘ m.diagram.upper i) ⊆ O) ∧
        ∀ t p, m.diagram.inclusion p ∈ O → Ψ t (m.diagram.inclusion p) = m.diagram.inclusion p) →
      ∃ m', m.IsImage (Ψ 1) m' ∧ ∃ t : m.floerGroup ≃ₗ[(ZMod 2)[X]] m'.floerGroup,
        IsTautologicalMap (Ψ 1) f s s m.diagram m.path m'.diagram m'.path t.toLinearMap ∧
          C m m' t := by
    rintro m Ψ hadm hΨ ⟨O, hO, hl, hu, hfix⟩
    obtain ⟨l, l', hlm, him, hp, h, hh, hpert⟩ :=
      exists_sameGenerators_of_atRest m hadm hΨ hO hl hu hfix
    obtain ⟨i, hi, hb⟩ := exists_isTautologicalMap (hΨ.pushesForward s) him
    refine ⟨m.push (Ψ 1) (hΨ.pushesForward s), m.isImage_push _,
      hC.isSurfaceRelation.transfer hΨ.isIsotopicToId hlm (hΨ.image_eq 1) (m.isImage_push _) him
        ⟨LinearEquiv.ofBijective i hb, hi, hC.of_sameGenerators hp hh (hpert i hi)⟩⟩
  obtain ⟨t, ht, htC⟩ : ∃ t : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsTautologicalMap (Ψ 1) f s s n.diagram n.path n'.diagram n'.path t.toLinearMap ∧
        C n n' t := by
    rcases Nat.eq_zero_or_pos n.diagram.genus with hg | hg
    · have hS := n.diagram.isDiagram.complexStructure
      have : ConnectedSpace n.diagram.Surface :=
        (hS.isHeegaardSplitting.isOfType_inter.of_homeomorph ((hS.isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr hS.range_eq)).symm)).connectedSpace
      have h0 : ∀ i : Fin (n.diagram.genus + 1 - 1), False := fun i =>
        (Fin.cast (by rw [hg]) i : Fin 0).elim0
      obtain ⟨m', him, h⟩ := hbase n Ψ (SphereVertices.isAdmissibleFor_of_genus_eq_zero _ hg _ s) hΨ
        ⟨∅, isOpen_empty, fun i => (h0 i).elim, fun i => (h0 i).elim, fun _ _ h => h.elim⟩
      exact hC.isSurfaceRelation.transfer hΨ.isIsotopicToId rfl (hΨ.image_eq 1) ⟨k, hk⟩ him h
    · exact hC.isSurfaceRelation.of_isSideIsotopy (fun m Ψ _ => hbase m Ψ) hg hΨ ⟨k, hk⟩
  rwa [show m = t from LinearEquiv.ext fun x => LinearMap.congr_fun (hm.unique ht) x]

/-- A class without monodromy has one isomorphism for each pair of vertices on one surface. -/
theorem existsUnique (hone : ∀ n m, C n n m → m = LinearEquiv.refl _ _)
    (h : n.diagram.lowerBody = n'.diagram.lowerBody) : ∃! m, C n n' m := by
  obtain ⟨m, hm⟩ := hC.exists_of_lowerBody_eq n n' h
  refine ⟨m, hm, fun m' hm' => LinearEquiv.ext fun x => ?_⟩
  have h1 := LinearEquiv.congr_fun (hone n _ (hC.trans hm' (hC.symm hm))) x
  exact m.symm_apply_eq.1 h1

/-- Tautological maps respect a class without monodromy. -/
theorem comp_eq_comp (hone : ∀ n m, C n n m → m = LinearEquiv.refl _ _) {k k' : FloerVertex X f s}
    {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    {m' : k.floerGroup ≃ₗ[(ZMod 2)[X]] k'.floerGroup} (hm : C n n' m) (hm' : C k k' m')
    {t : n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup}
    {t' : n'.floerGroup →ₗ[(ZMod 2)[X]] k'.floerGroup}
    (ht : IsTautologicalMap d f s s n.diagram n.path k.diagram k.path t)
    (ht' : IsTautologicalMap d f s s n'.diagram n'.path k'.diagram k'.path t') :
    t' ∘ₗ m.toLinearMap = m'.toLinearMap ∘ₗ t := by
  have hs := ht.1
  obtain ⟨a, ha, rfl⟩ := hC.exists_comp_pushEquiv hs ht
  obtain ⟨a', ha', rfl⟩ := hC.exists_comp_pushEquiv hs ht'
  refine LinearMap.ext fun x => ?_
  have h1 := LinearEquiv.congr_fun (hone _ _ (hC.trans (hC.trans (hC.push hs hm) ha')
    (hC.symm (hC.trans ha hm')))) (n.pushEquiv hs x)
  have h2 := (a.trans m').symm_apply_eq.1 h1
  simpa [FloerVertex.pushIso_pushEquiv] using h2

end IsSurfaceClass

end FurtherProofs.FloerNaturality

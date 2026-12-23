import Canon.Khovanov.LinkCohomology
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.Torsion.Pairing
import Canon.Lemmas.Reidemeister.Assembly
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Classes of order two in the Khovanov cohomology of a link

A pairing modulo four on a planar code of a link gives an element of order two in the Khovanov
cohomology of the link.  The group is finitely generated, so it then has a cyclic direct summand
of even order.

## Main statements

* `KhovanovB.exists_addOrderOf_eq_two_khovanovCohomology`: from a pairing to the link.
* `AddCommGroup.exists_isCompl_isAddCyclic_even_of_addOrderOf_eq_two`: the cyclic summand.
* `KhovanovB.exists_cyclicSummand_khovanovCohomology`: the two together.
-/

open scoped Manifold DirectSum

namespace AddCommGroup

/-- A finitely generated abelian group with an element of order two has a finite cyclic direct
summand of even order. -/
theorem exists_isCompl_isAddCyclic_even_of_addOrderOf_eq_two {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] {x : G} (hx : addOrderOf x = 2) :
    ∃ S T : AddSubgroup G, IsCompl S T ∧ IsAddCyclic S ∧ 0 < Nat.card S ∧ Even (Nat.card S) := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := equiv_free_prod_directSum_zmod G
  have h2 : 2 • f x = 0 := by rw [← map_nsmul, ← hx, addOrderOf_nsmul_eq_zero, map_zero]
  have hfx : f x ≠ 0 := fun h => by
    rw [f.map_eq_zero_iff.1 h, addOrderOf_zero] at hx
    exact absurd hx (by decide)
  have h1 : (f x).1 = 0 := by
    have := congrArg Prod.fst h2
    rwa [Prod.smul_fst, Prod.fst_zero, smul_eq_zero_iff_right (by decide)] at this
  obtain ⟨i, hi⟩ : ∃ i, (f x).2 i ≠ 0 := by
    by_contra! h
    exact hfx (Prod.ext h1 (DFinsupp.ext h))
  have h2i : 2 • (f x).2 i = 0 := by
    let φ : (Fin n →₀ ℤ) × (⨁ k : ι, ZMod (p k ^ e k)) →+ ZMod (p i ^ e i) :=
      (DFinsupp.evalAddMonoidHom i).comp (AddMonoidHom.snd _ _)
    exact (map_nsmul φ 2 (f x)).symm.trans ((congrArg φ h2).trans (map_zero φ))
  have heven : Even (p i ^ e i) := by
    rw [Nat.even_iff]
    by_contra hodd
    have hcop : Nat.Coprime 2 (p i ^ e i) :=
      Nat.prime_two.coprime_iff_not_dvd.2 (by omega)
    have hu : IsUnit ((2 : ℕ) : ZMod (p i ^ e i)) := (ZMod.isUnit_iff_coprime 2 _).2 hcop
    rw [nsmul_eq_mul] at h2i
    exact hi ((IsUnit.mul_right_eq_zero hu).1 h2i)
  let pr : G →+ ZMod (p i ^ e i) :=
    ((DFinsupp.evalAddMonoidHom i).comp (AddMonoidHom.snd _ _)).comp f.toAddMonoidHom
  let inc : ZMod (p i ^ e i) →+ G := f.symm.toAddMonoidHom.comp
    ((AddMonoidHom.inr _ _).comp (DirectSum.of (fun k => ZMod (p k ^ e k)) i))
  have hpr : ∀ a, pr (inc a) = a := fun a => by
    change ((f (f.symm (0, DirectSum.of (fun k => ZMod (p k ^ e k)) i a))).2) i = a
    rw [f.apply_symm_apply]
    exact DirectSum.of_eq_same (β := fun k => ZMod (p k ^ e k)) i a
  have hinj : Function.Injective inc := Function.LeftInverse.injective hpr
  refine ⟨inc.range, pr.ker, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    have ha' : a = 0 := (hpr a).symm.trans (AddMonoidHom.mem_ker.1 ha)
    simp [ha']
  · rw [codisjoint_iff, eq_top_iff]
    intro g _
    rw [AddSubgroup.mem_sup]
    exact ⟨_, ⟨pr g, rfl⟩, g - inc (pr g), by simp [AddMonoidHom.mem_ker, hpr], by simp⟩
  · exact isAddCyclic_of_surjective (AddMonoidHom.ofInjective hinj)
      (AddMonoidHom.ofInjective hinj).surjective
  all_goals rw [← Nat.card_congr (AddMonoidHom.ofInjective hinj).toEquiv, Nat.card_zmod]
  · exact Nat.pow_pos (hp i).pos
  · exact heven

end AddCommGroup

namespace KhovanovB

open Diagram

/-- A pairing modulo four gives a class of order two in the shifted homology. -/
theorem exists_addOrderOf_eq_two_homology {D : PD} (hD : IsMergeSplit D) (o : D.Orientation)
    {i j : ℤ} (h : HasTwoTorsionPairing D i j) :
    ∃ i' j' : ℤ, ∃ a : homology ℤ D o i' j', addOrderOf a = 2 := by
  have key : ∀ a b : ℤ, a = i → b = j → ∃ x : bracketHomology ℤ D a b, addOrderOf x = 2 := by
    rintro a b rfl rfl
    exact exists_addOrderOf_eq_two_bracketHomology hD h
  exact ⟨i - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card,
    j + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card,
    key _ _ (by ring) (by ring)⟩

/-- Khovanov homology of a code over the integers is finitely generated. -/
theorem fg_homology (D : PD) (o : D.Orientation) (i j : ℤ) :
    AddGroup.FG (homology ℤ D o i j) := by
  have key : ∀ (K : Submodule ℤ (EnhancedState D → ℤ)) (B : Submodule ℤ K),
      AddGroup.FG (K ⧸ B) := fun K B => by
    have : AddGroup.FG K :=
      Module.Finite.iff_addGroup_fg.1 (Module.Finite.of_fg (IsNoetherian.noetherian K))
    exact AddGroup.fg_of_surjective (f := B.mkQ.toAddMonoidHom) (Submodule.mkQ_surjective B)
  exact key _ _

/-- The Khovanov cohomology of a link is the homology of each of its oriented codes. -/
theorem nonempty_khovanovCohomology_addEquiv {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD) (o : D.Orientation)
    (hd : D.IsDiagramOf o L) (i j : ℤ) :
    Nonempty (L.khovanovCohomology i j ≃+ homology ℤ D o i j) := by
  obtain ⟨e⟩ := nonempty_homologyEquiv_of_planarChain ℤ
    ((PD.exists_isDiagramOf_link L).choose_spec.choose_spec.planarChain hd) i j
  exact ⟨e.toAddEquiv⟩

/-- A pairing modulo four on a planar code of a link gives an element of order two in the
Khovanov cohomology of the link. -/
theorem exists_addOrderOf_eq_two_khovanovCohomology {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD) (o : D.Orientation)
    (hd : D.IsDiagramOf o L) (hD : IsMergeSplit D) {i j : ℤ}
    (h : HasTwoTorsionPairing D i j) :
    ∃ i' j' : ℤ, ∃ x : L.khovanovCohomology i' j', addOrderOf x = 2 := by
  obtain ⟨i', j', a, ha⟩ := exists_addOrderOf_eq_two_homology hD o h
  obtain ⟨e⟩ := nonempty_khovanovCohomology_addEquiv L D o hd i' j'
  exact ⟨i', j', e.symm a, by rw [← ha]; exact e.symm.addOrderOf_eq a⟩

/-- A pairing modulo four on a planar code of a link gives, in one bidegree of its Khovanov
cohomology, an element of order two and a cyclic direct summand of even order. -/
theorem exists_cyclicSummand_khovanovCohomology {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD) (o : D.Orientation)
    (hd : D.IsDiagramOf o L) (hD : IsMergeSplit D) {i j : ℤ}
    (h : HasTwoTorsionPairing D i j) :
    ∃ i' j' : ℤ, (∃ x : L.khovanovCohomology i' j', addOrderOf x = 2) ∧
      ∃ S T : AddSubgroup (L.khovanovCohomology i' j'), IsCompl S T ∧ IsAddCyclic S ∧
        0 < Nat.card S ∧ Even (Nat.card S) := by
  obtain ⟨i', j', x, hx⟩ := exists_addOrderOf_eq_two_khovanovCohomology L D o hd hD h
  obtain ⟨e⟩ := nonempty_khovanovCohomology_addEquiv L D o hd i' j'
  have := fg_homology D o i' j'
  have : AddGroup.FG (L.khovanovCohomology i' j') :=
    AddGroup.fg_of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective
  exact ⟨i', j', ⟨x, hx⟩,
    AddCommGroup.exists_isCompl_isAddCyclic_even_of_addOrderOf_eq_two hx⟩

end KhovanovB

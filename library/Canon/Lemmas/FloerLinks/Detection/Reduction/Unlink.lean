/-
Detection of the unlink from detection of split links and of the unknot.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.FloerLinks.Detection.Reduction.PartTop
import Canon.Lemmas.FloerLinks.Detection.Reduction.SplitGroups
import Canon.Lemmas.FloerLinks.Detection.Reduction.TrivialDiagram
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.StandardForms.KhovanovTorsion.PartCode
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Hedden and Ni's argument

Suppose that over the field of two elements a link with two points that act freely is split and
that a knot whose homology has dimension two is trivial.  Then a link whose module has rank one
over the algebra of all its points is trivial, by induction on the number of components: it is
split, and both groups again have modules of rank one.  The trivial link has such a module, so
the module detects the unlink.

## Main results

* `FloerLinks.Detection.Reduction.isotopicB_trivialLink_of_hasRankOne`: the induction.
* `FloerLinks.Detection.Reduction.detects_trivialLink_of_split_of_unknot`: the detection.
-/

open scoped Manifold
open Metric

namespace FloerLinks.Detection.Reduction

open Diagram Diagram.PD KhovanovB Knot StandardForms.KhovanovTorsion

/-- Two points that act freely split the link, over the field of two elements. -/
def FreeImpliesSplit : Prop :=
  ∀ {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D : PD)
    (o : D.Orientation) (e : D.Component ≃ Fin n)
    (p : Fin n → D.Edge), D.IsNumberedDiagramOfSphere o L e → IsBasepointFamily D e p →
      ∀ i j : Fin n, i ≠ j →
        (letI := basepointModule (ZMod 2) D ![p i, p j];
          Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D)) →
        ∃ L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink

/-- A knot whose homology over two elements has dimension two is trivial. -/
def RankTwoImpliesUnknot : Prop :=
  ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (D : PD) (o : D.Orientation),
    D.IsDiagramOfSphere o L →
    Module.finrank (ZMod 2) (TotalHomology (ZMod 2) D) = 2 →
      L.IsotopicB (trivialLink 1).toSphere

/-- A split link has two proper groups of components whose sublinks have modules of rank one when
the link has, and which make it trivial when they are trivial. -/
theorem exists_groups_of_hasRankOne {m : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hiso : L.IsotopicB L₀.toSphere) (hsplit : L₀.IsSplitLink) {D : PD} {o : D.Orientation}
    {e : D.Component ≃ Fin m} {p : Fin m → D.Edge} (hD : D.IsNumberedDiagramOfSphere o L e)
    (hp : IsBasepointFamily D e p) (h : HasRankOne (ZMod 2) D p) :
    ∃ (a : Fin 2 → ℕ) (f : ∀ i, Fin (a i) ↪ Fin m), (∀ i, 1 ≤ a i ∧ a i < m) ∧
      (∀ i, ∃ (P : PD) (oP : P.Orientation) (eP : P.Component ≃ Fin (a i))
        (q : Fin (a i) → P.Edge), P.IsNumberedDiagramOfSphere oP (L₀.sublink (f i)).toSphere eP ∧
          IsBasepointFamily P eP q ∧ HasRankOne (ZMod 2) P q) ∧
      ((∀ i, (L₀.sublink (f i)).IsotopicB (trivialLink (a i))) →
        L₀.IsotopicB (trivialLink m)) := by
  classical
  obtain ⟨L₂, L₃, E, S, c, h₂, h₃, hproj, hne, hne', hhigh, hlow, hsep⟩ :=
    exists_slab_diagram hsplit
  obtain ⟨P, oP, comp, par, hm⟩ := exists_presents E
  obtain ⟨eP, heP⟩ := hm.exists_componentEquiv
  have hP : P.IsNumberedDiagramOfSphere oP L eP :=
    ⟨L₀, E, comp, par, hiso, ⟨L₃, h₂.trans h₃, hproj⟩, hm, heP⟩
  -- the colours and the groups
  let g : Fin m → Fin 2 := fun k => if k ∈ S then 0 else 1
  let col : P.Component → Fin 2 := fun C => g (eP C)
  have hcol : ∀ c : P.Crossing, col (P.componentOf (c, 1)) = col (P.componentOf (c, 0)) := by
    intro c
    have he := (hm.2.1 c).1
    simp only [col, heP, g]
    by_cases h1 : comp (c, 1) ∈ S <;> by_cases h0 : comp (c, 0) ∈ S <;>
      simp only [h1, h0, if_true, if_false]
    · exact absurd he.symm (hsep _ h1 _ h0 _ _)
    · exact absurd he (hsep _ h0 _ h1 _ _)
  let a : Fin 2 → ℕ := fun i => Fintype.card {k : Fin m // g k = i}
  let f : ∀ i, Fin (a i) ↪ Fin m := fun i =>
    (Fintype.equivFin _).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hrange : ∀ i, Set.range (f i) = {k | g k = i} := fun i => by
    ext k
    constructor
    · rintro ⟨x, rfl⟩
      exact ((Fintype.equivFin {k : Fin m // g k = i}).symm x).2
    · intro hk
      exact ⟨Fintype.equivFin _ ⟨k, hk⟩, by simp [f]⟩
  have hsize : ∀ i, 1 ≤ a i ∧ a i < m := by
    intro i
    have hpos : ∀ i, 1 ≤ a i := fun i => by
      refine Fintype.card_pos_iff.2 ?_
      fin_cases i
      · exact ⟨⟨hne.some, if_pos hne.some_mem⟩⟩
      · exact ⟨⟨hne'.some, if_neg hne'.some_mem⟩⟩
    have hsum : a 0 + a 1 = m := by
      have := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
      rwa [Fintype.card_sigma, Fin.sum_univ_two, Fintype.card_fin] at this
    refine ⟨hpos i, ?_⟩
    have h0 := hpos 0
    have h1 := hpos 1
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;> omega
  -- the codes of the groups
  obtain ⟨Ed⟩ := nonempty_decomposition_partCode (g := col) hcol
  have hpart : ∀ i, ∃ (oQ : (partCode col i).Orientation)
      (eQ : (partCode col i).Component ≃ Fin (a i))
      (q : Fin (a i) → (partCode col i).Edge),
      (partCode col i).IsNumberedDiagramOfSphere oQ (L₀.sublink (f i)).toSphere eQ ∧
        IsBasepointFamily (partCode col i) eQ q := by
    intro i
    obtain ⟨oQ, hoQ⟩ := exists_orientation_cable_of_le_one (partWeight_le_one col i) oP
    obtain ⟨comp', par', hm'⟩ := hm.presents_cable_subdiagram (f := f i) heP
      (fun C => ⟨fun hC => if_pos (by rwa [hrange] at hC),
        fun hC => if_neg (by rwa [hrange] at hC)⟩) oQ hoQ
    obtain ⟨eQ, heQ⟩ := hm'.exists_componentEquiv
    obtain ⟨q, hq⟩ := exists_isBasepointFamily eQ
    exact ⟨oQ, eQ, q, ⟨L₀.sublink (f i), E.subdiagram (f i), comp', par', Link.IsotopicB.refl _,
      ⟨L₃.sublink (f i), (h₂.trans h₃).sublink _, hproj.subdiagram _⟩, hm', heQ⟩, hq⟩
  choose oQ eQ q hQ hq using hpart
  refine ⟨a, f, hsize, fun i => ⟨_, oQ i, eQ i, q i, hQ i, hq i, ?_⟩, fun ht => ?_⟩
  · -- the points of the groups meet every component once
    let p' : (Σ i, Fin (a i)) → P.Edge := fun z => partEdge Ed z.1 (q z.1 z.2)
    let π : (Σ i, Fin (a i)) → Fin m := fun z => eP (P.edgeComponent (p' z))
    have hπ : Function.Bijective π := by
      have hcomp : π = eP ∘ (fun z : Σ i, (partCode col i).Component => partComponent Ed z.1 z.2) ∘
          Equiv.sigmaCongrRight fun i => (eQ i).symm := by
        funext z
        simp only [π, p', edgeComponent_partEdge, Function.comp_apply]
        rw [Equiv.eq_symm_apply (eQ z.1) |>.2 (hq z.1 z.2)]
        rfl
      rw [hcomp]
      exact eP.bijective.comp ((partComponent_bijective Ed).comp (Equiv.bijective _))
    have hrank : HasRankOne (ZMod 2) P p' := by
      refine (h.comp_equiv (Equiv.ofBijective π hπ)).of_linearEquiv ?_
      exact nonempty_basepointModule_linearEquiv hD hP _ _ fun z => hp (π z)
    exact hrank.of_decomposition Ed q i
  · have hS0 : Set.range (f 0) = S := by
      ext k
      simp [hrange, g]
    have hS1 : Set.range (f 1) = Sᶜ := by
      ext k
      simp [hrange, g]
    exact h₂.trans (isotopicB_trivialLink_of_slab hhigh hlow (f 0) (f 1) hS0 hS1
      ((h₂.sublink _).symm.trans (ht 0)) ((h₂.sublink _).symm.trans (ht 1)))

/-- **A module of rank one makes a link trivial.** -/
theorem isotopicB_trivialLink_of_hasRankOne (hS : FreeImpliesSplit)
    (hU : RankTwoImpliesUnknot) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (D : PD)
      (o : D.Orientation)
      (e : D.Component ≃ Fin m) (p : Fin m → D.Edge), D.IsNumberedDiagramOfSphere o L e →
      IsBasepointFamily D e p → HasRankOne (ZMod 2) D p → L.IsotopicB (trivialLink m).toSphere := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm L D o e p hD hp h
    obtain rfl | hm2 := hm.eq_or_lt
    · exact hU L D o hD.isDiagramOfSphere (by simpa using h.1)
    · obtain ⟨L₀, hiso, hsplit⟩ := hS L D o e p hD hp ⟨0, by omega⟩ ⟨1, hm2⟩ (by simp)
        (h.free_pair (by simp))
      obtain ⟨a, f, ha, hpart, hglue⟩ := exists_groups_of_hasRankOne hiso hsplit hD hp h
      refine hiso.trans (hglue fun i => ?_).toSphere
      obtain ⟨P, oP, eP, q, hP, hq, hrank⟩ := hpart i
      exact Link.isotopic_toSphere_iff.1 (ih _ (ha i).2 (ha i).1 _ P oP eP q hP hq hrank)

/-- Every module of a diagram of the trivial link has rank one. -/
theorem hasRankOne_trivialLink {m : ℕ} {D : PD} {o : D.Orientation} {e : D.Component ≃ Fin m}
    {p : Fin m → D.Edge} (hD : D.IsNumberedDiagramOfSphere o (trivialLink m).toSphere e)
    (hp : IsBasepointFamily D e p) : HasRankOne (ZMod 2) D p := by
  obtain ⟨E, hE, hc⟩ := exists_isDiagramOf_unlink_crossingNumber_eq_zero m
  obtain ⟨P, oP, hP⟩ := exists_presents E
  have hP0 : P.numCrossings = 0 := hP.numCrossings_eq.trans hc
  obtain ⟨comp, par, hm⟩ := hP
  obtain ⟨eP, heP⟩ := hm.exists_componentEquiv
  have hPL : P.IsNumberedDiagramOfSphere oP (trivialLink m).toSphere eP :=
    ⟨unlink m, E, comp, par, (trivialLink_isotopic_unlink m).toSphere, hE, hm, heP⟩
  obtain ⟨q, hq⟩ := exists_isBasepointFamily eP
  exact (hasRankOne_of_numCrossings_eq_zero (ZMod 2) hP0 hq).of_linearEquiv
    (nonempty_basepointModule_linearEquiv hPL hD _ _ fun i => (hq i).trans (hp i).symm)

/-- **The module detects the unlink**, granted detection of split links and of the unknot. -/
theorem detects_trivialLink_of_split_of_unknot (hS : FreeImpliesSplit)
    (hU : RankTwoImpliesUnknot) {m : ℕ} (hm : 1 ≤ m)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {e : D.Component ≃ Fin m}
    {e' : D'.Component ≃ Fin m} {p : Fin m → D.Edge} {p' : Fin m → D'.Edge}
    (hD : D.IsNumberedDiagramOfSphere o L e)
    (hD' : D'.IsNumberedDiagramOfSphere o' (trivialLink m).toSphere e')
    (hp : IsBasepointFamily D e p) (hp' : IsBasepointFamily D' e' p')
    (hΦ : letI := basepointModule (ZMod 2) D p
      letI := basepointModule (ZMod 2) D' p'
      Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin m)]
        TotalHomology (ZMod 2) D')) :
    L.IsotopicB (trivialLink m).toSphere := by
  let := basepointModule (ZMod 2) D p
  let := basepointModule (ZMod 2) D' p'
  obtain ⟨Φ⟩ := hΦ
  exact isotopicB_trivialLink_of_hasRankOne hS hU hm L D o e p hD hp
    ((hasRankOne_trivialLink hD' hp').of_linearEquiv ⟨Φ.symm⟩)

end FloerLinks.Detection.Reduction

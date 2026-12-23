/-
The deformed complex of Batson and Seed along changes of crossings between different components.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Knot.SplittingNumber
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Diagram.ResolveAt
import Canon.Lemmas.Homfly.DiagramInvariant
import Canon.Lemmas.Khovanov.BatsonSeedComplex
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.DeformedChain
import Canon.Lemmas.Khovanov.DeformedDepth
import Canon.Lemmas.Khovanov.TotalHomology
import Canon.Lemmas.Knot.SplitBallsDiagram

/-!
# The deformed complex along changes of mixed crossings

Numbered diagrams of one link have filtered homotopy equivalent deformed complexes, a change of a
crossing between different components keeps the homology and raises the boundary depth by at most
one, and on a diagram without such crossings the deformed complex is the Khovanov complex.

## Main results

* `KhovanovB.filteredHomotopyEquiv_batsonSeed`: independence of the diagram and of the signs.
* `KhovanovB.batsonSeed_of_mixedChange`: one change of a crossing.
* `KhovanovB.batsonSeed_of_splittingSequence`: a sequence of changes ending at a split union.
* `KhovanovB.finrank_directSum_homology_eq_of_isDiagramOfSphere`: the total dimension of Khovanov
  homology depends on the link only.
-/

open scoped Manifold DirectSum
open Metric

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}

/-- A numbered diagram of a link is a diagram of it. -/
theorem IsNumberedDiagramOfSphere.isDiagramOfSphere {e : P.Component ≃ Fin k}
    (h : P.IsNumberedDiagramOfSphere o K e) : P.IsDiagramOfSphere o K := by
  obtain ⟨L, D, comp, par, hK, hD, hm, -⟩ := h
  exact ⟨L, hK, D, ⟨comp, par, hm⟩, hD⟩

/-- The components of every diagram of a link can be numbered. -/
theorem IsDiagramOfSphere.exists_numbering (h : P.IsDiagramOfSphere o K) :
    ∃ e : P.Component ≃ Fin k, P.IsNumberedDiagramOfSphere o K e := by
  obtain ⟨L, hK, D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨e, L, D, comp, par, hK, hD, hm, he⟩

/-- Every link of the 3-sphere has a numbered diagram. -/
theorem exists_isNumberedDiagramOfSphere
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin k),
      P.IsNumberedDiagramOfSphere o K e := by
  obtain ⟨P, o, e, L, D, comp, par, h⟩ := exists_numbered_marking K
  exact ⟨P, o, e, L, D, comp, par, h⟩

/-- A split union of knots has a numbered diagram in which every crossing is one of a component
with itself. -/
theorem exists_unmixed_numberedDiagram
    {κ : Fin k → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsSplitUnionOfKnots κ) :
    ∃ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin k),
      P.IsNumberedDiagramOfSphere o K e ∧ ∀ c, P.overComponent c = P.underComponent c := by
  obtain ⟨P, o, e, L, D, comp, par, hK, hproj, hm, he, -, hc, -⟩ :=
    exists_unmixed_code_of_balls h
  exact ⟨P, o, e, ⟨L, D, comp, par, hK, ⟨L, Knot.Link.IsotopicB.refl L, hproj⟩, hm, he⟩, hc⟩

end PD

end Diagram

namespace KhovanovB

open Diagram FilteredComplex

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The deformed complex of a numbered link.**  Two numbered diagrams of one link with sign
assignments have filtered homotopy equivalent deformed complexes. -/
theorem filteredHomotopyEquiv_batsonSeed {R : Type*} [CommRing R] {D D₂ : PD} {o : D.Orientation}
    {o₂ : D₂.Orientation} {e : D.Component ≃ Fin n} {e₂ : D₂.Component ≃ Fin n}
    (h : D.IsNumberedDiagramOfSphere o K e) (h₂ : D₂.IsNumberedDiagramOfSphere o₂ K e₂)
    (w : Fin n → R) {s : D.Crossing → ℤˣ} {s₂ : D₂.Crossing → ℤˣ} (hs : D.IsSignAssignment s)
    (hs₂ : D₂.IsSignAssignment s₂) :
    FilteredHomotopyEquiv (batsonSeedDifferential R D s fun a => w (e a))
      (fun p => batsonSeedFiltration R D o (-p)) (batsonSeedDifferential R D₂ s₂ fun a => w (e₂ a))
      (fun p => batsonSeedFiltration R D₂ o₂ (-p)) := by
  rw [batsonSeedDifferential_eq_deformedMatrix h.isDiagramOfSphere.isPlanar,
    batsonSeedDifferential_eq_deformedMatrix h₂.isDiagramOfSphere.isPlanar]
  simp only [batsonSeedFiltration_neg_apply]
  exact filteredHomotopyEquiv_of_numbered_markings h h₂ w hs hs₂

variable {F : Type*} [Field F]

/-- A filtered homotopy equivalence is one for the filtrations with the one step `⊤`. -/
theorem filteredHomotopyEquiv_top {M M' : Type*} [AddCommGroup M] [Module F M] [AddCommGroup M']
    [Module F M'] {d : M →ₗ[F] M} {G : ℤ → Submodule F M} {d' : M' →ₗ[F] M'}
    {G' : ℤ → Submodule F M'} (h : FilteredHomotopyEquiv d G d' G') :
    FilteredHomotopyEquiv d (fun _ => ⊤) d' (fun _ => ⊤) := by
  obtain ⟨f, g, k, k', h1, h2, h3, h4, -, -, -, -⟩ := h
  exact ⟨f, g, k, k', h1, h2, h3, h4, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- **One change of a crossing between different components.**  If `K'` arises from `K` by such a
change, then for pairwise different weights there are a numbered diagram of `K'`, pairwise
different weights and a sign assignment for it, such that the deformed complex of every numbered
diagram of `K` is homotopy equivalent to that of `K'`, and its boundary depth is at most one
more. -/
theorem batsonSeed_of_mixedChange
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : K.IsMixedCrossingChange K') {w : Fin n → F} (hw : Function.Injective w) {D : PD}
    {o : D.Orientation} {e : D.Component ≃ Fin n} (hD : D.IsNumberedDiagramOfSphere o K e)
    {s : D.Crossing → ℤˣ} (hs : D.IsSignAssignment s) :
    ∃ (D' : PD) (o' : D'.Orientation) (e' : D'.Component ≃ Fin n) (w' : Fin n → F)
      (s' : D'.Crossing → ℤˣ), D'.IsNumberedDiagramOfSphere o' K' e' ∧ Function.Injective w' ∧
        D'.IsSignAssignment s' ∧
        FilteredHomotopyEquiv (batsonSeedDifferential F D s fun a => w (e a)) (fun _ => ⊤)
            (batsonSeedDifferential F D' s' fun a => w' (e' a)) (fun _ => ⊤) ∧
          ∀ b : ℤ, 0 ≤ b →
            HasBoundaryDepth (batsonSeedDifferential F D' s' fun a => w' (e' a))
                (fun p => batsonSeedFiltration F D' o' (-p)) b →
              HasBoundaryDepth (batsonSeedDifferential F D s fun a => w (e a))
                (fun p => batsonSeedFiltration F D o (-p)) (b + 1) := by
  obtain ⟨P, oP, c, hc, hP, hP'⟩ := hK
  obtain ⟨eP, hnP⟩ := hP.exists_numbering
  obtain ⟨e', hn'⟩ := hP'.exists_numbering
  obtain ⟨sP, hsP⟩ := hP.isPlanar.exists_signs
  let w' : Fin n → F := fun i => w (eP (e'.symm i : P.Component))
  let s' : (P.crossingChange c).Crossing → ℤˣ := Function.update sP c (-sP c)
  have hw'e : ∀ a : P.Component, w' (e' a) = w (eP a) := fun a =>
    congrArg (fun x => w (eP x)) (e'.symm_apply_apply a)
  have hweight : batsonSeedWeight (D := P.crossingChange c) s' (fun a => w' (e' a)) =
      batsonSeedWeight sP fun a => w (eP a) := by
    funext x
    simp only [batsonSeedWeight]
    refine Eq.trans ?_ (P.weight_crossingChange c sP (fun a => w (eP a)) x)
    exact congrArg₂ (fun u v => ((s' x : ℤ) : F) * (u - v)) (hw'e _) (hw'e _)
  refine ⟨P.crossingChange c, oP.crossingChange c, e', w', s', hn',
    hw.comp (eP.injective.comp e'.symm.injective), P.signs_crossingChange c hsP, ?_, ?_⟩
  all_goals
    have hunit : IsUnit (batsonSeedWeight sP (fun a => w (eP a)) c) :=
      (batsonSeedWeight_ne_zero sP _ (hw.comp eP.injective) hc).isUnit
    have hequiv := filteredHomotopyEquiv_batsonSeed hD hnP w hs hsP
    have hdP := batsonSeedDifferential_eq_deformedMatrix (R := F) hP.isPlanar sP
      fun a => w (eP a)
    have hdP' := batsonSeedDifferential_eq_deformedMatrix (R := F) hP'.isPlanar s'
      fun a => w' (e' a)
    rw [hweight] at hdP'
  · refine (filteredHomotopyEquiv_top hequiv).trans ?_
    rw [hdP, hdP']
    exact filteredHomotopyEquiv_of_linearEquiv (changeChains P c hunit)
      (changeChains_vecMul P c hunit) fun _ _ => by simp
  · intro b hb hdepth
    refine (hequiv.hasBoundaryDepth_iff (batsonSeedDifferential_comp_self s _
      hD.isDiagramOfSphere.isPlanar hs) (batsonSeedDifferential_comp_self sP _ hP.isPlanar hsP)
      (batsonSeedFiltration_antitone o) (batsonSeedFiltration_antitone oP) (by omega)).2 ?_
    rw [hdP'] at hdepth
    rw [hdP]
    simp only [batsonSeedFiltration_neg_apply] at hdepth ⊢
    rw [hP'.card_component] at hdepth
    rw [hP.card_component]
    exact hasBoundaryDepth_crossingChange oP hunit (n : ℤ) hdepth

/-- On a diagram without crossings between different components the deformed differential is
Khovanov's. -/
theorem batsonSeedDifferential_eq_differential {R : Type*} [CommRing R] {D : PD}
    (hc : ∀ c, D.overComponent c = D.underComponent c) (s : D.Crossing → ℤˣ)
    (w : D.Component → R) : batsonSeedDifferential R D s w = differential R D := by
  have h0 : batsonSeedPerturbation R D s w = 0 := by
    rw [batsonSeedPerturbation_eq_sum_mixed, Finset.sum_eq_zero]
    intro c hc'
    exact absurd (hc c) (Finset.mem_filter.1 hc').2
  rw [batsonSeedDifferential, h0, add_zero]

/-- Khovanov's complex has boundary depth zero for the filtration. -/
theorem hasBoundaryDepth_zero_differential {R : Type*} [CommRing R] {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) :
    HasBoundaryDepth (differential R D) (fun p => batsonSeedFiltration R D o (-p)) 0 := by
  let deg : ℤ → EnhancedState D → Bool := fun p x =>
    decide (x.quantumDegree o - (Fintype.card D.Component : ℤ) ≤ -2 * p)
  let P : ℤ → Bool → Submodule R (EnhancedState D → R) := fun p b =>
    Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | deg p x = b})
  have hP : ∀ p b f, f ∈ P p b ↔ ∀ x, f x ≠ 0 → deg p x = b := fun p b f => by
    show f ∈ Submodule.span R _ ↔ _
    rw [mem_span_basisFun_iff]
    rfl
  have hd : ∀ p b, ∀ f ∈ P p b, differential R D f ∈ P p ((Equiv.refl Bool) b) := by
    intro p b f hf
    refine (hP p _ _).2 fun y hy => ?_
    obtain ⟨x, hx, -, hq⟩ := exists_of_differential_ne_zero hD o hy
    show decide _ = b
    rw [hq]
    exact (hP p b f).1 hf x hx
  refine hasBoundaryDepth_zero_of_graded (fun p => DegreeTotal.restr R (deg p) true)
    (fun p => LinearMap.ext fun f => DegreeTotal.restr_map (hP p) (hd p) true f)
    (fun p f => (mem_batsonSeedFiltration_iff o).2 fun x hx => ?_) fun p f hf => ?_
  · rw [DegreeTotal.restr_apply] at hx
    split_ifs at hx with h
    · exact of_decide_eq_true h
    · simp at hx
  · exact DegreeTotal.restr_of_mem (hP p) ((hP p true f).2 fun x hx =>
      decide_eq_true ((mem_batsonSeedFiltration_iff o).1 hf x hx))

/-- **A sequence of changes ending at a split union.**  If `b` changes of crossings between
different components lead from `K` to a split union of knots, then for every numbered diagram of
`K`, pairwise different weights and a sign assignment, the boundary depth of the deformed complex
is at most `b` and the deformed complex is homotopy equivalent to the Khovanov complex of a
diagram of the split union without crossings between different components. -/
theorem batsonSeed_of_splittingSequence {κ : Fin n → Knot.Link (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    ∀ (b : ℕ) (f : Fin (b + 1) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∀ i : Fin b, (f i.castSucc).IsMixedCrossingChange (f i.succ)) →
      (f (Fin.last b)).IsSplitUnionOfKnots κ →
      ∀ (w : Fin n → F), Function.Injective w → ∀ (D : PD) (o : D.Orientation)
        (e : D.Component ≃ Fin n), D.IsNumberedDiagramOfSphere o (f 0) e →
        ∀ s, D.IsSignAssignment s →
          HasBoundaryDepth (batsonSeedDifferential F D s fun a => w (e a))
              (fun p => batsonSeedFiltration F D o (-p)) b ∧
            ∃ (P : PD) (oP : P.Orientation), P.IsDiagramOfSphere oP (f (Fin.last b)) ∧
              (∀ c, P.overComponent c = P.underComponent c) ∧
              FilteredHomotopyEquiv (batsonSeedDifferential F D s fun a => w (e a)) (fun _ => ⊤)
                (differential F P) (fun _ => ⊤) := by
  intro b
  induction b with
  | zero =>
    intro f _ hsplit w hw D o e hD s hs
    obtain ⟨P, oP, eP, hnP, hunmixed⟩ := PD.exists_unmixed_numberedDiagram hsplit
    obtain ⟨sP, hsP⟩ := hnP.isDiagramOfSphere.isPlanar.exists_signs
    have hequiv := filteredHomotopyEquiv_batsonSeed hD hnP w hs hsP
    refine ⟨?_, P, oP, hnP.isDiagramOfSphere, hunmixed, ?_⟩
    · refine (hequiv.hasBoundaryDepth_iff (batsonSeedDifferential_comp_self s _
        hD.isDiagramOfSphere.isPlanar hs) (batsonSeedDifferential_comp_self sP _
        hnP.isDiagramOfSphere.isPlanar hsP) (batsonSeedFiltration_antitone o)
        (batsonSeedFiltration_antitone oP) le_rfl).2 ?_
      rw [batsonSeedDifferential_eq_differential hunmixed]
      exact hasBoundaryDepth_zero_differential hnP.isDiagramOfSphere.isPlanar oP
    · rw [batsonSeedDifferential_eq_differential hunmixed] at hequiv
      exact filteredHomotopyEquiv_top hequiv
  | succ b ih =>
    intro f hf hsplit w hw D o e hD s hs
    have h01 : (f 0).IsMixedCrossingChange (f (Fin.succ 0)) := hf 0
    obtain ⟨D', o', e', w', s', hD', hw', hs', hdim, hdepth⟩ :=
      batsonSeed_of_mixedChange h01 hw hD hs
    obtain ⟨hb, P, oP, hP, hunmixed, hPdim⟩ := ih (fun i => f i.succ)
      (fun i => by rw [Fin.succ_castSucc]; exact hf i.succ)
      (by rw [Fin.succ_last]; exact hsplit) w' hw' D' o' e' hD' s' hs'
    refine ⟨by exact_mod_cast hdepth b (Int.natCast_nonneg b) hb, P, oP, ?_, hunmixed,
      hdim.trans hPdim⟩
    rwa [← Fin.succ_last]

/-- **Invariance of the total dimension.**  Two diagrams of one link of the 3-sphere have
Khovanov homologies of one total dimension. -/
theorem finrank_directSum_homology_eq_of_isDiagramOfSphere {D D₂ : PD} {o : D.Orientation}
    {o₂ : D₂.Orientation} (h : D.IsDiagramOfSphere o K) (h₂ : D₂.IsDiagramOfSphere o₂ K) :
    Module.finrank F (⨁ b : ℤ × ℤ, homology F D o b.1 b.2) =
      Module.finrank F (⨁ b : ℤ × ℤ, homology F D₂ o₂ b.1 b.2) := by
  have e : ∀ b : ℤ × ℤ, Nonempty (homology F D o b.1 b.2 ≃ₗ[F] homology F D₂ o₂ b.1 b.2) :=
    fun b => nonempty_homologyEquiv_of_planarChain F
      (h.planarChain h₂ (Knot.Link.Equivalent.refl K)) b.1 b.2
  exact (DFinsupp.mapRange.linearEquiv fun b => (e b).some).finrank_eq

end KhovanovB

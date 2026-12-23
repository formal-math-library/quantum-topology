/-
The homology and the last pages of the deformed complex of Batson and Seed.
-/
import Canon.Lemmas.Diagram.LayeredCrossingChange
import Canon.Lemmas.Khovanov.BatsonSeedSplitting
import Canon.Lemmas.Khovanov.UnmixedHomology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The limit of the spectral sequence of Batson and Seed

Every link is turned into the split union of its components by finitely many changes of crossings
between different components.  So the homology of the deformed complex has the dimension of the
Khovanov homology of this split union, and the boundary depth is at most the length of every such
sequence of changes.

## Main results

* `KhovanovB.exists_splittingSequence`: the sequence; `Knot.Link.splittingNumber_ne_top`.
* `KhovanovB.finrank_directSum_homology_of_isSplitUnionOfKnots`: a split union of knots.
* `KhovanovB.nonempty_homology_equiv_splitUnion`: the homology of the deformed complex.
* `KhovanovB.exists_hasBoundaryDepth`, `KhovanovB.le_splittingNumber_of_pageDifferential_ne_zero`:
  degeneration.
-/

open scoped Manifold DirectSum
open Metric

namespace KhovanovB

open Diagram FilteredComplex

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Every link can be split.**  Finitely many changes of crossings between different components
lead from a link to the split union of its components, in their own order. -/
theorem exists_splittingSequence
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (b : ℕ) (f : Fin (b + 1) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      f 0 = K ∧ (∀ i : Fin b, (f i.castSucc).IsMixedCrossingChange (f i.succ)) ∧
        (f (Fin.last b)).IsSplitUnionOfKnots fun i => K.component i := by
  obtain ⟨P, o, e, hP⟩ := PD.exists_isNumberedDiagramOfSphere K
  exact PD.exists_mixed_crossingChange_sequence hP

/-- A split union of the components of a link, and a diagram of it. -/
theorem exists_splitUnion_diagram
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
        (o' : D'.Orientation),
      K'.IsSplitUnionOfKnots (fun i => K.component i) ∧ D'.IsDiagramOfSphere o' K' := by
  obtain ⟨b, f, -, -, hsplit⟩ := exists_splittingSequence K
  obtain ⟨P, o, e, hP⟩ := PD.exists_isNumberedDiagramOfSphere (f (Fin.last b))
  exact ⟨_, P, o, hsplit, hP.isDiagramOfSphere⟩

variable {F : Type} [Field F]

/-- **The Khovanov homology of a split union of knots** has as total dimension the product of
the total dimensions of the knots. -/
theorem finrank_directSum_homology_of_isSplitUnionOfKnots
    {κ : Fin n → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsSplitUnionOfKnots κ) {D : PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K)
    {Dc : Fin n → PD} {oc : ∀ i, (Dc i).Orientation}
    (hDc : ∀ i, (Dc i).IsDiagramOfSphere (oc i) (κ i)) :
    Module.finrank F (⨁ b : ℤ × ℤ, homology F D o b.1 b.2) =
      ∏ i, Module.finrank F (⨁ b : ℤ × ℤ, homology F (Dc i) (oc i) b.1 b.2) := by
  obtain ⟨P, oP, eP, L, Dp, comp, par, hK, hproj, hm, he, -, hu, hk⟩ :=
    PD.exists_unmixed_code_of_balls h
  have hP : P.IsDiagramOfSphere oP K :=
    ⟨L, hK, Dp, ⟨comp, par, hm⟩, L, Knot.Link.IsotopicB.refl L, hproj⟩
  rw [finrank_directSum_homology_eq_of_isDiagramOfSphere hD hP,
    finrank_directSum_homology F hP.isPlanar oP,
    finrank_homology_differential_of_unmixed F hproj hm he hu hk hDc]

/-- The total Khovanov homology of a planar diagram over a field is finite-dimensional. -/
theorem finiteDimensional_directSum_homology {D : PD} (hD : D.IsPlanar) (o : D.Orientation) :
    FiniteDimensional F (⨁ b : ℤ × ℤ, homology F D o b.1 b.2) := by
  obtain ⟨e⟩ := nonempty_directSum_homology_equiv_totalHomology F hD o
  exact Module.Finite.equiv e.symm

variable {D : PD} {o : D.Orientation} {e : D.Component ≃ Fin n} {s : D.Crossing → ℤˣ}
  {w : Fin n → F}

/-- The homology of the deformed complex has the product of the total dimensions of the Khovanov
homologies of the components as its dimension. -/
theorem finrank_homology_batsonSeedDifferential (hD : D.IsNumberedDiagramOfSphere o K e)
    (hw : Function.Injective w) (hs : D.IsSignAssignment s) {Dc : Fin n → PD}
    {oc : ∀ i, (Dc i).Orientation}
    (hDc : ∀ i, (Dc i).IsDiagramOfSphere (oc i) (K.component i)) :
    Module.finrank F (LinearMap.ker (batsonSeedDifferential F D s fun a => w (e a)) ⧸
        (LinearMap.range (batsonSeedDifferential F D s fun a => w (e a))).submoduleOf
          (LinearMap.ker (batsonSeedDifferential F D s fun a => w (e a)))) =
      ∏ i, Module.finrank F (⨁ b : ℤ × ℤ, homology F (Dc i) (oc i) b.1 b.2) := by
  obtain ⟨b, f, h0, hf, hsplit⟩ := exists_splittingSequence K
  obtain ⟨-, P, oP, hP, -, heq⟩ :=
    batsonSeed_of_splittingSequence b f hf hsplit w hw D o e (h0 ▸ hD) s hs
  obtain ⟨eq⟩ := heq.nonempty_homologyEquiv
  rw [eq.finrank_eq, ← finrank_directSum_homology F hP.isPlanar oP]
  exact finrank_directSum_homology_of_isSplitUnionOfKnots hsplit hP hDc

/-- **The deformed complex computes the Khovanov homology of the split union** of the
components. -/
theorem nonempty_homology_equiv_splitUnion (hD : D.IsNumberedDiagramOfSphere o K e)
    (hw : Function.Injective w) (hs : D.IsSignAssignment s)
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {D' : PD}
    {o' : D'.Orientation} (hK' : K'.IsSplitUnionOfKnots fun i => K.component i)
    (hD' : D'.IsDiagramOfSphere o' K') :
    Nonempty ((LinearMap.ker (batsonSeedDifferential F D s fun a => w (e a)) ⧸
        (LinearMap.range (batsonSeedDifferential F D s fun a => w (e a))).submoduleOf
          (LinearMap.ker (batsonSeedDifferential F D s fun a => w (e a)))) ≃ₗ[F]
      ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2) := by
  choose Dc oc ec hDc using fun i => PD.exists_isNumberedDiagramOfSphere (K.component i)
  have := finiteDimensional_directSum_homology (F := F) hD'.isPlanar o'
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [finrank_homology_batsonSeedDifferential hD hw hs fun i => (hDc i).isDiagramOfSphere,
    finrank_directSum_homology_of_isSplitUnionOfKnots hK' hD'
      fun i => (hDc i).isDiagramOfSphere]

/-- The boundary depth is bounded by the length of every sequence of changes that ends at a
split union of the components. -/
theorem hasBoundaryDepth_of_splittingNumber_lt (hD : D.IsNumberedDiagramOfSphere o K e)
    (hw : Function.Injective w) (hs : D.IsSignAssignment s) {r : ℕ}
    (hr : K.splittingNumber < r) :
    ∃ b : ℕ, b < r ∧ HasBoundaryDepth (batsonSeedDifferential F D s fun a => w (e a))
      (fun p => batsonSeedFiltration F D o (-p)) b := by
  rw [Knot.Link.splittingNumber, iInf_lt_iff] at hr
  obtain ⟨b, hb'⟩ := hr
  obtain ⟨⟨f, h0, hf, σ, hsplit⟩, hb⟩ := iInf_lt_iff.1 hb'
  exact ⟨b, by exact_mod_cast hb,
    (batsonSeed_of_splittingSequence b f hf hsplit w hw D o e (h0 ▸ hD) s hs).1⟩

/-- The boundary depth of the deformed complex is finite. -/
theorem exists_hasBoundaryDepth (hD : D.IsNumberedDiagramOfSphere o K e)
    (hw : Function.Injective w) (hs : D.IsSignAssignment s) :
    ∃ b : ℕ, HasBoundaryDepth (batsonSeedDifferential F D s fun a => w (e a))
      (fun p => batsonSeedFiltration F D o (-p)) b := by
  obtain ⟨b, f, h0, hf, hsplit⟩ := exists_splittingSequence K
  exact ⟨b, (batsonSeed_of_splittingSequence b f hf hsplit w hw D o e (h0 ▸ hD) s hs).1⟩

/-- **The splitting-number bound.**  The page differentials past the splitting number vanish. -/
theorem le_splittingNumber_of_pageDifferential_ne_zero (hD : D.IsNumberedDiagramOfSphere o K e)
    (hw : Function.Injective w) (hs : D.IsSignAssignment s)
    (hd : (batsonSeedDifferential F D s fun a => w (e a)) ∘ₗ
      (batsonSeedDifferential F D s fun a => w (e a)) = 0) {r : ℕ} {p : ℤ}
    (h : pageDifferential (batsonSeedDifferential F D s fun a => w (e a))
      (batsonSeedDifferential F D s fun a => w (e a))
      (batsonSeedDifferential F D s fun a => w (e a)) (fun p => batsonSeedFiltration F D o (-p))
      (fun p => batsonSeedFiltration F D o (-p)) (fun p => batsonSeedFiltration F D o (-p))
      (fun p => batsonSeedFiltration F D o (-p)) hd hd r p ≠ 0) : (r : ℕ∞) ≤ K.splittingNumber := by
  refine le_of_not_gt fun hr => h ?_
  obtain ⟨b, hb, hdepth⟩ := hasBoundaryDepth_of_splittingNumber_lt hD hw hs hr
  exact hdepth.pageDifferential_eq_zero (batsonSeedFiltration_antitone o) hd
    (by exact_mod_cast hb) p

/-- The spectral sequence converges to the homology. -/
theorem converges_batsonSeed (hD : D.IsPlanar) (hs : D.IsSignAssignment s)
    (v : D.Component → F) :
    Converges (batsonSeedDifferential F D s v) (batsonSeedDifferential F D s v)
      (fun p => batsonSeedFiltration F D o (-p)) (fun p => batsonSeedFiltration F D o (-p))
      (fun p => batsonSeedFiltration F D o (-p)) := by
  obtain ⟨p₀, p₁, htop, hbot⟩ := exists_batsonSeedFiltration_bounds (R := F) o
  have hanti := batsonSeedFiltration_antitone (R := F) o
  have hdec : ∀ p, batsonSeedFiltration F D o (-(p + 1)) ≤ batsonSeedFiltration F D o (-p) :=
    fun p => hanti (le_add_of_nonneg_right zero_le_one)
  have hle := batsonSeedDifferential_mem_batsonSeedFiltration (R := F) o s v hD
  refine converges_of_bounded _ _ _ _ _ (batsonSeedDifferential_comp_self s v hD hs) hdec hdec
    hdec hle hle (p₀ := p₀) (p₁ := p₁) (fun p hp => ?_) (hbot p₁ le_rfl) fun p => ?_
  · rw [htop p hp, htop p₀ le_rfl]
  · rw [htop p₀ le_rfl, Submodule.map_top]
    exact inf_le_right

/-- The limit terms together are the homology. -/
theorem nonempty_directSum_pageInfty_equiv_homology (hD : D.IsPlanar) (hs : D.IsSignAssignment s)
    (v : D.Component → F) :
    Nonempty ((⨁ p : ℤ, pageInfty (batsonSeedDifferential F D s v)
        (batsonSeedDifferential F D s v) (fun p => batsonSeedFiltration F D o (-p))
        (fun p => batsonSeedFiltration F D o (-p))
        (fun p => batsonSeedFiltration F D o (-p)) p) ≃ₗ[F]
      (LinearMap.ker (batsonSeedDifferential F D s v) ⧸
        (LinearMap.range (batsonSeedDifferential F D s v)).submoduleOf
          (LinearMap.ker (batsonSeedDifferential F D s v)))) := by
  obtain ⟨p₀, p₁, htop, hbot⟩ := exists_batsonSeedFiltration_bounds (R := F) o
  have hanti := batsonSeedFiltration_antitone (R := F) o
  have hd := batsonSeedDifferential_comp_self (R := F) s v hD hs
  have h₀ := htop p₀ le_rfl
  have hconst : ∀ p ≤ p₀, batsonSeedFiltration F D o (-p) = batsonSeedFiltration F D o (-p₀) :=
    fun p hp => (htop p hp).trans h₀.symm
  have hsup : (⨆ p : ℤ, batsonSeedFiltration F D o (-p)) = ⊤ :=
    top_le_iff.1 (h₀.ge.trans (le_iSup (fun p => batsonSeedFiltration F D o (-p)) p₀))
  obtain ⟨E⟩ := nonempty_directSum_pageInfty_equiv (batsonSeedDifferential F D s v)
    (batsonSeedDifferential F D s v) _ _ _ hd hanti hanti hanti hconst hconst (hbot p₁ le_rfl)
    (hbot p₁ le_rfl)
  obtain ⟨E'⟩ := Submodule.nonempty_subquotient_congr
    (M := (⨆ p : ℤ, batsonSeedFiltration F D o (-p)) ⊓
      LinearMap.ker (batsonSeedDifferential F D s v))
    (M' := LinearMap.ker (batsonSeedDifferential F D s v))
    (N := (⨆ p : ℤ, batsonSeedFiltration F D o (-p)).map (batsonSeedDifferential F D s v))
    (N' := LinearMap.range (batsonSeedDifferential F D s v))
    (by rw [hsup, top_inf_eq]) (by rw [hsup, Submodule.map_top])
  exact ⟨E.trans E'⟩

end KhovanovB

namespace Knot.Link

/-- The splitting number is finite. -/
theorem splittingNumber_ne_top {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.splittingNumber ≠ ⊤ := by
  obtain ⟨b, f, h0, hf, hsplit⟩ := KhovanovB.exists_splittingSequence K
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top b) (iInf₂_le b ⟨f, h0, hf, 1, ?_⟩)
  simpa using hsplit

end Knot.Link

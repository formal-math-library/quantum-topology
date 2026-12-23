/-
The numbers that enter the signature formula of Gordon and Litherland.
-/
import Canon.Knot.Signature
import Canon.Knot.SpanningSurface
import Canon.Knot.SurfaceEulerNumber
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.ArfLink
import Canon.Lemmas.Knot.GordonLitherland.InwardPush
import Canon.Lemmas.Knot.GordonLitherland.PushIn
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixLinkExistence
import Canon.Lemmas.Knot.Signature.Components
import Canon.Lemmas.Surface.TypeCompact

/-!
# The signature and the boundary Euler number

A link with at least one component has a signature, since a diagram gives the signature of all
its Seifert matrices, and isotopic links have the same one.  A spanning surface has exactly one
boundary Euler number `e`, and `2 e` is minus the sum of the transfer linking numbers of the
components.

## Main results

* `Knot.GordonLitherland.exists_isSignature`, `Knot.GordonLitherland.isSignature_of_isotopicB`.
* `Knot.GordonLitherland.exists_isBoundaryEulerNumber`,
  `Knot.GordonLitherland.two_mul_boundaryEulerNumber`.
* `Knot.GordonLitherland.isSpanningSurface_of_isOrientedSurface`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Matrix

noncomputable section

namespace Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- All Seifert matrices of a link have the same signature. -/
theorem seifertMatrixSignature_eq (hn : 0 < n) {r r' : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    {A' : Matrix (Fin r') (Fin r') ℤ} (hA : IsSeifertMatrix L A) (hA' : IsSeifertMatrix L A') :
    IsSignature.seifertMatrixSignature A' = IsSignature.seifertMatrixSignature A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_presents D
  have h := hA.signature_mul_two_eq_of_isDiagramOf (P := P) (o := o) ⟨D, hP, hD⟩
  have h' := hA'.signature_mul_two_eq_of_isDiagramOf (P := P) (o := o) ⟨D, hP, hD⟩
  simp only [IsSignature.seifertMatrixSignature]
  omega

/-- An oriented surface of a link with at least one component is a spanning surface of it. -/
theorem isSpanningSurface_of_isOrientedSurface (hn : 0 < n)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) : L.IsSpanningSurface F := by
  obtain ⟨⟨g, hg⟩, hint, hedge, -⟩ := h
  have hc : IsConnected F := isConnected_iff_connectedSpace.2 hg.connectedSpace
  exact ⟨isCompact_iff_compactSpace.2 hg.compactSpace,
    Link.component_inter_nonempty hc.isPreconnected
      (Link.subset_of_isSurfaceWithEdgeAt hedge) ⟨_, L.apply_mem_carrier ⟨0, hn⟩ 0⟩,
    hint, hedge⟩

/-- The signature of any Seifert matrix of a link is the signature of the link. -/
theorem isSignature_of_isSeifertMatrix (hn : 0 < n) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix L A) : IsSignature L (IsSignature.seifertMatrixSignature A) :=
  ⟨⟨r, A, hA⟩, fun _ _ hA' => seifertMatrixSignature_eq hn hA hA'⟩

/-- Every link with at least one component has a signature. -/
theorem exists_isSignature (hn : 0 < n) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ s : ℤ, IsSignature L s := by
  obtain ⟨r, A, hA⟩ := IsSeifertMatrix.exists_of_link hn L
  exact ⟨_, isSignature_of_isSeifertMatrix hn hA⟩

/-- A signature of a link is a signature of every isotopic link. -/
theorem isSignature_of_isotopicB {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {s : ℤ} (hs : IsSignature L s) : IsSignature L' s := by
  have key : ∀ {M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}, M.IsotopicB M' →
      ∀ {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}, IsSeifertMatrix M A → IsSeifertMatrix M' A := by
    intro M M' h r A hA
    obtain ⟨S, ν, ⟨hS, hint, hedge, hν, h1, ho⟩, hon⟩ := hA
    exact exists_seifertSurface_of_isotopic h hS hint hedge hν h1 ho hon
  obtain ⟨⟨r, A, hA⟩, hall⟩ := hs
  exact ⟨⟨r, A, key h hA⟩, fun r' A' hA' => hall r' A' (key h.symm hA')⟩

/-- Twice a boundary Euler number is minus the sum of the transfer linking numbers of the
components. -/
theorem two_mul_boundaryEulerNumber (hF : L.IsSpanningSurface F) {m : Fin n → Fin n → ℤ}
    (hm : ∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j)) {e : ℤ}
    (he : L.IsBoundaryEulerNumber F e) : 2 * e = -∑ i, ∑ j, m i j := by
  obtain ⟨-, v, hv, hin, hev⟩ := he
  obtain ⟨ε, hε, hmε⟩ := (hev.and (eventually_all.2 fun i => eventually_all.2 fun j =>
    hF.eventually_transferLinkingNumber_eq (hm i j) hv hin)).exists
  simp only [hε, hmε, ← Finset.mul_sum, mul_neg]

/-- A spanning surface has exactly one boundary Euler number. -/
theorem exists_isBoundaryEulerNumber (hF : L.IsSpanningSurface F) :
    ∃ e : ℤ, L.IsBoundaryEulerNumber F e ∧ ∀ e', L.IsBoundaryEulerNumber F e' → e' = e := by
  obtain ⟨v, hv, hin⟩ := hF.exists_inwardField
  obtain ⟨m, hm, -⟩ := hF.exists_transferLinkingNumber
  refine ⟨-∑ i, ∑ j, m i j / 2, ⟨hF, v, hv, hin, ?_⟩, fun e' he' => ?_⟩
  · filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
      hF.eventually_transferLinkingNumber_eq (hm i j) hv hin] with ε hε
    simp only [hε, Int.mul_ediv_cancel_left _ (two_ne_zero : (2 : ℤ) ≠ 0)]
  · have h := two_mul_boundaryEulerNumber hF hm he'
    obtain ⟨ε, hε⟩ := (eventually_all.2 fun i => eventually_all.2 fun j =>
      hF.eventually_transferLinkingNumber_eq (hm i j) hv hin).exists
    simp only [hε, Int.mul_ediv_cancel_left _ (two_ne_zero : (2 : ℤ) ≠ 0), ← Finset.mul_sum] at h ⊢
    linarith

end Knot.GordonLitherland

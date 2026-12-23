import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Canon.Published2.PlaneMap.FoldCoordinates

/-!
# Parts of families of surfaces with the form of a fold

A part of a family of surfaces with two times has the form of a fold when in one patch the times are
`(X, m(X) ± Y²)`.  This is the official normal form of a fold of the map of a surface to the plane,
in coordinates that depend smoothly on the parameter of the family.

## Main results

* `Published2.Links.CobordismLow.isFoldForm_iff`: the form of a fold is the official normal form.
* `Published2.Links.CobordismLow.exists_isPatchOf`: changes of coordinates of a patch.
-/

open Set Filter Canon.Bordism
open scoped Manifold ContDiff Topology
open Published2.PlaneMap (IsFoldCoordinates)
open _root_.CobordismLow.Sites (IsPatchOf IsFoldForm)

noncomputable section

namespace Published2.Links.CobordismLow

variable {l N : ℕ} {M W : Set (Point 2 l)} {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)}

/-- A patch of a family of surfaces may be read in other coordinates `H` of the planes. -/
theorem exists_isPatchOf (hφ : IsPatchOf M W dom φ)
    {H : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → Fin 2 → ℝ} (hH : IsSmoothAlongFibres H dom)
    (hinv : ∀ q ∈ dom, ∃ A : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ),
      (A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) = fibreDeriv H q)
    (hinj : InjOn (fun q => (H q, q.2)) dom) :
    ∃ G : OpenPartialHomeomorph ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)
        ((Fin 2 → ℝ) × Canon.TopologicalSimplex l),
      G.source = dom ∧ (∀ q, G q = (H q, q.2)) ∧
        IsPatchOf M W G.target fun y => φ (G.symm y) := by
  obtain ⟨G, rfl, hG, hGs⟩ := hH.exists_openPartialHomeomorph_of_injOn hφ.isOpen hinv hinj
  have hsnd : ∀ y ∈ G.target, (G.symm y).2 = y.2 := fun y hy =>
    (Prod.ext_iff.1 ((hG _).symm.trans (G.right_inv hy))).2
  have hleft : ∀ q ∈ G.source, G.symm (H q, q.2) = q := fun q hq => hG q ▸ G.left_inv hq
  have he : ∀ y ∈ G.target, G.symm y = ((G.symm y).1, y.2) := fun y hy =>
    Prod.ext rfl (hsnd y hy)
  have hsm : IsSmoothAlongFibres (fun y => φ (G.symm y)) G.target :=
    (hφ.smooth.comp hGs G.open_target hφ.isOpen fun y hy =>
      (congrArg (· ∈ G.source) (he y hy)).mp (G.map_target hy)).congr G.open_target fun y hy =>
        congrArg φ (he y hy)
  refine ⟨G, rfl, hG, G.open_target, hsm, fun y hy y' hy' h => ?_, fun y hy v v' h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine G.symm.injOn hy hy' (hφ.injOn (G.map_target hy) (G.map_target hy') (Prod.ext h1 ?_))
    rw [hsnd y hy, hsnd y' hy', h2]
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ G.source, (H q, q.2) = y :=
      ⟨_, G.map_target hy, (hG _).symm.trans (G.right_inv hy)⟩
    obtain ⟨A, hA⟩ := hinv q hq
    have h1 : fibreDeriv φ q =
        (fibreDeriv (fun y => φ (G.symm y)) (H q, q.2)).comp (fibreDeriv H q) := by
      refine (((hsm.hasFDerivAt hy).comp q.1 (hH.hasFDerivAt hq)).congr_of_eventuallyEq ?_).fderiv
      filter_upwards [(hφ.isOpen.preimage (Continuous.prodMk_left q.2)).mem_nhds hq] with e he
      exact congrArg φ (hleft _ he).symm
    refine A.symm.injective (hφ.injective_fibreDeriv q hq ?_)
    rw [h1, ← hA]
    simpa using h
  · rw [← hφ.image_eq]
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, G.map_target hy, congrArg (fun s => inclPoint N (φ (G.symm y), s)) (hsnd y hy)⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨G q, G.map_source hq, by simp only [hG, hleft q hq]⟩

/-- The coordinates `(Y, X)` of the plane. -/
def swapCoordinates : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

variable {ε : ℤˣ} {R : (ℝ → ℝ) → Prop}

/-- **The form of a fold.**  A part `W` of a family `M` of surfaces has the form of a fold with the
sign `ε` and a profile from the class `R` exactly when it has a patch with the following property.
For every parameter `s` the two times are on the patch those of a map of the plane with official
fold coordinates `κ s` of this sign, and the profile belongs to `R`.  The coordinates and the
profile depend smoothly on the parameter. -/
theorem isFoldForm_iff :
    IsFoldForm (ε : ℤ) R M W ↔
      ∃ (N : ℕ) (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l))
        (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ))
        (μ : ℝ × Canon.TopologicalSimplex l → ℝ)
        (κ : Canon.TopologicalSimplex l → OpenPartialHomeomorph (Fin 2 → ℝ) (ℝ × ℝ)),
        IsPatchOf M W dom φ ∧ IsSmoothAlongFibres μ univ ∧
        IsSmoothAlongFibres (fun q ↦ κ q.2 q.1) dom ∧ ∀ s, R (fun x ↦ μ (x, s)) ∧
          ∃ f x, IsFoldCoordinates 𝓘(ℝ, Fin 2 → ℝ) f x ε (fun x ↦ μ (x, s)) (κ s) ∧
            ∀ q, (q, s) ∈ dom → q ∈ (κ s).source ∧ f q = ((φ (q, s)).2 1, (φ (q, s)).2 0) := by
  constructor
  · rintro ⟨N, dom, φ, μ, hφ, hμ, hR, ht⟩
    refine ⟨N, dom, φ, μ, fun _ => swapCoordinates.toHomeomorph.toOpenPartialHomeomorph, hφ, hμ,
      .of_contDiff swapCoordinates.contDiff, fun s => ⟨hR s,
      fun q => ((ε : ℤ) * q 1 ^ 2 + μ (q 0, s), q 0), 0, ⟨?_, mem_univ _, rfl, ?_, fun _ _ => rfl⟩,
      fun q hq => ⟨mem_univ _, ?_⟩⟩⟩
    · exact fun x => swapCoordinates.toDiffeomorph.isLocalDiffeomorph x
    · exact fun x _ => (hμ.1 (x, s) (mem_univ _)).contDiffWithinAt
    · rw [(ht _ hq).1, (ht _ hq).2, add_comm]
  · rintro ⟨N, dom, φ, μ, κ, hφ, hμ, hκ, h⟩
    have hsrc : ∀ q ∈ dom, q.1 ∈ (κ q.2).source := fun q hq => by
      obtain ⟨-, f, x, -, hf⟩ := h q.2
      exact (hf q.1 hq).1
    obtain ⟨G, rfl, hG, hφ'⟩ := exists_isPatchOf hφ
      (hκ.comp_left swapCoordinates.symm.toContinuousLinearMap) (fun q hq => by
        obtain ⟨-, f, x, hx, -⟩ := h q.2
        let D : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ :=
          (hx.isLocalDiffeomorphOn ⟨q.1, hsrc q hq⟩).mfderivToContinuousLinearEquiv (by simp)
        have hD : (D : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ) = fderiv ℝ (κ q.2) q.1 := mfderiv_eq_fderiv
        refine ⟨D.trans swapCoordinates.symm, .trans ?_ (swapCoordinates.symm.comp_fderiv).symm⟩
        rw [← hD]
        rfl) (by
        rintro ⟨e, s⟩ he ⟨e', s'⟩ he' h'
        obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h'
        exact Prod.ext ((κ s).injOn (hsrc _ he) (hsrc _ he') (swapCoordinates.symm.injective h1))
          rfl)
    refine ⟨N, G.target, _, μ, hφ', hμ, fun s => (h s).1, fun y hy => ?_⟩
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ G.source, G q = y := ⟨_, G.map_target hy, G.right_inv hy⟩
    obtain ⟨-, f, x, hx, hf⟩ := h q.2
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hf q.1 hq).2.symm.trans (hx.eq_normalForm _ (hsrc _ hq)))
    simp only [G.left_inv hq]
    rw [hG]
    exact ⟨h2, h1.trans (add_comm _ _)⟩

end Published2.Links.CobordismLow

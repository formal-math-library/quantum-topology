import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.FrameSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PartClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Realisation

/-!
# The parts of a rational homology sphere

On a pointed diagram of a rational homology sphere the matrix of intersection numbers is not
singular and the generators fall into as many parts as the absolute value of its determinant.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.6.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_parts_of_isRationalHomologySphere`:
  the count. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **As many parts as the determinant.** -/
theorem exists_parts_of_isRationalHomologySphere
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {P : PointedDiagram} (hk : P.k = 1)
    (hP : P.IsDiagramOf o) :
    (intersectionMatrix P.lower P.upper).det ≠ 0 ∧
      ∃ rep : Fin (intersectionMatrix P.lower P.upper).det.natAbs → P.Generator,
        ∀ i j, rep j ∈ part P (rep i) → i = j := by
  have hla := MOV.isPreconnected_of_component hk P.lower_component
  have hub := MOV.isPreconnected_of_component hk P.upper_component
  have hpart := fun x y : P.Generator => (mem_part_iff hk (x := x) (y := y)).1
  obtain ⟨g, k, d, hd₁, hd, S, hS, a, b, w, ha, hb, hA, hB, htr, hw, hwm, hlc, huc⟩ := P
  obtain rfl : k = 1 := hk
  obtain rfl : g = d := by omega
  obtain ⟨H₁, H₂, ι, hι⟩ := hP
  have hwi : ι ∘ w = fun _ => ι (w 0) := funext fun m => congrArg (ι ∘ w) (Fin.eq_zero m)
  have hι' : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i : Fin (g + 1 - 1) => ι ∘ a i)
      (fun i : Fin (g + 1 - 1) => ι ∘ b i) (fun _ => ι (w 0)) ι := hwi ▸ hι
  have haz : IsAttachingFamily a (w 0) := ⟨ha, hA, hla, fun h => hwm 0 (Or.inl h)⟩
  have hbz : IsAttachingFamily b (w 0) := ⟨hb, hB, hub, fun h => hwm 0 (Or.inr h)⟩
  have hab := isTransversePair_of_crosses htr
  have hdet := NegativeDefinite.det_ne_zero_of_isRationalHomologySphere haz hbz hab hι' hY
  refine ⟨hdet, ?_⟩
  have : Nonempty S := ⟨w 0⟩
  obtain ⟨_, _, _, lab, -, -, hfin, hcard, hlab, hodd, -⟩ :=
    CrossingRing.exists_label_turns_of_isComplexHeegaardDiagram hY hι' hd
  have := hfin
  have hord := NegativeDefinite.natAbs_det_eq_firstHomologyOrder haz hbz hab hι'
  let e := (Finite.equivFinOfCardEq (hcard.trans hord.symm)).symm
  choose rep hrep using fun η => Set.nonempty_of_ncard_ne_zero (hodd η).pos.ne'
  refine ⟨rep ∘ e, fun i j h => e.injective ?_⟩
  have he := (hlab _ _).1 (hpart _ _ h)
  rwa [comp_apply, comp_apply, show lab (rep (e i)) = e i from hrep _,
    show lab (rep (e j)) = e j from hrep _] at he

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end

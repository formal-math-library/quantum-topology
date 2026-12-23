/-
The dual graph of the tetrahedral sphere as a network of the bare sphere.
-/
import Canon.Lemmas.DefectTQFT.FRS.BareSphere
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue
import Canon.Lemmas.DefectTQFT.RTDefect.TetrahedralRibbonGraph

/-!
# The tetrahedral sphere's dual graph as a network

The graph dual to the tetrahedral sphere, with the coproduct of an algebra at the positive triangles
and the product at the negative ones, is a network of the round sphere without insertions.

## Main definitions

* `DefectTQFT.RTDefect.TetrahedralGraph.network`: the network.
-/

open CategoryTheory MonoidalCategory Manifold Module Set RibbonGraphB BordismB
open DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff MonObj ComonObj

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect.TetrahedralGraph

/-- A ribbon of the graph on the sheet. -/
def sheetCore (r : Fin 6) (s : ℝ) : Sheet :=
  toSheet (coreOf r s)

/-- A square of the graph on the sheet. -/
def sheetSquare (c : Fin 4) (q : ℝ × ℝ) : Sheet :=
  toSheet (squareOf c q)

theorem contMDiff_sheetCore (r : Fin 6) : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (sheetCore r) :=
  toSheet.contMDiff.comp (contMDiff_core (edgeOf r).1 (edgeOf r).2)

theorem contMDiff_sheetSquare (c : Fin 4) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (sheetSquare c) :=
  toSheet.contMDiff.comp (contMDiff_square (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2)

/-- The velocity of a ribbon on the sheet. -/
theorem mfderivWithin_sheetCore (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (sheetCore r) (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet (coreOf r s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (coreOf r) s (1 : ℝ)) := by
  rw [mfderivWithin_eq_mfderiv (((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt)
    ((contMDiff_sheetCore r).mdifferentiableAt (by simp))]
  exact _root_.mfderiv_comp_apply s (toSheet.mdifferentiable (by simp) _)
    ((contMDiff_core (edgeOf r).1 (edgeOf r).2).mdifferentiableAt (by simp)) _

/-- The derivative of a square on the sheet. -/
theorem squareDeriv_sheetSquare (c : Fin 4) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    squareDeriv (sheetSquare c) q v =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet (squareOf c q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (squareOf c) q v) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  unfold squareDeriv
  rw [mfderivWithin_eq_mfderiv hu ((contMDiff_sheetSquare c).mdifferentiableAt (by simp))]
  exact _root_.mfderiv_comp_apply q (toSheet.mdifferentiable (by simp) _)
    ((contMDiff_square _ _ _).mdifferentiableAt (by simp)) _

/-- The derivative of the identity of the sphere, as a map to the sheet, is injective. -/
theorem injective_mfderiv_toSheet (p : S2) :
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) toSheet p) := by
  obtain ⟨L, hL, -⟩ := preserves_toSheet p
  exact fun v w h => L.injective ((hL v).trans (h.trans (hL w).symm))

/-- The derivatives of the identity of the sphere at equal points. -/
theorem toSheetDifferential_congr {p p' : S2} (h : p = p') {z z' : EuclideanSpace ℝ (Fin 2)}
    (hz : z = z') : (mfderiv (𝓡 2) (𝓡∂ 2) toSheet p z : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet p' z' := by
  subst h hz
  rfl

/-- The ribbons on the sheet are regular. -/
theorem mfderivWithin_sheetCore_ne_zero (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (sheetCore r) (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠
      0 := by
  rw [mfderivWithin_sheetCore r hs]
  intro h
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) toSheet (coreOf r s)
  exact (core_regular (edgeOf_lt r)).2 s (injective_mfderiv_toSheet _ (h.trans (map_zero L).symm))

/-- A square that preserves orientation is positive. -/
theorem isPositivePair_of_preservesAt {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) 1 X]
    {o : Manifold.Orientation (𝓡∂ 2) X} {g : ℝ × ℝ → X} {q : ℝ × ℝ} (h2 : 2 = finrank ℝ (ℝ × ℝ))
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      ((Basis.finTwoProd ℝ).reindex (finCongr h2)).orientation).PreservesAt o g q) :
    IsPositivePair o (g q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (0, 1)) := by
  obtain ⟨L, hL, ho⟩ := h
  let b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
    (Basis.finTwoProd ℝ).reindex (finCongr h2)
  have hb : ∀ j : Fin 2, b (Fin.cast h2 j) = (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) j := fun j => by
    refine (Basis.reindex_apply (Basis.finTwoProd ℝ) (finCongr h2) _).trans ?_
    fin_cases j
    · exact Basis.finTwoProd_zero ℝ
    · exact Basis.finTwoProd_one ℝ
  refine ⟨(b.map L).reindex (finCongr L.finrank_eq), fun i => ?_, ?_⟩
  · rw [Basis.reindex_apply, Basis.map_apply]
    refine (hL _).trans ?_
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = Fin.cast finrank_euclideanSpace_fin.symm j :=
      ⟨Fin.cast finrank_euclideanSpace_fin i, rfl⟩
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q) (hb j)).trans ?_
    fin_cases j <;> rfl
  · rw [Basis.orientation_reindex, Basis.orientation_map]
    exact ho

/-- The squares on the sheet have its orientation. -/
theorem isPositivePair_sheetSquare (c : Fin 4) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    IsPositivePair sheetOrientation (sheetSquare c q) (squareDeriv (sheetSquare c) q (1, 0))
      (squareDeriv (sheetSquare c) q (0, 1)) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  unfold squareDeriv
  rw [mfderivWithin_eq_mfderiv hu ((contMDiff_sheetSquare c).mdifferentiableAt (by simp))]
  exact isPositivePair_of_preservesAt (by simp [Module.finrank_prod])
    ((preserves_toSheet (squareOf c q)).comp
      (preservesAt_square (triangleOf_lt c).1 (triangleOf_lt c).2 q (by simp [Module.finrank_prod]))
      (toSheet.mdifferentiable (by simp) _) ((contMDiff_square _ _ _).mdifferentiableAt (by simp)))

/-- The ends of the ribbons on the sheet are attached to the squares. -/
theorem isAttachedAt_sheetCore {c : Fin 4} {top : Bool} {b : Fin 6 × Bool} {x : ℝ}
    (he : b.2 = !top) (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : Attached (edgeOf b.1).1 (edgeOf b.1).2 (triangleOf c).1 (triangleOf c).2.1
      (triangleOf c).2.2 (level b.2) x (level top)) :
    FRS.IsAttachedAt (fun s => (sheetCore b.1 s, (0 : ℝ))) (fun _ => (0, 1)) (sheetSquare c) b.2
      top x := by
  obtain ⟨hpt, u, w, hw, hv⟩ := h
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨⟨hx.1.le, hx.2.le⟩, by cases top <;> simp [level]⟩
  have hl : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
  have hd : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (sheetCore b.1) (Icc 0 1) (level b.2) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = u • squareDeriv (sheetSquare c) (x, level top) (1, 0) +
        w • squareDeriv (sheetSquare c) (x, level top) (0, 1) := by
    rw [mfderivWithin_sheetCore b.1 hl, squareDeriv_sheetSquare c hq, squareDeriv_sheetSquare c hq]
    refine (toSheetDifferential_congr hpt hv).trans ?_
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet (squareOf c (x, level top))
    exact (map_add L _ _).trans (congrArg₂ (· + ·) (map_smul L _ _) (map_smul L _ _))
  refine ⟨Prod.ext (congrArg toSheet hpt) rfl, ⟨outward top * u, w, hw, ?_⟩, rfl⟩
  rw [curveVelocity_slice hl
    ((contMDiff_sheetCore b.1).contMDiffOn _ hl |>.mdifferentiableWithinAt (by simp))]
  refine Prod.ext ((congrArg (-outward b.2 • ·) hd).trans ?_) (smul_zero _)
  have e : -outward b.2 = outward top := by rw [he]; cases top <;> simp [outward]
  have key : ∀ y z : EuclideanSpace ℝ (Fin 2), -outward b.2 • (u • y + w • z) =
      (outward top * u) • y + (w * outward top) • z := fun y z => by
    rw [e, smul_add, smul_smul, smul_smul, mul_comm w]
  exact key _ _

/-- Equal points of squares on the sheet are one point of one square. -/
theorem sheetSquare_injective {c c' : Fin 4} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : sheetSquare c q = sheetSquare c' q') : c = c' ∧ q = q' := by
  have h' : squareOf c q = squareOf c' q' := toSheet.injective h
  obtain rfl := eq_of_squareOf_eq hq hq' h'
  exact ⟨rfl, square_injective (triangleOf_lt c).1 (triangleOf_lt c).2 h'⟩

/-- Equal points of ribbons on the sheet are one point of one ribbon. -/
theorem sheetCore_injective {r r' : Fin 6} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : sheetCore r s = sheetCore r' s') : r = r' ∧ s = s' := by
  have h' : coreOf r s = coreOf r' s' := toSheet.injective h
  obtain ⟨e1, e2⟩ := edge_eq_of_core_eq (edgeOf_lt r) (edgeOf_lt r') hs hs' h'
  obtain rfl := edgeOf_injective (Prod.ext e1 e2)
  exact ⟨rfl, (core_regular (edgeOf_lt r)).1 h'⟩

/-- Ribbons on the sheet meet squares where they are attached. -/
theorem eq_end_of_sheetCore_eq {r : Fin 6} {c : Fin 4} {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : sheetCore r s = sheetSquare c q) :
    ∃ e top, (r, e) ∈ graph.legs c top ∧ s = level e ∧ q.2 = level top := by
  have h' : coreOf r s = squareOf c q := toSheet.injective h
  obtain ⟨e, rfl⟩ : ∃ e, s = level e := by
    rcases eq_end_of_core_eq_square (edgeOf_lt r) (triangleOf_lt c).1 (triangleOf_lt c).2 hs
      hq.1 hq.2 h' with rfl | rfl
    · exact ⟨false, by simp [level]⟩
    · exact ⟨true, by simp [level]⟩
  obtain ⟨c', top, hb⟩ := exists_leg (r, e)
  obtain ⟨x, -, hx⟩ := forall₂_exists_of_mem (legs_attachedTo c' top) hb
  obtain ⟨-, hxI, hpt, -⟩ := hx
  have hq' : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨⟨hxI.1.le, hxI.2.le⟩, by cases top <;> simp [level]⟩
  have e2 : squareOf c q = squareOf c' (x, level top) := h'.symm.trans hpt
  obtain rfl := eq_of_squareOf_eq hq hq' e2
  exact ⟨e, top, hb, rfl,
    congrArg Prod.snd (square_injective (triangleOf_lt c).1 (triangleOf_lt c).2 e2)⟩

/-- The vertical framing of a curve of the slice is continuous. -/
theorem framing_continuousOn_slice {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] {f : ℝ → X} {I : Set ℝ}
    (hf : ContinuousOn f I) :
    ContinuousOn (fun s => (⟨(f s, (0 : ℝ)), ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X × ℝ))) I :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := X)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn
    (((Bundle.contMDiff_zeroSection ℝ (fun x : X => TangentSpace (𝓡∂ 2) x)
      (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn
        hf).prodMk
      (continuousOn_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))

/-- The vertical framing of a ribbon on the sheet is not tangent to it. -/
theorem linearIndependent_sheetCore (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![curveVelocity (fun t => (sheetCore r t, (0 : ℝ))) s,
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)] := by
  rw [curveVelocity_slice hs
    ((contMDiff_sheetCore r).contMDiffOn _ hs |>.mdifferentiableWithinAt (by simp))]
  exact linearIndependent_slice (mfderivWithin_sheetCore_ne_zero r hs)

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] (A : C) [FrobeniusObj A]

/-- The dual graph of the tetrahedral sphere, with the coproduct at the positive triangles and the
product at the negative ones, as a network of the round sphere without insertions. -/
def network : Network (BareSphere.sheet k A) :=
  Network.mk graph (colouring A) (fun _ => .vertex) (fun r s => (sheetCore r s, 0))
    (fun _ _ => (0, 1)) sheetSquare (fun _ => rfl) (fun _ => rfl)
    (fun r => ((contMDiff_sheetCore r).prodMk contMDiff_const).contMDiffOn)
    (fun r => framing_continuousOn_slice (contMDiff_sheetCore r).continuous.continuousOn)
    (fun r s hs => linearIndependent_sheetCore r hs)
    (fun c => (contMDiff_sheetSquare c).contMDiffOn)
    (fun c q _ => not_not.1 fun h => notMem_boundary_sheet _
      ((𝓡∂ 2).compl_interior.subset h))
    (fun c q hq => isPositivePair_sheetSquare c hq)
    (fun c c' q hq q' hq' h => sheetSquare_injective hq hq' h)
    (fun r r' s hs s' hs' h => sheetCore_injective hs hs' (Prod.ext_iff.1 h).1)
    (fun r c s hs q hq h => eq_end_of_sheetCore_eq hs hq (Prod.ext_iff.1 h).1)
    (fun c top => ⟨legPosition c top,
      by fin_cases c <;> cases top <;> simp [legPosition, List.sortedLT_iff_pairwise] <;> norm_num,
      by fin_cases c <;> cases top <;> simp [legPosition] <;> norm_num,
      (legs_attachedTo c top).imp fun b x ⟨he, hx, h⟩ => isAttachedAt_sheetCore he hx h⟩)

end DefectTQFT.RTDefect.TetrahedralGraph

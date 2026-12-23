/-
A trisection with a swept side is stably equivalent to a triple of a generic field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.SurfaceRate
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Normalise.Built
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Standard.Standardise
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Base
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Bend
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Glue
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.MoveSweep
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Side
import Canon.Trisection.Proofs.Standard.BendUnique

/-!
# Triples of fields from swept sides

If the side of the first piece on the boundary of the model of the middle piece has a sweep, the
trisection is the pieces of a Morse function, and after the walls are built anew over their side it
is carried to a triple of the field of that function.

## Main results

* `HandleCalculus.Trisect.exists_isFieldTriple_of_hasSweep`: a swept side gives a field triple.
* `HandleCalculus.Trisect.exists_isFieldTriple_of_isTrisection`: so does every trisection after
  stabilisations.
-/

noncomputable section

open Set Filter Function Topology Canon HandleCalculus.Cerf
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

open PieceSplitting Relation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- **A swept side gives a field triple.**  A trisection whose first piece has, on the boundary of
the model of the middle piece, a side with a sweep is carried to a triple of a generic field. -/
theorem exists_isFieldTriple_of_hasSweep (o : Manifold.Orientation (𝓡 4) M)
    (hT : IsTrisection g k T) {f : E4 → M} (hf : IsPieceMap T 1 (k 1) f)
    (hsw : HasSweep (k 1) (interior ((f ∘ incl) ⁻¹' T 0))) :
    ∃ X S, IsGenericField X ∧ IsFieldTriple X S ∧ IsCarried o T S := by
  obtain ⟨n, h, e, W, K, S, hS, -⟩ := hsw
  have : CompactSpace M := hT.compactSpace
  obtain ⟨F, X, φ, Wl, hF, hXF, hN, hWall, rfl, hWs, hrate⟩ :=
    exists_sweptNode hT hf.continuousOn hf.injOn hf.image_eq hf.isLocalDiffeomorphOn hf.corner
      rfl hS
  obtain ⟨g₀, hg₀, hgood⟩ := hS.exists_isGoodSide
  obtain ⟨N, κ, S', g', hconn, hκ, hS', hlift, hg', hgood'⟩ :=
    hWall.exists_levelCopy_isGoodSide o hT hf.continuousOn hf.injOn hf.image_eq
      hf.isLocalDiffeomorphOn hf.corner rfl hN.isTubeSystem (fun _ _ => rfl) hg₀ hgood
  obtain ⟨ν, v, hA, hside, hev⟩ := hWall.exists_isCarried_builtWalls hWs hrate o
  -- a scale and a radius at which the built walls are a scale and are reached
  obtain ⟨δ₀, hδ₀, hbuilt⟩ := hA.exists_isBuilt
  obtain ⟨δ, hev', hδ⟩ := (hev.and (Ioc_mem_nhdsGT hδ₀)).exists
  obtain ⟨η, hs, -⟩ := hbuilt δ hδ
  obtain ⟨η', ⟨-, hcarry⟩, hη'⟩ := (hev'.and (Ioc_mem_nhdsGT hs.pos)).exists
  have hs' : IsScale X φ ⟨Wl.right, ν, v⟩ δ η' :=
    ⟨hη'.1, hs.scale_pos, hs.thin, fun r hr => hs.walls r ⟨hr.1, hr.2.trans hη'.2⟩⟩
  refine ⟨X, _, ⟨⟨F, hF, hXF⟩, φ, _, hN⟩, ⟨φ, _, hN, ?_⟩, hcarry⟩
  refine ⟨(twoSet_subset_core hN).trans (iUnion_mono fun i => image_mono (prod_mono Subset.rfl
    (singleton_subset_iff.2 (Metric.mem_ball_self (by norm_num))))), N, κ, S', g',
    {q | Wl.left (κ q) < 0}, ν, v, hconn, hκ, hS', hlift, hg', hgood',
    ⟨hA, δ, η', hs', rfl⟩, fun q => ?_⟩
  have h0 : Wl.right (κ q) = 0 := hκ.apply_eq_zero q
  have := Set.ext_iff.1 hside (κ q)
  exact ⟨fun hq => (this.1 ⟨h0, hq⟩).2, fun hq => (this.2 ⟨h0, hq⟩).2⟩

/-- Every bend of a swept flat side has a sweep. -/
theorem HasSweep.of_isBend {k : ℕ} {U V : Set (boundary k).carrier} (hsw : HasSweep k U)
    (hU : Bridge.Stable.IsFlatSide U) (hb : Bridge.Stable.IsBend U V) : HasSweep k V := by
  obtain ⟨V', hb', hV'⟩ := exists_hasSweep_bend hsw ⟨V, hb⟩
  obtain ⟨h, hh, rfl⟩ := Bends.exists_isSideMove_bend hU hb hb'
  exact hV'.image hh.1

/-- **Every trisection comes from a field after stabilisations.** -/
theorem exists_isFieldTriple_of_isTrisection {o : Manifold.Orientation (𝓡 4) M}
    (hT : IsTrisection g k T) :
    ∃ X S, IsGenericField X ∧ IsFieldTriple X S ∧ IsStablyEquivalent o T S := by
  obtain ⟨T', g', k', f, W, hs, hT', -, hf, hW, hm⟩ := hT.exists_standard_side (o := o)
  have hsweep : HasSweep (k' 1) W ∧ Bridge.Stable.IsFlatSide W := by
    clear hm
    induction hW with
    | refl =>
      exact ⟨hasSweep_side _, isFlatSide_interior (isSmoothHeegaardSplitting_halves _)⟩
    | tail _ hb ih =>
      exact ⟨ih.1.of_isBend ih.2 hb, ih.2.of_isBend hb⟩
  obtain ⟨X, S, hX, hS, hc⟩ :=
    exists_isFieldTriple_of_hasSweep o hT' hf (hsweep.1.of_isFlowMovable hm)
  exact ⟨X, S, hX, hS, T', S, hs, .refl, hc⟩

end HandleCalculus.Trisect

end

/-
The residues of the charts at the vertices of a fixed map, on the fibres.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.SideAction
import Canon.Lemmas.GromovWitten.VirtualClass.GraphCharts
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.SideResidue

/-!
# The residues on the fibres

The residues of a chart at a vertex of a fixed map are a map of total spaces, where isomorphic
vectors are the same.  It comes from maps of the fibres.

## Main definitions

* `GromovWitten.VertexChart.FibreResidue`: maps of the fibres that give the residues.

## Main results

* `GromovWitten.VertexChart.sideResidue_eq_sidesMap`: the residues at all vertices.
* `GromovWitten.FixedMaps.nonempty_fibreResidue`: the maps exist at the vertices of a graph.
-/

open StableMappingClass.Moduli GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten

variable {g n m r : ℕ}

/-- **Maps of the fibres that give the residues** of a chart at a vertex. -/
structure VertexChart.FibreResidue (X : VertexChart g n m r) extends
    CurveBundle.FibreMap X.bundle ((hodgeBundle g n).dual.power m) where
  dilate_toFun : ∀ C (t : ℂ) (x : X.bundle.fibre C),
    toFun C (X.bundle.dilate C t x) = ((hodgeBundle g n).dual.power m).dilate C t (toFun C x)
  residue_mk : ∀ {C} (x : X.bundle.fibre C), X.residue (.mk x) = .mk (toFun C x)

/-- **The residues at all vertices** come from the maps of the fibres. -/
theorem VertexChart.sideResidue_eq_sidesMap {a b : ℕ} {g n r : Fin a ⊕ Fin b → ℕ}
    {X : ∀ v, VertexChart (g v) (n v) m (r v)} (ρ : ∀ v, (X v).FibreResidue)
    (hg : ∀ v, 2 < 2 * g v + n v) (hm : 0 < m) (x : (sideVectors X hg).Total) :
    sideResidue X hg hm x = CurveBundle.sidesMap (fun v => (X v).weight_pos)
      (fun _ _ => Nat.mul_pos hm one_pos) hg (fun v => (ρ v).total (hg v)) x := by
  obtain ⟨y, rfl⟩ := (sideVectorsTotal X hg).surjective x
  rw [sideResidue_apply]
  refine Eq.trans ?_ (CurveBundle.sidesMap_sidesTotal ..).symm
  refine congrArg (sideFormsTotal hg hm) (funext fun v => ?_)
  obtain ⟨C, y, hy⟩ := (y v).exists_mk
  rw [← hy]
  exact (ρ v).residue_mk y

section

variable {N : ℕ} {μ k : Fin n → ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
  (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)

/-- The pairing of polar parts with the differentials. -/
def polarFibreMap (m : ℕ) :
    (polarBundle g μ k).FibreMap ((hodgeBundle g n).dual.power m) where
  toFun C x := polarForm hz C x
  map_toFun _ _ _ he x := polarForm_map hz hN m he x
  continuousOn_toFun F hF := CurveBundle.FibreMap.continuousOn_of_refl F hF
    (hz.continuousOn_polarForm (k := k) (fun i => (hN i).trans (Nat.le_succ _)) m (.refl _) F hF)

/-- At a stable vertex they are this pairing. -/
def fibreResidueStable (hμ : ∀ i, 0 < μ i) (hm : 0 < m) (hk : ∀ i, k i * μ i = m)
    (hr : r + 2 = 2 * g + n + ∑ i, μ i) : (stableVertex hg hz hN hμ hm hk hr).FibreResidue where
  __ := (polarFibreMap (k := k) hz hN m).onFst _
  dilate_toFun _ t x := polarForm_dilate hz hk t x.1
  residue_mk _ := rfl

end

/-- In genus zero there are no differentials. -/
def fibreResidueOfGenusZero (hg : g = 0) (X : VertexChart g n m r) : X.FibreResidue :=
  have h C : Subsingleton (((hodgeBundle g n).dual.power m).fibre C) := by
    subst hg
    exact (((hodgeBundle 0 n).dual.power m).exists_frame C).choose.injective.subsingleton
  { toFun _ _ := 0
    map_toFun _ _ _ _ _ := Subsingleton.elim _ _
    continuousOn_toFun _ _ := continuousOn_pi.2 fun i => (hg ▸ i).elim0
    dilate_toFun _ _ _ := Subsingleton.elim _ _
    residue_mk x := by
      obtain ⟨C', y, hy⟩ := (X.residue (.mk x)).exists_mk
      obtain ⟨e, he⟩ := mk_eq_mk_iff.1 ((congrArg _ hy).trans (X.proj_residue (.mk x)))
      exact hy.symm.trans (CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, he, Subsingleton.elim _ _⟩) }

namespace FixedMaps

variable {d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {v : Fin a ⊕ Fin b} (hd : 0 < d) (hm : 0 < m)
  (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m) {z : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v),
    Fin _ → C.carrier → ℂ} (hz : IsMarkCoordinates (m + 1) z)

/-- **The residues come from maps of the fibres** at every vertex of a numbered graph. -/
theorem nonempty_fibreResidue : Nonempty (vertexChart hd hm hΓ hz).FibreResidue := by
  by_cases h : IsPoint Γ ![] v
  · have := length_slots_pos (Γ := Γ) (v := v) hd
    exact ⟨fibreResidueOfGenusZero (by rw [IsPoint] at h; omega) _⟩
  · obtain ⟨hg, hN, hr, h⟩ := vertexChart_of_not_isPoint hd hm hΓ hz h
    rw [h]
    exact ⟨fibreResidueStable ..⟩

end FixedMaps

end GromovWitten

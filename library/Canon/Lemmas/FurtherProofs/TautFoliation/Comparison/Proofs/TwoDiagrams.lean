/-
Two isotopic diagrams with a cycle and a cocycle that the basepoints join are not of an L-space.
-/
import Canon.FloerAnalysis.IsotopyInvariance.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.CommonPoints
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.PointMaps
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Proofs.LSpaceOperators

/-!
# Two isotopic diagrams

On two isotopic diagrams let the generators `x` and `u` be disjoint and joined by the regions of the
basepoints.  Let `x` be a cycle on the first diagram, and on the second let nothing have `u` in its
boundary.  Further points whose total multiplicity counts, modulo a large number, the points of the
generators on `x` and on `u` make the equivalence of the two hat complexes follow `x`.  Then the
composite of the operators of all basepoints carries a cycle to a chain with the term `u`, which is
no boundary.  So the manifold is no L-space.

## Main definitions

* `FurtherProofs.TautFoliation.HasHeights`: further points which count the common points.

## Main results

* `FurtherProofs.TautFoliation.not_isLSpace_of_isIsotopic`.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link Finsupp
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Modulo `M` the total multiplicity at the points `z` counts the points of the generators on `x`
less those on `u`. -/
def HasHeights (D : PointedDiagram) (z : Finset D.Surface) (M : ℤ) (x u : D.Generator) : Prop :=
  ∀ (y v : D.Generator) (f : D.Surface → ℤ), HasDomain D y v f → (∀ m, f (D.w m) = 0) →
    ∑ p ∈ z, f p ≡ height x.1 u.1 y.1 - height x.1 u.1 v.1 [ZMOD M]

section Levels

variable {D : PointedDiagram} {z : Finset D.Surface} {A : D.Generator → ℤ}
  (hz : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hA : D.IsLevel z A)
include hz hA

/-- The levels change by the total multiplicity less that of the basepoints. -/
theorem level_sub_eq {y v : D.Generator} {f : D.Surface → ℤ} (h : HasDomain D y v f) {c : ℤ}
    (hw : ∀ m, f (D.w m) = c) : A y - A v = ∑ p ∈ z, (f p - c) := by
  obtain ⟨φ, hφ⟩ := h
  exact hA y v φ c f (fun i => (hφ _ (D.w_notMem i) _).2 (hw i).symm) fun p hp =>
    (hφ p (hz p hp) _).2 rfl

/-- Modulo `M` the levels are the heights. -/
theorem HasHeights.level_sub_modEq (hd : 2 ≤ D.d) {M : ℤ} {x u : D.Generator}
    (h : HasHeights D z M x u) {y v : D.Generator} {m : ℤ} (hyv : D.HasDegreeDifference y v m) :
    A y - A v ≡ height x.1 u.1 y.1 - height x.1 u.1 v.1 [ZMOD M] := by
  obtain ⟨φ, -⟩ := hyv
  obtain ⟨ψ, f, hf, hw⟩ := PointedDiagram.exists_isDomain_apply_w hd φ fun _ => 0
  have h1 := level_sub_eq hz hA ⟨ψ, hf⟩ hw
  simp only [sub_zero] at h1
  exact h1 ▸ h y v f ⟨ψ, hf⟩ hw

end Levels

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D D' : PointedDiagram}

/-- **Two isotopic diagrams**, one with a cycle and the other with a cocycle, which the regions of
the basepoints join. -/
theorem not_isLSpace_of_isIsotopic (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hD' : D'.IsDiagramOf o) (hadm : D.IsAdmissible) (hadm' : D'.IsAdmissible)
    (hg : 0 < D'.genus) (hk : 2 ≤ D'.k) (hd : D.d = D'.d)
    {z : Finset D.Surface} {z' : Finset D'.Surface}
    (hz : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hz' : ∀ p ∈ z', p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper))
    (hv : D.VanishesOnPeriodic z) (hiso : D.IsIsotopic z D' z') {M : ℤ} (hM : 4 * D.d < M)
    {x u : D.Generator} (hxu : common x.1 u.1 = 0) (hh : HasHeights D z M x u) {m : ℤ}
    (hdeg : D.HasDegreeDifference x u m)
    {g : Finset (Fin D'.k) → D'.Generator} (hg0 : common (g ∅).1 (g Finset.univ).1 = 0)
    (hh' : HasHeights D' z' M (g ∅) (g Finset.univ))
    (hstep : ∀ A i, i ∉ A → HasDomain D' (g A) (g (insert i A)) ((baseRegion D' i).indicator 1))
    {T : AnalyticData D} {T' : AnalyticData D'}
    (hx : ∀ J, T.IsPath J → D.hatDifferential J (single x 1) = 0)
    (hu : ∀ J, T'.IsPath J → ∀ b, D'.hatDifferential J b (g Finset.univ) = 0)
    (hcount : ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ)
        (SymmetricProductSpace D'.Surface D'.d)) in
      𝓝[{K | T'.IsPath K}] complexStructurePath (d := D'.d) (SymmetricProductSpace D'.Surface D'.d),
      ∀ A i, i ∉ A → pointMap D' J i (single (g A) 1) (g (insert i A)) = 1) :
    ¬IsLSpace Y := by
  intro hL
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have hd2 : 2 ≤ D'.d := by
    have := D'.d_add_one
    omega
  obtain ⟨gr, hgr⟩ := exists_isMaslovRule hD' (Diag.isNull_of_isRationalHomologySphere hY)
  obtain ⟨P, P', hP, hP', hPP⟩ := (isotopy_invariance_proved D D' z z'
    (fun p hp i h => hz p hp (h.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨i, h⟩))
    hadm hadm' hiso T T').2 (.inl hv)
  obtain ⟨J, -, hJ, hPJ⟩ := T.exists_generic_near_complexStructure hP Filter.univ_mem
  obtain ⟨O, hO, hcount⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hcount
  obtain ⟨J', hJO, hJ', hPJ', hop⟩ := T'.exists_generic_near_complexStructure
    (holdsForGenericPath_and hP'
      (holdsForGenericPath_prod_apply_mem_range hY hL hD' hadm' hg hk T')) hO
  replace hcount : ∀ A i, i ∉ A → pointMap D' J' i (single (g A) 1) (g (insert i A)) = 1 :=
    hcount ⟨hJO, hJ'⟩
  obtain ⟨-, -, A, A', hA, hA', H⟩ := hPP J J' hPJ hPJ'
  -- the equivalence follows the cycle
  have hdisj : ∀ D : PointedDiagram, Pairwise (Function.onFun Disjoint (range ∘ D.lower)) :=
    fun D => D.lower_disjoint
  have hd' : (D'.d : ℤ) = D.d := by rw [hd]
  have htop' := fun y : D'.Generator =>
    height_le (hdisj D') (g ∅).2.1 y.2.1 (u := (g Finset.univ).1)
  have hbot' := fun y : D'.Generator =>
    neg_le_height (hdisj D') (g Finset.univ).2.1 y.2.1 (x := (g ∅).1)
  rw [hd'] at htop' hbot'
  obtain ⟨hx1, hu1⟩ := height_self (hdisj D) x.2.1 u.2.1 hxu
  obtain ⟨f, hf, hf1, hfy⟩ := exists_followed H hM
    (fun y v m h => hh.level_sub_modEq hz hA (hd ▸ hd2) h)
    (fun y v m h => hh'.level_sub_modEq hz' hA' hd2 h) hx1 hu1
    (fun y => (height_le (hdisj D) x.2.1 y.2.1).imp_right fun h e => Subtype.ext (h e))
    (fun y => (neg_le_height (hdisj D) u.2.1 y.2.1).imp_right fun h e => Subtype.ext (h e))
    (fun y => (htop' y).imp_right fun h e => Subtype.ext (h e))
    (fun y => (hbot' y).imp_right fun h e => Subtype.ext (h e)) hdeg
  -- no other term of the image has a domain to the cocycle
  set l := List.finRange D'.k
  have hl : ∀ m, (l.count m : ℤ) = 1 := fun m => by
    rw [List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange m), Nat.cast_one]
  have hP0 := hasDomain_chain hstep ∅ Finset.univ (Finset.disjoint_empty_left _)
  rw [Finset.empty_union] at hP0
  have hne : ∀ y ∈ (f (single x 1)).support,
      (l.map (pointMap D' J')).prod (single y 1) (g Finset.univ) ≠ 0 → y = g ∅ := fun y hy h => by
    obtain ⟨ψ, hψ, hpos, hw⟩ := exists_hasDomain_of_prod_ne_zero hJ' hgr l h
    obtain ⟨hy0, hle⟩ := hfy y hy
    have h1 := level_sub_eq hz' hA' hψ fun m => (hw m).trans (hl m)
    have h2 := level_sub_eq hz' hA' hP0 (c := 1) fun m => by
      rw [sum_indicator_baseRegion _ (w_mem_baseRegion m), if_pos (Finset.mem_univ m)]
    have h3 : ∑ p ∈ z', ((∑ i, (baseRegion D' i).indicator 1 : D'.Surface → ℤ) p - 1) ≤
        ∑ p ∈ z', (ψ p - 1) := Finset.sum_le_sum fun p hp => by
      by_cases hp' : ∀ i, p ∉ baseRegion D' i
      · have := hpos p (hz' p hp)
        simp only [Finset.sum_apply, Set.indicator_of_notMem (hp' _), Finset.sum_const_zero]
        omega
      · obtain ⟨i, hi⟩ := not_forall_not.1 hp'
        rw [sum_indicator_baseRegion _ hi, if_pos (Finset.mem_univ i), hψ.apply_eq hi, hw, hl]
    have h4 := hh'.level_sub_modEq hz' hA' hd2 hy0
    rw [show A' (g ∅) - A' y = 0 by omega,
      (height_self (hdisj D') (g ∅).2.1 (g Finset.univ).2.1 hg0).1, hd'] at h4
    have h5 := (htop' y).1
    have h6 := (hbot' y).1
    have h7 := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.1 h4)
      (by rw [abs_lt]; constructor <;> omega)
    exact Subtype.ext ((htop' y).2 (by omega))
  -- so the composite of all operators has the cocycle as a term
  obtain ⟨b, hb⟩ := hop l (f (single x 1)) (List.length_finRange).ge
    (by rw [← LinearMap.comp_apply, ← hf, LinearMap.comp_apply, hx J hJ, map_zero])
    fun y hy y' hy' => by simpa using (hfy y hy).1.symm.trans (hfy y' hy').1
  replace hb : D'.hatDifferential J' b = (l.map (pointMap D' J')).prod (f (single x 1)) := hb
  have h1 := hu J' hJ' b
  have h2 := prod_pointMap_apply hJ' hgr hstep hadm' hcount (List.nodup_finRange _)
    (HasDomain.refl (g Finset.univ)) (fun _ _ => le_rfl) fun m => by simp
  rw [hb, apply_apply_eq_sum, Finset.sum_eq_single (g ∅)
    (fun y hy h => by rw [not_not.1 (mt (hne y hy) h), mul_zero])
    fun h => absurd h (by simp [hf1]), hf1, one_mul] at h1
  rw [if_pos (by simp)] at h2
  exact one_ne_zero (h2.symm.trans h1)

end FurtherProofs.TautFoliation

end

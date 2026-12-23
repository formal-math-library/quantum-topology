/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CoordinatePush
import Canon.Lemmas.KTheory.FHT.CoordinateWeights

/-!
# The weights of classes pushed into a twisting of the coordinate space

A combination of multiples by characters of a class of constant character, carried along the
field of a line of a twisting and extended by zero along an open embedding that keeps the signs of
the coordinates, is the shift of a class of the origin of the target.  Its character at a splitting
there is the combination times the weight of the line.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.exists_origin_weights_signPush`: the weights.
-/

open InnerProductSpace LieStrata Topology Function Set
open scoped ZeroAtInfty Matrix.Norms.Operator
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle.IsBundleMap

variable {K ι Q H P P' : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [Fintype ι] [DecidableEq ι] [TopologicalSpace Q] [MulAction K Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) H P}
  {τ' : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) H P'}
  {h : WithTrivialAction K (ι → ℝ) → WithTrivialAction K (ι → ℝ)} {F : P' → P}
  (hb : IsBundleMap τ' τ h F) (ho : IsOpenEmbedding h)
  (hsign : ∀ y i, SignType.sign ((h y).out i) = SignType.sign (y.out i))
include hb ho hsign

omit [DecidableEq ι] [Fintype ι] in
/-- Extension by zero of a class of a point along the map, as the class of the pushed map of the
scalars. -/
theorem signPush_k0Map_mapValues {s : ι → Set ℝ} (hs : ∀ i, IsSignSet (s i))
    {φ : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] (τ'.restrict (coordBox s)).Sections}
    (hφ : (AlgAction.scalarMatrixAction K).IsEquivariant
      (τ'.restrict (coordBox s)).sectionsAction φ) (hφc : Continuous φ) :
    ∃ (φ' : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] (τ.restrict (coordBox s)).Sections)
      (hφ' : (AlgAction.scalarMatrixAction K).IsEquivariant
        (τ.restrict (coordBox s)).sectionsAction φ') (hφc' : Continuous φ'),
      (∀ M (p : τ'.frames (coordBox s)) (q : τ.frames (coordBox s)), F p.1 = q.1 →
        φ' M q = φ M p) ∧
      ∀ m (z : ((AlgAction.scalarMatrixAction K).zeroAtInfty
          (EuclideanSpace ℝ (Fin m))).k0),
        hb.signPush ho hsign hs m (AlgAction.k0Map (mapValues _ φ hφc) (hφ.mapValues hφc) z) =
          AlgAction.k0Map (mapValues _ φ' hφc') (hφ'.mapValues hφc') z := by
  have hm : MapsTo h (coordBox (G := K) s : Set (WithTrivialAction K (ι → ℝ)))
      (coordBox (G := K) s) := fun y hy => (mem_coordBox_iff_of_sign hsign hs y).2 hy
  have hemb := isOpenEmbedding_sign ho hsign hs hm
  refine ⟨((hb.restrictParts hm).extend hemb).comp φ,
    ((hb.restrictParts hm).isEquivariant_extend hemb).comp hφ,
    ((hb.restrictParts hm).continuous_extend hemb).comp hφc, fun M p q hpq => ?_, fun m z => ?_⟩
  · refine Eq.trans ?_ ((hb.restrictParts hm).extend_apply_map hemb (φ M) p)
    exact congrArg _ (Subtype.ext hpq.symm)
  · delta signPush pushK
    exact (AlgAction.k0Map_k0Map _ _ _).trans
      (AlgAction.k0Map_congr _ _ (fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl) _)

variable (σ : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) ℂ Q) {E : P' → H →L[ℂ] H}
  [T2Space K] {κ : Type*} [Fintype κ] {a : (κ → ℝ) → K}
  {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) {j m : ℕ} (hj : j + l.length = 2 * m)

omit [DecidableEq ι] [Fintype ι] in
/-- The character of a class of a point extended by zero. -/
theorem character_signPush_lineK_originClassOf (hE : τ'.IsInvariantProjection E)
    (hsurj : Surjective a) {s : ι → Set ℝ} (hs : ∀ i, IsSignSet (s i))
    [Subsingleton (coordBox (G := K) s)] {n : ℕ} (hn : n = 2 * m)
    (T : (τ.restrict (coordBox s)).TorusSplitting a) (p : τ'.frames (coordBox (G := K) s))
    (hp : F p.1 = T.frame.1) {v : H} (hv : ‖v‖ = 1) {μ : κ → ℤ}
    (heig : ∀ y, (T.rep y : H →L[ℂ] H) v = (weightExp μ y : ℂ) • v)
    (hEv : E p.1 = rankOne ℂ v v) (z : (AlgAction.scalarMatrixAction K).k0) (y : κ → ℝ) :
    equivariantK0.character (T.lift y) ((τ.restrict (coordBox s)).pointEquiv T.frame hn
        (hb.signPush ho hsign hs n
          (hE.lineK σ (coordBox s) n (σ.originClassOf (coordBox s) hn z))) :
      equivariantK0 (1 : (τ.restrict (coordBox s)).FrameExtension T.frame →* (ℂ →ₐ[ℂ] ℂ))) =
    (weightExp μ y : ℂ) * equivariantK0.character (a y) (AlgAction.scalarClass K
      (z : equivariantK0 (AlgAction.scalarMatrixAction K).unitAction)) := by
  subst hn
  have hφc : Continuous (((hE.restrict (coordBox s)).lineHom (σ.restrict (coordBox s))).comp
      (σ.restrict (coordBox s)).originHom) :=
    (hE.restrict _).continuous_lineHom.comp (σ.restrict (coordBox s)).continuous_originHom
  have hφ := (hE.restrict (coordBox s)).isEquivariant_lineHom.comp
    (σ.restrict (coordBox s)).isEquivariant_originHom
  have hval : ∀ (M : Matrix (Fin 1) (Fin 1) ℂ) q,
      ((hE.restrict (coordBox s)).lineHom (σ.restrict (coordBox s))).comp
        (σ.restrict (coordBox s)).originHom M q = M 0 0 • E q.1 := fun M q => by
    show (σ.restrict (coordBox s)).lineValue ((σ.restrict (coordBox s)).originHom M) _ • E q.1 = _
    rw [lineValue_originHom]
  refine (hb.signPush_k0Map_mapValues ho hsign hs hφ hφc).elim
    fun φ' h => h.elim fun hφ' h => h.elim fun hφc' h => ?_
  have e := (congrArg (hb.signPush ho hsign hs (2 * m))
    (hE.lineK_originClass σ (coordBox s) hφ hφc hval m z)).trans
      (h.2 (2 * m) ((AlgAction.scalarMatrixAction K).k0EquivEuclideanEven m z))
  have key := character_lift_pointEquiv hφ' hφc' hsurj T hv heig
    (fun M => (h.1 M p T.frame hp).trans (by rw [hval, hEv])) m z y
  exact (congrArg (fun x => equivariantK0.character (T.lift y)
    ((τ.restrict (coordBox s)).pointEquiv T.frame (rfl : 2 * m = 2 * m) x).1) e).trans key

/-- **The weights of a class of the coordinate space extended by zero.** -/
theorem exists_origin_weights_signPush (hE : τ'.IsInvariantProjection E) (hsurj : Surjective a)
    {ε : ℤ} {z : (AlgAction.scalarMatrixAction K).k0}
    (hz : ∀ k, equivariantK0.character k (AlgAction.scalarClass K
      (z : equivariantK0 (AlgAction.scalarMatrixAction K).unitAction)) = (ε : ℂ))
    {A : Type*} [Fintype A] (c : A → ℤ) (χ : A → (K →* ℂ)) (hχ : ∀ t, Continuous (χ t)) :
    haveI := subsingleton_coordBox_axisBox (G := K) (Z := l.toFinset) fun i =>
      List.mem_toFinset.2 (hmem i)
    ∃ u : τ.PartK (coordBox (axisBox l.toFinset univ)) (j + l.length),
      hb.signPush ho hsign (isSignSet_axisBox ∅) j
          (hE.lineK σ _ j (∑ t, c t • twistPart (hχ t) σ _ j (σ.coordClass hl hmem hj z))) =
        τ.shiftsDown l hl j u ∧
      ∀ (T : (τ.restrict (coordBox (axisBox l.toFinset univ))).TorusSplitting a)
        (p : τ'.frames (coordBox (G := K) (axisBox l.toFinset univ))) {v : H},
        F p.1 = T.frame.1 → ‖v‖ = 1 → ∀ {μ : κ → ℤ},
          (∀ y, (T.rep y : H →L[ℂ] H) v = (weightExp μ y : ℂ) • v) →
          E p.1 = rankOne ℂ v v → ∀ y,
          equivariantK0.character (T.lift y)
              ((τ.restrict (coordBox (axisBox l.toFinset univ))).pointEquiv T.frame hj u :
                equivariantK0 (1 : (τ.restrict (coordBox
                  (axisBox l.toFinset univ))).FrameExtension T.frame →* (ℂ →ₐ[ℂ] ℂ))) =
            ε * ∑ t, (c t : ℂ) * ((weightExp μ y : ℂ) * χ t (a y)) := by
  have := subsingleton_coordBox_axisBox (G := K) (Z := l.toFinset) fun i =>
    List.mem_toFinset.2 (hmem i)
  refine ⟨hb.signPush ho hsign (isSignSet_axisBox l.toFinset) (j + l.length)
    (hE.lineK σ (coordBox (axisBox l.toFinset univ)) (j + l.length)
      (σ.originClassOf (coordBox (axisBox l.toFinset univ)) hj
        (∑ t, c t • AlgAction.twistK0 (hχ t) z))), ?_, fun T p v hp hv μ heig hEv y => ?_⟩
  · refine Eq.trans (congrArg (hb.signPush ho hsign (isSignSet_axisBox ∅) j) ?_)
      (hb.signPush_shiftsDown ho hsign l hl j _)
    refine Eq.trans (congrArg (hE.lineK σ _ j) ?_) (hE.lineK_shiftsDown l hl j _)
    show _ = σ.coordClass hl hmem hj _
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_zsmul, twistPart_coordClass]
  · rw [hb.character_signPush_lineK_originClassOf ho hsign σ hE hsurj
      (isSignSet_axisBox l.toFinset) hj T p hp hv heig hEv]
    simp only [AddSubmonoidClass.coe_finsetSum, map_sum, map_zsmul, AddSubgroup.coe_zsmul,
      scalarClass_twistK0, character_twistClass, hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [zsmul_eq_mul]; ring

end KTheory.CompactOperatorBundle.IsBundleMap

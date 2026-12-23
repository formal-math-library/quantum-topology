/-
Terms on the ends of four-orbifolds which commute with automorphisms of the slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.WeightedData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTerms

/-!
# Terms which are given slice by slice

On the ends of a four-orbifold the perturbation of the equation may be given on each slice by a
vector field on the space of connections.  If these fields commute with groups of automorphisms of
the slices then the perturbation commutes with all automorphisms of the bundle whose slices far out
are in these groups, whatever the bundle is between the ends.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSlicewise W G Q`: the term `Q` is given in this
  way, by fields which commute with the groups `G`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSlicewise.mem_commutingData`: **such terms
  commute with automorphisms** of the bundle.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isSlicewise_of_isWeightedTerm`,
  `FurtherProofs.Orbifold.PerturbationSpace.IsDetecting.isSlicewise`: the terms of the slices and
  perturbations which detect the cokernels.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {Q Q' : (M → FormSpace) → M → FormSpace}

/-- One-forms on a slice as one-forms on the cylinder. -/
private theorem liftForm_smul_add (r : ℝ) (b b' : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    liftForm (r • b + b') = r • liftForm b + liftForm b' :=
  PiLp.ext (Fin.cases (show (0 : ℍ[ℝ]) = r • 0 + 0 by simp) fun _ => rfl)

variable (W G) in
/-- The term `Q` vanishes off the ends.  On each slice of the end `k` it is a vector field on the
space of connections, and this field commutes with the automorphisms in `G k`. -/
structure QuaternionBundle.Ends.IsSlicewise (Q : (M → FormSpace) → M → FormSpace) : Prop where
  eq_zero {A : M → FormSpace} {x : M} : F.IsConnection A → W.time x ≤ 0 → Q A x = 0
  exists_eq (k : κ) {t : ℝ} : 0 < ε k * t → ∃ V : ((N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
      (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
    (∀ u ∈ G k, ∀ c, ∀ h : (N k).bundle.IsTurn (N k).bundle u c, h.Keeps V) ∧
      ∀ A, F.IsConnection A → ∀ y,
        Q A ((W.endAt k).map (t, y)) = liftForm (V ((W.toEnd k).slice A t) y)

namespace QuaternionBundle.Ends.IsSlicewise

/-- Terms which agree at connections. -/
theorem congr (h : W.IsSlicewise G Q) (hQ : ∀ A, F.IsConnection A → Q' A = Q A) :
    W.IsSlicewise G Q' where
  eq_zero hA hx := (congrFun (hQ _ hA) _).trans (h.eq_zero hA hx)
  exists_eq k _ ht := (h.exists_eq k ht).imp fun _ hV =>
    ⟨hV.1, fun A hA y => (congrFun (hQ A hA) _).trans (hV.2 A hA y)⟩

/-- **Linear combinations** of such terms. -/
theorem smul_add (h : W.IsSlicewise G Q) (h' : W.IsSlicewise G Q') (r : ℝ) :
    W.IsSlicewise G (r • Q + Q') where
  eq_zero {A x} hA hx := by
    show r • Q A x + Q' A x = 0
    rw [h.eq_zero hA hx, h'.eq_zero hA hx, smul_zero, add_zero]
  exists_eq k t ht := by
    obtain ⟨V, hV, h1⟩ := h.exists_eq k ht
    obtain ⟨V', hV', h2⟩ := h'.exists_eq k ht
    refine ⟨r • V + V', fun u hu c h3 a ha y => ?_, fun A hA y => ?_⟩
    · exact (congrArg₂ (fun p q => r • p + q) (hV u hu c h3 a ha y) (hV' u hu c h3 a ha y)).trans
        (by rw [← map_smul, ← map_add])
    · exact (congrArg₂ (fun p q => r • p + q) (h1 A hA y) (h2 A hA y)).trans
        (liftForm_smul_add r _ _).symm

/-- Multiples of such terms. -/
theorem smul (h : W.IsSlicewise G Q) (r : ℝ) : W.IsSlicewise G (r • Q) :=
  (h.smul_add h (r - 1)).congr fun A _ => by simp [sub_smul]

/-- **Terms which are given slice by slice** commute with automorphisms of the bundle. -/
theorem mem_commutingData [I.Boundaryless] [J.Boundaryless] (h : W.IsSlicewise G Q)
    (hG : ∀ k, G k ≤ (N k).bundle.automorphisms)
    (hG' : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) (g : T.Stretch) :
    (g, Q) ∈ F.commutingData (W.symmetries G) := by
  intro U hU b hb A hA x
  show Q _ x = formMap 1 _ (Q A x)
  rcases le_or_gt (W.time x) 0 with hx | hx
  · rw [h.eq_zero hA hx, h.eq_zero (hb.isConnection_carry.2 hA) hx, map_zero]
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  have ht : 0 < ε k * p.1 := ((W.endAt k).mem_source_map _).1 hp
  obtain ⟨V, hV, h1⟩ := h.exists_eq k ht
  have hu := slice_mem (hG' k) hU ht
  obtain ⟨c, hc⟩ := (N k).bundle.exists_isTurn (hG k hu)
  have h2 := hV _ hu c hc _ ((W.toEnd k).isConnection_slice hA ht) p.2
  refine (h1 _ (hb.isConnection_carry.2 hA) p.2).trans
    (.trans ?_ (congrArg (formMap 1 _) (h1 A hA p.2)).symm)
  rw [slice_carry hb ht hc A, h2]
  refine PiLp.ext fun i => .trans ?_ (formMap_one_apply (U ((W.endAt k).map p)).symm _ i).symm
  exact Fin.cases (map_zero (U ((W.endAt k).map p)).symm).symm
    (fun i => formMap_one_apply (U ((W.endAt k).map p)).symm _ i) i

end QuaternionBundle.Ends.IsSlicewise

/-- **The terms of the slices** with functions of the time as weights are given slice by slice. -/
theorem QuaternionBundle.Ends.isSlicewise_of_isWeightedTerm
    (hQ : ∀ {A x}, F.IsConnection A → W.time x ≤ 0 → Q A x = 0)
    (hQ' : ∀ k, ∃ φ, (W.toEnd k).IsWeightedTerm (N k).term φ {t | 0 < ε k * t} Q)
    (hG : ∀ k, ∀ u ∈ G k, ∀ c, ∀ h : (N k).bundle.IsTurn (N k).bundle u c,
      h.Keeps (N k).term.toFun) : W.IsSlicewise G Q where
  eq_zero := hQ
  exists_eq k t ht := by
    obtain ⟨φ, hφ⟩ := hQ' k
    refine ⟨fun a y => φ t • (N k).term.toFun a y, fun u hu c h a ha y => ?_, fun A hA y => ?_⟩
    · exact (congrArg (φ t • ·) (hG k u hu c h a ha y)).trans (map_smul _ _ _).symm
    · exact (hφ A hA t ht y).trans (PiLp.ext (Fin.cases (smul_zero (φ t)) fun _ => rfl))

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

/-- **Perturbations which detect the cokernels** are given slice by slice. -/
theorem PerturbationSpace.IsDetecting.isSlicewise {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : PerturbationSpace F X} {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {R : ℝ}
    (hD : D.IsDetecting W 𝓣 R) (hR : 0 ≤ R)
    (h𝓣 : ∀ k, ∀ S ∈ insert (N k).term (𝓣 k), ∀ u ∈ G k, ∀ c,
      ∀ h : (N k).bundle.IsTurn (N k).bundle u c, h.Keeps S.toFun) (w : X) :
    W.IsSlicewise G (D.perturbation w).toFun where
  eq_zero _ hx := (D.perturbation w).eq_zero fun h => (hR.trans_lt (hD.lt_time h)).not_ge hx
  exists_eq k t ht := by
    obtain ⟨S, _, h1⟩ := hD.exists_eq_tsum k w
    obtain ⟨c, hc, -, -, h2⟩ := h1 t ht
    refine ⟨fun a y => (-1 : ℝ) • (N k).term.toFun a y + ∑' m, c m • (S m).toFun a y,
      fun u hu c' h a ha y => ?_, fun A hA y => ?_⟩
    · let e := (LinearIsometryEquiv.piLpCongrRight 2
        fun _ : Fin 3 => (u y).symm).toContinuousLinearEquiv
      have h3 (v) : formMap 1 ((u y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = e v :=
        PiLp.ext fun i => formMap_one_apply _ _ _
      have h4 (m : ℕ) : c m • (S m).toFun (h.carry a) y = e (c m • (S m).toFun a y) := by
        rw [map_smul, ← h3]
        rcases hc m with h5 | h5
        · rw [h5, zero_smul, zero_smul]
        · rw [h𝓣 k _ h5 u hu c' h a ha y]
      beta_reduce
      rw [h3, map_add, map_smul, e.map_tsum, tsum_congr h4,
        h𝓣 k _ (mem_insert _ _) u hu c' h a ha y, h3]
    · rw [liftForm_smul_add, ← h2 A hA y, neg_one_smul, neg_add_cancel_left]

end FurtherProofs.Orbifold

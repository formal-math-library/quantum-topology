/-
Equations on isomorphic bundles over a four-orbifold with the same ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Count.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Static

/-!
# Equations on isomorphic bundles

Two bundles over a four-orbifold have the same cylindrical ends, and there the perturbations of the
equations are given by the same vector fields on the spaces of connections over the slices.  If
these fields commute with groups of automorphisms, then isomorphisms of the bundles whose slices far
out are in these groups carry solutions to solutions.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreSlicewise W' W G Q' Q`: such perturbations.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreSlicewise.exists_isomorphism`: **the problems
  are isomorphic**.
-/

open scoped Quaternion
open FurtherProofs.InstantonKnot (formMap formMap_one_apply timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The terms `Q'` and `Q` vanish off the ends.  On each slice of the end `k` both are given by the
same vector field on the space of connections, which commutes with the automorphisms in `G k`. -/
structure AreSlicewise (W' : F'.Ends N ε) (W : F.Ends N ε)
    (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
    (Q' Q : (M → FormSpace) → M → FormSpace) : Prop where
  map_eq (k : κ) : (W'.endAt k).map = (W.endAt k).map
  eq_zero {A' A : M → FormSpace} {x : M} : F'.IsConnection A' → F.IsConnection A →
    W.time x ≤ 0 → Q' A' x = 0 ∧ Q A x = 0
  exists_eq (k : κ) {t : ℝ} : 0 < ε k * t → ∃ V : ((N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
      (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
    (∀ u ∈ G k, ∀ c, ∀ h : (N k).bundle.IsTurn (N k).bundle u c, h.Keeps V) ∧
      (∀ A, F'.IsConnection A → ∀ y,
        Q' A ((W'.endAt k).map (t, y)) = liftForm (V ((W'.toEnd k).slice A t) y)) ∧
      ∀ A, F.IsConnection A → ∀ y,
        Q A ((W.endAt k).map (t, y)) = liftForm (V ((W.toEnd k).slice A t) y)

variable {W' : F'.Ends N ε} {W : F.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {Q' Q : (M → FormSpace) → M → FormSpace}

/-- Terms which are given slice by slice. -/
theorem IsSlicewise.areSlicewise (h : W.IsSlicewise G Q) : W.AreSlicewise W G Q Q where
  map_eq _ := rfl
  eq_zero hA' hA hx := ⟨h.eq_zero hA' hx, h.eq_zero hA hx⟩
  exists_eq k _ ht := (h.exists_eq k ht).imp fun _ hV => ⟨hV.1, hV.2, hV.2⟩

variable {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {R : ℝ} [J.Boundaryless] [I.Boundaryless]

/-- **The terms correspond** under isomorphisms of the bundles. -/
theorem AreSlicewise.apply_carry (h : W'.AreSlicewise W G Q' Q)
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hU : F'.IsBundleMap F (.refl M) U (fun _ => 1) b)
    (hUG : ∀ k t, R < ε k * t → (fun y => U ((W'.endAt k).map (t, y))) ∈ G k) {A : M → FormSpace}
    (hA : F.IsConnection A) (x : M) :
    Q' (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q A x) := by
  have hA' : F'.IsConnection fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x :=
    (hU.isConnection_iff hU.isPositive rfl rfl).2 hA
  set A' : M → FormSpace := fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x
  rcases le_or_gt (W.time x) 0 with hx | hx
  · rw [(h.eq_zero hA' hA hx).1, (h.eq_zero hA' hA hx).2, map_zero]
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  have ht : 0 < ε k * t := ((W.endAt k).mem_source_map _).1 hp
  obtain ⟨V, hV, h1, h2⟩ := h.exists_eq k ht
  -- the automorphism of the slice
  have hr : ε k * t / 2 < ε k * t := half_lt_self ht
  obtain ⟨g, hg, u, hu, hgu⟩ :=
    (W'.endAt k).exists_eq_conj (W.sign_mul_self k) (h.map_eq k) hU (half_pos ht)
  have hu' : u ∈ G k := by
    have h3 : ε k * (ε k * (max R (ε k * t) + 1)) = max R (ε k * t) + 1 := by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact ((W'.endAt k).slice_mem_iff hg hgu (hG k) (t := ε k * (max R (ε k * t) + 1)) (by
      rw [h3]; linarith [le_max_right R (ε k * t)])).1
        (hUG k _ (by rw [h3]; linarith [le_max_left R (ε k * t)]))
  obtain ⟨c, hc⟩ := (N k).bundle.exists_isTurn hu
  have hv := slice_mem_gaugeGroup hg t
  obtain ⟨K, hK, hKg⟩ := (N k).bundle.exists_mem_innerAutomorphisms hv
  have h0 := ne_zero_of_mem_gaugeGroup hv
  have hK' (y : (N k).Slice) (q : ℍ[ℝ]) : (K y).symm q = (g (t, y))⁻¹ * q * g (t, y) :=
    (K y).symm_apply_eq.2 (by simp [hKg, mul_assoc, h0])
  have hκ := (isBundleMap_of_mem_gaugeGroup hv hK').isTurn
  let a : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := (W.toEnd k).slice A t
  have ha : (N k).bundle.IsConnection a := (W.toEnd k).isConnection_slice hA ht
  have h3 : (W'.toEnd k).slice A' t = hc.carry (hκ.carry a) := by
    have h4 : timeSlice (A' ∘ (W'.endAt k).map) t = timeSlice (hc.cylinder.carry
        ((N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map))) t := by
      refine funext fun y =>
        congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
      exact (W'.endAt k).carry_map (h.map_eq k) hU hg hc (half_pos ht).le hgu hA hr
    refine h4.trans ((hc.timeSlice_carry _ t).trans (congrArg hc.carry ?_))
    rw [timeSlice_gaugeTransform hg.1]
    refine funext fun y => PiLp.ext fun i => ?_
    rw [hκ.carry_apply, gaugeTransform_apply, PiLp.add_apply, formMap_one_apply,
      gaugeTransform_apply]
    show _ = (K y).symm (a y i) + ((g (t, y))⁻¹ * 0 * g (t, y) + _)
    rw [hK', mul_zero, zero_mul, zero_add]
    rfl
  have h5 := hV u hu' c hc (hκ.carry a) (hκ.isConnection_carry.2 ha) y
  have h6 := hV K (hG k hK) _ hκ a ha y
  show Q' A' ((W.endAt k).map (t, y)) =
    formMap 1 ((U ((W.endAt k).map (t, y))).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q A ((W.endAt k).map (t, y)))
  rw [h2 A hA y, ← h.map_eq k, h1 A' hA' y, h3, h5, h6]
  have h7 (q : ℍ[ℝ]) : (U ((W'.endAt k).map (t, y))).symm q = (u y).symm ((K y).symm q) :=
    (LinearIsometryEquiv.symm_apply_eq _).2 (by
      rw [hgu (t, y) _ hr, LinearIsometryEquiv.apply_symm_apply]
      exact ((hKg y _).symm.trans ((K y).apply_symm_apply q)).symm)
  refine PiLp.ext fun i => ?_
  rw [formMap_one_apply, h7]
  refine Fin.cases ?_ (fun i => ?_) i
  · show (0 : ℍ[ℝ]) = (u y).symm ((K y).symm 0)
    rw [map_zero, map_zero]
  · show formMap 1 _ _ i = _
    rw [formMap_one_apply, formMap_one_apply]
    rfl

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P' : Family F' Λ}

/-- **The problems are isomorphic** if the reference connections differ by a bounded form. -/
theorem AreSlicewise.exists_isomorphism (h : ∀ l, W'.AreSlicewise W G (P'.term l) (P.term l))
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) (hT : T'.IsIdentification T (.refl M))
    (hP : ∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x)
    (hU : F'.IsBundleMap F (.refl M) U (fun _ => 1) b) (hb : ∃ D, ∀ x, ‖b x‖ ≤ D)
    (hUG : ∀ k t, R < ε k * t → (fun y => U ((W'.endAt k).map (t, y))) ∈ G k) :
    ∃ e : (P.problem fun _ _ => ()).Isomorphism (P'.problem fun _ _ => ()), ∀ A, e.field A =
      fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x := by
  refine hU.exists_isomorphism hT hb hP (fun _ _ => rfl) fun l A x hA => ?_
  have hA' : F'.IsConnection fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x :=
    (hU.isConnection_iff hU.isPositive rfl rfl).2 hA
  have h1 := equation_eq_map (hP l x) (hA.1.isSmoothAt x) (hA'.1.isSmoothAt x)
    ((U x).symm.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) fun i j =>
      (hU.curvature_eq (x := x) (fun _ _ => one_mem _) trivial (hA.1.isDiffAt x) i j).trans
        (by simp [Matrix.one_apply])
  refine (congrArg₂ (· + ·) (PiLp.ext fun i => ?_) ((h l).apply_carry hG hU hUG hA x)).trans
    (map_add _ _ _).symm
  exact (h1 i).trans (formMap_one_apply (U x).symm _ i).symm

end FurtherProofs.Orbifold.QuaternionBundle.Ends

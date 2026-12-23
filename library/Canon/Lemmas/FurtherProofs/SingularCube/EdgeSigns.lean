/-
The signs of the edges of a cube of resolutions.
-/
import Canon.Lemmas.Khovanov.CubeGaugeGroup
import Canon.Lemmas.Khovanov.EdgeMapCommute
import Canon.Lemmas.Khovanov.MarkedCube
import Canon.Lemmas.FurtherProofs.SingularCube.Edges

/-!
# The signs of the edges of a cube of resolutions

Let the groups at the vertices of a cube of resolutions be free on the labellings of the circles,
with maps along the edges whose squares commute, and let these maps be Khovanov's up to sign.  Then
the signs can be moved into the isomorphisms at the vertices.

## Main results

* `FurtherProofs.SingularCube.exists_forall_eq_edgeMap_of_squares`: isomorphisms without signs.
* `FurtherProofs.SingularCube.exists_forall_eq_edgeMap`: the same for maps that compose.
-/

open Diagram KhovanovB SingularInstanton Function

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : PD} {M : (Fin P.numCrossings → Fin 2) → Type} [∀ v, AddCommGroup (M v)]

/-- Two successive edges, on the labelling with all labels `1`. -/
theorem edgeMap_edgeMap_topLabel {w v u : Fin P.numCrossings → Fin 2} (i : Fin P.numCrossings)
    {j : Fin P.numCrossings} (hj : v j = 0) (hw : w = update v j 1)
    (z : P.mirror.Circle (mirrorState u) → Bool) :
    edgeMap v u i (edgeMap w v j (topLabel w)) z =
      ∑ y, edgeIncidence mulCoeff comulCoeff P.mirror j (enhance ⟨w, fun _ => false⟩) y *
        edgeIncidence mulCoeff comulCoeff P.mirror i y (enhance ⟨u, z⟩) := by
  rw [← (Equiv.ofBijective _ enhance_bijective).sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single v (fun v' _ hv' => Finset.sum_eq_zero fun y _ => ?_)
      fun h => absurd (Finset.mem_univ v) h]
  · refine Finset.sum_congr rfl fun y _ => congrArg (· * _) ?_
    simp [edgeMap, topLabel, Pi.single_apply]
  · rw [Equiv.ofBijective_apply, edgeIncidence_enhance_eq_zero, zero_mul]
    refine fun h => hv' (funext fun k => ?_)
    rcases eq_or_ne k j with rfl | hk
    · exact h.1.trans hj.symm
    · simpa [hk] using congrFun (h.2.symm.trans hw) k

/-- **The signs of the edges can be moved into the isomorphisms at the vertices**, if the squares
commute. -/
theorem exists_forall_eq_edgeMap_of_squares
    (F : ∀ v u : Fin P.numCrossings → Fin 2, M v →+ M u)
    (hF : ∀ (w u : Fin P.numCrossings → Fin 2) (i j : Fin P.numCrossings), i ≠ j → u i = 0 →
      u j = 0 → w = update (update u i 1) j 1 → ∀ x : M w,
        F (update u i 1) u (F w (update u i 1) x) = F (update u j 1) u (F w (update u j 1) x))
    (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v)
    (hφ : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 →
      ∃ ε : ℤˣ, ∀ g, F (update u i 1) u (φ _ g) = (ε : ℤ) • φ u (edgeMap _ u i g)) :
    ∃ φ' : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v,
      (∀ v, ∃ ε : ℤˣ, ∀ g, φ' v g = (ε : ℤ) • φ v g) ∧
        ∀ u i, u i = 0 → ∀ g, F (update u i 1) u (φ' _ g) = φ' u (edgeMap _ u i g) := by
  choose! ε hε using hφ
  have hsq (u : Fin P.numCrossings → Fin 2) {i j : Fin P.numCrossings} (hij : i ≠ j) (hi : u i = 0)
      (hj : u j = 0) : ε u i * ε (update u i 1) j = ε u j * ε (update u j 1) i := by
    have key {i j : Fin P.numCrossings} (hij : i ≠ j) (hi : u i = 0) (hj : u j = 0)
        (w) (hw : w = update (update u i 1) j 1) (z) :
        (φ u).symm (F (update u i 1) u (F w (update u i 1) (φ w (topLabel w)))) z =
          (ε u i * ε (update u i 1) j : ℤˣ) *
            ∑ y, edgeIncidence mulCoeff comulCoeff P.mirror j (enhance ⟨w, fun _ => false⟩) y *
              edgeIncidence mulCoeff comulCoeff P.mirror i y (enhance ⟨u, z⟩) := by
      have hj' : update u i 1 j = 0 := (update_of_ne hij.symm ..).trans hj
      subst hw
      rw [hε _ j hj', map_zsmul, hε u i hi, smul_smul, map_zsmul, (φ u).symm_apply_apply,
        Pi.smul_apply, smul_eq_mul, edgeMap_edgeMap_topLabel i hj' rfl, mul_comm (ε u i),
        Units.val_mul]
    let w := update (update u i 1) j 1
    have hi' := mirrorState_eq_update hi rfl
    have hj' := mirrorState_eq_update (v := w) ((update_of_ne hij.symm ..).trans hj) rfl
    have hwi : mirrorState w i = false := by simp [w, mirrorState, hij]
    obtain ⟨z, hz, hpos⟩ := exists_pos_square (D := P.mirror) (mirrorState w) hij.symm hj'.1 hwi
    obtain ⟨⟨u', z⟩, rfl⟩ := enhance_bijective.2 z
    obtain rfl : u' = u := mirrorState_bijective.1 (hz.trans (hj'.2 ▸ hi'.2).symm)
    have h1 := key hij hi hj w rfl z
    rw [hF w _ i j hij hi hj rfl, key hij.symm hj hi w (update_comm hij ..) z,
      sum_edgeIncidence_mul_comm P.mirror.isPlanar hij] at h1
    exact (Units.ext (mul_right_cancel₀ hpos.ne' h1)).symm
  let B (s : Fin P.numCrossings → Bool) (k : Fin P.numCrossings) : Fin 2 := if s k then 1 else 0
  have hB (s c) : B (update s c true) = update (B s) c 1 := by
    funext k
    by_cases hk : k = c <;> simp [B, hk]
  obtain ⟨η, hη⟩ := CubeGauge.exists_potential_group (fun s c => ε (B s) c)
    fun s c c' hne hc hc' => by
      simp only [hB]
      exact hsq _ hne (by simp [B, hc]) (by simp [B, hc'])
  let S (v : Fin P.numCrossings → Fin 2) (k : Fin P.numCrossings) : Bool := v k = 1
  have hS (v) : B (S v) = v := by
    funext k
    by_cases hk : v k = 1
    · simp [B, S, hk]
    · simp only [B, S, hk, decide_false, Bool.false_eq_true, if_false]
      omega
  refine ⟨fun v => (φ v).trans (DistribMulAction.toAddEquiv _ (η (S v))),
    fun v => ⟨η (S v), fun g => rfl⟩, fun u i hi g => ?_⟩
  have h1 := hη (S u) i (by simp [S, hi])
  have h2 : S (update u i 1) = update (S u) i true := by
    funext k
    by_cases hk : k = i <;> simp [S, hk]
  rw [hS, ← h2] at h1
  show F _ u (η (S (update u i 1)) • φ _ g) = η (S u) • φ u _
  rw [Units.smul_def, map_zsmul, hε u i hi, smul_smul, h1, ← Units.val_mul, mul_left_comm,
    Int.units_mul_self, mul_one, Int.units_inv_eq_self, Units.smul_def]

/-- **The signs of the edges can be moved into the isomorphisms at the vertices**, if the maps
between the vertices compose. -/
theorem exists_forall_eq_edgeMap
    (F : ∀ v u : Fin P.numCrossings → Fin 2, u ≤ v → M v →+ M u)
    (hF : ∀ (w v u) (hwv : v ≤ w) (hvu : u ≤ v) (x : M w),
      F v u hvu (F w v hwv x) = F w u (hvu.trans hwv) x)
    (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v)
    (hφ : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 →
      ∃ ε : ℤˣ, ∀ g, F (update u i 1) u (le_update_one u i) (φ _ g) =
        (ε : ℤ) • φ u (edgeMap _ u i g)) :
    ∃ φ' : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v,
      ∀ u i, u i = 0 → ∀ g, F (update u i 1) u (le_update_one u i) (φ' _ g) =
        φ' u (edgeMap _ u i g) := by
  classical
  let F' (v u : Fin P.numCrossings → Fin 2) : M v →+ M u := if h : u ≤ v then F v u h else 0
  have hF' {v u} (h : u ≤ v) : F' v u = F v u h := dif_pos h
  obtain ⟨φ', -, h⟩ := exists_forall_eq_edgeMap_of_squares F' (fun w u i j hij _ _ hw x => by
      have h1 : update u i 1 ≤ w := hw ▸ le_update_one _ j
      have h2 : update u j 1 ≤ w := hw ▸ update_comm hij (1 : Fin 2) 1 u ▸ le_update_one _ i
      rw [hF' h1, hF' h2, hF' (le_update_one u i), hF' (le_update_one u j), hF, hF]) φ
    fun u i hi => hF' (le_update_one u i) ▸ hφ u i hi
  exact ⟨φ', fun u i hi => hF' (le_update_one u i) ▸ h u i hi⟩

end FurtherProofs.SingularCube

/-
Tangents along which the sign of a child and that of a cut grow.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SameTangent
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates

/-!
# Tangents to a new rounding

Let the sheets of a split keep still at a vertex and let a point near it be where the new indicator
is below the old one and the old one is not full.  A vector in the overlap then keeps the new
indicator and raises the old one, moves every functional that each axis moves by at most a
multiple of the old indicator by at most that multiple, and is short against the gain of the old
indicator.  So the old indicator less fifteen sixteenths times a large factor outweighs such a
functional along it, and so does the suture function of a cut whose sheet is short there.

## Main results

* `FloerLinks.Lattice.exists_bounded_tangent`: the tangent.
* `FloerLinks.Lattice.exists_same_tangent`: it grows with the suture function of the cut.
-/

noncomputable section

open Set Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {K : ℕ} {κ : ℝ}
  {y : Space}

/-- Where an old face is weighted on both sides the old indicator is not full. -/
theorem sectorValue_lt_one_of_face {S : Set Square} (hac : IsAcuteAt S (vertexNear K y))
    {a : Octant} {r : Plane} (ha : SameSector S (vertexNear K y) (octantOf K y) a)
    (he : IsExposed S (vertexNear K y) a r)
    (hw : 0 < octantWeight (vertexNear K y) (a.flip r) (magnified K κ (vertexNear K y) y)) :
    sectorValue K κ S (vertexNear K y) (octantOf K y) y < 1 := by
  have h : ¬SameSector S (vertexNear K y) (octantOf K y) (a.flip r) := fun h =>
    (hac.sameSector_flip_iff (o := a) (p := r)).1 (ha.symm.trans h) he
  have hle := sectorFun_add_octantWeight_le (p := magnified K κ (vertexNear K y) y) h
  show sectorFun _ _ _ _ < 1
  linarith

/-- Where the new indicator is the old one, so are their differentials. -/
theorem fderiv_sectorValue_eq_of_eq {S S' : Set Square} {v : Vertex} {o : Octant} (hsub : S ⊆ S')
    (heq : sectorValue K κ S' v o y = sectorValue K κ S v o y) (w : Space) :
    fderiv ℝ (sectorValue K κ S' v o) y w = fderiv ℝ (sectorValue K κ S v o) y w := by
  set p := magnified K κ v y
  have hd := contDiff_sectorFun (sheets := S) (v := v) (o := o)
  have hd' := contDiff_sectorFun (sheets := S') (v := v) (o := o)
  have heq' : sectorFun S' v o p = sectorFun S v o p := heq
  have hmin : IsLocalMin (fun x => sectorFun S v o x - sectorFun S' v o x) p :=
    Filter.Eventually.of_forall fun x => by
      simp only [heq', sub_self, sub_nonneg]
      exact sectorFun_le_of_subset hsub
  have h := hmin.fderiv_eq_zero
  rw [fderiv_fun_sub (hd.differentiable (by simp) p) (hd'.differentiable (by simp) p),
    sub_eq_zero] at h
  rw [fderiv_sectorValue, fderiv_sectorValue, ← h]

/-- **A bounded tangent to the new rounding** that raises the old indicator. -/
theorem exists_bounded_tangent (hM : 0 < M) (hK : 0 < K) (hκ : 0 < κ)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : IsAcuteAt (L.split M slab above).sheets (vertexNear K y))
    (hstill : L.IsStillAt M slab (vertexNear K y)) {o : Octant}
    (hold₀ : 0 < sectorValue K κ (L.refined M).sheets (vertexNear K y) o y)
    (hold₁ : sectorValue K κ (L.refined M).sheets (vertexNear K y) o y < 1)
    (hlt : sectorValue K κ (L.split M slab above).sheets (vertexNear K y) o y <
      sectorValue K κ (L.refined M).sheets (vertexNear K y) o y) :
    let U := sectorValue K κ (L.refined M).sheets (vertexNear K y) o
    let U' := sectorValue K κ (L.split M slab above).sheets (vertexNear K y) o
    ∃ w : Space, (∀ q, ¬IsInOverlap K κ y q → w (axisIndex q) = 0) ∧
      fderiv ℝ U' y w = 0 ∧ 0 < fderiv ℝ U y w ∧
      (∀ (D : Space →L[ℝ] ℝ) (C : ℝ),
        (∀ r, IsReached (L.refined M).sheets (vertexNear K y) o r ∨ ¬OnCoarse M (vertexNear K y) r →
          ∀ z, (∀ s, s ≠ r → z (axisIndex s) = 0) → |D z| ≤ C * |fderiv ℝ U y z|) →
        |D w| ≤ C * fderiv ℝ U y w) ∧
      (1 / 2 ≤ U y → U y ≤ 31 / 32 → ∀ r,
        (U y - U' y) * |w (axisIndex r)| ≤ 1056 * (κ / K) * fderiv ℝ U y w) := by
  intro U U'
  set v := vertexNear K y
  set p := magnified K κ v y
  set S := (L.refined M).sheets
  set S' := (L.split M slab above).sheets
  have hacr : IsAcuteAt S v := (hac _).refine hM (Layout.mem_refined hM)
  have hsub : S ⊆ S' := fun _ h => Layout.mem_split.2 (.inl h)
  obtain ⟨b₀, q₀, hb₀, hbq₀, -, -⟩ := exists_weighted_exit (p := p) hold₀ hold₁
  obtain ⟨e, he₁, he₂, he₃, he₄, he₅⟩ := exists_bounded_tangent_raising_old (p := p) hacr hac' hsub
    (fun a b ha hb h => Layout.sameSector_split_of_agree hM hac hstill ha hb h)
    (C := OnCoarse M v) (fun r ⟨_, _, he⟩ => Layout.onCoarse_of_isExposed hM he)
    (fun a r ha he hne => Layout.not_onCoarse_of_added hM hstill hb₀ hbq₀ (ha.of_subset hsub) he
      hne) hold₀ hold₁ hlt
  obtain ⟨F, hF⟩ := exists_latticeCoords_eq K
  have hlin : ∀ x, κ⁻¹ • latticeCoords K (κ • latticeSpace K x) = x := fun x => by
    rw [← hF, map_smul, hF, latticeCoords_latticeSpace hK, inv_smul_smul₀ hκ.ne']
  have hU : fderiv ℝ U y (κ • latticeSpace K e) = fderiv ℝ (sectorFun S v o) p e := by
    rw [fderiv_sectorValue, hlin]
  refine ⟨κ • latticeSpace K e, fun q hq => ?_, ?_, hU ▸ he₃, fun D C hD => ?_,
    fun h₀ h₁ r => ?_⟩
  · simp [latticeSpace_apply, he₁ q hq]
  · rw [fderiv_sectorValue, hlin]
    exact he₂
  · let G : ℝ × ℝ × ℝ →L[ℝ] Space :=
      LinearMap.toContinuousLinearMap
        { toFun := latticeSpace K
          map_add' := fun a b => by
            ext i; fin_cases i <;> simp [latticeSpace, add_div]
          map_smul' := fun c a => by
            ext i; fin_cases i <;> simp [latticeSpace, mul_div_assoc] }
    have h := he₄ (D.comp (κ • G)) C fun r hr e' he' => by
      have hz := hD r hr (κ • latticeSpace K e') fun s hs => by
        simp [latticeSpace_apply, he' s hs]
      rwa [fderiv_sectorValue, hlin] at hz
    rw [hU]
    exact h
  · have h := he₅ h₀ h₁ r
    rw [hU]
    calc (U y - U' y) * |(κ • latticeSpace K e) (axisIndex r)|
        = κ / K * ((U y - U' y) * |pointCoord r e|) := by
          rw [show (κ • latticeSpace K e) (axisIndex r) = κ * (pointCoord r e / K) by
            simp [latticeSpace_apply], abs_mul, abs_div, abs_of_pos hκ, Nat.abs_cast]
          ring
      _ ≤ κ / K * (1056 * fderiv ℝ (sectorFun S v o) p e) :=
          mul_le_mul_of_nonneg_left h (div_nonneg hκ.le K.cast_nonneg)
      _ = _ := by ring

/-- **The sign of a child grows with the suture function of the cut.**  Let `T` be the suture
function of the piece, `H` its height, the old indicator less fifteen sixteenths, and let the
sheet have imaginary part `Y`, gauge `G` and angle differential `Dθ`.  Let `λ` have the sign of
`Y` and let `G` against `Y` and `Dθ` against the mesh be small.  Then the derivative of `T - λ H`
and `G dT - Y dH + H Dθ`, which is that of the suture function of the cut over the gauge times the
gauge, are positive along one tangent to the new rounding. -/
theorem exists_same_tangent (hM : 0 < M) (hK : 0 < K) (hκ : 0 < κ)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : IsAcuteAt (L.split M slab above).sheets (vertexNear K y))
    (hstill : L.IsStillAt M slab (vertexNear K y)) {o : Octant} {H : ℝ}
    (hH : H = sectorValue K κ (L.refined M).sheets (vertexNear K y) o y - 15 / 16)
    (hH₀ : 0 ≤ H) (hH₁ : H ≤ 1 / 32)
    (hu : sectorValue K κ (L.split M slab above).sheets (vertexNear K y) o y ≤
      15 / 16)
    (hlt : sectorValue K κ (L.split M slab above).sheets (vertexNear K y) o y <
      sectorValue K κ (L.refined M).sheets (vertexNear K y) o y)
    {T : Space → ℝ} {C lam G Y B : ℝ} {Dθ : Space →L[ℝ] ℝ}
    (hbound : ∀ r, IsReached (L.refined M).sheets (vertexNear K y) o r ∨
      ¬OnCoarse M (vertexNear K y) r → ∀ z, (∀ s, s ≠ r → z (axisIndex s) = 0) →
        |fderiv ℝ T y z| ≤ C *
          |fderiv ℝ (sectorValue K κ (L.refined M).sheets (vertexNear K y) o) y z|)
    (hlam : C < |lam|) (hlamY : 0 < lam * Y) (hG₀ : 0 ≤ G) (hG : G * C ≤ |Y| / 4)
    (hθ : ∀ w : Space, |Dθ w| ≤ B * ∑ i, |w i|) (hB : B * (κ / K) * 3168 ≤ |Y| / 4) :
    ∃ w : Space, (∀ q, ¬IsInOverlap K κ y q → w (axisIndex q) = 0) ∧
      fderiv ℝ (sectorValue K κ (L.split M slab above).sheets (vertexNear K y) o)
        y w = 0 ∧
      lam * fderiv ℝ (sectorValue K κ (L.refined M).sheets (vertexNear K y) o) y w < 0 ∧
      |fderiv ℝ T y w| ≤
        C * |fderiv ℝ (sectorValue K κ (L.refined M).sheets (vertexNear K y) o) y w| ∧
      0 < fderiv ℝ T y w - lam *
        fderiv ℝ (sectorValue K κ (L.refined M).sheets (vertexNear K y) o) y w ∧
      0 < G * fderiv ℝ T y w - Y *
        fderiv ℝ (sectorValue K κ (L.refined M).sheets (vertexNear K y) o) y w +
          H * Dθ w := by
  set U := sectorValue K κ (L.refined M).sheets (vertexNear K y) o
  set U' := sectorValue K κ (L.split M slab above).sheets (vertexNear K y) o
  obtain ⟨w, hw₁, hw₂, ha, hw₄, hw₅⟩ := exists_bounded_tangent hM hK hκ hac hac' hstill
    (by linarith) (by linarith) hlt
  have hY : 0 < |Y| := abs_pos.2 (right_ne_zero_of_mul hlamY.ne')
  have hb := hw₄ _ C hbound
  have hB0 : 0 ≤ B := by
    have h := (abs_nonneg _).trans (hθ (EuclideanSpace.single 0 1))
    simpa [Fin.sum_univ_three] using h
  have ht : H * |Dθ w| ≤ |Y| / 4 * fderiv ℝ U y w := by
    have hc : ∀ r, H * |w (axisIndex r)| ≤ 1056 * (κ / K) * fderiv ℝ U y w := fun r =>
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans
        (hw₅ (by linarith) (by linarith) r)
    calc H * |Dθ w| ≤ H * (B * ∑ i, |w i|) := mul_le_mul_of_nonneg_left (hθ w) hH₀
      _ = B * (H * |w (axisIndex .xz)| + H * |w (axisIndex .yz)| + H * |w (axisIndex .xy)|) := by
          simp only [Fin.sum_univ_three, axisIndex]; ring
      _ ≤ B * (3 * (1056 * (κ / K) * fderiv ℝ U y w)) :=
          mul_le_mul_of_nonneg_left (by linarith [hc .xz, hc .yz, hc .xy]) hB0
      _ = B * (κ / K) * 3168 * fderiv ℝ U y w := by ring
      _ ≤ |Y| / 4 * fderiv ℝ U y w := mul_le_mul_of_nonneg_right hB ha.le
  have hlam0 : 0 < |lam| := abs_pos.2 (left_ne_zero_of_mul hlamY.ne')
  refine ⟨(-lam) • w, fun q hq => by simp [hw₁ q hq], by rw [map_smul, hw₂, smul_zero], ?_, ?_,
    ?_, ?_⟩
  all_goals simp only [map_smul, smul_eq_mul]
  all_goals set a := fderiv ℝ U y w
  all_goals set b := fderiv ℝ T y w
  · nlinarith [mul_pos (mul_pos hlam0 hlam0) ha, abs_mul_abs_self lam]
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha]
    nlinarith [mul_le_mul_of_nonneg_left hb hlam0.le]
  · nlinarith [mul_le_mul_of_nonneg_left hb hlam0.le, mul_pos (mul_pos hlam0 ha) (sub_pos.2 hlam),
      abs_mul_abs_self lam, le_abs_self (lam * b), abs_mul lam b]
  · have h1 : G * |b| ≤ |Y| / 4 * a :=
      (mul_le_mul_of_nonneg_left hb hG₀).trans (by nlinarith)
    have h2 : lam * Y = |lam| * |Y| := by rw [← abs_mul, abs_of_pos hlamY]
    have h3 : lam * (G * b) ≤ |lam| * (|Y| / 4 * a) :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg hG₀]
        exact mul_le_mul_of_nonneg_left h1 hlam0.le
    have h4 : lam * (H * Dθ w) ≤ |lam| * (|Y| / 4 * a) :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg hH₀]
        exact mul_le_mul_of_nonneg_left ht hlam0.le
    nlinarith [mul_pos (mul_pos hlam0 hY) ha, mul_comm lam Y]

end FloerLinks.Lattice

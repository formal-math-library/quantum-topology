import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.DiskLaw
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.TranslatedLifts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.TriangleCore
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.TriangleData

/-!
# The law of triangles

Boundary lifts of a triangle give to its vertices classes of which two add up to the third and, for
every choice of the orientations, crossing values that give its index.  The means of these are the
numbers of the vertices, and a translate turns the lifts by the coefficients of its domain.  So the
values of the three vertices differ from the index by half the genus, a quarter of the square of
the first Chern class and three quarters of the signature.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.shiftedIndex_eq_numbers`: the
  index through the numbers.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasValue.triangle`: **the
  law.** -/

open Set Function Metric Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer.ModelDisk
  FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x v : SymmetricProductSpace M.Surface n} {p : Fin n → M.Surface} {θ θ' : Fin n → ℝ}

/-- The number at turned angles. -/
theorem meanNumber_turned (hs : M.IsGeneral s)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    {I : (Fin n → Bool) → (Fin n → Bool) → IndexData M.Surface}
    (hI : ∀ ε ε', M.IsPairData s x ε ε' (I ε ε')) (m m' : Fin n → ℤ) :
    M.meanNumber s I (fun k => θ k + m k * (2 * π)) (fun k => θ' k + m' k * (2 * π)) =
      M.meanNumber s I θ θ' + chainShift M.form (M.classMap ℚ (frameWinding 1))
        (M.classMap ℚ (frameWinding (M.reading s))) (M.positionClass s θ θ') (M.standardSum m)
        (M.movedSum s m') := by
  simp only [meanNumber]
  rw [Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ε' _ => by
    rw [crossingValue_turned hs hx hx' (hI ε ε') m m']]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card (Fin n → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp
  ring

/-- The whole turns at one end. -/
theorem turned_zero (θ : Fin n → ℝ) : (fun k => θ k + ((0 : Fin n → ℤ) k : ℤ) * (2 * π)) = θ :=
  funext fun k => by simp

/-- The class of no circles. -/
theorem standardSum_zero : M.standardSum (0 : Fin n → ℤ) = 0 := by simp [standardSum]

/-- The class of no moved circles. -/
theorem movedSum_zero : M.movedSum s (0 : Fin n → ℤ) = 0 := by simp [movedSum]

/-- A moved combination of circles moved again. -/
theorem pushClass_movedSum (m : Fin n → ℤ) :
    M.pushClass s (M.movedSum u m) = M.movedSum (u.trans s) m := by
  simp only [movedSum, map_sum, map_smul, pushClass_circleClass]
  rfl

/-- The vertices of a triangle at the angles of its lifts. -/
theorem mk_lift_ends
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface n)}
    (hw : IsWhitneyTriangle (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
      (torus (range ∘ M.movedCircle (u.trans s))) x (SymmetricProductSpace.mk (s ∘ p)) v w)
    {va vc vb : Fin n → ℝ → ℝ} (hva : IsBoundaryLift M.circle w (-(π / 2)) (π / 2) va)
    (hvc : IsBoundaryLift (M.movedCircle (u.trans s)) w (π / 2) π vc)
    (hvb : IsBoundaryLift (M.movedCircle s) w π (3 * π / 2) vb) :
    SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (va k (-(π / 2))))) = x ∧
    SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (vb k (3 * π / 2)))) = x ∧
    SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (vb k π))) =
      SymmetricProductSpace.mk p ∧
    SymmetricProductSpace.mk (fun k => M.movedCircle u k (Circle.exp (vc k π))) =
      SymmetricProductSpace.mk p ∧
    SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (va k (π / 2)))) = v ∧
    SymmetricProductSpace.mk (fun k => M.movedCircle (u.trans s) k (Circle.exp (vc k (π / 2)))) =
      v := by
  obtain ⟨hx, hy, hv⟩ := diskExtension_vertices hw
  have hπ := Real.pi_pos
  have hmk : ∀ {g : Fin n → M.Surface}, SymmetricProductSpace.mk (s ∘ g) =
      SymmetricProductSpace.mk (s ∘ p) →
        SymmetricProductSpace.mk g = SymmetricProductSpace.mk p := fun h => by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨σ, funext fun k => s.injective (congrFun hσ k)⟩
  refine ⟨?_, ?_, hmk ?_, hmk ?_, ?_, ?_⟩
  · exact (hva.2 _ (left_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension w) exp_neg_pi_div_two_mul_I).trans hx)
  · exact (hvb.2 _ (right_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension w) exp_three_pi_div_two_mul_I).trans hx)
  · exact (hvb.2 _ (left_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension w) Complex.exp_pi_mul_I).trans hy)
  · exact (hvc.2 _ (right_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension w) Complex.exp_pi_mul_I).trans hy)
  · exact (hva.2 _ (right_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension w) exp_pi_div_two_mul_I').trans hv)
  · exact (hvc.2 _ (left_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension w) exp_pi_div_two_mul_I').trans hv)

/-- **The index through the numbers**: at the angles of lifts of a representative two classes add
up to the third and the numbers give the index. -/
theorem shiftedIndex_eq_numbers (h : M.IsGeneralTriple s u)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface n)}
    (hw : IsWhitneyTriangle (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
      (torus (range ∘ M.movedCircle (u.trans s))) x (SymmetricProductSpace.mk (s ∘ p)) v w)
    {va vc vb : Fin n → ℝ → ℝ} (hva : IsBoundaryLift M.circle w (-(π / 2)) (π / 2) va)
    (hvc : IsBoundaryLift (M.movedCircle (u.trans s)) w (π / 2) π vc)
    (hvb : IsBoundaryLift (M.movedCircle s) w π (3 * π / 2) vb) {ax bx ay cy av cv : Fin n → ℝ}
    (hax : ax = fun k => va k (-(π / 2))) (hbx : bx = fun k => vb k (3 * π / 2))
    (hay : ay = fun k => vb k π) (hcy : cy = fun k => vc k π)
    (hav : av = fun k => va k (π / 2)) (hcv : cv = fun k => vc k (π / 2))
    {Ix Iy Iv : (Fin n → Bool) → (Fin n → Bool) → IndexData M.Surface}
    (hIx : ∀ ε ε', M.IsPairData s x ε ε' (Ix ε ε'))
    (hIy : ∀ ε ε', M.IsPairData u (SymmetricProductSpace.mk p) ε ε' (Iy ε ε'))
    (hIv : ∀ ε ε', M.IsPairData (u.trans s) v ε ε' (Iv ε ε')) {F : ℤ}
    (hF : HasShiftedIndex M.base (Quot.mk _ ⟨w, hw⟩ :
      TriangleClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
        (torus (range ∘ M.movedCircle (u.trans s))) x (SymmetricProductSpace.mk (s ∘ p)) v) F) :
    M.positionClass (u.trans s) av cv =
        M.positionClass s ax bx + M.pushClass s (M.positionClass u ay cy) ∧
      (F : ℚ) + n / 2 = M.meanNumber s Ix ax bx +
          (M.meanNumber u Iy ay cy - M.form (M.classMap ℚ (windingCrossed (M.reading s)))
            (M.pushClass s (M.positionClass u ay cy))) - M.meanNumber (u.trans s) Iv av cv +
        M.form (M.positionClass s ax bx) (M.pushClass s (M.positionClass u ay cy)) := by
  classical
  obtain ⟨hx, hx', hy, hy', hv, hv'⟩ := mk_lift_ends hw hva hvc hvb
  rw [show (fun k => M.circle k (Circle.exp (va k (-(π / 2))))) =
    fun k => M.circle k (Circle.exp (ax k)) by rw [hax]] at hx
  rw [show (fun k => M.movedCircle s k (Circle.exp (vb k (3 * π / 2)))) =
    fun k => M.movedCircle s k (Circle.exp (bx k)) by rw [hbx]] at hx'
  rw [show (fun k => M.circle k (Circle.exp (vb k π))) =
    fun k => M.circle k (Circle.exp (ay k)) by rw [hay]] at hy
  rw [show (fun k => M.movedCircle u k (Circle.exp (vc k π))) =
    fun k => M.movedCircle u k (Circle.exp (cy k)) by rw [hcy]] at hy'
  rw [show (fun k => M.circle k (Circle.exp (va k (π / 2)))) =
    fun k => M.circle k (Circle.exp (av k)) by rw [hav]] at hv
  rw [show (fun k => M.movedCircle (u.trans s) k (Circle.exp (vc k (π / 2)))) =
    fun k => M.movedCircle (u.trans s) k (Circle.exp (cv k)) by rw [hcv]] at hv'
  have hs := h.first.mem
  have hu := h.second.mem
  have hg := M.circle_attaching.isCurveFamily
  have hgs := M.isCurveFamily_movedCircle s
  have hgt := M.isCurveFamily_movedCircle (u.trans s)
  have hmem := tripleMaps_mem (M := M) hs hu
  set T : Fin n → Bool := fun _ => true
  set kc := M.classMap ℚ (windingCrossed (M.reading s))
  set ly := M.pushClass s (M.positionClass u ay cy)
  set lx := M.positionClass s ax bx
  have hdata := fun εa εb εc => h.exists_data hx hx' hy hy' hv hv' ![εa, εb, εc]
  -- cycles
  obtain ⟨hcy', hcly⟩ := chainClass_moved (s := s) ((hIy T T).isCycle hy hy')
  have hposy : Finsupp.mapDomain (s ∘ ·) (position (M.tether T) M.circle ay -
      position (M.movedTether u T) (M.movedCircle u) cy) =
      position (M.movedTether s T) (M.movedCircle s) ay -
        position (M.movedTether (u.trans s) T) (M.movedCircle (u.trans s)) cy := by
    simp only [position, Finsupp.mapDomain_sub, Finsupp.mapDomain_add, mapDomain_arcs, movedTether,
      tether, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    rfl
  rw [hposy] at hcy' hcly
  obtain ⟨qx, rfl⟩ := SymmetricProductSpace.mk_surjective x
  have hcx := (hIx T T).isCycle hx hx'
  obtain ⟨qv, rfl⟩ := SymmetricProductSpace.mk_surjective v
  have hcv' := (hIv T T).isCycle hv hv'
  have esub : ∀ P Q : Chain M.Surface, P - Q = P + (-1 : ℚ) • Q := fun P Q => by
    rw [neg_one_smul, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · have hcyc := (hcx.add hcy').add (hcv'.smul (-1))
    rw [← esub] at hcyc
    have hz := chainClass_positions_eq_zero hg.continuous hgs.continuous hgt.continuous hva hvc hvb
      (τa := M.tether T) (τb := M.movedTether s T) (τc := M.movedTether (u.trans s) T) hax hav hcv
      hcy hay hbx hcyc
    rw [esub, chainClass_add (hcx.add hcy') (hcv'.smul (-1)), chainClass_add hcx hcy',
      chainClass_smul hcv', neg_one_smul, ← sub_eq_add_neg, sub_eq_zero, hcly] at hz
    exact hz.symm
  -- the index for each choice of the orientations
  have hrs : ∀ (δ : Fin n → Bool) (g : Fin n → Circle → M.Surface),
      range ∘ orient δ g = range ∘ g := fun δ g => funext fun k => range_orient δ g k
  have hkey : ∀ εa εb εc, (F : ℚ) =
      crossingValue (Ix εa εb) (M.tether εa) (M.movedTether s εb) (orient εa M.circle)
          (orient εb (M.movedCircle s)) (signAngle εa ax) (signAngle εb bx) +
        crossingValue (Iy εb εc) (M.tether εb) (M.movedTether u εc) (orient εb M.circle)
          (orient εc (M.movedCircle u)) (signAngle εb ay) (signAngle εc cy) -
        crossingValue (Iv εa εc) (M.tether εa) (M.movedTether (u.trans s) εc)
          (orient εa M.circle) (orient εc (M.movedCircle (u.trans s))) (signAngle εa av)
          (signAngle εc cv) +
        (-M.form kc ly + ((M.tetherTurns s : ℚ) + M.tetherTurns u - M.tetherTurns (u.trans s)) / 4 -
          (n : ℚ) / 2 + M.form lx ly) := by
    intro εa εb εc
    obtain ⟨K, hK⟩ := hdata εa εb εc
    have hKx : M.IsPairData s (SymmetricProductSpace.mk qx) εa εb K :=
      hK.isPairData (i := 0) (j := 1) rfl hs fun q hq => Or.inl (Or.inl hq)
    have hKv : M.IsPairData (u.trans s) (SymmetricProductSpace.mk qv) εa εc K :=
      hK.isPairData (i := 0) (j := 2) rfl h.third.mem fun q hq => Or.inr hq
    have hKy : M.IsPairData u (SymmetricProductSpace.mk p) εb εc (K.conjugate s.symm) :=
      hK.isPairData_second hs hu
    rw [← crossingValue_pair_congr h.first hx hx' (hIx εa εb) hKx,
      ← crossingValue_pair_congr h.second hy hy' (hIy εb εc) hKy,
      ← crossingValue_pair_congr h.third hv hv' (hIv εa εc) hKv]
    have hsec := crossingValue_second hs hu hy hy' hK
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsec
    obtain ⟨hw', hF'⟩ : ∃ hw' : IsWhitneyTriangle (torus (range ∘ orient εa M.circle))
        (torus (range ∘ orient εb (M.movedCircle s)))
        (torus (range ∘ orient εc (M.movedCircle (u.trans s)))) (SymmetricProductSpace.mk qx)
        (SymmetricProductSpace.mk (s ∘ p)) (SymmetricProductSpace.mk qv) w,
        HasShiftedIndex M.base (Quot.mk _ ⟨w, hw'⟩ :
          TriangleClass (torus (range ∘ orient εa M.circle))
            (torus (range ∘ orient εb (M.movedCircle s)))
            (torus (range ∘ orient εc (M.movedCircle (u.trans s)))) (SymmetricProductSpace.mk qx)
            (SymmetricProductSpace.mk (s ∘ p)) (SymmetricProductSpace.mk qv)) F := by
      have hgen : ∀ {A B C : Fin n → Set M.Surface}, A = range ∘ M.circle →
          B = range ∘ M.movedCircle s → C = range ∘ M.movedCircle (u.trans s) →
          ∃ hw' : IsWhitneyTriangle (torus A) (torus B) (torus C) (SymmetricProductSpace.mk qx)
              (SymmetricProductSpace.mk (s ∘ p)) (SymmetricProductSpace.mk qv) w, ∃ μ m : ℤ,
            IsTriangleIndex A B C (Quot.mk _ ⟨w, hw'⟩ : TriangleClass (torus A) (torus B) (torus C)
              (SymmetricProductSpace.mk qx) (SymmetricProductSpace.mk (s ∘ p)) (SymmetricProductSpace.mk qv)) μ ∧
            IsTriangleMultiplicity M.base (Quot.mk _ ⟨w, hw'⟩ : TriangleClass (torus A) (torus B)
              (torus C) (SymmetricProductSpace.mk qx) (SymmetricProductSpace.mk (s ∘ p))
              (SymmetricProductSpace.mk qv)) m ∧
            F = μ - 2 * m := by
        rintro _ _ _ rfl rfl rfl
        exact ⟨hw, hF⟩
      exact hgen (hrs εa _) (hrs εb _) (hrs εc _)
    obtain ⟨-, e⟩ := shiftedIndex_eq_of_lifts (x := SymmetricProductSpace.mk qx)
      (y := SymmetricProductSpace.mk (s ∘ p)) (v := SymmetricProductSpace.mk qv)
      (a := orient εa M.circle) (b := orient εb (M.movedCircle s))
      (c := orient εc (M.movedCircle (u.trans s))) hK.index (hK.system 0) (hK.system 1) (hK.system 2)
      (crosses_orient hg hgs (h.crosses 0 1 (by decide)) εa εb)
      (crosses_orient hgs hgt (h.crosses 1 2 (by decide)) εb εc)
      (crosses_orient hg hgt (h.crosses 0 2 (by decide)) εa εc)
      (hK.tether 0) (hK.tether 1) (hK.tether 2)
      (fun q hq => Or.inl (Or.inl (Or.inr (Or.inr hq))))
      (fun q hq => by
        obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
        exact Or.inl (Or.inr (mem_image_of_mem s (Or.inr (Or.inr
          (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩))))))
      (fun q hq => Or.inr (Or.inr (Or.inr hq))) hK.sum_sign
      (fun q hq => by
        obtain ⟨γ, hγ, h₀, h₁, hd⟩ := M.exists_path_to_zero (hK.zeros_eq ▸ hq)
        refine ⟨γ, hγ, h₀, h₁, fun r hr => ?_⟩
        simp only [range_orient] at hr
        rcases hr with hr | hr | hr <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hr
        exacts [M.notMem_movedCircle (hmem 0) (hd r) k hk,
          M.notMem_movedCircle (hmem 1) (hd r) k hk, M.notMem_movedCircle (hmem 2) (hd r) k hk])
      hw' (isBoundaryLift_orient εa hva) (isBoundaryLift_orient εc hvc)
      (isBoundaryLift_orient εb hvb) (ax := signAngle εa ax) (av := signAngle εa av)
      (cv := signAngle εc cv) (cy := signAngle εc cy) (bY := signAngle εb ay)
      (bx := signAngle εb bx) (by rw [hax]) (by rw [hav]) (by rw [hcv]) (by rw [hcy]) (by rw [hay])
      (by rw [hbx]) hF'
    change (F : ℚ) = crossingValue K (M.tether εa) (M.movedTether s εb) _ _ _ _ +
      crossingValue K (M.movedTether s εb) (M.movedTether (u.trans s) εc) _ _ _ _ -
      crossingValue K (M.tether εa) (M.movedTether (u.trans s) εc) _ _ _ _ - _ -
      pairing K.push K.time (position (M.tether εa) _ _ - position (M.movedTether s εb) _ _)
        (position (M.movedTether s εb) _ _ - position (M.movedTether (u.trans s) εc) _ _) at e
    have eP : position (M.tether εa) (orient εa M.circle) (signAngle εa ax) -
        position (M.movedTether s εb) (orient εb (M.movedCircle s)) (signAngle εb bx) =
      position (M.tether T) M.circle ax - position (M.movedTether s T) (M.movedCircle s) bx :=
      position_sub_orient εa εb
    have eR : position (M.movedTether s εb) (orient εb (M.movedCircle s)) (signAngle εb ay) -
        position (M.movedTether (u.trans s) εc) (orient εc (M.movedCircle (u.trans s)))
          (signAngle εc cy) =
      position (M.movedTether s T) (M.movedCircle s) ay -
        position (M.movedTether (u.trans s) T) (M.movedCircle (u.trans s)) cy := by
      have eT : signAngle T M.baseAngle = M.baseAngle := funext fun k => rfl
      simp only [movedTether, position_orient, eT]
    have hW : ∀ k, orient εa M.circle k (Circle.exp (signAngle εa ax k)) ∈
        M.tripleCorners s u (SymmetricProductSpace.mk qx) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk qv) :=
      fun k => Or.inl (Or.inl (orient_mem_cornerSet (s := s) hx εa k))
    have hW' : ∀ k, orient εb (M.movedCircle s) k (Circle.exp (signAngle εb bx k)) ∈
        M.tripleCorners s u (SymmetricProductSpace.mk qx) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk qv) :=
      fun k => Or.inl (Or.inl (orient_mem_cornerSet (s := s) hx' εb k))
    have hWy : ∀ k, orient εb (M.movedCircle s) k (Circle.exp (signAngle εb ay k)) ∈
        M.tripleCorners s u (SymmetricProductSpace.mk qx) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk qv) :=
      fun k => Or.inl (Or.inr ⟨_, orient_mem_cornerSet (s := u) hy εb k, rfl⟩)
    have hWy' : ∀ k, orient εc (M.movedCircle (u.trans s)) k (Circle.exp (signAngle εc cy k)) ∈
        M.tripleCorners s u (SymmetricProductSpace.mk qx) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk qv) :=
      fun k => Or.inl (Or.inr ⟨_, orient_mem_cornerSet (s := u) hy' εc k, rfl⟩)
    have hP : IsPushable K.push K.time
        (M.tripleCorners s u (SymmetricProductSpace.mk qx) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk qv))
        (position (M.tether εa) (orient εa M.circle) (signAngle εa ax) -
          position (M.movedTether s εb) (orient εb (M.movedCircle s)) (signAngle εb bx)) :=
      ((hK.tether 0).isPushable_position (hK.system 0).family.continuous (hK.system 0).points
        hW).sub ((hK.tether 1).isPushable_position (hK.system 1).family.continuous
          (hK.system 1).points hW')
    have hR : IsPushable K.push K.time
        (M.tripleCorners s u (SymmetricProductSpace.mk qx) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk qv))
        (position (M.movedTether s εb) (orient εb (M.movedCircle s)) (signAngle εb ay) -
          position (M.movedTether (u.trans s) εc) (orient εc (M.movedCircle (u.trans s)))
            (signAngle εc cy)) :=
      ((hK.tether 1).isPushable_position (hK.system 1).family.continuous (hK.system 1).points
        hWy).sub ((hK.tether 2).isPushable_position (hK.system 2).family.continuous
          (hK.system 2).points hWy')
    obtain ⟨hQ, -, -, hfd, hrk⟩ := (exists_intersectionForm ℚ M.isOfType M.isDualPair
      M.circle_attaching M.dual_attaching).choose_spec
    have hpair := pairing_eq_neg_form M.isDualPair M.circle_attaching M.dual_attaching hrk hQ
      hK.index.push hK.index.ne_zero hP hR (fun f => by rw [eP]; exact hcx.boundary f)
      (fun f => by rw [eR]; exact hcy'.boundary f)
    rw [hpair, eP, eR, hcly, hsec] at e
    change _ = _ - -M.form lx ly at e
    linear_combination e
  -- the means
  have e := Finset.sum_congr rfl fun εa (_ : εa ∈ (Finset.univ : Finset (Fin n → Bool))) =>
    Finset.sum_congr rfl fun εb (_ : εb ∈ (Finset.univ : Finset (Fin n → Bool))) =>
      Finset.sum_congr rfl fun εc (_ : εc ∈ (Finset.univ : Finset (Fin n → Bool))) =>
        hkey εa εb εc
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at e
  have hN : (Fintype.card (Fin n → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [meanNumber]
  field_simp at e ⊢
  linear_combination e

/-- **The law of triangles.** -/
theorem HasValue.triangle (hn : 0 < n) (h : M.IsGeneralTriple s u)
    (hT : IsPointedTriple M.circle (M.movedCircle s) (M.movedCircle (u.trans s)) M.base)
    {ψ : TriangleClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
      (torus (range ∘ M.movedCircle (u.trans s))) x (SymmetricProductSpace.mk (s ∘ p)) v}
    {F : ℤ} (hF : HasShiftedIndex M.base ψ F) {q : ℚ} (hq : HasTriangleChernSquare M.base ψ q)
    {σ : ℤ}
    (hσ : IsTripleSignature M.circle (M.movedCircle s) (M.movedCircle (u.trans s)) M.base σ)
    {qx qy qv : ℚ} (hqx : M.HasValue s x qx)
    (hqy : M.HasValue u (SymmetricProductSpace.mk p) qy) (hqv : M.HasValue (u.trans s) v qv)
    (hcx : M.IsCentredAt s x) (hcy : M.IsCentredAt u (SymmetricProductSpace.mk p))
    (hcv : M.IsCentredAt (u.trans s) v) :
    qx + qy - qv = F + n / 2 - q / 4 + 3 / 4 * σ := by
  have hs := h.first.mem
  have hu := h.second.mem
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quot.exists_rep ψ
  have hg := M.circle_attaching.isCurveFamily
  have hgs := M.isCurveFamily_movedCircle s
  have hgt := M.isCurveFamily_movedCircle (u.trans s)
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := M.circle) (b := M.movedCircle s)
    (c := M.movedCircle (u.trans s)) hw
  obtain ⟨va, hva⟩ : ∃ r, IsBoundaryLift M.circle w (-(π / 2)) (π / 2) r :=
    exists_isBoundaryLift hg (hedge 0 (by omega))
  obtain ⟨vc, hvc⟩ : ∃ r, IsBoundaryLift (M.movedCircle (u.trans s)) w (π / 2) π r :=
    exists_isBoundaryLift hgt (hedge 1 (by omega))
  obtain ⟨vb, hvb⟩ : ∃ r, IsBoundaryLift (M.movedCircle s) w π (3 * π / 2) r :=
    exists_isBoundaryLift hgs (hedge 2 (by omega))
  obtain ⟨hx, hx', hy, hy', hv, hv'⟩ := mk_lift_ends hw hva hvc hvb
  choose Ix hIx using exists_isPairData h.first hx hx'
  choose Iy hIy using exists_isPairData h.second hy hy'
  choose Iv hIv using exists_isPairData h.third hv hv'
  obtain ⟨hl, hF0⟩ := shiftedIndex_eq_numbers h hw hva hvc hvb rfl rfl rfl rfl rfl rfl hIx hIy hIv hF
  set ax := fun k => va k (-(π / 2)) with hax
  set bx := fun k => vb k (3 * π / 2) with hbx
  set ay := fun k => vb k π with hay
  set cy := fun k => vc k π with hcy'
  set av := fun k => va k (π / 2) with hav
  set cv := fun k => vc k (π / 2) with hcv'
  rw [HasValue.unique h.first ⟨ax, bx, Ix, hx, hx', hIx, rfl⟩ hqx,
    HasValue.unique h.second ⟨ay, cy, Iy, hy, hy', hIy, rfl⟩ hqy,
    HasValue.unique h.third ⟨av, cv, Iv, hv, hv', hIv, rfl⟩ hqv, hl]
  set ka := M.classMap ℚ (frameWinding 1)
  set kb := M.classMap ℚ (frameWinding (M.reading s))
  set kc := M.classMap ℚ (frameWinding (M.reading (u.trans s))) with hkc
  set lx := M.positionClass s ax bx
  set lu := M.positionClass u ay cy
  set C := M.classMap ℚ (windingCrossed (M.reading s))
  refine degreeOf_triangle hs hu hn hT (ψ := Quot.mk _ ⟨w, hw⟩) (hcx ax bx hx hx')
    (hcy ay cy hy hy') (hl ▸ hcv av cv hv hv') (fun P ja jb jc ψ' F' hP htr hF' => ?_)
    (by rw [translatedIndex_zero]; exact hF0) hq hσ
  obtain ⟨⟨w', hw'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨va', vc', vb', hva', hvc', hvb', ea, ec, eb, eA, eC, eB⟩ :=
    exists_lifts_translate hT hw hw' hP htr hva hvc hvb
  have hI0 := hIy (fun _ => true) (fun _ => true)
  obtain ⟨-, e⟩ := shiftedIndex_eq_numbers h hw' hva' hvc' hvb' (ax := fun k => ax k + ((0 : Fin n → ℤ) k : ℤ) * (2 * π))
    (bx := fun k => bx k + jb k * (2 * π)) (ay := fun k => ay k + ((0 : Fin n → ℤ) k : ℤ) * (2 * π))
    (cy := fun k => cy k + jc k * (2 * π)) (av := fun k => av k + ja k * (2 * π))
    (cv := fun k => cv k + ((0 : Fin n → ℤ) k : ℤ) * (2 * π))
    (by rw [turned_zero, ea]) eB.symm (by rw [turned_zero, eb]) eC.symm eA.symm
    (by rw [turned_zero, ec]) hIx hIy hIv hF'
  rw [meanNumber_turned h.first hx hx' hIx, meanNumber_turned h.second hy hy' hIy,
    meanNumber_turned h.third hv hv' hIv,
    positionClass_turned hx hx' (hIx (fun _ => true) fun _ => true),
    positionClass_turned hy hy' hI0, hl] at e
  simp only [standardSum_zero, movedSum_zero, add_zero] at e
  rw [map_sub (M.pushClass s), pushClass_movedSum] at e
  have eCy : chainShift M.form (M.classMap ℚ (frameWinding 1))
        (M.classMap ℚ (frameWinding (M.reading u))) lu 0 (M.movedSum u jc) =
      chainShift M.form kb kc (M.pushClass s lu) 0 (M.movedSum (u.trans s) jc) -
        M.form C (M.movedSum (u.trans s) jc) := by
    have hk : kc = M.pushClass s (M.classMap ℚ (frameWinding (M.reading u))) +
        M.classMap ℚ (-windingCrossed (M.reading s)) := by
      rw [← classMap_frameWinding_mul hs, ← M.reading_trans s hs u hu]
    simp only [chainShift, map_zero, LinearMap.zero_apply, zero_add, sub_zero, hk, M.classMap_neg,
      map_add, map_neg, ← pushClass_movedSum, form_pushClass hs]
    linear_combination -M.form_spec.2.1.neg_eq C (M.pushClass s (M.movedSum u jc))
  rw [eCy] at e
  rw [translatedIndex, show (∑ i, (ja i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap
      (hT.2.1.1 i))) =
      M.standardSum ja from rfl,
    show (∑ i, (jb i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap
        (hT.2.2.1.1 i))) = M.movedSum s jb from rfl,
    show (∑ i, (jc i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.2.2.1.1 i))) =
      M.movedSum (u.trans s) jc from rfl, e]
  simp only [map_sub, LinearMap.sub_apply]
  ring

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

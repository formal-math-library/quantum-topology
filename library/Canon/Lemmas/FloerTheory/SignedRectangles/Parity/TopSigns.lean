/-
Lemmas only: the signs of the tuples of upper crossings of the auxiliary quadruple.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TriangleParity
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPairs

/-!
# The signs of the upper crossings

In a band the difference of the graphs of two of the four families rises through zero at the upper
crossing, so there the later family crosses the earlier one from the right.  On the torus the
auxiliary curve rises, the middle one falls, the meridian is vertical and the longitude
horizontal, so the sign of a meeting depends on the two families alone.  So for each pair all
tuples of upper crossings have one sign, and the signs of the three pairs of any three families
multiply to one (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.auxPairSign`: the sign of a pair.

## Main results

* `FloerTheory.SignedRectangles.torusSign_auxTuple`: the tuples of upper crossings have it.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ClassMaslov HeegaardFloer.MaslovParity FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.SignedRectangles

/-- The sign of a pair of the four families at the upper crossings. -/
def auxPairSign (a b : Fin 4) : ℤˣ :=
  if a = 0 ∧ b = 1 ∨ a = 2 ∧ b = 3 then 1 else -1

/-- The signs of the three pairs of three of the families multiply to one. -/
theorem auxPairSign_mul {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    auxPairSign a b * auxPairSign b c * auxPairSign a c = 1 := by
  revert hab hbc
  revert a b c
  decide

/-- The directions of the four curves of the torus, up to the scales of the coordinates. -/
def auxDirection : Fin 4 → ℝ × ℝ :=
  ![(1, 1), (0, 1), (1, -1), (1, 0)]

/-- A line over a line has the sign of their area. -/
theorem lineSign_eq {v w : ℂ} {s : ℤˣ} (h : 0 < ((s : ℤ) : ℝ) * (conj v * w).im) :
    lineSign v w = s := by
  have hv : v ≠ 0 := fun e => by simp [e] at h
  rw [Index.im_conj_mul v w hv, mul_left_comm] at h
  have h' : 0 < ((s : ℤ) : ℝ) * (w / v).im :=
    (mul_pos_iff_of_pos_left (Complex.normSq_pos.2 hv)).1 h
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [lineSign, if_pos (by simpa using h')]
  · rw [lineSign, if_neg (fun hp => by simp at h'; linarith)]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

/-- The circles in the bands are the graphs, by their parameters. -/
theorem auxFamilies_castSucc_exp (c : Fin 4) (i : Fin t) (φ : ℝ) :
    F.auxFamilies hε hε' c i.castSucc (Circle.exp φ) = F.band i (φ, auxGraphs ε c φ) := by
  have key : F.auxFamilies hε hε' c i.castSucc = graphCircle (F.band i) (auxGraphs ε c) := by
    fin_cases c <;>
      simp [TriangleFrame.auxFamilies, TriangleFrame.auxSystem, TriangleFrame.meridianSystem,
        TriangleFrame.middleSystem, TriangleFrame.longitudeSystem, auxGraphs, Pi.zero_def]
  rw [key, graphCircle]
  exact circleDescent_exp ((F.isBand i).periodic_graph (periodic_auxGraphs ε c)) φ

/-- **The curves of the torus** run in the directions of the four families. -/
theorem exists_auxLast_coord (hr : ε ≤ F.radius) (c : Fin 4) :
    ∃ q : ℝ → ℝ × ℝ, (∀ φ, F.auxFamilies hε hε' c (Fin.last t) (Circle.exp φ) = F.torus (q φ)) ∧
      ∀ φ, q φ ∈ cross F.radius ∧ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
        HasDerivAt q (r * (auxDirection c).1, s * (auxDirection c).2) φ := by
  set k : ℝ := (2 * π)⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 Real.two_pi_pos
  have hlin : ∀ φ : ℝ, HasDerivAt (fun φ => φ / (2 * π)) k φ := fun φ => by
    simpa [hk, one_div] using (hasDerivAt_id' φ).div_const (2 * π)
  fin_cases c
  · refine ⟨fun φ => (φ / (2 * π), auxHeight hε hε' (7 / 20) (φ / (2 * π))), fun φ => ?_,
      fun φ => ⟨auxHeight_mem_cross hε hε' (by linarith) _, k,
        deriv (auxHeight hε hε' (7 / 20)) (φ / (2 * π)) * k, hk0,
        mul_pos (deriv_auxHeight_pos hε hε' _ _) hk0, ?_⟩⟩
    · show F.auxSystem hε hε' (Fin.last t) (Circle.exp φ) = _
      simp only [TriangleFrame.auxSystem, Fin.snoc_last, graphCircle]
      exact circleDescent_exp (F.periodic_longitudeChart (exists_auxHeight_add_one hε hε' _)) φ
    · simpa [auxDirection] using (hlin φ).prodMk
        ((((contDiff_auxHeight hε hε' (7 / 20)).differentiable (by simp) _).hasDerivAt).comp φ
          (hlin φ))
  · refine ⟨fun φ => (0, φ / (2 * π)), fun φ => ?_,
      fun φ => ⟨F.meridian_mem_cross _, 1, k, one_pos, hk0, ?_⟩⟩
    · show F.meridianSystem (Fin.last t) (Circle.exp φ) = _
      simp only [TriangleFrame.meridianSystem, Fin.snoc_last, graphCircle]
      exact circleDescent_exp F.periodic_meridianChart φ
    · simpa [auxDirection] using (hasDerivAt_const φ (0 : ℝ)).prodMk (hlin φ)
  · refine ⟨fun φ => (φ / (2 * π), middleHeight hε hε' (φ / (2 * π))), fun φ => ?_,
      fun φ => ⟨diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) hr _, k,
        -deriv (middleHeight hε hε') (φ / (2 * π)) * k, hk0,
        mul_pos (neg_pos.2 (deriv_middleHeight_neg hε hε' _)) hk0, ?_⟩⟩
    · show F.middleSystem hε hε' (Fin.last t) (Circle.exp φ) = _
      simp only [TriangleFrame.middleSystem, Fin.snoc_last, graphCircle]
      exact circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
        have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
          (3 / 10) u 1
        push_cast at this ⊢
        linarith⟩) φ
    · simpa [auxDirection] using (hlin φ).prodMk
        (((((contDiff_diagonalHeight _ _ hε hε' _).differentiable (by simp)) _).hasDerivAt).comp φ
          (hlin φ))
  · refine ⟨fun φ => (φ / (2 * π), 0), fun φ => ?_,
      fun φ => ⟨F.longitude_mem_cross _, k, 1, hk0, one_pos, ?_⟩⟩
    · show F.longitudeSystem ε (Fin.last t) (Circle.exp φ) = _
      simp only [TriangleFrame.longitudeSystem, Fin.snoc_last, graphCircle]
      exact circleDescent_exp F.periodic_longitude φ
    · simpa [auxDirection] using (hlin φ).prodMk (hasDerivAt_const φ (0 : ℝ))

variable [RiemannSurface S]

/-- At an upper crossing of a band the later family crosses the earlier one from the right. -/
theorem lineSign_band (hε20 : ε < 1 / 20) {a b : Fin 4} (hab : a < b)
    (ha : IsCurveFamily (F.auxFamilies hε hε' a)) (hb : IsCurveFamily (F.auxFamilies hε hε' b))
    (i : Fin t) :
    lineSign (velocity (F.auxFamilies hε hε' a i.castSucc) (Circle.exp (auxWaveShift a b)))
      (velocity (F.auxFamilies hε hε' b i.castSucc) (Circle.exp (auxWaveShift a b))) = 1 := by
  set φ := auxWaveShift a b with hφ
  obtain ⟨hK, -⟩ := auxWaveHeight_bounds hε hab
  have hd : ∀ c, Differentiable ℝ (auxGraphs ε c) := fun c => by
    simp only [funext (auxGraphs_eq_phasor ε c)]
    fun_prop
  have hsub : deriv (auxGraphs ε b) φ - deriv (auxGraphs ε a) φ = auxWaveHeight ε a b := by
    rw [← deriv_fun_sub (hd b φ) (hd a φ),
      show (fun s => auxGraphs ε b s - auxGraphs ε a s) =
        fun s => auxWaveHeight ε a b * Real.sin (s - auxWaveShift a b) from
        funext (auxGraphs_sub ε a b),
      deriv_const_mul_field, deriv_comp_sub_const (f := Real.sin), Real.deriv_sin, ← hφ, sub_self,
      Real.cos_zero, mul_one]
  have heq : auxGraphs ε b φ = auxGraphs ε a φ := sub_eq_zero.1 (by
    rw [auxGraphs_sub ε a b, ← hφ, sub_self, Real.sin_zero, mul_zero])
  have hlt : |auxGraphs ε a φ| < 1 :=
    (abs_auxGraphs_le hε a φ).trans_lt (by linarith)
  have da := (hasDerivAt_id' φ).prodMk (hd a φ).hasDerivAt
  have db := (hasDerivAt_id' φ).prodMk (hd b φ).hasDerivAt
  refine lineSign_eq ?_
  rw [TriangleFrame.velocity_eq_bandDeriv (ha.contMDiff _)
      (((F.isBand i).contMDiff _).mdifferentiableAt (by simp)) da
      (auxFamilies_castSucc_exp F hε hε' a i),
    TriangleFrame.velocity_eq_bandDeriv (hb.contMDiff _)
      (((F.isBand i).contMDiff _).mdifferentiableAt (by simp)) db
      (auxFamilies_castSucc_exp F hε hε' b i),
    heq, im_conj_mul_eq_signedArea, Isotopy.signedArea_map]
  have hp := F.band_pos i (φ, auxGraphs ε a φ) hlt
  simp only [Isotopy.bandDeriv] at hp ⊢
  rw [Units.val_one, Int.cast_one, one_mul]
  exact mul_pos (by linarith) hp

/-- **The sign of a meeting on the torus** depends on the two families alone. -/
theorem lineSign_last (hr : ε ≤ F.radius) {a b : Fin 4} (hab : a < b)
    (ha : IsCurveFamily (F.auxFamilies hε hε' a)) (hb : IsCurveFamily (F.auxFamilies hε hε' b))
    {σ τ : Circle}
    (h : F.auxFamilies hε hε' a (Fin.last t) σ = F.auxFamilies hε hε' b (Fin.last t) τ) :
    lineSign (velocity (F.auxFamilies hε hε' a (Fin.last t)) σ)
      (velocity (F.auxFamilies hε hε' b (Fin.last t)) τ) = auxPairSign a b := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective σ
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective τ
  obtain ⟨qa, hqa, hda⟩ := exists_auxLast_coord F hε hε' hr a
  obtain ⟨qb, hqb, hdb⟩ := exists_auxLast_coord F hε hε' hr b
  obtain ⟨hma, r, s, hr₀, hs₀, da⟩ := hda θ
  obtain ⟨hmb, r', s', hr₀', hs₀', db⟩ := hdb φ
  rw [hqa, hqb] at h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ hma _ hmb h
  refine lineSign_eq ?_
  rw [TriangleFrame.velocity_eq_bandDeriv (ha.contMDiff _)
      ((F.torus_isLocalDiffeomorphAt _ hma).mdifferentiableAt (by simp)) da hqa,
    TriangleFrame.velocity_eq_bandDeriv (hb.contMDiff _)
      ((F.torus_isLocalDiffeomorphAt _ hmb).mdifferentiableAt (by simp)) db hqb,
    F.bandDeriv_torus_translate hmb m n
      (show qa θ = ((qb φ).1 + m, (qb φ).2 + n) from Prod.ext (by linarith) (by linarith)),
    im_conj_mul_eq_signedArea, Isotopy.signedArea_map, ← mul_assoc]
  refine mul_pos ?_ (F.torus_pos (qb φ) hmb)
  fin_cases a <;> fin_cases b <;> simp at hab <;> simp [auxPairSign, auxDirection] <;> positivity

/-- **The sign of a tuple of upper crossings** is the sign of the pair. -/
theorem torusSign_auxTuple (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) {a b : Fin 4} (hab : a < b)
    {p : S} (hp : p ∈ F.auxMeets hε hε' a b) :
    torusSign (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
      (F.auxTuple ε a b (fun _ => true) p) = auxPairSign a b := by
  have hc := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr
  obtain ⟨⟨σp, hσp⟩, τp, hτp⟩ := hp
  set φ := auxWaveShift a b with hφ
  have heq : auxGraphs ε b φ = auxGraphs ε a φ := sub_eq_zero.1 (by
    rw [auxGraphs_sub ε a b, ← hφ, sub_self, Real.sin_zero, mul_zero])
  let σ : Fin (t + 1) → Circle := Fin.snoc (α := fun _ => Circle) (fun _ => Circle.exp φ) σp
  let τ : Fin (t + 1) → Circle := Fin.snoc (α := fun _ => Circle) (fun _ => Circle.exp φ) τp
  have hpar : IsParameters (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
      (F.auxTuple ε a b (fun _ => true) p) σ τ 1 := by
    refine ⟨congrArg SymmetricProductSpace.mk (funext fun k => ?_), funext fun k => ?_⟩ <;>
      induction k using Fin.lastCases
    · simpa [σ] using hσp
    · simp [σ, auxFamilies_castSucc_exp, TriangleFrame.auxBand, Isotopy.cornerAngle, hφ]
    · simpa [σ, τ] using hτp.trans hσp.symm
    · simp [σ, τ, auxFamilies_castSucc_exp, heq]
  rw [hpar.torusSign_eq (hc a) (hc b), cornerSign, map_one, one_mul, Fin.prod_univ_castSucc]
  simp only [Equiv.Perm.coe_one, ← Equiv.Perm.inv_def, inv_one, id_eq, σ, τ, Fin.snoc_castSucc,
    Fin.snoc_last]
  rw [Finset.prod_eq_one fun i _ => hφ ▸ lineSign_band F hε hε' hε20 hab (hc a) (hc b) i, one_mul]
  exact lineSign_last F hε hε' hr hab (hc a) (hc b) (hσp.trans hτp.symm)

end FloerTheory.SignedRectangles

end

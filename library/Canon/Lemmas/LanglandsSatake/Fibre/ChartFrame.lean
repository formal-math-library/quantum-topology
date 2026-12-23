import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Model
import Canon.Lemmas.LanglandsSatake.Fibre.PolynomialLoop
import Canon.Lemmas.LanglandsSatake.Graph.SectionCoefficients
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints

/-!
# Polynomial frames on charts of the lattice ambient

Round the point of a loop of level `N` there are a chart of the lattice ambient of level `N` and
matrices of polynomials in `t`, with coefficients regular on the chart, that at each point of a
loop of level `N` are `t ^ N` times the matrices of a polynomial loop with the same class.  So
their lattices are the universal one there, and their graphs make sense with any root in place
of `t`.

## Main results

* `LanglandsSatake.frameWindow_eq_window`: the lattice of a frame is the window.
* `LanglandsSatake.exists_chartFrame`: the chart.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ}

/-- A product with a vector of polynomials, scaled. -/
theorem scaledFrame_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) (Polynomial k))
    (v : Fin n → Polynomial k) :
    (fun c => scaledSeries (-(N : ℤ)) ((B *ᵥ v) c)) =
      scaledFrame N B *ᵥ fun c => scaledSeries (0 : ℤ) (v c) := by
  funext c
  simp only [Matrix.mulVec, dotProduct, scaledFrame, Matrix.map_apply, map_sum, ← scaledSeries_mul,
    add_zero]

/-- **The lattice of the frame of a loop is its window.** -/
theorem frameWindow_eq_window {y : LoopGroup k H k} (hy : ρ.IsBounded N y) (j : Fin ρ.count)
    {B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (Polynomial k)}
    (hB : scaledFrame N B = ρ.matrix y j) :
    frameWindow (((Polynomial.X : Polynomial k) ^ N) ^ 2) (2 * N) B =
      (ρ.window N y j).map (LinearMap.funLeft k k ULift.up) := by
  classical
  have hK : ((Polynomial.X : Polynomial k) ^ N) ^ 2 = Polynomial.X ^ (2 * N) := by
    rw [← pow_mul, mul_comm]
  have key : ∀ v, windowRemainder (((Polynomial.X : Polynomial k) ^ N) ^ 2) (ρ.size j) (2 * N)
      (B *ᵥ v) = LinearMap.funLeft k k ULift.up (windowClass ρ N j
        (ρ.matrix y j *ᵥ fun c => scaledSeries (0 : ℤ) (v c))) := fun v => by
    rw [hK, windowRemainder_pow_X, scaledFrame_mulVec, hB]
    rfl
  have hmem : ∀ v : Fin (ρ.size j) → Polynomial k, (fun c => scaledSeries (0 : ℤ) (v c)) ∈
      bound (0 : ℤ) := fun v c => scaledSeries_mem_degreeGE _ _
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨_, (windowClass_mem_window_iff ρ j hy (LaurentSeries.mulVec_mem_bound
      ((matrix_mem_degreeGE ρ hy j).1) (by omega) (hmem v))).2 ?_, (key v).symm⟩
    rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).2, Matrix.one_mulVec]
    exact hmem v
  · rintro _ ⟨w, hw, rfl⟩
    let v := windowVec N fun q => w ⟨q⟩
    have hvw : windowClass ρ N j v = w := funext fun p =>
      congrFun (truncate_windowVec fun q => w ⟨q⟩) p.down
    let u := ρ.matrix y⁻¹ j *ᵥ v
    have hu : u ∈ bound (0 : ℤ) :=
      (windowClass_mem_window_iff ρ j hy (windowVec_mem_bound _)).1 (by rwa [hvw])
    -- cut at the degree `2 N`
    let P : Fin (ρ.size j) → Polynomial k := fun c =>
      ∑ i ∈ Finset.range (2 * N), Polynomial.monomial i ((u c).coeff i)
    refine ⟨P, ?_⟩
    rw [LinearMap.comp_apply, polyMulVec_apply, key]
    congr 1
    rw [← hvw, ← sub_eq_zero, ← map_sub]
    refine windowClass_eq_zero ρ N j ?_
    have hd : (fun c => scaledSeries (0 : ℤ) (P c)) - u ∈ bound ((2 * N : ℕ) : ℤ) := fun c m hm => by
      rw [Pi.sub_apply, HahnSeries.coeff_sub, scaledSeries_coeff]
      rcases lt_or_ge m 0 with h0 | h0
      · rw [if_neg (by omega), hu c m h0, sub_self]
      · rw [if_pos h0, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
        rw [if_pos (by omega), show ((m - 0).toNat : ℤ) = m by omega, sub_self]
    have := LaurentSeries.mulVec_mem_bound (q := (N : ℤ)) ((matrix_mem_degreeGE ρ hy j).1)
      (by omega) hd
    rwa [Matrix.mulVec_sub, show ρ.matrix y j *ᵥ u = v by
      rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).1, Matrix.one_mulVec]] at this

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG P in
/-- **Polynomial frames on a chart**: round the point of a loop of level `N` a chart, columns and
frames, with polynomial matrices of regular coefficients that at the points of loops of level `N`
are the frames of polynomial loops with the same class. -/
theorem exists_chartFrame {z : LoopGroup k H k} (hz : ρ.IsBounded N z) :
    ∃ (d : ρ.AmbientDim N) (J : ∀ j, Fin (d j) → ρ.Slots j N)
      (hJ : ∀ j, Function.Injective (J j))
      (G : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)
      (B : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (Polynomial (ChartRing ρ J))),
      ρ.loopClosedPoint N z = ρ.frameChart N k hJ G (MvPolynomial.pointToPoint (0 : Grassmannian.ProductVariables J → k)) ∧
      ∀ (x : Grassmannian.ProductVariables J → k) (γ : LoopGroup k H k), ρ.IsBounded N γ →
        ρ.loopClosedPoint N γ = ρ.frameChart N k hJ G (MvPolynomial.pointToPoint x) →
        ∃ y ∈ polynomialLoops k H, ρ.IsBounded N y ∧
          (∃ η : ArcGroup k H k, γ = y * ArcGroup.toLoopGroup k H k η) ∧
          ∀ j, scaledFrame N ((B j).map (Polynomial.map (MvPolynomial.eval x))) = ρ.matrix y j ∧
            frameWindow (((Polynomial.X : Polynomial k) ^ N) ^ 2) (2 * N)
                ((B j).map (Polynomial.map (MvPolynomial.eval x))) =
              Submodule.span k (Set.range ((ρ.pointMatrix J x j *
                (G j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).submatrix id ULift.up).row) := by
  classical
  obtain ⟨-, -, -, -, -, n, -, -, μ, -, -, -, -, -, -, -, -, -, -, -, hμ⟩ := P.exists_latticeModel hG
  obtain ⟨g, hg, η₀, rfl⟩ := exists_polynomialLoop_mul_arc hG P z
  have hgN : ρ.IsBounded N g := by
    have := hz.arc_mul_mul_arc 1 η₀⁻¹
    rwa [map_one, _root_.one_mul, map_inv, mul_inv_cancel_right] at this
  have hwin : ∀ j, ρ.window N (g * ArcGroup.toLoopGroup k H k η₀) j = ρ.window N g j := fun j =>
    ρ.window_mul_arc N j ((ρ.isBounded_iff N).1 hgN j).1 η₀
  choose J hJ G hW hB using fun j =>
    exists_adaptedFrame (isCompl_window_oppositeClasses ρ (g := g) (b := N) j hgN le_rfl)
  let d : ρ.AmbientDim N := fun j => ⟨_, ρ.finrank_window_lt N g j⟩
  let J' : ∀ j, Fin (d j) → ρ.Slots j N := J
  have hJ' : ∀ j, Function.Injective (J' j) := hJ
  choose e he using fun (j : Fin ρ.count) (a c : Fin (ρ.size j)) =>
    matrix_mem_laurentPolynomials ρ hg j a c
  -- a bound for the degrees
  let M : ℕ := Finset.univ.sup fun j => Finset.univ.sup fun a => Finset.univ.sup fun c =>
    (e j a c).toNat
  have hM : ∀ j a c (i : ℤ), (M : ℤ) < i → (ρ.matrix g j a c).coeff i = 0 := fun j a c i hi => by
    refine he j a c i ?_
    have h1 : (e j a c).toNat ≤ M := le_trans
      (Finset.le_sup (f := fun c => (e j a c).toNat) (Finset.mem_univ c))
      (le_trans (Finset.le_sup
        (f := fun a => Finset.univ.sup fun c => (e j a c).toNat) (Finset.mem_univ a))
      (Finset.le_sup (f := fun j => Finset.univ.sup fun a => Finset.univ.sup fun c =>
        (e j a c).toNat) (Finset.mem_univ j)))
    omega
  let B : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (Polynomial (ChartRing ρ J')) := fun j =>
    Matrix.of fun a c => ∑ i ∈ Finset.range (N + M + 1),
      Polynomial.monomial i (columnCoefficient ρ J' G j hgN le_rfl a c ((i : ℤ) - N))
  refine ⟨d, J', hJ', G, B, ?_, fun x γ hγ hx => ?_⟩
  · rw [ρ.loopClosedPoint_eq_frameChart_iff hJ']
    intro j
    rw [hwin, hW]
    refine congrArg (fun M : Matrix (Fin (d j)) (ρ.Slots j N) k =>
      Submodule.span k (Set.range M.row)) ?_
    ext i q
    have hpm : ∀ p, ρ.pointMatrix J' 0 j i p = if J' j i = p then 1 else 0 := fun p => by
      simp only [MatrixRealisation.pointMatrix, Grassmannian.productNormal,
        Grassmannian.normalMatrix, Matrix.map_apply, Matrix.of_apply]
      by_cases hp : p ∈ Set.range (J' j)
      · rw [dif_pos hp]
        split_ifs <;> simp
      · rw [dif_neg hp, if_neg fun h => hp ⟨i, h⟩]
        simp
    simp [Matrix.mul_apply, hpm, J']
  rw [ρ.loopClosedPoint_eq_frameChart_iff hJ'] at hx
  obtain ⟨y, ⟨η, hη⟩, hyN, hpol, hwy, hcoef, -⟩ :=
    exists_loop_sectionRow ρ J' G hgN le_rfl hμ hJ' hB x hγ hx
  have hpoly : polarSubalgebra k ≤ laurentPolynomials k := fun r hr => ⟨0, hr⟩
  have hygp : g⁻¹ * y ∈ polynomialLoops k H := mem_polynomialLoops_of_matrix ρ
    (fun j a c => hpoly (hpol j a c).1) fun j a c => hpoly (hpol j a c).2
  have hy : y ∈ polynomialLoops k H := mul_inv_cancel_left g y ▸ mul_mem hg hygp
  refine ⟨y, hy, hyN, ⟨η⁻¹, by rw [map_inv, hη]; group⟩, fun j => ?_⟩
  have hBx : scaledFrame N ((B j).map (Polynomial.map (MvPolynomial.eval x))) = ρ.matrix y j := by
    refine Matrix.ext fun a c => HahnSeries.ext (funext fun i => ?_)
    simp only [scaledFrame, Matrix.map_apply, B, Matrix.of_apply, Polynomial.map_sum,
      Polynomial.map_monomial, scaledSeries_coeff, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, hcoef]
    split_ifs with h1 h2
    · rw [show ((i - -(N : ℤ)).toNat : ℤ) - N = i by omega]
    · -- beyond the bound
      rw [← mul_inv_cancel_left g y, ρ.matrix_mul, Matrix.mul_apply, HahnSeries.coeff_sum]
      refine (Finset.sum_eq_zero fun p _ => ?_).symm
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      obtain ⟨-, -, hq⟩ := Finset.mem_antidiagonal.1 hq
      rcases lt_or_ge (M : ℤ) q.1 with h | h
      · rw [hM j a p _ h, zero_mul]
      · rw [(hpol j p c).1 q.2 (by omega), mul_zero]
    · exact (((ρ.isBounded_iff N).1 hyN j).1 a c i (by omega)).symm
  refine ⟨hBx, (frameWindow_eq_window ρ hyN j hBx).trans ?_⟩
  rw [hwy, hx, Submodule.map_span, ← Set.range_comp]
  rfl

end LanglandsSatake

end

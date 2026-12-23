import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SemiInfiniteClauses
import Canon.Lemmas.LanglandsSatake.GLTwoMinuscule
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts

/-!
# The orbit of `(0, 1)` for `GL₂` at level one

At level one the semi-infinite orbit `S_(0,1)` of `GL₂` and its closure in the affine Grassmannian
have one point, that of `t^(0,1)`.

## Main results

* `LanglandsSatake.glTwo_class_eq_of_mem_closure`: the class of a loop of level one.
* `LanglandsSatake.glTwo_loopClosedPoint_eq`: its point in the ambient variety.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfPoint LanglandsStatement
open HopfAlgebra.GLTwoBorelTorus
open GLTwoSchubert (standard unipotent loopMatrix loopPoint_matrix)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The matrix of `t^m`. -/
theorem glTwo_loopMatrix_loopPoint (m : ℤ × ℤ →+ ℤ) :
    (loopMatrix k k ((glTwo k).loopPoint m)).val =
      !![HahnSeries.single (m (1, 0)) 1, 0; 0, HahnSeries.single (m (0, 1)) 1] := by
  ext i j : 2
  rw [GLTwo.matrixEquiv_apply, loopPoint_matrix]
  fin_cases i <;> fin_cases j <;> simp [e]

/-- A loop `n t^m` of level one, with `n` in the unipotent radical, has `m (0, 1) ≤ 1`, and the
class of `t^m` if `m` is `(0, 1)`. -/
theorem glTwo_class_eq_of_isBounded {n : LoopGroup k (G k) k}
    (hn : ∀ a ∈ (glTwo k).radical, n.val.ofConv a = 0) {m : ℤ × ℤ →+ ℤ}
    (h : (standard k).IsBounded 1 (n * (glTwo k).loopPoint m)) :
    m (0, 1) ≤ 1 ∧ (m = AddMonoidHom.snd ℤ ℤ →
      loopQuotientPoint k (G k) (CommAlgCat.of k k) (n * (glTwo k).loopPoint m) =
        (glTwo k).grassmannianPoint m) := by
  obtain ⟨h10, h00, h11⟩ := (GLTwo.forall_mem_map_span_unipotent_iff 1 0 n.val.ofConv).1 hn
  obtain ⟨x, hx⟩ : ∃ x, n.val.ofConv (1 ⊗ₜ GLTwo.x 0 1) = x := ⟨_, rfl⟩
  have hM : loopMatrix k k n = unipotent x := Units.ext <| Matrix.ext fun i j => by
    rw [GLTwo.matrixEquiv_apply]
    fin_cases i <;> fin_cases j <;> simp [unipotent, h10, h00, h11, hx]
  have hinv : (loopMatrix k k (n * (glTwo k).loopPoint m)⁻¹).val =
      !![HahnSeries.single (-m (1, 0)) 1, -(HahnSeries.single (-m (1, 0)) 1 * x);
        0, HahnSeries.single (-m (0, 1)) 1] := by
    rw [mul_inv_rev, map_mul, glTwo_loopPoint_neg, map_inv, hM, Units.val_mul,
      glTwo_loopMatrix_loopPoint, show ((unipotent x)⁻¹).val = !![1, -x; 0, 1] from rfl,
      Matrix.mul_fin_two]
    simp
  have hb : ∀ (a b : Fin 2), ∀ i < (-1 : ℤ),
      ((loopMatrix k k (n * (glTwo k).loopPoint m)⁻¹).val a b).coeff i = 0 := fun a b i hi =>
    (((standard k).isBounded_iff (N := 1)).1 h 0).2 a b i (by simpa using hi)
  rw [hinv] at hb
  refine ⟨not_lt.1 fun hlt => ?_, ?_⟩
  · have := hb 1 1 (-m (0, 1)) (by omega)
    simp at this
  · rintro rfl
    have hx1 : ∀ i < (-1 : ℤ), x.coeff i = 0 := fun i hi => by simpa using hb 0 1 i hi
    obtain ⟨y, hy⟩ := LaurentSeries.mem_degreeGE_zero_iff.1
      (show x * HahnSeries.single (1 : ℤ) 1 ∈ LaurentSeries.degreeGE 0 from fun m hm => by
        have := hx1 (m - 1) (by omega)
        rw [← sub_add_cancel m 1, HahnSeries.coeff_mul_single_add, this, zero_mul])
    let φ := GLTwo.ofMatrix (k := k) (K := k) (R := PowerSeries k) (unipotent y)
    refine (loopQuotientPoint_ground_eq_iff.2 ⟨ofAlgHom φ, ?_⟩).symm
    refine (loopMatrix k k).injective (Units.ext (Matrix.ext fun i j => ?_))
    refine (congrArg (HahnSeries.ofPowerSeries ℤ k) ((HopfPoint.ofAlgHom_apply φ _).trans
      (GLTwo.ofMatrix_one_tmul_x (unipotent y) i j))).trans ?_
    rw [glTwo_loopPoint_neg, map_mul, map_mul, hM, Units.val_mul, Units.val_mul,
      glTwo_loopMatrix_loopPoint, glTwo_loopMatrix_loopPoint,
      show (unipotent x).val = !![1, x; 0, 1] from rfl, Matrix.mul_fin_two, Matrix.mul_fin_two]
    fin_cases i <;> fin_cases j <;> simp [unipotent, HahnSeries.single_mul_single]
    exact hy

variable [CharZero k]

/-- At level one a loop with class in the closure of `S_(0,1)` has the class of `t^(0,1)`. -/
theorem glTwo_class_eq_of_mem_closure {g : LoopGroup k (G k) k} (hg : (standard k).IsBounded 1 g)
    (h : loopQuotientPoint k (G k) (CommAlgCat.of k k) g ∈
      closure ((glTwo k).semiInfiniteOrbit (AddMonoidHom.snd ℤ ℤ))) :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) g =
      (glTwo k).grassmannianPoint (AddMonoidHom.snd ℤ ℤ) := by
  have hG := isReductive_glTwo k
  have := hG.1
  have := hG.2
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, hbrd, hpos, hgen,
    hμ⟩ := (glTwo k).exists_latticeModel hG
  rw [HopfAlgebra.BorelTorus.closure_semiInfiniteOrbit hev htor hlpos hrad hsurj hbrd hpos V hgen
    hμ] at h
  obtain ⟨m, hm, n, hn, heq⟩ := Set.mem_iUnion₂.1 h
  dsimp only at heq
  obtain ⟨a, ha⟩ := loopQuotientPoint_ground_eq_iff.1 heq.symm
  have hb := hg.arc_mul_mul_arc 1 a
  rw [map_one, one_mul, ha, mul_inv_cancel_left] at hb
  obtain ⟨h1, h2⟩ := glTwo_class_eq_of_isBounded k hn hb
  have h3 := glTwo_sum_positiveCoroots k hm
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_snd] at h3
  obtain rfl : m = AddMonoidHom.snd ℤ ℤ := AddMonoidHom.ext fun p => by
    have hp : p = p.1 • ((1, 0) : ℤ × ℤ) + p.2 • (0, 1) := by ext <;> simp
    rw [hp, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      show m (1, 0) = 0 by omega, show m (0, 1) = 1 by omega]
    simp
  exact heq.symm.trans (h2 rfl)

/-- At level one a loop with class in the closure of `S_(0,1)` gives the point of `t^(0,1)`. -/
theorem glTwo_loopClosedPoint_eq {g : LoopGroup k (G k) k} (hg : (standard k).IsBounded 1 g)
    (h : loopQuotientPoint k (G k) (CommAlgCat.of k k) g ∈
      closure ((glTwo k).semiInfiniteOrbit (AddMonoidHom.snd ℤ ℤ))) :
    (standard k).loopClosedPoint 1 g =
      (standard k).loopClosedPoint 1 ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ)) := by
  obtain ⟨a, ha⟩ := loopQuotientPoint_ground_eq_iff.1 (glTwo_class_eq_of_mem_closure k hg h)
  rw [(standard k).loopClosedPoint_eq_iff_window_eq]
  intro j
  rw [← (standard k).window_mul_arc 1 j (((standard k).isBounded_iff 1).1 hg j).1 a, ha,
    mul_inv_cancel_left]

end LanglandsSatake

end

import Canon.LanglandsStatement.Satake.AmbientMaps
import Canon.LanglandsStatement.Satake.LoopPoint
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ArcDensity
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.PolarMinors

/-!
# Windows of loops times arcs

An arc has jets of every order, and the matrix of its jet of order `2N` carries the window of a
loop without terms below degree `-N` to the window of the arc times the loop. An arc on the right
does not change the window, and arcs on either side keep a level.

## Main definitions

* `AlgebraicGeometry.ArcGroup.jetPoint`: the jet of an arc.

## Main results

* `MatrixRealisation.window_arc_mul`, `MatrixRealisation.window_mul_arc`.
* `MatrixRealisation.IsBounded.arc_mul_mul_arc`.
-/

universe u

noncomputable section

open AlgebraicGeometry

namespace AlgebraicGeometry.ArcGroup

variable {k H C : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing C] [Algebra k C]

/-- The jet of order `m` of an arc, a point of the scheme of jets. -/
def jetPoint (h : ArcGroup k H C) (m : ℕ) : JetAlgebra k H m →ₐ[k] C :=
  (ArcCoordinateRing.exists_mapAlgHom_universalArc h.val.ofConv).choose.comp
    (ArcCoordinateRing.ofJet k H m)

theorem jetPoint_coordinate (h : ArcGroup k H C) {m n : ℕ} (hn : n < m) (a : H) :
    jetPoint h m (JetAlgebra.coordinate a n) = PowerSeries.coeff n (h.val.ofConv a) := by
  conv_rhs => rw [← (ArcCoordinateRing.exists_mapAlgHom_universalArc h.val.ofConv).choose_spec]
  rw [jetPoint, AlgHom.comp_apply, ArcCoordinateRing.ofJet_coordinate a hn, AlgHom.comp_apply,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, ArcCoordinateRing.coeff_universalArc]
  rfl

end AlgebraicGeometry.ArcGroup

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {K : Type u} [Field K] [Algebra k K] (N : ℕ) (j : Fin ρ.count)

/-- A loop has no terms of degree below `-N` in a representation. -/
def HasNoPolesBelow (x : LoopGroup k H K) : Prop :=
  ∀ a b, ∀ e < -(N : ℤ), (ρ.matrix x j a b).coeff e = 0

theorem isBounded_iff {x : LoopGroup k H K} :
    ρ.IsBounded N x ↔ ∀ j, ρ.HasNoPolesBelow N j x ∧ ρ.HasNoPolesBelow N j x⁻¹ := by
  have hinv : ∀ j a b, ρ.matrix x⁻¹ j a b =
      x.val.ofConv (HopfAlgebra.antipode k (ρ.coeff j a b)) := fun j a b =>
    by
      have e : x = HopfAlgebra.pointsMap k H x.val.ofConv (HopfAlgebra.universalPoint k H) :=
        Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
      conv_lhs => rw [e, ← map_inv]
      rfl
  exact ⟨fun h j => ⟨fun a b e he => (h j a b e he).1,
      fun a b e he => (congrArg (HahnSeries.coeff · e) (hinv j a b)).trans (h j a b e he).2⟩,
    fun h j a b e he => ⟨(h j).1 a b e he,
      (congrArg (HahnSeries.coeff · e) (hinv j a b)).symm.trans ((h j).2 a b e he)⟩⟩

theorem matrix_arc (h : ArcGroup k H K) (a b : Fin (ρ.size j)) :
    ρ.matrix (ArcGroup.toLoopGroup k H K h) j a b =
      LaurentSeries.ofPowerSeriesAlgHom k K (h.val.ofConv (ρ.coeff j a b)) :=
  rfl

theorem matrix_mul (x y : LoopGroup k H K) :
    ρ.matrix (x * y) j = ρ.matrix x j * ρ.matrix y j :=
  HopfAlgebra.map_comatrix_convMul (ρ.isComatrix j) x.val y.val

variable {ρ N j} in
theorem HasNoPolesBelow.arc_mul {x : LoopGroup k H K} (hx : ρ.HasNoPolesBelow N j x)
    (h : ArcGroup k H K) :
    ρ.HasNoPolesBelow N j (ArcGroup.toLoopGroup k H K h * x) := fun a b e he => by
  rw [matrix_mul, Matrix.mul_apply, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [matrix_arc]
  exact LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _ (hx c b) he

variable {ρ N j} in
theorem HasNoPolesBelow.mul_arc {x : LoopGroup k H K} (hx : ρ.HasNoPolesBelow N j x)
    (h : ArcGroup k H K) :
    ρ.HasNoPolesBelow N j (x * ArcGroup.toLoopGroup k H K h) := fun a b e he => by
  rw [matrix_mul, Matrix.mul_apply, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [matrix_arc, mul_comm]
  exact LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _ (hx a c) he

variable {ρ N} in
/-- Arcs on either side keep a level. -/
theorem IsBounded.arc_mul_mul_arc {x : LoopGroup k H K} (hx : ρ.IsBounded N x)
    (h h' : ArcGroup k H K) :
    ρ.IsBounded N (ArcGroup.toLoopGroup k H K h * x * ArcGroup.toLoopGroup k H K h') := by
  rw [isBounded_iff] at hx ⊢
  refine fun j => ⟨((hx j).1.arc_mul h).mul_arc h', ?_⟩
  rw [mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv, ← mul_assoc]
  exact ((hx j).2.arc_mul _).mul_arc _

/-- The matrix of the jet of an arc carries the window of a loop to that of the product. -/
theorem window_arc_mul {x : LoopGroup k H K} (hx : ρ.HasNoPolesBelow N j x)
    (h : ArcGroup k H K) :
    ρ.window N (ArcGroup.toLoopGroup k H K h * x) j = (ρ.window N x j).map
      ((ρ.jetMatrix j N).map (ArcGroup.jetPoint h (2 * N))).vecMulLinear := by
  rw [window, window, Submodule.map_span, ← Set.range_comp]
  refine congrArg (fun f => Submodule.span K (Set.range f)) (funext fun bi => funext fun q => ?_)
  obtain ⟨⟨a, s⟩⟩ := q
  simp only [Function.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
  rw [matrix_mul, Matrix.mul_apply, HahnSeries.coeff_sum, ← Equiv.ulift.symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [matrix_arc, LaurentSeries.coeff_ofPowerSeries_mul_eq_sum _ (hx c bi.1)
    (M := s.1 + 1) (by push_cast; omega)]
  simp only [Equiv.ulift_symm_apply, Matrix.map_apply, jetMatrix, Matrix.of_apply,
    apply_ite (ArcGroup.jetPoint h (2 * N)), map_zero, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun n hn => (⟨s.1 - n, by omega⟩ : Fin (2 * N))) (fun s' _ => s.1 - s'.1)
    (fun n hn => ?_) (fun s' hs' => ?_) (fun n hn => ?_) (fun s' hs' => ?_) fun n hn => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.sub_le _ _⟩
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le _ _))
  · simp only [Finset.mem_range] at hn ⊢; omega
  · simp only [Finset.mem_filter, Fin.le_def] at hs'
    exact Fin.ext (by simp only; omega)
  · simp only [Finset.mem_range] at hn
    have hs : s.1 - (s.1 - n) = n := by omega
    rw [hs, ArcGroup.jetPoint_coordinate h (by omega), mul_comm]
    congr 2
    push_cast [Nat.cast_sub (Nat.le_of_lt_succ hn)]
    ring

/-- An arc on the right does not enlarge the window. -/
theorem window_mul_arc_le {x : LoopGroup k H K} (hx : ρ.HasNoPolesBelow N j x)
    (h : ArcGroup k H K) :
    ρ.window N (x * ArcGroup.toLoopGroup k H K h) j ≤ ρ.window N x j := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨b, i⟩, rfl⟩
  have key : (fun p : ρ.Slots j N => (ρ.matrix (x * ArcGroup.toLoopGroup k H K h) j
        p.down.1 b).coeff ((p.down.2.1 : ℤ) - N - i)) =
      ∑ c, ∑ n ∈ Finset.range (2 * N), PowerSeries.coeff n (h.val.ofConv (ρ.coeff j c b)) •
        fun p : ρ.Slots j N => (ρ.matrix x j p.down.1 c).coeff
          ((p.down.2.1 : ℤ) - N - ((i + n : ℕ) : ℤ)) := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [matrix_mul, Matrix.mul_apply, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [matrix_arc, mul_comm, LaurentSeries.coeff_ofPowerSeries_mul_eq_sum _ (hx _ c)
      (M := 2 * N) (by have := p.down.2.2; push_cast; omega)]
    exact Finset.sum_congr rfl fun n _ => by rw [Nat.cast_add, sub_add_eq_sub_sub]
  rw [SetLike.mem_coe]
  dsimp only
  rw [key]
  exact Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun n _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, i + n), rfl⟩)

/-- An arc on the right does not change the window. -/
theorem window_mul_arc {x : LoopGroup k H K} (hx : ρ.HasNoPolesBelow N j x)
    (h : ArcGroup k H K) :
    ρ.window N (x * ArcGroup.toLoopGroup k H K h) j = ρ.window N x j := by
  refine le_antisymm (ρ.window_mul_arc_le N j hx h) ?_
  have := ρ.window_mul_arc_le N j (hx.mul_arc h) h⁻¹
  rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at this

end LanglandsStatement.MatrixRealisation

end

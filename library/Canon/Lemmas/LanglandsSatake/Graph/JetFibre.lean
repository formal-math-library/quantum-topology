import Canon.Lemmas.LanglandsSatake.Graph.LoopClasses

/-!
# The fibres of the graphs over the lattices are jets

The loops of level `N` whose lattice is that of `g` are the `g η` with `η` an arc, and `g η`,
`g η'` have the same graphs on the windows of radius `M` exactly when `η` and `η'` have the same
jet of order `2 M`: the fibre over the lattice of `g` is the group of these jets.

## Main results

* `LanglandsSatake.jetPoint_eq_iff_congr`: equal jets are congruent arcs.
* `LanglandsSatake.forall_graphWindow_mul_arc_eq_iff`: equal graphs on a fibre are equal jets.
* `LanglandsSatake.forall_window_eq_iff_exists_arc`: the fibres.
-/

noncomputable section

open LaurentSeries
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open LanglandsStatement

universe u

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {K : Type u} [Field K] [Algebra k K]

/-- Two arcs have the same jet of order `m` exactly when their values agree below degree `m`. -/
theorem jetPoint_eq_iff (η η' : ArcGroup k H K) (m : ℕ) :
    ArcGroup.jetPoint η m = ArcGroup.jetPoint η' m ↔
      ∀ (f : H) (n : ℕ), n < m →
        PowerSeries.coeff n (η.val.ofConv f) = PowerSeries.coeff n (η'.val.ofConv f) := by
  constructor
  · intro h f n hn
    rw [← ArcGroup.jetPoint_coordinate η hn, ← ArcGroup.jetPoint_coordinate η' hn, h]
  · intro h
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun x => ?_)
    have hx : Ideal.Quotient.mkₐ k (Ideal.span (AlgebraicGeometry.jetRelations k H m))
        (MvPolynomial.X x) = JetAlgebra.coordinate x.1 x.2.1 := by
      rw [JetAlgebra.coordinate, AlgebraicGeometry.jetSymbol, dif_pos x.2.2]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hx, ArcGroup.jetPoint_coordinate η x.2.2,
      ArcGroup.jetPoint_coordinate η' x.2.2]
    exact h x.1 _ x.2.2

/-- Two arcs have the same jet of order `m` exactly when they differ on the right by an arc
congruent to the unit modulo `t ^ m`. -/
theorem jetPoint_eq_iff_congr (η η' : ArcGroup k H K) (m : ℕ) :
    ArcGroup.jetPoint η m = ArcGroup.jetPoint η' m ↔
      ∀ f, (ArcGroup.toLoopGroup k H K (η⁻¹ * η')).val.ofConv f -
        algebraMap k (LaurentSeries K) (Coalgebra.counit f) ∈ degreeGE (m : ℤ) := by
  let I : Ideal (PowerSeries K) := Ideal.span {(PowerSeries.X : PowerSeries K) ^ m}
  let π : PowerSeries K →ₐ[k] PowerSeries K ⧸ I := Ideal.Quotient.mkₐ k I
  have hI : ∀ r : PowerSeries K, r ∈ I ↔ ∀ n < m, PowerSeries.coeff n r = 0 := fun r => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  have hdeg : ∀ r : PowerSeries K, ofPowerSeriesAlgHom k K r ∈ degreeGE (m : ℤ) ↔ r ∈ I := by
    intro r
    rw [hI]
    constructor
    · intro h n hn
      have := h n (by exact_mod_cast hn)
      change (HahnSeries.ofPowerSeries ℤ K r).coeff (n : ℤ) = 0 at this
      simpa using this
    · intro h n hn
      change (HahnSeries.ofPowerSeries ℤ K r).coeff n = 0
      rw [PowerSeries.coeff_coe]
      split_ifs with hneg
      · rfl
      · exact h _ (by omega)
  have h1 : (∀ f, (ArcGroup.toLoopGroup k H K (η⁻¹ * η')).val.ofConv f -
      algebraMap k (LaurentSeries K) (Coalgebra.counit f) ∈ degreeGE (m : ℤ)) ↔
        HopfAlgebra.pointsMap k H π (η⁻¹ * η') = 1 := by
    have he : ∀ f, (ArcGroup.toLoopGroup k H K (η⁻¹ * η')).val.ofConv f -
        algebraMap k (LaurentSeries K) (Coalgebra.counit f) =
          ofPowerSeriesAlgHom k K ((η⁻¹ * η').val.ofConv f -
            algebraMap k (PowerSeries K) (Coalgebra.counit f)) := fun f => by
      rw [map_sub, AlgHom.commutes]
      rfl
    simp only [he, hdeg]
    refine ⟨fun h => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun f => ?_)), fun h f => ?_⟩
    · exact Ideal.Quotient.eq.2 (h f)
    · exact Ideal.Quotient.eq.1 (congrArg (fun x : HopfAlgebra.Points k H _ => x.val.ofConv f) h)
  rw [h1, map_mul, map_inv, inv_mul_eq_one, jetPoint_eq_iff]
  constructor
  · exact fun h => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun f =>
      Ideal.Quotient.eq.2 ((hI _).2 fun n hn => (map_sub _ _ _).trans (sub_eq_zero.2 (h f n hn)))))
  · intro h f n hn
    have := (hI _).1 (Ideal.Quotient.eq.1
      (congrArg (fun x : HopfAlgebra.Points k H _ => x.val.ofConv f) h)) n hn
    rwa [map_sub, sub_eq_zero] at this

/-- **On the fibre over a lattice, graphs are jets.** -/
theorem forall_graphWindow_mul_arc_eq_iff {M N : ℕ} {g : LoopGroup k H K} (hg : ρ.IsBounded N g)
    (η η' : ArcGroup k H K) :
    (∀ j, graphWindow ρ M (M + N) (g * ArcGroup.toLoopGroup k H K η) j =
        graphWindow ρ M (M + N) (g * ArcGroup.toLoopGroup k H K η') j) ↔
      ArcGroup.jetPoint η (2 * M) = ArcGroup.jetPoint η' (2 * M) := by
  have hb : ∀ η, ρ.IsBounded N (g * ArcGroup.toLoopGroup k H K η) := fun η => by
    simpa using hg.arc_mul_mul_arc 1 η
  rw [forall_graphWindow_eq_iff ρ (hb η) (hb η'), jetPoint_eq_iff_congr,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, map_mul, map_inv]

/-- **The fibre over the lattice of `g`**: the loops `g η`, `η` an arc. -/
theorem forall_window_eq_iff_exists_arc {N : ℕ} {g g' : LoopGroup k H K}
    (hg : ρ.IsBounded N g) (hg' : ρ.IsBounded N g') :
    (∀ j, ρ.window N g' j = ρ.window N g j) ↔
      ∃ η : ArcGroup k H K, g' = g * ArcGroup.toLoopGroup k H K η := by
  rw [forall_congr' fun j => eq_comm, window_eq_iff ρ hg hg']
  exact ⟨fun ⟨η, hη⟩ => ⟨η, by rw [hη, mul_inv_cancel_left]⟩,
    fun ⟨η, hη⟩ => ⟨η, by rw [hη, inv_mul_cancel_left]⟩⟩

end LanglandsSatake

end

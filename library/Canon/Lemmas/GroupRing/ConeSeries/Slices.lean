import Canon.Lemmas.GroupRing.ConeSeries.Expansion
import Mathlib.Algebra.Group.Prod

/-!
# Slices of series on `ℤ × G`

A series on `ℤ × G` which is finite below for the levels `N n + σ x` and `N n - σ x`, with
`0 < N`, has finitely many terms at each `n`: its slice at `n` is a Laurent polynomial.  Push
forward along `id × π` and translations act slice by slice.
-/

namespace GroupRing

variable {G H R : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing R]

/-- The level `(n, x) ↦ N n + σ x` on `ℤ × G`. -/
def sliceLevel (N : ℤ) (σ : G →+ ℤ) : ℤ × G →+ ℤ :=
  (AddMonoidHom.mulLeft N).coprod σ

@[simp]
theorem sliceLevel_apply (N : ℤ) (σ : G →+ ℤ) (p : ℤ × G) :
    sliceLevel N σ p = N * p.1 + σ p.2 :=
  rfl

/-- Positive combinations of the levels of slices are levels of slices. -/
theorem nsmul_sliceLevel_add (m k : ℕ) (N N' : ℤ) (σ σ' : G →+ ℤ) :
    m • sliceLevel N σ + k • sliceLevel N' σ' =
      sliceLevel (m * N + k * N') (m • σ + k • σ') := by
  refine AddMonoidHom.ext fun p => ?_
  simp
  ring

theorem sliceLevel_comp_prodMap (N : ℤ) (σ : H →+ ℤ) (π : G →+ H) :
    (sliceLevel N σ).comp ((AddMonoidHom.id ℤ).prodMap π) = sliceLevel N (σ.comp π) :=
  rfl

/-- A series finite below for two opposite levels has finite slices. -/
theorem finite_support_slice {N : ℤ} {σ : G →+ ℤ} {F : ℤ × G → R}
    (h : IsFiniteBelow (sliceLevel N σ) F) (h' : IsFiniteBelow (sliceLevel N (-σ)) F) (n : ℤ) :
    (Function.support fun x => F (n, x)).Finite := by
  have hfin := h.finite_fibre h' (π := Prod.fst) (ψ := fun k => 2 * N * k)
    (fun p => by simp; ring) n
  exact ((hfin.image Prod.snd).subset fun x hx => ⟨(n, x), ⟨hx, rfl⟩, rfl⟩)

omit [AddCommGroup G] [AddCommGroup H] in
/-- Push-forward along `id × π` acts on each slice. -/
theorem mapSeries_prodMap_id_apply {π : G → H} {F : ℤ × G → R} {n : ℤ}
    (hF : (Function.support fun x => F (n, x)).Finite) (y : H) :
    mapSeries (Prod.map id π) F (n, y) = mapSeries π (fun x => F (n, x)) y := by
  classical
  rw [mapSeries_eq_sum ({x ∈ hF.toFinset | π x = y}.map ⟨Prod.mk n, Prod.mk_right_injective n⟩)
      ?_ ?_, Finset.sum_map,
    mapSeries_eq_sum {x ∈ hF.toFinset | π x = y}
      (fun x hx hy => Finset.mem_filter.2 ⟨hF.mem_toFinset.2 hx, hy⟩)
      (fun x hx => (Finset.mem_filter.1 hx).2)]
  · rfl
  · rintro ⟨k, x⟩ hx he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Finset.mem_map.2 ⟨x, Finset.mem_filter.2 ⟨hF.mem_toFinset.2 hx, rfl⟩, rfl⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    simp [(Finset.mem_filter.1 hx).2]

/-- A translate times `g - 1` with `g` in the fibre direction acts on each slice. -/
theorem seriesAction_single_mul_sub_one_apply (c : ℤ × G) (s : R) (g : G) (F : ℤ × G → R)
    (n : ℤ) (y : G) :
    seriesAction (AddMonoidAlgebra.single c s * (AddMonoidAlgebra.single ((0 : ℤ), g) 1 - 1)) F
        (n, y) =
      seriesAction (AddMonoidAlgebra.single c.2 s * (AddMonoidAlgebra.single g 1 - 1))
        (fun x => F (n - c.1, x)) y := by
  simp only [map_mul, Module.End.mul_apply, seriesAction_single, seriesAction_single_sub_one]
  have h : ∀ z : G, (n, y) - c - ((0 : ℤ), z) = (n - c.1, y - c.2 - z) := fun z =>
    Prod.ext (by simp) rfl
  rw [h g]
  rfl

omit [AddCommGroup G] in
/-- The push-forward to `ℤ` is the total of each slice. -/
theorem mapSeries_fst_apply {F : ℤ × G → R} {n : ℤ}
    (hF : (Function.support fun x => F (n, x)).Finite) :
    mapSeries Prod.fst F n = (Finsupp.ofSupportFinite _ hF).sum fun _ r => r := by
  rw [mapSeries_eq_sum (hF.toFinset.map ⟨Prod.mk n, Prod.mk_right_injective n⟩) ?_ ?_,
    Finset.sum_map]
  · rfl
  · rintro ⟨k, x⟩ hx rfl
    exact Finset.mem_map.2 ⟨x, hF.mem_toFinset.2 hx, rfl⟩
  · intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hp
    rfl

end GroupRing

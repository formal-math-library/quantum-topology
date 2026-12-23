import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic

/-!
# Homology of a base change along one odd cell

For a cell `e` with `de = f` the base change of a module `M` to `A[e]` is the cone of `f` on `M`,
so it has no homology in a degree `n` when `M` has none in the degrees `n` and `n - 1`.

## Main results

* `LanglandsSpectral.homologyVanishes_baseChange_isOddCell`: one cell;
* `LanglandsSpectral.homologyVanishes_baseChange_koszulIncl_one`: the Koszul algebra of one cycle.
-/

universe u v

open CategoryTheory DerivedGeometry CommDGAlgCat

namespace LanglandsSpectral

open DGModule SemifreeModule IsOddCell

/-- Vanishing of homology of a semifree module, on combinations of generators. -/
theorem homologyVanishes_iff_combination {k : Type v} [CommRing k] {R : DGAlgCat.{u} k}
    (M : SemifreeModule R) (n : ℤ) :
    M.toDGModule.HomologyVanishes n ↔ ∀ z : M.basis →₀ R.carrier, z ∈ M.degSubgroup n →
      extendD R M.differential z = 0 →
        ∃ y ∈ M.degSubgroup (n + 1), extendD R M.differential y = z :=
  ⟨fun h _ hz hdz => DGModule.mem_boundaries.1 (h ⟨hz, hdz⟩),
    fun h _ hz => DGModule.mem_boundaries.2 (h _ hz.1 hz.2)⟩

/-- **Base change along an odd cell widens homology by one degree upwards.** -/
theorem homologyVanishes_baseChange_isOddCell {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k}
    {φ : R ⟶ A} {f : R.carrier} {e : A.carrier} (h : IsOddCell φ f e) {M : SemifreeModule R}
    {n : ℤ} (hn : M.toDGModule.HomologyVanishes n)
    (hn' : M.toDGModule.HomologyVanishes (n - 1)) :
    (M.baseChange φ).toDGModule.HomologyVanishes n := by
  rw [homologyVanishes_iff_combination] at hn hn' ⊢
  intro (w : M.basis →₀ A.carrier) hwm hdw
  let a := h.fstMap w
  let b := h.sndMap w
  have hw' : combine (φ := φ) (e := e) a b = w :=
    h.finsupp_ext (h.fstMap_combine a b) (h.sndMap_combine a b)
  have hd : combine (φ := φ) (e := e) (extendD R M.differential a + f • b)
      (-extendD R M.differential b) = 0 := by
    rw [← h.extendD_baseChange_combine, hw']
    exact hdw
  have hb : extendD R M.differential b = 0 := by
    have := congrArg h.sndMap hd
    rwa [h.sndMap_combine, map_zero, neg_eq_zero] at this
  have ha : extendD R M.differential a + f • b = 0 := by
    have := congrArg h.fstMap hd
    rwa [h.fstMap_combine, map_zero] at this
  have hbm : b ∈ M.degSubgroup (n - 1) := fun i => by
    have := h.snd_mem (show w i ∈ A.deg (n - M.degree i) from hwm i)
    rwa [show n - M.degree i - 1 = n - 1 - M.degree i by ring] at this
  obtain ⟨y, hy, hyb⟩ := hn' b hbm hb
  rw [sub_add_cancel] at hy
  have hc : extendD R M.differential (a + f • y) = 0 := by
    rw [map_add, extendD_zero_smul _ h.base_mem h.d_base, hyb, ha]
  obtain ⟨x, hx, hxa⟩ := hn _
    (add_mem (fun i => h.fst_mem (show w i ∈ A.deg (n - M.degree i) from hwm i))
      (smul_mem_zero h.base_mem hy)) hc
  refine ⟨combine (φ := φ) (e := e) x (-y),
    fun i => h.combine_mem M.degree hx
      (fun i => by rw [add_sub_cancel_right]; exact neg_mem (hy i)) i, ?_⟩
  refine (h.extendD_baseChange_combine x (-y)).trans ?_
  rw [map_neg, neg_neg, hxa, hyb, smul_neg, add_neg_cancel_right]
  exact hw'

/-- **Base change to the Koszul algebra of one cycle widens homology by one degree upwards.** -/
theorem homologyVanishes_baseChange_koszulIncl_one {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : CommDGAlgCat.{u} k} (f : Fin 1 → zeroCycles R) {M : SemifreeModule R.obj} {n : ℤ}
    (hn : M.toDGModule.HomologyVanishes n) (hn' : M.toDGModule.HomologyVanishes (n - 1)) :
    (M.baseChange (koszulIncl f).hom).toDGModule.HomologyVanishes n := by
  have h : (M.baseChange (koszulIncl (Fin.init f)).hom) = M := SemifreeModule.baseChange_id M
  have key := homologyVanishes_baseChange_isOddCell
    (oneCell_isOddCell (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last 0))).2.1
      (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last 0))).2.2)
    (M := M.baseChange (koszulIncl (Fin.init f)).hom) (n := n) (by rw [h]; exact hn)
    (by rw [h]; exact hn')
  rw [SemifreeModule.baseChange_baseChange] at key
  exact key

end LanglandsSpectral

import Canon.Lemmas.DerivedGeometry.ClosedSupport.OpenTestPoint

/-!
# Bounds on homology from localisations and a vanishing restriction

Let `f₁, …, f_r` be cycles of degree zero.  If above degree `b` every homology class of a module
is killed by powers of each `f_a`, and the base change to the Koszul algebra has no homology above
degree `b + r`, then the module has none above `b`.  So a sheaf with zero restriction to the
common zeros is bounded by its restrictions to the opens where one `f_a` is invertible: this is
the left exactness of the extension from an open complement.

## Main results

* `LanglandsTheory.Kashiwara.homologyVanishes_of_baseChange_oddCell`: one function.
* `LanglandsTheory.Kashiwara.homologyVanishes_of_baseChange_koszulIncl`: finitely many.
* `LanglandsTheory.Kashiwara.torsionIn_of_baseChange_openPointIncl`: the torsion comes from the
  opens, degree by degree.
-/

universe u v

open CategoryTheory DerivedGeometry CommDGAlgCat

namespace LanglandsTheory.Kashiwara

open SemifreeModule IsOddCell

section Cell

variable {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k} {φ : R ⟶ A} {f : R.carrier}
  {e : A.carrier} (h : IsOddCell φ f e) {M : SemifreeModule R} {b : ℤ}

include h in
/-- Torsion above degree `b` at a cycle gives torsion above `b + 1` in the base change along an
odd cell. -/
theorem torsionAbove_baseChange_oddCell {a : R.carrier} (ha : a ∈ R.deg 0) (hda : R.d a = 0)
    (ht : ∀ n, b < n → ∀ z ∈ M.toDGModule.cycles n, ∃ j : ℕ, a ^ j • z ∈ M.toDGModule.boundaries n)
    (n : ℤ) (hn : b + 1 < n) :
    ∀ z ∈ (M.baseChange φ).toDGModule.cycles n,
      ∃ j : ℕ, φ.toAlgHom a ^ j • z ∈ (M.baseChange φ).toDGModule.boundaries n := by
  rintro (w : M.basis →₀ A.carrier) ⟨hw, hdw : extendD A
    (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _)) w = 0⟩
  have torsion : ∀ m, b < m → ∀ z : M.basis →₀ R.carrier, z ∈ M.degSubgroup m →
      extendD R M.differential z = 0 →
      ∃ j : ℕ, ∃ y ∈ M.degSubgroup (m + 1), extendD R M.differential y = a ^ j • z :=
    fun m hm z hz hdz => (ht m hm z ⟨hz, hdz⟩).imp fun _ hj => DGModule.mem_boundaries.1 hj
  have e₁ := congrArg h.fstMap hdw
  rw [h.fstMap_extendD, map_zero] at e₁
  have e₂ := congrArg h.sndMap hdw
  rw [h.sndMap_extendD, map_zero, neg_eq_zero] at e₂
  obtain ⟨j, v, hv, hdv⟩ := torsion (n - 1) (by omega) (h.sndMap w)
    (fun i => by
      have := h.snd_mem (show w i ∈ A.deg (n - M.degree i) from hw i)
      rwa [sub_right_comm] at this) e₂
  rw [sub_add_cancel] at hv
  have hu : a ^ j • h.fstMap w + f • v ∈ M.degSubgroup n :=
    add_mem (smul_mem_zero (pow_mem_zero ha hda j).1 fun i => h.fst_mem (hw i))
      (smul_mem_zero h.base_mem hv)
  have hdu : extendD R M.differential (a ^ j • h.fstMap w + f • v) = 0 := by
    rw [map_add, extendD_zero_smul _ (pow_mem_zero ha hda j).1 (pow_mem_zero ha hda j).2,
      extendD_zero_smul _ h.base_mem h.d_base, hdv, ← mul_smul f, h.base_comm (a ^ j), mul_smul,
      ← smul_add, e₁, smul_zero]
  obtain ⟨i, p, hp, hdp⟩ := torsion n (by omega) _ hu hdu
  have hq : -(a ^ i • v) ∈ M.degSubgroup n :=
    neg_mem (smul_mem_zero (pow_mem_zero ha hda i).1 hv)
  refine ⟨i + j, DGModule.mem_boundaries.2 ⟨combine (φ := φ) (e := e) p (-(a ^ i • v)),
    fun l => h.combine_mem M.degree hp
      (fun l => by rw [add_sub_cancel_right]; exact hq l) l, ?_⟩⟩
  show extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _))
    (combine (φ := φ) (e := e) p (-(a ^ i • v))) = φ.toAlgHom a ^ (i + j) • w
  rw [h.extendD_baseChange_combine, ← map_pow]
  refine h.finsupp_ext ?_ ?_
  · rw [fstMap_combine, h.fstMap_smul, h.fst_map, hdp, smul_add, smul_neg, ← mul_smul f,
      h.base_comm (a ^ i), ← mul_smul (a ^ i), ← mul_smul (a ^ i), ← pow_add,
      add_neg_cancel_right]
  · rw [sndMap_combine, h.sndMap_smul, h.snd_map, h.fst_map, zero_smul, zero_add,
      Twist.twist_apply (pow_mem_zero ha hda (i + j)).1, Int.negOnePow_zero, Units.val_one,
      one_smul, map_neg, neg_neg, extendD_zero_smul _ (pow_mem_zero ha hda i).1
      (pow_mem_zero ha hda i).2, hdv, ← mul_smul, ← pow_add]

include h in
/-- A module torsion at `f` above degree `b` whose base change along the cell `e`, `d e = f`, has
no homology above `b + 1`, has none above `b`. -/
theorem homologyVanishes_of_baseChange_oddCell
    (ht : ∀ n, b < n → ∀ z ∈ M.toDGModule.cycles n, ∃ j : ℕ, f ^ j • z ∈ M.toDGModule.boundaries n)
    (ha : ∀ n, b + 1 < n → (M.baseChange φ).toDGModule.HomologyVanishes n) {n : ℤ} (hn : b < n) :
    M.toDGModule.HomologyVanishes n := by
  have key : ∀ y u : M.basis →₀ R.carrier, y ∈ M.degSubgroup n →
      extendD R M.differential y = 0 → u ∈ M.degSubgroup (n + 1) →
      extendD R M.differential u = f • y →
      ∃ v ∈ M.degSubgroup (n + 1), extendD R M.differential v = y := by
    intro y u hy hdy hu hdu
    have hd0 : extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _))
        (combine (φ := φ) (e := e) (-u) y) = 0 := by
      rw [h.extendD_baseChange_combine, map_neg, hdu, neg_add_cancel, hdy, neg_zero]
      exact h.finsupp_ext (by rw [fstMap_combine, map_zero]) (by rw [sndMap_combine, map_zero])
    obtain ⟨w', hw', hdw'⟩ := DGModule.mem_boundaries.1 (ha (n + 1) (by omega)
      (show combine (φ := φ) (e := e) (-u) y ∈ (M.baseChange φ).toDGModule.cycles (n + 1) from
        ⟨fun i => h.combine_mem M.degree (fun i => neg_mem (hu i))
          (fun i => by rw [add_sub_cancel_right]; exact hy i) i, hd0⟩))
    let w₀ : M.basis →₀ A.carrier := w'
    have e₁ : -extendD R M.differential (h.sndMap w₀) = y :=
      ((h.sndMap_extendD M.differential w₀).symm.trans (congrArg h.sndMap hdw')).trans
        (h.sndMap_combine _ _)
    refine ⟨-h.sndMap w₀, neg_mem fun i => ?_, (map_neg _ _).trans e₁⟩
    have := h.snd_mem (show w₀ i ∈ A.deg (n + 1 + 1 - M.degree i) from hw' i)
    rw [show n + 1 - M.degree i = n + 1 + 1 - M.degree i - 1 by ring]
    exact this
  rintro (z : M.basis →₀ R.carrier) ⟨hz : z ∈ M.degSubgroup n,
    hdz : extendD R M.differential z = 0⟩
  obtain ⟨j, hj⟩ := ht n hn z ⟨hz, hdz⟩
  obtain ⟨u, hu, hdu⟩ : ∃ u ∈ M.degSubgroup (n + 1), extendD R M.differential u = f ^ j • z :=
    DGModule.mem_boundaries.1 hj
  refine DGModule.mem_boundaries.2 (show ∃ y ∈ M.degSubgroup (n + 1),
    extendD R M.differential y = z from ?_)
  clear hj
  induction j generalizing u with
  | zero => exact ⟨u, hu, hdu.trans (by rw [pow_zero, one_smul])⟩
  | succ j ih =>
    obtain ⟨v, hv, hdv⟩ := key (f ^ j • z) u
      (smul_mem_zero (pow_mem_zero h.base_mem h.d_base j).1 hz)
      (by rw [extendD_zero_smul _ (pow_mem_zero h.base_mem h.d_base j).1
        (pow_mem_zero h.base_mem h.d_base j).2, hdz, smul_zero]) hu
      (hdu.trans (by rw [pow_succ', mul_smul]))
    exact ih v hv hdv

end Cell

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

/-- Torsion above degree `b` gives torsion above `b + r` over the Koszul algebra of `r` cycles. -/
theorem torsionAbove_baseChange_koszulIncl (c : zeroCycles R) (M : SemifreeModule R.obj) {b : ℤ}
    (ht : ∀ n, b < n → ∀ z ∈ M.toDGModule.cycles n,
      ∃ j : ℕ, c.1 ^ j • z ∈ M.toDGModule.boundaries n)
    {r : ℕ} (f : Fin r → zeroCycles R) :
    ∀ (n : ℤ), b + r < n → ∀ z ∈ (M.baseChange (koszulIncl f).hom).toDGModule.cycles n, ∃ j : ℕ,
      (zeroCyclesMap (koszulIncl f) c).1 ^ j • z ∈
        (M.baseChange (koszulIncl f).hom).toDGModule.boundaries n := by
  induction r with
  | zero =>
    intro n hn
    show ∀ z ∈ (M.baseChange (𝟙 R.obj)).toDGModule.cycles n,
      ∃ j : ℕ, c.1 ^ j • z ∈ (M.baseChange (𝟙 R.obj)).toDGModule.boundaries n
    rw [SemifreeModule.baseChange_id]
    exact ht n (by simpa using hn)
  | succ r ih =>
    intro n hn
    have h₁ := torsionAbove_baseChange_oddCell
      (oneCell_isOddCell (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
        (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2)
      (zeroCyclesMap (koszulIncl (Fin.init f)) c).2.1
      (zeroCyclesMap (koszulIncl (Fin.init f)) c).2.2
      (ih (Fin.init f)) n (by push_cast at hn; omega)
    exact (congrArg (fun N : SemifreeModule (koszulAlgebra f).obj => ∀ z ∈ N.toDGModule.cycles n,
        ∃ j : ℕ, (zeroCyclesMap (koszulIncl f) c).1 ^ j • z ∈ N.toDGModule.boundaries n)
      (SemifreeModule.baseChange_baseChange M (koszulIncl (Fin.init f)).hom
        (koszulLastCell f).incl.hom)).mp h₁

/-- **A module torsion above degree `b` at `r` functions, with no homology above `b + r` over
their Koszul algebra, has none above `b`.** -/
theorem homologyVanishes_of_baseChange_koszulIncl (M : SemifreeModule R.obj) {b : ℤ} :
    ∀ {r : ℕ} (f : Fin r → zeroCycles R),
      (∀ a, ∀ n, b < n → ∀ z ∈ M.toDGModule.cycles n,
        ∃ j : ℕ, (f a).1 ^ j • z ∈ M.toDGModule.boundaries n) →
      (∀ n, b + r < n → (M.baseChange (koszulIncl f).hom).toDGModule.HomologyVanishes n) →
      ∀ n, b < n → M.toDGModule.HomologyVanishes n
  | 0, f, _, ha, n, hn => by
    have h := ha n (by simpa using hn)
    change (M.baseChange (𝟙 R.obj)).toDGModule.HomologyVanishes n at h
    rwa [SemifreeModule.baseChange_id] at h
  | r + 1, f, ht, ha, n, hn => by
    refine homologyVanishes_of_baseChange_koszulIncl M (Fin.init f) (fun a => ht a.castSucc)
      (fun m hm => ?_) n hn
    refine homologyVanishes_of_baseChange_oddCell (b := b + r)
      (oneCell_isOddCell (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
        (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2)
      (torsionAbove_baseChange_koszulIncl _ M (ht (Fin.last r)) (Fin.init f)) (fun l hl => ?_) hm
    rw [SemifreeModule.baseChange_baseChange]
    exact ha l (by push_cast; omega)

/-- **A class of degree `n` is killed by a power of `f` when the base change to `R[t, e]`,
`d e = f t - 1`, has no homology in degree `n`.** -/
theorem torsionIn_of_baseChange_openPointIncl (f : zeroCycles R) (M : SemifreeModule R.obj)
    {n : ℤ} (h : (M.baseChange (openPointIncl f).hom).toDGModule.HomologyVanishes n) :
    ∀ z ∈ M.toDGModule.cycles n, ∃ j : ℕ, f.1 ^ j • z ∈ M.toDGModule.boundaries n := by
  rw [show M.baseChange (openPointIncl f).hom =
    (M.baseChange (lineExtension R).incl.hom).baseChange (openPointCell f).incl.hom from
      (SemifreeModule.baseChange_baseChange M _ _).symm] at h
  rintro (z : M.basis →₀ R.obj.carrier) ⟨hz : z ∈ M.degSubgroup n,
    hdz : extendD R.obj M.differential z = 0⟩
  let M₁ := M.baseChange (lineExtension R).incl.hom
  let δ₁ : M.basis → M.basis →₀ (lineExtension R).total.obj.carrier := fun i =>
    (M.differential i).mapRange (lineExtension R).incl.hom.toAlgHom (map_zero _)
  let hc := oneCell_isOddCell (openPointEquation f).2.1 (openPointEquation f).2.2
  let z₁ : M.basis →₀ (lineExtension R).total.obj.carrier :=
    z.mapRange (lineExtension R).incl.hom.toAlgHom (map_zero _)
  have hz₁ : extendD (lineExtension R).total.obj δ₁ z₁ =
      (0 : M.basis →₀ (lineExtension R).total.obj.carrier) :=
    ((SemifreeModule.extendD_mapRange _ _ z).trans (by rw [hdz])).trans Finsupp.mapRange_zero
  have e₁ : extendD (lineExtension R).total.obj δ₁ z₁ + (openPointEquation f).1 •
      (0 : M.basis →₀ (lineExtension R).total.obj.carrier) = 0 := by rw [smul_zero, add_zero, hz₁]
  have e₂ : -extendD (lineExtension R).total.obj δ₁
      (0 : M.basis →₀ (lineExtension R).total.obj.carrier) = 0 := by
    exact (congrArg Neg.neg (map_zero _)).trans neg_zero
  obtain ⟨w, hw, hdw⟩ := DGModule.mem_boundaries.1 (h
    (show combine (φ := (openPointCell f).incl.hom) (e := _) z₁ 0 ∈ _ from
      ⟨fun i => hc.combine_mem M₁.degree (fun i => (lineExtension R).incl.hom.map_mem (hz i))
          (fun i => zero_mem _) i,
        (hc.extendD_baseChange_combine (M := M₁) z₁ 0).trans (hc.finsupp_ext
          ((hc.fstMap_combine _ _).trans (e₁.trans (map_zero hc.fstMap).symm))
          ((hc.sndMap_combine _ _).trans (e₂.trans (map_zero hc.sndMap).symm)))⟩))
  let u := hc.fstMap (ι := M.basis) w
  let v := hc.sndMap (ι := M.basis) w
  have e : extendD (lineExtension R).total.obj δ₁ u +
      (openPointEquation f).1 • v = z₁ :=
    ((hc.fstMap_extendD δ₁ w).symm.trans (congrArg hc.fstMap hdw)).trans
      (hc.fstMap_combine _ _)
  have hu : ∀ j, Finsupp.mapRange.addMonoidHom (lineCoeff R j) u ∈ M.degSubgroup (n + 1) :=
    fun j i => lineCoeff_mem (hc.fst_mem (hw i))
  have key : ∀ j, ∃ y ∈ M.degSubgroup (n + 1), extendD R.obj M.differential y =
      f.1 ^ j • z + Finsupp.mapRange.addMonoidHom (lineCoeff R j) v := by
    intro j
    induction j with
    | zero =>
      exact ⟨_, hu 0, by
        rw [extendD_mapRange_lineCoeff f M.differential e 0, if_pos rfl, pow_zero, one_smul]⟩
    | succ j ih =>
      obtain ⟨y, hy, hdy⟩ := ih
      refine ⟨f.1 • y + Finsupp.mapRange.addMonoidHom (lineCoeff R (j + 1)) u,
        add_mem (smul_mem_zero f.2.1 hy) (hu (j + 1)), ?_⟩
      rw [map_add, extendD_zero_smul _ f.2.1 f.2.2, hdy,
        extendD_mapRange_lineCoeff f M.differential e (j + 1), if_neg j.succ_ne_zero,
        Nat.add_sub_cancel, smul_add, pow_succ', mul_smul]
      exact (add_assoc _ _ _).trans (congrArg _ (add_neg_cancel_left _ _))
  obtain ⟨N, hN⟩ := exists_mapRange_lineCoeff_eq_zero v
  obtain ⟨y, hy, hdy⟩ := key N
  exact ⟨N, DGModule.mem_boundaries.2 ⟨y, hy, hdy.trans (by rw [hN N le_rfl]; exact add_zero _)⟩⟩

end LanglandsTheory.Kashiwara

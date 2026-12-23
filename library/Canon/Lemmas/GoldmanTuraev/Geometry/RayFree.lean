/-
The loops crossing the rays freely generate, and maps that keep the fundamental group.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.RayLoops
import Canon.Lemmas.FundamentalGroup.FreeOfSheets

/-!
# The fundamental group of the slit plane is free

The plane without the feet is the union of the plane cut along the rays and of one thin band
around each ray, and each band meets the cut plane in its two halves.  Hence the loops crossing
the rays freely generate.  A map out of the plane without the feet is injective on the
fundamental group when some map back makes every loop at the base point homotopic to itself.

## Main results

* `GoldmanTuraev.Rays.toPi_injective`: the loops crossing the rays are free.
* `GoldmanTuraev.Rays.push_injective`: the criterion for injectivity.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace GoldmanTuraev

namespace Rays

variable {n : ℕ} (R : Rays n)

/-- The part of the vertical band above a foot between two offsets of its abscissa. -/
def band (k : Fin n) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | R.foot k 1 < p 1} ∩ {p | p 0 ∈ Ioo (R.foot k 0 + a) (R.foot k 0 + b)}

theorem isOpen_band (k : Fin n) (a b : ℝ) : IsOpen (R.band k a b) :=
  (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))

theorem aboveFoot_mem_band {k : Fin n} {a b x : ℝ} (ha : a < x) (hb : x < b) :
    R.aboveFoot k x ∈ R.band k a b := by
  simp [band, aboveFoot, ha, hb]

theorem band_subset_strip (k : Fin n) {a b : ℝ} (ha : -R.gap ≤ a) (hb : b ≤ R.gap) :
    R.band k a b ⊆ R.strip k := fun p hp =>
  ⟨hp.1, Ioo_subset_Ioo (by linarith) (by linarith) hp.2⟩

theorem isSimplyConnected_preimage_band (k : Fin n) {a b : ℝ} (hab : a < b) (ha : -R.gap ≤ a)
    (hb : b ≤ R.gap) :
    IsSimplyConnected ((Subtype.val : R.space → _) ⁻¹' R.band k a b) := by
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 ((R.band_subset_strip k ha hb).trans (R.strip_subset_space k))]
  have hc : Convex ℝ (R.band k a b) :=
    (convex_halfSpace_gt (EuclideanSpace.projₗ 1).isLinear _).inter
      ((convex_Ioo _ _).linear_preimage (EuclideanSpace.projₗ 0))
  have := hc.contractibleSpace
    ⟨_, R.aboveFoot_mem_band (k := k) (x := (a + b) / 2) (by linarith) (by linarith)⟩
  exact (inferInstance : SimplyConnectedSpace (R.band k a b))

theorem isOpen_slit : IsOpen R.slit := by
  have h : R.slit = ⋂ i, ({p : EuclideanSpace ℝ (Fin 2) | p 0 ≠ R.foot i 0} ∪
      {p | p 1 < R.foot i 1}) := by
    ext p
    simp [slit, imp_iff_not_or]
  rw [h]
  refine isOpen_iInter_of_finite fun i => IsOpen.union ?_ ?_
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const

/-- **The loops crossing the rays are free.** -/
theorem toPi_injective : Function.Injective R.toPi := by
  classical
  have hg := R.gap_pos
  let Y₀ : Set R.space := Subtype.val ⁻¹' R.slit
  let O : Fin n → Set R.space := fun k => Subtype.val ⁻¹' R.band k (-(R.gap / 2)) (R.gap / 2)
  let Sm : Fin n → Set R.space := fun k => Subtype.val ⁻¹' R.band k (-(R.gap / 2)) 0
  let Sp : Fin n → Set R.space := fun k => Subtype.val ⁻¹' R.band k 0 (R.gap / 2)
  have hcov : Y₀ ∪ ⋃ k, O k = univ := eq_univ_of_forall fun p => by
    by_cases hp : p.1 ∈ R.slit
    · exact Or.inl hp
    obtain ⟨k, hk0, hk1⟩ : ∃ k, p.1 0 = R.foot k 0 ∧ R.foot k 1 ≤ p.1 1 := by
      simpa [slit] using hp
    have hne : R.foot k 1 ≠ p.1 1 := fun h => p.2 ⟨k, by
      ext i
      fin_cases i
      exacts [hk0.symm, h]⟩
    exact Or.inr (mem_iUnion.2 ⟨k, hk1.lt_of_ne hne, by rw [hk0]; linarith, by rw [hk0]; linarith⟩)
  have hY₀sc : IsSimplyConnected Y₀ := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 R.slit_subset_space]
    exact (inferInstance : SimplyConnectedSpace R.slit)
  have hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij => disjoint_left.2 fun p hi hj =>
    hij (R.eq_of_abs_sub_lt_gap (abs_sub_lt_iff.2
      ⟨by linarith [hi.2.1, hi.2.2, hj.2.1, hj.2.2],
        by linarith [hi.2.1, hi.2.2, hj.2.1, hj.2.2]⟩))
  have hside : ∀ k, O k ∩ Y₀ = Sm k ∪ Sp k := fun k => by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨⟨h1, h2, h3⟩, hy⟩
      rcases lt_trichotomy (p.1 0) (R.foot k 0) with h | h | h
      · exact Or.inl ⟨h1, h2, by simpa using h⟩
      · exact absurd h1 (hy k h).le.not_gt
      · exact Or.inr ⟨h1, by simpa using h, h3⟩
    · rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        refine ⟨⟨h1, ?_, ?_⟩, R.mem_slit_of_mem_strip (k := k) ⟨h1, ?_, ?_⟩ ?_⟩ <;>
        linarith
  obtain ⟨ψ, -, -, -, -, -, -, hψ⟩ :=
    FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ
      (Y₀ := Y₀) (O := O) (Sm := Sm) (Sp := Sp)
      ((R.isOpen_slit).preimage continuous_subtype_val)
      (fun k => (R.isOpen_band k _ _).preimage continuous_subtype_val) hcov hY₀sc
      (fun k => R.isSimplyConnected_preimage_band k (by linarith) (by linarith) (by linarith))
      hdisj (fun k => (R.isOpen_band k _ _).preimage continuous_subtype_val)
      (fun k => (R.isOpen_band k _ _).preimage continuous_subtype_val) hside
      (fun k => disjoint_left.2 fun p hm hp => by linarith [hm.2.2, hp.2.1])
      (fun k => (R.isSimplyConnected_preimage_band k (by linarith) (by linarith)
        (by linarith)).isPathConnected)
      (fun k => (R.isSimplyConnected_preimage_band k (by linarith) (by linarith)
        (by linarith)).isPathConnected)
      (y₀ := R.basePoint) R.base_mem_slit
  let Φ : R.Pi →* FreeGroup (Fin n) :=
    { toFun := fun z => (ψ z.unop)⁻¹
      map_one' := by simp
      map_mul' := fun z w => by
        show (ψ (w.unop * z.unop))⁻¹ = _
        rw [map_mul, mul_inv_rev] }
  have hgen : ∀ k, Φ (R.gen k) = (FreeGroup.of k)⁻¹ := fun k => by
    set A := R.aboveFoot k (-(R.gap / 4))
    set B := R.aboveFoot k (R.gap / 4)
    have hA : A ∈ R.band k (-(R.gap / 2)) 0 := R.aboveFoot_mem_band (by linarith) (by linarith)
    have hB : B ∈ R.band k 0 (R.gap / 2) := R.aboveFoot_mem_band (by linarith) (by linarith)
    have hA' := R.band_subset_strip k (by linarith) (by linarith) hA
    have hB' := R.band_subset_strip k (by linarith) (by linarith) hB
    have hA0 : A 0 < R.foot k 0 := by simpa using hA.2.2
    have hB0 : R.foot k 0 < B 0 := by simpa using hB.2.1
    have hAs := R.mem_slit_of_mem_strip hA' hA0.ne
    have hBs := R.mem_slit_of_mem_strip hB' hB0.ne'
    have hseg : segment ℝ A B ⊆ R.space :=
      ((R.convex_strip k).segment_subset hA' hB').trans (R.strip_subset_space k)
    rw [← R.segHol_strip hA' hB' hA0 hB0, segHol, dif_pos hseg, holOf, tail,
      dif_pos (show A ∈ R.slit from hAs), tail, dif_pos (show B ∈ R.slit from hBs)]
    refine congrArg Inv.inv (hψ k _ _ _ ?_ ?_ ?_ hA hB)
    · exact fun t => ((PathConnectedSpace.somePath (⟨R.base, R.base_mem_slit⟩ : R.slit)
        ⟨A, hAs⟩) t).2
    · intro t
      refine ((convex_halfSpace_gt (EuclideanSpace.projₗ 1).isLinear _).inter
        ((convex_Ioo _ _).linear_preimage (EuclideanSpace.projₗ 0))).segment_subset
        ⟨hA.1, hA.2.1, ?_⟩ ⟨hB.1, ?_, hB.2.2⟩
        ((Path.range_segment A B).subset ⟨t, rfl⟩)
      · exact hA.2.2.trans (by linarith)
      · exact lt_trans (by linarith) hB.2.1
    · exact fun t => ((PathConnectedSpace.somePath (⟨R.base, R.base_mem_slit⟩ : R.slit)
        ⟨B, hBs⟩) t).2
  let ι : FreeGroup (Fin n) →* FreeGroup (Fin n) := FreeGroup.lift fun k => (FreeGroup.of k)⁻¹
  have hι : ι.comp ι = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun k => by simp [ι]
  have h : Φ.comp R.toPi = ι := FreeGroup.ext_hom _ _ fun k => by simp [toPi, ι, hgen k]
  intro x y hxy
  have hxy' : ι x = ι y := by rw [← h]; exact congrArg Φ hxy
  simpa [← MonoidHom.comp_apply, hι] using congrArg ι hxy'

variable {S : Type*} [TopologicalSpace S] {o b : S}

/-- A map is injective on the fundamental group when a map back makes every loop at the base
point homotopic to itself. -/
theorem push_injective (r : C(R.space, S)) (hb : r R.basePoint = o)
    (s : Path.Homotopic.Quotient b o) (j : C(S, R.space)) (hj : j o = R.basePoint)
    (h : ∀ L : Path R.basePoint R.basePoint,
      L.Homotopic (((L.map r.continuous).map j.continuous).cast (hb ▸ hj).symm (hb ▸ hj).symm)) :
    Function.Injective (R.push r hb s) := by
  subst hb
  refine (injective_iff_map_eq_one _).2 fun z hz => MulOpposite.unop_injective ?_
  obtain ⟨L, hL⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath z.unop)
  have hz' : (s.trans (((FundamentalGroup.toPath z.unop).map r).cast rfl rfl)).trans s.symm =
      Path.Homotopic.Quotient.refl b := congrArg MulOpposite.unop hz
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, ← hL, ← Path.Homotopic.Quotient.mk_map] at hz'
  have hz'' : Path.Homotopic.Quotient.mk (L.map r.continuous) =
      Path.Homotopic.Quotient.refl (r R.basePoint) := by
    have := congrArg (fun x => (s.symm.trans x).trans s) hz'
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at this
    rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at this
  show FundamentalGroup.toPath z.unop = Path.Homotopic.Quotient.refl R.basePoint
  rw [← hL, Path.Homotopic.Quotient.eq.2 (h L), ← Path.Homotopic.Quotient.mk_refl]
  rw [← Path.Homotopic.Quotient.mk_refl] at hz''
  refine Path.Homotopic.Quotient.eq.2 ?_
  refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_)
    ((Path.Homotopic.Quotient.eq.1 hz'').map j)
  · rfl
  · exact hj.symm

end Rays

end GoldmanTuraev

end

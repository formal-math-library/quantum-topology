import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.HigherFusion.Ribbon.Examples.SlicePaths

/-!
# Fluxes of composite tubes and of operators

The flux of a tube through a rectangle of intervals over a gap is additive in the rectangle, the
fluxes of a composite are the matrix product of the fluxes, and the flux of the inclusion of an
operator over a gap is one exactly when the gap lies in the image of the rectangle.

## Main results

* `HigherFusion.TubeMap.flux_split`, `HigherFusion.TubeMap.flux_eq_zero`
* `HigherFusion.TubeMap.sliceCount_comp`, `HigherFusion.TubeMap.flux_comp`
* `HigherFusion.CellOperator.flux_tube`
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped Matrix

noncomputable section

namespace HigherFusion

namespace Cell

variable {J : Cell}

/-- The first corner of a gap. -/
def GapIndex.lo (q : J.GapIndex) : J.GridPoint := fun i => (q i).castSucc

/-- The second corner of a gap. -/
def GapIndex.hi (q : J.GapIndex) : J.GridPoint := fun i => (q i).succ

/-- A point of the strand region lies in a gap. -/
theorem exists_inGap {y : SpacePoint J.dim} (hy : y ∈ J.tubeSpace) :
    ∃ q : J.GapIndex, J.InGap q (fun i : Fin 2 => y.1 i.castSucc) y.2 := by
  have hnot : ∀ i : Fin 2, ¬ J.InSlab i.castSucc y := fun i => by
    fin_cases i
    · exact hy.2.1
    · exact hy.2.2
  suffices h : ∀ i : Fin 2, ∃ q : Fin (J.len i.castSucc),
      (J.I i.castSucc).b q.castSucc y.2 < y.1 i.castSucc ∧
        y.1 i.castSucc < (J.I i.castSucc).a q.succ y.2 by
    choose q hq using h
    exact ⟨q, hq⟩
  intro i
  have h0 : (J.I i.castSucc).b 0 y.2 < y.1 i.castSucc :=
    not_le.1 fun h => hnot i ⟨0, (hy.1 i.castSucc).1.le, h⟩
  have hlast : y.1 i.castSucc < (J.I i.castSucc).a (Fin.last _) y.2 :=
    not_le.1 fun h => hnot i ⟨Fin.last _, h, (hy.1 i.castSucc).2.le⟩
  by_contra hcon
  rw [not_exists] at hcon
  have hall : ∀ j, (J.I i.castSucc).b j y.2 < y.1 i.castSucc := fun j => by
    induction j using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      have ha : (J.I i.castSucc).a j.succ y.2 ≤ y.1 i.castSucc := not_lt.1 fun h => hcon j ⟨ih, h⟩
      exact not_le.1 fun hb => hnot i ⟨j.succ, ha, hb⟩
  exact lt_irrefl _ (((hall (Fin.last _)).trans hlast).trans ((J.I i.castSucc).lt _ _))

/-- A point lies in at most one gap. -/
theorem InGap.unique {q q' : J.GapIndex} {c : Fin 2 → ℝ} {s : ExtSimplex J.dim}
    (h : J.InGap q c s) (h' : J.InGap q' c s) : q = q' := by
  refine funext fun i => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := (J.I i.castSucc).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1
      (Fin.castSucc_lt_castSucc_iff.2 hl)) s
    linarith [(h i).2, (h' i).1, (J.I i.castSucc).lt (q' i).castSucc s]
  · have := (J.I i.castSucc).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1
      (Fin.castSucc_lt_castSucc_iff.2 hl)) s
    linarith [(h i).1, (h' i).2, (J.I i.castSucc).lt (q i).castSucc s]

/-- The rectangle of a gap consists of the points over it. -/
theorem inRect_lo_hi {q : J.GapIndex} {y : SpacePoint J.dim} :
    J.InRect q.lo q.hi y ↔ J.InGap q (fun i : Fin 2 => y.1 i.castSucc) y.2 :=
  Iff.rfl

end Cell

namespace TubeMap

variable {J K N : Cell} (f : TubeMap J K)

/-- The first vertex of the simplex of parameters. -/
abbrev origin (l : ℕ) : ExtSimplex l := ExtSimplex.vertex 0

/-- The strands over a point of a gap at an inner height in an interval are finitely many. -/
theorem finite_fibre {c : Fin 2 → ℝ} {z : ℝ} {s : ExtSimplex J.dim}
    (hc : K.GapFree c (ExtSimplex.map f.param s)) (hz : J.InnerHeight z s) {j : Fin (J.len 2 + 1)}
    (hj : (J.I 2).a j s ≤ z ∧ z ≤ (J.I 2).b j s) :
    (fibreIn f.sliceMap f.sliceSet (c, z, s.1)).Finite :=
  (exists_even_cover f.isOpen_sliceSet f.contDiffOn_sliceMap.continuousOn
    (f.evenlyCoverable_sliceMap hc hz fun _ hv => f.regular_of_inSlab j hj hv)).1

/-- The flux is additive in the rectangle. -/
theorem flux_split (q : K.GapIndex) (P Q : J.GridPoint) (i : Fin 2)
    (k : Fin (J.len i.castSucc + 1)) (hP : P i ≤ k) (hQ : k ≤ Q i) :
    f.flux q P Q =
      f.flux q P (Function.update Q i k) + f.flux q (Function.update P i k) Q := by
  have hfin := f.finite_fibre (Cell.inGap_gapCentre q
    (ExtSimplex.map f.param (origin J.dim))).gapFree (Cell.innerHeight_slabHeight 0 (origin J.dim))
    (Cell.inSlab_slabHeight 0 (origin J.dim))
  simp only [flux, sliceCount, fibreSum]
  rw [← finsum_mem_add_distrib hfin]
  refine finsum_mem_congr rfl fun v hv => ?_
  rw [← mul_add, ← Cell.rectWeight_split P Q i k hP hQ (f.subset hv.1)]

/-- The flux through a degenerate rectangle is zero. -/
theorem flux_eq_zero (q : K.GapIndex) (P Q : J.GridPoint) (i : Fin 2) (h : Q i ≤ P i) :
    f.flux q P Q = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun v _ => by
    rw [Cell.rectWeight_eq_zero P Q i h, mul_zero]

/-- Over a composite the horizontal blocks multiply, at a height in an interval. -/
theorem det_horizontalJac_comp (g : TubeMap K N) {y : SpacePoint J.dim} (hy : y ∈ compSet f g)
    (hs : J.InSlab 2 y) :
    ((f.comp g).horizontalJac y).det =
      (g.horizontalJac (f.toTarget y)).det * (f.horizontalJac y).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i k
  have hzero : spaceJacobian f.ψ y (Fin.last 2) k.castSucc = 0 := by
    have h := (f.cut y hy.1 hs).2.1 (Pi.single k.castSucc 1)
      (Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne' 1)
    simpa [Matrix.mulVec_single, show (2 : Fin 3) = Fin.last 2 from rfl] using h
  simp only [horizontalJac, Matrix.submatrix_apply,
    show (f.comp g).ψ = compMap f g from rfl, spaceJacobian_compMap f g hy, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc, hzero, mul_zero, add_zero]

/-- The weighted counts of a composite, at the middle of an interval, from the counts of the
second tube in the gaps in between at the heights of the strands. -/
theorem sliceCount_comp (g : TubeMap K N) (r : N.GapIndex) (j₀ : Fin (J.len 2 + 1))
    {W : SpacePoint J.dim → ℤ} {V : SpacePoint K.dim → ℤ}
    (hW : ∀ x ∈ f.U, J.InSlab 2 x → W =ᶠ[𝓝 x] fun _ => W x) (ν : K.GapIndex → ℝ → ℤ)
    (hν : ∀ q z, K.InnerHeight z (ExtSimplex.map f.param (origin J.dim)) → ∀ k,
      (K.I 2).a k (ExtSimplex.map f.param (origin J.dim)) ≤ z ∧
        z ≤ (K.I 2).b k (ExtSimplex.map f.param (origin J.dim)) →
      g.sliceCount (fun y => K.rectWeight q.lo q.hi y * V y)
        (N.gapCentre r (ExtSimplex.map g.param (ExtSimplex.map f.param (origin J.dim))), z,
          (ExtSimplex.map f.param (origin J.dim)).1) = ν q z) :
    (f.comp g).sliceCount (fun x => W x * V (f.toTarget x))
        (N.gapCentre r (ExtSimplex.map (f.comp g).param (origin J.dim)),
          J.slabHeight j₀ (origin J.dim), (origin J.dim).1) =
      ∑ q : K.GapIndex, f.sliceCount (fun x => W x * ν q (f.ψ x 2))
        (K.gapCentre q (ExtSimplex.map f.param (origin J.dim)),
          J.slabHeight j₀ (origin J.dim), (origin J.dim).1) := by
  classical
  set s := origin J.dim
  set σ := ExtSimplex.map f.param s with hσ
  set z₀ := J.slabHeight j₀ s
  set cr := N.gapCentre r (ExtSimplex.map g.param σ) with hcr
  have hcr' : N.gapCentre r (ExtSimplex.map (f.comp g).param s) = cr := by
    rw [hcr, hσ]
    exact congrArg (N.gapCentre r) (ExtSimplex.map_comp f.param g.param s)
  have hz₀ : J.InnerHeight z₀ s := Cell.innerHeight_slabHeight j₀ s
  have hj₀ := Cell.inSlab_slabHeight (J := J) j₀ s
  -- the slice of `f`
  set φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => (f.sliceMap (x, z₀, s.1)).1 with hφdef
  set U : Set (Fin 2 → ℝ) := {x | (x, z₀, s.1) ∈ f.sliceSet} with hUdef
  set pt : (Fin 2 → ℝ) → SpacePoint J.dim := fun x => slicePoint (x, z₀, s.1)
  set h : (Fin 2 → ℝ) → ℝ := fun x => f.ψ (pt x) 2
  set w : (Fin 2 → ℝ) → ℤ := fun x => f.strandSign (pt x) * W (pt x)
  have hpt2 : ∀ x, (pt x).2 = s := fun x => by
    simp only [pt, slicePoint_val]
  have hptslab : ∀ x, J.InSlab 2 (pt x) := fun x => ⟨j₀, by
    simp only [pt, slicePoint_val, show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
    exact hj₀⟩
  have hpair : ∀ x, f.toTarget (pt x) = slicePoint (φ x, h x, σ.1) := fun x => by
    rw [slicePoint_val]
    refine Prod.ext ?_ (by simp only [toTarget, hpt2, hσ])
    exact (Fin.snoc_init_self (f.ψ (pt x))).symm
  have hheight : ∀ x ∈ U, K.InnerHeight (h x) σ ∧
      ∃ j, (K.I 2).a j σ ≤ h x ∧ h x ≤ (K.I 2).b j σ := fun x hx => by
    have hb := (f.mapsTo _ hx).1 2
    have hs := (f.cut _ hx (hptslab x)).1
    refine ⟨?_, ?_⟩
    · simp only [hσ, ← hpt2 x]
      exact hb
    · simp only [hσ, ← hpt2 x]
      exact hs
  have hUo : IsOpen U := f.isOpen_slice (z₀, s.1)
  have hφc : ContinuousOn φ U := continuous_fst.comp_continuousOn
    (f.contDiffOn_sliceMap.continuousOn.comp (Continuous.prodMk_left (z₀, s.1)).continuousOn
      fun _ hx => hx)
  have hcov : ∀ y, K.GapFree y σ → EvenlyCoverable φ U y := fun y hy =>
    f.evenlyCoverable_slice hy hz₀ fun v hv => f.regular_of_inSlab j₀ hj₀ hv
  -- the counts of `f` with a prescribed height are constant on the gaps
  set M : (Fin 2 → ℝ) → ℝ → ℤ := fun y z => fibreSum φ U (fun x => if h x = z then w x else 0) y
  have hM : ∀ q y z, K.InGap q y σ → M y z = M (K.gapCentre q σ) z := by
    intro q y z hy
    refine fibreSum_eq_of_isPreconnected hUo hφc
      (S := {y' | K.InGap q y' σ}) (Convex.isPreconnected ?_) (fun y' hy' => hcov y' hy'.gapFree)
      (fun x hxU hxS => ?_) hy (Cell.inGap_gapCentre q σ)
    · exact fun a ha b hb u v hu hv huv i =>
        (convex_Ioo ((K.I i.castSucc).b (q i).castSucc σ) ((K.I i.castSucc).a (q i).succ σ))
          (ha i) (hb i) hu hv huv
    · have hp : ContinuousAt pt x :=
        (continuous_slicePoint.comp (Continuous.prodMk_left (z₀, s.1))).continuousAt
      have hsgn : ∀ᶠ x' in 𝓝 x, f.strandSign (pt x') = f.strandSign (pt x) := by
        have hd : (f.horizontalJac (pt x)).det ≠ 0 :=
          f.det_horizontalJac_ne_zero hxU (hptslab x)
        have hcont : ContinuousAt (fun x' => (f.horizontalJac (pt x')).det) x :=
          ((Continuous.continuousAt (by fun_prop : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ =>
            (A.submatrix Fin.castSucc Fin.castSucc : Matrix (Fin 2) (Fin 2) ℝ).det)).comp
            ((f.continuousOn_spaceJacobian.continuousAt (f.isOpen.mem_nhds hxU)).comp
              (f := pt) hp))
        rcases hd.lt_or_gt with hn | hn
        · exact (hcont.eventually_lt continuousAt_const hn).mono fun x' hx' => by
            simp only [strandSign, sign_neg hx', sign_neg hn]
        · exact (continuousAt_const.eventually_lt hcont hn).mono fun x' hx' => by
            simp only [strandSign, sign_pos hx', sign_pos hn]
      filter_upwards [hsgn, hp.eventually (hW _ hxU (hptslab x)),
        f.eventually_height_eq hxU (hptslab x)] with x' h1 h2 h3
      simp only [w, h1, h2, show h x' = h x from h3]
  -- the finite sets of strands and heights
  have hset : ∀ x, (x, z₀, s.1) ∈ (f.comp g).sliceSet ↔
      x ∈ U ∧ (φ x, h x, σ.1) ∈ g.sliceSet := fun x => by
    change pt x ∈ compSet f g ↔ pt x ∈ f.U ∧ slicePoint (φ x, h x, σ.1) ∈ g.U
    rw [← hpair]
    rfl
  have hmap : ∀ x, (x, z₀, s.1) ∈ (f.comp g).sliceSet →
      ((f.comp g).sliceMap (x, z₀, s.1)).1 = (g.sliceMap (φ x, h x, σ.1)).1 := fun x hx =>
    funext fun i => by
      simp only [sliceMap, show (f.comp g).ψ = compMap f g from rfl,
        compMap_of_mem f g (x := slicePoint (x, z₀, s.1)) hx, ← hpair]
      rfl
  have hAfin : (fibreIn (fun x => ((f.comp g).sliceMap (x, z₀, s.1)).1)
      {x | (x, z₀, s.1) ∈ (f.comp g).sliceSet} cr).Finite := by
    refine (exists_even_cover ((f.comp g).isOpen_slice (z₀, s.1))
      (continuous_fst.comp_continuousOn ((f.comp g).contDiffOn_sliceMap.continuousOn.comp
        (Continuous.prodMk_left (z₀, s.1)).continuousOn fun _ hx => hx))
      ((f.comp g).evenlyCoverable_slice ?_ hz₀
        fun v hv => (f.comp g).regular_of_inSlab j₀ hj₀ hv)).1
    rw [← hcr']
    exact (Cell.inGap_gapCentre r _).gapFree
  set A := hAfin.toFinset
  have hBfin : ∀ q : K.GapIndex, (fibreIn φ U (K.gapCentre q σ)).Finite := fun q =>
    (exists_even_cover hUo hφc (hcov _ (Cell.inGap_gapCentre q σ).gapFree)).1
  set Z : Finset ℝ := A.image h ∪ Finset.univ.biUnion fun q => (hBfin q).toFinset.image h
  have hZ : ∀ z ∈ Z, K.InnerHeight z σ ∧ ∃ j, (K.I 2).a j σ ≤ z ∧ z ≤ (K.I 2).b j σ := by
    intro z hz
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Set.Finite.mem_toFinset,
      A] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨q, -, x, hx, rfl⟩
    · exact hheight x ((hset x).1 hx.1).1
    · exact hheight x hx.1
  set wg : (Fin 2 → ℝ) → ℝ → ℤ := fun y z =>
    g.strandSign (slicePoint (y, z, σ.1)) * V (slicePoint (y, z, σ.1))
  -- the strands of `g` at a height
  set Fg : ℝ → Set (Fin 2 → ℝ) := fun z =>
    fibreIn (fun y => (g.sliceMap (y, z, σ.1)).1) {y | (y, z, σ.1) ∈ g.sliceSet} cr
  have hFg : ∀ z ∈ Z, (Fg z).Finite := fun z hz => by
    obtain ⟨hzi, j, hj⟩ := hZ z hz
    exact (exists_even_cover (g.isOpen_slice (z, σ.1))
      (continuous_fst.comp_continuousOn (g.contDiffOn_sliceMap.continuousOn.comp
        (Continuous.prodMk_left (z, σ.1)).continuousOn fun _ hy => hy))
      (g.evenlyCoverable_slice (Cell.inGap_gapCentre r _).gapFree hzi
        fun v hv => g.regular_of_inSlab j hj hv)).1
  -- each strand of the composite
  have hterm : ∀ x ∈ A, (f.comp g).strandSign (pt x) * (W (pt x) * V (f.toTarget (pt x))) =
      w x * wg (φ x) (h x) := fun x hx => by
    have hx' := (hAfin.mem_toFinset.1 hx).1
    simp only [w, wg, ← hpair]
    rw [show (f.comp g).strandSign (pt x) = g.strandSign (f.toTarget (pt x)) *
      f.strandSign (pt x) from ?_]
    · ring
    simp only [strandSign, det_horizontalJac_comp f g (y := pt x) hx' (hptslab x), sign_mul,
      SignType.coe_mul]
  calc (f.comp g).sliceCount (fun x => W x * V (f.toTarget x))
        (N.gapCentre r (ExtSimplex.map (f.comp g).param s), z₀, s.1)
      = ∑ x ∈ A, w x * wg (φ x) (h x) := by
        rw [hcr', sliceCount_eq_fibreSum, fibreSum,
          finsum_mem_eq_finite_toFinset_sum _ hAfin]
        exact Finset.sum_congr rfl hterm
    _ = ∑ z ∈ Z, ∑ x ∈ A.filter (h · = z), w x * wg (φ x) (h x) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem h hx)) _).symm
    _ = ∑ z ∈ Z.attach, ∑ y ∈ (hFg z.1 z.2).toFinset, wg y z.1 * M y z.1 := by
        rw [← Finset.sum_attach Z]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hmaps : ∀ x ∈ A.filter (h · = z.1), φ x ∈ (hFg z.1 z.2).toFinset := fun x hx => by
          obtain ⟨hxA, hxz⟩ := Finset.mem_filter.1 hx
          obtain ⟨h1, h2⟩ := hAfin.mem_toFinset.1 hxA
          rw [Set.Finite.mem_toFinset, ← hxz]
          exact ⟨((hset x).1 h1).2, (hmap x h1).symm.trans h2⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨hy1, hy2⟩ := (hFg z.1 z.2).mem_toFinset.1 hy
        have hyK : slicePoint (y, z.1, σ.1) ∈ K.tubeSpace := g.subset hy1
        obtain ⟨q, hq⟩ := Cell.exists_inGap hyK
        simp only [slicePoint_val, Fin.snoc_castSucc] at hq
        have hfin := (exists_even_cover hUo hφc (hcov y hq.gapFree)).1
        simp only [M, fibreSum, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum,
          ← Finset.sum_filter, Finset.filter_filter]
        refine Finset.sum_congr ?_ fun x hx => ?_
        · ext x
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, A]
          refine ⟨fun ⟨hxA, hxz, hxy⟩ => ⟨⟨((hset x).1 hxA.1).1, hxy⟩, hxz⟩,
            fun ⟨hxy, hxz⟩ => ?_⟩
          have hmem : (x, z₀, s.1) ∈ (f.comp g).sliceSet := by
            rw [hset x, hxy.2, hxz]
            exact ⟨hxy.1, hy1⟩
          exact ⟨⟨hmem, (hmap x hmem).trans (by rw [hxy.2, hxz]; exact hy2)⟩, hxz, hxy.2⟩
        · obtain ⟨hxF, hxz⟩ := Finset.mem_filter.1 hx
          rw [(hfin.mem_toFinset.1 hxF).2, hxz]
          ring
    _ = ∑ z ∈ Z.attach, ∑ q : K.GapIndex, M (K.gapCentre q σ) z.1 * ν q z.1 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        obtain ⟨hzi, j, hj⟩ := hZ z.1 z.2
        have hflux : ∀ q : K.GapIndex, ν q z.1 =
            ∑ y ∈ (hFg z.1 z.2).toFinset,
              if K.InGap q y σ then wg y z.1 else 0 := fun q => by
          rw [← hν q z.1 hzi j hj, sliceCount_eq_fibreSum, fibreSum,
            finsum_mem_eq_finite_toFinset_sum _ (hFg z.1 z.2)]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hq : K.InGap q y σ
          · rw [if_pos hq, Cell.rectWeight, Set.indicator_of_mem, Pi.one_apply, one_mul]
            rw [Set.mem_ofPred_eq, slicePoint_val, Cell.inRect_lo_hi]
            simpa only [Fin.snoc_castSucc] using hq
          · rw [if_neg hq, Cell.rectWeight, Set.indicator_of_notMem, zero_mul, mul_zero]
            rw [Set.mem_ofPred_eq, slicePoint_val, Cell.inRect_lo_hi]
            simpa only [Fin.snoc_castSucc] using hq
        simp only [hflux, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨q, hq⟩ := Cell.exists_inGap (g.subset ((hFg z.1 z.2).mem_toFinset.1 hy).1)
        simp only [slicePoint_val, Fin.snoc_castSucc] at hq
        rw [Finset.sum_eq_single q (fun q' _ hne => by
          rw [if_neg (fun h' => hne (h'.unique hq)), mul_zero]) (by simp), if_pos hq,
          hM q y z.1 hq]
        ring
    _ = ∑ q : K.GapIndex, f.sliceCount (fun x => W x * ν q (f.ψ x 2))
        (K.gapCentre q σ, z₀, s.1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_attach Z fun z => M (K.gapCentre q σ) z * ν q z, sliceCount_eq_fibreSum,
          fibreSum, finsum_mem_eq_finite_toFinset_sum _ (hBfin q)]
        simp only [M, fibreSum, finsum_mem_eq_finite_toFinset_sum _ (hBfin q), Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨q, Finset.mem_univ _, Finset.mem_image_of_mem h hx⟩))]
        exact mul_assoc _ _ _

/-- The fluxes of a composite are the sums over the gaps in between of the products. -/
theorem flux_comp (g : TubeMap K N) (r : N.GapIndex) (P Q : J.GridPoint) :
    (f.comp g).flux r P Q = ∑ q : K.GapIndex, f.flux q P Q * g.flux r q.lo q.hi := by
  have h := f.sliceCount_comp g r 0 (W := J.rectWeight P Q) (V := fun _ => 1)
    (fun x hx _ => Cell.rectWeight_eventuallyEq P Q (f.subset hx))
    (fun q _ => g.flux r q.lo q.hi) fun q z hz k hk => by
      simp only [mul_one]
      exact g.sliceCount_rectWeight_eq_flux r q.lo q.hi (Cell.inGap_gapCentre r _) hz hk
  simp only [mul_one] at h
  refine h.trans (Finset.sum_congr rfl fun q _ => ?_)
  simp only [flux, sliceCount, fibreSum, ← mul_assoc, ← finsum_mem_mul]

end TubeMap

namespace CellOperator

variable {J K : Cell} (e : CellOperator J K)

open scoped Classical in
/-- The flux of the inclusion of an operator over a gap is one exactly when the gap lies between
the images of the corners of the rectangle. -/
theorem flux_tube (q : K.GapIndex) (P Q : J.GridPoint) :
    TubeMap.flux e.tube q P Q =
      if (∀ i : Fin 2, e.1.2 i.castSucc (P i) ≤ (q i).castSucc ∧
        (q i).succ ≤ e.1.2 i.castSucc (Q i)) then 1 else 0 := by
  set s := TubeMap.origin J.dim
  set σ := ExtSimplex.map e.1.1 s with hσ
  set z₀ := J.slabHeight 0 s
  set c := K.gapCentre q σ
  have hz₀ := Cell.innerHeight_slabHeight (J := J) 0 s
  have hgap := Cell.inGap_gapCentre q σ
  rw [TubeMap.flux, TubeMap.sliceCount_eq_fibreSum, fibreSum]
  change ∑ᶠ x ∈ fibreIn (fun x => ((TubeMap.sliceMap e.tube) (x, z₀, s.1)).1)
      {x | (x, z₀, s.1) ∈ TubeMap.sliceSet e.tube} c,
    e.tube.strandSign (slicePoint (x, z₀, s.1)) * J.rectWeight P Q (slicePoint (x, z₀, s.1)) = _
  have hfib : ∀ x, x ∈ fibreIn (fun x => ((TubeMap.sliceMap e.tube) (x, z₀, s.1)).1)
      {x | (x, z₀, s.1) ∈ TubeMap.sliceSet e.tube} c → x = c := fun x hx => by
    rw [← hx.2]
    funext i
    simp only [TubeMap.sliceMap]
    rw [show e.tube.ψ (slicePoint (x, z₀, s.1)) = (slicePoint (x, z₀, s.1)).1 from
      Set.indicator_of_mem (show slicePoint (x, z₀, s.1) ∈ e.tube.U from hx.1) _, slicePoint_val]
    exact (Fin.snoc_castSucc (α := fun _ : Fin 3 => ℝ) _ _ _).symm
  have hmem : (c, z₀, s.1) ∈ TubeMap.sliceSet e.tube →
      e.tube.strandSign (slicePoint (c, z₀, s.1)) = 1 := fun h => by
    rw [TubeMap.strandSign, TubeMap.horizontalJac,
      show spaceJacobian e.tube.ψ _ = 1 from
        TubeMap.spaceJacobian_indicator_fst e.tube.isOpen h,
      Matrix.submatrix_one _ (Fin.castSucc_injective 2), Matrix.det_one]
    simp
  split_ifs with hin
  · have hbox : ((Fin.snoc c z₀, s) : SpacePoint J.dim) ∈ boxFamily J.I := fun i => by
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact hz₀
      | cast i =>
        simp only [Fin.snoc_castSucc]
        refine ⟨?_, ?_⟩
        · linarith [(J.I i.castSucc).a_mono _ _ (Fin.zero_le (P i)) s, (J.I i.castSucc).lt (P i) s,
            (e.2 i.castSucc (P i) s).2, (K.I i.castSucc).b_mono _ _ (hin i).1 σ, (hgap i).1]
        · linarith [(J.I i.castSucc).b_mono _ _ (Fin.le_last (Q i)) s,
            (J.I i.castSucc).lt (Q i) s, (e.2 i.castSucc (Q i) s).1,
            (K.I i.castSucc).a_mono _ _ (hin i).2 σ, (hgap i).2]
    have hU : (c, z₀, s.1) ∈ TubeMap.sliceSet e.tube := by
      change slicePoint (c, z₀, s.1) ∈ e.tube.U
      rw [slicePoint_val]
      refine ⟨hbox, e.map_box _ hbox, fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
      · exact (hgap.gapFree 0 j).elim (fun h => not_le.2 h (by simpa using hj.1))
          fun h => not_le.2 h (by simpa using hj.2)
      · have h1 : (Fin.snoc c z₀ : Fin 3 → ℝ) 1 = c 1 :=
          Fin.snoc_castSucc (α := fun _ : Fin 3 => ℝ) z₀ c 1
        rw [show ((Fin.snoc c z₀, ExtSimplex.map e.1.1 s) : SpacePoint K.dim).1 1 = c 1 from h1]
          at hj
        exact (hgap.gapFree 1 j).elim (fun h => not_le.2 h hj.1) fun h => not_le.2 h hj.2
    have hc : c ∈ fibreIn (fun x => ((TubeMap.sliceMap e.tube) (x, z₀, s.1)).1)
        {x | (x, z₀, s.1) ∈ TubeMap.sliceSet e.tube} c := by
      refine ⟨hU, funext fun i => ?_⟩
      simp only [TubeMap.sliceMap]
      rw [show e.tube.ψ (slicePoint (c, z₀, s.1)) = (slicePoint (c, z₀, s.1)).1 from
        Set.indicator_of_mem (show slicePoint (c, z₀, s.1) ∈ e.tube.U from hU) _, slicePoint_val]
      exact Fin.snoc_castSucc (α := fun _ : Fin 3 => ℝ) _ _ _
    rw [show fibreIn _ _ _ = {c} from Set.eq_singleton_iff_unique_mem.2 ⟨hc, hfib⟩,
      finsum_mem_singleton, hmem hU, one_mul, Cell.rectWeight, Set.indicator_of_mem, Pi.one_apply]
    rw [Set.mem_ofPred_eq, slicePoint_val]
    intro i
    simp only [Fin.snoc_castSucc]
    exact ⟨lt_of_le_of_lt ((e.2 i.castSucc (P i) s).2.trans
        ((K.I i.castSucc).b_mono _ _ (hin i).1 σ)) (hgap i).1,
      (hgap i).2.trans_le (((K.I i.castSucc).a_mono _ _ (hin i).2 σ).trans
        (e.2 i.castSucc (Q i) s).1)⟩
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
    obtain rfl := hfib x hx
    rw [Cell.rectWeight, Set.indicator_of_notMem, mul_zero]
    rw [Set.mem_ofPred_eq, slicePoint_val]
    intro hR
    refine hin fun i => ?_
    have h1 := (hR i).1
    have h2 := (hR i).2
    simp only [Fin.snoc_castSucc] at h1 h2
    constructor
    · by_contra h
      have := (K.I i.castSucc).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h)) σ
      linarith [(e.2 i.castSucc (P i) s).1, (J.I i.castSucc).lt (P i) s, (hgap i).2]
    · by_contra h
      have hle : e.1.2 i.castSucc (Q i) ≤ (q i).castSucc :=
        Fin.le_castSucc_iff.2 (not_le.1 h)
      have := (K.I i.castSucc).b_mono _ _ hle σ
      linarith [(e.2 i.castSucc (Q i) s).2, (J.I i.castSucc).lt (Q i) s, (hgap i).1]

end CellOperator

end HigherFusion

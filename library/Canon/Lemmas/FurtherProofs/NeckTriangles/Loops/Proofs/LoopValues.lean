/-
The discs of a long neck weighted by two points on the two sides of a circle.
-/
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.PointDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NearbyDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.OldThin
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.NearbyDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Proofs.MarkValues

/-!
# The action of a loop across the neck

Between generators with different crossings of the lower and the thin circle a long neck has, for
each generator of the triple, the two discs of the torus.  One of them passes the second marked
point.  So the discs weighted by this point and the basepoint count one between generators over one
generator of the triple and none else, and so do those of nearby paths.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.loopDiscs_eq`: the path of the neck.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_loopDiscs_eq`: nearby paths.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality FurtherTheory.RibbonMaps
open FloerNaturality
open AngleTorus (proj)

/-- Of the two thin regions between the lower and the thin circle the first one holds the second
marked point, and the other one does not. -/
theorem proj_mem_image_graphRegion_iff {η R : ℝ} {q : Fin 3 → ℂ} (hq : IsThinMarking η q R)
    (k : Fin 2) : proj (q 1) ∈ proj '' graphRegion (fun x => η * thinHeight x) (-(π / 2))
      (![π / 2, -(3 * π / 2)] k) ↔ k = 0 := by
  have hπ := Real.pi_pos
  have hself : ‖q 1 - q 1‖ ≤ 2 * R := by
    rw [sub_self, norm_zero]
    linarith [hq.pos]
  have hre := hq.re_one _ hself
  constructor
  · rintro ⟨w, hw, hwq⟩
    by_contra hk
    obtain rfl : k = 1 := by omega
    have h2 : w.re ∈ uIcc (-(π / 2)) (-(3 * π / 2)) := hw.1
    rw [uIcc_of_ge (by linarith)] at h2
    have h3 : Circle.exp w.re = Circle.exp (q 1).re := congrArg Prod.fst hwq
    have h4 := congrArg (fun q : Circle => (q : ℂ).re) h3
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h4
    have h5 : Real.cos w.re ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [h2.2]) (by linarith [h2.1])
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [hre.1], hre.2⟩]
  · rintro rfl
    obtain ⟨s, hs, hsq⟩ := hq.im_eq 1 _ hself
    refine ⟨q 1, ⟨?_, ?_⟩, rfl⟩
    · exact mem_uIcc.2 (Or.inl ⟨by linarith [hre.1], hre.2.le⟩)
    · rw [hsq, mem_uIcc]
      rcases le_total 0 (η * thinHeight (q 1).re) with h | h
      · exact Or.inl ⟨mul_nonneg hs.1.le h, mul_le_of_le_one_left h hs.2.le⟩
      · exact Or.inr ⟨le_mul_of_le_one_left h hs.2.le, mul_nonpos_of_nonneg_of_nonpos hs.1.le h⟩

/-- The maps of a disc determine it. -/
theorem disc_ext {M : MultiDiagram 3} {P : M.PathOn} {i j : Fin 3} {x y : M.Generator i j}
    {t t' : Degeneration.Disc (M.curve i) (M.curve j) P x y} (h : t.2.1 = t'.2.1) : t = t' := by
  obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
  obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
  obtain rfl : O = O' := h
  obtain rfl : φ = φ' := Stab.eq_of_mem_unparametrizedModuli hO hO'
  rfl

/-- Paths with the same discs in each class have the same weighted discs. -/
theorem loopDiscs_congr {M : MultiDiagram 3} {P P' : M.PathOn} {i j : Fin 3} {x y : M.Generator i j}
    {ι : Type*} [Fintype ι] {z : M.Surface} {p : ι → M.Surface}
    (e : Degeneration.Disc (M.curve i) (M.curve j) P x y ≃
      Degeneration.Disc (M.curve i) (M.curve j) P' x y) (he : ∀ t, (e t).1 = t.1) (n : ℤ) :
    loopDiscs (M.curve i) (M.curve j) z p P x y n =
      loopDiscs (M.curve i) (M.curve j) z p P' x y n := by
  have key : ∀ q t, IsClassMultiplicity (range ∘ M.curve i) (range ∘ M.curve j) q t.1.1 =
      IsClassMultiplicity (range ∘ M.curve i) (range ∘ M.curve j) q (e t).1.1 :=
    fun q t => congrArg (fun φ => IsClassMultiplicity _ _ q φ.1) (he t).symm
  refine Finset.sum_congr rfl fun k _ => (finsum_congr fun t => ?_).trans
    (finsum_comp_equiv (e.subtypeEquiv fun t => iff_of_eq (congrFun (key z t) n)))
  exact congrArg valueModTwo (key (p k) t.1)

variable {η R : ℝ} {q : Fin 3 → ℂ} {h0 : 0 < η} {h1 : η ≤ 1 / 8} {hq : IsThinMarking η q R}
  {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V (thinCircles h0 h1 hq)} {B : ℝ}
  {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem)}
  {J' : Fin 3 → Fin 3 →
    (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hs : HasSplitDiscs S hc hdis J' Θ)
  (hk : D.k = 1) (hρ : ρ ≤ 2 * (thinCircles h0 h1 hq).radius) {x y : D.Generator 0 1}
  {x' y' : (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem).Generator 0 1}
  (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c (proj (-(π / 2 : ℝ)))))
  (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c (proj (π / 2 : ℝ)))) (hxV : x ∈ V 0 1)
  (hyV : y ∈ V 0 1)
include h hs hk hρ hx hy hxV hyV

open Classical in
/-- **The action of the loop on the path of the neck.** -/
theorem IsNeckTriple.loopDiscs_eq (m : Fin D.k) (n : ℤ) :
    loopDiscs ((modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem).curve 0)
      ((modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem).curve 1)
      (oldMap c (D.w m)) ![newMap c (proj (q 1)), oldMap c (D.w m)] (J' 0 1) x' y' n =
      if x = y ∧ n = 0 then 1 else 0 := by
  let T := thinCircles h0 h1 hq
  let M := modelMultiDiagram D c hc hdis T.isTorusSystem
  have hT : T.HasSimpleDiscs := hasSimpleDiscs_thinCircles h0 h1 hq
  have hold : T.HasOldDiscs fun K => K + 1 := hasOldDiscs_thinCircles h0 h1 hq
  have h01 : (0 : Fin 3) < 1 := by decide
  have hpq := proj_neg_pi_div_two_ne
  have hdisc : T.discIndex 0 1 (proj (-(π / 2 : ℝ))) (proj (π / 2 : ℝ)) = 1 := by
    simp only [T, thinCircles, and_self, if_true, if_neg hpq, sub_zero]
  have hw : D.w m ∈ (oldMap c).source ∧ D.w m ∉ circleUnion D := by
    refine ⟨?_, fun hm => ?_⟩
    · rw [oldMap_source]
      exact notMem_small_disc c ((curve_notMem_coord_source hdis).2 m)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact D.w_notMem m i hi
  -- every disc is a pair of a generator and a disc of the torus
  have hcase : ∀ t : Degeneration.Disc (M.curve 0) (M.curve 1) (J' 0 1) x' y',
      x = y ∧ ∃ e ∈ T.discs 0 1 (proj (-(π / 2 : ℝ))) (proj (π / 2 : ℝ)), Function.Injective e ∧
        ∃ u', IsPairDisc Θ (.const _ x.1) e u' ∧ u' ∈ moduliSpace 𝓘(ℝ, Fin M.d → ℂ) (J' 0 1)
          (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1)) x'.1 y'.1 t.1.1 ∧
        t.2.1 = {v | IsTranslate u' v} := by
    rintro ⟨⟨φ', hμ'⟩, O, u', hu', rfl⟩
    obtain ⟨-, u, e, hp, ⟨h', -⟩ | ⟨hxy, hux, he, hinj⟩⟩ := h.index_eq_one hs hT hold hk hρ h01 hx
      hy hxV hyV (by rw [hdisc]; exact zero_le_one) hμ' le_rfl hu'
        (exists_ne_of_index_eq_one h01 hμ' hu')
    · exact absurd h' hpq
    · obtain rfl : u = .const _ x.1 := ContinuousMap.ext hux
      exact ⟨hxy, e, he, hinj, u', hp, hu', rfl⟩
  have hold0 : ∀ t : Degeneration.Disc (M.curve 0) (M.curve 1) (J' 0 1) x' y',
      IsClassMultiplicity (range ∘ M.curve 0) (range ∘ M.curve 1) (oldMap c (D.w m)) t.1.1 0 := by
    intro t
    obtain ⟨rfl, e, he, -, u', hp, hu', -⟩ := hcase t
    exact h.isClassMultiplicity_old hT h01 he hp hu' hw.1 hw.2
  have hu := fun {p : M.Surface} (hp : p ∉ circleUnion M) (φ' : M.DiscClass x' y') =>
    Degeneration.existsUnique_mult φ' (mem_offCurves_of_notMem_circleUnion hp)
  have hwM : oldMap c (D.w m) ∉ circleUnion M :=
    oldMap_notMem_circleUnion T.isTorusSystem hw.1 hw.2
  split_ifs with hxy
  · obtain ⟨rfl, rfl⟩ := hxy
    have hmark : newMap c (proj (q 1)) ∉ circleUnion M := newMap_notMem_circleUnion T
      (mem_image_of_mem _ (mem_iUnion.2 ⟨(1 : Fin 3),
        mem_closedBall_self (by linarith [T.radius_pos])⟩))
    obtain ⟨e₀, h₀, hd⟩ := exists_thinDiscs h0 (h1.trans (by norm_num))
    have he₀ : e₀ 0 ∈ T.discs 0 1 (proj (-(π / 2 : ℝ))) (proj (π / 2 : ℝ)) :=
      ⟨(h₀ 0).1, (h₀ 0).2.1⟩
    obtain ⟨u₀, hp₀⟩ := exists_isPairDisc_image (Θ := Θ) (u := .const _ x.1) fun z =>
      (h.apply_of_mem_torus x.2.1 (hT.mem_crossNbhd 0 1 h01 _ _ _ he₀ z)).1
    have hconst : ∃ φ : D.DiscClass x x, ContinuousMap.const _ x.1 ∈ moduliSpace
        𝓘(ℝ, Fin D.d → ℂ) (J 0 1) (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1)) x.1 x.1
          φ :=
      haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      ⟨_, (S.regular_path 0 1 h01).path.1, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1,
        fun _ _ _ => x.2.2⟩, rfl, PlaneModel.isHolomorphicDisk_constDisk _ _⟩
    obtain ⟨φ₀, hφ₀⟩ := (h.exists_mem_moduliSpace_iff hT h01 hx hy hp₀ hρ).2 ⟨hconst, he₀⟩
    obtain ⟨φ, hφ⟩ := hconst
    have hμ₀ := ((h.class_iff h01 hx hy hp₀ hold hk hφ hφ₀).1 0).1
      (class_of_const h01 hφ fun _ _ => rfl).2.2.1
    rw [show (thinCircles h0 h1 hq).discIndex 0 1 _ _ = 1 from hdisc, zero_add] at hμ₀
    let t₀ : Degeneration.Disc (M.curve 0) (M.curve 1) (J' 0 1) x' y' :=
      ⟨⟨φ₀, hμ₀⟩, ⟨{v | IsTranslate u₀ v}, u₀, hφ₀, rfl⟩⟩
    have e₂ : pointDiscs (M.curve 0) (M.curve 1) (oldMap c (D.w m)) (newMap c (proj (q 1))) (J' 0 1)
        x' y' 0 = 1 := by
      refine (finsum_eq_single _ ⟨t₀, hold0 t₀⟩ fun t ht => ?_).trans ?_
      · obtain ⟨-, e, he, hinj, u', hp, hu', hO⟩ := hcase t.1
        have hm := h.isClassMultiplicity_mark hT h01 hx hy he hp hu' hold le_rfl hk (1 : Fin 3)
        rw [if_neg] at hm
        · exact (valueModTwo_eq (hu hmark _) hm).trans Int.cast_zero
        rintro ⟨z, hz⟩
        rcases hd e ⟨⟨_, _, he.1⟩, he.2⟩ with hc | ⟨k, hk⟩
        · simpa using congrArg Subtype.val (hinj (hc ⟨1, by simp⟩ ⟨0, by simp⟩))
        obtain ⟨r, hr, rfl⟩ := hk.exists_eq_comp_diskTranslation
        obtain rfl := (proj_mem_image_graphRegion_iff hq k).1
          ((h₀ k).2.2.2 ▸ ⟨diskTranslation r hr z, hz⟩)
        have huu : u' = u₀.comp (diskTranslation r hr) :=
          ContinuousMap.ext fun z => (hp.apply z).trans (hp₀.apply _).symm
        exact ht (Subtype.ext (disc_ext (hO.trans
          (huu ▸ (isTranslate_comp_diskTranslation u₀ hr).setOf_eq))))
      · have hm := h.isClassMultiplicity_mark hT h01 hx hy he₀ hp₀ hφ₀ hold le_rfl hk (1 : Fin 3)
        rw [if_pos] at hm
        · exact (valueModTwo_eq (hu hmark _) hm).trans Int.cast_one
        exact (h₀ 0).2.2.2 ▸ (proj_mem_image_graphRegion_iff hq 0).2 rfl
    have e₁ : pointDiscs (M.curve 0) (M.curve 1) (oldMap c (D.w m)) (oldMap c (D.w m)) (J' 0 1) x'
        y' 0 = 0 := finsum_eq_zero_of_forall_eq_zero fun t =>
      (valueModTwo_eq (hu hwM _) (hold0 t.1)).trans Int.cast_zero
    exact (Fin.sum_univ_two _).trans ((congrArg₂ (· + ·) e₂ e₁).trans (add_zero 1))
  · have : IsEmpty (DiscLevels.LevelDisc (M.curve 0) (M.curve 1) (oldMap c (D.w m)) (J' 0 1) x' y'
        n) := ⟨fun t => hxy ⟨(hcase t.1).1, (hu hwM _).unique t.2 (hold0 t.1)⟩⟩
    exact Finset.sum_eq_zero fun i _ => finsum_of_isEmpty _

omit hx hy hxV hyV in
open Classical in
/-- **The action of the loop on nearby paths.** -/
theorem IsNeckTriple.eventually_loopDiscs_eq {N : ℕ}
    (hN : HasLowDomainBound (D.pair 0 1 (by decide)) (V 0 1) N)
    (hV : ∀ x ∈ V 0 1, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V 0 1) (m : Fin D.k)
    (hp : proj (-(π / 2 : ℝ)) ∈
      range ((thinCircles h0 h1 hq).circle 0) ∩ range ((thinCircles h0 h1 hq).circle 1))
    (hp' : proj (π / 2 : ℝ) ∈
      range ((thinCircles h0 h1 hq).circle 0) ∩ range ((thinCircles h0 h1 hq).circle 1)) :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1), ∀ x ∈ V 0 1, ∀ y ∈ V 0 1, ∀ n,
      loopDiscs ((modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem).curve 0)
        ((modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem).curve 1)
        (oldMap c (D.w m)) ![newMap c (proj (q 1)), oldMap c (D.w m)] P
        (overGenerator hc hdis (thinCircles h0 h1 hq).isTorusSystem x hp)
        (overGenerator hc hdis (thinCircles h0 h1 hq).isTorusSystem y hp') n =
        if x = y ∧ n = 0 then 1 else 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h01 : (0 : Fin 3) < 1 := by decide
  have hT := hasSimpleDiscs_thinCircles h0 h1 hq
  have hold : (thinCircles h0 h1 hq).HasOldDiscs fun K => K + 1 := hasOldDiscs_thinCircles h0 h1 hq
  have hpq : 0 ≤ (thinCircles h0 h1 hq).discIndex 0 1 (proj (-(π / 2 : ℝ))) (proj (π / 2 : ℝ)) := by
    simp only [thinCircles, and_self, if_true, if_neg proj_neg_pi_div_two_ne, sub_zero]
    exact zero_le_one
  have hJ' : (Δ'.pairData 0 1 h01.ne).IsPath (J' 0 1) := h.path 0 1 h01
  have : (nearPaths Δ' h01.ne (J' 0 1)).IsCountablyGenerated :=
    (Δ'.pairData 0 1 h01.ne).isCountablyGenerated_nhdsWithin_isPath hJ'
  have : Finite (D.Generator 0 1) := (D.pair 0 1 h01.ne).finite_generator
  refine (eventually_all_finite (toFinite _)).2 fun x hx => (eventually_all_finite (toFinite _)).2
    fun y hy => ?_
  have hpos := neg_one_le_discIndex_thinCircles h0 h1 hq 0 1
  filter_upwards [(h.isPositivePath hs hT hold hk hρ h01 hpos hV).eventually_exists_equiv hJ'
    (l := nearPaths Δ' h01.ne (J' 0 1)) (F := fun P => P)
    (tendsto_id.mono_left nhdsWithin_le_nhds) eventually_mem_nhdsWithin hk (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top (x := overGenerator hc hdis _ x hp) (y := overGenerator hc hdis _ y hp')
    ⟨_, x, hx, rfl⟩ (hold.hasLowDiscBound hk h01 rfl rfl hx hy hpq hN Δ') fun φ' hμ' u' hu' =>
      (h.index_eq_one hs hT hold hk hρ h01 rfl rfl hx hy hpq hμ' le_rfl hu'
        (exists_ne_of_index_eq_one h01 hμ' hu')).1.2] with P ⟨e, he⟩ n
  exact (loopDiscs_congr e he n).trans (h.loopDiscs_eq hs hk hρ (x' := overGenerator hc hdis _ x hp)
    (y' := overGenerator hc hdis _ y hp') rfl rfl hx hy m n)

end FurtherProofs.NeckTriangles

end

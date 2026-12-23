import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RisenEquiv
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralSlope
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralTriangles
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaShiftExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PartTranslate
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenLevel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenPartsConverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.ThetaAdmissible

/-!
# The lifts of torsion generators

For many turns, small translates and small shifts the torsion generators of the winding of `A`
risen at `j` are the rises of the torsion generators of `A - j`, each of which rises to one such
level, and two are in one part exactly when those below are (Ozsváth and Szabó, *Holomorphic disks
and three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_risenLifts`: the rule
  of straightening. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing _root_.FloerTheory.TorsionNonvanishing.WindFrame

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k) {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} {j : Fin k}

omit [RiemannSurface X] in
/-- The crossings off `j` of the index below a rise are at levels bounded as those of the rise. -/
theorem IsRiseOf.isBoundedPoint {c : F.GeneratorIndex A n} {c' : F.GeneratorIndex (A.erase j) n}
    {x : ℝ} {l : ℤ} (hc : F.IsRiseOf j c c' x l) (hh : F.IsSmallTranslate n h) {B : ℕ}
    (hB : ∀ q, F.IsBoundedPoint A n h B (F.crossingPoint A n h q (c.1.2 q))) (q : Fin d) :
    F.IsBoundedPoint (A.erase j) n h B (F.crossingPoint (A.erase j) n h q (c'.1.2 q)) := by
  intro i hi t ht e
  rcases eq_or_ne q (F.idx j) with rfl | hq
  · rw [hc.2.2.2, crossingPoint] at e
    exact absurd (F.idx.injective (F.eq_idx_of_windBand_eq_dual (hh.abs_lt _ _)
      (ht.trans (by norm_num)) e)).symm (Finset.ne_of_mem_erase hi)
  · rw [F.crossingPoint_erase hq, ← hc.2.1 q hq] at e
    exact hB q i (Finset.mem_of_mem_erase hi) t ht e

/-- **The rule of straightening**: for many turns, small translates and small shifts the risen
torsion generators go to the torsion generators with one index less, each from one level, and
parts to parts. -/
theorem exists_risenLifts (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧ ∀ h, IsFlatTranslate δ h →
      ∀ hw : F.IsWinding (-(N : ℤ)) h, ∀ (A : Finset (Fin k)) (j : Fin k), j ∈ A → ∀ ψ : ℝ,
      (∀ q, ∀ m : ℤ,
        F.windBand A (-(N : ℤ)) q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hw' : F.IsWinding (-(N : ℤ)) (F.shiftHeights j h η ψ),
        F.HasRisenLifts hw hw' hd A j := by
  classical
  have : Nonempty X := ⟨F.z⟩
  obtain ⟨C, hC⟩ := F.exists_risenLevel hd
  obtain ⟨B, N₁, hB⟩ := F.exists_level_bound hd
  obtain ⟨E, hE⟩ := F.exists_mem_part_of_erase B
  refine ⟨C + E + N₁ + 4, fun N hN => ?_⟩
  set n : ℤ := -(N : ℤ) with hn
  obtain ⟨δ₁, hδ₁, hlev⟩ := hB N (by omega)
  obtain ⟨δ₀, hδ₀, hwind⟩ := F.exists_isWinding n
  have hr₀ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ₁ ∧ r < δ₀ ∧ r < 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ (lt_min hδ₀ one_half_pos))] with r hr
    simp only [mem_Ioo, lt_min_iff] at hr ⊢
    exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2.1, hr.2.2.2⟩
  obtain ⟨δ, ⟨⟨hCδ, hT⟩, hslope⟩, hδ₁', hd0, hd2⟩ :=
    (((hC.and F.eventually_mem_part_translate).and
      (F.eventually_deriv_windAngle_neg (n := n) (by omega))).and hr₀).exists
  have hpos : 0 < δ := hδ₁'.1
  refine ⟨δ / 2, half_pos hpos, fun h hflat hw A j hj ψ hψ => ?_⟩
  have hflat₁ : IsFlatTranslate δ h := hflat.mono (half_le_self (le_of_lt hpos))
  have hh := hw.isSmallTranslate
  have hn0 : n ≠ 0 := by omega
  have hneg := hslope h (fun q => hh.contDiff q) (fun q => hh.periodic q)
    (fun q s => ((hflat₁ q).2.2 s).1) (fun q s => ((hflat₁ q).2.2 s).2) j
  -- the periodic domain of the direction
  obtain ⟨P, -, -, hP, hPe, -⟩ := hw.exists_periodicBasis A
  have hPj : ∀ a ∈ A, F.exponent (P j) a = if a = j then 1 else 0 := fun a ha => hPe a ha j hj
  choose lvl hlvl hlvlmem hzero using fun c' =>
    hCδ N (by omega) h hflat₁ hw A j hj (P j) (hP j hj) hPj c'
  have hr : range (fun _ : Fin 1 => F.z) = {F.z} := range_const
  let D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  let G : F.GeneratorIndex A n ≃ D.Generator :=
    hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  -- the level of a torsion rise
  have hlevel : ∀ {c : F.GeneratorIndex A n} {c' : F.GeneratorIndex (A.erase j) n} {x : ℝ}
      {l : ℤ}, F.IsRiseOf j c c' x l → IsTorsionAt D (G c) → l = lvl c' := fun {c c' x l} hc ht =>
    (hzero c' c x l hc).1 ((isTorsionAt_iff rfl (G c)).1 ht (P j) (hr.symm ▸ hP j hj))
  -- the small triangles
  have : Finite (F.GeneratorIndex A n) := by
    have := D.finite_generator
    exact Finite.of_equiv _ G.symm
  have htri := eventually_all.2 fun c : F.GeneratorIndex A n =>
    show ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x l, c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
      |l| ≤ C → ∀ (hs : F.IsThetaShift A j n h η ψ)
        (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
        (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ),
        (hs.triple hd hA hA').IsAdmissible →
        ∀ (g g' : SymmetricProductSpace X d),
          g = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
          g' = SymmetricProductSpace.mk (fun q =>
            F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
              (if q = F.idx j then Crossing.straight x else c.1.2 q)) →
          g ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.family A n h) →
          g' ∈ torus (range ∘ F.lower) ∩
            torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) →
          ∃ e₀ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
            (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) g
              (F.thetaPoint A j n h ψ) g',
            IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
              (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ 0 ∧
            IsTriangleMultiplicity F.z e₀ 0 ∧
            ∀ i, IsTriangleMultiplicity (F.turnLeft i) e₀ 0 ∧
              IsTriangleMultiplicity (F.turnRight i) e₀ 0
    from by
      by_cases hex : ∃ x l, c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l ∧ |l| ≤ C
      · obtain ⟨x, l, hc, hl⟩ := hex
        obtain ⟨-, -, hxI, hxP, hlm⟩ := hc ▸ c.2 (F.idx j)
        filter_upwards [hh.eventually_exists_spiralClass hj hψ c hc
          (fun u hu => hh.deriv_neg_of_mem_uIcc_crossingHeight hneg hxI hxP hlm (by omega) hu)
          finite_empty (empty_disjoint _) (empty_disjoint _)]
          with η hη x' l' hc' _ hs hA hA' hadm g g' hg hg' hgm hgm'
        obtain ⟨-, -, rfl, rfl⟩ := Crossing.wound.inj (hc.symm.trans hc')
        obtain ⟨e, he, hez, het, -, -⟩ := hη hs hd hA hA' hadm ⟨g, hgm⟩
          ⟨F.thetaPoint A j n h ψ, hs.thetaPoint_mem⟩ ⟨g', hgm'⟩ hg rfl hg'
        exact ⟨e, he, hez, het⟩
      · exact Eventually.of_forall fun η x l hc hl => absurd ⟨x, l, hc, hl⟩ hex
  filter_upwards [htri, eventually_isThetaShift (δ' := δ / 2)
      (fun g hg => hwind g (hg.mono hd0.le)) (half_lt_self hpos) hflat hj hψ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η hη hshift hη' hw'
  have hs := hshift.1
  have hflat' : IsFlatTranslate δ (F.shiftHeights j h η ψ) := hshift.2
  have hb : ∀ q s, |h q s| + 2 * |η| < 1 := fun q s => by
    rw [abs_of_pos hη'.1]
    linarith [((hflat₁ q).2.2 s).1, hη'.2]
  have hadm := hs.isAdmissible (hd := hd) (hA := hw.isPreconnected A)
    (hA' := hw'.isPreconnected _) hη'.1 hw hw' hn0 fun q s => (hb q s).le
  let G' : F.GeneratorIndex (A.erase j) n ≃ (hw'.isSmallTranslate.diagram hd (A.erase j)
      (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator :=
    hw'.isSmallTranslate.generatorEquiv hd _ (hw'.isPreconnected _) F.z (hw'.z_notMem _)
  -- a rise of level `l` and the index below it
  have key : ∀ {c : F.GeneratorIndex A n} {c' : F.GeneratorIndex (A.erase j) n} {x : ℝ} {l : ℤ},
      F.IsRiseOf j c c' x l → |l| ≤ C →
      ∃ e₀ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
        (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) ((G c).1 : _)
          (F.thetaPoint A j n h ψ) ((G' c').1 : _),
        IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
          (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ 0 ∧
        IsTriangleMultiplicity F.z e₀ 0 ∧
        ∀ i, IsTriangleMultiplicity (F.turnLeft i) e₀ 0 ∧
          IsTriangleMultiplicity (F.turnRight i) e₀ 0 := fun {c c' x l} hc hl =>
    hη c x l hc.2.2.1 hl hs _ _ hadm _ _ rfl
      (congrArg SymmetricProductSpace.mk (funext fun q => by
        rcases eq_or_ne q (F.idx j) with rfl | hq
        · rw [if_pos rfl, hc.2.2.2]
        · rw [if_neg hq, hc.2.1 q hq]))
      (G c).2 (G' c').2
  have hbound : ∀ {c : F.GeneratorIndex A n}, IsTorsionAt D (G c) →
      ∀ q, F.IsBoundedPoint A n h B (F.crossingPoint A n h q (c.1.2 q)) := fun {c} ht q =>
    hlev h (hflat₁.mono hδ₁'.2.le) hw A (G c) ht
      (fun q => F.crossingPoint A n h q (c.1.2 q)) rfl q
  refine ⟨fun c' ht => ?_, fun c s l hc ht => ?_,
    fun c c₁ c' c₁' s s₁ l l₁ hc hp ho hc' hc₁ hp₁ ho₁ hc₁' ht ht₁ => ?_,
    fun c c₁ s l l₁ hp ho hc hc₁ ht ht₁ => ?_⟩
  · obtain ⟨c, x, hc⟩ := F.exists_isRiseOf hj c' (hlvlmem c')
    obtain ⟨e₀, he, hez, het⟩ := key hc (hlvl c')
    exact ⟨c, hc.1.symm, fun q hq => (hc.2.1 q hq).symm, ⟨x, lvl c', hc.2.2.1, hc.2.2.2⟩,
      hs.isTorsionAt_of_erase hd hw hw' hb hn0 he hez het ht (hP j hj) hPj
        ((hzero c' c x _ hc).2 rfl)⟩
  · obtain ⟨c', hc'⟩ := F.exists_isRiseOf_of_wound hc
    obtain ⟨e₀, he, hez, het⟩ := key hc' ((hlevel hc' ht).symm ▸ hlvl c')
    exact ⟨c', hc'.1.symm, fun q hq => (hc'.2.1 q hq).symm, hc'.2.2.2,
      hs.isTorsionAt_erase_of_triangle hd hw hw' hb hn0 he hez het ht⟩
  · have hr : F.IsRiseOf j c c' s l := ⟨hp.symm, fun q hq => (ho q hq).symm, hc, hc'⟩
    have hr₁ : F.IsRiseOf j c₁ c₁' s₁ l₁ := ⟨hp₁.symm, fun q hq => (ho₁ q hq).symm, hc₁, hc₁'⟩
    refine ⟨fun h₁ => hT n h _ hflat₁ hflat' hw hw' hd (A.erase j) c' c₁'
      (hw.mem_part_of_isRiseOf hd hj hr hr₁ h₁), fun h₁ => ?_⟩
    obtain ⟨r, hrE, hmem⟩ := hE n h hw hd A j hj c c' c₁' s l hr
      (IsRiseOf.isBoundedPoint F hr hh (hbound ht)) (IsRiseOf.isBoundedPoint F hr₁ hh (hbound ht₁))
      (hT n _ h hflat' hflat₁ hw' hw hd (A.erase j) c' c₁' h₁)
    have hlr : l + r ∈ Piece.rise.levels n := by
      have h₂ := hlevel hr ht ▸ hlvl c'
      rw [abs_le] at hrE h₂
      simp only [Piece.levels, Piece.first, Piece.last, Finset.mem_Ico]
      omega
    obtain ⟨c₂, y, hr₂⟩ := F.exists_isRiseOf hj c₁' hlr
    have hin := hmem c₂ y hr₂
    have he : l + r = l₁ :=
      (hlevel hr₂ (isTorsionAt_of_mem_part ht hin)).trans (hlevel hr₁ ht₁).symm
    obtain rfl : c₂ = c₁ := IsRiseOf.eq F hr₂ (he.symm ▸ hr₁)
    exact hin
  · obtain ⟨c', hc'⟩ := F.exists_isRiseOf_of_wound hc
    have hc₁' : F.IsRiseOf j c₁ c' s l₁ :=
      ⟨hp ▸ hc'.1, fun q hq => (ho q hq).symm.trans (hc'.2.1 q hq), hc₁, hc'.2.2.2⟩
    exact (hlevel hc' ht).trans (hlevel hc₁' ht₁).symm

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end

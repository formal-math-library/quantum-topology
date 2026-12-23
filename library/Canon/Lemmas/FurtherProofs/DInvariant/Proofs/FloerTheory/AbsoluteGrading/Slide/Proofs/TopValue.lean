import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.TopSwap
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.ExchangeValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.LensDegree
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopCycle
import Canon.Lemmas.FloerAnalysis.HS.SlideLenses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Slide.Proofs.PeriodicDiscs

/-!
# The value at the top corners of a slide

The cores and the slid family of a base meet in lenses, one in each place, whose first corners
are the top corners.  So the generator of the second corners is as many degrees below that of the
top corners as there are circles, and it is the image of the latter under the exchange of the two
families.  A degree with the differences of the classes, carried by pointed diffeomorphisms and
negated by the interchange of the two systems, is therefore half the number of circles at the top.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_slideLenses`: the lenses.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.delta_eq_half_of_slideTop`: the value.
-/

open scoped Manifold ContDiff Real

open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.HS

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles IsPositiveAt wave topPoint topAngle
  waveArg_zero_sine)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

open Classical in
/-- **The lenses of a slide**: in every place one, from the top corner, off the basepoints. -/
theorem exists_slideLenses (hw : range D.w ⊆ K) (hcore : IsDiagramFamily D B.coreCurve)
    (hslid : IsDiagramFamily D B.slidFamily)
    (hbc : CurveFamily.Crosses B.coreCurve B.slidFamily) {top : Fin D.d → D.Surface}
    (htop : B.IsTopCorners top) (l : Fin D.d) :
    ∃ (R : Set D.Surface) (bot : D.Surface),
      IsLens (withCircles hcore hslid hbc) l R (top l) bot ∧ ∀ m, D.w m ∉ R := by
  -- the same base off the basepoints alone
  let B₀ : SlideBase D (range D.w) :=
    { B with
      disjoint_avoid := B.disjoint_avoid.mono_right hw
      isBandFamily_shell := ⟨B.isBandFamily_shell.isBand, B.isBandFamily_shell.eq_of_apply_eq,
        fun i p hp h => B.isBandFamily_shell.notMem i p hp (hw h)⟩ }
  have hlow : Disjoint (range D.w) (circleSet D.lower) := disjoint_left.2 fun _ ⟨i, e⟩ h =>
    D.w_notMem i (Or.inl (e ▸ h))
  obtain ⟨a, Q, -, -, -, -, -, -, -, -, -, -, -, hev⟩ :=
    B₀.exists_firstFamily (finite_range _) subset_rfl hcore hslid hlow finite_empty
  obtain ⟨η, hη, hc, hx, h3, -⟩ := hev.exists
  let M := familiesQuadruple D (B₀.families a η) hc hx h3
  set S := B₀.slideModel hη subset_rfl hc hx h3
  obtain ⟨p, hp, hout, hold, hslid', hkept⟩ := B₀.exists_nested_shape hη
  have hfill : S.fill ⊆ S.window := (S.fill_subset hout hold hslid' hkept).trans hp
  have hwin : ∀ m, D.w m ∉ B.chart '' B.window := fun m h =>
    disjoint_left.1 B.disjoint_avoid h (hw (mem_range_self m))
  have hwband : ∀ m, D.w m ∉ B.band l '' bandStrip := fun m => by
    rintro ⟨q, hq, he⟩
    exact B.isBandFamily.notMem l q (abs_lt.2 hq.2) (he ▸ hw (mem_range_self m))
  obtain ⟨hmem, hband, hpants⟩ := htop l
  have htwo := (B₀.ncard_core_inter_slidFamily l l).2 rfl
  by_cases hl : l = B.kept ∨ l = B.slid
  · obtain ⟨z, hz, he, him⟩ := hpants hl
    obtain ⟨e1, s1, -⟩ := S.circle_spec (Or.inl rfl) hl
    obtain ⟨e2, s2, -⟩ := S.circle_spec (Or.inr rfl) hl
    have hon : ∀ {C : Set ℂ}, C ⊆ S.window → B.chart z ∈ S.chart '' C → z ∈ C :=
      fun hC ⟨w, hw', h⟩ =>
        B.isDisc.injOn (B.window_subset (hC hw')) (B.window_subset hz) h ▸ hw'
    have horder : S.leftEnd 1 l + S.rightEnd 1 l < S.leftEnd 2 l + S.rightEnd 2 l := by
      have := B.δ_pos; have := B.shape.kept_lt; have := B.shape.oldRight_lt
      have := B.shape.keptRight_lt
      show B.modelLeft η 1 l + B.modelRight η 1 l < B.modelLeft η 2 l + B.modelRight η 2 l
      rcases hl with rfl | rfl <;>
        simp [SlideBase.modelLeft, SlideBase.modelRight, B.kept_ne.symm] <;> linarith
    obtain ⟨R, hRW, bot, hR⟩ := S.exists_isLens_pants hfill hl horder htwo
      (hon s1 (e1 ▸ he ▸ hmem.1)) (hon s2 (e2 ▸ he ▸ hmem.2)) him
    exact ⟨R, bot, he ▸ hR, fun m hm => hwin m (hRW hm)⟩
  · obtain ⟨R, hRs, bot, hR⟩ := S.exists_isLens_band ⟨l, not_or.1 hl⟩
      (B.isBandFamily.isBand l) (r := 1 / 8) (by norm_num) (fun _ => rfl)
      (fun t => by show wave (1 / 8, 0) t = _; simp [wave]) htwo
    refine ⟨R, bot, ?_, fun m hm => hwband m (hRs hm)⟩
    rw [hband (not_or.1 hl).1 (not_or.1 hl).2, topPoint, topAngle,
      waveArg_zero_sine (by norm_num), zero_add,
      show wave (0 : ℝ × ℝ) (if IsPositiveAt (B.band l) 0 then 0 else π) = 0 by simp [wave]]
    exact hR

/-- **The value at the top corners of a slide**: half the number of circles. -/
theorem delta_eq_half_of_slideTop {δ : PointedDegree}
    (hclasses : ∀ (E : PointedDiagram), E.k = 1 → ∀ (x y : E.Generator) (m : ℤ),
      IsTorsionAt E x → E.HasDegreeDifference x y m → δ E x - δ E y = m)
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hdual : ∀ (E : PointedDiagram), E.k = 1 → ∀ x : (Duality.dual E).Generator,
      IsTorsionAt E (Duality.dualGenerator E x) →
        δ (Duality.dual E) x = -δ E (Duality.dualGenerator E x))
    (D : PointedDiagram) {K : Set D.Surface} (B : SlideBase D K)
    (hcore : IsDiagramFamily D B.coreCurve) (hslid : IsDiagramFamily D B.slidFamily)
    (hbc : CurveFamily.Crosses B.coreCurve B.slidFamily) (top : Fin D.d → D.Surface)
    (θ : (withCircles hcore hslid hbc).Generator) (hk : D.k = 1) (hw : range D.w ⊆ K)
    (htop : B.IsTopCorners top) (hθ : θ.1 = SymmetricProductSpace.mk top) :
    δ (withCircles hcore hslid hbc) θ = (D.d : ℚ) / 2 := by
  classical
  obtain ⟨Φ, hdet, hfix, hΦ⟩ := exists_topSwap B hk hw hcore htop
  choose R bot hlens hwR using exists_slideLenses B hw hcore hslid hbc htop
  let E := withCircles hcore hslid hbc
  have hne : ∀ i j, i ≠ j → Disjoint (range (E.lower i)) (range (E.upper j)) := fun i j hij =>
    (B.ncard_core_inter_slidFamily i j).1 hij
  have hE : E.IsPointedDiffeomorphism (Duality.dual E) Φ := by
    refine ⟨fun y _ => hdet y, congrArg range (funext fun i => ?_),
      congrArg range (funext fun i => ?_), ?_⟩
    · rw [range_comp]; exact (hΦ i).1
    · rw [range_comp]; exact (hΦ i).2.1
    · rw [← range_comp]; exact congrArg range (funext fun j => hfix j)
  have hmt : ∀ i, top i ∈ range (E.lower i) ∩ range (E.upper i) := fun i => (htop i).1
  have hmb : ∀ i, bot i ∈ range (E.lower i) ∩ range (E.upper i) := fun i => by
    rw [(hlens i).inter_eq]; exact mem_insert_of_mem _ rfl
  have hΦtop : ∀ i, Φ (top i) = bot i := fun i => by
    have h : Φ (top i) ∈ range (E.lower i) ∩ range (E.upper i) :=
      ⟨(hΦ i).2.1 ▸ mem_image_of_mem Φ (hmt i).2, (hΦ i).1 ▸ mem_image_of_mem Φ (hmt i).1⟩
    rw [(hlens i).inter_eq] at h
    exact h.resolve_left (hΦ i).2.2
  let pick : Finset (Fin D.d) → Fin D.d → D.Surface := fun s i => if i ∈ s then bot i else top i
  have hpick : ∀ s i, pick s i ∈ range (E.lower i) ∩ range (E.upper i) := fun s i => by
    simp only [pick]
    split_ifs
    exacts [hmb i, hmt i]
  let gen : Finset (Fin D.d) → E.Generator := fun s =>
    ⟨SymmetricProductSpace.mk (pick s), ⟨pick s, fun i => (hpick s i).1, rfl⟩,
      ⟨pick s, fun i => (hpick s i).2, rfl⟩⟩
  have hchain : ∀ s : Finset (Fin D.d), E.HasDegreeDifference (gen ∅) (gen s) (s.card : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using E.hasDegreeDifference_self (gen ∅)
    | insert i s his ih =>
      rw [Finset.card_insert_of_notMem his, Nat.cast_add_one]
      refine ih.trans (hasDegreeDifference_of_lens hne (hlens i) (hwR i)
        (fun j => (hpick s j).1) (by simp [pick, his]) rfl
        (congrArg SymmetricProductSpace.mk (funext fun j => ?_)))
      by_cases h : j = i <;> simp [pick, h]
  have hgen : θ = gen ∅ := Subtype.ext (hθ.trans
    (congrArg SymmetricProductSpace.mk (funext fun i => by simp [pick])))
  have hk' : E.k = 1 := hk
  have h := two_mul_eq_of_exchange (hclasses E hk')
    (fun e he x y q hx hy ht => hdiffeo E (Duality.dual E) e hk' he rfl x y q hx hy ht)
    (hdual E hk') hE (x := θ) (x' := gen Finset.univ) hθ
    (congrArg SymmetricProductSpace.mk (funext fun i => by simp [pick, hΦtop]))
    (isTorsionAt_slidePair B hk hw hcore hslid hbc θ) (hgen ▸ hchain Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at h
  push_cast at h
  linarith

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end

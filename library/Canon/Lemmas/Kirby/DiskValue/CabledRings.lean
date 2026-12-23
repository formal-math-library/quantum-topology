/-
Two strands in place of a closed component of the colour of two strands.
-/
import Canon.Lemmas.Kirby.DiskValue.BoxedCoupons
import Canon.Lemmas.Kirby.DiskValue.BoxedCurve
import Canon.Lemmas.Kirby.DiskValue.CabledRow
import Canon.Lemmas.Kirby.DiskValue.RingedCoupons
import Canon.Lemmas.Kirby.DiskValue.RingedMotion
import Canon.Lemmas.FurtherNotions.KirbyCable.Cabled

/-!
# Two strands in place of a doubled component

A closed component of the colour of two strands runs through the windows of some disks, in which
rings stand.  Two strands, in opposite directions, take its place.

## Main results

* `Kirby.DiskValue.exists_cabled_rings`: two strands in place of a closed component.
-/

open CategoryTheory Set
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.CubeReplace FurtherNotions.KirbyCable FurtherNotions.KirbyPlug
open FurtherNotions.KirbyPlug.Enlargement FurtherNotions.KirbyValue
open ShortProofs.SurgeryHQFT (straightFigure)

noncomputable section

namespace Kirby.DiskValue

attribute [local instance] KirbyValue.rightRigidCategory

variable {N m n : ℕ} {P Q : Boundary (KirbyFeet N)} {D R : Diagram P Q}
  {Δ : Option (Fin m) → Set (ℝ × ℝ × ℝ)} {Ω : Option (Fin m) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {Z Z' W : Option (Fin m) → Boundary (KirbyFeet N)} {G A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {i : Fin (n + 1) → Option (Fin m)} {dir : Fin (n + 1) → Bool} {y μ : Fin (n + 1) → ℝ}
  {β : Option (Fin m) → ℝ} {ψ θ : Fin (n + 1) → ℝ → ℝ} {L : Set (ℝ × ℝ × ℝ)} {δ ε : ℝ}
  {u : Option (Fin m) → Arrow (KirbyFeet N)}

/-- **Two strands in place of a closed component** of the colour of two strands.  It runs through
the windows of some disks, in which rings stand, and through one more window. -/
theorem exists_cabled_rings (hP : P.IsCentred) (hQ : Q.IsCentred) (h0 : D.graph.coupons = 0)
    (hD : IsColoured (strands 1) D) (hw : ∀ l, IsWindow D.figure (Δ l) (Ω l) (Z l))
    (hdisj : Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1))
    -- the boxes
    (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ) (hμ : ∀ j, 0 < μ j) (hβ : ∀ l, ε * β l ∈ Ioc (0 : ℝ) 1)
    (hy : ∀ j, y j ∈ Ioo (0 : ℝ) 1)
    -- the component of the colour of two strands
    (hw' : ∀ l, IsWindow (doubled (range fun s => G (A (s, 0, 0))) D.figure) (Δ l) (Ω l) (Z' l))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hR : R.figure = couponed (doubled (range fun s => G (A (s, 0, 0))) D.figure) Ω δ u)
    (hu : ∀ k, u (some k) = Arrow.mk ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring
      (Z' (some k)).evalObj))
    (hline : ∀ k, MeetsIn R.figure (G ∘ A ∘ tubeCoord (θ k) ε)
      (lineFigure (3 / 4) (strands 2) true (Icc 0 1)))
    -- the two strands in the windows
    (hW : ∀ l, (W l).IsCentred)
    (hrow : ∀ l, IsCabledRow δ {j | i j = l} dir y (fun j => 2 * ε * μ j) (Z' l) (W l))
    (hWc : ∀ k, ∀ b ∈ (W (some k)).pts, b.2.2.1 = strands 1)
    (hWd : ∀ k, ∃ r ∈ Ioo (0 : ℝ) (1 / 2), Δ (some k) =
      Ω (some k) '' {x | (x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 ≤ r ^ 2 ∧ x.2.2 = 1 / 2} ∧
        ∀ b ∈ (W (some k)).pts, |b.1.2 - 1 / 2| < r)
    {F : Diagram (W none) (W none)} (hF0 : F.graph.coupons = 0) (hF : IsColoured (strands 1) F)
    (hFu : u none = Arrow.mk (F.presentedVal (isRibbon_twistIso
      (handles KirbyValue.isRibbon_twist kirbyRings N) KirbyValue.isRibbon_twist)
        (hW none) (hW none))) :
    ∃ D' R' : Diagram P Q, IsRinged (E := handles KirbyValue.isRibbon_twist kirbyRings N) D' R'
        (range fun k => Δ (some k)) ∧
      R'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hP hQ =
        R.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hP hQ ∧
      framedPoints D'.figure = {z ∈ framedPoints D.figure |
          z.1 ∉ (⋃ l, Ω l '' Icc 0 1) ∪ ⋃ k, G ∘ A ∘ tubeCoord (θ k) ε '' Icc 0 1} ∪
        (⋃ k, framedPoints ((armMiddle N).map (G ∘ A ∘ tubeCoord (θ k) ε))) ∪
        (⋃ k, framedPoints ((W (some k)).cylinder.map (Ω (some k)))) ∪
          framedPoints (F.figure.map (Ω none)) := by
  have hθ := isRibbon_twistIso (handles KirbyValue.isRibbon_twist kirbyRings N)
    KirbyValue.isRibbon_twist
  have h0' := (Diagram.coupons_eq_zero_iff_figure D).1 h0
  have hΩ : IsCubes Ω := ⟨fun l => (hw l).contDiff, fun l => (hw l).injOn,
    fun l => (hw l).mem_openCube, fun l => (hw l).det_pos, hdisj⟩
  have hdisj' : Pairwise fun k l : Fin m =>
      Disjoint (Ω (some k) '' Icc 0 1) (Ω (some l) '' Icc 0 1) :=
    fun k l hkl => hdisj ((Option.some_injective _).ne hkl)
  -- the contents of the windows
  choose E₁ hE₁ _ using fun k : Fin m => exists_upright_coupon hθ (hW (some k))
    ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (W (some k)).evalObj)
  let E : ∀ l, Diagram (W l) (W l) := fun l => match l with
    | none => F
    | some k => E₁ k
  have hmeet : ∀ l, MeetsIn R.figure (Ω l) (straightFigure (Z' l) (Z' l) δ (1 - δ) (1 / 3) (2 / 3)
      (Arrow.mk ((E l).presentedVal hθ (hW l) (hW l)))) := fun l => by
    have h1 : R.figure = couponed (doubled (range fun s => G (A (s, 0, 0))) D.figure) Ω δ fun l =>
        Arrow.mk ((E l).presentedVal hθ (hW l) (hW l)) := by
      rw [hR]
      refine congrArg (couponed _ Ω δ) (funext fun l => ?_)
      cases l with
      | none => exact hFu
      | some k =>
        change _ = Arrow.mk ((E₁ k).presentedVal hθ _ _)
        rw [hu, hE₁, (hrow (some k)).evalObj_eq]
    rw [h1]
    exact meetsIn_couponed hw' h0' hdisj hδ _ l
  choose F' hFv hF' using fun l => exists_cabledWindow (j := l) (ε := fun l => ε * β l)
    (η := fun j => 2 * ε * μ j) (hw l).contDiff (hw l).injOn bijective_crossingAt hb.eventuallyEq
    (fun k q hq h => hb.exists_end k l q hq h) (hβ l) (hw' l).isCentred (hW l) hδ (hrow l)
    ((E l).presentedVal hθ (hW l) (hW l)) (hmeet l)
  have hrange : ∀ j, endRange (dir j) (y j) (2 * ε * μ j) ⊆ Ioo 0 1 := fun j =>
    ((hrow (i j)).range_subset j rfl).trans (Ioo_subset_Ioo hδ.1.le (by linarith [hδ.1]))
  have hend : ∀ k e, G ∘ A ∘ tubeCoord (θ k) ε '' endPart e ⊆
      Ω (i (crossingAt (k, e))) '' Icc 0 1 := by
    rintro k e _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, h1, -⟩ := hb.exists_mem hμ hβ hrange (k, e) hq
    exact ⟨p, hp, h1.symm⟩
  obtain ⟨R', hR', hv⟩ := exists_diagram_cabled hP hQ R hΩ hW E F'
    (fun l c q hq => (hw l).upward (E l) c hq) (fun l => (hFv l).symm) hb.isCubes
    (fun x => i (crossingAt x)) (fun k e => dir (crossingAt (k, e)))
    (hb.exists_couponBox (fun l => (hw l).contDiff) fun l => (hw l).level) hline hend hb.exists_end
    hF'
  -- the diagram with coupons outside the windows
  set M := (⋃ l, Ω l '' Icc 0 1) ∪ ⋃ k, G ∘ A ∘ tubeCoord (θ k) ε '' Icc 0 1 with hM
  have hout : outside M R.figure = outside M D.figure := by
    rw [hR, outside_couponed (T := doubled _ D.figure) hδ _ h0' fun l =>
      (subset_iUnion (fun l => Ω l '' Icc 0 1) l).trans subset_union_left]
    exact outside_doubled (hb.range_subset hy)
  rw [hout] at hR'
  set T := outside M D.figure ⊔ ⨆ k, (armMiddle N).map (G ∘ A ∘ tubeCoord (θ k) ε) with hT
  have hTΩ : (∀ z ∈ T.1, ∀ l, z.1 ∉ Ω l '' Icc 0 1) ∧
      ∀ w ∈ T.2, ∀ l, Disjoint (range w.1) (Ω l '' Icc 0 1) := by
    constructor
    · rintro z (hz | hz) l h1
      · exact hz.2 (Or.inl (mem_iUnion.2 ⟨l, h1⟩))
      · rw [Prod.fst_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hz
        obtain ⟨k, z, hz, rfl⟩ := hz
        obtain ⟨h2, h3⟩ := armMiddle_subset.1 z hz
        obtain ⟨e, h4, -⟩ := hb.exists_end k l _ h2 h1
        exact h3 e h4
    · rintro w (hw | hw) l
      · exact absurd (h0'.le hw.1) (notMem_empty w)
      · rw [Prod.snd_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hw
        obtain ⟨k, w, hw, -⟩ := hw
        exact absurd (armMiddle_subset.2.le hw) (notMem_empty w)
  have h₂ : ∀ l, MeetsIn R'.figure (Ω l) (E l).figure := by
    refine (outside_and_meetsIn_of_figure_eq hdisj (T := T) ?_).2
    rw [outside_eq_self (fun z hz h => ?_) fun w hw => disjoint_iUnion_right.2 (hTΩ.2 w hw)]
    · exact hR'
    · obtain ⟨l, h⟩ := mem_iUnion.1 h
      exact hTΩ.1 z hz l h
  have hR₂ : outside (⋃ k : Fin m, Ω (some k) '' Icc 0 1) R'.figure =
      T ⊔ F.figure.map (Ω none) := by
    have h1 : outside (⋃ k : Fin m, Ω (some k) '' Icc 0 1) (T ⊔ F.figure.map (Ω none)) =
        T ⊔ F.figure.map (Ω none) := by
      refine outside_eq_self ?_ ?_
      · rintro z (hz | hz) h1
        · obtain ⟨k, h1⟩ := mem_iUnion.1 h1
          exact hTΩ.1 z hz (some k) h1
        · obtain ⟨k, h1⟩ := mem_iUnion.1 h1
          exact disjoint_left.1 (hdisj (Option.some_ne_none k)) h1 ((map_subset F _).1 z hz)
      · rintro w (hw | hw)
        · exact disjoint_iUnion_right.2 fun k => hTΩ.2 w hw (some k)
        · exact disjoint_iUnion_right.2 fun k => (hdisj (Option.some_ne_none k)).symm.mono_left
            ((map_subset F _).2 w hw)
    refine (outside_and_meetsIn_of_figure_eq (Φ := fun k : Fin m => Ω (some k))
      (F := fun k => E (some k)) (T := T ⊔ F.figure.map (Ω none)) hdisj' ?_).1.trans h1
    rw [h1, hR', iSup_option]
    exact (sup_assoc _ _ _).symm
  -- the diagram without rings
  obtain ⟨D', hD', -⟩ := exists_contents_replaced hθ (fun k : Fin m => (hw (some k)).contDiff)
    (fun k => (hw (some k)).injOn) (fun k => (hw (some k)).mem_openCube)
    (fun k => (hw (some k)).det_pos) hdisj' hP hQ (fun k => hW (some k)) (fun k => hW (some k)) R'
    (fun k => E (some k)) (fun k => (W (some k)).cylinderDiagram) (fun k => h₂ (some k))
    (fun k c q hq => (hw (some k)).upward _ c hq)
  have h₃ := outside_and_meetsIn_of_figure_eq hdisj' hD'
  simp only [Boundary.figure_cylinderDiagram] at hD' h₃
  rw [hR₂] at hD'
  refine ⟨D', R', ⟨?_, ?_, m, _, fun k => Ω (some k), fun k => W (some k), E₁, rfl, hdisj',
    h₃.1.symm, fun k => ⟨h₂ (some k), ⟨(hw (some k)).contDiff, (hw (some k)).injOn,
      (hw (some k)).mem_openCube, (hw (some k)).det_pos, (hw (some k)).level, hW (some k), h₃.2 k,
      hWd k⟩, hE₁ k⟩⟩, hv, ?_⟩
  · rw [Diagram.coupons_eq_zero_iff_figure, hD', eq_empty_iff_forall_notMem]
    rintro w (((hw | hw) | hw) | hw)
    · exact h0'.le hw.1
    · rw [Prod.snd_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hw
      obtain ⟨k, w, hw, -⟩ := hw
      exact armMiddle_subset.2.le hw
    · obtain ⟨w, hw, -⟩ := hw
      exact ((Diagram.coupons_eq_zero_iff_figure F).1 hF0).le hw
    · rw [Prod.snd_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hw
      obtain ⟨k, w, hw, -⟩ := hw
      exact hw
  · rw [IsColoured, hD']
    rintro z (((hz | hz) | hz) | hz)
    · exact hD z hz.1
    · rw [Prod.fst_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨k, z, hz, rfl⟩ := hz
      rw [armMiddle, Prod.fst_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hz
      rfl
    · obtain ⟨z, hz, rfl⟩ := hz
      exact hF z hz
    · rw [Prod.fst_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨k, z, ⟨b, hbW, _, _, _, _, _, _, _, rfl⟩, rfl⟩ := hz
      exact hWc k b hbW
  · have h1 : framedPoints (outside M D.figure) = {z ∈ framedPoints D.figure | z.1 ∉ M} := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
      · rintro ⟨⟨z, hz, rfl⟩, h2⟩
        exact ⟨z, ⟨hz, h2⟩, rfl⟩
    rw [← h1, hD', hT]
    simp only [framedPoints, Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion,
      image_union, image_iUnion]
    exact union_right_comm ..

end Kirby.DiskValue

end

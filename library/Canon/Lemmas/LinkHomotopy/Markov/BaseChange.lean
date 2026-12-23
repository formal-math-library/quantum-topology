/-
The class of a based loop beside fixed strands is multiplicative in the loop.
-/
import Canon.Lemmas.LinkHomotopy.KernelSurjective
import Canon.Lemmas.LinkHomotopy.Markov.Route
import Canon.Lemmas.LinkHomotopy.Markov.Merge
import Canon.Lemmas.LinkHomotopy.Markov.Star

/-!
# Loops beside fixed strands

Fix the strands over the points other than `p i`, off the wall over a segment from `p i` to the
circle.  A loop at the middle of the vertical line over `p i` then gives a class.  For a product
of two loops, put the first loop on a new strand near `p i`, pull it below the others by a link
homotopy, and merge it again with the strand of the second along the wall: the class of the
product is the product of the classes, the class of the constant loop divided out in between.

## Main definitions and results

* `LinkHomotopy.loopInsert`: the class of a loop beside fixed strands.
* `LinkHomotopy.loopInsert_trans`: the product formula.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder)

noncomputable section

namespace Path

variable {X : Type*} [TopologicalSpace X] {S : Set X}

namespace HomotopicIn

variable {x₀ q₀ m q₁ o x₁ : X}

/-- A loop carried aside and back is the loop. -/
theorem collapse {r₀ : Path x₀ q₀} {s₁ : Path q₀ m} {τ : Path o m} {s₂ : Path m q₁}
    {T : Path q₁ x₁} {u : Path x₀ o} {a' : Path m m} {a : Path o o} {v : Path o x₁}
    (ha : a'.HomotopicIn S ((τ.symm.trans a).trans τ))
    (hu : (r₀.trans (s₁.trans τ.symm)).HomotopicIn S u)
    (hv : (τ.trans (s₂.trans T)).HomotopicIn S v) :
    (r₀.trans ((s₁.trans (a'.trans s₂)).trans T)).HomotopicIn S (u.trans (a.trans v)) := by
  obtain ⟨hr₀, hs₁τ⟩ := Path.mem_of_trans hu.mem_left
  obtain ⟨hs₁, hτ'⟩ := Path.mem_of_trans hs₁τ
  obtain ⟨hτ, hs₂T⟩ := Path.mem_of_trans hv.mem_left
  obtain ⟨hs₂, hT⟩ := Path.mem_of_trans hs₂T
  obtain ⟨hτa, -⟩ := Path.mem_of_trans ha.mem_right
  obtain ⟨-, haa⟩ := Path.mem_of_trans hτa
  have hτs₂ := Path.trans_mem hτ hs₂
  have haτs₂ := Path.trans_mem haa hτs₂
  have h1 : (s₁.trans (a'.trans s₂)).HomotopicIn S
      ((s₁.trans τ.symm).trans (a.trans (τ.trans s₂))) :=
    (Path.HomotopicIn.trans ((refl hs₁).hcomp ((ha.hcomp (refl hs₂)).trans
      ((assoc hτa hτ hs₂).trans (assoc hτ' haa hτs₂))))
      (assoc hs₁ hτ' haτs₂).symm)
  have h2 : ((s₁.trans (a'.trans s₂)).trans T).HomotopicIn S
      ((s₁.trans τ.symm).trans (a.trans (τ.trans (s₂.trans T)))) :=
    (h1.hcomp (refl hT)).trans ((assoc hs₁τ haτs₂ hT).trans ((refl hs₁τ).hcomp
      ((assoc haa hτs₂ hT).trans ((refl haa).hcomp (assoc hτ hs₂ hT)))))
  exact ((refl hr₀).hcomp h2).trans ((assoc hr₀ hs₁τ (Path.trans_mem haa hv.mem_left)).symm.trans
    (hu.hcomp ((refl haa).hcomp hv)))

end HomotopicIn

end Path

namespace LinkHomotopy

open LinkHomotopy.Star (base basePath column mem_column convex_column)

/-- The path up the line over `z`, round a loop in the middle and up again keeps to the open
interval of heights off its ends. -/
theorem upPath_height {z : ℂ} {a : Path ((z, 1 / 2) : ℂ × ℝ) (z, 1 / 2)}
    (ha : ∀ t, (a t).2 ∈ Ioo (0 : ℝ) 1) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ((Path.segment ((z, 0) : ℂ × ℝ) (z, 1 / 2)).trans
      (a.trans (Path.segment ((z, 1 / 2) : ℂ × ℝ) (z, 1))) t).2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨t0, t1⟩ := Config.coe_mem_Ioo h0 h1
  rw [Path.trans_apply]
  split_ifs
  · rw [segment_height]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [Path.trans_apply]
    split_ifs
    · exact ha _
    · rw [segment_height]
      exact ⟨by nlinarith, by nlinarith⟩

/-- A loop in the middle and the line: the points of the path. -/
theorem upPath_mem {z : ℂ} {a : Path ((z, 1 / 2) : ℂ × ℝ) (z, 1 / 2)} {A : Set (ℂ × ℝ)}
    (ha : ∀ t, a t ∈ A) (hz : ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆ A) (t : I) :
    (Path.segment ((z, 0) : ℂ × ℝ) (z, 1 / 2)).trans
      (a.trans (Path.segment ((z, 1 / 2) : ℂ × ℝ) (z, 1))) t ∈ A := by
  have hseg : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → ∀ s,
      Path.segment ((z, x) : ℂ × ℝ) (z, y) s ∈ A := fun x y hx hy s =>
    hz (Path.segment_mem_of_convex ((convex_singleton z).prod (convex_Icc 0 1))
      (show ((z, x) : ℂ × ℝ) ∈ ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 from ⟨rfl, hx⟩)
      (show ((z, y) : ℂ × ℝ) ∈ ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 from ⟨rfl, hy⟩) s)
  exact Path.trans_mem (hseg 0 (1 / 2) (by norm_num) (by norm_num))
    (Path.trans_mem ha (hseg (1 / 2) 1 (by norm_num) (by norm_num))) t

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)}
  {O : Config (centres (i.succAboveEmb.trans p))}

/-- The class of the strand round a loop at the middle of its line, beside fixed strands. -/
def loopInsert (O : Config (centres (i.succAboveEmb.trans p))) (a : Path (base p i) (base p i))
    (h : ∀ t, basePath i a t ∈ O.free) : ConfigClass p :=
  Config.insertClass (basePath i a) O h

/-- The strand round a loop is off the fixed strands if the loop is and the line is. -/
theorem basePath_mem_free {a : Path (base p i) (base p i)}
    (hO : ∀ j t, (O.path j t).1 ≠ centres p i) (ha : ∀ t, a t ∈ O.free) (t : I) :
    basePath i a t ∈ O.free :=
  upPath_mem ha (fun x hx => ⟨⟨by
    rw [mem_singleton_iff.1 hx.1]; exact Metric.ball_subset_closedBall (centres_mem_ball p i),
      hx.2⟩, fun j s e => hO j s (by rw [e]; exact hx.1)⟩) t

/-- Homotopic loops off the fixed strands have one class. -/
theorem loopInsert_congr {a b : Path (base p i) (base p i)}
    (hO : ∀ j t, (O.path j t).1 ≠ centres p i) (h : a.HomotopicIn O.free b) :
    loopInsert O a (basePath_mem_free hO h.mem_left) =
      loopInsert O b (basePath_mem_free hO h.mem_right) := by
  refine Config.insertClass_congr ?_
  have hc : column p i ⊆ O.free := fun x hx => ⟨Star.column_subset i hx,
    fun j s e => hO j s (by rw [e]; exact hx.1)⟩
  obtain ⟨m0, mb, m1⟩ := mem_column (p := p) i
  exact (Path.HomotopicIn.refl fun t =>
      hc (Path.segment_mem_of_convex (convex_column i) m0 mb t)).hcomp
    (h.hcomp (Path.HomotopicIn.refl fun t =>
      hc (Path.segment_mem_of_convex (convex_column i) mb m1 t)))

open Merge (points rest pathOne pathTwo wallRoute)

/-- Polygons for two loops, one moved to a nearby point, that do not meet. -/
theorem exists_apart {T : Set ℂ} (hT : IsOpen T) (hTc : Convex ℝ T) (hPT : centres p i ∈ T)
    (hT1 : ∀ z ∈ T, ‖z‖ < 1) (hTO : ∀ z ∈ T, ∀ j t, (O.path j t).1 ≠ z)
    {a b : Path (base p i) (base p i)} (ha : ∀ t, a t ∈ innerCylinder ∩ O.free)
    (hb : ∀ t, b t ∈ innerCylinder ∩ O.free) :
    ∃ (z : openDisc) (τ : Path (base p i) (((z : ℂ), 1 / 2) : ℂ × ℝ))
      (a' : Path (((z : ℂ), 1 / 2) : ℂ × ℝ) ((z : ℂ), 1 / 2))
      (b' : Path (base p i) (base p i)),
      (∀ j, z ≠ p j) ∧ (z : ℂ) ∈ T ∧ (∀ t, (τ t).1 ∈ T ∧ (τ t).2 = 1 / 2) ∧
      a'.HomotopicIn (innerCylinder ∩ O.free) ((τ.symm.trans a).trans τ) ∧
      b.HomotopicIn (innerCylinder ∩ O.free) b' ∧ (∀ t, (b' t).1 ≠ z) ∧
      (∀ t, (a' t).1 ≠ centres p i) ∧ ∀ s t, a' s ≠ b' t := by
  set P := centres p i
  have hTp : ∀ z ∈ T, ∀ j, z ≠ centres p (i.succAbove j) := fun z hz j e =>
    hTO z hz j 0 (by rw [Path.source]; exact e.symm)
  have hU := Config.isOpen_inner_free O
  have hsub : ∀ x ∈ innerCylinder ∩ O.free, x ∈ cylinder ∩ (innerCylinder ∩ O.free) :=
    fun x hx => ⟨innerCylinder_subset hx.1, hx⟩
  obtain ⟨l, -, -, hbl, -⟩ := exists_poly_disjoint hU b (fun t => hsub _ (hb t)) []
    (by simp [segmentUnion]) (by simp [segmentUnion])
  obtain ⟨Sb, hSb⟩ := exists_segments_poly (base p i) l (base p i)
  obtain ⟨z, hzT, hzS⟩ := exists_notMem_segmentUnion (E := ℂ)
    (by rw [Complex.finrank_real_complex]) ((P, P) :: Sb.map fun e => (e.1.1, e.2.1))
    (U := T) hT ⟨P, hPT⟩
  have hzP : z ≠ P := fun e => hzS (mem_segmentUnion.2 ⟨(P, P), by simp, by simp [e]⟩)
  have hproj : ∀ x ∈ segmentUnion Sb, x.1 ≠ z := fun x hx e => hzS <| by
    obtain ⟨⟨u, v⟩, hs, hm⟩ := mem_segmentUnion.1 hx
    exact mem_segmentUnion.2 ⟨(u.1, v.1),
      List.mem_cons_of_mem _ (List.mem_map.2 ⟨(u, v), hs, rfl⟩),
      e ▸ (Prod.segment_subset u v hm).1⟩
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨τ, hτT⟩ : ∃ τ : Path (base p i) ((z, 1 / 2) : ℂ × ℝ),
      ∀ t, (τ t).1 ∈ T ∧ (τ t).2 = 1 / 2 := by
    refine ⟨Path.segment _ _, fun t => ?_⟩
    have hm : Path.segment (base p i) ((z, 1 / 2) : ℂ × ℝ) t ∈
        segment ℝ (base p i) ((z, 1 / 2) : ℂ × ℝ) := by
      rw [← Path.range_segment]
      exact mem_range_self t
    obtain ⟨h1, h2⟩ := Prod.segment_subset _ _ hm
    exact ⟨hTc.segment_subset hPT hzT h1, by simpa [base, segment_same] using h2⟩
  have hτ : ∀ t, τ t ∈ innerCylinder ∩ O.free := fun t => by
    obtain ⟨h1, h2⟩ := hτT t
    exact ⟨⟨mem_ball_zero_iff.2 (hT1 _ h1), h2.symm ▸ hh⟩,
      ⟨mem_closedBall_zero_iff.2 (hT1 _ h1).le, h2.symm ▸ ⟨hh.1.le, hh.2.le⟩⟩,
      fun j s e => hTO _ h1 j s (congrArg Prod.fst e)⟩
  have hzU : ((z, 1 / 2) : ℂ × ℝ) ∉ segmentUnion (((P, (0 : ℝ)), (P, 1)) :: Sb) := fun h => by
    obtain ⟨⟨u, v⟩, hs, hm⟩ := mem_segmentUnion.1 h
    rcases List.mem_cons.1 hs with hs | hs
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact hzP (by simpa using (Prod.segment_subset _ _ hm).1)
    · exact hproj _ (mem_segmentUnion.2 ⟨(u, v), hs, hm⟩) rfl
  obtain ⟨m, -, -, ham, hmS⟩ := exists_poly_disjoint hU ((τ.symm.trans a).trans τ)
    (fun t => hsub _ (Path.trans_mem (Path.trans_mem (Path.symm_mem hτ) ha) hτ t))
    (((P, (0 : ℝ)), (P, 1)) :: Sb) hzU hzU
  refine ⟨⟨z, mem_ball_zero_iff.2 (hT1 z hzT)⟩, τ, _, _,
    Fin.forall_iff_succAbove i |>.2
      ⟨fun e => hzP (congrArg Subtype.val e), fun j e => hTp z hzT j (congrArg Subtype.val e)⟩,
    hzT, hτT, ham.symm.mono inter_subset_right, hbl.mono inter_subset_right,
    fun t => hproj _ (hSb (mem_range_self t)), fun t e => hmS t ?_, fun s t e => hmS s ?_⟩
  · refine mem_segmentUnion.2 ⟨_, List.mem_cons_self, ?_⟩
    rw [segment_eq_image]
    exact ⟨(poly _ m _ t).2, (ham.mem_right t).1.2,
      Prod.ext (by simp [e]; ring) (by simp)⟩
  · obtain ⟨se, hse, hm⟩ := mem_segmentUnion.1 (hSb (mem_range_self t))
    exact mem_segmentUnion.2 ⟨se, List.mem_cons_of_mem _ hse, e ▸ hm⟩

variable {z : openDisc} {hz : ∀ j, z ≠ p j}

/-- A strand beside a configuration is pulled below it. -/
theorem exists_below (C : Config (centres p)) (e ρ : Config (centres (points z hz)))
    (he : ∀ j, e.path ((0 : Fin (n + 2)).succAbove j) = C.path j)
    (hρ : ∀ j, ρ.path ((0 : Fin (n + 2)).succAbove j) = C.path j) :
    ∃ c' : Config (centres (points z hz)),
      (∀ j, j ≠ 0 → ∀ s : I, c'.path j s = (centres (points z hz) j, (s : ℝ))) ∧
      e.Homotopic (c'.stack ρ) := by
  obtain ⟨c', hc', hc's⟩ := Config.exists_others_straight
    (centres_mem_ball (points z hz)) 0
    ((centres_injective _).comp Fin.succAbove_right_injective) (c := e.stack ρ.reflect) (by
      have h : (e.stack ρ.reflect).restrict (Fin.succAbove 0) Fin.succAbove_right_injective =
          C.stack C.reflect := Config.ext fun j t => by
        show Config.stackPath e ρ.reflect (Fin.succAbove 0 j) t = Config.stackPath C C.reflect j t
        rw [Config.stackPath_apply, Config.stackPath_apply]
        simp only [Config.reflect, he, hρ]
        rfl
      rw [h]
      exact Config.stack_reflect_homotopic_straight (centres_mem_ball p) (centres_injective p) C)
  refine ⟨c', hc's, ConfigClass.mk_eq_mk_iff.1 ?_⟩
  rw [← ConfigClass.mk_mul_mk, ← ConfigClass.mk_eq_mk_iff.2 hc', ← ConfigClass.mk_mul_mk,
    show ConfigClass.mk ρ.reflect = (ConfigClass.mk ρ)⁻¹ from rfl, inv_mul_cancel_right]

variable {D : Config (centres (i.succAboveEmb.trans p))} {T W : Set ℂ}

/-- Over a convex neighbourhood and a wall off the strands, the way along the wall is the straight
way down. -/
theorem wallRoute_homotopicIn {w : ℂ} (hTc : Convex ℝ T) (hWc : Convex ℝ W)
    (hT : T ×ˢ Icc (0 : ℝ) 1 ⊆ D.free) (hW : W ×ˢ Icc (0 : ℝ) 1 ⊆ D.free)
    (hPT : centres p i ∈ T) (hzT : (z : ℂ) ∈ T) (hPW : centres p i ∈ W) (hwW : w ∈ W) :
    (wallRoute (p := p) i z w).HomotopicIn D.free
      (Path.segment (((z : ℂ), 1) : ℂ × ℝ) (centres p i, 0)) := by
  have cT := hTc.prod (convex_Icc (0 : ℝ) 1)
  have cW := hWc.prod (convex_Icc (0 : ℝ) 1)
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m : ∀ {S : Set ℂ} {x : ℂ} {h : ℝ}, x ∈ S → h ∈ Icc (0 : ℝ) 1 →
      ((x, h) : ℂ × ℝ) ∈ S ×ˢ Icc (0 : ℝ) 1 := fun hx hh => ⟨hx, hh⟩
  exact ((Path.HomotopicIn.refl fun t => hT (Path.segment_mem_of_convex cT (m hzT I1)
      (m hPT I1) t)).hcomp
    (Path.HomotopicIn.of_convex cW hW (q := Path.segment _ _)
      (Path.trans_mem (Path.segment_mem_of_convex cW (m hPW I1) (m hwW I1))
        (Path.trans_mem (Path.segment_mem_of_convex cW (m hwW I1) (m hwW I0))
          (Path.segment_mem_of_convex cW (m hwW I0) (m hPW I0))))
      (Path.segment_mem_of_convex cW (m hPW I1) (m hPW I0)))).trans
    (Path.HomotopicIn.of_convex cT hT
      (Path.trans_mem (Path.segment_mem_of_convex cT (m hzT I1) (m hPT I1))
        (Path.segment_mem_of_convex cT (m hPT I1) (m hPT I0)))
      (Path.segment_mem_of_convex cT (m hzT I1) (m hPT I0)))

/-- A new strand that follows a loop low down and then stands: its value. -/
theorem below_homotopicIn (hTc : Convex ℝ T) (hT : T ×ˢ Icc (0 : ℝ) 1 ⊆ D.free)
    (hlow : otherFree p i ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ D.free) (hPT : centres p i ∈ T)
    (hzT : (z : ℂ) ∈ T) (hTF : T ⊆ otherFree p i) {β : Path (z : ℂ) z}
    (hβ : ∀ t, β t ∈ otherFree p i) {Γ : Path (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1 / 2)}
    (hΓ : ∀ t, (Γ t).1 = β t ∧ (Γ t).2 ∈ Icc (0 : ℝ) (1 / 2))
    {us : Path (((z : ℂ), 1 / 2) : ℂ × ℝ) ((z : ℂ), 1)} (hus : ∀ t, us t ∈ T ×ˢ Icc (0 : ℝ) 1)
    {Tl : Path (((z : ℂ), 1) : ℂ × ℝ) (centres p i, 1)} (hTl : ∀ t, Tl t ∈ D.free)
    {lo : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1 / 2)}
    (hlo : ∀ t, (lo t).1 = ((Path.segment (centres p i) (z : ℂ)).trans
      (β.trans (Path.segment (z : ℂ) (centres p i)))) t ∧ (lo t).2 ∈ Icc (0 : ℝ) (1 / 2)) :
    ((Path.segment ((centres p i, 0) : ℂ × ℝ) ((z : ℂ), 0)).trans
      ((Γ.trans us).trans Tl)).HomotopicIn D.free
      (lo.trans ((Path.segment ((centres p i, 1 / 2) : ℂ × ℝ) ((z : ℂ), 1)).trans Tl)) := by
  have cT := hTc.prod (convex_Icc (0 : ℝ) 1)
  have hIc : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have m : ∀ {x : ℂ} {h : ℝ}, x ∈ T → h ∈ Icc (0 : ℝ) 1 →
      ((x, h) : ℂ × ℝ) ∈ T ×ˢ Icc (0 : ℝ) 1 := fun hx hh => ⟨hx, hh⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  let τ' : Path (((z : ℂ), 1 / 2) : ℂ × ℝ) (centres p i, 1 / 2) := Path.segment _ _
  let ρ' : Path ((centres p i, 1 / 2) : ℂ × ℝ) ((z : ℂ), 1) := Path.segment _ _
  have hτ' : ∀ t, τ' t ∈ T ×ˢ Icc (0 : ℝ) 1 :=
    Path.segment_mem_of_convex cT (m hzT (hIc hh)) (m hPT (hIc hh))
  have hρ' : ∀ t, ρ' t ∈ T ×ˢ Icc (0 : ℝ) 1 :=
    Path.segment_mem_of_convex cT (m hPT (hIc hh)) (m hzT h1)
  have hfst : ∀ {x y : ℂ} {h : ℝ}, h ∈ Icc (0 : ℝ) (1 / 2) → ∀ t,
      (Path.segment ((x, h) : ℂ × ℝ) (y, h) t).1 = Path.segment x y t ∧
        (Path.segment ((x, h) : ℂ × ℝ) (y, h) t).2 ∈ Icc (0 : ℝ) (1 / 2) := fun hh t => by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    refine ⟨by simp, ?_⟩
    simpa [← add_mul] using hh
  have hΓf : ∀ t, Γ t ∈ D.free := fun t => hlow ⟨(hΓ t).1 ▸ hβ t, (hΓ t).2⟩
  have hr : ∀ t, Path.segment ((centres p i, 0) : ℂ × ℝ) ((z : ℂ), 0) t ∈ D.free := fun t =>
    hT (Path.segment_mem_of_convex cT (m hPT (hIc h0)) (m hzT (hIc h0)) t)
  have husf : ∀ t, us t ∈ D.free := fun t => hT (hus t)
  have hτf : ∀ t, τ' t ∈ D.free := fun t => hT (hτ' t)
  have hρf : ∀ t, ρ' t ∈ D.free := fun t => hT (hρ' t)
  have hρTl := Path.trans_mem hρf hTl
  have htail : ((Γ.trans us).trans Tl).HomotopicIn D.free ((Γ.trans τ').trans (ρ'.trans Tl)) :=
    (Path.HomotopicIn.assoc hΓf husf hTl).trans (((Path.HomotopicIn.refl hΓf).hcomp
      (((Path.HomotopicIn.of_convex cT hT hus (Path.trans_mem hτ' hρ')).hcomp
        (Path.HomotopicIn.refl hTl)).trans (Path.HomotopicIn.assoc hτf hρf hTl))).trans
      (Path.HomotopicIn.assoc hΓf hτf hρTl).symm)
  refine (((Path.HomotopicIn.refl hr).hcomp htail).trans
    (Path.HomotopicIn.assoc hr (Path.trans_mem hΓf hτf) hρTl).symm).trans
    (Path.HomotopicIn.hcomp ?_ (Path.HomotopicIn.refl hρTl))
  let π := (Path.segment (centres p i) (z : ℂ)).trans
    (β.trans (Path.segment (z : ℂ) (centres p i)))
  have hπ : ∀ t, π t ∈ otherFree p i :=
    Path.trans_mem (fun t => hTF (Path.segment_mem_of_convex hTc hPT hzT t))
      (Path.trans_mem hβ fun t => hTF (Path.segment_mem_of_convex hTc hzT hPT t))
  have key : ∀ t, ((((Path.segment ((centres p i, 0) : ℂ × ℝ) ((z : ℂ), 0)).trans
      (Γ.trans τ')) t).1 = π t) ∧ (((Path.segment ((centres p i, 0) : ℂ × ℝ) ((z : ℂ), 0)).trans
      (Γ.trans τ')) t).2 ∈ Icc (0 : ℝ) (1 / 2) := fun t => by
    simp only [π, Path.trans_apply]
    split_ifs
    exacts [hfst h0 _, hΓ _, hfst hh _]
  exact (homotopicIn_of_fst (convex_Icc 0 (1 / 2)) (fun t => (key t).2) (fun t => (hlo t).2)
    (fun t => (key t).1) (fun t => (hlo t).1) (Path.HomotopicIn.refl hπ)).mono hlow

/-- A convex neighbourhood of the point in the disc off the other strands. -/
theorem exists_disc (hO : ∀ j t, (O.path j t).1 ≠ centres p i) :
    ∃ T : Set ℂ, IsOpen T ∧ Convex ℝ T ∧ centres p i ∈ T ∧ (∀ z ∈ T, ‖z‖ < 1) ∧
      ∀ z ∈ T, ∀ j t, (O.path j t).1 ≠ z := by
  let K : Set ℂ := ⋃ j, range fun t => (O.path j t).1
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (continuous_fst.comp (O.path j).continuous)).isClosed
  have hPK : centres p i ∈ Kᶜ := fun h => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 h
    exact hO j t e
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (hK.isOpen_compl.inter Metric.isOpen_ball) _ ⟨hPK, centres_mem_ball p i⟩
  exact ⟨_, Metric.isOpen_ball, convex_ball _ δ, Metric.mem_ball_self hδ,
    fun z hz => mem_ball_zero_iff.1 (hball hz).2,
    fun z hz j t e => (hball hz).1 (mem_iUnion.2 ⟨j, t, e⟩)⟩

/-- The configurations with the first loop on a new strand beside the second. -/
theorem exists_aside {w : ℂ} {T : Set ℂ} (hTo : IsOpen T) (hTc : Convex ℝ T)
    (hPT : centres p i ∈ T) (hT1 : ∀ z ∈ T, ‖z‖ < 1) (hTO : ∀ z ∈ T, ∀ j t, (O.path j t).1 ≠ z)
    (hw : ‖w‖ = 1) (hOW : ∀ j t, (O.path j t).1 ∉ segment ℝ (centres p i) w)
    {a b : Path (base p i) (base p i)} (ha : ∀ t, a t ∈ innerCylinder ∩ O.free)
    (hb : ∀ t, b t ∈ innerCylinder ∩ O.free) :
    ∃ (z : openDisc) (hz : ∀ j, z ≠ p j) (C : Config (centres p))
      (e ρ : Config (centres (points z hz))),
      (z : ℂ) ∈ T ∧ (C.path i).HomotopicIn O.free (basePath i b) ∧
      (∀ j, C.path (i.succAbove j) = O.path j) ∧
      (∀ j, e.path ((0 : Fin (n + 2)).succAbove j) = C.path j) ∧
      (∀ j, ρ.path ((0 : Fin (n + 2)).succAbove j) = C.path j) ∧
      ρ.path 0 = Path.segment (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1) ∧
      (pathOne i e).HomotopicIn O.free (basePath i a) ∧
      (pathTwo i w e).HomotopicIn O.free (basePath i (a.trans b)) := by
  set P := centres p i
  have hPW : P ∈ segment ℝ P w := left_mem_segment ℝ P w
  have hwW : w ∈ segment ℝ P w := right_mem_segment ℝ P w
  have hOP : ∀ j t, (O.path j t).1 ≠ P := fun j t e => hOW j t (e.symm ▸ hPW)
  obtain ⟨z, τ, a', b', hz, hzT, hτT, haa', hbb', hb'z, ha'P, ha'b'⟩ :=
    exists_apart hTo hTc hPT hT1 hTO ha hb
  have hTI : T ×ˢ Icc (0 : ℝ) 1 ⊆ O.free := fun x hx =>
    ⟨⟨mem_closedBall_zero_iff.2 (hT1 _ hx.1).le, hx.2⟩,
      fun j t e => hTO _ hx.1 j t (congrArg Prod.fst e)⟩
  have hWO : segment ℝ P w ×ˢ Icc (0 : ℝ) 1 ⊆ O.free := fun x hx =>
    ⟨⟨Merge.segment_subset_disc hw hx.1, hx.2⟩, fun j t e => hOW j t (e ▸ hx.1)⟩
  have cT := hTc.prod (convex_Icc (0 : ℝ) 1)
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Ih : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have m : ∀ {x : ℂ} {h : ℝ}, x ∈ T → h ∈ Icc (0 : ℝ) 1 →
      ((x, h) : ℂ × ℝ) ∈ T ×ˢ Icc (0 : ℝ) 1 := fun hx hh => ⟨hx, hh⟩
  have seg : ∀ {x y : ℂ × ℝ}, x ∈ T ×ˢ Icc (0 : ℝ) 1 → y ∈ T ×ˢ Icc (0 : ℝ) 1 →
      ∀ t, Path.segment x y t ∈ T ×ˢ Icc (0 : ℝ) 1 := fun hx hy =>
    Path.segment_mem_of_convex cT hx hy
  have hCh := upPath_height (a := b') fun t => (hbb'.mem_right t).1.2
  have hCfree := basePath_mem_free hOP fun t => (hbb'.mem_right t).2
  obtain ⟨C, hCi, hCj⟩ : ∃ C : Config (centres p),
      C.path i = basePath i b' ∧ ∀ j, C.path (i.succAbove j) = O.path j :=
    ⟨_, Config.insertFree_path_self hCfree hCh, Config.insertFree_path hCfree hCh⟩
  have hCmem : ∀ x, x ∈ O.free → x.1 ≠ P → (∀ t, b' t ≠ x) → x ∈ C.free :=
    fun x h1 h2 h3 => ⟨h1.1, Fin.forall_iff_succAbove i |>.2
      ⟨fun t e => by
        rw [hCi] at e
        rcases Star.basePath_mem (A := range b') (fun s => mem_range_self s) t with ⟨s, hs⟩ | h
        · exact h3 s (hs.trans e)
        · exact h2 (e ▸ h.1), fun j t e => h1.2 j t (by rwa [hCj] at e)⟩⟩
  have hline : ({(z : ℂ)} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆ C.free := fun x hx => by
    obtain ⟨e, hx2⟩ := hx
    rw [mem_singleton_iff] at e
    exact hCmem x (hTI ⟨e ▸ hzT, hx2⟩) (e.symm ▸ fun h => hz i (Subtype.ext h))
      fun t h => hb'z t (h ▸ e)
  have hR0 := upPath_mem (z := (z : ℂ)) (a := a') (A := C.free)
    (fun t => hCmem _ (haa'.mem_left t).2 (ha'P t) fun s e => ha'b' t s e.symm) hline
  have hR0h := upPath_height (a := a') fun t => (haa'.mem_left t).1.2
  have hvh : ∀ t, t ≠ 0 → t ≠ 1 →
      (Path.segment (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1) t).2 ∈ Ioo (0 : ℝ) 1 := fun t h0 h1 => by
    rw [segment_height]
    simpa using Config.coe_mem_Ioo h0 h1
  have hvz : ∀ t, Path.segment (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1) t ∈ C.free := fun t =>
    hline (Path.segment_mem_of_convex ((convex_singleton (z : ℂ)).prod (convex_Icc 0 1))
      (show (((z : ℂ), 0) : ℂ × ℝ) ∈ ({(z : ℂ)} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 from
        ⟨rfl, le_rfl, zero_le_one⟩)
      (show (((z : ℂ), 1) : ℂ × ℝ) ∈ ({(z : ℂ)} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 from
        ⟨rfl, zero_le_one, le_rfl⟩) t)
  obtain ⟨e, he0, hes⟩ : ∃ e : Config (centres (points z hz)),
      e.path 0 = (Path.segment (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1 / 2)).trans
        (a'.trans (Path.segment (((z : ℂ), 1 / 2) : ℂ × ℝ) ((z : ℂ), 1))) ∧
      ∀ j, e.path ((0 : Fin (n + 2)).succAbove j) = C.path j :=
    ⟨_, Config.insertFree_path_self (p := points z hz) (i := 0) hR0 hR0h,
      Config.insertFree_path (p := points z hz) (i := 0) hR0 hR0h⟩
  refine ⟨z, hz, C, e, _, hzT, ?_, hCj, hes,
    Config.insertFree_path (p := points z hz) (i := 0) hvz hvh,
    Config.insertFree_path_self (p := points z hz) (i := 0) hvz hvh, ?_, ?_⟩
  all_goals
    have hu : ∀ t, Path.segment ((P, 0) : ℂ × ℝ) (base p i) t ∈ T ×ˢ Icc (0 : ℝ) 1 :=
      seg (m hPT I0) (m hPT Ih)
    have hv : ∀ t, Path.segment (base p i) ((P, 1) : ℂ × ℝ) t ∈ O.free := fun t =>
      hTI (seg (m hPT Ih) (m hPT I1) t)
    have hτI : ∀ t, τ t ∈ T ×ˢ Icc (0 : ℝ) 1 := fun t => ⟨(hτT t).1, (hτT t).2.symm ▸ Ih⟩
    have hB : b'.HomotopicIn O.free b := hbb'.symm.mono fun x hx => hx.2
  · rw [hCi]
    exact (Path.HomotopicIn.refl fun t => hTI (hu t)).hcomp
      (hB.hcomp (Path.HomotopicIn.refl hv))
  all_goals
    have hconj : a'.HomotopicIn O.free ((τ.symm.trans a).trans τ) := haa'.mono fun x hx => hx.2
    have hs₂ : ∀ t, Path.segment (((z : ℂ), 1 / 2) : ℂ × ℝ) ((z : ℂ), 1) t ∈
        T ×ˢ Icc (0 : ℝ) 1 := seg (m hzT Ih) (m hzT I1)
    have hhead : ((Path.segment ((P, 0) : ℂ × ℝ) ((z : ℂ), 0)).trans
        ((Path.segment (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1 / 2)).trans τ.symm)).HomotopicIn
        O.free (Path.segment ((P, 0) : ℂ × ℝ) (base p i)) :=
      Path.HomotopicIn.of_convex cT hTI (Path.trans_mem (seg (m hPT I0) (m hzT I0))
        (Path.trans_mem (seg (m hzT I0) (m hzT Ih)) (Path.symm_mem hτI))) hu
  · rw [pathOne, he0]
    exact Path.HomotopicIn.collapse hconj hhead (Path.HomotopicIn.of_convex cT hTI
      (Path.trans_mem hτI (Path.trans_mem hs₂ (seg (m hzT I1) (m hPT I1))))
      (seg (m hPT Ih) (m hPT I1)))
  · have hei : e.path i.succ = basePath i b' := (hes i).trans hCi
    rw [pathTwo, he0, hei]
    have hdown := seg (m hzT I1) (m hPT I0)
    have hbv := Path.trans_mem hB.mem_left hv
    have hu' := fun t => hTI (hu t)
    have hT' : ((wallRoute (p := p) i z w).trans (basePath i b')).HomotopicIn O.free
        (((Path.segment (((z : ℂ), 1) : ℂ × ℝ) (P, 0)).trans
          (Path.segment ((P, 0) : ℂ × ℝ) (base p i))).trans
          (b'.trans (Path.segment (base p i) ((P, 1) : ℂ × ℝ)))) :=
      ((wallRoute_homotopicIn hTc (convex_segment P w) hTI hWO hPT hzT hPW hwW).hcomp
        (Path.HomotopicIn.refl hCfree)).trans
        (Path.HomotopicIn.assoc (fun t => hTI (hdown t)) hu' hbv).symm
    have hτf : ∀ t, τ t ∈ O.free := fun t => hTI (hτI t)
    have hs₂f := fun t => hTI (hs₂ t)
    have hdu := Path.trans_mem (fun t => hTI (hdown t)) hu'
    refine (Path.HomotopicIn.collapse hconj hhead
      (((Path.HomotopicIn.refl hτf).hcomp (((Path.HomotopicIn.refl hs₂f).hcomp hT').trans
        (Path.HomotopicIn.assoc hs₂f hdu hbv).symm)).trans
      ((Path.HomotopicIn.assoc hτf (Path.trans_mem hs₂f hdu) hbv).symm.trans
        (((Path.HomotopicIn.of_convex cT hTI (Path.trans_mem hτI (Path.trans_mem hs₂
          (Path.trans_mem hdown hu))) (q := Path.refl _)
          (fun _ => m hPT Ih)).hcomp (Path.HomotopicIn.refl hbv)).trans
          (Path.HomotopicIn.refl_trans hbv))))).trans
      ((Path.HomotopicIn.refl hu').hcomp ?_)
    exact (Path.HomotopicIn.assoc (fun t => (ha t).2) hB.mem_left hv).symm.trans
      (((Path.HomotopicIn.refl fun t => (ha t).2).hcomp hB).hcomp (Path.HomotopicIn.refl hv))

/-- The classes of the merged strands when the new strand has been pulled below. -/
theorem exists_below_values {w : ℂ} {T : Set ℂ} (hTc : Convex ℝ T) (hPT : centres p i ∈ T)
    (hzT : (z : ℂ) ∈ T) (hT1 : ∀ x ∈ T, ‖x‖ < 1) (hTO : ∀ x ∈ T, ∀ j t, (O.path j t).1 ≠ x)
    (hw : ‖w‖ = 1)
    (hO : ∀ j t, ‖(O.path j t).1‖ < 1 ∧ (O.path j t).1 ∉ segment ℝ (centres p i) w)
    (hPz : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) z)
    (hPw : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) w)
    {C : Config (centres p)} {c' ρ : Config (centres (points z hz))}
    (hCj : ∀ j, C.path (i.succAbove j) = O.path j)
    (hρs : ∀ j, ρ.path ((0 : Fin (n + 2)).succAbove j) = C.path j)
    (hρ0 : ρ.path 0 = Path.segment (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1))
    (hc's : ∀ j, j ≠ 0 → ∀ s : I, c'.path j s = (centres (points z hz) j, (s : ℝ)))
    (hC : ∀ t, C.path i t ∈ O.free) (h0 : ∀ t, basePath i (Path.refl (base p i)) t ∈ O.free) :
    ∃ (hX : ∀ j t, ‖((rest i (c'.stack ρ)).path j t).1‖ < 1) (x : ConfigClass p),
      Config.insertClass (pathOne i (c'.stack ρ)) (rest i (c'.stack ρ))
          (Merge.pathOne_mem hPz _) = x * loopInsert O (Path.refl _) h0 ∧
      Config.insertClass (pathTwo i w (c'.stack ρ)) (rest i (c'.stack ρ))
          (Merge.pathTwo_mem hw hPz hPw _ hX) = x * Config.insertClass (C.path i) O hC := by
  set P := centres p i
  have hTp : ∀ j, centres p (i.succAbove j) ∉ T := fun j h =>
    hTO _ h j 0 (by rw [Path.source]; rfl)
  have hTF : T ⊆ otherFree p i := fun x hx => ⟨mem_closedBall_zero_iff.2 (hT1 x hx).le, by
    rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact hTp j hx⟩
  let β : Path (z : ℂ) z := c'.horizontal 0
  have hβ : ∀ t, β t ∈ otherFree p i := fun t => by
    have h := c'.horizontal_mem (i := 0) (fun j hj t => congrArg Prod.fst (hc's j hj t)) t
    exact ⟨h.1, fun ⟨k, _, e⟩ => h.2 ⟨k.succ, Fin.succ_ne_zero k, e⟩⟩
  let π : Path P P := (Path.segment P (z : ℂ)).trans (β.trans (Path.segment (z : ℂ) P))
  have hπ : ∀ t, π t ∈ otherFree p i :=
    Path.trans_mem (fun t => hTF (Path.segment_mem_of_convex hTc hPT hzT t))
      (Path.trans_mem hβ fun t => hTF (Path.segment_mem_of_convex hTc hzT hPT t))
  obtain ⟨L, hLi, hLj⟩ : ∃ L : Config (centres p), (∀ t, L.path i t = (π t, (t : ℝ))) ∧
      ∀ j (t : I), L.path (i.succAbove j) t = (centres p (i.succAbove j), (t : ℝ)) :=
    ⟨_, loopConfig_path_self i π hπ,
      fun j => loopConfig_path_of_ne π hπ (Fin.succAbove_ne i j)⟩
  set Y := rest i (c'.stack ρ) with hY
  have hYp : ∀ k t,
      Y.path k t = Config.stackPath (straightConfig (i.succAboveEmb.trans p)) O k t := fun k t => by
    show Config.stackPath c' ρ ((0 : Fin (n + 2)).succAbove (i.succAbove k)) t = _
    rw [Config.stackPath_apply, Config.stackPath_apply]
    split_ifs with h
    · rw [hc's _ (Fin.succAbove_ne _ _)]
      rfl
    · rw [hρs, hCj]
      rfl
  have hYO : ∀ k t, (Y.path k t).1 = centres p (i.succAbove k) ∨
      ∃ s, (Y.path k t).1 = (O.path k s).1 := fun k t => by
    rw [hYp, Config.stackPath_apply]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  have hYn : ∀ k t, ‖(Y.path k t).1‖ < 1 := fun k t => by
    rcases hYO k t with h | ⟨s, h⟩ <;> rw [h]
    · exact mem_ball_zero_iff.1 (centres_mem_ball p _)
    · exact (hO k s).1
  have hTY : T ×ˢ Icc (0 : ℝ) 1 ⊆ Y.free := fun x hx =>
    ⟨⟨mem_closedBall_zero_iff.2 (hT1 _ hx.1).le, hx.2⟩, fun k t e => by
      rcases hYO k t with h | ⟨s, h⟩ <;> rw [e] at h
      · exact hTp k (h ▸ hx.1)
      · exact hTO _ hx.1 k s h.symm⟩
  have hWY : segment ℝ P w ×ˢ Icc (0 : ℝ) 1 ⊆ Y.free := fun x hx =>
    ⟨⟨Merge.segment_subset_disc hw hx.1, hx.2⟩, fun k t e => by
      rcases hYO k t with h | ⟨s, h⟩ <;> rw [e] at h
      · exact hPw k (h ▸ hx.1)
      · exact (hO k s).2 (h ▸ hx.1)⟩
  have hlow : otherFree p i ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ Y.free := fun x hx =>
    ⟨⟨hx.1.1, hx.2.1, hx.2.2.trans (by norm_num)⟩, fun k t e => by
      rw [hYp, Config.stackPath_apply] at e
      split_ifs at e with h
      · exact hx.1.2 ⟨_, Fin.succAbove_ne i k, congrArg Prod.fst e⟩
      · rcases eq_or_ne (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 h).le, t.2.2⟩⟩ : I) 1 with h' | h'
        · rw [h', Path.target] at e
          exact hx.1.2 ⟨_, Fin.succAbove_ne i k, congrArg Prod.fst e⟩
        · obtain ⟨u, -⟩ := O.height_mem k _ (fun h'' => h (by
            have : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val h''
            linarith)) h'
          have hu := congrArg Prod.snd e
          simp only [Config.upper, ContinuousMap.coe_mk] at hu
          linarith [hx.2.2]⟩
  have cT := hTc.prod (convex_Icc (0 : ℝ) 1)
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Ih : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have m : ∀ {x : ℂ} {h : ℝ}, x ∈ T → h ∈ Icc (0 : ℝ) 1 →
      ((x, h) : ℂ × ℝ) ∈ T ×ˢ Icc (0 : ℝ) 1 := fun hx hh => ⟨hx, hh⟩
  have seg : ∀ {x y : ℂ × ℝ}, x ∈ T ×ˢ Icc (0 : ℝ) 1 → y ∈ T ×ˢ Icc (0 : ℝ) 1 →
      ∀ t, Path.segment x y t ∈ T ×ˢ Icc (0 : ℝ) 1 := fun hx hy =>
    Path.segment_mem_of_convex cT hx hy
  obtain ⟨lo, hlo, hloL⟩ : ∃ lo : Path ((P, 0) : ℂ × ℝ) (P, 1 / 2),
      (∀ t, (lo t).1 = π t ∧ (lo t).2 ∈ Icc (0 : ℝ) (1 / 2)) ∧
      ∀ d : Config (centres p), ∀ up : Path ((P, 1 / 2) : ℂ × ℝ) (P, 1),
        (∀ t, up t = Config.upper (d.path i t)) →
        Config.stackPath L d i = lo.trans up := by
    refine ⟨((L.path i).map Config.lower.continuous).cast (by simp [Config.lower]; rfl)
      (by simp [Config.lower]; rfl), fun t => ?_, fun d up hup => ?_⟩
    · show (Config.lower (L.path i t)).1 = _ ∧ (Config.lower (L.path i t)).2 ∈ _
      rw [hLi]
      refine ⟨rfl, ?_⟩
      simp only [Config.lower, ContinuousMap.coe_mk]
      exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    · ext1; funext t
      rw [Config.stackPath_apply, Path.trans_apply]
      split_ifs
      exacts [rfl, (hup _).symm]
  have hlof : ∀ t, lo t ∈ Y.free := fun t => hlow ⟨(hlo t).1 ▸ hπ t, (hlo t).2⟩
  have hρ' := seg (m hPT Ih) (m hzT I1)
  have hupT : ∀ x : ℂ × ℝ, x.1 ∈ T → x.2 ∈ Icc (0 : ℝ) 1 →
      Config.upper x ∈ T ×ˢ Icc (0 : ℝ) 1 := fun x hx ⟨h2, h3⟩ => by
    refine ⟨hx, ?_⟩
    simp only [Config.upper, ContinuousMap.coe_mk]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨us, Γ, hΓeq, hΓ, husT⟩ : ∃ (us : Path (((z : ℂ), 1 / 2) : ℂ × ℝ) ((z : ℂ), 1))
      (Γ : Path (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1 / 2)),
      (c'.stack ρ).path 0 = Γ.trans us ∧
      (∀ t, (Γ t).1 = β t ∧ (Γ t).2 ∈ Icc (0 : ℝ) (1 / 2)) ∧
      ∀ t, us t ∈ T ×ˢ Icc (0 : ℝ) 1 := by
    refine ⟨((ρ.path 0).map Config.upper.continuous).cast (by simp [Config.upper]; rfl)
      (by simp [Config.upper]; exact ⟨rfl, by norm_num⟩),
      ((c'.path 0).map Config.lower.continuous).cast (by simp [Config.lower]; rfl)
      (by simp [Config.lower]; rfl), rfl, fun t => ⟨rfl, ?_⟩, fun t => ?_⟩
    · show (Config.lower (c'.path 0 t)).2 ∈ _
      obtain ⟨-, h2, h3⟩ := c'.mem 0 t
      simp only [Config.lower, ContinuousMap.coe_mk]
      exact ⟨by linarith, by linarith⟩
    · show Config.upper (ρ.path 0 t) ∈ _
      rw [hρ0]
      have hm : Path.segment (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1) t ∈
          segment ℝ (((z : ℂ), 0) : ℂ × ℝ) ((z : ℂ), 1) := by
        rw [← Path.range_segment]
        exact mem_range_self t
      obtain ⟨h1, h2⟩ := Prod.segment_subset _ _ hm
      simp only [segment_same, mem_singleton_iff] at h1
      have h3 := (convex_Icc (0 : ℝ) 1).segment_subset I0 I1 h2
      exact hupT _ (h1.symm ▸ hzT) h3
  have hstack : ∀ (d : Config (centres p)) (hd : ∀ j, d.path (i.succAbove j) = O.path j)
      (R : Path ((P, 0) : ℂ × ℝ) (P, 1)) (hR : ∀ t, R t ∈ Y.free) (hdi : ∀ t, d.path i t ∈ O.free),
      R.HomotopicIn Y.free (Config.stackPath L d i) →
      Config.insertClass (p := p) (i := i) R Y hR =
        ConfigClass.mk L * Config.insertClass (d.path i) O hdi := fun d hd R hR hdi h => by
    rw [← Config.mk_eq_insertClass d (fun t => rfl) (fun j t => by rw [hd]; rfl) hdi,
      ConfigClass.mk_mul_mk,
      Config.mk_eq_insertClass (L.stack d) (fun t => rfl) (fun j t => by
        show Config.stackPath L d (i.succAbove j) t = _
        rw [hYp, Config.stackPath_apply, Config.stackPath_apply, hd]
        split_ifs
        · rw [hLj]; rfl
        · rfl) h.mem_right]
    exact Config.insertClass_congr h
  refine ⟨hYn, ConfigClass.mk L, ?_, ?_⟩
  · obtain ⟨d, hdi, hdj⟩ : ∃ d : Config (centres p),
        d.path i = basePath i (Path.refl (base p i)) ∧
        ∀ j, d.path (i.succAbove j) = O.path j :=
      ⟨_, Config.insertFree_path_self h0
        (upPath_height (z := P) (a := Path.refl _) fun _ => by norm_num [base]),
        Config.insertFree_path h0
          (upPath_height (z := P) (a := Path.refl _) fun _ => by norm_num [base])⟩
    have hd0 : ∀ t, d.path i t ∈ O.free := hdi.symm ▸ h0
    have key := hstack d hdj (pathOne i (c'.stack ρ)) (Merge.pathOne_mem hPz _) hd0
    rw [show Config.insertClass (d.path i) O hd0 = loopInsert O (Path.refl _) h0 by
      simp only [loopInsert, hdi]] at key
    obtain ⟨up, hup, hupT'⟩ : ∃ up : Path ((P, 1 / 2) : ℂ × ℝ) (P, 1),
        (∀ t, up t = Config.upper (d.path i t)) ∧ ∀ t, up t ∈ T ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨((d.path i).map Config.upper.continuous).cast (by simp [Config.upper]; rfl)
        (by simp [Config.upper]; exact ⟨rfl, by norm_num⟩), fun t => rfl, fun t => ?_⟩
      show Config.upper (d.path i t) ∈ _
      rw [hdi]
      obtain ⟨h4, h5⟩ := upPath_mem (z := P) (a := Path.refl (base p i))
        (A := ({P} : Set ℂ) ×ˢ Icc (0 : ℝ) 1)
        (fun _ => ⟨rfl, show (base p i).2 ∈ _ by norm_num [base]⟩) subset_rfl t
      rw [mem_singleton_iff] at h4
      exact hupT _ (h4.symm ▸ hPT) h5
    refine key ?_
    rw [hloL d up hup, pathOne, hΓeq]
    exact (below_homotopicIn hTc hTY hlow hPT hzT hTF hβ hΓ husT
      (fun t => hTY (seg (m hzT I1) (m hPT I1) t)) hlo).trans
      ((Path.HomotopicIn.refl hlof).hcomp (Path.HomotopicIn.of_convex cT hTY
        (Path.trans_mem hρ' (seg (m hzT I1) (m hPT I1))) hupT'))
  · refine hstack C hCj _ _ hC ?_
    obtain ⟨lv, up, hup, hlv, hXi, hupf⟩ : ∃ (lv : Path ((P, 0) : ℂ × ℝ) (P, 1 / 2))
        (up : Path ((P, 1 / 2) : ℂ × ℝ) (P, 1)),
        (∀ t, up t = Config.upper (C.path i t)) ∧ (∀ t, lv t ∈ T ×ˢ Icc (0 : ℝ) 1) ∧
        (c'.stack ρ).path i.succ = lv.trans up ∧ ∀ t, up t ∈ Y.free := by
      have hρi : ρ.path i.succ = C.path i := hρs i
      have hup : ∀ u : Path ((P, 1 / 2) : ℂ × ℝ) (P, 1),
          (∀ t, u t = Config.upper (C.path i t)) → ∀ t, u t ∈ Y.free := fun u hu t => by
        obtain ⟨s, hs, hs'⟩ : ∃ s : I, (2 : ℝ) * s - 1 = t ∧ (1 : ℝ) / 2 ≤ s :=
          ⟨⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩, by show _ = _; ring,
            by show _ ≤ _; linarith [t.2.1]⟩
        have hs2 : (c'.stack ρ).path i.succ s = u t := by
          rw [hu]
          show Config.stackPath c' ρ i.succ s = _
          rw [Config.stackPath_apply]
          split_ifs with h
          · have h' : (s : ℝ) = 1 / 2 := le_antisymm h hs'
            have ht : t = 0 := Subtype.ext (by show (t : ℝ) = 0; rw [← hs, h']; norm_num)
            rw [hc's _ (Fin.succ_ne_zero i), ht, Path.source]
            refine Prod.ext rfl ?_
            simp [Config.lower, Config.upper, h']
          · rw [hρi]
            congr 2
            exact Subtype.ext hs
        rw [← hs2]
        exact Config.path_mem_free _ _ _ (fun j e => Fin.succAbove_ne i j
          (Fin.succ_injective _ e)) s
      refine ⟨((c'.path i.succ).map Config.lower.continuous).cast (by simp [Config.lower]; rfl)
        (by simp [Config.lower]; rfl), ((ρ.path i.succ).map Config.upper.continuous).cast
        (by simp [Config.upper]; rfl) (by simp [Config.upper]; exact ⟨rfl, by norm_num⟩),
        fun t => by rw [← hρi]; rfl, fun t => ?_, rfl, hup _ fun t => by rw [← hρi]; rfl⟩
      show Config.lower (c'.path i.succ t) ∈ _
      rw [hc's _ (Fin.succ_ne_zero i)]
      exact ⟨hPT, by simp [Config.lower]; linarith [t.2.1],
        by simp [Config.lower]; linarith [t.2.2]⟩
    rw [hloL C up hup, pathTwo, hΓeq, hXi]
    have hdown := seg (m hzT I1) (m hPT I0)
    have hlvf := fun t => hTY (hlv t)
    have hdf := fun t => hTY (hdown t)
    have hρf := fun t => hTY (hρ' t)
    have hrt := wallRoute_homotopicIn hTc (convex_segment P w) hTY hWY hPT hzT
      (left_mem_segment ℝ P w) (right_mem_segment ℝ P w)
    refine (below_homotopicIn hTc hTY hlow hPT hzT hTF hβ hΓ husT
      (Path.trans_mem hrt.mem_left (Path.trans_mem hlvf hupf)) hlo).trans
      ((Path.HomotopicIn.refl hlof).hcomp ?_)
    exact ((Path.HomotopicIn.refl hρf).hcomp ((hrt.hcomp (Path.HomotopicIn.refl
        (Path.trans_mem hlvf hupf))).trans (Path.HomotopicIn.assoc hdf hlvf hupf).symm)).trans
      ((Path.HomotopicIn.assoc hρf (Path.trans_mem hdf hlvf) hupf).symm.trans
        (((Path.HomotopicIn.of_convex cT hTY (Path.trans_mem hρ' (Path.trans_mem hdown hlv))
          (q := Path.refl _) (fun _ => m hPT Ih)).hcomp (Path.HomotopicIn.refl hupf)).trans
          (Path.HomotopicIn.refl_trans hupf)))

/-- The first of two loops is pulled below: the classes are one class times what is left. -/
theorem exists_loop_below {w : ℂ} (hw : ‖w‖ = 1)
    (hO : ∀ j t, ‖(O.path j t).1‖ < 1 ∧ (O.path j t).1 ∉ segment ℝ (centres p i) w)
    {a b : Path (base p i) (base p i)} (ha : ∀ t, a t ∈ innerCylinder ∩ O.free)
    (hb : ∀ t, b t ∈ innerCylinder ∩ O.free) (hab : ∀ t, basePath i (a.trans b) t ∈ O.free)
    (h1 : ∀ t, basePath i a t ∈ O.free) (h2 : ∀ t, basePath i b t ∈ O.free)
    (h0 : ∀ t, basePath i (Path.refl (base p i)) t ∈ O.free) :
    ∃ x : ConfigClass p, loopInsert O a h1 = x * loopInsert O (Path.refl _) h0 ∧
      loopInsert O (a.trans b) hab = x * loopInsert O b h2 := by
  obtain ⟨T, hTo, hTc, hPT, hT1, hTO⟩ := exists_disc (O := O) fun j t e =>
    (hO j t).2 (e.symm ▸ left_mem_segment ℝ _ w)
  obtain ⟨z, hz, C, e, ρ, hzT, hC, hCj, hes, hρs, hρ0, he1, he2⟩ :=
    exists_aside hTo hTc hPT hT1 hTO hw (fun j t => (hO j t).2) ha hb
  obtain ⟨c', hc's, heX⟩ := exists_below C e ρ hes hρs
  have hPz : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) z := fun j h =>
    hTO _ (hTc.segment_subset hPT hzT h) j 0 (by rw [Path.source]; rfl)
  have hPw : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) w := fun j h =>
    (hO j 0).2 (by rw [Path.source]; exact h)
  obtain ⟨hX, x, hx1, hx2⟩ :=
    exists_below_values hTc hPT hzT hT1 hTO hw hO hPz hPw hCj hρs hρ0 hc's hC.mem_left h0
  have hrest : rest i e = O := Config.ext fun k t => by
    show e.path ((0 : Fin (n + 2)).succAbove (i.succAbove k)) t = _
    rw [hes, hCj]; rfl
  have hen : ∀ k t, ‖((rest i e).path k t).1‖ < 1 := fun k t => by rw [hrest]; exact (hO k t).1
  obtain ⟨hone, htwo⟩ := Merge.insertClass_eq hw hPz hPw heX hen hX
  have transfer : ∀ D {R R'} (h : ∀ t, R t ∈ D.free) (h' : ∀ t, R' t ∈ O.free), D = O →
      R.HomotopicIn O.free R' →
      Config.insertClass (p := p) (i := i) R D h = Config.insertClass R' O h' := by
    rintro D R R' h h' rfl hR
    exact Config.insertClass_congr hR
  refine ⟨x, ?_, ?_⟩
  · rw [← hx1, ← hone]
    exact (transfer _ _ h1 hrest he1).symm
  · rw [show loopInsert O b h2 = Config.insertClass (C.path i) O hC.mem_left from
      (Config.insertClass_congr hC).symm, ← hx2, ← htwo]
    exact (transfer _ _ hab hrest he2).symm

/-- **The class of a product of loops beside fixed strands.** -/
theorem loopInsert_trans {w : ℂ} (hw : ‖w‖ = 1)
    (hO : ∀ j t, ‖(O.path j t).1‖ < 1 ∧ (O.path j t).1 ∉ segment ℝ (centres p i) w)
    {a b : Path (base p i) (base p i)} (ha : ∀ t, a t ∈ innerCylinder ∩ O.free)
    (hb : ∀ t, b t ∈ innerCylinder ∩ O.free) (hab : ∀ t, basePath i (a.trans b) t ∈ O.free)
    (h1 : ∀ t, basePath i a t ∈ O.free) (h2 : ∀ t, basePath i b t ∈ O.free)
    (h0 : ∀ t, basePath i (Path.refl (base p i)) t ∈ O.free) :
    loopInsert O (a.trans b) hab =
      loopInsert O a h1 * (loopInsert O (Path.refl _) h0)⁻¹ * loopInsert O b h2 := by
  obtain ⟨x, hx, hxb⟩ := exists_loop_below hw hO ha hb hab h1 h2 h0
  rw [hxb, hx, mul_inv_cancel_right]

end LinkHomotopy

end

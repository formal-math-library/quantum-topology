/-
The faces at the corners of a fingered twisted diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Regions
import Canon.Lemmas.BorderedFloer.CodeGluing.LoopCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Rows

/-!
# The faces at the new corners

A renamed old corner is in the stretch of its old region.  The other corners come in rows along
the faces, and one corner of each row is in a piece or in a part beside the finger.  So the marked
corners of the new code are those in the new region of the base point.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.exists_corner_image`: the old corners.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.fingerMarked_iff`: the marked corners.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.exists_corner_subset`: each region away
  from the base point has a corner.
-/

open Set Topology Metric Filter BorderedFloer BorderedFloer.GeometricTwist
  BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

section Names

variable {g m n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {R : ℕ}

/-- An end that is not a forward one is named like its corner. -/
theorem newEnd_eq_fingerCorner (s : TwistSite p₀ edge low P n) (hR : R ≤ n)
    {e : Fin m × ZMod 4} (hd : ∀ k ≤ n, e ≠ (s.pt k, s.dir k)) (h3 : e ≠ (p₀, 3)) :
    newEnd s R e = fingerCorner s R e := by
  rw [newEnd, fingerCorner, ← s.endImage_eq_cornerImage hd]
  rcases s.endImage_cases e with rfl | ⟨k, hk, hk', rfl⟩ | ⟨he, -⟩
  · exact absurd rfl h3
  · rw [s.endImage_left hk hk']
    by_cases hkR : k ≤ R
    · rw [fingerEnd_crossed s R hk hkR hR, outerCorner_copy s R hk hkR hR (.inr rfl)]
    · rw [fingerEnd_of_not s R, outerCorner_of_not s R] <;>
        exact fun h => hkR (place_copy s hk hk' ▸ h.2.1)
  · rw [he, fingerEnd_of_not s R (not_isCrossed_old s R _ _), outerCorner_of_not s R]
    simp

/-- The corner at a loop end has the name of the end after it, turned back. -/
theorem newEnd_sub_one_eq_fingerCorner (s : TwistSite p₀ edge low P n) {k : ℕ} (hk : k ≤ n)
    {j : ZMod 4} (hj : j = s.dir k ∨ j = s.dir k + 2)
    (h2 : ((s.pt k, j) : Fin m × ZMod 4) ≠ (p₀, 2)) :
    ((newEnd s R (s.pt k, j + 1)).1, (newEnd s R (s.pt k, j + 1)).2 - 1) =
      fingerCorner s R (s.pt k, j) := by
  rw [newEnd, fingerEnd_sub_one s R _ (endImage_ne_two s _), fingerCorner]
  congr 1
  rcases hj with rfl | rfl
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun e => h2 (by subst e; rw [s.pt_zero, s.dir_zero])
    rw [s.endImage_left hk1 hk, s.cornerImage_dir hk, s.fwd_of_pos hk1, add_sub_cancel_right]
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [s.pt_zero, s.dir_zero, show (2 : ZMod 4) + 2 = 0 from rfl, zero_add,
        s.endImage_of_ne, s.cornerImage_of_ne]
      · exact Prod.ext rfl (sub_self _)
      · exact fun e => absurd (Prod.ext_iff.1 e).2 (show (0 : ZMod 4) ≠ 2 by decide)
      · exact fun e => absurd (Prod.ext_iff.1 e).2 (show (0 : ZMod 4) ≠ 3 by decide)
      · exact fun i hi hi' => ⟨fun e => s.pt_ne hi hi' (Prod.ext_iff.1 e).1.symm,
          fun e => s.pt_ne hi hi' (Prod.ext_iff.1 e).1.symm⟩
      · exact fun e => absurd (Prod.ext_iff.1 e).2 (show (1 : ZMod 4) ≠ 3 by decide)
      · exact fun i hi hi' e => s.pt_ne hi hi' (Prod.ext_iff.1 e).1.symm
    · have hne : ∀ c c', c ≠ c' → ∀ i, 1 ≤ i → i ≤ n →
          ((s.pt k, s.dir k + c) : Fin m × ZMod 4) ≠ (s.pt i, s.dir i + c') := by
        intro c c' hcc i hi hi' e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
        obtain rfl := s.pt_injOn (mem_Iic.2 hk) (mem_Iic.2 hi') e1
        exact hcc (add_left_cancel e2)
      rw [add_assoc, s.endImage_of_ne (fun e => s.pt_ne hk1 hk (Prod.ext_iff.1 e).1)
        (hne _ 1 (by decide)), s.cornerImage_of_ne (fun e => s.pt_ne hk1 hk (Prod.ext_iff.1 e).1)
        (fun e => s.pt_ne hk1 hk (Prod.ext_iff.1 e).1)]
      · exact Prod.ext rfl (by simp only; rw [← add_assoc, add_sub_cancel_right])
      · refine fun i hi hi' => ⟨?_, hne _ 1 (by decide) i hi hi'⟩
        have := hne 2 0 (by decide) i hi hi'
        rwa [add_zero] at this

end Names

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g m n : ℕ} {bd : Set M} {φ : ℝ × ℝ → M}
  {C U : Set M} {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M}
  {w : ℝ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {R : ℕ} {θ : ℕ → ℝ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w} {η : ℝ} {r : Fin m → ℝ}
  {L : ℕ → ℂ → ℝ × ℝ} {c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ}

namespace IsSetting

variable (hS : IsSetting W a b l pt c z₀ s up θ R)
  (hC : IsCharts W c s hS.knots l η r L c')
include hS hC

/-- The new corners are connected and off the new curves. -/
theorem cornerSet_spec (d : Fin (m + n + (R + R)) × ZMod 4) :
    IsPreconnected (cornerSet (c' d.1) d.2) ∧
      cornerSet (c' d.1) d.2 ⊆ offCurves (C ∩ U) a b (movedLoops W hS.knots l) := by
  obtain ⟨ht, -, hx⟩ := hS.chart_spec hC d.1
  refine ⟨(Manifold3.convex_sector d.2).isPreconnected.image _
    (continuous_subtype_val.comp_continuousOn ((c' d.1).continuousOn_symm.mono
      (ht.symm ▸ Manifold3.sector_subset_ball d.2))), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have him := Manifold3.im_ne_zero_of_mem_sector hz
  have hre := Manifold3.re_ne_zero_of_mem_sector hz
  obtain ⟨hA, hB, hA₀, hB₀⟩ := hx z (Manifold3.sector_subset_ball _ hz)
  refine ⟨((c' d.1).symm z).2, fun hy => ?_⟩
  by_cases hp : d.1 = kept R (old n p₀)
  · rcases hy with hy | hy
    · exact (hA₀ hp hy).elim him hre
    · exact hB₀ hp hy
  · rw [if_neg hp] at hA hB
    exact hy.elim (fun hy => him (hA.1 hy)) fun hy => hre (hB.1 hy)

/-- A corner is in a region as soon as one of its points is. -/
theorem cornerSet_subset_iff {d : Fin (m + n + (R + R)) × ZMod 4} {x y : M}
    (hx : x ∈ cornerSet (c' d.1) d.2) :
    cornerSet (c' d.1) d.2 ⊆
        connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y ↔
      x ∈ connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y := by
  refine ⟨fun h => h hx, fun h => ?_⟩
  rw [connectedComponentIn_eq h]
  exact (hS.cornerSet_spec hC d).1.subset_connectedComponentIn hx (hS.cornerSet_spec hC d).2

/-- The corners of one face are in one region. -/
theorem cornerSet_faceNext_subset_iff (d : Fin (m + n + (R + R)) × ZMod 4) (y : M) :
    cornerSet (c' (faceNext (fingerEdge s R) d).1) (faceNext (fingerEdge s R) d).2 ⊆
        connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y ↔
      cornerSet (c' d.1) d.2 ⊆
        connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y := by
  obtain ⟨H, hH, -, -, -, -, -, hs⟩ := hS.hasArc_fingerEdge hC d
  obtain ⟨h₀, h₁, hoff⟩ := hs 1 ⟨one_pos, le_rfl⟩
  set X' := offCurves (C ∩ U) a b (movedLoops W hS.knots l)
  have hK : IsPreconnected ((fun t => H t 1) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hH.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
  have hmem : H 1 1 ∈ connectedComponentIn X' (H 0 1) :=
    hK.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      (image_subset_iff.2 hoff) ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  have hmem' : H 0 1 ∈ connectedComponentIn X' (H 0 1) :=
    mem_connectedComponentIn (hoff 0 (left_mem_Icc.2 zero_le_one))
  rw [faceNext,
    hS.cornerSet_subset_iff hC (d := ((fingerEdge s R d).1, (fingerEdge s R d).2 - 1)) h₁,
    hS.cornerSet_subset_iff hC (d := d) h₀]
  constructor <;> intro h
  · rwa [connectedComponentIn_eq h, ← connectedComponentIn_eq hmem]
  · rwa [connectedComponentIn_eq h]

/-- **The old corners.**  The stretch moves a point of an old corner into the renamed corner. -/
theorem exists_corner_image {e : Fin m × ZMod 4} (h2 : e ≠ (p₀, 2)) (h3 : e ≠ (p₀, 3)) :
    ∃ x ∈ cornerSet (c e.1) e.2, x ∈ offCurves (C ∩ U) a b l ∧
      stretchMap W n R θ x ∈
        cornerSet (c' (fingerCorner s R e).1) (fingerCorner s R e).2 := by
  obtain ⟨p, j⟩ := e
  by_cases hx : IsLoopEnd s (p, j)
  · obtain ⟨k, hk, hkj⟩ := hx
    obtain ⟨rfl, hj⟩ : p = s.pt k ∧ (j = s.dir k ∨ j = s.dir k + 2) := by
      rcases hkj with q | q <;> obtain ⟨q1, q2⟩ := Prod.ext_iff.1 q
      exacts [⟨q1, .inl q2⟩, ⟨q1, .inr q2⟩]
    have hy : ¬IsLoopEnd s (s.pt k, j + 1) := by
      rintro ⟨i, hi, q⟩
      obtain rfl : k = i := s.pt_injOn (mem_Iic.2 hk) (mem_Iic.2 hi)
        (by rcases q with q | q <;> exact (Prod.ext_iff.1 q).1)
      have key : ∀ a : ZMod 4, a + 1 ≠ a ∧ a + 1 ≠ a + 2 ∧ a + 2 + 1 ≠ a ∧ a + 2 + 1 ≠ a + 2 := by
        decide
      rcases q with q | q <;> have q2 := (Prod.ext_iff.1 q).2 <;> rcases hj with rfl | rfl
      exacts [(key _).1 q2, (key _).2.2.1 q2, (key _).2.1 q2, (key _).2.2.2 q2]
    set d' := edge (s.pt k, j + 1)
    have hd' : edge d' = (s.pt k, j + 1) := s.edge_edge _
    obtain ⟨-, -, H, hHc, -, hH1, -, -, ⟨ε, hε, hg⟩, hoff⟩ := hS.code.2.2.2.2.2.1 d'
    have hflip : MapsTo (fun q : ℝ × ℝ => (1 - q.1, q.2)) (Icc 0 1 ×ˢ Icc 0 1)
        (Icc 0 1 ×ˢ Icc 0 1) := fun q hq =>
      ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
    obtain ⟨δ, hδ, hδ1, -, -, hcor⟩ := hS.exists_moved_end hC
      (show ContinuousOn (fun q : ℝ × ℝ => H (1 - q.1) q.2) (Icc 0 1 ×ˢ Icc 0 1) from
        hHc.comp (Continuous.continuousOn (by fun_prop :
          Continuous fun q : ℝ × ℝ => (1 - q.1, q.2))) hflip)
      (p := s.pt k) (j := j + 1) (jc := j) hy (.inr (by simp))
      (by simpa [hd'] using hH1)
      ⟨ε, hε, fun t ht => by simpa [hd'] using hg (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
      (fun u hu => by simpa [faceNext, hd'] using (hoff u hu).2.1)
      fun t ht u hu => (hoff u hu).2.2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hu : δ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨H 1 (δ / 2), by simpa [faceNext, hd'] using (hoff _ hu).2.1,
      (hoff _ hu).2.2 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
    have := hcor (δ / 2) ⟨by linarith, by linarith⟩
    rw [← newEnd_sub_one_eq_fingerCorner s hk hj h2]
    simpa [sub_eq_add_neg] using this
  · obtain ⟨-, -, H, hHc, hH0, -, -, ⟨ε, hε, hg⟩, -, hoff⟩ := hS.code.2.2.2.2.2.1 (p, j)
    obtain ⟨δ, hδ, hδ1, -, -, hcor⟩ := hS.exists_moved_end hC
      (show ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1) from hHc)
      (p := p) (j := j) (jc := j) hx (.inl rfl) hH0
      ⟨ε, hε, hg⟩ (fun u hu => (hoff u hu).1) fun t ht u hu => (hoff u hu).2.2 t ht
    have hu : δ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨H 0 (δ / 2), (hoff _ hu).1, (hoff _ hu).2.2 0 ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [← newEnd_eq_fingerCorner s hS.le (fun k hk q => hx ⟨k, hk, .inl q⟩) h3]
    simpa using hcor (δ / 2) ⟨by linarith, by linarith⟩

variable (hRP : (s.pt R, s.dir R) ∈ P)
include hRP

/-- The renamed corners of the base point are those of the new region of the base point. -/
theorem fingerCorner_subset_iff {e : Fin m × ZMod 4} (h2 : e ≠ (p₀, 2)) (h3 : e ≠ (p₀, 3)) :
    cornerSet (c' (fingerCorner s R e).1) (fingerCorner s R e).2 ⊆
        connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l))
          (stretchMap W n R θ z₀) ↔ e ∈ P := by
  obtain ⟨x, hx, hxX, hΦ⟩ := hS.exists_corner_image hC h2 h3
  rw [hS.cornerSet_subset_iff hC hΦ, hS.region_base hC hRP,
    hS.stretchMap_mem_baseFace_iff hC hRP hxX]
  exact (mem_iff_of_mem_cornerSet hS.code e hx).symm

omit hRP in
/-- A corner with a quarter in a plane set has points in its image. -/
theorem exists_corner_mem {k : ℕ} {f : ℝ → ℝ} {q : Fin (m + n + (R + R))}
    (hq : IsHeight n s R θ k f q) (i : ℤ) (j : ZMod 4) {S : Set (ℝ × ℝ)} {p : ℝ → ℝ × ℝ}
    (hp : ∀ᶠ e in 𝓝[>] (0 : ℝ), p e ∈ S)
    (hloc : ∀ e : ℝ, 0 < e →
      toLocal (θ k) i f (p e) ∈ quarter j ∧ ‖toLocal (θ k) i f (p e)‖ ≤ e) :
    ∃ x ∈ strip W '' S, x ∈ cornerSet (c' q) (s.dir k + j) := by
  obtain ⟨δ, hδ, h⟩ := hS.strip_mem_cornerSet hC hq i
  obtain ⟨e, he, he'⟩ := (hp.and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨hj, hn⟩ := hloc e he'.1
  exact ⟨_, ⟨_, he, rfl⟩, (h (p e) j (hn.trans_lt he'.2)).1 hj⟩

/-- A corner with a point in a piece. -/
theorem not_subset_of_piece {d : Fin (m + n + (R + R)) × ZMod 4} {S : Set (ℝ × ℝ)}
    (hS' : S ∈ pieces n R θ) {x : M} (hxS : x ∈ strip W '' S)
    (hx : x ∈ cornerSet (c' d.1) d.2) :
    ¬cornerSet (c' d.1) d.2 ⊆
      connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l))
        (stretchMap W n R θ z₀) := by
  rw [hS.cornerSet_subset_iff hC hx, hS.region_base hC hRP]
  intro hb
  have e := hS.isFace_unique hC hRP (.inl rfl) (.inr (.inl ⟨S, hS', rfl⟩)) hb hxS
  have hz : stretchMap W n R θ z₀ ∈ strip W '' S :=
    e ▸ .inl ⟨z₀, mem_connectedComponentIn hS.base_mem, rfl⟩
  exact stretchMap_notMem_piece W hS.knots hS.straight hS.annulus_zero hS.disc hS.base_mem hS' hz

omit hRP in
/-- The first corner below the copy after the `k`th crossing is in that piece. -/
theorem exists_mem_lowerPiece {k : ℕ} (hk : k < n) :
    ∃ x ∈ strip W '' lowerPiece θ k,
      x ∈ cornerSet (c' (kept R (old n (s.pt k)))) (s.dir k) := by
  have := hS.exists_corner_mem hC (q := kept R (old n (s.pt k))) (f := fun _ => 0)
    ⟨hk.le, .inl ⟨rfl, rfl⟩⟩ 0 0 (p := fun e => (θ k + e, e))
    (hS.knots.eventually_lowerPiece hk) fun e he => by
      simp [toLocal, quarter, he, abs_of_pos he]
  simpa using this

omit hRP in
/-- A corner of the square beside the `k`th crossing of the finger is in it. -/
theorem exists_mem_squarePiece {k : ℕ} (hk : k < R) :
    ∃ x ∈ strip W '' squarePiece n R θ k,
      x ∈ cornerSet (c' (near s R (k + 1))) (s.dir (k + 1) + 2) :=
  hS.exists_corner_mem hC (q := near s R (k + 1)) (f := nearH n R θ)
    ⟨hk.trans_le hS.le, .inr (.inr ⟨Nat.succ_pos k, hk, .inr ⟨rfl, rfl⟩⟩)⟩ 1 2
    (p := fun e => (1 + (θ (k + 1) - e), nearH n R θ (θ (k + 1) - e) - e))
    (hS.knots.eventually_squarePiece hk) fun e he => by
      simp [toLocal, quarter, he, abs_of_pos he, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide]

omit hRP in
/-- The first corner inside the finger after the `k`th crossing is in the strip. -/
theorem exists_mem_stripPiece {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ R) :
    ∃ x ∈ strip W '' stripPiece n R θ k, x ∈ cornerSet (c' (near s R k)) (s.dir k) := by
  have := hS.exists_corner_mem hC (q := near s R k) (f := nearH n R θ)
    ⟨hk.trans hS.le, .inr (.inr ⟨hk1, hk, .inr ⟨rfl, rfl⟩⟩)⟩ 1 0
    (p := fun e => (1 + (θ k + e), nearH n R θ (θ k + e) + e))
    (hS.knots.eventually_stripPiece hk) fun e he => by
      simp [toLocal, quarter, he, abs_of_pos he]
  simpa using this

/-- The last row beside the copy is in the new region of the base point. -/
theorem besideCopy_subset :
    cornerSet (c' (besideCopy s R R).1) (besideCopy s R R).2 ⊆
      connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l))
        (stretchMap W n R θ z₀) := by
  obtain ⟨x, hxS, hx⟩ : ∃ x ∈ strip W '' squarePiece n R θ R,
      x ∈ cornerSet (c' (besideCopy s R R).1) (besideCopy s R R).2 := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · have := hS.exists_corner_mem hC (q := kept 0 (old n p₀)) (f := fun _ => 0) (k := 0)
        ⟨Nat.zero_le n, .inl ⟨by rw [s.pt_zero], rfl⟩⟩ 1 1 (p := fun e => (1 - e, e))
        hS.knots.eventually_squarePiece_root fun e he => by
          simp [toLocal, quarter, hS.knots.zero, he, abs_of_pos he,
            show (1 : ZMod 4) ≠ 0 by decide]
      rwa [besideCopy, s.copy_zero, s.fwd_zero, show (3 : ZMod 4) = 2 + 1 from rfl, ← s.dir_zero]
    · have := hS.exists_corner_mem hC (q := kept R (s.copy R)) (f := copyH) (k := R)
        ⟨hS.le, .inr (.inl ⟨hR, rfl, rfl⟩)⟩ 1 0
        (p := fun e => (1 + (θ R + e), copyH (θ R + e) + e))
        (hS.knots.eventually_squarePiece_tip hR) fun e he => by
          simp [toLocal, quarter, he, abs_of_pos he]
      rw [besideCopy, s.fwd_of_pos hR]
      simpa using this
  rw [hS.cornerSet_subset_iff hC hx, hS.region_base hC hRP]
  exact .inr (mem_iUnion₂.2 ⟨_, .inr (.inl rfl), hxS⟩)

/-- **The marked corners are those in the new region of the base point.** -/
theorem fingerMarked_iff (d : Fin (m + n + (R + R)) × ZMod 4) :
    d ∈ fingerMarked s R ↔ cornerSet (c' d.1) d.2 ⊆
      connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l))
        (stretchMap W n R θ z₀) := by
  set In : Fin (m + n + (R + R)) × ZMod 4 → Prop := fun x => cornerSet (c' x.1) x.2 ⊆
    connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l))
      (stretchMap W n R θ z₀) with hIn
  show _ ↔ In d
  have hR := hS.le
  have step : ∀ x y, faceNext (fingerEdge s R) x = y → (In y ↔ In x) := fun x y e =>
    e ▸ hS.cornerSet_faceNext_subset_iff hC x _
  have hnone : ∀ {x}, fingerSource s R x = none → ¬In x → (x ∈ fingerMarked s R ↔ In x) :=
    fun h h' => iff_of_false (fun hm => by
      obtain ⟨e, -, he⟩ := (mem_fingerMarked s R).1 hm
      simp [h] at he) h'
  have hsome : ∀ {x e}, fingerSource s R x = some e → (In x ↔ e ∈ P) →
      (x ∈ fingerMarked s R ↔ In x) := fun {x e} h h' => by
    rw [mem_fingerMarked, h']
    exact ⟨fun ⟨e', he', q⟩ => Option.some.inj (h.symm.trans q) ▸ he', fun he => ⟨e, he, h⟩⟩
  rcases corner_cases s R d hR with ⟨e, h2, h3, rfl⟩ | ⟨k, hk, hd⟩ | ⟨k, hk, hd⟩ |
    ⟨k, hk, hd⟩ | hd
  · exact hsome (fingerSource_fingerCorner s R h2 h3) (hS.fingerCorner_subset_iff hC hRP h2 h3)
  · -- below the copy
    obtain ⟨x, hxS, hx⟩ := hS.exists_mem_lowerPiece hC hk
    have h1 : ¬In (kept R (old n (s.pt k)), s.dir k) :=
      hS.not_subset_of_piece hC hRP (.inl (.inl ⟨k, hk, rfl⟩)) hxS hx
    have h2 := (step _ _ (faceNext_below_dir s R hR hk)).not.2 h1
    have h3 := (step _ _ (faceNext_below_one s R hR hk)).not.2 h2
    have h4 := (step _ _ (faceNext_below_two s R hR hk)).not.2 h3
    have hsrc : ∀ {q : Fin (m + n)} {j : ZMod 4}, s.kind (q, j) = Sum.inr k →
        fingerSource s R (kept R q, j) = none := fun h => by
      rw [fingerSource_kept]
      split_ifs <;> simp [h, hk]
    rcases hd with rfl | rfl | rfl | rfl
    exacts [hnone (hsrc (s.kind_dir hk.le)) h1, hnone (hsrc (s.kind_left hk.le)) h2,
      hnone (hsrc (s.kind_copy_two hk)) h3, hnone (hsrc (s.kind_fwd hk.le)) h4]
  · -- between the copy and the finger
    rcases hk.eq_or_lt with rfl | hk
    · have h1 : In (besideCopy s k k) := hS.besideCopy_subset hC hRP
      rcases hd with rfl | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, rfl⟩
      · exact hsome (fingerSource_besideCopy_last s _ hR) (iff_of_true h1 hRP)
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
      · refine hsome ?_ (iff_of_true ((step _ _ (faceNext_near_three s k h le_rfl)).1 h1) hRP)
        rw [fingerSource_near s _ h le_rfl, if_neg (fun e => TwistSite.add_ne_add_of_ne _
          (by decide) e.1), if_pos ⟨rfl, rfl⟩]
    obtain ⟨x, hxS, hx⟩ := hS.exists_mem_squarePiece hC hk
    have h3 : ¬In (near s R (k + 1), s.dir (k + 1) + 2) :=
      hS.not_subset_of_piece hC hRP (.inl (.inr ⟨k, hk, rfl⟩)) hxS hx
    have h2 := (step _ _ (faceNext_crossed s R hR (k := k + 1) (by omega) hk)).not.1 h3
    have h1 := (step _ _ (faceNext_besideCopy s R hR hk)).not.1 h2
    rcases hd with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · refine hnone ?_ h1
      rw [besideCopy, fingerSource_kept]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [if_pos ⟨by rw [s.copy_zero, s.fwd_zero], hk⟩]
      · rw [if_neg fun e => s.copy_ne_old hk1 (hk.le.trans hR) _ (Prod.ext_iff.1 e.1).1,
          place_copy s hk1 (hk.le.trans hR), if_pos ⟨hk1, hk.le, .inr ⟨s.fwd_of_pos hk1, hk⟩⟩]
    · refine hnone ?_ h2
      rw [fingerSource_kept, if_neg fun e => s.copy_ne_old (Nat.succ_pos k) (hk.trans_le hR) _
        (Prod.ext_iff.1 e.1).1, place_copy s (Nat.succ_pos k) (hk.trans_le hR),
        if_pos ⟨Nat.succ_pos k, hk, .inl rfl⟩]
    · refine hnone ?_ h3
      rw [fingerSource_near s R (Nat.succ_pos k) hk,
        if_neg fun e => TwistSite.add_ne_add_of_ne _ (by decide) e.1,
        if_neg fun e => TwistSite.add_ne_add_of_ne _ (by decide) e.1]
    · refine hnone ?_ ((step _ _ (faceNext_near_three s R h hk.le)).not.1 h1)
      rw [fingerSource_near s R h hk.le,
        if_neg fun e => TwistSite.add_ne_add_of_ne _ (by decide) e.1,
        if_neg fun e => hk.ne e.2]
  · -- inside the finger
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h0 : ((p₀, 0) : Fin m × ZMod 4) ≠ (p₀, 2) ∧ ((p₀, 0) : Fin m × ZMod 4) ≠ (p₀, 3) := by
        simp [show (0 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 4) ≠ 3 by decide]
      have e0 : inFinger s R 0 = fingerCorner s R (p₀, 0) := by
        rw [inFinger, near_zero, nearEnd_zero, fingerCorner,
          s.cornerImage_of_ne h0.1 h0.2 fun i hi hi' =>
            ⟨fun e => s.pt_ne hi hi' (Prod.ext_iff.1 e).1.symm,
              fun e => s.pt_ne hi hi' (Prod.ext_iff.1 e).1.symm⟩,
          outerCorner_of_not s R]
        simp
      have h1 : In (inFinger s R 0) := by
        rw [e0]
        exact (hS.fingerCorner_subset_iff hC hRP h0.1 h0.2).2 s.zero_mem
      rcases hd with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, -⟩
      · exact hsome (fingerSource_inFinger_zero s R) (iff_of_true h1 s.zero_mem)
      · refine hsome ?_ (iff_of_true ((step _ _ (faceNext_inFinger s R hR h)).2 h1) s.zero_mem)
        rw [fingerSource_near s R le_rfl h, if_pos ⟨rfl, rfl⟩]
      · refine hsome ?_ (iff_of_true ((step _ _ (faceNext_near_one s R (k := 1) le_rfl h)).2
          ((step _ _ (faceNext_inFinger s R hR h)).2 h1)) s.zero_mem)
        rw [fingerSource_far s R le_rfl h, if_neg, if_pos ⟨rfl, rfl⟩]
        exact fun e => e.elim (TwistSite.self_ne_add _ (by decide)).symm
          (TwistSite.add_ne_add_of_ne _ (by decide))
      · exact absurd h (by omega)
    obtain ⟨x, hxS, hx⟩ := hS.exists_mem_stripPiece hC hk1 hk
    have h1 : ¬In (inFinger s R k) := by
      rw [inFinger, nearEnd_of_pos s hk1]
      exact hS.not_subset_of_piece hC hRP (.inr ⟨k, ⟨hk1, hk⟩, rfl⟩) hxS hx
    rcases hd with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨-, rfl⟩
    · refine hnone ?_ h1
      rw [inFinger, nearEnd_of_pos s hk1, fingerSource_near s R hk1 hk,
        if_neg fun e => TwistSite.self_ne_add _ (by decide) e.1,
        if_neg fun e => TwistSite.self_ne_add _ (by decide) e.1]
    · refine hnone ?_ ((step _ _ (faceNext_inFinger s R hR h)).not.2 h1)
      rw [fingerSource_near s R (Nat.succ_pos k) h, if_neg fun e => by omega,
        if_neg fun e => TwistSite.add_ne_add_of_ne _ (by decide) e.1]
    · refine hnone ?_ ((step _ _ (faceNext_near_one s R (k := k + 1) (by omega) h)).not.2
        ((step _ _ (faceNext_inFinger s R hR h)).not.2 h1))
      rw [fingerSource_far s R (Nat.succ_pos k) h, if_neg, if_neg fun e => by omega]
      exact fun e => e.elim (TwistSite.self_ne_add _ (by decide)).symm
        (TwistSite.add_ne_add_of_ne _ (by decide))
    · refine hnone ?_ ((step _ _ (faceNext_far_three s R hk1 hk)).not.1 h1)
      rw [fingerSource_far s R hk1 hk, if_neg,
        if_neg fun e => TwistSite.add_ne_add_of_ne _ (by decide) e.1]
      exact fun e => e.elim (TwistSite.self_ne_add _ (by decide)).symm
        (TwistSite.add_ne_add_of_ne _ (by decide))
  · -- beside the root
    have hr := fingerSource_root s R
    have key : In (kept R (old n (s.pt n)), s.dir n) ↔ (p₀, 2) ∈ P := by
      rcases Nat.eq_zero_or_pos R with rfl | hR1
      · refine iff_of_true ((step _ (besideCopy s 0 0) ?_).1 (hS.besideCopy_subset hC hRP)) ?_
        · rw [faceNext, fingerEdge_kept, if_neg fun e => absurd e.2 (by omega),
            if_neg fun e => absurd e.2 (by omega), if_neg fun e => by
              have := e.2.1
              have := e.1
              omega,
            twistEdge_last, fingerEnd_of_not s 0 (not_isCrossed_old s 0 _ _), besideCopy,
            s.copy_zero, s.fwd_zero]
          rfl
        · rwa [s.pt_zero, s.dir_zero] at hRP
      · replace hR1 : 1 ≤ R := hR1
        have hb : faceNext edge (p₀, 2) = (s.pt 1, s.dir 1 + 1) := by
          have := s.faceNext_old_dir (Nat.zero_le n)
          rwa [s.pt_zero, s.dir_zero] at this
        have hne := s.pt_ne_extra le_rfl (hR1.trans hR) (s.dir 1 + 1)
        have t1 : faceNext (fingerEdge s R) (kept R (old n (s.pt n)), s.dir n) =
            fingerCorner s R (s.pt 1, s.dir 1 + 1) := by
          rw [fingerCorner_left s R le_rfl hR1 hR, faceNext, fingerEdge_kept, if_pos ⟨rfl, hR1⟩,
            add_sub_assoc]
          rfl
        rw [← step _ _ t1, show In _ ↔ _ from hS.fingerCorner_subset_iff hC hRP (hne _) (hne _),
          ← hb, s.faceNext_mem_iff]
    rcases hd with rfl | rfl
    · exact hsome hr.1 key
    · refine hsome hr.2 ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have e : ((kept R (s.copy 0), s.fwd 0 - 1) : Fin (m + 0 + (R + R)) × ZMod 4) =
            (kept R (old 0 (s.pt 0)), s.dir 0) := by
          rw [s.copy_zero, s.fwd_zero, s.pt_zero, s.dir_zero]
          rfl
        rw [e]
        exact key
      · rw [← step _ _ (faceNext_below_three s R hR hn le_rfl)]
        exact key

/-- **Each region away from the base point has a corner.** -/
theorem exists_corner_subset
    (hreg : ∀ x ∈ offCurves (C ∩ U) a b l,
      z₀ ∉ connectedComponentIn (offCurves (C ∩ U) a b l) x →
        ∃ d : Fin m × ZMod 4,
          cornerSet (c d.1) d.2 ⊆ connectedComponentIn (offCurves (C ∩ U) a b l) x)
    {y : M} (hy : y ∈ offCurves (C ∩ U) a b (movedLoops W hS.knots l))
    (hz : stretchMap W n R θ z₀ ∉
      connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y) :
    ∃ d : Fin (m + n + (R + R)) × ZMod 4, cornerSet (c' d.1) d.2 ⊆
      connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y := by
  obtain ⟨B, hB, hyB⟩ := hS.exists_isFace hy
  have hreg' := hS.region_eq hC hRP hB hyB
  have finish : ∀ d x, x ∈ cornerSet (c' (Prod.fst d)) (Prod.snd d) → x ∈ B →
      ∃ d : Fin (m + n + (R + R)) × ZMod 4, cornerSet (c' d.1) d.2 ⊆
        connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y :=
    fun d x hx hxB => ⟨d, (hS.cornerSet_subset_iff hC hx).2 (hreg' ▸ hxB)⟩
  rcases hB with rfl | ⟨S, hS', rfl⟩ | ⟨x, hx, hzx, rfl⟩
  · exact absurd (hreg' ▸ .inl ⟨z₀, mem_connectedComponentIn hS.base_mem, rfl⟩) hz
  · rcases hS' with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, ⟨hk1, hk⟩, rfl⟩
    · obtain ⟨v, hv, hv'⟩ := hS.exists_mem_lowerPiece hC hk
      exact finish (_, _) v hv' hv
    · obtain ⟨v, hv, hv'⟩ := hS.exists_mem_squarePiece hC hk
      exact finish (_, _) v hv' hv
    · obtain ⟨v, hv, hv'⟩ := hS.exists_mem_stripPiece hC hk1 hk
      exact finish (_, _) v hv' hv
  · set Q := connectedComponentIn (offCurves (C ∩ U) a b l) x
    obtain ⟨d, hd⟩ := hreg x hx hzx
    have hface : ∀ e, cornerSet (c e.1) e.2 ⊆ Q ↔
        cornerSet (c (faceNext edge e).1) (faceNext edge e).2 ⊆ Q := by
      intro e
      obtain ⟨-, -, H, hH, -, -, -, -, -, hs⟩ := hS.code.2.2.2.2.2.1 e
      obtain ⟨h₀, h₁, hoff⟩ := hs 1 ⟨one_pos, le_rfl⟩
      have hK : IsPreconnected ((fun t => H t 1) '' Icc 0 1) :=
        isPreconnected_Icc.image _ (hH.comp (continuousOn_id.prodMk continuousOn_const)
          fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, H t 1 ∈ Q → H u 1 ∈ Q := by
        intro t ht u hu h
        rw [show Q = connectedComponentIn (offCurves (C ∩ U) a b l) (H t 1) from
          connectedComponentIn_eq h]
        exact hK.subset_connectedComponentIn ⟨t, ht, rfl⟩ (image_subset_iff.2 hoff) ⟨u, hu, rfl⟩
      have hiff : ∀ e' v, v ∈ cornerSet (c (Prod.fst e')) (Prod.snd e') →
          (cornerSet (c e'.1) e'.2 ⊆ Q ↔ v ∈ Q) := fun e' v hv => ⟨fun h => h hv, fun h => by
        rw [show Q = connectedComponentIn (offCurves (C ∩ U) a b l) v from
          connectedComponentIn_eq h]
        exact (isPreconnected_cornerSet hS.code e').subset_connectedComponentIn hv
          (cornerSet_subset_diff hS.code e')⟩
      rw [hiff e _ h₀, hiff _ _ h₁]
      exact ⟨hmem 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one),
        hmem 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)⟩
    obtain ⟨e, h2, h3, he⟩ : ∃ e, e ≠ (p₀, 2) ∧ e ≠ (p₀, 3) ∧ cornerSet (c e.1) e.2 ⊆ Q := by
      by_cases q2 : d = (p₀, 2) ∨ d = (p₀, 3)
      · have hback : cornerSet (c p₀) 2 ⊆ Q →
            ∃ e, e ≠ (p₀, 2) ∧ e ≠ (p₀, 3) ∧ cornerSet (c e.1) e.2 ⊆ Q := fun h => by
          have hne := (hS.code.2.2.2.2.2.1 (p₀, 3)).2.1
          have hnl : ¬IsLoopEnd s (edge (p₀, 3)) := fun q => by
            have q' := isLoopEnd_edge s q
            rw [s.edge_edge] at q'
            obtain ⟨i, hi, q | q⟩ := q' <;> obtain ⟨q1, q2⟩ := Prod.ext_iff.1 q <;>
              obtain rfl : i = 0 := by
                by_contra hne
                exact s.pt_ne (Nat.pos_of_ne_zero hne) hi q1.symm
            all_goals
              simp [s.dir_zero] at q2
              revert q2
              decide
          refine ⟨edge (p₀, 3), fun q => hnl (q ▸ ⟨0, Nat.zero_le n, .inl ?_⟩), hne, (hface _).2 ?_⟩
          · rw [s.pt_zero, s.dir_zero]
          · rw [faceNext, s.edge_edge]
            exact h
        rcases q2 with rfl | rfl
        · exact hback hd
        · rw [← s.faceNext_old_last, ← hface] at hd
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · rw [s.pt_zero, s.dir_zero] at hd
            exact hback hd
          · exact ⟨(s.pt n, s.dir n), s.pt_ne_extra hn le_rfl _ _, s.pt_ne_extra hn le_rfl _ _, hd⟩
      · push Not at q2
        exact ⟨d, q2.1, q2.2, hd⟩
    obtain ⟨v, hv, -, hΦ⟩ := hS.exists_corner_image hC h2 h3
    exact finish _ _ hΦ ⟨v, he hv, rfl⟩

end IsSetting

end FloerTheory.BorderedUniqueness.FingerDrawing

end

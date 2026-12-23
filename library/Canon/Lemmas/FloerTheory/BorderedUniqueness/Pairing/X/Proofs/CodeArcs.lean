/-
The pushed arcs of the capped diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Arcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.Regions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.PushedReturn
import Canon.Lemmas.FloerTheory.DiagonalPiece.Corners

/-!
# The arcs of the capped diagram

An arc of the picture away from the crossing of the axes and an arc of the diagram away from the
puncture are carried to their side of the sewn surface, the latter reflected.  The others are
joined across the band of the seam, an arc of the diagram from the puncture back to itself by two
strips.

## Main results

* `FloerTheory.BorderedUniqueness.cappedArc`: the arcs.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle HeegaardFloer FloerTheory.DiagonalPiece
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-! ### Rays -/

/-- A ray lies on an axis. -/
theorem ray_im_or_re (r : ℝ) (k : ZMod 4) :
    ((r : ℂ) * Complex.I ^ k.val).im = 0 ∨ ((r : ℂ) * Complex.I ^ k.val).re = 0 := by
  rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl <;>
    simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ]

/-- A point of an axis other than the origin is on a ray. -/
theorem exists_ray_of_im_or_re {z : ℂ} (hz : z ≠ 0) (h : z.im = 0 ∨ z.re = 0) :
    ∃ k : ZMod 4, z = (‖z‖ : ℂ) * Complex.I ^ k.val := by
  rcases h with h | h
  · rcases lt_or_gt_of_ne (fun e : z.re = 0 => hz (Complex.ext e h)) with e | e
    · refine ⟨2, ?_⟩
      rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq, ← Complex.abs_re_eq_norm.2 h,
        abs_of_neg e]
      apply Complex.ext <;> simp [h]
    · refine ⟨0, ?_⟩
      rw [← Complex.abs_re_eq_norm.2 h, abs_of_pos e]
      apply Complex.ext <;> simp [h]
  · rcases lt_or_gt_of_ne (fun e : z.im = 0 => hz (Complex.ext h e)) with e | e
    · refine ⟨3, ?_⟩
      rw [show (3 : ZMod 4).val = 3 from rfl, Complex.I_pow_three, ← Complex.abs_im_eq_norm.2 h,
        abs_of_neg e]
      apply Complex.ext <;> simp [h]
    · refine ⟨1, ?_⟩
      rw [show (1 : ZMod 4).val = 1 from rfl, pow_one, ← Complex.abs_im_eq_norm.2 h,
        abs_of_pos e]
      apply Complex.ext <;> simp [h]

/-- The directions of the ends are those on the axes. -/
theorem exists_eq_endDir_iff (u : Circle) :
    (∃ k, u = endDir k) ↔ ((u : ℂ).im = 0 ∨ (u : ℂ).re = 0) := by
  constructor
  · rintro ⟨k, rfl⟩
    simpa [coe_endDir] using ray_im_or_re 1 k
  · intro h
    obtain ⟨k, hk⟩ := exists_ray_of_im_or_re u.coe_ne_zero h
    exact ⟨k, Circle.ext (hk.trans (by simp [coe_endDir, Circle.norm_coe]))⟩

/-- A point of the band on an axis. -/
theorem half_mul_axis_iff {r : ℝ} (hr : r ≠ 0) (u : Circle) :
    (((r : ℂ) * u / 2).im = 0 ∨ ((r : ℂ) * u / 2).re = 0) ↔ ∃ k, u = endDir k := by
  rw [exists_eq_endDir_iff]
  simp [hr]

/-- A point of the band is in the disc and off the centre. -/
theorem half_mul_mem {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (u : Circle) :
    (r : ℂ) * u / 2 ∈ ball (0 : ℂ) 1 ∧ (r : ℂ) * u / 2 ≠ 0 := by
  refine ⟨?_, by simp [hr.1.ne', u.coe_ne_zero]⟩
  simp [abs_of_pos hr.1, Circle.norm_coe]
  linarith [hr.2]

/-! ### The two charts at the seam and the arcs of the two sides -/

section Sides

variable {X : Type*} [TopologicalSpace X] {S : Set X} {φ : ℝ × ℝ → X}

/-- A point of the chart is on the curves of the picture exactly on the axes. -/
theorem chartMap_mem_pictureCurves_iff {P : PicturePoint} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    chartMap P z ∈ pictureCurves ↔ z.im = 0 ∨ z.re = 0 := by
  simp only [pictureCurves, mem_iUnion, chartMap_mem_curveLine_iff hz]
  exact ⟨fun ⟨_, h⟩ => h.imp And.right And.right,
    fun h => h.elim (fun e => ⟨_, .inl ⟨rfl, e⟩⟩) fun e => ⟨_, .inr ⟨rfl, e⟩⟩⟩

/-- The curves of the picture hold with a point all its translates. -/
theorem mem_pictureCurves_of_translate {x y : ℝ × ℝ} (h : IsTranslate x y)
    (hy : y ∈ pictureCurves) : x ∈ pictureCurves :=
  let ⟨κ, hκ⟩ := mem_iUnion.1 hy
  mem_iUnion.2 ⟨κ, mem_curveLine_of_translate h hκ⟩

/-- The chart at the crossing of the axes. -/
theorem axesChart_mem_iff (hφ : IsBorderedStructure S φ) {c : OpenPartialHomeomorph S ℂ}
    (hc : ∀ z ∈ ball (0 : ℂ) 1, ((c.symm z : S) : X) = φ (chartMap (Sum.inr 1) z))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (((c.symm z : S) : X) ∈ φ '' pictureCurves ↔ z.im = 0 ∨ z.re = 0) ∧
      (z ≠ 0 → ((c.symm z : S) : X) ∉ range fun P : PicturePoint => φ (chartMap P 0)) := by
  rw [hc z hz]
  refine ⟨(apply_mem_image_iff hφ (fun _ _ h => mem_pictureCurves_of_translate h) _).trans
    (chartMap_mem_pictureCurves_iff hz), ?_⟩
  rintro hne ⟨P, hP⟩
  have ht := ((apply_eq_iff_isTranslate hφ _ _).1 hP).symm
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 := (chartMap_mem_curveLine_iff hz _).1 (mem_curveLine_of_translate ht
    ((chartMap_mem_curveLine_iff (P := P) h0 _).2 (.inl ⟨rfl, rfl⟩)))
  have h2 := (chartMap_mem_curveLine_iff hz _).1 (mem_curveLine_of_translate ht
    ((chartMap_mem_curveLine_iff (P := P) h0 _).2 (.inr ⟨rfl, rfl⟩)))
  have hcurve : ∀ R : PicturePoint, curveOf R false ≠ curveOf R true := by decide
  rcases h1 with ⟨e₁, h1⟩ | ⟨e₁, h1⟩ <;> rcases h2 with ⟨e₂, h2⟩ | ⟨e₂, h2⟩
  · exact hcurve P (e₁.trans e₂.symm)
  · exact hne (Complex.ext h2 h1)
  · exact hne (Complex.ext h1 h2)
  · exact hcurve P (e₁.trans e₂.symm)

/-- An arc of the picture on the boundary. -/
theorem exists_boundaryArc (hφ : IsBorderedStructure S φ) {P Q : PicturePoint} {k k' : ZMod 4}
    (he : pointEdge P k = (Q, k')) {c c' : OpenPartialHomeomorph S ℂ}
    (hc : ∀ z ∈ ball (0 : ℂ) 1, ((c.symm z : S) : X) = φ (chartMap P z))
    (hc' : ∀ z ∈ ball (0 : ℂ) 1, ((c'.symm z : S) : X) = φ (chartMap Q z)) :
    ∃ g, IsPushedArc (φ '' pictureCurves) (range fun R : PicturePoint => φ (chartMap R 0))
      c k c' k' g := by
  obtain ⟨h, hcont, h0, h1, hin, hr, hr', hoff⟩ := exists_pictureArc P k
  simp only [he] at h1 hr' hoff
  exact ⟨_, isPushedArc_image hφ (fun _ _ h => mem_pictureCurves_of_translate h) hc hc' hcont h0
    h1 (fun t ht => ⟨(hin t ht).1, fun ⟨R, hR⟩ =>
      (hin t ht).2 R ((apply_eq_iff_isTranslate hφ _ _).1 hR.symm)⟩) hr hr' hoff⟩

variable {g m : ℕ} {a : Fin g → Circle → X} {b : Fin (g + 1) → Circle → X}
  {l : Fin 2 → Circle → X} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P₀ : Finset (Fin m × ZMod 4)}
  {pt : Fin m → X} {c : Fin m → OpenPartialHomeomorph S ℂ} {w₀ : X}
  (h₀ : IsBorderedCodeAt S a b l p₀ edge low up P₀ pt c w₀)

include h₀

/-- The chart of a code at its extra point. -/
theorem extraChart_mem_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((((c p₀).symm z : S) : X) ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j) ↔
        z.im = 0 ∨ z.re = 0) ∧ (z ≠ 0 → (((c p₀).symm z : S) : X) ∉ range pt) := by
  obtain ⟨⟨hinj, hp₀, -, hrange⟩, -, hchart, -⟩ := h₀
  obtain ⟨htarget, hc0, hc⟩ := hchart p₀
  obtain ⟨h1, h2, h3, h4⟩ := hc z hz
  rw [if_pos rfl] at h1 h2
  refine ⟨⟨fun h => h.elim (h3 rfl) fun h => absurd h (h4 rfl), fun h => .inl (.inr
    (h.elim (fun e => mem_iUnion.2 ⟨0, h1.2 e⟩) fun e => mem_iUnion.2 ⟨1, h2.2 e⟩))⟩, ?_⟩
  rintro hne ⟨p, hp⟩
  by_cases e : p = p₀
  · subst e
    exact hne ((c p).symm.injOn (htarget.symm.subset hz)
      (htarget.symm.subset (mem_ball_self one_pos)) (Subtype.ext (hp.symm.trans hc0.symm)))
  · rcases (hrange (pt p)).1 ⟨p, rfl⟩ with e' | e'
    · exact e (hinj (e'.trans hp₀.symm))
    · exact h4 rfl (hp ▸ e'.2)

/-- An arc of a code, with its pushed copies. -/
theorem exists_codeArc (d : Fin m × ZMod 4) :
    ∃ h, IsPushedArc (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) (range pt)
      (c d.1) d.2 (c (edge d).1) (edge d).2 h := by
  obtain ⟨-, -, hchart, -, -, harc, -⟩ := h₀
  obtain ⟨-, -, h, hcont, h0, h1, hin, hr, hr', hoff⟩ := harc d
  exact ⟨h, hcont, h0.trans (hchart _).2.1.symm, h1.trans (hchart _).2.1.symm, hin, hr, hr', hoff⟩

omit h₀ in
/-- A reflected chart meets two sets like the chart itself, for a set read off the axes. -/
theorem IsMirrorChart.mem_iff {c d : OpenPartialHomeomorph S ℂ} (hd : IsMirrorChart d c 1)
    {L Q : Set X} (hc : ∀ z ∈ ball (0 : ℂ) 1, (((c.symm z : S) : X) ∈ L ↔ z.im = 0 ∨ z.re = 0) ∧
      (z ≠ 0 → ((c.symm z : S) : X) ∉ Q)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (((d.symm z : S) : X) ∈ L ↔ z.im = 0 ∨ z.re = 0) ∧
      (z ≠ 0 → ((d.symm z : S) : X) ∉ Q) := by
  obtain ⟨-, hcentre, hcorner, hray⟩ := hd
  have hn := mem_ball_zero_iff.1 hz
  by_cases h : z.im = 0 ∨ z.re = 0
  · rcases eq_or_ne z 0 with rfl | hne
    · refine ⟨iff_of_true ?_ h, fun e => absurd rfl e⟩
      exact (show ((c.symm 0 : S) : X) = (d.symm 0 : S) from hcentre.symm) ▸
        (hc 0 hz).1.2 h
    · obtain ⟨k, hk⟩ := exists_ray_of_im_or_re hne h
      obtain ⟨r, hr, he⟩ := hray k ‖z‖ ⟨norm_pos_iff.2 hne, hn⟩
      have hw : (r : ℂ) * Complex.I ^ (1 - k).val ∈ ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff, abs_of_pos hr.1] using hr.2
      rw [← hk] at he
      rw [he]
      exact ⟨iff_of_true ((hc _ hw).1.2 (ray_im_or_re _ _)) h,
        fun _ => (hc _ hw).2 (by simp [hr.1.ne'])⟩
  · obtain ⟨hi, hr⟩ := not_or.1 h
    obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector hn hr hi
    obtain ⟨w, hw, he⟩ := hcorner j z hj hn
    have hwi := Manifold3.im_ne_zero_of_mem_sector hw
    have hwr := Manifold3.re_ne_zero_of_mem_sector hw
    have hwb := Manifold3.sector_subset_ball _ hw
    rw [← he]
    exact ⟨iff_of_false (fun e => ((hc w hwb).1.1 e).elim hwi hwr) h,
      fun _ => (hc w hwb).2 fun e => hwi (by simp [e])⟩

end Sides

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p₀ : Fin m}
  {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4} {low₀ : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up₀ : Fin m → Fin (H.alphaCount + 1)} {P₀ : Finset (Fin m × ZMod 4)} {pt₀ : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₀ : H.Surface}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ}
  {cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {N : Circle × ℝ → M}
  {cc : Fin (m + 8) → OpenPartialHomeomorph
    (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ}
  (hK : IsCapping φ o e Hα Hβ turn Κ push a b l (c p₀) cT cH N)
  (hγ : ∀ s, range (γ s) = range (H.arc s))
  (h₀ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge₀ low₀
    up₀ P₀ pt₀ c w₀)
  (hcc : IsCappedCharts φ e push p₀ c cT cH N cc)

include hK h₀

/-- The puncture is the extra point of the code. -/
theorem puncture_eq : pt₀ p₀ = H.puncture :=
  (h₀.2.2.1 p₀).2.1.symm.trans (hK.mirror_right.2.1.symm.trans hK.centre_right)

/-- A crossing of the capped diagram comes from one side. -/
theorem mem_range_cappedPoint {y : M} (hy : y ∈ range (cappedPoint φ e push p₀ pt₀)) :
    (∃ x ∈ (𝓡∂ 3).boundary M \ {centre cT}, x ∈ range (fun P : PicturePoint => φ (chartMap P 0)) ∧
        y = push (boundaryMap φ pushOut x)) ∨
      ∃ x ∈ (univ : Set H.Surface) \ {centre cH}, x ∈ range pt₀ ∧ y = push (e x) := by
  obtain ⟨z, rfl⟩ := hy
  rcases piecePoint_cases p₀ z with ⟨P, hP, rfl⟩ | ⟨p, hp, rfl⟩
  · refine .inl ⟨φ (chartMap P 0), ⟨hK.bordered.range_eq.subset (mem_range_self _), ?_⟩,
      ⟨P, rfl⟩, (cappedPoint_piece hP).trans (pictureSide_apply hK.bordered _).symm⟩
    rw [mem_singleton_iff, hK.centre_left, apply_eq_iff_isTranslate hK.bordered,
      ← show chartMap (Sum.inr 1) 0 = 0 by simp [chartMap_inr_one]]
    exact fun h => hP (point_unique h)
  · refine .inr ⟨pt₀ p, ⟨mem_univ _, ?_⟩, ⟨p, rfl⟩, cappedPoint_old hp⟩
    rw [mem_singleton_iff, hK.centre_right, ← puncture_eq hK h₀]
    exact fun h => hp (h₀.1.1 h)

include hγ

/-- **The curves and crossings on the two sides.** -/
theorem cappedSides :
    (∀ x ∈ (𝓡∂ 3).boundary M \ {centre cT},
      (push (boundaryMap φ pushOut x) ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j) ↔
        x ∈ φ '' pictureCurves) ∧
      (push (boundaryMap φ pushOut x) ∈ range (cappedPoint φ e push p₀ pt₀) →
        x ∈ range fun P : PicturePoint => φ (chartMap P 0))) ∧
    ∀ x ∈ (univ : Set H.Surface) \ {centre cH},
      (push (e x) ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j) ↔
        x ∈ ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
          ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) ∧
      (push (e x) ∈ range (cappedPoint φ e push p₀ pt₀) → x ∈ range pt₀) := by
  have hφ := hK.bordered
  constructor
  · intro x hx
    refine ⟨?_, fun h => ?_⟩
    · obtain ⟨y, rfl⟩ := hφ.range_eq.ge hx.1
      have hy : ¬IsTranslate y 0 := fun h => hx.2
        (by rw [mem_singleton_iff, hK.centre_left]; exact (apply_eq_iff_isTranslate hφ _ _).2 h)
      exact (left_mem_cappedCurves_iff hK hy).trans
        (apply_mem_image_iff hφ (fun _ _ h => mem_pictureCurves_of_translate h) y).symm
    · rcases mem_range_cappedPoint hK h₀ h with ⟨x', hx', hm, he⟩ | ⟨x', hx', -, he⟩
      · exact hK.seam.injOn_left hx hx' he ▸ hm
      · exact absurd ⟨x', hx', he.symm⟩
          (disjoint_left.1 hK.seam.disjoint_images (mem_image_of_mem _ hx))
  · intro x hx
    refine ⟨?_, fun h => ?_⟩
    · exact right_mem_cappedCurves_iff hK hγ fun e' => hx.2 (e'.trans hK.centre_right.symm)
    · rcases mem_range_cappedPoint hK h₀ h with ⟨x', hx', -, he⟩ | ⟨x', hx', hm, he⟩
      · exact absurd ⟨x, hx, he⟩
          (disjoint_left.1 hK.seam.disjoint_images (mem_image_of_mem _ hx'))
      · exact hK.seam.injOn_right hx hx' he ▸ hm

omit hγ in
/-- The chart on the seam at the puncture. -/
theorem punctureChart_mem_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (((cH.symm z : (univ : Set H.Surface)) : H.Surface) ∈
        ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
          ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _))) ↔
      z.im = 0 ∨ z.re = 0) ∧
      (z ≠ 0 → ((cH.symm z : (univ : Set H.Surface)) : H.Surface) ∉ range pt₀) :=
  hK.mirror_right.mem_iff (fun _ hw => extraChart_mem_iff h₀ hw) hz

/-- **The band.** -/
theorem cappedBand (u : Circle) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (N (u, t) ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j) ↔
      ∃ k, u = endDir k) ∧ N (u, t) ∉ range (cappedPoint φ e push p₀ pt₀) := by
  obtain ⟨hl, hr⟩ := cappedSides hK hγ h₀
  rcases lt_trichotomy t 0 with h | rfl | h
  · obtain ⟨hb, hne⟩ := half_mul_mem (r := -t) ⟨by linarith, by linarith [ht.1]⟩ u
    obtain ⟨h1, h2⟩ := axesChart_mem_iff hK.bordered hK.chart_left hb
    have hm : radial cT ((-t : ℝ) * (u : ℂ)) ∈ (𝓡∂ 3).boundary M \ {centre cT} :=
      radial_mem_diff hK.seam.target_left (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ -t)]
        linarith [ht.1]) (by simp [h.ne, u.coe_ne_zero])
    obtain ⟨h3, h4⟩ := hl _ hm
    rw [hK.seam.neck_neg u t ⟨ht.1.le, h⟩]
    exact ⟨h3.trans (h1.trans (half_mul_axis_iff (by linarith) u)), fun e' => h2 hne (h4 e')⟩
  · refine ⟨?_, fun hp => ?_⟩
    · exact (middle_mem_cappedCurves_iff hK u).trans (exists_eq_endDir_iff u).symm
    · refine hK.seam.middle_notMem u ?_
      rcases mem_range_cappedPoint hK h₀ hp with ⟨x, hx, -, he⟩ | ⟨x, hx, -, he⟩
      exacts [.inl ⟨x, hx, he.symm⟩, .inr ⟨x, hx, he.symm⟩]
  · obtain ⟨hb, hne⟩ := half_mul_mem (r := t) ⟨h, ht.2.le⟩ (turnSide u)
    obtain ⟨h1, h2⟩ := punctureChart_mem_iff hK h₀ hb
    have hm : radial cH ((t : ℝ) * (turnSide u : ℂ)) ∈ (univ : Set H.Surface) \ {centre cH} :=
      radial_mem_diff hK.seam.target_right (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le]
        linarith [ht.2]) (by simp [h.ne', (turnSide u).coe_ne_zero])
    obtain ⟨h3, h4⟩ := hr _ hm
    rw [hK.seam.neck_pos u t ⟨h, ht.2.le⟩]
    exact ⟨(h3.trans (h1.trans (half_mul_axis_iff h.ne' _))).trans
      (exists_turnSide_eq_endDir_iff u), fun e' => h2 hne (h4 e')⟩

include hcc

/-- **The arcs of the capped diagram.** -/
theorem cappedArc (d : Fin (m + 8) × ZMod 4) :
    ∃ h, IsPushedArc (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j))
      (range (cappedPoint φ e push p₀ pt₀)) (cc d.1) d.2
      (cc (DiagonalPiece.edge p₀ edge₀ d).1) (DiagonalPiece.edge p₀ edge₀ d).2 h := by
  have hφ := hK.bordered
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hl, hr⟩ := cappedSides hK hγ h₀
  have hband := fun u (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) => cappedBand hK hγ h₀ u ht
  set K' := ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)
  set Pts' := range (cappedPoint φ e push p₀ pt₀)
  set K := φ '' pictureCurves
  set Pts := range fun P : PicturePoint => φ (chartMap P 0)
  set L := ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
    ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))
  have hKS : K ⊆ (𝓡∂ 3).boundary M := by
    rintro _ ⟨y, -, rfl⟩
    exact hφ.range_eq.subset (mem_range_self y)
  have hK₀ : centre cT ∈ K :=
    ((axesChart_mem_iff hφ hK.chart_left h0).1).2 (.inl rfl)
  have hP₀ : centre cT ∈ Pts := ⟨Sum.inr 1, (hK.chart_left 0 h0).symm⟩
  have haxes : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 ∨ z.re = 0 → ((cT.symm z : _) : M) ∈ K :=
    fun z hz => ((axesChart_mem_iff hφ hK.chart_left hz).1).2
  have hLS : L ⊆ univ := subset_univ _
  have hL₀ : centre cH ∈ L := (punctureChart_mem_iff hK h₀ h0).1.2 (.inl rfl)
  have hQ₀ : centre cH ∈ range pt₀ := ⟨p₀, (puncture_eq hK h₀).trans hK.centre_right.symm⟩
  have haxes₂ : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 ∨ z.re = 0 →
      ((cH.symm z : (univ : Set H.Surface)) : H.Surface) ∈ L :=
    fun z hz => ((punctureChart_mem_iff hK h₀ hz).1).2
  have hband' : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1,
      (N (turnSide u, -t) ∈ K' ↔ ∃ k, u = endDir k) ∧ N (turnSide u, -t) ∉ Pts' := fun u t ht =>
    ⟨(hband _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1.trans
      (exists_turnSide_eq_endDir_iff u), (hband _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).2⟩
  -- arcs of the picture
  have left : ∀ {P Q : PicturePoint} {k k' : ZMod 4}, P ≠ Sum.inr 1 → Q ≠ Sum.inr 1 →
      pointEdge P k = (Q, k') →
      ∃ h, IsPushedArc K' Pts' (cc (piecePoint p₀ P)) k (cc (piecePoint p₀ Q)) k' h := by
    intro P Q k k' hP hQ he
    obtain ⟨f, ε, hf, hfe, hfc⟩ := hcc.piece P hP
    obtain ⟨f', ε', hf', hfe', hfc'⟩ := hcc.piece Q hQ
    obtain ⟨g, hg⟩ := exists_boundaryArc hφ he hfe hfe'
    exact hK.seam.exists_isPushedArc_left hKS hK₀ hP₀ (fun x hx => (hl x hx).1)
      (fun x hx => (hl x hx).2) hf hf' hfc hfc' hg
  rcases DiagonalPiece.end_cases (p₀ := p₀) d with
    ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
  · rw [edge_extra]
    exact left (P := Sum.inr 0) (Q := Sum.inl (topTarget j).1) (by decide) (by simp) rfl
  · rw [edge_inner hq]
    exact left (P := Sum.inl q) (Q := Sum.inl t.1) (by simp) (by simp) (by simp [pointEdge, hq])
  · rw [edge_top hq]
    exact left (P := Sum.inl q) (Q := Sum.inr 0) (by simp) (by decide) (by simp [pointEdge, hq])
  -- the reflected arcs
  rw [edge_reflectEnd]
  obtain ⟨F, hF⟩ := exists_codeArc h₀ (edge₀ t)
  rw [(h₀.2.2.2.2.2.1 t).1] at hF
  obtain ⟨p, k⟩ := t
  generalize edge₀ (p, k) = t' at hF ⊢
  obtain ⟨p', k'⟩ := t'
  have htc : ∀ q, (c q).target = ball 0 1 := fun q => (h₀.2.2.1 q).1
  -- the reflected charts
  have hmir : ∀ q, ∃ (D : OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (η : ℝ),
      IsMirrorChart (c q) D η ∧ (q = p₀ → D = cH) ∧ (q ≠ p₀ → D.target = ball 0 1 ∧
        ∃ ε, IsCarried (push ∘ e) (centre cH) D ε (cc (oldPoint q))) := fun q => by
    by_cases hq : q = p₀
    · obtain ⟨η, hη⟩ := hK.mirror_code
      exact ⟨cH, η, hq ▸ hη, fun _ => rfl, fun h => absurd hq h⟩
    · obtain ⟨D, ε, hD, hDe, hDc⟩ := hcc.old q hq
      refine ⟨D, 1, isMirrorChart_mirror fun z hz => ?_, fun h => absurd h hq,
        fun _ => ⟨hD, ε, hDc⟩⟩
      rw [hDe _ (by simpa [mem_ball_zero_iff, norm_mirror] using hz), mirror_mirror]
  obtain ⟨D, η, hD, hDp, hDo⟩ := hmir p
  obtain ⟨D', η', hD', hDp', hDo'⟩ := hmir p'
  obtain ⟨G, hG⟩ := hD'.exists_isPushedArc hLS (htc p') (htc p) hD hF
  -- the rows that leave the picture at the crossing of the axes
  have side : ∀ i : ZMod 4, ∃ (f : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ) (ε : ℝ),
      f.target = ball 0 1 ∧
      IsCarried (fun y => push (boundaryMap φ pushOut y)) (centre cT) f ε
        (cc (piecePoint p₀ (Sum.inl (sideTarget i).1))) ∧
      (∃ F, IsPushedArc K Pts f (sideTarget i).2 cT i F) ∧
      ∃ F, IsPushedArc K Pts cT i f (sideTarget i).2 F := fun i => by
    obtain ⟨f, ε, hf, hfe, hfc⟩ := hcc.piece (Sum.inl (sideTarget i).1) (by simp)
    exact ⟨f, ε, hf, hfc, exists_boundaryArc hφ (P := Sum.inl (sideTarget i).1) (Q := Sum.inr 1)
      (by simp [pointEdge, (pathEdge_side (sideTarget i).1 (sideTarget i).2 i).2 rfl])
      hfe hK.chart_left, exists_boundaryArc hφ (P := Sum.inr 1) (k := i)
      (Q := Sum.inl (sideTarget i).1) rfl hK.chart_left hfe⟩
  by_cases hp : p = p₀ <;> by_cases hp' : p' = p₀
  · -- from the puncture back to itself
    subst p p'
    rw [hDp rfl, hDp' rfl] at hG
    rw [reflectEnd_point, reflectEnd_point]
    obtain ⟨f, ε, hf, hfc, ⟨F₁, hF₁⟩, -⟩ := side k
    obtain ⟨f', ε', hf', hfc', -, ⟨F₂, hF₂⟩⟩ := side k'
    exact exists_isPushedArc_return hK.seam hKS hK₀ hP₀ (fun x hx => (hl x hx).1)
      (fun x hx => (hl x hx).2) haxes hLS hL₀ hQ₀ (fun x hx => (hr x hx).1)
      (fun x hx => (hr x hx).2) haxes₂ hband hf hf' hfc hfc' hF₁ hG (i := 1 - k')
      (f'' := F₂) (by rwa [sub_sub_cancel])
  · -- across the band to the diagram
    subst p
    rw [hDp rfl] at hG
    obtain ⟨hD'', ε', hDc'⟩ := hDo' hp'
    rw [reflectEnd_point, reflectEnd_old hp']
    obtain ⟨f, ε, hf, hfc, ⟨F₁, hF₁⟩, -⟩ := side k
    exact hK.seam.exists_isPushedArc_cross hKS hK₀ hP₀ (fun x hx => (hl x hx).1)
      (fun x hx => (hl x hx).2) haxes hLS hL₀ hQ₀ (fun x hx => (hr x hx).1)
      (fun x hx => (hr x hx).2) haxes₂ hband hf hD'' hfc hDc' hF₁ hG
  · -- across the band to the picture
    subst p'
    rw [hDp' rfl] at hG
    obtain ⟨hD'', ε', hDc'⟩ := hDo hp
    rw [reflectEnd_point, reflectEnd_old hp]
    obtain ⟨f, ε, hf, hfc, -, ⟨F₂, hF₂⟩⟩ := side k'
    show ∃ h, IsPushedArc K' Pts' (cc (oldPoint p)) (1 - k)
      (cc (piecePoint p₀ (Sum.inl (sideTarget k').1))) (sideTarget k').2 h
    have key : ∀ C C' : OpenPartialHomeomorph
        (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ,
        IsCarried (push ∘ e) (centre cH) D ε' C →
        IsCarried (fun y => push (boundaryMap φ pushOut y)) (centre cT) f ε C' →
        ∃ h, IsPushedArc K' Pts' C (1 - k) C' (sideTarget k').2 h := by
      rw [← IsSeam.sewn_symm]
      intro C C' h1 h2
      exact hK.seam.symm.exists_isPushedArc_cross hLS hL₀ hQ₀ (fun x hx => (hr x hx).1)
        (fun x hx => (hr x hx).2) haxes₂ hKS hK₀ hP₀ (fun x hx => (hl x hx).1)
        (fun x hx => (hl x hx).2) haxes hband' hD'' hf h1 h2 hG (f' := F₂)
        (by rwa [sub_sub_cancel])
    exact key _ _ hDc' hfc
  · -- between old crossings
    obtain ⟨hD'', ε, hDc⟩ := hDo hp
    obtain ⟨hD''', ε', hDc'⟩ := hDo' hp'
    rw [reflectEnd_old hp, reflectEnd_old hp']
    have key : ∀ C C' : OpenPartialHomeomorph
        (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ,
        IsCarried (push ∘ e) (centre cH) D ε C → IsCarried (push ∘ e) (centre cH) D' ε' C' →
        ∃ h, IsPushedArc K' Pts' C (1 - k) C' (1 - k') h := by
      rw [← IsSeam.sewn_symm]
      intro C C' h1 h2
      exact hK.seam.symm.exists_isPushedArc_left hLS hL₀ hQ₀ (fun x hx => (hr x hx).1)
        (fun x hx => (hr x hx).2) hD'' hD''' h1 h2 hG
    exact key _ _ hDc hDc'

end FloerTheory.BorderedUniqueness

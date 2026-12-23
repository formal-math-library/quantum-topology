/-
Concentric circles and generators inside each other.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.GeneratorRelations
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Nested

/-!
# Concentric circles inside each other

Pieces of pictures that stand side by side revolve to surfaces inside each other.  So `n` concentric
circles inside `l` ones become `n + l` concentric circles, and a generator of the dotted
Temperley–Lieb category inside or outside of `l` vertical cylinders becomes the same generator among
more strands.  Only the radii change.

## Main results

* `FurtherNotions.AnnularCobordism.isStretch_append`: pieces side by side.
* `FurtherNotions.AnnularCobordism.isStretch_round`: concentric circles.
* `FurtherNotions.AnnularCobordism.isStretch_genSurface_nest`,
  `FurtherNotions.AnnularCobordism.isStretch_nest_genSurface`: generators inside and outside of circles.
-/

open Set Function FoamCat
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

open Block DottedSurface

/-- The total width of pieces side by side is smooth. -/
theorem contDiff_totalWidth (L : List Block) (s : ℝ) : ContDiff ℝ ∞ (totalWidth L s) := by
  induction L with
  | nil => exact contDiff_const
  | cons B L ih => exact (B.contDiff_width.comp (contDiff_const.prodMk contDiff_id)).add ih

variable {A B C D A' B' : Curve annulus}

/-- **Pieces side by side are one inside the other**: the pieces `M` on the right of the pieces `L`
move away from the axis by the width of `L`. -/
theorem isStretch_append {L M : List Block} {W : DottedSurface A B} {V : DottedSurface C D}
    {X : DottedSurface A' B'} (hW : ∀ q, q ∈ W.carrier ↔ ‖q.1‖ - 1 / 2 ∈ slice L 0 q.2)
    (hV : ∀ q, q ∈ V.carrier ↔ ‖q.1‖ - 1 / 2 ∈ slice M 0 q.2)
    (hX : ∀ q, q ∈ X.carrier ↔ ‖q.1‖ - 1 / 2 ∈ slice (L ++ M) 0 q.2)
    (hd : W.dots ∪ stretch (fun t r => totalWidth L 0 t + r) '' V.dots = X.dots) :
    (W.nest V).IsStretch (fun t => copair (fun r => r) fun r => totalWidth L 0 t + r) X := by
  have hc := contDiff_totalWidth L 0
  have hL := totalWidth_nonneg L 0
  have hid : ∀ S : Set (ℂ × ℝ), stretch (fun _ r => r) '' S = S := fun S => by
    rw [image_congr fun q _ => stretch_eq_self rfl, image_id']
  have hf : IsLevelMap {p | 0 < p.2 ∧ p.2 < totalWidth L 0 p.1 + 1 / 2} fun _ r => r :=
    IsLevelMap.id ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd
      ((hc.continuous.comp continuous_fst).add continuous_const))) fun t r h => h.1
  have hg : IsLevelMap {p | 1 / 2 < p.2} fun t r => totalWidth L 0 t + r :=
    ⟨isOpen_lt continuous_const continuous_snd,
      ((hc.comp contDiff_fst).add contDiff_snd).contDiffOn, fun t r h => one_half_pos.trans h,
      fun t r h => add_pos_of_nonneg_of_pos (hL t) (one_half_pos.trans h),
      fun t r s _ _ h => by gcongr, fun t r _ => by simp⟩
  refine isStretch_copair hf (fun q hq => ?_) hg (fun q hq => ?_) (fun t r s hr hs => ?_) ?_
    ((hid _).symm ▸ hd)
  · have := mem_Ioo_of_mem_slice ((hW q).1 hq)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := (mem_Ioo_of_mem_slice ((hV q).1 hq)).1
    show 1 / 2 < ‖q.1‖
    linarith
  · have hs : 1 / 2 < s := hs
    have hr : r < totalWidth L 0 t + 1 / 2 := hr.2
    linarith
  · ext q
    rw [hid, hX, mem_slice_append, mem_union, hW]
    refine or_congr_right ⟨?_, fun h => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have h1 := (hV p).1 hp
      have h2 := (mem_Ioo_of_mem_slice h1).1
      rw [hg.norm_stretch (show 1 / 2 < ‖p.1‖ by linarith), stretch_snd]
      convert h1 using 1
      ring
    · have h1 := (mem_Ioo_of_mem_slice h).1
      have h2 : 0 < ‖q.1‖ - totalWidth L 0 q.2 := by linarith
      have h3 : 0 < ‖q.1‖ := by linarith [hL q.2]
      refine ⟨stretch (fun t r => r - totalWidth L 0 t) q, ?_, ?_⟩
      · rw [hV, norm_stretch (norm_pos_iff.1 h3) h2.le, stretch_snd]
        convert h using 1
        ring
      · rw [stretch_stretch (norm_pos_iff.1 h3) h2]
        exact stretch_eq_self (add_sub_cancel _ _)

/-- The cylinders over concentric circles are the surfaces of vertical strands. -/
theorem mem_cylinder_roundCurve {n : ℕ} {q : ℂ × ℝ} : q ∈ (cylinder (roundCurve n)).carrier ↔
    ‖q.1‖ - 1 / 2 ∈ slice (List.replicate n strand) 0 q.2 := by
  rw [mem_slice_replicate_strand]
  exact (and_iff_left (mem_univ _)).trans (exists_congr fun i => and_congr_right fun _ => by
    constructor <;> intro h <;> linarith)

/-- **`n` circles inside `l` circles are `n + l` circles.** -/
theorem isStretch_round (n l : ℕ) : ((roundCurve n).nest (roundCurve l)).IsStretch
    (copair (fun r => r) fun r => n + r) (roundCurve (n + l)) := by
  have h := isStretch_append (fun _ => mem_cylinder_roundCurve (n := n))
    (fun _ => mem_cylinder_roundCurve (n := l)) (X := cylinder (roundCurve (n + l)))
    (fun _ => by rw [mem_cylinder_roundCurve, List.replicate_add]) (by
      show ∅ ∪ _ '' ∅ = ∅
      simp)
  simp only [totalWidth_replicate_strand] at h
  rw [cylinder_nest] at h
  exact h

/-- A generator inside `l` circles has `l` more strands on its right. -/
theorem isStretch_genSurface_nest {n m l : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : a + g.dom + (b + l) = n + l)
    (hm' : a + g.cod + (b + l) = m + l) :
    ((genSurface g a b hn hm).nest (cylinder (roundCurve l))).IsStretch
      (fun t => copair (fun r => r) fun r => totalWidth (layer a (genBlock g) b) 0 t + r)
      (genSurface g a (b + l) hn' hm') := by
  refine isStretch_append (fun q => ?_) (fun _ => mem_cylinder_roundCurve (n := l)) (fun q => ?_) ?_
  · rw [carrier_genSurface]
    rfl
  · rw [carrier_genSurface, layer, List.append_assoc, List.append_assoc, ← List.replicate_add]
    rfl
  · show _ ∪ _ '' ∅ = _
    rw [image_empty, union_empty]
    rcases g with _ | _ | _ <;> rfl

/-- A generator outside of `l` circles has `l` more strands on its left. -/
theorem isStretch_nest_genSurface {n m l : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : l + a + g.dom + b = l + n) (hm' : l + a + g.cod + b = l + m) :
    ((cylinder (roundCurve l)).nest (genSurface g a b hn hm)).IsStretch
      (fun _ => copair (fun r => r) fun r => l + r) (genSurface g (l + a) b hn' hm') := by
  have h := isStretch_append (fun _ => mem_cylinder_roundCurve (n := l))
    (M := layer a (genBlock g) b) (V := genSurface g a b hn hm)
    (fun q => by rw [carrier_genSurface]; rfl) (X := genSurface g (l + a) b hn' hm')
    (fun q => ?_) ?_
  · simpa only [totalWidth_replicate_strand] using h
  · rw [carrier_genSurface, layer, ← List.append_assoc, ← List.replicate_add]
    rfl
  · simp only [totalWidth_replicate_strand]
    show ∅ ∪ _ = _
    rw [empty_union]
    rcases g with _ | _ | _
    · show _ '' insert _ ∅ = insert _ ∅
      rw [image_insert_eq, image_empty]
      congr 1
      have h1 : (0 : ℝ) < a + 1 := by positivity
      refine Prod.ext ?_ rfl
      show ((l + ‖((a + 1 : ℝ) : ℂ)‖) / ‖((a + 1 : ℝ) : ℂ)‖) • ((a + 1 : ℝ) : ℂ) = _
      rw [Complex.norm_real, Real.norm_of_nonneg h1.le, Complex.real_smul, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ h1.ne']
      push_cast
      ring
    all_goals exact image_empty _

end FurtherNotions.AnnularCobordism

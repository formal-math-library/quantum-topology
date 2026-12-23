import Canon.Lemmas.Links.PlanarAlgebra.GradedScalars
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.GradedBoxes

/-!
# The product and the involution of the graded algebra of a presented planar algebra

The boxes of level `k` of a planar algebra presented on labelled tangles are lists of slices, with
a product and an involution given by operations on lists. The map
`Published.Links.GradedBoxes.gradedBox` carries them to the product and the involution of the graded
algebra of the planar algebra.

## Main results

* `Published.Links.GradedProduct.gradedBox_mulW`: two boxes side by side, some strands on top
  joined.
* `Published.Links.GradedProduct.gradedBox_lmul`: the product.
* `Published.Links.GradedProduct.gradedBox_starW`: the involution.
-/

noncomputable section

namespace Published.Links.GradedProduct

open PlanarAlgebraB PlanarAlgebraB.GJS SharedLemmas.PresentedBoxes
open Published.PlanarAlgebra Published.Links.GradedBoxes

universe u v

variable {L : ℕ → Type u} {k : ℕ} {x y : List (Slice L)}

/-! ### Lists of slices -/

/-- Nested minima of a tangle read from below are nested caps of a list read from above. -/
theorem fill_mins {ι : Type} (t : ι → List (Slice L)) (p n : ℕ) :
    GradedBoxes.fill t (ShadedPlanar.mins p n) = (nestCaps n).map (Slice.shift p) := by
  rw [GradedBoxes.fill, ShadedPlanar.mins, List.flatMap_map, nestCaps, List.map_map]
  exact List.map_eq_flatMap.symm

/-- Nested maxima of a tangle read from below are nested cups of a list read from above. -/
theorem fill_maxes {ι : Type} (t : ι → List (Slice L)) (p n : ℕ) :
    GradedBoxes.fill t (ShadedPlanar.maxes p n) = (nestCups n).map (Slice.shift p) := by
  rw [GradedBoxes.fill, ShadedPlanar.maxes, List.flatMap_map, nestCups, List.map_map]
  exact List.map_eq_flatMap.symm

/-- Cups that join the points on both sides of a place are nested cups. -/
theorem cupsDown_eq {d i : ℕ} (hi : i ≤ d) :
    (cupsDown d i : List (Slice L)) = (nestCups i).map (Slice.shift (d - i)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [map_shift_nestCups_succ, ← ih (Nat.le_add_left i c), cupsDown, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun j _ => congrArg Slice.cup ?_)
    show c + (i + 1) - 1 - (j + 1) = c + i - 1 - j
    omega

/-- The strands between two boxes side by side are straightened. -/
theorem isotopicB_mulW {i m n b : ℕ} (hy : Valid false k y (2 * n + k)) (hm : deg x = 2 * m)
    (him : i ≤ 2 * m) (hv : Valid false 0 (nestCaps k ++ x ++
      ((nestCaps k ++ y).map (Slice.shift (2 * m)) ++
        ((nestCups k).map (Slice.shift (2 * m + 2 * n + k)) ++
          (nestCups i).map (Slice.shift (2 * m - i))))) b) :
    IsotopicB false 0 b (nestCaps k ++ x ++ ((nestCaps k ++ y).map (Slice.shift (2 * m)) ++
      ((nestCups k).map (Slice.shift (2 * m + 2 * n + k)) ++
        (nestCups i).map (Slice.shift (2 * m - i))))) (nestCaps k ++ mulW i x y) := by
  have h₁ := IsotopicB.interchange y hy (nestCups k) (2 * m) (2 * m + 2 * n + k) (2 * m + k)
    (by omega) rfl (nestCaps k ++ x ++ (nestCaps k).map (Slice.shift (2 * m)))
    ((nestCups i).map (Slice.shift (2 * m - i))) (s := false) (a := 0) (b := b)
    (by simpa only [List.map_append, List.append_assoc] using hv)
  have h₂ := IsotopicB.zigzag k (2 * m) (2 * m + k) rfl (nestCaps k ++ x)
    (y.map (Slice.shift (2 * m)) ++ (nestCups i).map (Slice.shift (2 * m - i))) (s := false)
    (a := 0) (b := b) (by
      simpa only [List.append_assoc] using (IsotopicB.valid_iff h₁).1
        (by simpa only [List.map_append, List.append_assoc] using hv))
  rw [mulW, hm, cupsDown_eq him]
  simp only [List.map_append, List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- A reflected box whose first `2 k` points are led around its left to its end. The box `z` has `k`
points above, and these lead around its right. -/
theorem isotopicB_turn {d : ℕ} {z : List (Slice L)} (hz : Valid false k z (d + k)) :
    IsotopicB false 0 (d + k + k) (nestCaps (k + k) ++
      ((nestCaps (k + k)).map (Slice.shift (k + k)) ++
        ((z ++ (nestCups k).map (Slice.shift d)).map (Slice.shift (k + k + (k + k))) ++
          nestCups (k + k)))) (nestCaps k ++ z) := by
  have hU (r : ℕ) : Valid (L := L) false (d + (k + k) + r) ((nestCups k).map (Slice.shift d))
      (d + r) :=
    ((valid_nestCups (L := L) (shade false d) 0 k).shift r).cast (by omega) rfl
  have hC (c n r : ℕ) : Valid (L := L) false (c + r) ((nestCaps n).map (Slice.shift c))
      (c + (n + n) + r) :=
    ((valid_nestCaps (L := L) (shade false c) 0 n).shift r).cast rfl (by omega)
  have hv₁ : Valid false 0 _ (d + k + k) :=
    ((((valid_nestCaps false 0 k).cast rfl (by omega)).append (hz.add_right k)).append
      (hC (d + k) k k)).append ((hU (k + k)).cast (by omega) (by omega))
  have hv₂ : Valid (L := L) false 0 (nestCaps (k + k) ++
      ((nestCaps (k + k)).map (Slice.shift (k + k)) ++ nestCups (k + k)) ++
        (z ++ (nestCups k).map (Slice.shift d))) (d + k + k) := by
    refine Valid.append (b := k + k + (k + k)) (Valid.append (b := k + k + (k + k)) ?_ ?_) ?_
    · exact (valid_nestCaps false 0 (k + k)).cast rfl (by omega)
    · exact (hC (k + k) (k + k) (k + k)).append
        ((valid_nestCups false (k + k + (k + k)) (k + k)).cast (by omega) rfl)
    · exact ((hz.add_right (k + (k + k))).cast (by omega) rfl).append
        ((hU (k + k)).cast (by omega) (by omega))
  have h₁ := IsotopicB.interchange (nestCups (k + k)) (valid_nestCups false 0 (k + k))
    (z ++ (nestCups k).map (Slice.shift d)) 0 0 (k + k + (k + k)) rfl (by omega)
    (nestCaps (k + k) ++ (nestCaps (k + k)).map (Slice.shift (k + k))) [] (s := false) (a := 0)
    (b := d + k + k) (by simpa only [map_shift_zero, List.append_nil, List.append_assoc] using hv₂)
  have h₂ := IsotopicB.zigzag_left (k + k) 0 (k + k) (by omega) (nestCaps (k + k))
    (z ++ (nestCups k).map (Slice.shift d)) (s := false) (a := 0) (b := d + k + k)
    (by rwa [map_shift_zero])
  have h₃ := IsotopicB.interchange z hz (nestCaps k) 0 (d + k) k (by omega) (by omega) (nestCaps k)
    ((nestCups k).map (Slice.shift d)) (s := false) (a := 0) (b := d + k + k)
    (by simpa only [map_shift_zero, List.append_assoc] using hv₁)
  have h₄ := IsotopicB.zigzag_left k d (d + k) rfl (nestCaps k ++ z) [] (s := false) (a := 0)
    (b := d + k + k) (by simpa only [List.append_nil, List.append_assoc] using hv₁)
  simp only [map_shift_zero, List.append_nil, List.append_assoc] at h₁ h₂ h₃ h₄ ⊢
  refine (h₁.symm.trans h₂).trans ?_
  rw [nestCaps_add, List.append_assoc]
  exact h₃.symm.trans h₄

/-! ### The planar algebra of a presentation -/

variable {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  (h : Std Φ δ)

/-- Two boxes side by side, with given numbers of points on top. -/
theorem gradedBox_mulW_of_deg {i m n : ℕ} (hx : IsAt k x) (hy : IsAt k y) (hm : deg x = 2 * m)
    (hn : deg y = 2 * n) (him : i ≤ 2 * m) (hin : i ≤ 2 * n)
    (hbx : Valid false 0 (nestCaps k ++ x) (2 * (m + k)))
    (hby : Valid false 0 (nestCaps k ++ y) (2 * (n + k))) :
    gradedBox Φ k (WordCalc.wd (mulW i x y)) =
      DirectSum.of (fun n => Space Φ (false, n + k)) (m + n - i)
        (joinBoxes (planarAlgebra h) i him hin (box _ hbx) (box _ hby)) := by
  have ht : ∀ b : Bool, Valid false 0 (nestCaps k ++ bif b then y else x)
      (2 * ((bif b then n else m) + k)) := by
    rintro (_ | _)
    exacts [hbx, hby]
  have e : joinBoxes (planarAlgebra h) i him hin (box _ hbx) (box _ hby) = _ :=
    (congrArg ((planarAlgebra h).act _) (funext fun b => by cases b <;> rfl)).trans
      (act_box h (joinPicture k m n i him hin) ht)
  have hf : GradedBoxes.fill (fun b : Bool => nestCaps k ++ bif b then y else x)
      (joinPicture k m n i him hin).word = nestCaps k ++ x ++
        ((nestCaps k ++ y).map (Slice.shift (2 * m)) ++
          ((nestCups k).map (Slice.shift (2 * m + 2 * n + k)) ++
            (nestCups i).map (Slice.shift (2 * m - i)))) := by
    rw [← fill_maxes (fun b : Bool => nestCaps k ++ bif b then y else x) (2 * m + 2 * n + k),
      ← fill_maxes (fun b : Bool => nestCaps k ++ bif b then y else x) (2 * m - i)]
    simp [GradedBoxes.fill, joinPicture, map_shift_zero]
  have hv := valid_fill ht (joinPicture k m n i him hin).valid
  have hi := him.trans_eq hm.symm
  have hi' := hin.trans_eq hn.symm
  rw [e]
  refine gradedBox_eq h (isAt_mulW hx hy hi hi') ?_ ?_ hv
  · rw [deg_mulW hx hy hi hi']
    omega
  · rw [hf] at hv ⊢
    exact (isotopicB_mulW (hn ▸ hy) hm him hv).symm

/-- **Two boxes side by side.** The `i`-th term `PlanarAlgebraB.GJS.mulW` of the product of two
boxes of level `k` is the element `Published.PlanarAlgebra.joinBoxes`, the boxes side by side with
`i` strands joined on top. -/
theorem gradedBox_mulW {i : ℕ} (hx : IsAt k x) (hy : IsAt k y) (hix : i ≤ 2 * (deg x / 2))
    (hiy : i ≤ 2 * (deg y / 2)) : gradedBox Φ k (WordCalc.wd (mulW i x y)) =
      DirectSum.of (fun n => Space Φ (false, n + k)) (deg x / 2 + deg y / 2 - i)
        (joinBoxes (planarAlgebra h) i hix hiy (box _ (valid_nestCaps_append hx))
          (box _ (valid_nestCaps_append hy))) :=
  gradedBox_mulW_of_deg h hx hy (Nat.two_mul_div_two_of_even (even_deg x)).symm
    (Nat.two_mul_div_two_of_even (even_deg y)).symm hix hiy _ _

/-- **The product.** The left multiplication `PlanarAlgebraB.GJS.lmul` by a box of level `k` is the
left multiplication of the product `Published.PlanarAlgebra.gradedMul`. -/
theorem gradedBox_lmul (hx : IsAt k x) {u : V L} (hu : u ∈ boxes k) : gradedBox Φ k (lmul x u) =
    gradedMul (planarAlgebra h) (gradedBox Φ k (WordCalc.wd x)) (gradedBox Φ k u) := by
  have hO := isSubfactor_planarAlgebra h
  refine Submodule.span_induction (fun v hv => ?_) ?_ (fun u v _ _ hu hv => ?_)
    (fun c u _ hu => ?_) hu
  · obtain ⟨y, hy, rfl⟩ := hv
    have e : min (deg x) (deg y) = 2 * min (deg x / 2) (deg y / 2) := by
      have := Nat.two_mul_div_two_of_even (even_deg x)
      have := Nat.two_mul_div_two_of_even (even_deg y)
      omega
    rw [lmul_wd x ⟨k, hy⟩, map_sum, gradedBox_wd Φ hx, gradedBox_wd Φ hy, gradedMul_of_of hO, e,
      ← Fin.sum_univ_eq_sum_range (fun i => gradedBox Φ k (WordCalc.wd (mulW i x y)))]
    exact Finset.sum_congr rfl fun i _ => gradedBox_mulW h hx hy _ _
  · simp
  · rw [map_add, map_add, map_add, hu, hv, gradedMul_add_right hO]
  · rw [map_smul, map_smul, map_smul, hu, gradedMul_smul_right hO]

omit [∀ k, InvolutiveStar (L k)] in
/-- A list of slices reflected in a vertical line fits between the same numbers of points. -/
theorem valid_reflect [∀ k, Star (L k)] {s : Bool} {n : ℕ} {t : List (Slice L)}
    (ht : Valid s 0 t (2 * n)) : Valid s 0
      (nestCaps (2 * n) ++ (starWord t).map (Slice.shift (2 * n))) (2 * n) := by
  have e : PlanarAlgebraB.shade s (2 * n) = s := (ht.shade_eq s).symm
  exact ((valid_nestCaps (L := L) s 0 (2 * n)).cast rfl (by omega)).append
    (b := 2 * n + 2 * n) (Valid.shift (e.symm ▸ ht.star) 0)

/-- The reflection of the box of a list of slices. -/
theorem star_box {s : Bool} {n : ℕ} {t : List (Slice L)} (ht : Valid s 0 t (2 * n)) :
    (planarAlgebra h).star (box t ht : Space Φ (s, n)) = box _ (valid_reflect ht) := by
  have e : (planarAlgebra h).star (box _ (valid_reflect ht) : Space Φ (s, n)) = box t ht := by
    refine Subtype.ext ((adjoint_box h (valid_reflect ht)).trans (congrArg (boxOf Φ s) ?_))
    rw [starWord_append, starWord_nestCaps, PlanarAlgebraB.starWord_map_shift,
      starWord_involutive]
    simp [halfTurnWord, nestCaps]
  rw [← e, (isSubfactor_planarAlgebra h).star_star]

/-- **The involution.** The adjoint `PlanarAlgebraB.GJS.starW` of a box of level `k` is given by the
involution `Published.PlanarAlgebra.dagger`. -/
theorem gradedBox_starW (hx : IsAt k x) : gradedBox Φ k (WordCalc.wd (starW x)) =
    dagger (planarAlgebra h) (gradedBox Φ k (WordCalc.wd x)) := by
  obtain ⟨m, hm⟩ := (even_deg x).two_dvd
  have hx' : Valid false 0 (nestCaps k ++ x) (2 * (m + k)) :=
    (valid_nestCaps_append hx).cast rfl (by omega)
  rw [gradedBox_eq h hx hm (IsotopicB.refl _ _ _ _) hx',
    dagger_of (isSubfactor_planarAlgebra h), star_box h,
    act_box h (turnPicture k m) fun _ => valid_reflect hx']
  refine gradedBox_eq h (isAt_starW hx) ((deg_starW hx).trans hm) ?_ _
  have hz : Valid false k (starW x) (2 * m + k) := by
    have := isAt_starW hx
    rwa [IsAt, deg_starW hx, hm] at this
  have hf : GradedBoxes.fill (fun _ : Unit => nestCaps (2 * (m + k)) ++
      (starWord (nestCaps k ++ x)).map (Slice.shift (2 * (m + k)))) (turnPicture k m).word =
        nestCaps (k + k) ++ ((nestCaps (k + k)).map (Slice.shift (k + k)) ++
          ((starW x ++ (nestCups k).map (Slice.shift (2 * m))).map
            (Slice.shift (k + k + (k + k))) ++ nestCups (k + k))) := by
    refine List.flatMap_append.trans ((congrArg₂ _ (fill_mins _ _ _)
      (congrArg _ (fill_maxes _ _ _))).trans ?_)
    show (nestCaps (2 * k)).map (Slice.shift 0) ++ ((nestCaps (2 * (m + k)) ++
      (starWord (nestCaps k ++ x)).map (Slice.shift (2 * (m + k)))).map (Slice.shift (2 * k)) ++
        (nestCups (2 * k)).map (Slice.shift 0)) = _
    rw [starW, hm, capsN_zero, starWord_append, starWord_nestCaps, Nat.two_mul k,
      show 2 * (m + k) = k + k + 2 * m by omega, nestCaps_add (k + k) (2 * m)]
    simp only [List.map_append, map_shift_map_shift, map_shift_zero, List.append_assoc,
      Nat.add_assoc]
  rw [hf]
  convert (isotopicB_turn hz).symm using 1
  omega

end Published.Links.GradedProduct

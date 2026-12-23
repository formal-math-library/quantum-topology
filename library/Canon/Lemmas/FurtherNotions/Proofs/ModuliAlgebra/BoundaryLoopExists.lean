import Canon.AGS.Monodromy
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Basic
import Canon.Lemmas.AGS.CiliumOrder
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.BoundaryLoop

/-!
# Points that go round the end of a sum of punctured tori

The surface of a gluing pattern without its graph and without the ray above the first leg falls into
the gaps between the legs, joined along the bands.  For a sum of punctured tori all gaps are joined
one after the other, so there is a framed point that goes once round the end.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_goesRound`: such a point exists.
-/

open CategoryTheory Set Topology Complex
open Canon Canon.GluingPattern
open scoped unitInterval Real

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {n : ℕ} {P : Canon.GluingPattern n}

variable (P) in
/-- The points off the graph and off the ray above the first leg. -/
def offSpine : Set P.Surface :=
  {x | P.position x ∉ spine n ∧ (P.position x).re ≠ 1 / 2}

/-- The point of the surface at a place of the disc has this place as its position. -/
theorem position_unfold_of_disc {z : ℂ} (hz : z ∈ gluingDisc n) : P.position (P.unfold z) = z :=
  P.position_unfold ⟨P.discMap ⟨z, hz⟩, rfl⟩

/-- Two points of a rectangle in the disc off the graph are joined off the graph. -/
theorem joinedIn_of_rectangle {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t)
    (hd : s ×ℂ t ⊆ gluingDisc n) (h : ∀ z ∈ s ×ℂ t, z ∉ spine n ∧ z.re ≠ 1 / 2) {z w : ℂ}
    (hz : z ∈ s ×ℂ t) (hw : w ∈ s ×ℂ t) : JoinedIn (offSpine P) (P.unfold z) (P.unfold w) := by
  have hc : IsPathConnected (P.unfold '' (s ×ℂ t)) :=
    (((hs.linear_preimage reLm).inter (ht.linear_preimage imLm)).isPathConnected ⟨z, hz⟩).image'
      (P.continuousOn_unfold.mono fun y hy => ⟨P.discMap ⟨y, hd hy⟩, rfl⟩)
  refine (hc.joinedIn _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hw)).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [offSpine, mem_ofPred_eq, position_unfold_of_disc (hd hy)]
  exact h y hy

/-- A rectangle between the middles of two neighbouring legs. -/
theorem joinedIn_of_box {a b c d : ℝ} {j : ℤ} (ha : 2 * j - 3 / 2 ≤ a) (hb : b ≤ 2 * j + 1 / 2)
    (hd : d ≤ 1) (hC : Ioo a b ×ℂ Ioo c d ⊆ gluingDisc n) {z w : ℂ} (hz : z ∈ Ioo a b ×ℂ Ioo c d)
    (hw : w ∈ Ioo a b ×ℂ Ioo c d) : JoinedIn (offSpine P) (P.unfold z) (P.unfold w) := by
  have hj : ∀ y ∈ Ioo a b ×ℂ Ioo c d, ∀ k : ℤ, y.re ≠ 2 * k + 1 / 2 := by
    rintro y ⟨⟨h1, h2⟩, -⟩ k e
    have e1 : (2 * j - 2 : ℝ) < 2 * k := by linarith
    have e2 : (2 * k : ℝ) < 2 * j := by linarith
    have e1' : 2 * j - 2 < 2 * k := by exact_mod_cast e1
    have e2' : 2 * k < 2 * j := by exact_mod_cast e2
    omega
  refine joinedIn_of_rectangle (convex_Ioo a b) (convex_Ioo c d) hC (fun y hy => ⟨?_, ?_⟩)
    hz hw
  · rintro (⟨k, hk, -⟩ | ⟨h, -⟩)
    · exact hj y hy (k : ℕ) (by simpa using hk)
    · exact (hy.2.2.trans_le hd).ne h
  · simpa using hj y hy 0

/-- A point between the legs `j - 1` and `j`. -/
def between (j : ℕ) : ℂ := ⟨2 * j - 1 / 2, 1 / 2⟩

/-- A point of a leg is joined to the gap beside its half of the leg. -/
theorem joinedIn_leg (k : Fin (2 * n)) {x : ℝ} (hx : 0 < x) (hx' : x < 1) (h : x ≠ 1 / 2) :
    JoinedIn (offSpine P) (P.unfold ⟨2 * (k : ℕ) + x, -1 / 2⟩)
      (P.unfold (between (if x < 1 / 2 then k else k + 1))) := by
  have hleg : ∀ {a b : ℝ}, 2 * ((k : ℕ) : ℝ) ≤ a → b ≤ 2 * ((k : ℕ) : ℝ) + 1 →
      Ioo a b ×ℂ Ioo (-1) 1 ⊆ gluingDisc n := fun ha hb z hz =>
    mem_gluingDisc_of_column k (ha.trans_lt hz.1.1) (hz.1.2.trans_le hb) hz.2.1
  have htop : ∀ a b : ℝ, Ioo a b ×ℂ Ioo 0 1 ⊆ gluingDisc n := fun a b z hz => Or.inl hz.2.1
  split_ifs with hc
  · refine (joinedIn_of_box (j := (k : ℕ)) (a := 2 * (k : ℕ)) (b := 2 * (k : ℕ) + 1 / 2) (c := -1)
      (d := 1) (w := ⟨2 * (k : ℕ) + x, 1 / 2⟩) (by norm_num) (by simp) le_rfl
      (hleg le_rfl (by linarith)) ?_ ?_).trans
      (joinedIn_of_box (j := (k : ℕ)) (a := 2 * (k : ℕ) - 3 / 2) (b := 2 * (k : ℕ) + 1 / 2) (c := 0)
        (d := 1) (by norm_num) (by simp) le_rfl (htop _ _) ?_ ?_) <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [between] <;> linarith
  · have hc' : 1 / 2 < x := lt_of_le_of_ne (not_lt.1 hc) h.symm
    refine (joinedIn_of_box (j := (k : ℕ) + 1) (a := 2 * (k : ℕ) + 1 / 2) (b := 2 * (k : ℕ) + 1)
      (c := -1) (d := 1) (w := ⟨2 * (k : ℕ) + x, 1 / 2⟩) (by push_cast; linarith)
      (by push_cast; linarith) le_rfl (hleg (by linarith) le_rfl) ?_ ?_).trans
      (joinedIn_of_box (j := (k : ℕ) + 1) (a := 2 * (k : ℕ) + 1 / 2) (b := 2 * (k : ℕ) + 5 / 2)
        (c := 0) (d := 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl (htop _ _)
        ?_ ?_) <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [between] <;> linarith

/-- The two ends of a band are joined along it, off its middle. -/
theorem joinedIn_band (b : Fin n) {x : ℝ} (hx : 0 < x) (hx' : x < 1) (h : x ≠ 1 / 2) :
    JoinedIn (offSpine P) (P.unfold ⟨2 * (P.fst b : ℕ) + (1 - x), -1 / 2⟩)
      (P.unfold ⟨2 * (P.snd b : ℕ) + x, -1 / 2⟩) := by
  have hm : ∀ t : I, (⟨x, 3 * t - 3 / 2⟩ : ℂ) ∈ handleBand := fun t =>
    ⟨⟨hx, hx'⟩, by show (-2 : ℝ) < 3 * t - 3 / 2; linarith [t.2.1],
      by show 3 * (t : ℝ) - 3 / 2 < 2; linarith [t.2.2]⟩
  have hp : ∀ y : P.Surface, ∀ z : ℂ, P.position y = z → y = P.unfold z := fun y z h =>
    h ▸ (P.unfold_position y).symm
  refine ⟨{
    toFun := fun t => P.bandMap (b, ⟨_, hm t⟩)
    continuous_toFun := P.bandMap.continuous.comp (continuous_const.prodMk
      (Continuous.subtype_mk ?_ _))
    source' := hp _ _ ?_
    target' := hp _ _ ?_ }, fun t => ?_⟩
  · exact equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk (by fun_prop))
  · rw [position_bandMap, P.bandPosition_of_nonpos (by norm_num)]
    apply Complex.ext <;> simp [lowerEnd] <;> linarith
  · rw [position_bandMap, P.bandPosition_of_pos (by norm_num)]
    apply Complex.ext <;> simp [upperEnd] <;> linarith
  · show P.position (P.bandMap (b, ⟨_, hm t⟩)) ∉ spine n ∧
      (P.position (P.bandMap (b, ⟨_, hm t⟩))).re ≠ 1 / 2
    have hi : |3 * (t : ℝ) - 3 / 2| < 2 := abs_lt.2 (hm t).2
    obtain ⟨k, s, hs, hs', hs2, e, e'⟩ : ∃ (k : ℕ) (s : ℝ), 0 < s ∧ s < 1 ∧ s ≠ 1 / 2 ∧
        (P.bandPosition b ⟨x, 3 * t - 3 / 2⟩).re = 2 * k + s ∧
          (P.bandPosition b ⟨x, 3 * t - 3 / 2⟩).im < 1 := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hi
      rw [bandPosition]
      split_ifs with hc
      · exact ⟨P.fst b, 1 - x, by linarith, by linarith, fun e => h (by linarith),
          by simp [lowerEnd]; ring, by simp [lowerEnd]; linarith⟩
      · exact ⟨P.snd b, x, hx, hx', h, by simp [upperEnd]; ring, by simp [upperEnd]; linarith⟩
    have hk : ∀ j : ℕ, (2 * k + s : ℝ) ≠ 2 * j + 1 / 2 := fun j ej => by
      have e1 : (2 * k : ℝ) < 2 * j + 1 := by linarith
      have e2 : (2 * j : ℝ) < 2 * k + 1 := by linarith
      have e1' : 2 * k < 2 * j + 1 := by exact_mod_cast e1
      have e2' : 2 * j < 2 * k + 1 := by exact_mod_cast e2
      obtain rfl : k = j := by omega
      exact hs2 (by linarith)
    rw [position_bandMap]
    refine ⟨?_, fun h0 => hk 0 (by rw [← e, h0]; simp)⟩
    rintro (⟨j, hj, -⟩ | ⟨h1, -⟩)
    · exact hk j (e ▸ hj)
    · exact e'.ne h1

/-- Along a band the gap to the left of either leg is joined to the gap to the right of the
other. -/
theorem joinedIn_handle (b : Fin n) :
    JoinedIn (offSpine P) (P.unfold (between (P.fst b))) (P.unfold (between (P.snd b + 1))) ∧
      JoinedIn (offSpine P) (P.unfold (between (P.fst b + 1)))
        (P.unfold (between (P.snd b))) := by
  have h1 := joinedIn_leg (P := P) (P.fst b) (x := 1 - 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := joinedIn_leg (P := P) (P.snd b) (x := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := joinedIn_leg (P := P) (P.fst b) (x := 1 - 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  have h4 := joinedIn_leg (P := P) (P.snd b) (x := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  rw [if_pos (by norm_num)] at h1 h4
  rw [if_neg (by norm_num)] at h2 h3
  exact ⟨(h1.symm.trans (joinedIn_band b (by norm_num) (by norm_num) (by norm_num))).trans h2,
    (h3.symm.trans (joinedIn_band b (by norm_num) (by norm_num) (by norm_num))).trans h4⟩

open FactorizationHomology.Bridge

/-- In a sum of punctured tori all gaps are joined off the graph. -/
theorem joinedIn_puncturedTorus (g : ℕ) : ∀ i ≤ g,
    JoinedIn (offSpine (ofPattern (AGS.graphPattern g 0)))
      ((ofPattern (AGS.graphPattern g 0)).unfold (between 0))
      ((ofPattern (AGS.graphPattern g 0)).unfold (between (4 * i)))
  | 0, _ => joinedIn_of_box (j := 0) (a := -3 / 2) (b := 1 / 2) (c := 0) (d := 1) (by norm_num)
      (by norm_num) le_rfl (fun _ hz => Or.inl hz.2.1)
      (by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [between])
      (by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [between])
  | i + 1, hi => by
    have hf : ∀ b : Fin (2 * g), ((ofPattern (AGS.graphPattern g 0)).fst b : ℕ) =
        4 * (b / 2) + b % 2 ∧ ((ofPattern (AGS.graphPattern g 0)).snd b : ℕ) =
          4 * (b / 2) + b % 2 + 2 := AGS.foot_rep_puncturedTorus g
    have h1 := joinedIn_handle (P := ofPattern (AGS.graphPattern g 0)) ⟨2 * i, by omega⟩
    have h2 := joinedIn_handle (P := ofPattern (AGS.graphPattern g 0)) ⟨2 * i + 1, by omega⟩
    rw [(hf _).1, (hf _).2] at h1 h2
    simp only [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega,
      show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega] at h1 h2
    exact ((((joinedIn_puncturedTorus g i (by omega)).trans h1.1).trans h2.2.symm).trans
      h1.2.symm).trans h2.1

/-- The places above the first leg to the left and to the right are joined off the graph. -/
theorem joinedIn_top {g : ℕ} (hg : 0 < g) :
    JoinedIn (offSpine (ofPattern (AGS.graphPattern g 0)))
      ((ofPattern (AGS.graphPattern g 0)).unfold ⟨0, 2⟩)
      ((ofPattern (AGS.graphPattern g 0)).unfold ⟨1, 2⟩) := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  refine (joinedIn_of_rectangle (convex_Iio (1 / 2)) (convex_Ioi 0) (fun z hz => Or.inl hz.2)
    (fun z hz => ⟨?_, hz.1.ne⟩) ?_ ?_).trans (((joinedIn_puncturedTorus g g le_rfl).trans
      (joinedIn_of_rectangle (w := ⟨8 * g - 1 / 2, 2⟩) (convex_Ioi (8 * g - 3 / 2 : ℝ))
        (convex_Ioi 0) (fun z hz => Or.inl hz.2) (fun z hz => ⟨?_, ?_⟩) ?_ ?_)).trans
        (joinedIn_of_rectangle
          (convex_Ioi (1 / 2)) (convex_Ioi 1)
            (fun z hz => Or.inl (show (0 : ℝ) < z.im from zero_lt_one.trans hz.2))
              (fun z hz => ⟨?_, hz.1.ne'⟩) ?_ ?_))
  · have h1 : z.re < 1 / 2 := hz.1
    rintro (⟨k, hk, -⟩ | ⟨-, h, -⟩)
    · have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      linarith
    · linarith
  · constructor <;> norm_num
  · constructor <;> norm_num [between]
  · have h1 : (8 * g - 3 / 2 : ℝ) < z.re := hz.1
    rintro (⟨k, hk, -⟩ | ⟨-, -, h⟩)
    · have : ((k : ℕ) : ℝ) + 1 ≤ 4 * g := by exact_mod_cast (by omega : (k : ℕ) + 1 ≤ 4 * g)
      linarith
    · push_cast at h
      linarith
  · have h1 : (8 * g - 3 / 2 : ℝ) < z.re := hz.1
    linarith
  · exact ⟨by norm_num [between]; linarith, by norm_num [between]⟩
  · constructor <;> norm_num
  · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
    · exact h.not_gt hz.2
    · exact hz.2.ne' h
  · exact ⟨by norm_num; linarith, by norm_num⟩
  · constructor <;> norm_num

/-- The way at height `2` between two places. -/
def topPath (P : Canon.GluingPattern n) (x y : ℝ) : Path (P.unfold ⟨x, 2⟩) (P.unfold ⟨y, 2⟩) where
  toFun t := P.unfold ⟨x + t * (y - x), 2⟩
  continuous_toFun := P.continuousOn_unfold.comp_continuous
    (equivRealProdCLM.symm.continuous.comp (.prodMk (by fun_prop) continuous_const))
    fun _ => P.mem_range_position_of_im_pos two_pos
  source' := by simp
  target' := by simp

/-- The position at the time `t` on the way at height `2`. -/
theorem position_topPath (x y : ℝ) (t : I) :
    P.position (topPath P x y t) = ⟨x + t * (y - x), 2⟩ :=
  P.position_unfold_of_im_pos two_pos

/-- There are points that go once round the end. -/
theorem exists_goesRound_of_joinedIn
    (h : JoinedIn (offSpine P) (P.unfold ⟨0, 2⟩) (P.unfold ⟨1, 2⟩)) (m : ℤ) :
    ∃ (c : P.PointFamily 1) (p : Path c c), GoesRound p m := by
  obtain ⟨γ, hγ⟩ := h
  let q := (topPath P (1 / 2) 0).trans (γ.trans (topPath P 1 (1 / 2)))
  have hq : ∀ t : I, ((t : ℝ) ≤ 1 / 2 ∧ P.position (q t) = ⟨1 / 2 - t, 2⟩) ∨
      (1 / 2 < (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4 ∧ q t ∈ offSpine P) ∨
      (3 / 4 < (t : ℝ) ∧ P.position (q t) = ⟨1 / 2 + 2 * (1 - t), 2⟩) := fun t => by
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · refine .inl ⟨h1, ?_⟩
      rw [Path.trans_apply, dif_pos h1, position_topPath]
      congr 1
      show 1 / 2 + 2 * (t : ℝ) * (0 - 1 / 2) = 1 / 2 - t
      ring
    have e := (Path.trans_apply (topPath P (1 / 2) 0) (γ.trans (topPath P 1 (1 / 2))) t).trans
      ((dif_neg h1).trans (Path.trans_apply _ _ _))
    by_cases h2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
    · exact .inr (.inl ⟨not_le.1 h1, by linarith, (e.trans (dif_pos h2)) ▸ hγ _⟩)
    · refine .inr (.inr ⟨by linarith, (congrArg P.position (e.trans (dif_neg h2))).trans ?_⟩)
      rw [position_topPath]
      congr 1
      show 1 + (2 * (2 * (t : ℝ) - 1) - 1) * (1 / 2 - 1) = 1 / 2 + 2 * (1 - t)
      ring
  let v : I → ℂ := fun t => exp ((2 * π * m * t : ℝ) * Complex.I)
  have hv : ∀ t, v t ≠ 0 := fun t => exp_ne_zero _
  have hv1 : v 1 = 1 := by
    rw [← exp_int_mul_two_pi_mul_I m]
    refine congrArg exp ?_
    push_cast [Icc.coe_one]
    ring
  let p : Path (⟨fun _ => (P.unfold ⟨1 / 2, 2⟩, 1), Function.injective_of_subsingleton _,
      fun _ => one_ne_zero⟩ : P.PointFamily 1) ⟨fun _ => (P.unfold ⟨1 / 2, 2⟩, 1),
        Function.injective_of_subsingleton _, fun _ => one_ne_zero⟩ :=
    { toFun := fun t => ⟨fun _ => (q t, v t), Function.injective_of_subsingleton _, fun _ => hv t⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun _ => q.continuous.prodMk
        (by fun_prop)) _
      source' := Subtype.ext (funext fun _ => Prod.ext q.source (by simp [v]))
      target' := Subtype.ext (funext fun _ => Prod.ext q.target hv1) }
  refine ⟨_, p, ?_, ?_, ?_, ?_, ?_, fun t => 2 * π * m * t, by fun_prop, ?_,
    fun t => ⟨1, one_pos, ?_⟩⟩
  · intro t
    have h2 : ∀ x : ℝ, (⟨x, 2⟩ : ℂ) ∉ spine n := by
      rintro x (⟨-, -, h⟩ | ⟨h, -⟩) <;> norm_num at h
    change P.position (q t) ∉ spine n
    rcases hq t with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact h ▸ h2 _
    · exact h.1
    · exact h ▸ h2 _
  · exact congrArg re (P.position_unfold_of_im_pos (z := ⟨1 / 2, 2⟩) two_pos)
  · intro t h0 h1
    change (P.position (q t)).re ≠ 1 / 2
    rcases hq t with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · rw [h]
      exact fun e => h0 (Subtype.ext (by simpa using e))
    · exact h.2
    · rw [h]
      exact fun e => h1 (Subtype.ext (by
        have e : 1 / 2 + 2 * (1 - (t : ℝ)) = 1 / 2 := e
        show (t : ℝ) = 1
        linarith))
  · refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).eventually_mem
      (show (0 : I) ∈ Subtype.val ⁻¹' Iio (1 / 2 : ℝ) by simp)] with t ht h0
    have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm)
    change (P.position (q t)).re < 1 / 2
    rcases hq t with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      exact sub_lt_self _ h0'
    · exact absurd ht h.not_gt
    · exact absurd ht (by simp; linarith)
  · refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).eventually_mem
      (show (1 : I) ∈ Subtype.val ⁻¹' Ioi (3 / 4 : ℝ) by norm_num)] with t ht h1
    have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)
    change 1 / 2 < (P.position (q t)).re
    have ht : 3 / 4 < (t : ℝ) := ht
    rcases hq t with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith
    · rw [h]
      show 1 / 2 < 1 / 2 + 2 * (1 - (t : ℝ))
      linarith
  · simp
  · simp [p, v]

/-- **There is a framed point that goes once round the end** of a sum of `g > 0` punctured tori, its
framing turning any number of times. -/
theorem exists_goesRound {g : ℕ} (hg : 0 < g) (m : ℤ) :
    ∃ (c : (ofPattern (AGS.graphPattern g 0)).PointFamily 1) (p : Path c c), GoesRound p m :=
  exists_goesRound_of_joinedIn (joinedIn_top hg) m

end FurtherNotions.ModuliAlgebra

end

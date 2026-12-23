/-
The flat picture of a cable of which two neighbouring strands turn back.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CrossingPlane
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripPictures

/-!
# Two neighbouring strands which turn back

In the coordinates round a crossing the arcs of one smoothing join two neighbouring strands of a
cable, one above the crossing and one below it.  With the other strands they are a web, so there is
a flat picture along them.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.turnPlace`, `FurtherTheorems.GraphLikeBasis.turnArc`: the upper arc.

## Main results

* `FurtherTheorems.GraphLikeBasis.hasWeb_arc`: an arc with both ends on the upper edge.
* `FurtherTheorems.GraphLikeBasis.isConnected_turnbackLines`
* `FurtherTheorems.GraphLikeBasis.exists_turnbackArcs`
-/

noncomputable section

open Function GilmerMasbaum FurtherNotions.PointAction Set
open scoped ContDiff Topology

namespace FurtherTheorems.GraphLikeBasis

/-- An embedded arc with both ends on the upper edge of a strip is a web, when its levels are the
same from both ends. -/
theorem hasWeb_arc {γ : ℝ → ℝ × ℝ} {lo hi : ℝ} (hγ : ContDiff ℝ ∞ γ) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : Injective γ) (hsymm : ∀ t, (γ (1 - t)).2 = (γ t).2)
    (h0 : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = (γ 0).1) (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (γ (1 - t)).1 = (γ 1).1)
    (hlev : (γ 0).2 = hi) (hslope : startSlope γ < 0)
    (hinner : ∀ t ∈ Ioo (0 : ℝ) 1, (γ t).2 ∈ Ioo lo hi) (hfar : ∀ v ∈ Icc lo hi, |v| ≠ 24)
    (hlh : lo ≤ hi) : HasWeb ∅ {(γ 0).1, (γ 1).1} lo hi (γ '' Icc 0 1) := by
  set Γ : Bool → ℝ → ℝ × ℝ := fun z t => bif z then γ (1 - t) else γ t with hΓ
  have hlevel : ∀ z t, (Γ z t).2 = (γ t).2 := by rintro (_ | _) t <;> simp [hΓ, hsymm]
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).2 ∈ Icc lo hi := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · rw [hlev]
      exact right_mem_Icc.2 hlh
    rcases eq_or_lt_of_le ht.2 with rfl | h'
    · rw [← hsymm, sub_self, hlev]
      exact right_mem_Icc.2 hlh
    · exact Ioo_subset_Icc_self (hinner t ⟨h, h'⟩)
  have hmeet : ∀ z z' s t, Γ z s = Γ z' t → (z' = z ∧ t = s) ∨ (z' = !z ∧ t = 1 - s) := by
    rintro (_ | _) (_ | _) s t e <;> have e := hinj e <;> simp <;> linarith
  refine ⟨Bool, inferInstance, Γ, not, id, ?_, ?_⟩
  swap
  · refine Subset.antisymm (iUnion_subset ?_) (subset_iUnion (fun z => Γ z '' Icc 0 1) false)
    rintro (_ | _) _ ⟨t, ht, rfl⟩
    exacts [⟨t, ht, rfl⟩, ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩]
  exact
    { contDiff := by
        rintro (_ | _)
        exacts [hγ, hγ.comp (contDiff_const.sub contDiff_id)]
      immersed := by
        rintro (_ | _) t -
        · exact hd t
        · simpa [hΓ, deriv_comp_const_sub] using hd (1 - t)
      rev_ne := by simp
      rev_rev := by simp
      rev_apply := by rintro (_ | _) t <;> simp [hΓ]
      upright := by
        rintro (_ | _)
        · exact h0
        · simpa [hΓ] using h1
      mate_mate := fun _ => rfl
      mate_apply := fun _ => rfl
      turn := fun z hz => absurd rfl hz
      start_eq := fun z z' e => (hmeet z z' 0 0 e).imp And.left fun h => absurd h.2 (by norm_num)
      eq_or_eq := fun z z' s _ t _ => hmeet z z' s t
      inner := fun z t ht => hlevel z t ▸ hinner t ht
      start_inner := fun z hz => absurd rfl hz
      free := fun z _ => .inr ⟨by cases z <;> simp [hΓ], (hlevel z 0).trans hlev, by
        rwa [startSlope, funext (hlevel z)]⟩
      bottom := fun u hu => hu.elim
      top := by
        rintro u (rfl | rfl)
        · exact ⟨false, rfl, Prod.ext rfl hlev⟩
        · exact ⟨true, rfl, Prod.ext (by simp [hΓ]) ((hlevel true 0).trans hlev)⟩
      crossing := fun z t ht e => absurd e (hfar _ (hlevel z t ▸ hIcc t ht)) }

/-! ### The arcs of the other smoothing -/

/-- Away from its middle the arc is as far from the crossing as along it. -/
theorem armWidth_eq_or (τ : ℝ) : armWidth τ = |τ| ∨ armWidth τ ≤ 1 :=
  (le_total (1 / 2) |τ|).imp armWidth_of_le_abs fun h => by linarith [armWidth_le τ]

/-- The place of an arc of the other smoothing at `τ` along it. -/
def turnPlace (x y τ : ℝ) : ℝ := armPlace x y (τ / armWidth (armWidth τ))

/-- The upper arc of the other smoothing, from the level `9` back to it. -/
def turnArc (x y t : ℝ) : ℝ × ℝ :=
  (turnPlace x y (11 / 2 * (2 * t - 1)), 7 / 2 + armWidth (11 / 2 * (2 * t - 1)))

variable {x y : ℝ}

/-- The arc lies between the two strands. -/
theorem turnPlace_mem (h : x < y) (τ : ℝ) : turnPlace x y τ ∈ Icc x y := by
  have h1 : |τ / armWidth (armWidth τ)| ≤ 1 := by
    rw [abs_div, abs_of_pos (armWidth_pos _), div_le_one (armWidth_pos _)]
    exact (abs_le_armWidth τ).trans ((le_abs_self _).trans (abs_le_armWidth _))
  have hm := (strictMono_armPlace h).monotone
  exact ⟨armPlace_neg_one.symm.trans_le (hm (abs_le.1 h1).1),
    (hm (abs_le.1 h1).2).trans_eq armPlace_one⟩

/-- Away from its middle the arc follows the second strand or the first one. -/
theorem turnPlace_eq {τ : ℝ} : (1 / 2 ≤ τ → turnPlace x y τ = y) ∧
    (τ ≤ -(1 / 2) → turnPlace x y τ = x) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : armWidth τ = τ := by
      rw [armWidth_of_le_abs (h.trans (le_abs_self _)), abs_of_pos (by linarith)]
    rw [turnPlace, h0, h0, div_self (by linarith), armPlace_one]
  · have h0 : armWidth (-τ) = -τ := by
      rw [armWidth_of_le_abs ((by linarith : 1 / 2 ≤ -τ).trans (le_abs_self _)),
        abs_of_pos (by linarith)]
    rw [turnPlace, ← armWidth_neg τ, h0, h0, div_neg, div_self (by linarith), armPlace_neg_one]

/-- The places of the arc are smooth. -/
theorem contDiff_turnPlace : ContDiff ℝ ∞ (turnPlace x y) :=
  contDiff_armPlace.comp (contDiff_id.div (contDiff_armWidth.comp contDiff_armWidth)
    fun _ => (armWidth_pos _).ne')

/-- The upper arc is embedded. -/
theorem turnArc_spec (h : x < y) : ContDiff ℝ ∞ (turnArc x y) ∧ (∀ t, deriv (turnArc x y) t ≠ 0) ∧
    Injective (turnArc x y) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => 11 / 2 * (2 * t - 1) := by fun_prop
  have hγ : ContDiff ℝ ∞ (turnArc x y) := (contDiff_turnPlace.comp hs).prodMk
    (contDiff_const.add (contDiff_armWidth.comp hs))
  refine ⟨hγ, fun t e => ?_, fun t u e => ?_⟩
  · have hd := (hγ.differentiable (by simp) t).hasDerivAt
    rw [e] at hd
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun t => armWidth (11 / 2 * (2 * t - 1))) 0 t := by
      simpa [turnArc, Function.comp_def] using
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).sub_const (7 / 2)
    have h3 := (contDiff_armWidth.differentiable (by simp) _).hasDerivAt.comp t h2
    have h4 : HasDerivAt (fun t : ℝ => 11 / 2 * (2 * t - 1)) 11 t :=
      ((((hasDerivAt_id' t).const_mul 2).sub_const 1).const_mul (11 / 2)).congr_deriv (by norm_num)
    obtain ⟨D, hD, h5⟩ := hasDerivAt_armPlace h
      (11 / 2 * (2 * t - 1) / armWidth (armWidth (11 / 2 * (2 * t - 1))))
    have h6 := HasDerivAt.comp (h₂ := armPlace x y) t h5 (h4.div h3 (armWidth_pos _).ne')
    have h7 : (0 : ℝ) = _ := h1.unique h6
    simp [(armWidth_pos _).ne', hD.ne'] at h7
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e2 := add_left_cancel e2
    have e1 := (strictMono_armPlace h).injective e1
    rw [e2, div_left_inj' (armWidth_pos _).ne'] at e1
    linarith

/-- The upper arc is a web over the two strands. -/
theorem hasWeb_turnArc (h : x < y) : HasWeb ∅ {x, y} (-2) 9 (turnArc x y '' Icc 0 1) := by
  obtain ⟨hγ, hd, hinj⟩ := turnArc_spec h
  have hsymm : ∀ t, (turnArc x y (1 - t)).2 = (turnArc x y t).2 := fun t => by
    simp only [turnArc]
    rw [← armWidth_neg]
    ring_nf
  have hlow : ∀ t ≤ 2 / 5, turnArc x y t = (x, 9 - 11 * t) := fun t ht => by
    rw [turnArc, turnPlace_eq.2 (by linarith), armWidth_of_le_abs (le_abs.2 (.inr (by linarith))),
      abs_of_neg (by linarith)]
    exact Prod.ext rfl (by ring)
  have hhigh : ∀ t, 3 / 5 ≤ t → (turnArc x y t).1 = y := fun t ht => turnPlace_eq.1 (by linarith)
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 2 / 5 := Iic_mem_nhds (by norm_num)
  have hweb := hasWeb_arc (lo := -2) (hi := 9) hγ hd hinj hsymm ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · rwa [hlow 0 (by norm_num), hhigh 1 (by norm_num)] at hweb
  · filter_upwards [h0] with t ht
    rw [hlow t ht, hlow 0 (by norm_num)]
  · filter_upwards [h0] with t ht
    rw [hhigh _ (by linarith), hhigh 1 (by norm_num)]
  · rw [hlow 0 (by norm_num)]
    norm_num
  · have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul (11 : ℝ)).const_sub 9
    rw [startSlope, Filter.EventuallyEq.deriv_eq
      (h0.mono fun t ht => congrArg Prod.snd (hlow t ht)), hd.deriv]
    norm_num
  · intro t ht
    have h1 : |11 / 2 * (2 * t - 1)| < 11 / 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := armWidth_pos (11 / 2 * (2 * t - 1))
    refine ⟨show -2 < 7 / 2 + _ by linarith, show 7 / 2 + _ < (9 : ℝ) from ?_⟩
    rcases le_total (1 / 2) |11 / 2 * (2 * t - 1)| with h3 | h3
    · linarith [armWidth_of_le_abs h3]
    · linarith [armWidth_le (11 / 2 * (2 * t - 1))]
  · intro v hv e
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]

variable {n : ℕ} {k k' : Fin n}

/-- The column over two strands which turn back is kept apart from the others, and connected. -/
theorem isConnected_turnbackLines (hk : (k : ℕ) + 1 = k') :
    IsConnected (turnbackLines n k k' ∩ columnShare n k k' (7 / 2)) ∧
      turnbackLines n k k' ⊆ columnGuard n k k' (7 / 2) := by
  have hlt : strandPlace n k 0 < strandPlace n k' 0 :=
    (strandPlace_spec n).1 (Fin.lt_def.2 (by omega))
  refine isConnected_columnShare
    (C := (fun τ => (turnPlace (strandPlace n k 0) (strandPlace n k' 0) τ, 7 / 2 - armWidth τ)) ''
      Icc (-(55 / 2)) (55 / 2))
    ((isConnected_Icc (by norm_num)).image _ (contDiff_turnPlace.continuous.prodMk
      (continuous_const.sub contDiff_armWidth.continuous)).continuousOn) ?_ ?_ ?_
  · rintro _ ⟨τ, hτ, rfl⟩
    have h1 := armWidth_pos τ
    refine ⟨⟨?_, by dsimp only; linarith⟩, .inr ⟨τ, ?_, rfl⟩⟩
    · rcases armWidth_eq_or τ with h | h <;> dsimp only <;> linarith [abs_le.2 hτ]
    · dsimp only
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos h1]
  · rintro _ ⟨τ, -, rfl⟩
    obtain ⟨h1, h2⟩ := turnPlace_mem hlt τ
    exact ⟨sub_lt_self _ (armWidth_pos τ),
      ((strandPlace_lt_iff k k (-1) 0).2 (by linarith)).trans_le h1,
      h2.trans_lt ((strandPlace_lt_iff k' k' 0 1).2 (by linarith))⟩
  · rintro p ⟨hp, ⟨r, h, h', hr⟩ | ⟨τ, hτ, hp1⟩⟩
    · refine .inr (.inl fun h1 => ?_)
      rw [hr] at h1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h2 | h2
      · have : (r : ℝ) + 1 ≤ k := by exact_mod_cast h2
        exact ((strandPlace_lt_iff r k 0 (-2)).2 (by linarith)).not_ge h1.1
      · have : (k' : ℝ) + 1 ≤ r := by
          have := Fin.val_ne_of_ne h'
          exact_mod_cast (by omega : (k' : ℕ) + 1 ≤ r)
        exact ((strandPlace_lt_iff k' r 2 0).2 (by linarith)).not_ge h1.2
    rcases le_or_gt p.2 (7 / 2) with h | h
    · rw [abs_of_nonpos (by linarith)] at hτ
      refine .inl ⟨τ, abs_le.1 ?_, Prod.ext hp1.symm (by dsimp only; linarith)⟩
      linarith [abs_le_armWidth τ, hp.1]
    · exact .inr (.inr h)

/-- **Two neighbouring strands which turn back**: there is a flat picture along them and the other
strands of the cable, which keeps the column over the two strands apart. -/
theorem exists_turnbackArcs (hk : (k : ℕ) + 1 = k') :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture n n (turnbackLines n k k') b a ∧
        Skein.bandSet b ∪ Skein.arcSet a ⊆ columnGuard n k k' (7 / 2) ∪
          strandBands n (Icc (-24) (-22)) ∪ strandBands n (Icc 22 24) ∧
        IsConnected (turnbackLines n k k' ∩ columnShare n k k' (7 / 2)) := by
  classical
  set X : Fin n → ℝ := fun r => strandPlace n r 0
  obtain ⟨hmono, hX⟩ := strandPlace_spec n
  have hlt : X k < X k' := hmono (Fin.lt_def.2 (by omega))
  -- the web
  have hmid : ∀ v ∈ Icc (-2 : ℝ) 9, |v| ≠ 24 := fun v hv e => by
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  let e := Fintype.equivFin {r : Fin n // r ≠ k ∧ r ≠ k'}
  have hu := hasWeb_turnArc hlt
  have hd := hu.mirror (by norm_num) 7 fun v hv e => by
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have hl := hasWeb_lines (x := fun i => X (e.symm i))
    (hmono.injective.comp (Subtype.val_injective.comp e.symm.injective))
    (by norm_num : (-2 : ℝ) < 9) fun v hv h => absurd h (hmid v hv)
  norm_num at hd
  have hends : {X k, X k'} ∪ range (fun i => X (e.symm i)) = range X := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ((rfl | rfl) | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩
    · rintro _ ⟨r, rfl⟩
      by_cases h : r = k
      · exact .inl (.inl (h ▸ rfl))
      by_cases h' : r = k'
      · exact .inl (.inr (h' ▸ rfl))
      · exact .inr ⟨e ⟨r, h, h'⟩, by simp⟩
  -- the three parts of the web
  have hup : ∀ z ∈ turnArc (X k) (X k') '' Icc 0 1, 7 / 2 < z.2 ∧ z.1 ∈ Icc (X k) (X k') := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨lt_add_of_pos_right _ (armWidth_pos _), turnPlace_mem hlt _⟩
  have hdown : ∀ z ∈ Canon.BHMVPlanar.mirror 7 '' (turnArc (X k) (X k') '' Icc 0 1),
      z.2 < 7 / 2 ∧ z.1 ∈ Icc (X k) (X k') := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨show 7 - z.2 < 7 / 2 by linarith [(hup z hz).1], (hup z hz).2⟩
  have hweb := (hu.beside hd (disjoint_left.2 fun z h h' =>
    (hup z h).1.not_gt (hdown z h').1)).beside hl (disjoint_left.2 fun z h ⟨_, i, hi⟩ => by
      have h1 := h.elim (fun h => (hup z h).2) fun h => (hdown z h).2
      rw [hi] at h1
      have h2 := Fin.le_def.1 (hmono.le_iff_le.1 h1.1)
      have h3 := Fin.le_def.1 (hmono.le_iff_le.1 h1.2)
      have h4 := Fin.val_ne_of_ne (e.symm i).2.1
      have h5 := Fin.val_ne_of_ne (e.symm i).2.2
      omega)
  rw [empty_union, union_empty, hends] at hweb
  set T := turnArc (X k) (X k') '' Icc 0 1 ∪
    Canon.BHMVPlanar.mirror 7 '' (turnArc (X k) (X k') '' Icc 0 1) ∪
      {p | p.2 ∈ Icc (-2) 9 ∧ ∃ i, p.1 = X (e.symm i)}
  -- far from the crossing the strands are straight
  have hfar : ∀ z : ℝ × ℝ, 2 ≤ |z.2 - 7 / 2| → ((∃ r, z.1 = X r) ↔
      (∃ r, r ≠ k ∧ r ≠ k' ∧ z.1 = X r) ∨
        ∃ τ, |z.2 - 7 / 2| = armWidth τ ∧ z.1 = turnPlace (X k) (X k') τ) := fun z hz => by
    constructor
    · rintro ⟨r, hr⟩
      have h1 := armWidth_of_le_abs (u := |z.2 - 7 / 2|) (by rw [abs_abs]; linarith)
      rw [abs_abs] at h1
      by_cases h : r = k
      · refine .inr ⟨-|z.2 - 7 / 2|, by rw [armWidth_neg, h1], ?_⟩
        rw [turnPlace_eq.2 (by linarith), hr, h]
      by_cases h' : r = k'
      · exact .inr ⟨|z.2 - 7 / 2|, h1.symm, by rw [turnPlace_eq.1 (by linarith), hr, h']⟩
      · exact .inl ⟨r, h, h', hr⟩
    · rintro (⟨r, -, -, hr⟩ | ⟨τ, hτ, hr⟩)
      · exact ⟨r, hr⟩
      have h1 : 1 / 2 ≤ |τ| := by
        rcases armWidth_eq_or τ with h | h <;> linarith
      rcases le_abs.1 h1 with h | h
      · exact ⟨k', hr.trans (turnPlace_eq.1 h)⟩
      · exact ⟨k, hr.trans (turnPlace_eq.2 (by linarith))⟩
  have hset : T ∪ strandLines n (Icc (-24) (-2)) ∪ strandLines n (Icc 9 24) =
      turnbackLines n k k' := by
    ext z
    constructor
    · rintro ((((⟨t, ht, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩) | ⟨hz, i, hi⟩) | ⟨hz, h⟩) | ⟨hz, h⟩)
      · have h1 := hu.snd_mem (by norm_num) ⟨t, ht, rfl⟩
        refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, .inr ⟨_, ?_, rfl⟩⟩
        rw [turnArc, add_sub_cancel_left, abs_of_pos (armWidth_pos _)]
      · have h1 := hu.snd_mem (by norm_num) ⟨t, ht, rfl⟩
        refine ⟨⟨show -24 ≤ 7 - _ by linarith [h1.2], show 7 - _ ≤ (24 : ℝ) by linarith [h1.1]⟩,
          .inr ⟨_, ?_, rfl⟩⟩
        show |7 - (7 / 2 + armWidth _) - 7 / 2| = _
        rw [show ∀ u : ℝ, 7 - (7 / 2 + u) - 7 / 2 = -u by intro u; ring, abs_neg,
          abs_of_pos (armWidth_pos _)]
      · exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
          .inl ⟨_, (e.symm i).2.1, (e.symm i).2.2, hi⟩⟩
      · exact ⟨⟨hz.1, by linarith [hz.2]⟩, (hfar z (le_abs.2 (.inr (by linarith [hz.2])))).1 h⟩
      · exact ⟨⟨by linarith [hz.1], hz.2⟩, (hfar z (le_abs.2 (.inl (by linarith [hz.1])))).1 h⟩
    · rintro ⟨hz, h⟩
      rcases le_or_gt z.2 (-2) with h1 | h1
      · exact .inl (.inr ⟨⟨hz.1, h1⟩, (hfar z (le_abs.2 (.inr (by linarith)))).2 h⟩)
      rcases le_or_gt 9 z.2 with h2 | h2
      · exact .inr ⟨⟨h2, hz.2⟩, (hfar z (le_abs.2 (.inl (by linarith)))).2 h⟩
      refine .inl (.inl ?_)
      obtain ⟨r, h, h', hr⟩ | ⟨τ, hτ, hz1⟩ := h
      · exact .inr ⟨⟨h1.le, h2.le⟩, e ⟨r, h, h'⟩, by simpa using hr⟩
      have h3 := abs_le.1 ((abs_le_armWidth τ).trans (hτ.symm.trans_le (abs_le.2
        ⟨by linarith, by linarith⟩ : |z.2 - 7 / 2| ≤ 11 / 2)))
      have h4 : 11 / 2 * (2 * (1 / 2 + τ / 11) - 1) = τ := by ring
      have h5 : 1 / 2 + τ / 11 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h3.1], by linarith [h3.2]⟩
      rcases le_total (7 / 2) z.2 with h6 | h6
      · rw [abs_of_nonneg (by linarith)] at hτ
        refine .inl (.inl ⟨_, h5, ?_⟩)
        rw [turnArc, h4]
        exact Prod.ext hz1.symm (by dsimp only; linarith)
      · rw [abs_of_nonpos (by linarith)] at hτ
        refine .inl (.inr ⟨_, ⟨_, h5, rfl⟩, ?_⟩)
        rw [turnArc, h4]
        exact Prod.ext hz1.symm (show 7 - (7 / 2 + armWidth τ) = z.2 by linarith)
  have hwin : ∀ z ∈ T, |z.1 - 3| < 3 / 2 := by
    have h1 := fun r => abs_lt.1 (hX r)
    have h2 : ∀ u ∈ Icc (X k) (X k'), |u - 3| < 3 / 2 := fun u hu =>
      abs_lt.2 ⟨by linarith [(h1 k).1, hu.1], by linarith [(h1 k').2, hu.2]⟩
    rintro z ((h | h) | ⟨-, i, hi⟩)
    exacts [h2 _ (hup z h).2, h2 _ (hdown z h).2, hi ▸ hX _]
  obtain ⟨hconn, hguard⟩ := isConnected_turnbackLines hk
  obtain ⟨N, M, b, a, hp, hsub⟩ := exists_flatPicture ⟨n, rfl⟩ hweb hwin
    (isOpen_columnGuard n k k' (7 / 2)) (hset.trans_subset hguard)
  exact ⟨N, M, b, a, hset ▸ hp, hsub, hconn⟩

end FurtherTheorems.GraphLikeBasis

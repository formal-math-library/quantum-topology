/-
Two nested Jordan curves and an arc between them are round circles and a radial segment.
-/
import Canon.Lemmas.Jordan.CutCompletion
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Jordan.Tripods

/-!
# Spanning arcs of an annulus

An arc between two nested Jordan curves runs in the closed region between them.  A homeomorphism of
the plane carries the two curves onto the circles of radii one and two about the origin and the arc
onto a radial segment.

## Main results

* `Jordan.exists_homeomorph_extend_cell`: an embedding of a closed Jordan domain extends to the
  plane.
* `Jordan.exists_second_arc`: a second spanning arc apart from a given one.
* `Jordan.exists_homeomorph_spanning_arc`: the arc made radial.
-/

open Set Metric Function Topology

namespace Jordan

variable {J L : Set ℂ} {p q : ℂ} {γ : Circle → ℂ}

/-- An embedding of a closed Jordan domain into the plane extends to a homeomorphism of the
plane. -/
theorem exists_homeomorph_extend_cell (hJ : IsJordanCurve J) {f : ℂ → ℂ}
    (hf : ContinuousOn f (cell J)) (hi : InjOn f (cell J)) : ∃ G : ℂ ≃ₜ ℂ, EqOn G f (cell J) := by
  obtain ⟨hJ', hcell⟩ := image_cell_eq hJ hf hi
  have hJc : J ⊆ cell J := subset_union_right
  obtain ⟨P, hP⟩ := exists_homeomorph_plane hJ hJ' (hf.mono hJc) (hi.mono hJc) rfl
  obtain ⟨g, -, hg⟩ := hJ.exists_homeomorph_of_eqOn (H := P.symm ∘ f)
    (P.symm.continuous.comp_continuousOn hf) (P.symm.injective.comp_injOn hi)
    (by
      rw [image_comp, hcell, ← cell_image, ← hP.image_eq, ← image_comp,
        P.symm_comp_self, image_id])
    (fun z hz => by simp [← hP hz])
  exact ⟨g.trans P, fun z hz => by simp [hg hz]⟩

/-- Coordinates `(ζ, s)` on the closed region between two nested Jordan curves come from a
homeomorphism of the plane which carries it onto the round annulus: the point `(ζ, s)` is
`(1 + s) ζ`. -/
theorem exists_homeomorph_of_annulus_map (hγ : Continuous γ) (hinj : Injective γ)
    (hJ : IsJordanCurve J) (h01 : range γ ⊆ inside J) {G : ℂ → Circle × ℝ}
    (hc : ContinuousOn G (cell J \ inside (range γ)))
    (hi : InjOn G (cell J \ inside (range γ)))
    (hm : G '' (cell J \ inside (range γ)) = univ ×ˢ Icc 0 1)
    (h0 : ∀ ζ, G (γ ζ) = (ζ, 0)) (h1 : G '' J = univ ×ˢ {1}) :
    ∃ Ψ : ℂ ≃ₜ ℂ, (∀ ζ, Ψ (γ ζ) = ζ) ∧ Ψ '' J = sphere 0 2 ∧
      ∀ z ∈ cell J \ inside (range γ), Ψ z = ((1 + (G z).2 : ℝ) : ℂ) * (G z).1 := by
  have hK : IsJordanCurve (range γ) := ⟨γ, hγ, hinj, rfl⟩
  have hs : ∀ z ∈ cell J \ inside (range γ), (G z).2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    (hm ▸ mem_image_of_mem G hz : G z ∈ univ ×ˢ Icc (0 : ℝ) 1).2
  set f : ℂ → ℂ := fun z => ((1 + (G z).2 : ℝ) : ℂ) * (G z).1 with hfdef
  have hnorm : ∀ z ∈ cell J \ inside (range γ), ‖f z‖ = 1 + (G z).2 := fun z hz =>
    norm_ofReal_mul_circle (by linarith [(hs z hz).1]) _
  have hfc : ContinuousOn f (cell J \ inside (range γ)) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add hc.snd)).mul
      (continuous_subtype_val.comp_continuousOn hc.fst)
  have hfi : InjOn f (cell J \ inside (range γ)) := fun z hz w hw h => by
    have h2 : (G z).2 = (G w).2 := by
      have := congrArg norm h
      rw [hnorm z hz, hnorm w hw] at this
      linarith
    refine hi hz hw (Prod.ext (Subtype.ext ?_) h2)
    simp only [hfdef, h2] at h
    exact mul_left_cancel₀ (by
      have := (hs w hw).1
      exact_mod_cast (by linarith : 1 + (G w).2 ≠ 0)) h
  have hγR : range γ ⊆ cell J \ inside (range γ) := fun z hz =>
    ⟨Or.inl (h01 hz), fun h => disjoint_left.1 (disjoint_inside _) h hz⟩
  have hfγ : ∀ ζ, f (γ ζ) = ζ := fun ζ => by simp [hfdef, h0]
  have hfK : f '' range γ = sphere 0 1 := by
    rw [← range_comp]
    ext z
    simp only [mem_range, comp_apply, hfγ, mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨ζ, hζ⟩ => hζ ▸ Circle.norm_coe ζ,
      fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  obtain ⟨H, hHc, hHi, hHm, hHe⟩ := exists_homeomorph_cell hK
    (isJordanCurve_sphere one_pos) (hfc.mono hγR) (hfi.mono hγR) hfK
  have hinter : (cell J \ inside (range γ)) ∩ cell (range γ) = range γ :=
    Subset.antisymm (fun z hz => hz.2.resolve_left hz.1.2) fun z hz => ⟨hγR hz, Or.inr hz⟩
  have hunion : (cell J \ inside (range γ)) ∪ cell (range γ) = cell J :=
    Subset.antisymm (union_subset sdiff_subset (hJ.cell_subset_of_subset_inside hK h01))
      fun z hz => by
        by_cases h : z ∈ inside (range γ)
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨hz, h⟩
  obtain ⟨k, hkc, hki, hk1, -⟩ := exists_glue_of_isClosed
    (hJ.isCompact_cell.isClosed.sdiff hK.isOpen_inside) hK.isCompact_cell.isClosed hfc hHc hfi hHi
    (by rw [hinter]; exact hHe.symm) (by
      rw [hinter, hfK, hHm, cell.eq_1 (sphere 0 1), inside_sphere one_pos, ball_union_sphere]
      rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
      rw [mem_closedBall_zero_iff] at hz'
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm hz' ?_
      rw [hnorm z hz]
      linarith [(hs z hz).1])
  rw [hunion] at hkc hki
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_extend_cell hJ hkc hki
  have hΨf : EqOn Ψ f (cell J \ inside (range γ)) := fun z hz => (hΨ hz.1).trans (hk1 hz)
  have hJR : J ⊆ cell J \ inside (range γ) := fun z hz =>
    ⟨Or.inr hz, fun h => disjoint_left.1 (disjoint_inside J)
      (hJ.subset_inside_of_isOpen hK.isOpen_inside
        ((inside_subset_cell _).trans (hJ.cell_subset_of_subset_inside hK h01)) h) hz⟩
  refine ⟨Ψ, fun ζ => (hΨf (hγR (mem_range_self ζ))).trans (hfγ ζ), ?_, hΨf⟩
  rw [(hΨf.mono hJR).image_eq]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have : (G w).2 = 1 := (h1.subset (mem_image_of_mem G hw)).2
    rw [mem_sphere_zero_iff_norm, hnorm w (hJR hw), this]
    norm_num
  · intro hz
    have hu : ‖z / 2‖ = 1 := by
      rw [norm_div, mem_sphere_zero_iff_norm.1 hz, Complex.norm_ofNat]
      norm_num
    obtain ⟨w, hw, hGw⟩ : ((⟨z / 2, mem_sphere_zero_iff_norm.2 hu⟩, 1) : Circle × ℝ) ∈ G '' J :=
      h1 ▸ ⟨mem_univ _, rfl⟩
    refine ⟨w, hw, ?_⟩
    simp only [hfdef, hGw]
    push_cast
    ring

/-- Two nested Jordan curves are carried onto concentric round circles, the inner one with its
parameters. -/
theorem exists_homeomorph_concentric (hγ : Continuous γ) (hinj : Injective γ)
    (hJ : IsJordanCurve J) (h01 : range γ ⊆ inside J) :
    ∃ Ψ : ℂ ≃ₜ ℂ, (∀ ζ, Ψ (γ ζ) = ζ) ∧ Ψ '' J = sphere 0 2 := by
  obtain ⟨a, ha⟩ := (IsJordanCurve.isConnected_inside ⟨γ, hγ, hinj, rfl⟩).nonempty
  let T := Homeomorph.addRight (-a)
  have hTγ : range (T ∘ γ) = T '' range γ := range_comp _ _
  have h01' : range (T ∘ γ) ⊆ inside (T '' J) := by
    rw [hTγ, inside_image]
    exact image_mono h01
  obtain ⟨G, hc, hi, hm, h0, h1⟩ := exists_annulus_map_nested (T.continuous.comp hγ)
    (T.injective.comp hinj) (by rw [hTγ, inside_image]; exact ⟨a, ha, by simp [T]⟩) (hJ.image T)
    h01'
  obtain ⟨Ψ, hΨγ, hΨJ, -⟩ := exists_homeomorph_of_annulus_map (T.continuous.comp hγ)
    (T.injective.comp hinj) (hJ.image T) h01' hc hi hm h0 h1
  exact ⟨T.trans Ψ, hΨγ, by rw [← hΨJ, ← image_comp]; rfl⟩

/-- **A second spanning arc**, apart from the given one. -/
theorem exists_second_arc (hL : IsArc L p q) (hp : ‖p‖ = 1) (hq : ‖q‖ = 2)
    (hin : ∀ z ∈ L, z = p ∨ z = q ∨ 1 < ‖z‖ ∧ ‖z‖ < 2) :
    ∃ (L' : Set ℂ) (u : Circle), IsArc L' u (2 * u) ∧ Disjoint L L' ∧
      ∀ z ∈ L', z = u ∨ z = 2 * u ∨ 1 < ‖z‖ ∧ ‖z‖ < 2 := by
  obtain ⟨u, hup, huq⟩ : ∃ u : Circle, (u : ℂ) ≠ p ∧ 2 * (u : ℂ) ≠ q := by
    by_contra! hcon
    have h' : ∀ u : Circle, (u : ℂ) = p ∨ (u : ℂ) = q / 2 := fun u =>
      (eq_or_ne (u : ℂ) p).imp_right fun h => by rw [← hcon u h]; ring
    let i : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
    have ne1 : (1 : ℂ) ≠ -1 := by norm_num
    have ne2 : (1 : ℂ) ≠ Complex.I := by simp [Complex.ext_iff]
    have ne3 : (-1 : ℂ) ≠ Complex.I := by simp [Complex.ext_iff]
    have a := h' 1
    have b := h' (-1)
    have c := h' i
    simp only [Circle.coe_one, show ((-1 : Circle) : ℂ) = -1 from rfl,
      show (i : ℂ) = Complex.I from rfl] at a b c
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      first
        | exact ne1 (a.trans b.symm)
        | exact ne2 (a.trans c.symm)
        | exact ne3 (b.trans c.symm)
  have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * u‖ = t := fun t ht =>
    norm_ofReal_mul_circle ht u
  have hnotL : ∀ t : ℝ, t = 1 ∨ t = 2 → (t : ℂ) * u ∉ L := fun t ht hm => by
    rcases hin _ hm with h | h | ⟨h1, h2⟩
    · rcases ht with rfl | rfl
      · exact hup (by simpa using h)
      · have := congrArg norm h
        rw [hnorm 2 (by norm_num), hp] at this
        norm_num at this
    · rcases ht with rfl | rfl
      · have := congrArg norm h
        rw [hnorm 1 (by norm_num), hq] at this
        norm_num at this
      · exact huq (by simpa using h)
    · rw [hnorm t (by rcases ht with rfl | rfl <;> norm_num)] at h1 h2
      rcases ht with rfl | rfl <;> linarith
  have hev : ∀ t₀ : ℝ, t₀ = 1 ∨ t₀ = 2 → ∀ᶠ t : ℝ in 𝓝 t₀, ((t : ℂ) * u) ∉ L := fun t₀ ht₀ =>
    (Complex.continuous_ofReal.mul continuous_const).continuousAt.eventually_mem
      (hL.isClosed.isOpen_compl.mem_nhds (hnotL t₀ ht₀))
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 ((hev 1 (Or.inl rfl)))
  obtain ⟨δ', hδ', hδ2⟩ := Metric.eventually_nhds_iff.1 ((hev 2 (Or.inr rfl)))
  set d := min (min δ δ') 1 / 3
  have hd : 0 < d ∧ d < δ ∧ d < δ' ∧ d < 1 / 2 := by
    have h0 : 0 < min (min δ δ') 1 := lt_min (lt_min hδ hδ') one_pos
    have := min_le_left (min δ δ') (1 : ℝ)
    have := min_le_right (min δ δ') (1 : ℝ)
    have := min_le_left δ δ'
    have := min_le_right δ δ'
    refine ⟨by positivity, ?_, ?_, ?_⟩ <;> simp only [d] <;> linarith
  -- the middle part is connected
  set W := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} \ L
  have hWo : IsOpen W := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff hL.isClosed
  have hWc : IsPreconnected W := by
    refine isPreconnected_of_forall_pair fun a ha b hb => ?_
    set B := closedBall (0 : ℂ) 3 \ ball 0 2
    have hball : IsPreconnected (L ∩ closedBall 0 1) := by
      rw [show L ∩ closedBall 0 1 = {p} from Subset.antisymm (fun z ⟨hz, hz1⟩ => by
        rcases hin z hz with rfl | rfl | ⟨h, -⟩
        · rfl
        · rw [mem_closedBall_zero_iff, hq] at hz1; norm_num at hz1
        · exact absurd (mem_closedBall_zero_iff.1 hz1) (not_le.2 h))
        (singleton_subset_iff.2 ⟨hL.left_mem, mem_closedBall_zero_iff.2 hp.le⟩)]
      exact isPreconnected_singleton
    have hmid : IsPreconnected ((L ∪ closedBall 0 1) ∩ B) := by
      rw [show (L ∪ closedBall 0 1) ∩ B = {q} from Subset.antisymm (fun z hz => by
        have h2 : 2 ≤ ‖z‖ := by simpa using hz.2.2
        rcases hz.1 with hzL | hz1
        · rcases hin z hzL with rfl | rfl | ⟨-, h⟩
          · linarith
          · rfl
          · linarith
        · linarith [mem_closedBall_zero_iff.1 hz1])
        (singleton_subset_iff.2 ⟨Or.inl hL.right_mem, by
          rw [mem_closedBall_zero_iff, hq]; norm_num, by simp [hq]⟩)]
      exact isPreconnected_singleton
    have hout : ∀ z ∈ W, z ∉ closedBall (0 : ℂ) 1 := fun z hz h =>
      absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz.1.1)
    have hin2 : ∀ z ∈ W, z ∈ ball (0 : ℂ) 2 := fun z hz => mem_ball_zero_iff.2 hz.1.2
    have hab : b ∈ connectedComponentIn ((L ∪ closedBall 0 1) ∪ B)ᶜ a := by
      refine mem_connectedComponentIn_union (hL.isCompact.union (isCompact_closedBall _ _))
        ((isCompact_closedBall _ _).diff isOpen_ball) hmid ?_ ?_
      · exact mem_connectedComponentIn_union hL.isCompact (isCompact_closedBall _ _) hball
          (hL.isPreconnected_compl.subset_connectedComponentIn ha.2 subset_rfl hb.2)
          ((isPreconnected_compl_closedBall 0 1).subset_connectedComponentIn (hout a ha)
            subset_rfl (hout b hb))
      · exact (convex_ball (0 : ℂ) 2).isPreconnected.subset_connectedComponentIn
          (F := Bᶜ) (hin2 a ha) (fun z hz h => h.2 hz) (hin2 b hb)
    refine ⟨_, ?_, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hab⟩), hab,
      isPreconnected_connectedComponentIn⟩
    have hsub := connectedComponentIn_subset ((L ∪ closedBall 0 1) ∪ B)ᶜ a
    have h2 : connectedComponentIn ((L ∪ closedBall 0 1) ∪ B)ᶜ a ⊆ ball 0 2 := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
        isClosed_closedBall.isOpen_compl (disjoint_left.2 fun z hz h =>
          h (ball_subset_closedBall (x := (0 : ℂ)) (ε := 3) (ball_subset_ball (by norm_num) hz)))
        (fun z hz => ?_) ⟨a, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1
          ⟨b, hab⟩), hin2 a ha⟩
      by_cases h : z ∈ ball (0 : ℂ) 2
      · exact Or.inl h
      · exact Or.inr fun h3 => hsub hz (Or.inr ⟨h3, h⟩)
    intro z hz
    exact ⟨⟨not_le.1 fun h => hsub hz (Or.inl (Or.inr (mem_closedBall_zero_iff.2 h))),
      mem_ball_zero_iff.1 (h2 hz)⟩, fun h => hsub hz (Or.inl (Or.inl h))⟩
  -- join two radial segments in it
  have hseg : ∀ {s t : ℝ}, s < t → IsArc ((fun r : ℝ => (r : ℂ) * u) '' Icc s t) ((s : ℂ) * u)
      ((t : ℂ) * u) := fun hst => IsArc.of_Icc hst (by fun_prop) fun x _ y _ h => by
    have := mul_right_cancel₀ (Circle.coe_ne_zero u) h
    exact_mod_cast this
  have hmem : ∀ t, 1 < t → t < 2 → t < 1 + δ ∨ 2 - δ' < t → (t : ℂ) * u ∈ W := fun t h1 h2 h =>
    ⟨⟨by rw [hnorm t (by linarith)]; exact h1, by rw [hnorm t (by linarith)]; exact h2⟩, by
      rcases h with h | h
      · exact hδ1 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      · exact hδ2 (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)⟩
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hd
  have hne : ((1 + d : ℝ) : ℂ) * u ≠ ((2 - d : ℝ) : ℂ) * u := fun h => by
    have := congrArg norm h
    rw [hnorm _ (by linarith), hnorm _ (by linarith)] at this
    linarith
  obtain ⟨A, hAW, hA⟩ := exists_isArc_subset_of_isOpen hWo hWc
    (hmem (1 + d) (by linarith) (by linarith) (Or.inl (by linarith)))
    (hmem (2 - d) (by linarith) (by linarith) (Or.inr (by linarith))) hne
  have h1 := hseg (show (1 : ℝ) < 1 + d by linarith)
  have h2 := hseg (show 2 - d < (2 : ℝ) by linarith)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at h1 h2
  obtain ⟨C, hCsub, hC⟩ := h1.exists_subset_union hA (fun h => by
    have := congrArg norm h
    rw [hnorm _ (by linarith), hu] at this
    linarith)
  obtain ⟨L', hL'sub, hL'⟩ := hC.exists_subset_union h2 (fun h => by
    have := congrArg norm h
    rw [hu, norm_mul, hu, Complex.norm_ofNat] at this
    norm_num at this)
  have hall : ∀ z ∈ L', z = (u : ℂ) ∨ z = 2 * u ∨ z ∈ W := fun z hz => by
    rcases hL'sub hz with hz | ⟨t, ht, rfl⟩
    · rcases hCsub hz with ⟨t, ht, rfl⟩ | hz
      · rcases eq_or_lt_of_le ht.1 with rfl | h
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr (hmem t h (by linarith [ht.2]) (Or.inl (by linarith [ht.2]))))
      · exact Or.inr (Or.inr (hAW hz))
    · rcases eq_or_lt_of_le ht.2 with rfl | h
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (hmem t (by linarith [ht.1]) h (Or.inr (by linarith [ht.1]))))
  refine ⟨L', u, hL', disjoint_right.2 fun z hz => ?_, fun z hz => ?_⟩
  · rcases hall z hz with rfl | rfl | h
    · simpa using hnotL 1 (Or.inl rfl)
    · simpa using hnotL 2 (Or.inr rfl)
    · exact h.2
  · exact (hall z hz).imp_right (Or.imp_right fun h => h.1)

/-- **Spanning arcs are radial.**  Two nested Jordan curves and an arc between them are carried
onto the circles of radii one and two about the origin and a segment in any given direction. -/
theorem exists_homeomorph_spanning_arc (hγ : Continuous γ) (hinj : Injective γ)
    (hJ : IsJordanCurve J) (h01 : range γ ⊆ inside J) {ζ₀ : Circle} (hq : q ∈ J)
    (hL : IsArc L (γ ζ₀) q) (hLs : L ⊆ inside J ∩ outside (range γ) ∪ {γ ζ₀, q}) {u : ℂ}
    (hu : ‖u‖ = 1) :
    ∃ Ψ : ℂ ≃ₜ ℂ, Ψ '' range γ = sphere 0 1 ∧ Ψ '' J = sphere 0 2 ∧
      Ψ '' L = (fun t : ℝ => (t : ℂ) * u) '' Icc 1 2 := by
  have hK : ∀ Φ : ℂ ≃ₜ ℂ, (∀ ζ, Φ (γ ζ) = ζ) → Φ '' range γ = sphere 0 1 := fun Φ hΦ => by
    rw [← range_comp]
    ext z
    simp only [mem_range, comp_apply, hΦ, mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨ζ, hζ⟩ => hζ ▸ Circle.norm_coe ζ,
      fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  obtain ⟨Φ, hΦγ, hΦJ⟩ := exists_homeomorph_concentric hγ hinj hJ h01
  have hΦK := hK Φ hΦγ
  have hbtw : ∀ w, w ∈ inside J ∩ outside (range γ) ↔ 1 < ‖Φ w‖ ∧ ‖Φ w‖ < 2 := fun w => by
    have h1 : w ∈ inside J ↔ ‖Φ w‖ < 2 := by
      rw [← Φ.injective.mem_set_image, ← inside_image, hΦJ, inside_sphere two_pos,
        mem_ball_zero_iff]
    have h2 : w ∈ cell (range γ) ↔ ‖Φ w‖ ≤ 1 := by
      rw [← Φ.injective.mem_set_image, ← cell_image, hΦK, cell, inside_sphere one_pos,
        ball_union_sphere, mem_closedBall_zero_iff]
    rw [mem_inter_iff, h1, ← compl_cell, mem_compl_iff, h2, not_le, and_comm]
  have hq2 : ‖Φ q‖ = 2 := mem_sphere_zero_iff_norm.1 (hΦJ ▸ mem_image_of_mem Φ hq)
  obtain ⟨L', v, hL', hLL', hL's⟩ := exists_second_arc
    (hL.image Φ.continuous.continuousOn Φ.injective.injOn) (by rw [hΦγ, Circle.norm_coe]) hq2
    (by
      rintro _ ⟨w, hw, rfl⟩
      rcases hLs hw with hw | rfl | rfl
      · exact Or.inr (Or.inr ((hbtw w).1 hw))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  have hq' : Φ.symm (2 * v) ∈ J := by
    rw [← Φ.injective.mem_set_image, hΦJ, Φ.apply_symm_apply, mem_sphere_zero_iff_norm, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_ofNat]
  have hv : Φ.symm v = γ v := by rw [Φ.symm_apply_eq, hΦγ]
  obtain ⟨G, hc, hi, hm, h0, h1, hGL⟩ := exists_annulus_map_cut hγ hinj hJ h01 hq hq' hL
    (hv ▸ hL'.image Φ.symm.continuous.continuousOn Φ.symm.injective.injOn)
    (by
      rw [← disjoint_image_iff Φ.injective, ← image_comp, Φ.self_comp_symm, image_id]
      exact hLL') hLs (by
      rintro _ ⟨w, hw, rfl⟩
      rcases hL's w hw with rfl | rfl | h
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ((hbtw _).2 (by rwa [Φ.apply_symm_apply])))
  obtain ⟨Ψ, hΨγ, hΨJ, hΨ⟩ := exists_homeomorph_of_annulus_map hγ hinj hJ h01 hc hi hm h0 h1
  -- turn the segment
  have hc : u / (ζ₀ : ℂ) ≠ 0 := div_ne_zero (norm_ne_zero_iff.1 (hu ▸ one_ne_zero))
    (Circle.coe_ne_zero ζ₀)
  have hturn : ∀ r : ℝ, (fun z => u / ζ₀ * z) '' sphere 0 r = sphere 0 r := fun r => by
    have hcn : ‖u / (ζ₀ : ℂ)‖ = 1 := by rw [norm_div, hu, Circle.norm_coe, div_one]
    ext z
    simp only [mem_image, mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨w, hw, e⟩ => by rw [← e, norm_mul, hcn, one_mul, hw],
      fun hz => ⟨z / (u / ζ₀), by rw [norm_div, hcn, div_one, hz], mul_div_cancel₀ z hc⟩⟩
  refine ⟨Ψ.trans (Homeomorph.mulLeft₀ _ hc), ?_, ?_, ?_⟩
  · rw [← hturn 1, ← hK Ψ hΨγ, ← image_comp]
    rfl
  · rw [← hturn 2, ← hΨJ, ← image_comp]
    rfl
  have hLR : L ⊆ cell J \ inside (range γ) := fun z hz => by
    rcases hLs hz with hz | rfl | rfl
    · exact ⟨Or.inl hz.1, fun h => disjoint_left.1 (disjoint_inside_outside _) h hz.2⟩
    · exact ⟨Or.inl (h01 (mem_range_self _)), fun h =>
        disjoint_left.1 (disjoint_inside _) h (mem_range_self _)⟩
    · exact ⟨Or.inr hq, fun h => disjoint_left.1 (disjoint_inside J)
        (hJ.subset_inside_of_isOpen (isOpen_inside (isCompact_range hγ).isClosed)
          ((inside_subset_cell _).trans (hJ.cell_subset_of_subset_inside ⟨γ, hγ, hinj, rfl⟩ h01)) h)
        hq⟩
  have hG : Ψ.trans (Homeomorph.mulLeft₀ _ hc) '' L =
      (fun x : Circle × ℝ => u / ζ₀ * (((1 + x.2 : ℝ) : ℂ) * x.1)) '' (G '' L) := by
    rw [← image_comp]
    exact image_congr fun z hz => congrArg (u / ζ₀ * ·) (hΨ z (hLR hz))
  have hmul : ∀ t : ℂ, u / ζ₀ * (t * ζ₀) = t * u := fun t => by
    field_simp [Circle.coe_ne_zero ζ₀]
  rw [hG, hGL]
  ext z
  constructor
  · rintro ⟨⟨ζ, s⟩, ⟨rfl, hs⟩, rfl⟩
    exact ⟨1 + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, (hmul _).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(ζ₀, t - 1), ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩,
      by simp only [add_sub_cancel, hmul]⟩

end Jordan

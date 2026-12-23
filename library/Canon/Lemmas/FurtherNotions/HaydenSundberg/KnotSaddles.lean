/-
The saddle steps along the two bands, from one frame of the knot of Hayden and Sundberg.
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.FurtherNotions.HaydenSundberg.BandMarking
import Canon.Lemmas.FurtherNotions.HaydenSundberg.KnotWindow
import Canon.Lemmas.FurtherNotions.HaydenSundberg.PolygonFrame

/-!
# The two saddle steps of the knot of Hayden and Sundberg

A rounding of the polygon that draws the knot has a window for each of the two bands.  The band
in the window number `i` is a saddle step from the frame of this knot to a frame of the code after
the band move number `i`, and the step is `Knot.HaydenSundberg.bandStep i`.

## Main results

* `FurtherNotions.HaydenSundberg.exists_saddles`.
-/

open Set Diagram Diagram.IntPolygons FarFloer.HaydenSundberg TopologicalFour.BallSurfaces
  Knot.HaydenSundberg

open scoped Manifold

noncomputable section

namespace FurtherNotions.HaydenSundberg

/-- The darts of a frame are told apart by their points and directions. -/
theorem eq_of_dartPoint_eq {X : Σ P : PD, P.Orientation} (F : Knot.Frame X) {d d' : X.1.Dart}
    (hp : F.dartPoint d = F.dartPoint d') (hr : SameRay ℝ (F.dartDir d) (F.dartDir d')) :
    d = d' := by
  have hm := F.isMarking
  have hdir : ∀ d, F.dartDir d = X.2.sgn d • deriv (F.diagram (F.comp d)) (F.par d) := by
    intro d
    unfold Knot.Frame.dartDir PD.Orientation.sgn
    split <;> simp
  have hne : ∀ d, F.dartDir d ≠ 0 := by
    intro d
    unfold Knot.Frame.dartDir
    split
    exacts [F.diagram.deriv_ne_zero _ _, neg_ne_zero.2 (F.diagram.deriv_ne_zero _ _)]
  have h1 : d'.1 = d.1 := (hm.fst_eq_iff.2 hp).symm
  obtain ⟨a, b, ha, hb, hab⟩ := hr.exists_pos (hne d) (hne d')
  have hpos := hm.planeDet_rot_pos d
  rw [← hdir] at hpos
  have hpos' : 0 < planeDet (X.2.sgn d' • deriv (F.diagram (F.comp d')) (F.par d'))
      (X.2.sgn (X.1.rot d) • deriv (F.diagram (F.comp (X.1.rot d))) (F.par (X.1.rot d))) := by
    rw [← hdir]
    have hlin : ∀ (x : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
        planeDet (x • u) v = x * planeDet u v := fun x u v => by
      simp [planeDet]
      ring
    have := mul_pos ha hpos
    rw [← hlin, hab, hlin] at this
    exact (mul_pos_iff_of_pos_left hb).1 this
  have h2 := hm.eq_rot_of_planeDet_pos (d := d') (e := X.1.rot d) h1.symm hpos'
  exact Prod.ext h1.symm (add_right_cancel (congrArg Prod.snd h2))

/-- The frame of a marked diagram without free loops. -/
def markedFrame {X : Σ P : PD, P.Orientation} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {comp : X.1.Dart → Fin n} {par : X.1.Dart → ℝ}
    (hm : X.1.IsMarking X.2 D comp par) : Knot.Frame X :=
  ⟨n, L, D, hD, comp, par, hm, (Finite.equivFinOfCardEq hm.loops_eq.symm).symm⟩

/-- The saddle along a band keeps the darts. -/
theorem tracksStatic_bandStep (i : Fin 2) {F : Knot.Frame knotCode} {G : Knot.Frame (bandCode i)}
    (hp : ∀ d : Fin 17 × ZMod 4, F.dartPoint d = G.dartPoint d)
    (hd : ∀ d : Fin 17 × ZMod 4, ∃ a : ℝ, 0 < a ∧ G.dartDir d = a • F.dartDir d) :
    Knot.TracksStatic F G (bandStep i) := by
  have key : ∀ x y : Fin 17 × ZMod 4, (bandStep i).dart x y ↔
      F.dartPoint x = G.dartPoint y ∧ SameRay ℝ (F.dartDir x) (G.dartDir y) := by
    intro x y
    obtain ⟨a, ha, had⟩ := hd y
    constructor
    · intro h
      obtain rfl : x = y := Prod.ext (Fin.ext h.1) h.2
      exact ⟨hp x, had ▸ SameRay.sameRay_pos_smul_right _ ha⟩
    · rintro ⟨h1, h2⟩
      have h3 : x = y := eq_of_dartPoint_eq F (h1.trans (hp y).symm) (by
        rw [had] at h2
        simpa [ha.ne'] using h2.pos_smul_right (inv_pos.2 ha))
      subst h3
      exact ⟨rfl, rfl⟩
  exact ⟨key, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩

/-- **The saddle at one band.** -/
theorem exists_saddle (i : Fin 2)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℝ}
    (hL : IsRounding (vertices 1 knotPoint) L r)
    (hn : ∀ j t, ‖L j t - polygonLoop (vertices 1 knotPoint j) t‖ ≤ 1 / 4) {D : PlaneDiagram 1}
    (hD : D.IsProjectionOf L) (hm : knotPD.IsMarking knotCode.2 D (fun _ => 0) fun d =>
      polygonAngle 85 (((passage knotUnder knotOver d).2 : ℕ) + 1 / 2)) :
    ∃ (G : Knot.Frame (bandCode i))
      (E : Knot.LinkCobordism (markedFrame (X := knotCode) hD hm).link G.link),
      Knot.IsSaddleStep (markedFrame (X := knotCode) hD hm) G E (bandStep i) ∧
        ∀ x, x ∈ G.link.carrier ↔
          (windowPlacement (bandMap i).symm (-(bandHeight i : ℝ)) x, (1 : ℝ)) ∈
            windowCarrier (placedLink (bandMap i).symm (-(bandHeight i : ℝ)) L) (6 / 7) := by
  have hL' := isBandPair_placedLink i hL hn
  have hback := placedLink_placedLink_symm (bandMap i) (bandHeight i) L
  have hmono := polygonAngle_strictMono 85
  have hlt : ∀ d, polygonAngle 85 (bandPlace i d + 1 / 2) <
      polygonAngle 85 ((bandEdge i 1 : ℕ) + 1 / 2) ↔ bandPlace i d < bandEdge i 1 := fun d => by
    rw [hmono.lt_iff_lt, add_lt_add_iff_right, Nat.cast_lt]
  have hlt' : ∀ d d', polygonAngle 85 (bandPlace i d + 1 / 2) <
      polygonAngle 85 (bandPlace i d' + 1 / 2) ↔ bandPlace i d < bandPlace i d' := fun d d' => by
    rw [hmono.lt_iff_lt, add_lt_add_iff_right, Nat.cast_lt]
  have hle' : ∀ d d', polygonAngle 85 (bandPlace i d + 1 / 2) ≤
      polygonAngle 85 (bandPlace i d' + 1 / 2) ↔ bandPlace i d ≤ bandPlace i d' := fun d d' => by
    rw [hmono.le_iff_le, add_le_add_iff_right, Nat.cast_le]
  have hπ := Real.pi_pos
  have h34 : 3 / 4 / (215 / Real.pi) = 2 * Real.pi / ((85 : ℕ) + 1) * (3 / 20) := by
    field_simp
    norm_num
  obtain ⟨K, D', comp', par', hK, hD', hm', hp, hd⟩ := exists_isMarking_bandPD i hL'
    (z := bandHeight i) (e := bandMap i) (D := D) (by rwa [hback]) hm
    (T := fun d => polygonAngle 85 (bandPlace i d + 1 / 2))
    (by
      intro d
      unfold bandPlace
      split
      · refine ⟨1, ?_⟩
        rw [← polygonAngle_add_int_mul]
        congr 1
        push_cast
        ring
      · exact ⟨0, by simp⟩)
    (fun d => by rw [bandPlace_add_two])
    (by
      intro d
      obtain ⟨h1, h2, h3⟩ := bandPlace_spec i d
      have hc : 0 < 2 * Real.pi / ((85 : ℕ) + 1) := by positivity
      have key : ∀ m n : ℕ, m < n → polygonAngle 85 (m + 1 / 2) + 3 / 4 / (215 / Real.pi) <
          polygonAngle 85 (n + 1 / 2) := fun m n h => by
        have h4 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
        have h5 := polygonAngle_sub 85 (n + 1 / 2) (m + 1 / 2)
        have h6 : 2 * Real.pi / ((85 : ℕ) + 1) * (3 / 20) <
            2 * Real.pi / ((85 : ℕ) + 1) * ((n : ℝ) + 1 / 2 - (m + 1 / 2)) :=
          mul_lt_mul_of_pos_left (by linarith) hc
        rw [h34]
        linarith
      have hper : polygonAngle 85 ((bandEdge i 0 : ℕ) + 1 / 2) + 2 * Real.pi =
          polygonAngle 85 (((bandEdge i 0 + 86 : ℕ) : ℝ) + 1 / 2) := by
        have := polygonAngle_add_int_mul 85 ((bandEdge i 0 : ℕ) + 1 / 2) 1
        rw [Int.cast_one, one_mul, one_mul] at this
        rw [← this]
        congr 1
        push_cast
        ring
      rcases lt_or_gt_of_ne h2 with h | h
      · exact .inl ⟨key _ _ h1, lt_sub_iff_add_lt.2 (key _ _ h)⟩
      · refine .inr ⟨key _ _ h, ?_⟩
        rw [hper, lt_sub_iff_add_lt]
        exact key _ _ h3)
    ((exists_bandPlace i).1.imp fun d h => (hlt d).2 h)
    ((exists_bandPlace i).2.imp fun d h => hmono (add_lt_add_left (Nat.cast_lt.2 h) _))
    (by
      intro d h
      simp only [hlt, hlt', hle']
      exact bandPlace_bandArcs i d h)
  have hW := isBandWindow_of_isBandPair hL'
  obtain ⟨S, hS⟩ := hW.exists_windowCobordism hK
  let F : Knot.Frame knotCode := markedFrame (X := knotCode) hD hm
  let G : Knot.Frame (bandCode i) := markedFrame (X := bandCode i) hD' hm'
  have hF : ∀ j t, L j t = windowPlacement (bandMap i) (bandHeight i)
      (placedLink (bandMap i).symm (-(bandHeight i : ℝ)) L j t) := fun j t => by
    rw [← placedLink_apply, hback]
  obtain ⟨E, hE⟩ := S.exists_spaceMap (windowPlacement (bandMap i) (bandHeight i))
    (L₀' := F.link) (L₁' := G.link) hF fun _ _ => rfl
  have hsymm : ∀ x, windowPlacement (bandMap i).symm (-(bandHeight i : ℝ)) x =
      (windowPlacement (bandMap i) (bandHeight i)).symm x := fun x => by
    show pointOver _ (x 2 + -_) = pointOver _ (x 2 - _)
    rw [sub_eq_add_neg]
  have hEmem : ∀ x t, (x, t) ∈ E.carrier ↔
      ((windowPlacement (bandMap i) (bandHeight i)).symm x, t) ∈
        windowCarrier (placedLink (bandMap i).symm (-(bandHeight i : ℝ)) L) (6 / 7) := by
    intro x t
    rw [hE, hS]
    refine ⟨?_, fun h => ⟨_, h, by simp⟩⟩
    rintro ⟨⟨y, τ⟩, hy, hxy⟩
    rw [Knot.spaceProd_apply, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    simpa using hy
  refine ⟨G, E, hW.isSaddleStep (windowPlacement (bandMap i) (bandHeight i)) (a := 1) one_ne_zero
    (vertProj_windowPlacement _ _) (fun x => by rw [windowPlacement_apply_two, one_mul])
    (fun x => ?_) hEmem (tracksStatic_bandStep i (fun d => (hp d).symm) fun d => ?_), fun x => ?_⟩
  · exact Knot.LinkCobordism.mem_carrier_image_link _ hF x
  · obtain ⟨a, ha, had⟩ := hd d
    refine ⟨a, ha, ?_⟩
    show (if knotOut d.1 d.2 = true then deriv (D' (comp' d)) (par' d) else
      -deriv (D' (comp' d)) (par' d)) = a • (if knotOut d.1 d.2 = true then deriv (D 0) _ else
        -deriv (D 0) _)
    split
    exacts [had, (congrArg _ had).trans (smul_neg _ _).symm]
  · rw [hsymm, ← hK.mem_carrier]
    exact Knot.LinkCobordism.mem_carrier_image_link _ (fun _ _ => rfl) x

/-- **The saddles at the two bands**, from one frame; they lead to different links. -/
theorem exists_saddles : ∃ (F : Knot.Frame knotCode) (G : ∀ i, Knot.Frame (bandCode i))
    (E : ∀ i, Knot.LinkCobordism F.link (G i).link), F.n = 1 ∧
      (∀ i, Knot.IsSaddleStep F (G i) (E i) (bandStep i)) ∧
      (G 0).link.carrier ≠ (G 1).link.carrier := by
  obtain ⟨r, L, D, -, hL, hn, hD, hm⟩ := exists_isRounding_isMarking draws_knotPoint
    (o := knotCode.2) knotOut_iff (r₀ := 1) (δ := 1 / 4) one_pos (by norm_num)
  have hcomp : (fun d : knotPD.Dart => (passage knotUnder knotOver d).1) = fun _ => 0 :=
    funext fun _ => Subsingleton.elim _ _
  rw [hcomp] at hm
  choose G E hE hG using fun i => exists_saddle i hL hn hD hm
  refine ⟨markedFrame (X := knotCode) hD hm, G, E, rfl, hE, fun h => ?_⟩
  -- the middle of the first strand at the first band
  have h0 := isBandPair_placedLink 0 hL hn
  have h1 := isBandPair_placedLink 1 hL hn
  have hx := h0.first 0 (by norm_num)
  rw [add_zero, mul_zero, placedLink_apply] at hx
  generalize hα : polygonAngle 85 ((bandEdge 0 0 : ℕ) + 1 / 2) = α at hx
  have hx0 : L 0 α 0 = 24 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hx
    rw [windowPlacement_symm_bandMap] at h
    simp at h
    linarith
  have hnot : L 0 α ∉ (G 0).link.carrier := by
    rw [hG, hx]
    exact (isBandWindow_of_isBandPair h0).notMem_windowCarrier_one (by simp [abs_of_pos]) (by simp)
  refine hnot ?_
  rw [h, hG, (isBandWindow_of_isBandPair h1).mem_windowCarrier_iff_of_outside, ← placedLink_apply]
  · exact Knot.Link.apply_mem_carrier _ 0 α
  · right
    rw [windowPlacement_symm_bandMap]
    norm_num [hx0, abs_of_neg]

end FurtherNotions.HaydenSundberg

end

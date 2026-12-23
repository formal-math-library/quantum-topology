/-
Lemmas only: both steps of a bend of the curve keep exactness.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.BendSpot
import Canon.Lemmas.FloerLinks.Detection.Tongue.PushFlip

/-!
# A bend keeps exactness

Let the middle vertex of a bend be even.  Each of the two squares is then flipped next to an edge
of the curve with an odd end, along which all squares there run, and it has its far even vertex
off the curve in a cut of one level, where it is free and so has a fan.  So both flips keep
exactness for both signs (`FloerLinks.Detection.IsSampledChain.isCubeExact_bend`): this is the
hypothesis of exactness of `FloerLinks.Detection.IsSampledChain.bend`.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {lo hi : Vertex}
  {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- Off the curve a square of level `0` in a smooth cut of the sheet is free. -/
theorem IsSampledChain.isFreeAt_of_cut
    (h : IsSampledChain lo hi S next (Subtype.val : X → Square) (fun s => τ s.1) fun s => lev s.1)
    {x : Vertex} (hx : x ∉ S) {col : Lattice.Octant → Bool} (hcol : IsSmoothColouring col)
    (hcut : IsCutAt X (sheetSign τ lev) x col) {t : X} (hxt : x ∈ squareVertices t.1)
    (ht : lev t.1 = 0) : IsFreeAt (Subtype.val : X → Square) (fun s => τ s.1) t x := by
  have hall : ∀ s ∈ X, x ∈ squareVertices s → lev s = 0 := fun s hs hxs => by
    obtain ⟨r, hr⟩ := h.free t x hxt hx
    obtain ⟨o, p, -, hsee, -⟩ := hr
    by_contra hne
    exact hcut.not_seesOneSign hcol ⟨t.1, t.2, hxt, ht⟩ ⟨s, hs, hxs, hne⟩ o hsee
  have hcut' : IsCutAt X τ x col := fun o p => ⟨(hcut o p).1, fun hs => by
    have e := (hcut o p).2 hs
    rwa [sheetSign, if_pos (hall _ hs (squareVertices_octantFace x o p))] at e⟩
  exact (hcut'.isSoleFreeAt hcol t hxt).isFreeAt

open Classical in
/-- **A bend with even middle keeps exactness.** -/
theorem IsSampledChain.isCubeExact_bend
    (h : IsSampledChain lo hi S next (Subtype.val : X → Square) (fun s => τ s.1) fun s => lev s.1)
    {t t' : X} (ht : lev t.1 = 0) (ht' : lev t'.1 = 0) {u p q d : Vertex} (hu : u ∈ S)
    (hp : p ∉ S) (hd : d ∉ S) (hdp : d ≠ p) (hdq : d ≠ q) (hq : q ∉ S) (hpq : p ≠ q)
    (hcircle : ∀ x y, edgeSign Subtype.val (fun s => τ s.1) t x y = edgeChain u (next u) x y +
      edgeChain (next u) q x y + edgeChain q p x y + edgeChain p u x y)
    (hcircle' : ∀ x y, edgeSign Subtype.val (fun s => τ s.1) t' x y =
      edgeChain q (next u) x y + edgeChain (next u) (next (next u)) x y +
        edgeChain (next (next u)) d x y + edgeChain d q x y)
    (hcut : ∀ x, x = p ∨ x = d → ∃ col, IsSmoothColouring col ∧ IsCutAt X (sheetSign τ lev) x col)
    (heven : (next u).level % 2 = 0) :
    ∀ T : Finset Square, T = {t.1} ∨ T = {t.1, t'.1} → ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ r : X, neg r.1 = r.1.negSide (ε * retagSign T τ r.1)) →
        IsCubeExact lo hi (Set.range (Subtype.val : X → Square)) neg := by
  have hv : next u ∈ S := (h.curve.mem u).1 hu
  have hw : next (next u) ∈ S := (h.curve.mem _).1 hv
  have huv : u ≠ next u := fun e => h.curve.not_back u hu (by rw [← e, ← e])
  have hvw : next u ≠ next (next u) := fun e => huv (next.injective e)
  have hup : u ≠ p := fun e => hp (e ▸ hu)
  have huq : u ≠ q := fun e => hq (e ▸ hu)
  have hud : u ≠ d := fun e => hd (e ▸ hu)
  have hvp : next u ≠ p := fun e => hp (e ▸ hv)
  have hvq : next u ≠ q := fun e => hq (e ▸ hv)
  have hvd : next u ≠ d := fun e => hd (e ▸ hv)
  have hwu : next (next u) ≠ u := h.curve.not_back u hu
  have hwp : next (next u) ≠ p := fun e => hp (e ▸ hw)
  have hwq : next (next u) ≠ q := fun e => hq (e ▸ hw)
  have hwd : next (next u) ≠ d := fun e => hd (e ▸ hw)
  have hside : edgeSign Subtype.val (fun s : X => τ s.1) t u (next u) = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t p u = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t' (next (next u)) (next u) = -1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t' d q = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t (next (next u)) (next u) = 0 := by
    simp [hcircle, hcircle', edgeChain, huv, huv.symm, hvw, hvw.symm, hup, hup.symm, huq,
      hvp, hvp.symm, hvq, hvq.symm, hvd, hvd.symm, hwu, hwp, hwq, hwq.symm, hwd,
      hwd.symm, hpq, hdq, hdq.symm]
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hside
  have htne : t' ≠ t := fun e => by rw [e, e₅] at e₃; omega
  have hvertex : ∀ {r : X} {x y}, edgeSign Subtype.val (fun s : X => τ s.1) r x y ≠ 0 →
      x ∈ squareVertices r.1 := fun hne =>
    mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul hne)
  have hup' : Adjacent p u := adjacent_of_boundary_ne_zero
    ((edgeSign_ne_zero_iff _ _ _ _).1 (by rw [e₂]; norm_num))
  have hparity : u.level % 2 = 1 ∧ p.level % 2 = 0 ∧ (next (next u)).level % 2 = 1 ∧
      d.level % 2 = 0 := by
    have a₁ := (h.curve.adjacent u hu).level_emod
    have a₂ := (h.curve.adjacent _ hv).level_emod
    have a₃ := hup'.level_emod
    have a₄ := (adjacent_of_boundary_ne_zero
      ((edgeSign_ne_zero_iff _ _ _ _).1
        (show edgeSign Subtype.val (fun s : X => τ s.1) t' d q ≠ 0 by
          rw [e₄]; norm_num))).level_emod
    have a₅ := (adjacent_of_boundary_ne_zero
      ((edgeSign_ne_zero_iff _ _ _ _).1 (show edgeSign Subtype.val (fun s : X => τ s.1) t' q
        (next u) ≠ 0 by
          rw [hcircle']; simp [edgeChain, hvq, hvq.symm, hwq.symm, hdq.symm, hvw, hvd]))).level_emod
    omega
  obtain ⟨hlu, hlp, hlw, hld⟩ := hparity
  -- on an edge of the curve all squares run along it
  have halong : ∀ {x y}, curveChain S next x y ≠ 0 → ∀ r s : X,
      edgeSign Subtype.val (fun s : X => τ s.1) r x y ≠ 0 →
        edgeSign Subtype.val (fun s : X => τ s.1) s x y ≠ 0 →
          edgeSign Subtype.val (fun s : X => τ s.1) r x y =
            edgeSign Subtype.val (fun s : X => τ s.1) s x y := fun {x y} hc r s hr hs => by
    obtain ⟨t₀, t₁, -, -, k₀, k₁, hall⟩ := h.knot x y hc
    rcases hall r hr with rfl | rfl <;> rcases hall s hs with rfl | rfl <;> simp [k₀, k₁]
  have hflip : ∀ (ε : ℤˣ) (f : Square → ℤˣ) (neg : Square → Bool) (r : X),
      (∀ s : X, neg s.1 = s.1.negSide (ε * f s.1)) →
      IsFlippable lo hi (Set.range (Subtype.val : X → Square)) neg r.1 →
      IsCubeExact lo hi (Set.range (Subtype.val : X → Square)) neg →
      ∀ neg' : Square → Bool,
        (∀ s : X, neg' s.1 = s.1.negSide (ε * if s = r then -f s.1 else f s.1)) →
          IsCubeExact lo hi (Set.range (Subtype.val : X → Square)) neg' := by
    intro ε f neg r hneg hfl hex neg' hneg' A hA
    refine exists_isCubeCoboundary_update (Set.forall_mem_range.2 h.inner) hfl hex ?_ ?_ hA
    · rw [hneg', hneg, if_pos rfl, mul_neg, negSide_neg]
    · rintro _ ⟨s, rfl⟩ hs
      rw [hneg', hneg, if_neg fun e => hs (congrArg Subtype.val e)]
  have hone : ∀ (ε : ℤˣ) (neg : Square → Bool),
      (∀ r : X, neg r.1 = r.1.negSide (ε * retagSign {t.1} τ r.1)) →
        IsCubeExact lo hi (Set.range (Subtype.val : X → Square)) neg := by
    intro ε neg hneg
    let neg₀ : Square → Bool := fun s => s.negSide (ε * τ s)
    obtain ⟨col, hcol, hc⟩ := hcut p (.inl rfl)
    have hpt : p ∈ squareVertices t.1 := hvertex (y := u) (by rw [e₂]; norm_num)
    have hjoin : IsFlipJoined lo hi (Set.range (Subtype.val : X → Square)) neg₀ t.1 :=
      exists_joined_of_along (a := ⟨S, next, fun s : X => τ s.1, fun s : X => lev s.1⟩) (ε := ε)
        (fun r => rfl) hlu
        (h.margin t u (hvertex (y := next u) (by rw [e₁]; norm_num))) (h.acute u)
        ((edgeSign_ne_zero_iff _ _ _ _).1 (by rw [e₁]; norm_num)) fun r hr =>
          halong (by simp [curveChain, hu, h.curve.not_back u hu]) r t
            ((edgeSign_ne_zero_iff _ _ _ _).2 hr) (by rw [e₁]; norm_num)
    obtain ⟨Z, hZ⟩ := exists_isFan_of_isFreeAt
      (a := ⟨S, next, fun s : X => τ s.1, fun s : X => lev s.1⟩) (ε := ε) (neg := neg₀)
      (fun r => rfl) hlp (h.margin t p hpt) (h.isFreeAt_of_cut hp hcol hc hpt ht)
    refine hflip ε τ neg₀ t (fun r => rfl) ⟨⟨t, rfl⟩, hjoin, p, Z, hZ⟩
      (h.exact ε neg₀ fun r => rfl) neg fun r => ?_
    rw [hneg]
    by_cases hr : r = t <;> simp [retagSign, hr]
  rintro T (rfl | rfl) ε neg hneg
  · exact hone ε neg hneg
  let neg₁ : Square → Bool := fun s => s.negSide (ε * retagSign {t.1} τ s)
  obtain ⟨col, hcol, hc⟩ := hcut d (.inr rfl)
  have hdt : d ∈ squareVertices t'.1 := hvertex (y := q) (by rw [e₄]; norm_num)
  have hwt : next (next u) ∈ squareVertices t'.1 :=
    hvertex (y := next u) (by rw [e₃]; norm_num)
  have hsame : ∀ {r : X}, r ≠ t → retagSign {t.1} τ r.1 = τ r.1 := fun hr => by
    simp [retagSign, hr]
  have hjoin : IsFlipJoined lo hi (Set.range (Subtype.val : X → Square)) neg₁ t'.1 :=
    exists_joined_of_along
      (a := ⟨S, next, fun s : X => retagSign {t.1} τ s.1, fun s : X => lev s.1⟩) (ε := ε)
      (fun r => rfl) hlw (h.margin t' _ hwt) (h.acute _)
      ((edgeSign_ne_zero_iff (fun s : X => τ s.1) _ _ _).1 (by rw [e₃]; norm_num)) fun r hr => by
        have hr' : r ≠ t := fun e => (edgeSign_ne_zero_iff (fun s : X => τ s.1) _ _ _).2 hr (e ▸ e₅)
        simp only [edgeSign, hsame hr', hsame htne]
        exact halong (x := next (next u)) (y := next u)
          (by simp [curveChain, hw, hv, h.curve.not_back _ hv]) r t'
          ((edgeSign_ne_zero_iff _ _ _ _).2 hr) (by rw [e₃]; norm_num)
  have hfree : IsFreeAt (Subtype.val : X → Square) (fun s => retagSign {t.1} τ s.1) t' d := by
    obtain ⟨o, π, e, k₁, k₂⟩ := h.isFreeAt_of_cut hd hcol hc hdt ht'
    have hcongr : ∀ s : X, d ∈ squareVertices s.1 → retagSign {t.1} τ s.1 = τ s.1 := fun s hs =>
      hsame fun e => by
        rw [e] at hs
        rcases mem_of_mem_squareVertices hcircle hs with k | k | k | k
        exacts [hud k.symm, hvd k.symm, hdq k, hdp k]
    exact ⟨o, π, e, (seesOneSign_congr hcongr o).2 k₁, (seesOneSign_congr hcongr _).2 k₂⟩
  obtain ⟨Z, hZ⟩ := exists_isFan_of_isFreeAt
    (a := ⟨S, next, fun s : X => retagSign {t.1} τ s.1, fun s : X => lev s.1⟩) (ε := ε)
    (neg := neg₁) (fun r => rfl) hld (h.margin t' d hdt) hfree
  refine hflip ε (retagSign {t.1} τ) neg₁ t' (fun r => rfl) ⟨⟨t', rfl⟩, hjoin, d, Z, hZ⟩
    (hone ε neg₁ fun r => rfl) neg fun r => ?_
  rw [hneg]
  by_cases hr : r = t'
  · subst hr
    simp [retagSign, htne]
  · by_cases hr' : r = t <;> simp [retagSign, hr, hr', htne.symm]

end FloerLinks.Detection

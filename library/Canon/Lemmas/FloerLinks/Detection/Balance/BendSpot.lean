/-
Lemmas only: a straight piece of the curve bent across two squares where the sheets are one cut.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.CurveMove
import Canon.Lemmas.FloerLinks.Detection.Tongue.FlipExact

/-!
# A bend of the curve

Reverse the signs of all squares off level `0`: at the curve the two first levels become one
sheet.  This sheet does not change when squares are retagged.  Where it is a smooth cut, every
sector at a vertex on the new curve sees both signs and a vertex left by the curve has a sole free
square, so only exactness is left.

In particular the curve through `u, v, w` may be bent across two squares of level `0` to
`u, p, q, d, w`: a push and a flip of the corner at `v`
(`FloerLinks.Detection.IsSampledChain.bend`).
-/

open scoped Manifold
open Grid.Cubical Relation PolyLink

namespace FloerLinks.Detection

variable {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {v : Vertex}
  {col : Lattice.Octant → Bool}

/-- The signs of the sheet that the first two levels form at the curve. -/
def sheetSign (τ : Square → ℤˣ) (lev : Square → ℕ) (s : Square) : ℤˣ :=
  if lev s = 0 then τ s else -τ s

/-- Retagging keeps the sheet. -/
theorem sheetSign_retag {T : Finset Square} (hT : ∀ s ∈ T, lev s = 0) :
    sheetSign (retagSign T τ) (retagLevel T lev) = sheetSign τ lev := by
  funext s
  by_cases hs : s ∈ T
  · simp [sheetSign, retagSign, retagLevel, hs, hT s hs]
  · simp [sheetSign, retagSign, retagLevel, hs]

/-- Where the sheet is a cut and only one kind of level is present off level `0`, the chain is a
cut of the opposite colours. -/
theorem IsCutAt.of_sheetSign (h : IsCutAt X (sheetSign τ lev) v col)
    (hlev : ∀ s ∈ X, v ∈ squareVertices s → lev s ≠ 0) :
    IsCutAt X τ v fun o => !col o := by
  refine fun o p => ⟨by simpa using (h o p).1, fun hs => ?_⟩
  have e := (h o p).2 hs
  rw [sheetSign, if_neg (hlev _ hs (squareVertices_octantFace v o p)), negSide_neg] at e
  simp only [← e]
  cases o.side p <;> cases (Lattice.octantFace v o p).negSide (τ (Lattice.octantFace v o p)) <;> rfl

/-- Exchanging the colours keeps a colouring smooth. -/
theorem IsSmoothColouring.not (h : IsSmoothColouring col) :
    IsSmoothColouring fun o => !col o := by
  simpa [IsSmoothColouring] using h

/-- Where the sheet is a smooth cut with squares of level `0` and others, every sector sees both
signs. -/
theorem IsCutAt.not_seesOneSign (h : IsCutAt X (sheetSign τ lev) v col)
    (hcol : IsSmoothColouring col) (h₀ : ∃ s ∈ X, v ∈ squareVertices s ∧ lev s = 0)
    (h₁ : ∃ s ∈ X, v ∈ squareVertices s ∧ lev s ≠ 0) (o : Lattice.Octant) :
    ¬ SeesOneSign (Subtype.val : X → Square) (fun t => τ t.1) v o := by
  rintro ⟨b, hb⟩
  -- every square at the vertex has a side in the sector of the octant
  have hside : ∀ s ∈ X, v ∈ squareVertices s → ∃ o', s = Lattice.octantFace v o' s.plane ∧
      col o = col o' := fun s hs hv => by
    obtain ⟨a, ha, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
    by_cases hc : col o = col a
    · exact ⟨a, ha.symm, hc⟩
    · refine ⟨a.flip s.plane, by rw [Lattice.octantFace_flip, ha], ?_⟩
      have := (h a s.plane).1.1 (by rw [ha]; exact hs)
      revert this hc
      cases col o <;> cases col a <;> cases col (a.flip s.plane) <;> decide
  have hsee : ∀ s ∈ X, v ∈ squareVertices s →
      (if lev s = 0 then col o else !col o) = b := fun s hs hv => by
    obtain ⟨a, ha, hc⟩ := hside s hs hv
    have e := (h a s.plane).2 (ha ▸ hs)
    have e' := hb a s.plane ⟨s, hs⟩ (h.sameSector hcol hc) ha
    rw [← ha, sheetSign, apply_ite s.negSide] at e
    simp only at e'
    rw [hc, ← e, ← e']
    split_ifs with h0
    · rfl
    · rw [negSide_neg]
      cases a.side s.plane <;> cases s.negSide (τ s) <;> rfl
  obtain ⟨s, hs, hv, hl⟩ := h₀
  obtain ⟨s', hs', hv', hl'⟩ := h₁
  have := (hsee s hs hv).trans (hsee s' hs' hv').symm
  rw [if_pos hl, if_neg hl'] at this
  cases h : col o <;> simp [h] at this

/-- At an edge from a vertex where the sheet is a smooth cut there are two squares. -/
theorem IsCutAt.eq_of_edgeSign_ne_zero (h : IsCutAt X (sheetSign τ lev) v col)
    (hcol : IsSmoothColouring col) {w : Vertex} {t a b : X}
    (ht : edgeSign Subtype.val (fun s => τ s.1) t v w ≠ 0)
    (ha : edgeSign Subtype.val (fun s => τ s.1) a v w ≠ 0)
    (hb : edgeSign Subtype.val (fun s => τ s.1) b v w ≠ 0) (hat : a ≠ t) (hbt : b ≠ t) :
    a = b := by
  rw [edgeSign_ne_zero_iff] at ht ha hb
  obtain ⟨r, r', -, -, hall⟩ := h.exists_pair hcol ht
  have hne : ∀ e : X, e.1.boundary v w ≠ 0 →
      e = r ∨ e = r' := fun e he => hall e ((edgeSign_ne_zero_iff _ _ _ _).2 he)
  rcases hne t ht with rfl | rfl <;> rcases hne a ha with rfl | rfl <;>
    rcases hne b hb with rfl | rfl <;> first
      | rfl
      | exact absurd rfl hat
      | exact absurd rfl hbt

variable {lo hi : Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

open Classical in
/-- **The curve bent across two squares.**  The squares `t` on `u v` and `t'` on `v w` of level
`0` have their other vertices `p`, `q` and `q`, `d` off the curve, the sheet is a smooth cut at
the six vertices, `t` and `t'` are the squares of level `0` at `v`, and exactness holds after the
retag of `t` and of both: then the chain with both retagged and the curve through `u p q d w` is
sampled, with the same count, in the same class. -/
theorem IsSampledChain.bend
    (h : IsSampledChain lo hi S next (Subtype.val : X → Square) (fun s => τ s.1) fun s => lev s.1)
    {t t' : X} (ht : lev t.1 = 0) (ht' : lev t'.1 = 0) {u p q d : Vertex} (hu : u ∈ S)
    (hp : p ∉ S) (hq : q ∉ S) (hd : d ∉ S) (hpq : p ≠ q) (hdp : d ≠ p) (hdq : d ≠ q)
    (hcircle : ∀ x y, edgeSign Subtype.val (fun s => τ s.1) t x y = edgeChain u (next u) x y +
      edgeChain (next u) q x y + edgeChain q p x y + edgeChain p u x y)
    (hcircle' : ∀ x y, edgeSign Subtype.val (fun s => τ s.1) t' x y =
      edgeChain q (next u) x y + edgeChain (next u) (next (next u)) x y +
        edgeChain (next (next u)) d x y + edgeChain d q x y)
    (hcut : ∀ x, x = u ∨ x = next u ∨ x = next (next u) ∨ x = p ∨ x = q ∨ x = d →
      ∃ col, IsSmoothColouring col ∧ IsCutAt X (sheetSign τ lev) x col)
    (honly : ∀ r : X, lev r.1 = 0 → next u ∈ squareVertices r.1 → r = t ∨ r = t')
    (hexact : ∀ T : Finset Square, T = {t.1} ∨ T = {t.1, t'.1} → ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ r : X, neg r.1 = r.1.negSide (ε * retagSign T τ r.1)) → ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ f : Vertex → ℚ,
          IsCubeCoboundary lo hi (Set.range (Subtype.val : X → Square)) neg A f fun s =>
            s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi (Set.range (Subtype.val : X → Square)) neg A G fun _ => True) :
    ∃ next' : Equiv.Perm Vertex,
      (next' u = p ∧ next' p = q ∧ next' q = d ∧ next' d = next (next u) ∧
        ∀ x ∈ S, x ≠ u → x ≠ next u → next' x = next x) ∧
      IsSampledChain lo hi (insert d ((insert p (insert q S)).erase (next u))) next'
        (Subtype.val : X → Square) (fun s => retagSign {t.1, t'.1} τ s.1)
        (fun s => retagLevel {t.1, t'.1} lev s.1) ∧
      firstLevelCount (insert d ((insert p (insert q S)).erase (next u))) (Subtype.val : X → Square)
          (fun s => retagLevel {t.1, t'.1} lev s.1) =
        firstLevelCount S (Subtype.val : X → Square) (fun s => lev s.1) ∧
      ∀ {l : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 l}, HasCurveClass S next L →
        HasCurveClass (insert d ((insert p (insert q S)).erase (next u))) next' L := by
  have hv : next u ∈ S := (h.curve.mem u).1 hu
  have hw : next (next u) ∈ S := (h.curve.mem _).1 hv
  have huv : u ≠ next u := fun e => h.curve.not_back u hu (by rw [← e, ← e])
  have hvw : next u ≠ next (next u) := fun e => huv (next.injective e)
  have huw : next (next u) ≠ u := h.curve.not_back u hu
  have hup : u ≠ p := fun e => hp (e ▸ hu)
  have huq : u ≠ q := fun e => hq (e ▸ hu)
  have hud : u ≠ d := fun e => hd (e ▸ hu)
  have hvp : next u ≠ p := fun e => hp (e ▸ hv)
  have hvq : next u ≠ q := fun e => hq (e ▸ hv)
  have hvd : next u ≠ d := fun e => hd (e ▸ hv)
  have hwq : next (next u) ≠ q := fun e => hq (e ▸ hw)
  have hwd : next (next u) ≠ d := fun e => hd (e ▸ hw)
  -- the four sides of the two squares
  obtain ⟨et₁, et₂, et₃, et₄, et'⟩ :
      edgeSign Subtype.val (fun s : X => τ s.1) t u (next u) = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t (next u) q = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t q p = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t p u = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t' q (next u) = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t' (next u) (next (next u)) = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t' (next (next u)) d = 1 ∧
      edgeSign Subtype.val (fun s : X => τ s.1) t' d q = 1 := by
    simp [hcircle, hcircle', edgeChain, huv, huv.symm, hup, hup.symm, huq, huq.symm, hvp, hvp.symm,
      hvq, hvq.symm, hpq, hpq.symm, hvd, hvd.symm, hwq, hwq.symm, hwd, hwd.symm, hvw, hvw.symm,
      hdq, hdq.symm]
  obtain ⟨et'₁, et'₂, et'₃, et'₄⟩ := et'
  have hone : ∀ {s : X} {x y}, edgeSign Subtype.val (fun s : X => τ s.1) s x y = 1 →
      x ∈ squareVertices s.1 := fun {s x y} e =>
    mem_squareVertices_of_boundary_ne_zero (v := y) (right_ne_zero_of_mul (a := (τ s.1 : ℤ))
      (by rw [edgeSign] at e; rw [e]; exact one_ne_zero))
  have htne : t' ≠ t := fun e => by
    rw [← e, hcircle'] at et₁
    simp [edgeChain, huq, hud, huv, huw.symm] at et₁
  have hmem : ∀ {x y}, edgeSign Subtype.val (fun s => τ s.1) t x y ≠ 0 →
      x = u ∨ x = next u ∨ x = next (next u) ∨ x = p ∨ x = q ∨ x = d := fun {x y} hxy => by
    rcases mem_of_mem_squareVertices hcircle
      (mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul hxy)) with e | e | e | e <;>
      simp [e]
  -- the first square is pushed
  have hlev₁ : ∀ s : X, retagLevel {t} (fun r : X => lev r.1) s = retagLevel {t.1} lev s.1 :=
    fun s => by by_cases hs : s = t <;> simp [retagLevel, hs]
  have hτ₁ : ∀ s : X, retagSign {t} (fun r : X => τ r.1) s = retagSign {t.1} τ s.1 :=
    fun s => by by_cases hs : s = t <;> simp [retagSign, hs]
  have hcut₁ : ∀ x, x = u ∨ x = next u ∨ x = next (next u) ∨ x = p ∨ x = q ∨ x = d →
      ∃ col, IsSmoothColouring col ∧
        IsCutAt X (sheetSign (retagSign {t.1} τ) (retagLevel {t.1} lev)) x col := fun x hx => by
    rw [sheetSign_retag (by simpa using ht)]
    exact hcut x hx
  have hh₁ : ∀ x, next x ∈ S ↔ x ∈ S := fun x => (h.curve.mem x).symm
  -- a vertex on a new curve has squares of both kinds
  have hzero : ∀ {R : Finset Vertex} {σ : Equiv.Perm Vertex}
      {f : X → ℤˣ} {g : X → ℕ}, IsCurve R σ →
      (∀ x y, ∑ r ∈ Finset.univ.filter (fun r => g r = 0), edgeSign Subtype.val f r x y =
        curveChain R σ x y) → ∀ x ∈ R, ∃ r : X, g r = 0 ∧ x ∈ squareVertices r.1 := by
    intro R σ f g hR hb x hx
    obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ r ∈ Finset.univ.filter (fun r => g r = 0), edgeSign Subtype.val f r x (σ x) ≠ 0 by
        rw [hb]; simp [curveChain, hx, hR.not_back x hx])
    exact ⟨r, (Finset.mem_filter.1 hr).2,
      mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul hne)⟩
  have hb₁ : ∀ x y, ∑ r ∈ Finset.univ.filter (fun r : X => retagLevel {t.1} lev r.1 = 0),
      edgeSign Subtype.val (fun r : X => retagSign {t.1} τ r.1) r x y =
        curveChain (insert p (insert q S)) (flipNext S next hh₁ u p q) x y := fun x y => by
    rw [curveChain_flip hh₁ hu hp hq hpq, ← h.boundary, ← hcircle, eq_sub_iff_add_eq,
      ← Finset.sum_erase_add _ _ (show t ∈ Finset.univ.filter (fun r : X => lev r.1 = 0) by
        simpa using ht)]
    refine congrArg (· + _) (Finset.sum_congr ?_ fun r hr => ?_)
    · ext r
      by_cases hr : r = t <;> simp [retagLevel, hr]
    · have hr' : r.1 ≠ t.1 := fun e => (Finset.mem_erase.1 hr).1 (Subtype.ext e)
      simp [edgeSign, retagSign, hr']
  have hcurve₁ : IsCurve (insert p (insert q S)) (flipNext S next hh₁ u p q) := by
    have key : ∀ x y, edgeChain u (next u) x y + edgeChain (next u) q x y + edgeChain q p x y +
        edgeChain p u x y ≠ 0 → Adjacent x y := fun x y hxy => adjacent_of_boundary_ne_zero
      ((edgeSign_ne_zero_iff _ _ x y).1 ((hcircle x y).symm ▸ hxy))
    exact IsCurve.flip hh₁ hu hp hq hpq h.curve
      (key p u (by simp [edgeChain, hup, hup.symm, huq, hvp.symm, hpq, huv])).symm
      (key q p (by simp [edgeChain, hup.symm, huq.symm, hvp.symm, hvq.symm, hpq, hpq.symm])).symm
      (key (next u) q (by simp [edgeChain, huq.symm, hvp, hvq, hvq.symm, hpq.symm, huv.symm])).symm
  obtain ⟨hh, h₁, hcount₁, hclass₁⟩ := h.pushSquare ht hu hp hq hpq hcircle
    (fun x y _ hxy a b ha hb hat hbt => by
      obtain ⟨col, hcol, hc⟩ := hcut x (hmem hxy)
      exact hc.eq_of_edgeSign_ne_zero hcol hxy ha hb hat hbt)
    (fun x hx o π _ => by
      have hx6 : x = u ∨ x = next u ∨ x = next (next u) ∨ x = p ∨ x = q ∨ x = d := by tauto
      obtain ⟨col, hcol, hc⟩ := hcut₁ x hx6
      rw [show retagSign {t} (fun r : X => τ r.1) = fun r => retagSign {t.1} τ r.1 from
        funext hτ₁]
      obtain ⟨r, hr, hxr⟩ := hzero hcurve₁ hb₁ x (by
        rcases hx with rfl | rfl | rfl | rfl <;> simp [hu, hv])
      refine hc.not_seesOneSign hcol ⟨r.1, r.2, hxr, hr⟩ ⟨t.1, t.2, ?_, by simp [retagLevel]⟩ o
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hone et₁, hone et₂, hone et₄, hone et₃])
    (by
      intro ε neg hneg
      exact hexact {t.1} (.inl rfl) ε neg fun r => by rw [hneg, hτ₁])
  -- then the corner at `next u` is flipped
  obtain ⟨f₁, f₂, f₃, f₄⟩ := flipNext_values hh hu hp hq hpq
  set next₁ := flipNext S next hh u p q with hnext₁
  have hv₁ : next₁ q = next u := f₃
  have hw₁ : next₁ (next u) = next (next u) := f₄ _ hv huv.symm
  have hdS₁ : d ∉ insert p (insert q S) := by simp [hdp, hdq, hd]
  have ht₁ : retagLevel {t} (fun r : X => lev r.1) t' = 0 := by simp [retagLevel, htne, ht']
  have hsign : ∀ x y, edgeSign Subtype.val (retagSign {t} fun r : X => τ r.1) t' x y =
      edgeSign Subtype.val (fun r : X => τ r.1) t' x y := fun x y => by
    rw [edgeSign_retag, if_neg (by simpa using htne)]
  have hmem' : ∀ {x}, x ∈ squareVertices t'.1 →
      x = q ∨ x = next u ∨ x = next (next u) ∨ x = d := fun hx =>
    mem_of_mem_squareVertices hcircle' hx
  have hsix' : ∀ {x}, x ∈ squareVertices t'.1 →
      x = u ∨ x = next u ∨ x = next (next u) ∨ x = p ∨ x = q ∨ x = d := fun hx => by
    rcases hmem' hx with e | e | e | e <;> simp [e]
  have hτ₂ : ∀ s : X, retagSign {t'} (retagSign {t} fun r : X => τ r.1) s =
      retagSign {t.1, t'.1} τ s.1 := fun s => by
    by_cases hs : s = t
    · subst hs; simp [retagSign, htne.symm]
    by_cases hs' : s = t'
    · subst hs'; simp [retagSign, htne]
    simp [retagSign, hs, hs']
  have hlev₂ : ∀ s : X, retagLevel {t'} (retagLevel {t} fun r : X => lev r.1) s =
      retagLevel {t.1, t'.1} lev s.1 := fun s => by
    by_cases hs : s = t
    · subst hs; simp [retagLevel]
    by_cases hs' : s = t'
    · subst hs'; simp [retagLevel]
    simp [retagLevel, hs, hs']
  have hcut₂ : ∀ x ∈ squareVertices t'.1, ∃ col, IsSmoothColouring col ∧
      IsCutAt X (sheetSign (retagSign {t.1, t'.1} τ) (retagLevel {t.1, t'.1} lev)) x col :=
    fun x hx => by
      rw [sheetSign_retag (T := {t.1, t'.1}) (by simp [ht, ht'])]
      exact hcut x (hsix' hx)
  have key' : ∀ x y, edgeChain q (next u) x y + edgeChain (next u) (next (next u)) x y +
      edgeChain (next (next u)) d x y + edgeChain d q x y ≠ 0 → Adjacent x y :=
    fun x y hxy => adjacent_of_boundary_ne_zero
      ((edgeSign_ne_zero_iff _ _ x y).1 ((hcircle' x y).symm ▸ hxy))
  have aqd : Adjacent q d := key' q d (by
    simp [edgeChain, hvq.symm, hwq.symm, hdq, hdq.symm, hvd.symm])
  have adw : Adjacent d (next (next u)) := key' d _ (by
    simp [edgeChain, hdq, hvd.symm, hwq, hwd, hwd.symm, hvw.symm])
  have hcurve₂ : IsCurve (insert d ((insert p (insert q S)).erase (next₁ q)))
      (cornerNext next₁ q d) :=
    isCurve_cornerFlip h₁.curve (by simp) hdS₁ aqd (by rwa [hv₁, hw₁])
  obtain ⟨e₁, e₂, e₃⟩ := cornerNext_values h₁.curve (u := q) (by simp) hdS₁
  have h₂ := h₁.flipSquare ht₁ (u := q) (d := d) (by simp) hdS₁
    (fun x y => by rw [hsign, hcircle', hv₁, hw₁])
    (fun r hr hvr => by
      have hr' : r ≠ t := fun e => by simp [retagLevel, e] at hr
      exact (honly r (by simpa [retagLevel, hr'] using hr) (hv₁ ▸ hvr)).resolve_left hr')
    (fun x y _ hxy a b ha hb hat hbt => by
      obtain ⟨col, hcol, hc⟩ := hcut x (hsix' (mem_squareVertices_of_boundary_ne_zero
        (right_ne_zero_of_mul hxy)))
      rw [edgeSign_ne_zero_iff] at hxy ha hb
      exact hc.eq_of_edgeSign_ne_zero hcol ((edgeSign_ne_zero_iff _ _ _ _).2 hxy)
        ((edgeSign_ne_zero_iff _ _ _ _).2 ha) ((edgeSign_ne_zero_iff _ _ _ _).2 hb) hat hbt)
    (by
      rw [show retagSign {t'} (retagSign {t} fun r : X => τ r.1) =
        fun r => retagSign {t.1, t'.1} τ r.1 from funext hτ₂, hv₁]
      have hvt : next u ∈ squareVertices t'.1 := hone et'₂
      obtain ⟨col, hcol, hc⟩ := hcut₂ _ hvt
      refine ⟨t', (hc.of_sheetSign fun s hs hvs => ?_).isSoleFreeAt hcol.not t' hvt⟩
      by_cases hst : s = t.1 ∨ s = t'.1
      · simp [retagLevel, hst]
      · simp only [retagLevel, Finset.mem_insert, Finset.mem_singleton, hst, if_false]
        exact fun h0 => hst ((honly ⟨s, hs⟩ h0 hvs).imp (congrArg Subtype.val)
          (congrArg Subtype.val)))
    (fun x hx o π _ => by
      rw [show retagSign {t'} (retagSign {t} fun r : X => τ r.1) =
        fun r => retagSign {t.1, t'.1} τ r.1 from funext hτ₂]
      have hxt : x ∈ squareVertices t'.1 := by
        rw [hv₁, hw₁] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hone et'₁, hone et'₃, hone et'₄]
      obtain ⟨col, hcol, hc⟩ := hcut₂ x hxt
      obtain ⟨r, hr, hxr⟩ := hzero (g := retagLevel {t'} (retagLevel {t} fun r : X => lev r.1))
        (f := retagSign {t'} (retagSign {t} fun r : X => τ r.1)) hcurve₂
        (fun y z => by
          rw [curveChain_cornerFlip h₁.curve (by simp) hdS₁, ← h₁.boundary, hv₁, hw₁,
            ← Finset.sum_erase_add _ _ (show t' ∈ Finset.univ.filter
              (fun r => retagLevel {t} (fun r : X => lev r.1) r = 0) by simpa using ht₁),
            hsign, hcircle']
          rw [show (Finset.univ.filter fun r =>
              retagLevel {t'} (retagLevel {t} fun r : X => lev r.1) r = 0) =
            (Finset.univ.filter fun r => retagLevel {t} (fun r : X => lev r.1) r = 0).erase t' by
              ext r; by_cases hr : r = t' <;> simp [retagLevel, hr],
            Finset.sum_congr rfl fun r hr => show edgeSign _ _ r y z =
                edgeSign Subtype.val (retagSign {t} fun r : X => τ r.1) r y z by
              rw [edgeSign_retag (T := {t'}), if_neg (by simpa using (Finset.mem_erase.1 hr).1)]]
          simp only [edgeChain]
          ring) x (by
          rw [hv₁, hw₁] at hx
          rw [hv₁]
          rcases hx with rfl | rfl | rfl <;> simp [hw, hvw.symm, hvq.symm])
      exact hc.not_seesOneSign hcol ⟨r.1, r.2, hxr, (hlev₂ r).symm.trans hr⟩
        ⟨t'.1, t'.2, hxt, by simp [retagLevel]⟩ o)
    (by
      intro ε neg hneg
      exact hexact {t.1, t'.1} (.inr rfl) ε neg fun r => by rw [hneg, hτ₂])
  rw [show retagSign {t'} (retagSign {t} fun r : X => τ r.1) =
      fun r => retagSign {t.1, t'.1} τ r.1 from funext hτ₂,
    show retagLevel {t'} (retagLevel {t} fun r : X => lev r.1) =
      fun r => retagLevel {t.1, t'.1} lev r.1 from funext hlev₂, hv₁] at h₂
  obtain ⟨h₃, hcount₂, hclass₂⟩ := h₂
  refine ⟨_, ⟨?_, ?_, e₁, ?_, fun x hx hxu hxv => ?_⟩, h₃, hcount₂.trans hcount₁,
    fun hc => hclass₂ (hclass₁ hc)⟩
  · rw [e₃ u (by simp [hu]) huq (by rw [hv₁]; exact huv), f₁]
  · rw [e₃ p (by simp) hpq (by rw [hv₁]; exact fun e => hp (e ▸ hv)), f₂]
  · rw [e₂, hv₁, hw₁]
  · rw [e₃ x (by simp [hx]) (fun e => hq (e ▸ hx)) (by rwa [hv₁]), f₄ x hx hxu]

end FloerLinks.Detection

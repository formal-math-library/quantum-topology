/-
Lemmas only: one square of the first level handed over by a push or by a flip of a corner.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Retag
import Canon.Lemmas.FloerLinks.Detection.Tongue.CornerClass

/-!
# One square at the curve

A square of level `0` with one side on the curve is *pushed*: the curve runs round its other two
vertices.  One with two sides on the curve is *flipped*: the curve loses the corner `next u` for
the opposite vertex `d`.  The square gets level `1` and the opposite sign.  The chain stays
sampled, given the signs round the square and exactness, and the count of the first level is kept.

## Main results

* `FloerLinks.Detection.IsSampledChain.pushSquare`: a push.
* `FloerLinks.Detection.IsSampledChain.flipSquare`: a flip of a corner.
-/

open scoped Manifold
open Grid.Cubical Relation PolyLink

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ}
  {lo hi : Vertex} {S S' : Finset Vertex} {next next' : Equiv.Perm Vertex} {t : ι}

omit [DecidableEq ι] in
/-- A vertex of the curve is a vertex of a square of level `0`. -/
theorem IsSampledChain.exists_level_zero (h : IsSampledChain lo hi S next sq τ lev) {v : Vertex}
    (hv : v ∈ S) : ∃ r, lev r = 0 ∧ v ∈ squareVertices (sq r) := by
  obtain ⟨t₀, -, h₀, -, e₀, -, -⟩ := h.knot v (next v)
    (by simp [curveChain, hv, h.curve.not_back v hv])
  refine ⟨t₀, h₀, mem_squareVertices_of_boundary_ne_zero (v := next v) (right_ne_zero_of_mul
    (a := (τ t₀ : ℤ)) ?_)⟩
  rw [← edgeSign, e₀]
  simp [curveChain, hv, h.curve.not_back v hv]

/-- One square fewer in the first level. -/
theorem card_retagLevel_zero (ht : lev t = 0) :
    (Finset.univ.filter fun r => lev r = 0).card =
      (Finset.univ.filter fun r => retagLevel {t} lev r = 0).card + 1 := by
  rw [← Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩)]
  congr 2
  ext r
  by_cases hr : r = t <;> simp [retagLevel, hr]

omit [Fintype ι] [DecidableEq ι] in
/-- The vertices of a square are those on the circle round it. -/
theorem mem_of_mem_squareVertices {a b c d : Vertex}
    (hcircle : ∀ x y, edgeSign sq τ t x y =
      edgeChain a b x y + edgeChain b c x y + edgeChain c d x y + edgeChain d a x y)
    {v : Vertex} (hv : v ∈ squareVertices (sq t)) : v = a ∨ v = b ∨ v = c ∨ v = d := by
  obtain ⟨x, hx⟩ := exists_boundary_ne_zero hv
  have := (edgeSign_ne_zero_iff (sq := sq) τ t v x).2 hx
  rw [hcircle] at this
  by_contra hne
  simp only [not_or] at hne
  exact this (by simp [edgeChain, hne])

open Classical in
/-- **A pushed square keeps a chain sampled** and the count of its first level. -/
theorem IsSampledChain.pushSquare (h : IsSampledChain lo hi S next sq τ lev) (ht : lev t = 0)
    {u p q : Vertex} (hu : u ∈ S) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q)
    (hcircle : ∀ x y, edgeSign sq τ t x y = edgeChain u (next u) x y +
      edgeChain (next u) q x y + edgeChain q p x y + edgeChain p u x y)
    (hno : ∀ x y, curveChain S next x y = 0 → edgeSign sq τ t x y ≠ 0 → ∀ a b,
      edgeSign sq τ a x y ≠ 0 → edgeSign sq τ b x y ≠ 0 → a ≠ t → b ≠ t → a = b)
    (honCurve : ∀ v, v = u ∨ v = next u ∨ v = p ∨ v = q → ∀ o π,
      Lattice.IsExposed (Set.range sq) v o π → ¬ SeesOneSign sq (retagSign {t} τ) v o)
    (hexact : ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ r, neg (sq r) = (sq r).negSide (ε * retagSign {t} τ r)) → ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ w : Vertex → ℚ,
          IsCubeCoboundary lo hi (Set.range sq) neg A w fun s => s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi (Set.range sq) neg A G fun _ => True) :
    ∃ hh : ∀ v, next v ∈ S ↔ v ∈ S,
      IsSampledChain lo hi (insert p (insert q S)) (flipNext S next hh u p q) sq
          (retagSign {t} τ) (retagLevel {t} lev) ∧
        firstLevelCount (insert p (insert q S)) sq (retagLevel {t} lev) =
          firstLevelCount S sq lev ∧
        ∀ {l : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 l}, HasCurveClass S next L →
          HasCurveClass (insert p (insert q S)) (flipNext S next hh u p q) L := by
  have hh : ∀ v, next v ∈ S ↔ v ∈ S := fun v => (h.curve.mem v).symm
  have hu' : next u ∈ S := (hh u).2 hu
  have hne : next u ≠ u := fun e => h.curve.not_back u hu (by rw [e, e])
  have hup : u ≠ p := fun e => hp (e ▸ hu)
  have huq : u ≠ q := fun e => hq (e ▸ hu)
  have hp' : next u ≠ p := fun e => hp (e ▸ hu')
  have hq' : next u ≠ q := fun e => hq (e ▸ hu')
  have key : ∀ x y, edgeChain u (next u) x y + edgeChain (next u) q x y + edgeChain q p x y +
      edgeChain p u x y ≠ 0 → Adjacent x y := fun x y hxy =>
    adjacent_of_boundary_ne_zero ((edgeSign_ne_zero_iff τ t x y).1 ((hcircle x y).symm ▸ hxy))
  have aup : Adjacent u p := (key p u (by simp [edgeChain, hup, hup.symm, huq,
    hp'.symm, hpq, hne.symm])).symm
  have apq : Adjacent p q := (key q p (by simp [edgeChain, hup.symm, huq.symm,
    hp'.symm, hq'.symm, hpq, hpq.symm])).symm
  have aqu : Adjacent q (next u) := (key (next u) q (by simp [edgeChain,
    huq.symm, hp', hq', hq'.symm, hpq.symm, hne])).symm
  have hcorners : ∀ v ∈ squareVertices (sq t), v = u ∨ v = next u ∨ v = p ∨ v = q := fun v hv => by
    rcases mem_of_mem_squareVertices hcircle hv with e | e | e | e
    exacts [.inl e, .inr (.inl e), .inr (.inr (.inr e)), .inr (.inr (.inl e))]
  have hmemS : ∀ v ∈ squareVertices (sq t), v ∈ insert p (insert q S) := fun v hv => by
    rcases hcorners v hv with rfl | rfl | rfl | rfl <;> simp [hu, hu']
  have hnew : IsSampledChain lo hi (insert p (insert q S)) (flipNext S next hh u p q) sq
      (retagSign {t} τ) (retagLevel {t} lev) :=
    h.retag (by simpa using ht) (by simpa using hno)
      (IsCurve.flip hh hu hp hq hpq h.curve aup apq aqu)
      (fun x y => by rw [Finset.sum_singleton, curveChain_flip hh hu hp hq hpq, hcircle])
      (fun r hr => ⟨u, p, (curveChain_flip_ne_zero hh hu hp hq hpq hne (.inl ⟨rfl, rfl⟩)).1, by
        rw [Finset.mem_singleton.1 hr, hcircle]
        simp [edgeChain, hup, hup.symm, huq, hp'.symm, hpq,
          hne.symm]⟩)
      (fun r hr v hv hvS => absurd (hmemS v (Finset.mem_singleton.1 hr ▸ hv)) hvS)
      (fun r hr v hv _ => honCurve v (hcorners v (Finset.mem_singleton.1 hr ▸ hv))) hexact
  refine ⟨hh, hnew, ?_, fun hc => hc.flip hh hu hp hq hpq aup apq aqu⟩
  have hV : ((Finset.univ.filter fun r => retagLevel {t} lev r = 0).biUnion fun r =>
      squareVertices (sq r)) = (Finset.univ.filter fun r => lev r = 0).biUnion fun r =>
        squareVertices (sq r) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hv⟩
      refine ⟨r, ?_, hv⟩
      by_cases hrt : r = t <;> simp_all [retagLevel]
    · rintro ⟨r, hr, hv⟩
      by_cases hrt : r = t
      · exact hnew.exists_level_zero (hmemS v (hrt ▸ hv))
      · exact ⟨r, by simp [retagLevel, hrt, hr], hv⟩
  unfold firstLevelCount
  rw [hV, card_retagLevel_zero (ι := ι) ht, card_insert_insert hp hq hpq]
  push_cast
  ring

open Classical in
/-- **A flipped corner keeps a chain sampled** and the count of its first level, when the square
is the only one of level `0` at the corner. -/
theorem IsSampledChain.flipSquare (h : IsSampledChain lo hi S next sq τ lev) (ht : lev t = 0)
    {u d : Vertex} (hu : u ∈ S) (hd : d ∉ S)
    (hcircle : ∀ x y, edgeSign sq τ t x y = edgeChain u (next u) x y +
      edgeChain (next u) (next (next u)) x y + edgeChain (next (next u)) d x y +
        edgeChain d u x y)
    (honly : ∀ r, lev r = 0 → next u ∈ squareVertices (sq r) → r = t)
    (hno : ∀ x y, curveChain S next x y = 0 → edgeSign sq τ t x y ≠ 0 → ∀ a b,
      edgeSign sq τ a x y ≠ 0 → edgeSign sq τ b x y ≠ 0 → a ≠ t → b ≠ t → a = b)
    (hfree : ∃ r, IsSoleFreeAt sq (retagSign {t} τ) r (next u))
    (honCurve : ∀ v, v = u ∨ v = next (next u) ∨ v = d → ∀ o π,
      Lattice.IsExposed (Set.range sq) v o π → ¬ SeesOneSign sq (retagSign {t} τ) v o)
    (hexact : ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ r, neg (sq r) = (sq r).negSide (ε * retagSign {t} τ r)) → ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ w : Vertex → ℚ,
          IsCubeCoboundary lo hi (Set.range sq) neg A w fun s => s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi (Set.range sq) neg A G fun _ => True) :
    IsSampledChain lo hi (insert d (S.erase (next u))) (cornerNext next u d) sq
        (retagSign {t} τ) (retagLevel {t} lev) ∧
      firstLevelCount (insert d (S.erase (next u))) sq (retagLevel {t} lev) =
        firstLevelCount S sq lev ∧
      ∀ {l : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 l}, HasCurveClass S next L →
        HasCurveClass (insert d (S.erase (next u))) (cornerNext next u d) L := by
  obtain ⟨e₁, e₂, -⟩ := cornerNext_values h.curve hu hd
  have hc : next u ∈ S := (h.curve.mem u).1 hu
  have hb : next (next u) ∈ S := (h.curve.mem _).1 hc
  have huc : u ≠ next u := fun e => h.curve.not_back u hu (by rw [← e, ← e])
  have hcb : next u ≠ next (next u) := fun e => huc (next.injective e)
  have hub : next (next u) ≠ u := h.curve.not_back u hu
  have hud : u ≠ d := fun e => hd (e ▸ hu)
  have hcd : next u ≠ d := fun e => hd (e ▸ hc)
  have hbd : next (next u) ≠ d := fun e => hd (e ▸ hb)
  have key : ∀ x y, edgeChain u (next u) x y + edgeChain (next u) (next (next u)) x y +
      edgeChain (next (next u)) d x y + edgeChain d u x y ≠ 0 → Adjacent x y := fun x y hxy =>
    adjacent_of_boundary_ne_zero ((edgeSign_ne_zero_iff τ t x y).1 ((hcircle x y).symm ▸ hxy))
  have aud : Adjacent u d := key u d (by simp [edgeChain, hud, hud.symm, hcd.symm,
    hbd.symm, huc, hub.symm])
  have adb : Adjacent d (next (next u)) := key d _ (by simp [edgeChain, hud.symm,
    hcd.symm, hbd, hbd.symm, hcb.symm, hub])
  have hcorners : ∀ v ∈ squareVertices (sq t),
      v = u ∨ v = next u ∨ v = next (next u) ∨ v = d := fun v hv =>
    mem_of_mem_squareVertices hcircle hv
  have hmemS : ∀ v ∈ squareVertices (sq t), v ≠ next u → v ∈ insert d (S.erase (next u)) :=
    fun v hv hvc => by
      rcases hcorners v hv with rfl | rfl | rfl | rfl
      exacts [Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨huc, hu⟩), absurd rfl hvc,
        Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hcb.symm, hb⟩), Finset.mem_insert_self _ _]
  have hcnot : next u ∉ insert d (S.erase (next u)) := by simp [hcd]
  have hcurve := isCurve_cornerFlip h.curve hu hd aud adb
  have hnew : IsSampledChain lo hi (insert d (S.erase (next u))) (cornerNext next u d) sq
      (retagSign {t} τ) (retagLevel {t} lev) :=
    h.retag (by simpa using ht) (by simpa using hno) hcurve
      (fun x y => by
        rw [Finset.sum_singleton, curveChain_cornerFlip h.curve hu hd, hcircle]
        simp only [edgeChain]
        ring)
      (fun r hr => ⟨u, d, by simp [curveChain, hu, huc, e₁, e₂, hub], by
        rw [Finset.mem_singleton.1 hr, hcircle]
        simp [edgeChain, hud, hud.symm, hcd.symm, hbd.symm, huc,
          hub.symm]⟩)
      (fun r hr v hv hvS => by
        obtain rfl : v = next u := by
          by_contra hvc
          exact hvS (hmemS v (Finset.mem_singleton.1 hr ▸ hv) hvc)
        exact hfree)
      (fun r hr v hv hvS => honCurve v (by
        rcases hcorners v (Finset.mem_singleton.1 hr ▸ hv) with e | e | e | e
        exacts [.inl e, absurd (e ▸ hvS) hcnot, .inr (.inl e), .inr (.inr e)])) hexact
  refine ⟨hnew, ?_, fun hcl => hcl.cornerFlip h.curve hu hd aud adb⟩
  have hV : ((Finset.univ.filter fun r => retagLevel {t} lev r = 0).biUnion fun r =>
      squareVertices (sq r)) = ((Finset.univ.filter fun r => lev r = 0).biUnion fun r =>
        squareVertices (sq r)).erase (next u) := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hv⟩
      by_cases hrt : r = t
      · simp [retagLevel, hrt] at hr
      have hr0 : lev r = 0 := by simpa [retagLevel, hrt] using hr
      exact ⟨fun e => hrt (honly r hr0 (e ▸ hv)), r, hr0, hv⟩
    · rintro ⟨hvc, r, hr, hv⟩
      by_cases hrt : r = t
      · exact hnew.exists_level_zero (hmemS v (hrt ▸ hv) hvc)
      · exact ⟨r, by simp [retagLevel, hrt, hr], hv⟩
  have hcV : next u ∈ (Finset.univ.filter fun r => lev r = 0).biUnion fun r =>
      squareVertices (sq r) := by
    obtain ⟨r, hr, hv⟩ := h.exists_level_zero hc
    exact Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩, hv⟩
  have hScard : (insert d (S.erase (next u))).card = S.card := by
    rw [Finset.card_insert_of_notMem (by simp [hd]), Finset.card_erase_add_one hc]
  unfold firstLevelCount
  rw [hV, hScard, card_retagLevel_zero (ι := ι) ht, ← Finset.card_erase_add_one hcV]
  push_cast
  ring

end FloerLinks.Detection

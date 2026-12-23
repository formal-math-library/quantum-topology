/-
Lemmas only: the state reached by pushing a whole forest.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.FreeSole
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinalSectors
import Canon.Lemmas.FloerLinks.Detection.Tongue.Layered
import Canon.Lemmas.FloerLinks.Detection.Tongue.Schedule

/-!
# Reached states

A state reached by pushing a whole forest is fixed on its curve.  Every edge of the curve is one
of the first curve or a new side (`FloerLinks.Detection.PushForest.IsReached.next_cases`), and
from every vertex the curve leads back to the first one
(`FloerLinks.Detection.PushForest.IsReached.exists_iterate_mem`).  Readiness passes to it
(`FloerLinks.Detection.PushForest.IsReached.isReady`), and over a sampled chain no sector at a
vertex of the squares sees one sign in it
(`FloerLinks.Detection.PushForest.IsReached.not_seesOneSign`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector IsExposed IsAcuteAt)

/-- A sector that reaches no face reaches every octant. -/
theorem exists_exposed_or_sameSector (sheets : Set Square) (v : Vertex) (o o' : Lattice.Octant) :
    (∃ o₁ p, SameSector sheets v o o₁ ∧ IsExposed sheets v o₁ p) ∨ SameSector sheets v o o' := by
  by_cases hex : ∃ o₁ p, SameSector sheets v o o₁ ∧ IsExposed sheets v o₁ p
  · exact .inl hex
  push Not at hex
  refine .inr ?_
  have step : ∀ (q : Plane) (o₁ : Lattice.Octant), SameSector sheets v o o₁ →
      ∃ o₂, SameSector sheets v o o₂ ∧ o₂.side q = o'.side q ∧
        ∀ r, r ≠ q → o₂.side r = o₁.side r := fun q o₁ h => by
    rcases Bool.eq_or_eq_not (o₁.side q) (o'.side q) with e | e
    · exact ⟨o₁, h, e, fun r _ => rfl⟩
    · exact ⟨o₁.flip q, h.trans (SameSector.flip (hex o₁ q h)), by simp [e],
        fun r hr => Lattice.Octant.side_flip_of_ne o₁ hr⟩
  obtain ⟨o₁, h₁, a₁, -⟩ := step .xy o .refl
  obtain ⟨o₂, h₂, a₂, b₂⟩ := step .xz o₁ h₁
  obtain ⟨o₃, h₃, a₃, b₃⟩ := step .yz o₂ h₂
  suffices o₃ = o' by rwa [← this]
  refine Lattice.Octant.ext_side fun q => ?_
  cases q
  exacts [(b₃ .xy (by decide)).trans ((b₂ .xy (by decide)).trans a₁),
    (b₃ .xz (by decide)).trans a₂, a₃]

variable {ι : Type*} {sq : ι → Square} {a : TongueState ι}

/-- At a vertex of a square every sector reaches a face. -/
theorem exists_exposed_of_mem {t : ι} {v : Vertex} (hv : v ∈ squareVertices (sq t))
    (o : Lattice.Octant) :
    ∃ o₁ p, SameSector (Set.range sq) v o o₁ ∧ IsExposed (Set.range sq) v o₁ p := by
  obtain ⟨o', ho', -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
  rcases exists_exposed_or_sameSector (Set.range sq) v o o' with h | h
  · exact h
  · exact ⟨o', _, h, t, ho'.symm⟩

namespace PushForest

variable {F : PushForest sq a}

/-- A push comes before one entered over its new side. -/
theorem rank_lt_of_isNewSide (hc : IsCurve a.S a.next) {r s : ι} (hr : r ∈ F.pushed)
    (hs : s ∈ F.pushed)
    (h : IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) (F.start s) (F.stop s)) :
    F.rank r < F.rank s := by
  obtain ⟨w, hw, hxy⟩ := F.exists_new_of_isNewSide h
  rcases F.door s hs with ⟨hS, he⟩ | ⟨r', hr', hlt, hside⟩
  · have hwS : w ∈ a.S := by
      rcases hxy with rfl | rfl
      exacts [hS, he ▸ (hc.mem _).1 hS]
    exact absurd hwS (hw.elim (fun e => e ▸ (F.notMem r hr).1) fun e => e ▸ (F.notMem r hr).2)
  · have hmem : (w = F.start r' ∨ w = F.stop r') ∨ (w = F.fst r' ∨ w = F.snd r') := by
      rcases hside with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hxy with rfl | rfl <;>
        simp [e₁, e₂]
    rcases hmem with hd | hn
    · obtain hS | ⟨r'', hr'', hlt', hw'⟩ := F.door_end hc hr' hd
      · exact absurd hS (hw.elim (fun e => e ▸ (F.notMem r hr).1) fun e => e ▸ (F.notMem r hr).2)
      · exact (F.disjoint r hr r'' hr'' w hw hw').symm ▸ hlt'.trans hlt
    · rwa [F.disjoint r hr r' hr' w hw hn]

namespace IsReached

variable [DecidableEq ι] {b b' : TongueState ι} {x : Vertex}

/-- From every vertex of the reached curve starts an old edge or new side that is no door. -/
theorem exists_free_side (hb : F.IsReached F.pushed b) (hc : IsCurve a.S a.next) (hx : x ∈ b.S) :
    ∃ y, ((x ∈ a.S ∧ a.next x = y) ∨
      ∃ r ∈ F.pushed, IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) x y) ∧
      ∀ r ∈ F.pushed, ¬ (F.start r = x ∧ F.stop r = y) := by
  by_cases hE : (F.pushed.filter fun s => F.start s = x).Nonempty
  · obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image _ F.rank hE
    rw [Finset.mem_filter] at hs
    obtain ⟨hs, rfl⟩ := hs
    refine ⟨F.fst s, .inr ⟨s, hs, .inl ⟨rfl, rfl⟩⟩, fun r hr ⟨e₁, e₂⟩ => ?_⟩
    have hlt := rank_lt_of_isNewSide hc hs hr (.inl ⟨e₁, e₂⟩)
    exact absurd (hmax r (Finset.mem_filter.2 ⟨hr, e₁⟩)) (not_le.2 hlt)
  · have hno : ∀ r ∈ F.pushed, ∀ y, ¬(F.start r = x ∧ F.stop r = y) := fun r hr y h =>
      hE ⟨r, Finset.mem_filter.2 ⟨hr, h.1⟩⟩
    rcases (hb.2.1 x).1 hx with h | ⟨r, hr, rfl | rfl⟩
    · exact ⟨a.next x, .inl ⟨h, rfl⟩, fun r hr => hno r hr _⟩
    · exact ⟨F.snd r, .inr ⟨r, hr, .inr (.inl ⟨rfl, rfl⟩)⟩, fun r' hr' => hno r' hr' _⟩
    · exact ⟨F.stop r, .inr ⟨r, hr, .inr (.inr ⟨rfl, rfl⟩)⟩, fun r' hr' => hno r' hr' _⟩

/-- **An edge of the reached curve** is an edge of the first curve or a new side. -/
theorem next_cases (hb : F.IsReached F.pushed b) (hc : IsCurve a.S a.next) (hx : x ∈ b.S) :
    (x ∈ a.S ∧ a.next x = b.next x) ∨
      ∃ r ∈ F.pushed, IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) x (b.next x) := by
  obtain ⟨y, hy, hfree⟩ := hb.exists_free_side hc hx
  rw [(hb.2.2.2.2 x y hy hfree).2]
  exact hy

/-- **The forest fixes the reached state** on its curve. -/
theorem next_eq (hb : F.IsReached F.pushed b) (hb' : F.IsReached F.pushed b')
    (hc : IsCurve a.S a.next) (hx : x ∈ b.S) : b.next x = b'.next x := by
  obtain ⟨y, hy, hfree⟩ := hb.exists_free_side hc hx
  rw [(hb.2.2.2.2 x y hy hfree).2, (hb'.2.2.2.2 x y hy hfree).2]

/-- Along the reached curve one passes round every pushed square. -/
theorem exists_iterate_stop (hb : F.IsReached F.pushed b) (hc : IsCurve a.S a.next) {r : ι}
    (hr : r ∈ F.pushed) {x y : Vertex}
    (hside : IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) x y) :
    ∃ m, b.next^[m] x = y := by
  induction hn : F.pushed.sup F.rank - F.rank r using Nat.strong_induction_on
    generalizing r x y with
  | _ n ih =>
    subst hn
    by_cases hdoor : ∃ s ∈ F.pushed, F.start s = x ∧ F.stop s = y
    · obtain ⟨s, hs, rfl, rfl⟩ := hdoor
      have hlt := rank_lt_of_isNewSide hc hr hs hside
      have hle := Finset.le_sup (f := F.rank) hs
      obtain ⟨m₁, e₁⟩ := ih _ (by omega) hs (x := F.start s) (y := F.fst s) (.inl ⟨rfl, rfl⟩) rfl
      obtain ⟨m₂, e₂⟩ := ih _ (by omega) hs (x := F.fst s) (y := F.snd s) (.inr (.inl ⟨rfl, rfl⟩))
        rfl
      obtain ⟨m₃, e₃⟩ := ih _ (by omega) hs (x := F.snd s) (y := F.stop s) (.inr (.inr ⟨rfl, rfl⟩))
        rfl
      exact ⟨m₃ + (m₂ + m₁), by
        rw [Function.iterate_add_apply, Function.iterate_add_apply, e₁, e₂, e₃]⟩
    · push Not at hdoor
      exact ⟨1, (hb.2.2.2.2 x y (.inr ⟨r, hr, hside⟩) fun s hs h => hdoor s hs h.1 h.2).2⟩

/-- **The reached curve leads back to the first one.** -/
theorem exists_iterate_mem (hb : F.IsReached F.pushed b) (hc : IsCurve a.S a.next)
    (hx : x ∈ b.S) : ∃ m, b.next^[m] x ∈ a.S := by
  rcases (hb.2.1 x).1 hx with h | ⟨r, hr, h⟩
  · exact ⟨0, h⟩
  induction hn : F.rank r using Nat.strong_induction_on generalizing r x with
  | _ n ih =>
    subst hn
    obtain ⟨m, hm⟩ : ∃ m, b.next^[m] x = F.stop r := by
      obtain ⟨m₂, e₂⟩ := hb.exists_iterate_stop hc hr (x := F.snd r) (y := F.stop r)
        (.inr (.inr ⟨rfl, rfl⟩))
      rcases h with rfl | rfl
      · obtain ⟨m₁, e₁⟩ := hb.exists_iterate_stop hc hr (x := F.fst r) (y := F.snd r)
          (.inr (.inl ⟨rfl, rfl⟩))
        exact ⟨m₂ + m₁, by rw [Function.iterate_add_apply, e₁, e₂]⟩
      · exact ⟨m₂, e₂⟩
    rcases F.door_end hc hr (w := F.stop r) (.inr rfl) with hS | ⟨r', hr', hlt, h'⟩
    · exact ⟨m, hm ▸ hS⟩
    · obtain ⟨m', hm'⟩ :=
        ih _ hlt ((hb.2.1 (F.stop r)).2 (.inr ⟨r', hr', h'⟩)) r' hr' h' rfl
      exact ⟨m' + m, by rwa [Function.iterate_add_apply, hm]⟩

variable [Fintype ι]

open Classical in
/-- **A reached state is ready** when the first one is. -/
theorem isReady (hb : F.IsReached F.pushed b) (ha : a.IsReady sq) : b.IsReady sq := by
  obtain ⟨l, b₀, hpath, -, hb₀⟩ := F.exists_isTonguePath ha.curve
  replace hb₀ : F.IsReached F.pushed b₀ := by convert hb₀
  have h₀ : b₀.IsReady sq := (hpath.sign_eq ha).1
  have hS : b.S = b₀.S := Finset.ext fun v => (hb.2.1 v).trans (hb₀.2.1 v).symm
  have hτ : b.τ = b₀.τ := funext fun r => (hb.2.2.1 r).trans (hb₀.2.2.1 r).symm
  have hlev : b.lev = b₀.lev := funext fun r => (hb.2.2.2.1 r).trans (hb₀.2.2.2.1 r).symm
  have hcurve : ∀ x y, curveChain b.S b.next x y = curveChain b₀.S b₀.next x y := by
    intro x y
    have key : ∀ u w, (u ∈ b.S ∧ b.next u = w) ↔ (u ∈ b₀.S ∧ b₀.next u = w) := fun u w => by
      rw [← hS]
      exact and_congr_right fun hu => by rw [hb.next_eq hb₀ ha.curve hu]
    simp only [curveChain, key]
  refine ⟨hb.1, fun x y => ?_, fun j x y hz hlow => ?_, fun r x y hn hr => ?_⟩
  · simp only [hτ, hlev, hcurve]
    exact h₀.boundary x y
  · rw [hcurve] at hz
    simp only [hlev] at hlow
    simp only [hτ, hlev]
    exact h₀.balanced j x y hz hlow
  · rw [hcurve] at hn ⊢
    rw [hτ] at hr ⊢
    exact h₀.runsAlong r x y hn hr

variable {lo hi : Vertex}

/-- **No sector sees one sign in the end.** -/
theorem not_seesOneSign (hb : F.IsReached F.pushed b)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (hall : ∀ t, ∀ v ∈ squareVertices (sq t), v ∉ a.S →
      ∃ r ∈ F.pushed, v = F.fst r ∨ v = F.snd r)
    (hodd : ∀ r ∈ F.pushed, ∀ w, w = F.fst r ∨ w = F.snd r → w.level % 2 = 1 →
      ∃ t ∈ F.pushed, IsSoleFreeAt sq a.τ t w)
    {t : ι} {v : Vertex} (hv : v ∈ squareVertices (sq t)) (o : Lattice.Octant) :
    ¬SeesOneSign sq b.τ v o := by
  obtain ⟨l, b₀, hpath, hl, hb₀⟩ := F.exists_isTonguePath h.curve
  replace hb₀ : F.IsReached F.pushed b₀ := by convert hb₀
  rw [show b.τ = b₀.τ from funext fun r => (hb.2.2.1 r).trans (hb₀.2.2.1 r).symm]
  by_cases hvS : v ∈ a.S
  · refine hpath.not_seesOneSign (h.acute v) fun hsees => ?_
    obtain ⟨o₁, p, hs, hex⟩ := exists_exposed_of_mem hv o
    exact absurd (hsees.congr hs) (h.onCurve v hvS o₁ p hex)
  · obtain ⟨r, hr, hnew⟩ := hall t v hv hvS
    obtain ⟨t₁, ht₁, hsole⟩ : ∃ t₁ ∈ F.pushed, IsSoleFreeAt sq a.τ t₁ v := by
      rcases Nat.mod_two_eq_zero_or_one ((v.level % 2).natAbs) with hev | hev
      · obtain ⟨r₀, hr₀⟩ := h.free t v hv hvS
        exact ⟨r, hr, (F.free r hr v hnew (by omega)).isSoleFreeAt (h.acute v) hr₀⟩
      · exact hodd r hr v hnew (by omega)
    obtain ⟨o₀, p₀, hface, -, -, honly⟩ := hsole
    exact hpath.not_seesOneSign_of_free (h.acute v) ((hl t₁).2 ht₁) hface honly o

end IsReached

end PushForest

end FloerLinks.Detection

/-
Lemmas only: a covering forest of pushes of a sampled chain gives a covering tongue path.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.Layered
import Canon.Lemmas.FloerLinks.Detection.Tongue.Schedule

/-!
# Covering tongue paths from forests of pushes

A forest of pushes of a sampled chain that has every vertex off the curve among its new ones,
that has at every odd one a sole free square among its own, and after which the dual arrows have
no cycle, gives a tongue path that covers every vertex and leaves no cycle of dual arrows.
-/

open scoped Manifold
open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (IsExposed)

variable {ι : Type*} {sq : ι → Square} {a : TongueState ι} {F : PushForest sq a}

/-- A new side that is no door lies on the curve in the end. -/
theorem PushForest.IsReached.curveChain_eq_one [DecidableEq ι] {b : TongueState ι}
    (hb : F.IsReached F.pushed b) {x y : Vertex}
    (hside : (x ∈ a.S ∧ a.next x = y) ∨
      ∃ r ∈ F.pushed, IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) x y)
    (hfree : ∀ r ∈ F.pushed, ¬ (F.start r = x ∧ F.stop r = y)) :
    curveChain b.S b.next x y = 1 := by
  obtain ⟨hx, hxy⟩ := hb.2.2.2.2 x y hside hfree
  rw [curveChain, if_pos ⟨hx, hxy⟩, if_neg, sub_zero]
  rintro ⟨hy, hyx⟩
  exact hb.1.not_back y hy (by rw [hyx, hxy])

variable [Fintype ι] {lo hi : Vertex}

open Classical in
/-- **A covering forest of pushes is a covering tongue path.** -/
theorem PushForest.exists_coveringPath (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (F : PushForest sq a)
    (hall : ∀ t, ∀ v ∈ squareVertices (sq t), v ∉ a.S →
      ∃ r ∈ F.pushed, v = F.fst r ∨ v = F.snd r)
    (hodd : ∀ r ∈ F.pushed, ∀ w, w = F.fst r ∨ w = F.snd r → w.level % 2 = 1 →
      ∃ t ∈ F.pushed, IsSoleFreeAt sq a.τ t w)
    (hacyclic : ∀ b, F.IsReached F.pushed b →
      ∀ t, ¬ TransGen (IsDualArrow b.S b.next sq b.τ b.lev) t t) :
    ∃ l b, IsTonguePath sq a l b ∧ (∀ t, squareVertices (sq t) ⊆ b.S) ∧
      (∀ t, ¬ TransGen (IsDualArrow b.S b.next sq b.τ b.lev) t t) ∧
      ∀ v o p, v.level % 2 = 1 → IsExposed (Set.range sq) v o p → SeesOneSign sq a.τ v o →
        ∃ t ∈ l, MeetsSector sq v o t := by
  obtain ⟨l, b, hpath, hl, hb⟩ := F.exists_isTonguePath h.curve
  refine ⟨l, b, hpath, hb.covered F hall, hacyclic b hb, fun v o p hv hex hsees => ?_⟩
  have hv' : v ∉ a.S := fun hS' => h.onCurve v hS' o p hex hsees
  obtain ⟨r, hr⟩ := hex
  obtain ⟨t₀, ht₀, hnew⟩ := hall r v
    (hr ▸ mem_squareVertices.2 (Lattice.vertex_octantFace v o p)) hv'
  obtain ⟨t, ht, o₀, p₀, hface, -, -, honly⟩ := hodd t₀ ht₀ v hnew hv
  refine ⟨t, (hl t).2 ht, ?_⟩
  rcases honly o hsees with hs | hs
  · exact ⟨o₀, p₀, hs, hface⟩
  · exact ⟨o₀.flip p₀, p₀, hs, by rw [hface, Lattice.octantFace_flip]⟩

end FloerLinks.Detection

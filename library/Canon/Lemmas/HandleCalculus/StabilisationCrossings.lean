/-
The common points of the curves of a stabilisation of a trisection diagram.
-/
import Canon.Lemmas.HandleCalculus.DiagramMoveLaws

/-!
# Crossings of a stabilisation

A stabilisation of a trisection diagram has all common points of two colours that the diagram has,
and two more.

## Main results

* `HandleCalculus.DiagramMoves.encard_inter_of_isStandardStabilising`: two colours of a stabilising
  diagram have two common points.
* `HandleCalculus.DiagramMoves.encard_inter_of_isStabilisation`: a stabilisation adds two common
  points to those of two colours.
-/

open Set Metric Trisection

namespace HandleCalculus.DiagramMoves

/-- In a stabilising diagram the curves of two colours have two common points, one in each of the
two blocks whose third curve has one of these colours. -/
theorem encard_inter_of_isStandardStabilising {T : Diagram} (h : IsStandardStabilising T)
    {c d : Fin 3} (hcd : c ≠ d) : (T.system c ∩ T.system d).encard = 2 := by
  obtain ⟨e, hb, hm⟩ := blocks_meet h
  obtain ⟨x, ⟨hxc, hxd⟩, hx⟩ := (hm c).2 d hcd.symm
  obtain ⟨y, ⟨hyd, hyc⟩, hy⟩ := (hm d).2 c hcd
  have hne : x ≠ y := fun e => disjoint_left.1 (hb c d c c hcd) hxc (e ▸ hyc)
  have : T.system c ∩ T.system d = {x, y} := by
    ext z
    simp only [Diagram.system, mem_inter_iff, mem_iUnion, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      obtain ⟨b, rfl⟩ := (e c).surjective i
      obtain ⟨b', rfl⟩ := (e d).surjective j
      obtain rfl : b = b' := by_contra fun hne => disjoint_left.1 (hb b b' c d hne) hi hj
      rcases (by decide : ∀ b c d : Fin 3, c ≠ d → b = c ∨ b = d ∨
        (c = b + 1 ∧ d = b + 2) ∨ (d = b + 1 ∧ c = b + 2)) b c d hcd with
        rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (hx z ⟨hi, hj⟩)
      · exact .inr (hy z ⟨hj, hi⟩)
      · exact absurd hj (disjoint_left.1 (hm b).1 hi)
      · exact absurd hi (disjoint_left.1 (hm b).1 hj)
    · rintro (rfl | rfl)
      exacts [⟨⟨_, hxc⟩, _, hxd⟩, ⟨⟨_, hyc⟩, _, hyd⟩]
  rw [this, encard_pair hne]

/-- A stabilisation adds two common points to those of the curves of two colours. -/
theorem encard_inter_of_isStabilisation {T T' : Diagram} (h : IsStabilisation T T') {c d : Fin 3}
    (hcd : c ≠ d) :
    (T'.system c ∩ T'.system d).encard = (T.system c ∩ T.system d).encard + 2 := by
  obtain ⟨T₀, e, e₀, f, f₀, h₀, -, -, -, -, hd, hd₀, -, -, -, -, hf, hf₀, -, -, ho, hs⟩ := h
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  have ha : ∀ c, T.system c ⊆ (e '' closedBall 0 (1 / 2))ᶜ := fun c x hx hx' =>
    disjoint_left.1 (hd c) (image_mono hsub hx') hx
  have hb : ∀ c, T₀.system c ⊆ (e₀ '' closedBall 0 (1 / 2))ᶜ := fun c x hx hx' =>
    disjoint_left.1 (hd₀ c) (image_mono hsub hx') hx
  have key : ∀ {c d} {x y}, x ∈ T.system c → y ∈ T₀.system d → f x ≠ f₀ y := by
    intro c d x y hx hy hxy
    obtain ⟨z, -, hz, rfl, -⟩ := ho x (ha c hx) y (hb d hy) hxy
    exact disjoint_left.1 (hd c) (mem_image_of_mem e (by simpa using hz.le)) hx
  have : T'.system c ∩ T'.system d =
      f '' (T.system c ∩ T.system d) ∪ f₀ '' (T₀.system c ∩ T₀.system d) := by
    rw [hs c, hs d]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩⟩
      · exact .inl ⟨x, ⟨hx, hf (ha d hy) (ha c hx) hxy ▸ hy⟩, rfl⟩
      · exact absurd hxy.symm (key hx hy)
      · exact absurd hxy (key hy hx)
      · exact .inr ⟨x, ⟨hx, hf₀ (hb d hy) (hb c hx) hxy ▸ hy⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨.inl ⟨x, hx.1, rfl⟩, .inl ⟨x, hx.2, rfl⟩⟩
      · exact ⟨.inr ⟨x, hx.1, rfl⟩, .inr ⟨x, hx.2, rfl⟩⟩
  rw [this, encard_union_eq, (hf.mono fun x hx => ha c hx.1).encard_image,
    (hf₀.mono fun x hx => hb c hx.1).encard_image, encard_inter_of_isStandardStabilising h₀ hcd]
  exact disjoint_left.2 fun z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩ => key hx.1 hy.1 (hxz.trans hyz.symm)

end HandleCalculus.DiagramMoves

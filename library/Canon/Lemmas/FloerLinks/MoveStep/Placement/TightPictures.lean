/-
Pictures of the arcs of the two sides of a move in their disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Collar
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MovedModels
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Pictures

/-!
# Tight pictures

The arcs of a diagram that touches a round disc only at their ends picture themselves in this
disc.  A map that carries them onto the arcs of another diagram carries the crossings to crossings
with over branch on over branch as soon as the over branch can be told from arcs and order.

## Main definitions and results

* `FloerLinks.MovePlacement.IsArcIndex.exists_picture`: the picture.
* `FloerLinks.MovePlacement.IsCollar.agree`: two sides have one collar.
* `FloerLinks.MovePlacement.IsLayeredTimes`: the over branch is told by arc and order.
* `FloerLinks.MovePlacement.mem_crossingTimes_of_carries`: crossings go to crossings.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {a : ℕ} {L L' : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges} {g' : Fin a → ℕ → Fin D'.numEdges} {c : ℝ × ℝ} {r R R₂ : ℝ}
  {m : ℕ}

/-- The arcs picture themselves in their disc. -/
theorem IsArcIndex.exists_picture (h : IsArcIndex D (roundDisc c r) L g) (ha : 0 < a) (hr : 0 < r)
    (hD : FitsDisc D (roundDisc c r) m) (hrim : TouchesRimAtEnds D (roundDisc c r)) :
    ∃ p, IsArcPicture h m c r (fun i => (h.chain i).path) p ∧
      p '' {x | m ≤ (x : ℕ)} = IsChainSystem.crossingTimes h.chain := by
  refine exists_isArcPicture h ha hD (h.isChainSystem hr hD hrim) 0 (fun i k hk => ?_)
    fun x i k s j l t hr' _ hx _ _ => not_lt.1 fun hlt => ?_
  · have h0 := (h.runs_iff (i := i) (τ := (0 : ℝ))).2 ⟨hk, le_rfl, zero_le_one⟩
    have h1 := (h.runs_iff (i := i) (τ := (1 : ℝ))).2 ⟨hk, zero_le_one, le_rfl⟩
    obtain ⟨hlo, -, hhi⟩ := (h.chain i).lo_lt_hi (show k < (h.chain i).length from hk)
    exact ⟨hk, rfl, le_antisymm h0.2.1 hlo, le_antisymm hhi h1.2.2⟩
  · refine (not_inDisc_of_outer (strictConvex_roundDisc c r).convex
      ⟨c, lt_mem_interior (by simp; positivity)⟩ hD hlt).1 ?_
    rw [← hx]
    exact h.inDisc i k hr'.1

/-- The ends of the arcs in their pictures. -/
theorem IsArcIndex.arcEnd_chain (h : IsArcIndex D U L g) (x : Fin a × Bool) :
    arcEnd (fun i => (h.chain i).path) x = h.rimPoint x := by
  obtain ⟨i, _ | _⟩ := x
  · exact ((h.chain i).path_ends.1).trans (h.vertex_chain i (h.length_pos i))
  · exact ((h.chain i).path_ends.2).trans (h.vertex_chain_length i)

/-- The ends of moved arcs. -/
theorem IsArcIndex.rimPoint_moved (A : OrientedAffine) (h : IsArcIndex D U L g)
    (x : Fin a × Bool) : (h.moved A).rimPoint x = A.map (h.rimPoint x) := by
  obtain ⟨i, _ | _⟩ := x <;> rfl

/-- The other side has the collar of the one, its ends numbered through a permutation that keeps
entries and exits. -/
theorem IsCollar.agree {h : IsArcIndex D (roundDisc c R) L g}
    {α : Fin a × Bool → ℝ → ℝ} (hcol : IsCollar D c R R₂ h α)
    (hag : AgreeOutside D D' (roundDisc c R) m) (h' : IsArcIndex D' (roundDisc c R) L' g')
    (π : Equiv.Perm (Fin a × Bool)) (hπ : ∀ x, (π x).2 = x.2)
    (hrim : ∀ x, h'.rimPoint x = h.rimPoint (π x)) :
    IsCollar D' c R R₂ h' fun x => α (π x) := by
  have hstub : ∀ x, D'.tail (h'.stub x) = D.tail (h.stub (π x)) ∧
      D'.head (h'.stub x) = D.head (h.stub (π x)) := by
    intro x
    obtain ⟨e, -, ht, hh⟩ := hag.exists_not_inDisc (h.not_inDisc_stub (π x))
    suffices e = h'.stub x by rw [← this]; exact ⟨ht.symm, hh.symm⟩
    have hr := hrim x
    have hb := hπ x
    obtain ⟨i, b⟩ := x
    obtain ⟨j, b', hj⟩ : ∃ j b', π (i, b) = (j, b') := ⟨_, _, rfl⟩
    rw [hj] at hr hb hh ht
    obtain rfl : b' = b := hb
    cases b'
    · refine D'.head_injective ?_
      rw [← hh, h.head_stub_false, h'.head_stub_false]
      exact hr.symm
    · refine D'.tail_injective ?_
      rw [← ht, h.tail_stub_true, h'.tail_stub_true]
      exact hr.symm
  have hfar : ∀ x, h'.farEnd x = h.farEnd (π x) := by
    intro x
    have hb := hπ x
    obtain ⟨i, b⟩ := x
    obtain ⟨j, b', hj⟩ : ∃ j b', π (i, b) = (j, b') := ⟨_, _, rfl⟩
    have hs := hstub (i, b)
    rw [hj] at hb hs ⊢
    obtain rfl : b' = b := hb
    cases b'
    exacts [hs.1, hs.2]
  refine ⟨hcol.lt, fun x => hcol.continuous (π x), fun x => (hrim x).trans (hcol.rimPoint_eq _),
    fun x y => ?_, fun x => ?_, fun e he y hy hle => ?_,
    fun x y hxy => hcol.ne (π x) (π y) (π.injective.ne hxy)⟩
  · rw [hrim, hfar]
    exact hcol.mem_iff (π x) y
  · rw [hfar]
    exact hcol.farEnd_lt (π x)
  · obtain ⟨e₀, he₀, ht, hh⟩ := hag.symm.exists_not_inDisc he
    obtain ⟨x, rfl⟩ := hcol.outer e₀ he₀ y (ht ▸ hh ▸ hy) hle
    refine ⟨π.symm x, D'.tail_injective ?_⟩
    rw [(hstub _).1, π.apply_symm_apply]
    exact ht.symm

/-- The first branch of a pair is over by this rule: it lies on the earlier arc, or on the same
arc and is met first exactly if `first`. -/
def IsLayeredTimes (first : Bool) (q : (Fin a × ℝ) × Fin a × ℝ) : Prop :=
  q.1.1 < q.2.1 ∨ q.1.1 = q.2.1 ∧ if first then q.1.2 < q.2.2 else q.2.2 < q.1.2

/-- **Crossings go to crossings.**  Arcs carried onto others carry the crossing pairs, over branch
first, to crossing pairs, if in both systems the over branch is told by one rule. -/
theorem mem_crossingTimes_of_carries {γ γ' : Fin a → ℝ → ℝ × ℝ}
    {P P' : Set ((Fin a × ℝ) × Fin a × ℝ)} {c' : ℝ × ℝ} {r' : ℝ} (hγ : IsArcs c r γ P)
    (hγ' : IsArcs c' r' γ' P') {k : ℝ × ℝ → ℝ × ℝ} {σ : Fin a → ℝ → ℝ}
    (hσ : ∀ i, StrictMonoOn (σ i) (Icc 0 1) ∧ σ i 0 = 0 ∧ σ i 1 = 1)
    (hcar : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, k (γ i t) = γ' i (σ i t))
    {first : Bool} (hP : ∀ q ∈ P, IsLayeredTimes first q) (hP' : ∀ q ∈ P', IsLayeredTimes first q)
    {q : (Fin a × ℝ) × Fin a × ℝ} (hq : q ∈ P) :
    ((q.1.1, σ q.1.1 q.1.2), q.2.1, σ q.2.1 q.2.2) ∈ P' := by
  obtain ⟨⟨i, s⟩, j, t⟩ := q
  obtain ⟨hs, ht, hne, he⟩ := hγ.mem _ hq
  have hs' := Ioo_subset_Icc_self hs
  have ht' := Ioo_subset_Icc_self ht
  have hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, σ i u ∈ Icc (0 : ℝ) 1 := fun i u hu =>
    ⟨(hσ i).2.1.symm.trans_le ((hσ i).1.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1),
      ((hσ i).1.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2).trans_eq (hσ i).2.2⟩
  have hne' : (i, σ i s) ≠ (j, σ j t) := by
    intro e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact hne (Prod.ext rfl ((hσ i).1.injOn hs' ht' e'))
  have heq : γ' i (σ i s) = γ' j (σ j t) := by
    rw [← hcar i s hs', ← hcar j t ht']
    exact congrArg k he
  refine (hγ'.meet i j _ (hmem i s hs') _ (hmem j t ht') heq hne').resolve_right fun hswap => ?_
  have h₁ := hP _ hq
  have h₂ := hP' _ hswap
  rcases h₁ with hlt | ⟨hij, hb⟩ <;> rcases h₂ with hlt' | ⟨hji, hb'⟩
  · exact lt_asymm hlt hlt'
  · exact hlt.ne hji.symm
  · exact hlt'.ne hij.symm
  · obtain rfl : i = j := hij
    cases first <;> simp only [Bool.false_eq_true, if_false, if_true] at hb hb'
    · exact lt_asymm hb' ((hσ i).1 ht' hs' hb)
    · exact lt_asymm hb' ((hσ i).1 hs' ht' hb)

end FloerLinks.MovePlacement

end

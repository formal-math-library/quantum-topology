import Canon.Lemmas.GroupTheory.TreeAction.FreeEdges
import Canon.Lemmas.GroupTheory.TreeCocycle
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.Group

/-!
# Stabilisers of free actions with one orbit of edges

A group that acts freely on the edges of a tree with one orbit of edges retracts onto the
stabiliser of each vertex.  Hence, if it is finitely generated, so are these stabilisers.

## Main results

* `TreeAction.IsFreeOnEdges.exists_retraction`;
* `TreeAction.IsFreeOnEdges.fg_stabilizer`.
-/

open MulAction SimpleGraph

universe u v

namespace TreeAction.IsFreeOnEdges

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}

/-- A group with one orbit of free edges retracts onto the stabiliser of a vertex. -/
theorem exists_retraction (hT : IsFreeOnEdges G T) {a b : V} (hab : T.Adj a b)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ g : G, s(g • a, g • b) = s(x, y)) (v : V) :
    ∃ φ : G →* stabilizer G v, ∀ g : stabilizer G v, φ g = g := by
  classical
  let γ : V → G := fun x =>
    if x = v then 1 else if h : ∃ g : G, g • v = x then h.choose else 1
  have hγ : ∀ x, (∃ g : G, g • v = x) → γ x • v = x := fun x hx => by
    by_cases h : x = v
    · simp [γ, h]
    · simp only [γ, if_neg h, dif_pos hx]
      exact hx.choose_spec
  let c : G → V → stabilizer G v := fun w x =>
    if h : ∃ g : G, g • v = x then
      ⟨(γ (w • x))⁻¹ * w * γ x, by
        obtain ⟨g, hg⟩ := h
        rw [mem_stabilizer_iff, mul_smul, mul_smul, hγ x ⟨g, hg⟩, inv_smul_eq_iff,
          hγ _ ⟨w * g, by rw [mul_smul, hg]⟩]⟩
    else 1
  have hmem : ∀ (w : G) x, (∃ g : G, g • v = w • x) ↔ ∃ g : G, g • v = x := fun w x =>
    ⟨fun ⟨g, hg⟩ => ⟨w⁻¹ * g, by rw [mul_smul, hg, inv_smul_smul]⟩,
      fun ⟨g, hg⟩ => ⟨w * g, by rw [mul_smul, hg]⟩⟩
  have hc : ∀ w w' x, c (w * w') x = c w (w' • x) * c w' x := fun w w' x => by
    by_cases h : ∃ g : G, g • v = x
    · simp only [c, dif_pos h, dif_pos ((hmem w' x).2 h), mul_smul]
      refine Subtype.ext ?_
      simp only [Subgroup.coe_mul]
      group
    · simp only [c, dif_neg h, dif_neg (fun h' => h ((hmem w' x).1 h')), one_mul]
  let d : G → stabilizer G v := fun g => c g a * (c g b)⁻¹
  let ε : V → V → stabilizer G v := fun x y =>
    if h : ∃ g : G, g • a = x ∧ g • b = y then d h.choose
    else if h' : ∃ g : G, g • a = y ∧ g • b = x then (d h'.choose)⁻¹ else 1
  have huniq : ∀ {g g' : G}, s(g • a, g • b) = s(g' • a, g' • b) → g = g' :=
    fun h => hT.eq_of_sym2_eq hab h
  have hεval : ∀ g : G, ε (g • a) (g • b) = d g ∧ ε (g • b) (g • a) = (d g)⁻¹ := fun g => by
    have h : ∃ g' : G, g' • a = g • a ∧ g' • b = g • b := ⟨g, rfl, rfl⟩
    have hch : h.choose = g := huniq (by rw [h.choose_spec.1, h.choose_spec.2])
    have hno : ¬ ∃ g' : G, g' • a = g • b ∧ g' • b = g • a := fun ⟨g', h1, h2⟩ => by
      obtain rfl := huniq (show s(g' • a, g' • b) = s(g • a, g • b) by rw [h1, h2, Sym2.eq_swap])
      exact hab.ne (smul_left_cancel _ h1)
    refine ⟨by simp only [ε, dif_pos h, hch], ?_⟩
    simp only [ε, dif_neg hno]
    rw [dif_pos h, hch]
  have hε : ∀ {x y}, T.Adj x y → ε y x = (ε x y)⁻¹ := fun {x y} h => by
    obtain ⟨g, hg⟩ := hone h
    rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [(hεval g).1, (hεval g).2]
    · rw [(hεval g).1, (hεval g).2, inv_inv]
  have hcε : ∀ w {x y}, T.Adj x y → c w x * ε x y = ε (w • x) (w • y) * c w y := by
    intro w x y h
    obtain ⟨g, hg⟩ := hone h
    rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [(hεval g).1, ← mul_smul, ← mul_smul, (hεval (w * g)).1]
      simp only [d, hc, mul_inv_rev]
      group
    · rw [(hεval g).2, ← mul_smul, ← mul_smul, (hεval (w * g)).2]
      simp only [d, hc, mul_inv_rev, inv_inv]
      group
  obtain ⟨φ, Φ, hΦ, -, hkey⟩ :=
    hT.isTree.exists_hom_of_cocycle (fun w _ _ h => hT.adj w h) c hc ε hε hcε v
  refine ⟨φ, fun g => ?_⟩
  have h := hkey g v
  rw [hΦ, mul_one, mem_stabilizer_iff.1 g.2, hΦ, one_mul] at h
  rw [h]
  refine Subtype.ext ?_
  simp only [c, dif_pos (⟨1, one_smul G v⟩ : ∃ g' : G, g' • v = v)]
  simp [γ, mem_stabilizer_iff.1 g.2]

/-- The vertex stabilisers of a finitely generated group with one orbit of free edges are
finitely generated. -/
theorem fg_stabilizer (hT : IsFreeOnEdges G T) {a b : V} (hab : T.Adj a b)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ g : G, s(g • a, g • b) = s(x, y)) [Group.FG G] (v : V) :
    (stabilizer G v).FG := by
  obtain ⟨φ, hφ⟩ := hT.exists_retraction hab hone v
  rw [← Group.fg_iff_subgroup_fg]
  exact Group.fg_of_surjective (f := φ) fun g => ⟨g, hφ g⟩

end TreeAction.IsFreeOnEdges

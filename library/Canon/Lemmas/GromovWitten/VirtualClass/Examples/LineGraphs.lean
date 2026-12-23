/-
The graphs of the fixed maps of degree one.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Slots

/-!
# Graphs of degree one

A fixed map of degree one is an isomorphism on one component of its domain.  Contracted curves are
joined to this component at `0` and at `∞`, and their genera add up to the genus of the domain.

## Main definitions

* `GromovWitten.FixedMaps.lineGraph`: the graph with a given genus over `0`.

## Main results

* `GromovWitten.FixedMaps.sumFixedGraph_degree_one`: a sum over the graphs of degree one.
-/

open Function GromovWitten.TorusKnotBrane

namespace GromovWitten.FixedMaps

variable {g a b e : ℕ}

/-- The **graph of degree one** with the genus `p` over `0` and the genus `g - p` over `∞`. -/
def lineGraph (p : Fin (g + 1)) : FixedGraph g 1 0 1 1 1 where
  genus := Sum.elim (fun _ => p) fun _ => p.rev
  ends _ := (0, 0)
  degree _ := 1
  leg := Fin.elim0
  connected := by
    have h : (incidenceGraph fun _ : Fin 1 => ((0 : Fin 1), (0 : Fin 1))).Adj (.inl 0) (.inr 0) :=
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨Sum.inl_ne_inr, .inl ⟨0, rfl, rfl⟩⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨.inl 0, fun v => ?_⟩
    rcases v with v | v <;> rw [Subsingleton.elim v 0]
    exact h.reachable
  degree_pos _ := one_pos
  degree_sum := rfl
  genus_eq := by simp; omega

/-- A graph of degree one has one edge and two vertices. -/
theorem eq_one_of_degree_one (Γ : FixedGraph g 1 0 a b e) : a = 1 ∧ b = 1 ∧ e = 1 := by
  obtain rfl : e = 1 := by
    refine le_antisymm ?_ (Nat.pos_of_ne_zero fun he => ?_)
    · rw [← Γ.degree_sum]
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => (Γ.degree i : ℕ)) 1
        fun i _ => Γ.degree_pos i
    · subst he
      simpa using Γ.degree_sum
  have h (v : Fin a ⊕ Fin b) : v = .inl (Γ.ends 0).1 ∨ v = .inr (Γ.ends 0).2 := by
    obtain ⟨⟨k, s⟩, rfl⟩ := exists_slotVertex_eq (Γ := Γ) (m := (![] : Fin 0 → _)) 0 v
    rw [Subsingleton.elim k 0]
    cases s
    exacts [.inl rfl, .inr rfl]
  have ha : Subsingleton (Fin a) := subsingleton_of_forall_eq (Γ.ends 0).1 fun i => by
    simpa using h (.inl i)
  have hb : Subsingleton (Fin b) := subsingleton_of_forall_eq (Γ.ends 0).2 fun i => by
    simpa using h (.inr i)
  have := (Γ.ends 0).1.pos
  have := (Γ.ends 0).2.pos
  rw [Fin.subsingleton_iff_le_one] at ha hb
  omega

/-- The graphs of degree one are given by the genus over `0`. -/
theorem bijective_lineGraph : Bijective (lineGraph (g := g)) := by
  refine ⟨fun p q h => congrArg (fun Γ => Γ.genus (.inl 0)) h, fun Γ => ⟨Γ.genus (.inl 0), ?_⟩⟩
  have hg : (lineGraph (Γ.genus (.inl 0))).genus = Γ.genus := funext fun v => by
    have h := Γ.genus_eq
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h
    rcases v with v | v <;> rw [Subsingleton.elim v 0]
    · rfl
    · refine Fin.ext ((Fin.val_rev _).trans ?_)
      omega
  have hd : (lineGraph (Γ.genus (.inl 0))).degree = Γ.degree := funext fun i =>
    Fin.ext (le_antisymm (Γ.degree_pos i) (Nat.lt_succ_iff.1 (Γ.degree i).2))
  have he : (lineGraph (Γ.genus (.inl 0))).ends = Γ.ends := Subsingleton.elim _ _
  have hl : (lineGraph (Γ.genus (.inl 0))).leg = Γ.leg := Subsingleton.elim _ _
  generalize lineGraph (Γ.genus (.inl 0)) = Δ at hg hd he hl ⊢
  cases Γ
  cases Δ
  simp_all

/-- **A sum over the graphs of degree one.** -/
theorem sumFixedGraph_degree_one {K : Type*} [Field K]
    (f : ∀ {a b e : ℕ}, FixedGraph g 1 0 a b e → K) :
    sumFixedGraph g 1 0 f = ∑ p : Fin (g + 1), f (lineGraph p) := by
  have h0 {a b e : ℕ} (h : ¬ (a = 1 ∧ b = 1 ∧ e = 1)) :
      (∑ Γ : FixedGraph g 1 0 a b e, f Γ) / ((a.factorial * b.factorial * e.factorial : ℕ) : K) =
        0 := by
    have : IsEmpty (FixedGraph g 1 0 a b e) := ⟨fun Γ => h (eq_one_of_degree_one Γ)⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_div]
  rw [sumFixedGraph, Finset.sum_eq_single 1 (fun e _ he => ?_) (by simp),
    Finset.sum_eq_single 1 (fun a _ ha => ?_) (by simp),
    Finset.sum_eq_single 1 (fun b _ hb => h0 (by tauto)) (by simp)]
  · rw [bijective_lineGraph.sum_comp f]
    simp
  · exact Finset.sum_eq_zero fun b _ => h0 (by tauto)
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => h0 (by tauto)

end GromovWitten.FixedMaps

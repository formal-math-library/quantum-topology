/-
The trivalent vertex as the only planar matching without turnbacks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.StateTangles
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Published2.TemperleyLieb.Bend
import Canon.Published2.TemperleyLieb.Fork
import Canon.Skein.TQFT.ColouringBasisVector.ClaspedUniqueness

/-!
# The trivalent vertex

The proofs describe the diagram of a trivalent vertex by a property: no strand turns back to its own
edge.  The official diagram is given by a formula.  It is the only planar matching with the
property, and the colours of the edges are then an admissible triple.

## Main results

* `Published2.Links.TemperleyLieb.exists_eq_fork_iff`: the matchings without turnbacks.
* `Published2.Links.TemperleyLieb.hasVertexTangle_iff`: the tangle in the box of a vertex.
-/

open Published2.TemperleyLieb TemperleyLiebB
open Canon.BHMVPlanar (cableRow)
open Sum (inl inr)

namespace Published2.Links.TemperleyLieb

variable {a b c m n : ℕ}

/-- The edge of a trivalent vertex at a boundary point: `0` for the edge below, `1` and `2` for the
two edges above. -/
private def edge (a : ℕ) : Fin m ⊕ Fin n → Fin 3 :=
  Sum.elim (fun _ => 0) fun y => if (y : ℕ) < a then 1 else 2

private theorem edge_cast {m' n' : ℕ} (hm : m = m') (hn : n = n') (D : Diagram m n)
    (h : ∀ x, edge a (D.1 x) ≠ edge a x) (x : Fin m' ⊕ Fin n') :
    edge a ((cast (congrArg₂ Diagram hm hn) D).1 x) ≠ edge a x := by
  subst hm hn
  exact h x

private theorem edge_model (i j k : ℕ) (x : Fin (j + 0 + k) ⊕ Fin (j + (i + i) + k)) :
    edge (j + i) ((((Diagram.id j).tensor (Diagram.rainbowCup i)).tensor (Diagram.id k)).1 x) ≠
      edge (j + i) x := by
  obtain ⟨w, rfl⟩ := (tensorEquiv _ _ _ _).surjective x
  change edge _ (tensorPartner (tensorPartner (idPartner j) (rainbowCupPartner i))
    (idPartner k) _) ≠ _
  rw [tensorPartner_apply]
  rcases w with w | z
  · obtain ⟨w, rfl⟩ := (tensorEquiv _ _ _ _).surjective w
    rw [Sum.map_inl, tensorPartner_apply]
    have h := Fin.val_rev (n := i + i)
    rcases w with (z | z) | z | z <;> have := z.isLt <;>
      simp only [Sum.map_inl, Sum.map_inr, idPartner, rainbowCupPartner, Sum.swap_inl,
        Sum.swap_inr, tensorEquiv_inl_inl, tensorEquiv_inl_inr, tensorEquiv_inr_inl,
        tensorEquiv_inr_inr, edge, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd,
        h] <;> grind
  · rcases z with z | z <;>
      simp only [Sum.map_inr, idPartner, Sum.swap_inl, Sum.swap_inr, tensorEquiv_inr_inl,
        tensorEquiv_inr_inr, edge, Sum.elim_inl, Sum.elim_inr, Fin.val_natAdd] <;> grind

/-- No strand of a trivalent vertex turns back to its own edge. -/
private theorem edge_fork (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
    (he : Even (a + b + c)) (x : Fin c ⊕ Fin (a + b)) :
    edge a ((fork ha hb hc he).1 x) ≠ edge a x := by
  obtain ⟨n, hn⟩ := he
  refine edge_cast (by omega) (by omega) _ (fun x => ?_) x
  have := edge_model ((a + b - c) / 2) ((a + c - b) / 2) ((b + c - a) / 2) x
  rwa [show (a + c - b) / 2 + (a + b - c) / 2 = a by omega] at this

/-- The places of the boundary points in the row of a diagram. -/
private theorem exists_boundaryPos {N : ℕ} (h : m + n = N) (D : Diagram m n) (p : Fin N) :
    ∃ x, boundaryPos x = p ∧ boundaryPos (D.1 x) = ((rowMatching D).cast h).partner p := by
  subst h
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have he : ∀ x, (e x : ℕ) = boundaryPos x := by
    rintro (i | j)
    · rfl
    · change m + (Fin.rev j : ℕ) = m + (n - 1 - j)
      rw [Fin.val_rev]
      omega
  exact ⟨e.symm p, by rw [← he, e.apply_symm_apply], (he _).symm⟩

/-- The row of a diagram without turnbacks has no turnbacks. -/
private theorem isClasped_row (D : Diagram c (a + b)) (hD : ∀ x, edge a (D.1 x) ≠ edge a x)
    (h : c + (a + b) = [c, b, a].sum) : ((rowMatching D).cast h).IsClasped [c, b, a] := by
  rintro p ⟨l, hl, h1, h2, h3, h4⟩
  obtain ⟨x, hx, hy⟩ := exists_boundaryPos h D p
  rw [← hx] at h1 h3
  rw [← hy] at h2 h4
  refine hD x ?_
  generalize D.1 x = y at h2 h4
  simp only [List.length_cons, List.length_nil] at hl
  interval_cases l <;> rcases x with x | x <;> rcases y with y | y <;>
    simp only [List.take, List.sum_cons, List.sum_nil, boundaryPos, edge, Sum.elim_inl,
      Sum.elim_inr] at * <;> grind

/-- A crossingless diagram is a trivalent vertex with an admissible triple of colours exactly when
no strand turns back to its own edge. -/
theorem exists_eq_fork_iff (D : Diagram c (a + b)) :
    (∃ (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b) (he : Even (a + b + c)),
      D = fork ha hb hc he) ↔
    (∀ i i', D.1 (inl i) ≠ inl i') ∧
      ∀ t t', D.1 (inr t) = inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a) := by
  trans ∀ x, edge a (D.1 x) ≠ edge a x
  · constructor
    · rintro ⟨ha, hb, hc, he, rfl⟩
      exact edge_fork ha hb hc he
    · intro hD
      have h : c + (a + b) = [c, b, a].sum := by simp [add_comm]
      have hadm := (Spider.CrossinglessMatching.exists_isClasped_iff c b a).1
        ⟨_, isClasped_row D hD h⟩
      have ha : a ≤ b + c := by omega
      have hb : b ≤ a + c := by omega
      have hc : c ≤ a + b := by omega
      have he : Even (a + b + c) := by
        rw [show a + b + c = c + b + a by omega]
        exact hadm.2.2.2
      refine ⟨ha, hb, hc, he, rowMatching.injective ?_⟩
      have h1 := ((Spider.CrossinglessMatching.existsUnique_isClasped_iff c b a).2 hadm).unique
        (isClasped_row D hD h) (isClasped_row _ (edge_fork ha hb hc he) h)
      revert h1
      generalize [c, b, a].sum = N at h
      subst h
      exact id
  · constructor
    · refine fun h => ⟨fun i i' hi => h (inl i) (by rw [hi]; rfl), fun t t' ht hlt =>
        h (inr t) ?_⟩
      rw [ht]
      exact if_congr hlt.symm rfl rfl
    · rintro ⟨h₁, h₂⟩ (i | t) <;> rcases hx : D.1 _ with i' | t'
      · exact absurd hx (h₁ i i')
      all_goals simp only [edge, Sum.elim_inl, Sum.elim_inr]
      · grind
      · grind
      · have := h₂ t t' hx
        grind

/-- In the box of a vertex a set has the tangle of the proofs, `Canon.BHMVPlanar.HasVertexTangle`,
exactly when the colours are admissible and it is a planar tangle of the official diagram of the
vertex, `Published2.TemperleyLieb.fork`. -/
theorem hasVertexTangle_iff {nV : ℕ} (X Y : Fin nV → ℝ) (η : ℝ) (disc : Fin nV → Set (ℝ × ℝ))
    (C : Set (ℝ × ℝ)) (v : Fin nV) (a b c : ℕ) :
    Canon.BHMVPlanar.HasVertexTangle X Y η disc C v a b c ↔
      ∃ (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b) (he : Even (a + b + c)),
        Canon.Skein.IsPlanarTangle (cableRow c (X v))
          (Fin.append (cableRow a (X v - 9 / 8)) (cableRow b (X v + 9 / 8))) (Y v - η) (Y v + η)
          (C ∩ disc v) ((matchingEquiv c (a + b)).symm (fork ha hb hc he)) 0 := by
  constructor
  · rintro ⟨M, hM, h⟩
    obtain ⟨ha, hb, hc, he, h'⟩ := (exists_eq_fork_iff (matchingEquiv c (a + b) M)).2 h
    exact ⟨ha, hb, hc, he, by rwa [← h', Equiv.symm_apply_apply]⟩
  · rintro ⟨ha, hb, hc, he, hM⟩
    exact ⟨_, hM, (exists_eq_fork_iff (fork ha hb hc he)).1 ⟨ha, hb, hc, he, rfl⟩⟩

end Published2.Links.TemperleyLieb

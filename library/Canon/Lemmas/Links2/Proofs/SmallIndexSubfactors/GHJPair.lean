import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.GradedSquare
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.Graph3311

/-!
# The four graphs of the pair `3311`

Both principal graphs of the subfactor of Goodman, de la Harpe and Jones are the graph `3311`. The
proof that they determine the subfactor uses a table of their four graphs,
`SmallIndexSubfactors.ghjGraded`. It is the official 4-partite graph of the pair, whose weights are
the dimensions, whatever the duality of the vertices is.

## Main statements

* `Published2.Links.SmallIndexSubfactors.isFourPartiteGraph_ghjGraded`: the square.
* `Published2.Links.SmallIndexSubfactors.exists_pair_ghj3311`: such pairs exist.
-/

open SmallIndexSubfactors Published2.PointedGraph

namespace Published2.Links.SmallIndexSubfactors

open BiunitarySquare

/-- The depth of a vertex in two copies of the graph `3311`. -/
private def level : Fin 9 ⊕ Fin 9 → ℕ :=
  Sum.elim ![0, 1, 2, 3, 4, 5, 6, 4, 4] ![0, 1, 2, 3, 4, 5, 6, 4, 4]

private theorem isLevel : IsLevel PointedGraph.ghj3311 ![0, 1, 2, 3, 4, 5, 6, 4, 4] :=
  ⟨rfl, by decide, by decide⟩

/-- The edges of two copies of the graph `3311`. -/
private def adj : Fin 9 ⊕ Fin 9 → Fin 9 ⊕ Fin 9 → ℕ
  | .inl v, .inl w | .inr v, .inr w => PointedGraph.ghj3311.adj v w
  | _, _ => 0

/-- The even vertices are fixed and the odd ones of the two copies exchanged. -/
private def dual (x : Fin 9 ⊕ Fin 9) : Fin 9 ⊕ Fin 9 :=
  if level x % 2 = 0 then x else x.swap

/-- The vertices `x` and `y` lie in the same copy at the same depth, and either both or none is the
inner vertex of depth four. -/
private def Similar (x y : Fin 9 ⊕ Fin 9) : Prop :=
  x.isLeft = y.isLeft ∧ level x = level y ∧
    (x = .inl 4 ∨ x = .inr 4 ↔ y = .inl 4 ∨ y = .inr 4)

private instance : DecidableRel Similar := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem adj_of_similar :
    ∀ x x' : Fin 9 ⊕ Fin 9, Similar x x' → ∀ y, adj x y = adj x' y := by
  decide +kernel

section Pair

variable {P : PrincipalGraphPair (Fin 9) (Fin 9)} (h : P.principal = .ghj3311)
  (h' : P.dualPrincipal = .ghj3311)

include h h'

private theorem adj_eq : P.adj = adj := by
  funext x y
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp [PrincipalGraphPair.adj, adj, h, h']

private theorem level_dual (x : Fin 9 ⊕ Fin 9) :
    level (P.dual x) = level x ∧ (P.dual x).isLeft = (dual x).isLeft := by
  have key (y : Fin 9 ⊕ Fin 9) :
      Sum.elim (depth P.principal) (depth P.dualPrincipal) y = (level y : ℕ) := by
    rw [h, h']
    exact y.rec isLevel.depth_eq isLevel.depth_eq
  refine ⟨by simpa only [key, Nat.cast_inj] using P.depth_dual x, ?_⟩
  rcases x with v | w
  · have h1 := P.isLeft_dual_inl v
    rw [h, isLevel.mem_evenVertices] at h1
    exact Bool.eq_iff_iff.2 (h1.trans ((by decide : ∀ v, Even _ ↔ (dual (.inl v)).isLeft) v))
  · have h1 := P.isRight_dual_inr w
    rw [h', isLevel.mem_evenVertices] at h1
    have h2 := h1.trans ((by decide : ∀ w, Even _ ↔ (dual (.inr w)).isRight) w)
    revert h2
    cases P.dual (.inr w) <;> cases dual (.inr w) <;> simp

private theorem dual_eq {x : Fin 9 ⊕ Fin 9} (hx : level x ≠ 4) : P.dual x = dual x :=
  (by decide +kernel : ∀ x y : Fin 9 ⊕ Fin 9, level x ≠ 4 → level y = level x →
    y.isLeft = (dual x).isLeft → y = dual x) _ _ hx (level_dual h h' x).1 (level_dual h h' x).2

/-- In an associative pair the inner vertices of depth four are self-dual. -/
private theorem dual_four (hP : P.IsAssociative) {x : Fin 9 ⊕ Fin 9}
    (hx : x = .inl 4 ∨ x = .inr 4) : P.dual x = x := by
  obtain ⟨y, z, w, hx4, hy, hz, hw, h1, h2, h3, h4⟩ : ∃ y z w : Fin 9 ⊕ Fin 9, level x = 4 ∧
      level y ≠ 4 ∧ level z ≠ 4 ∧ level w ≠ 4 ∧ adj x z ≠ 0 ∧ adj (dual z) (dual y) ≠ 0 ∧
      (∀ z', adj z' y ≠ 0 → z' = w) ∧ ∀ x', level x' = 4 → adj x' (dual w) ≠ 0 → x' = x := by
    rcases hx with rfl | rfl
    exacts [⟨.inr 6, .inl 5, .inr 5, by decide +kernel⟩,
      ⟨.inl 6, .inr 5, .inl 5, by decide +kernel⟩]
  obtain ⟨i⟩ := hP x y
  simp only [adj_eq h h', dual_eq h h' hy] at i
  obtain ⟨z', i, j⟩ := i ⟨z, ⟨0, Nat.pos_of_ne_zero h1⟩,
    ⟨0, Nat.pos_of_ne_zero (by rwa [dual_eq h h' hz])⟩⟩
  obtain rfl := h3 z' j.pos.ne'
  exact h4 _ ((level_dual h h' x).1.trans hx4) (by rw [← dual_eq h h' hw]; exact i.pos.ne')

private theorem similar_dual (hP : P.IsAssociative) (x : Fin 9 ⊕ Fin 9) :
    Similar (P.dual x) (dual x) := by
  have h4 : ∀ x : Fin 9 ⊕ Fin 9, x = .inl 4 ∨ x = .inr 4 → P.dual x = .inl 4 ∨ P.dual x = .inr 4 :=
    fun x hx => by rwa [dual_four h h' hP hx]
  have h5 : ∀ x : Fin 9 ⊕ Fin 9, (x = .inl 4 ∨ x = .inr 4 ↔ dual x = .inl 4 ∨ dual x = .inr 4) ∧
    level (dual x) = level x := by decide +kernel
  exact ⟨(level_dual h h' x).2, (level_dual h h' x).1.trans (h5 x).2.symm,
    ⟨fun hx => (h5 x).1.1 (P.dual_dual x ▸ h4 _ hx), fun hx => h4 _ ((h5 x).1.2 hx)⟩⟩

/-- **The square of the pair `3311`** in the proofs is the official 4-partite graph of every
associative pair whose two graphs are the graph `3311`. -/
theorem isFourPartiteGraph_ghjGraded (hP : P.IsAssociative) :
    IsFourPartiteGraph ghjGraded P P.perronFourGraphs ghjVertex
      ((Equiv.sumComm _ _).trans ghjVertex) := by
  have hd : ∀ x y, P.adj (P.dual x) (P.dual y) = adj (dual x) (dual y) := fun x y => by
    have hc : ∀ x y, adj x y = adj y x := by decide +kernel
    rw [adj_eq h h', adj_of_similar _ _ (similar_dual h h' hP x), hc,
      adj_of_similar _ _ (similar_dual h h' hP y), hc]
  have hs : √ghjD * √ghjD = ghjD := Real.mul_self_sqrt (by linarith [four_lt_ghjD])
  have hD := ghjD_sq
  have hu : ∀ v v', PointedGraph.ghj3311.adj (ghjVertex v) (ghjVertex v') = edges ghjAdj v v' := by
    decide +kernel
  refine isFourPartiteGraph_perron (δ := √ghjD) (δ' := √ghjD) (h ▸ hu)
    (fun w w' => by
      rw [h']
      exact (hu w.swap w'.swap).trans (by rcases w with _ | _ <;> rcases w' with _ | _ <;> rfl))
    (fun x z => (hd _ _).trans ?_)
    (fun y u => (hd _ _).trans ?_) (h ▸ rfl) (h' ▸ rfl)
    (show ∀ v, v ≠ .inl 0 → ∃ v', edges ghjAdj v v' ≠ 0 ∧
      Sum.elim ![0, 2, 4, 4, 4, 6] ![1, 3, 5] v =
        Sum.elim ![0, 2, 4, 4, 4, 6] ![1, 3, 5] v' + 1 by decide)
    (show ∀ w, w ≠ .inr 0 → ∃ w', edges (fun z u => ghjAdj u z) w w' ≠ 0 ∧
      Sum.elim ![1, 3, 5] ![0, 2, 4, 4, 4, 6] w =
        Sum.elim ![1, 3, 5] ![0, 2, 4, 4, 4, 6] w' + 1 by decide)
    (fun x => ?_) (fun y => ?_) (fun z => ?_) (fun u => ?_) rfl rfl
  · revert x z
    decide +kernel
  · revert y u
    decide +kernel
  · fin_cases x <;> simp [Fin.sum_univ_three, ghjAdj] <;> ring
  · fin_cases y <;> simp [Fin.sum_univ_six, ghjAdj] <;>
      first | linear_combination -hs | linear_combination -hD - (ghjD - 2) * hs
  · fin_cases z <;> simp [Fin.sum_univ_six, ghjAdj] <;>
      first | linear_combination -hs | linear_combination -hD - (ghjD - 2) * hs
  · fin_cases u <;> simp [Fin.sum_univ_three, ghjAdj] <;> ring

end Pair

/-- There is an associative pair whose two graphs are the graph `3311`. -/
theorem exists_pair_ghj3311 : ∃ P : PrincipalGraphPair (Fin 9) (Fin 9),
    P.principal = .ghj3311 ∧ P.dualPrincipal = .ghj3311 ∧ P.IsAssociative := by
  obtain ⟨P, h, h', hP⟩ : ∃ P : PrincipalGraphPair (Fin 9) (Fin 9),
      P.principal = .ghj3311 ∧ P.dualPrincipal = .ghj3311 ∧ P.dual = dual := ⟨{
    principal := .ghj3311
    dualPrincipal := .ghj3311
    isConnected_principal := isLevel.isConnected
    isConnected_dualPrincipal := isLevel.isConnected
    depth_ne_principal := fun _ _ => isLevel.depth_ne
    depth_ne_dualPrincipal := fun _ _ => isLevel.depth_ne
    dual := dual
    dual_dual := by decide
    depth_dual := by
      have key (y : Fin 9 ⊕ Fin 9) :
          Sum.elim (depth .ghj3311) (depth .ghj3311) y = (level y : ℕ) :=
        y.rec isLevel.depth_eq isLevel.depth_eq
      simp only [key, Nat.cast_inj]
      decide
    isLeft_dual_inl := fun v => by
      rw [isLevel.mem_evenVertices]
      revert v
      decide
    isRight_dual_inr := fun w => by
      rw [isLevel.mem_evenVertices]
      revert w
      decide }, rfl, rfl, rfl⟩
  refine ⟨P, h, h', fun x y => Fintype.card_eq.1 ?_⟩
  simp only [adj_eq h h', hP, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  revert x y
  decide +kernel

end Published2.Links.SmallIndexSubfactors

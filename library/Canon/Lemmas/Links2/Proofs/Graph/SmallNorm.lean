/-
The graphs of small norm of the proofs and the official Dynkin diagrams.
-/
import Canon.Lemmas.Graph.SmallNorm.Dynkin
import Canon.PrincipalGraph.ADE

/-!
# The graphs of norm at most two and the Dynkin diagrams

The classification of the graphs of norm at most two works with edge counts on natural numbers.
These are the edge counts of the official Dynkin diagrams, up to the names of the vertices.

## Main statements

* `Published2.Links.SmallNorm.finite_iff`: edge counts satisfy `SmallNormGraph.Finite` exactly when
  they are those of an official diagram of type `A`, `D` or `E`, of any Coxeter number.
* `Published2.Links.SmallNorm.forkAdj_eq`: the fork `SmallNormGraph.forkAdj` is the infinite diagram
  of type `D`.
* `Published2.Links.SmallNorm.iso_affineDynkinD`: `SmallNormGraph.forkTwoAdj n` is the extended
  diagram of type `D` with index `n`.
-/

open SmallNormGraph PointedGraph

namespace Published2.Links.SmallNorm

variable {V W X : Type*}

/-- Having the same edge counts up to a bijection of the vertices is, for pointed graphs, the
official isomorphism of the underlying graphs. -/
theorem iso_adj_iff {Γ : PointedGraph V} {Δ : PointedGraph W} :
    Iso Γ.adj Δ.adj ↔ Δ.UnderlyingIsomorphic Γ := Iff.rfl

/-- Having the same edge counts up to a bijection is symmetric. -/
theorem iso_symm {A : V → V → ℕ} {B : W → W → ℕ} (h : Iso A B) : Iso B A := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun a b => by rw [← he, e.apply_symm_apply, e.apply_symm_apply]⟩

/-- Having the same edge counts up to a bijection is transitive. -/
theorem iso_trans {A : V → V → ℕ} {B : W → W → ℕ} {C : X → X → ℕ} (h : Iso A B) (h' : Iso B C) :
    Iso A C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e'.trans e, fun a b => (he _ _).trans (he' a b)⟩

/-- Edge counts that are those of a pointed graph up to a bijection belong to a pointed graph. -/
theorem exists_adj_eq {A : V → V → ℕ} {Δ : PointedGraph W} (h : Iso A Δ.adj) :
    ∃ Γ : PointedGraph V, Γ.adj = A := by
  obtain ⟨e, he⟩ := iso_symm h
  exact ⟨⟨A, fun v w => by rw [← he, ← he, Δ.adj_comm], e.symm Δ.base⟩, rfl⟩

private theorem iso_refl (A : V → V → ℕ) : Iso A A := ⟨Equiv.refl V, fun _ _ => rfl⟩

private theorem onFin_comm {B : ℕ → ℕ → ℕ} (h : ∀ i j, B i j = B j i) (n : ℕ) (v w : Fin n) :
    onFin B n v w = onFin B n w v := h v w

/-- The path on `n` vertices is the official diagram `Aₙ`. -/
theorem iso_dynkinTypeA {n : ℕ} (hn : 1 ≤ n) : Iso (dynkinTypeA n).adj (onFin pathAdj n) :=
  underlyingIsomorphic_dynkinTypeA
    (Γ := ⟨onFin pathAdj n, onFin_comm (fun _ _ => if_congr or_comm rfl rfl) n, ⟨0, hn⟩⟩) hn
    (iso_refl _)

/-- The fork of the proofs is the official infinite diagram of type `D`, with the same names of the
vertices. -/
theorem forkAdj_eq : forkAdj = dynkinDInfty.adj := by
  funext i j
  refine (ofSimpleGraph_adj_eq _ _ (by simp only [forkAdj]; split <;> omega) ?_).symm
  simp only [SimpleGraph.fromRel_adj, forkAdj]
  split <;> omega

/-- The first `n` vertices of the fork span the official diagram `Dₙ`. -/
theorem iso_dynkinTypeD {n : ℕ} (hn : 4 ≤ n) : Iso (dynkinTypeD n).adj (onFin forkAdj n) :=
  underlyingIsomorphic_dynkinTypeD
    (Γ := ⟨onFin forkAdj n, onFin_comm (fun i j => by rw [forkAdj_eq, adj_comm]) n,
      ⟨0, by omega⟩⟩) hn (iso_refl _)

/-- The twigs on six, seven and eight vertices are the official diagrams `E₆`, `E₇` and `E₈`. -/
theorem iso_dynkinTypeE : Iso (dynkinTypeE 6).adj (onFin (twigAdj 2 5) 6) ∧
    Iso (dynkinTypeE 7).adj (onFin (twigAdj 2 6) 7) ∧
    Iso (dynkinTypeE 8).adj (onFin (twigAdj 2 7) 8) :=
  ⟨⟨Equiv.ofBijective (![4, 3, 2, 1, 0, 5] : Fin 6 → Fin (6 - 4 + 2 + 1 + 1)) (by decide),
      by decide⟩,
    ⟨Equiv.ofBijective (![5, 4, 3, 2, 1, 0, 6] : Fin 7 → Fin (7 - 4 + 2 + 1 + 1)) (by decide),
      by decide⟩,
    ⟨Equiv.ofBijective (![6, 5, 4, 3, 2, 1, 0, 7] : Fin 8 → Fin (8 - 4 + 2 + 1 + 1)) (by decide),
      by decide⟩⟩

/-- The edge counts of a pointed graph satisfy `SmallNormGraph.Finite` exactly when the graph is an
official diagram of type `A`, `D` or `E` of some Coxeter number. -/
theorem finite_adj_iff (Γ : PointedGraph V) :
    SmallNormGraph.Finite Γ.adj ↔ ∃ h, Γ.IsADEDiagram h := by
  have key {W W' : Type} {D : W → W → ℕ} {B : W' → W' → ℕ} (hD : Iso D B) :
      Iso Γ.adj B ↔ Iso D Γ.adj :=
    ⟨fun h => iso_trans hD (iso_symm h), fun h => iso_trans (iso_symm h) hD⟩
  obtain ⟨h6, h7, h8⟩ := iso_dynkinTypeE
  constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h)
    · exact ⟨_, .inl ⟨n, hn, rfl, (key (iso_dynkinTypeA hn)).1 h⟩⟩
    · exact ⟨_, .inr (.inl ⟨n, hn, rfl, (key (iso_dynkinTypeD hn)).1 h⟩)⟩
    · exact ⟨_, .inr (.inr (.inl ⟨rfl, (key h6).1 h⟩))⟩
    · exact ⟨_, .inr (.inr (.inr (.inl ⟨rfl, (key h7).1 h⟩)))⟩
    · exact ⟨_, .inr (.inr (.inr (.inr ⟨rfl, (key h8).1 h⟩)))⟩
  · rintro ⟨-, ⟨n, hn, -, h⟩ | ⟨n, hn, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact .inl ⟨n, hn, (key (iso_dynkinTypeA hn)).2 h⟩
    · exact .inr (.inl ⟨n, hn, (key (iso_dynkinTypeD hn)).2 h⟩)
    · exact .inr (.inr (.inl ((key h6).2 h)))
    · exact .inr (.inr (.inr (.inl ((key h7).2 h))))
    · exact .inr (.inr (.inr (.inr ((key h8).2 h))))

/-- **The finite models.** Any edge counts satisfy `SmallNormGraph.Finite` exactly when they are
those of an official diagram of type `A`, `D` or `E`, of some Coxeter number and with some base. -/
theorem finite_iff (A : V → V → ℕ) :
    SmallNormGraph.Finite A ↔ ∃ Γ : PointedGraph V, Γ.adj = A ∧ ∃ h, Γ.IsADEDiagram h := by
  refine ⟨fun h => ?_, fun ⟨Γ, hΓ, h⟩ => hΓ ▸ (finite_adj_iff Γ).2 h⟩
  obtain ⟨Γ, rfl⟩ : ∃ Γ : PointedGraph V, Γ.adj = A := by
    obtain ⟨h6, h7, h8⟩ := iso_dynkinTypeE
    rcases h with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
    · exact exists_adj_eq (iso_trans h (iso_symm (iso_dynkinTypeA hn)))
    · exact exists_adj_eq (iso_trans h (iso_symm (iso_dynkinTypeD hn)))
    · exact exists_adj_eq (iso_trans h (iso_symm h6))
    · exact exists_adj_eq (iso_trans h (iso_symm h7))
    · exact exists_adj_eq (iso_trans h (iso_symm h8))
  exact ⟨Γ, rfl, (finite_adj_iff Γ).1 h⟩

private theorem forkTwoAdj_comm (n i j : ℕ) : forkTwoAdj n i j = forkTwoAdj n j i :=
  ite_congr (propext and_comm) (fun _ => by rw [forkAdj_eq, adj_comm])
    fun _ => if_congr or_comm rfl rfl

/-- **The path forked at both ends.** For every `n` the edge counts `SmallNormGraph.forkTwoAdj n` on
the numbers up to `n` are those of the official extended diagram of type `D` with index `n`. -/
theorem iso_affineDynkinD (n : ℕ) : Iso (affineDynkinD n).adj (onFin (forkTwoAdj n) (n + 1)) := by
  obtain hn | hn := Nat.lt_or_ge n 4
  · interval_cases n
    · exact ⟨Equiv.refl _, by decide⟩
    · exact ⟨Equiv.refl _, by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide⟩
    · exact ⟨Equiv.swap 0 2, by decide⟩
  · exact underlyingIsomorphic_affineDynkinD (Γ := ⟨onFin (forkTwoAdj n) (n + 1),
      onFin_comm (forkTwoAdj_comm n) _, 0⟩) hn (iso_refl _)

/-- No edge of the path forked at both ends meets a number above `n`. -/
theorem forkTwoAdj_eq_zero {n i j : ℕ} (h : n < i ∨ n < j) : forkTwoAdj n i j = 0 := by
  rw [forkTwoAdj, if_neg (by omega), if_neg (by omega)]

end Published2.Links.SmallNorm

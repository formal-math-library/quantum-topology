/-
Lemmas only: the groups of all bidegrees of the torus diagram of a knot are signed grid homology.
-/
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.TorusSquare
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.TildeLevels
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.BidegreeGroups
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.CopiedGroups
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.TorusDegrees

/-!
# The bidegrees of the torus diagram

On the torus diagram of a grid of a knot the degree and the level of a generator are its Maslov and
its Alexander grading, up to a constant.  So each group of the signed count of discs is one of the
complex of the decorations, that is, signed grid homology with copies.  If the diagram has the
groups of a family with as many copies, the copies cancel.

## Main results

* `FurtherNotions.SignedKnotFloer.exists_gridGenerators_eq_add`: the gradings.
* `FurtherNotions.SignedKnotFloer.exists_addEquiv_gridHomology_of_torusDiagram`: the family is signed
  grid homology, up to one shift of both gradings.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open _root_.Grid (Diagram SignAssignment)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- Copies of the groups of equal pairs. -/
def copiesCongr (M : ℤ × ℤ → Type) [∀ b, AddCommGroup (M b)] {f g : ℤ → ℤ × ℤ} {n : ℕ} {j k : ℤ}
    (h : ∀ t, f (j - t) = g (k - t)) :
    copiedGroup (fun t => M (f t)) n j ≃+ copiedGroup (fun t => M (g t)) n k :=
  AddEquiv.piCongrRight fun s : Finset (Fin n) => AddEquiv.cast (M := M) (h s.card)

/-- **Copies along the diagonals cancel.** -/
theorem nonempty_addEquiv_of_copiedGroup_diagonal {M N : ℤ × ℤ → Type} [∀ b, AddCommGroup (M b)]
    [∀ b, AddCommGroup (N b)] (hfg : ∀ b, AddGroup.FG (M b)) {a : ℤ}
    (hlow : ∀ b : ℤ × ℤ, b.2 < a → Subsingleton (M b)) {n : ℕ}
    (h : ∀ b, Nonempty (copiedGroup (fun k => M (b + (k, k))) n 0 ≃+
      copiedGroup (fun k => N (b + (k, k))) n 0)) (b : ℤ × ℤ) : Nonempty (M b ≃+ N b) := by
  have hcast : ∀ k t : ℤ, b + (k, k) + (0 - t, 0 - t) = b + (k - t, k - t) := fun k t => by
    ext <;> simp <;> ring
  obtain ⟨e⟩ := nonempty_addEquiv_of_copiedGroup (M := fun k => M (b + (k, k)))
    (N := fun k => N (b + (k, k))) (fun k => hfg _) (a := a - b.2)
    (fun k hk => hlow _ (by simp only [Prod.snd_add]; omega)) (n := n) (fun k =>
      ⟨(copiesCongr M fun t => (hcast k t).symm).trans
        ((h (b + (k, k))).some.trans (copiesCongr N (hcast k)))⟩) 0
  exact ⟨(AddEquiv.cast (M := M) (add_zero b).symm).trans
    (e.trans (AddEquiv.cast (M := N) (add_zero b)))⟩

variable {m : ℕ} {G : Diagram (m + 1)}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The generators of the torus diagram of a knot are joined by classes. -/
theorem classesJoin_torusDiagram (hG : G.Presents K) :
    ClassesJoin (Grid.torusDiagram G (Nat.succ_ne_zero m)) (Grid.blackPoints G) := by
  have htt : G.transpose.transpose = G := by
    cases G
    simp [_root_.Grid.Diagram.transpose]
  have hj := classesJoin_of_isKnotDiagramOf K.reverse
    (Grid.isKnotDiagramOf_torusDiagram (Nat.succ_ne_zero m)
      (GridConcordance.presents_transpose hG))
  erw [Grid.finite_range_squareCentre_toFinset] at hj
  rwa [htt] at hj

/-- **The gradings of the torus diagram** of a knot: degrees and levels are the Maslov and the
Alexander gradings, up to a constant. -/
theorem exists_gridGenerators_eq_add (hG : G.Presents K)
    {N : (Grid.torusDiagram G (Nat.succ_ne_zero m)).Generator → ℤ × ℤ}
    (hN : IsBigrading (Grid.torusDiagram G (Nat.succ_ne_zero m)) (Grid.blackPoints G) N) :
    ∃ c : ℤ × ℤ, ∀ x, N (Grid.gridGenerators (m + 1) x) = (G.maslov x, G.totalAlexander x) + c := by
  have hj := classesJoin_torusDiagram hG
  obtain ⟨c, hc⟩ := exists_totalAlexander_add_eq G (Nat.succ_ne_zero m) hj hN.level
  refine ⟨((N (Grid.gridGenerators (m + 1) 1)).1 - G.maslov 1, c), fun x => Prod.ext ?_ (hc x)⟩
  obtain ⟨d, φ, μ, n, hμ, hn, hd⟩ := hj.exists_hasDegreeDifference
    (Grid.gridGenerators (m + 1) x) (Grid.gridGenerators (m + 1) 1)
  have h₁ := hN.degree _ _ d ⟨φ, μ, n, hμ, hn, hd⟩
  have h₂ := maslov_gridGenerators_sub_eq G (Nat.succ_ne_zero m) _ _ φ μ n hμ hn
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h₂
  simp only [Prod.fst_add]
  omega

/-- The signed hat grid homology of the pair of a Maslov and an Alexander grading. -/
abbrev gridGroup {n : ℕ} (G : Diagram n) (S : SignAssignment n) (i : Fin n) (b : ℤ × ℤ) : Type :=
  G.gridHomology ℤ S.sign {i} b.1 fun _ => (b.2 : ℚ)

/-- **The groups of the torus diagram** of a knot are signed grid homology with copies, up to a
constant. -/
theorem exists_bidegreeGroup_torusDiagram_addEquiv (hG : G.Presents K) (S : SignAssignment (m + 1))
    (i : Fin (m + 1)) :
    ∃ A : AnalyticData (Grid.torusDiagram G (Nat.succ_ne_zero m)), ∀ {P},
      A.HoldsForGenericPath P → ∃ J, P J ∧
        ∀ (o : CoherentOrientation {J | A.IsPath J}
            (torus (range ∘ (Grid.torusDiagram G (Nat.succ_ne_zero m)).lower))
            (torus (range ∘ (Grid.torusDiagram G (Nat.succ_ne_zero m)).upper)))
          (N : (Grid.torusDiagram G (Nat.succ_ne_zero m)).Generator → ℤ × ℤ),
          IsBigrading (Grid.torusDiagram G (Nat.succ_ne_zero m)) (Grid.blackPoints G) N →
            ∃ c : ℤ × ℤ, ∀ b, Nonempty (bidegreeGroup
                (Grid.torusDiagram G (Nat.succ_ne_zero m)) (Grid.blackPoints G) o J N (b + c) ≃+
              copiedGroup (fun k => gridGroup G S i (b + (k + m, k + m))) m 0) := by
  have := G.subsingleton_component_of_forall_comp_eq hG.comp_eq
  obtain ⟨A, hA⟩ := exists_torusDiagram_linearEquiv_markCells G (Nat.succ_ne_zero m) S
  refine ⟨A, fun {P} hP => ?_⟩
  obtain ⟨J, hPJ, hJ⟩ := hA hP
  refine ⟨J, hPJ, fun o N hN => ?_⟩
  obtain ⟨c, hc⟩ := exists_gridGenerators_eq_add hG hN
  refine ⟨c, fun ⟨d, s⟩ => ?_⟩
  have himg : ∀ e : ℤ, Grid.gridGenerators (m + 1) ''
      G.degreePart {x | G.alexander x = fun _ => (s : ℚ)} e = {x | N x = (e, s) + c} := fun e => by
    ext p
    obtain ⟨x, rfl⟩ := (Grid.gridGenerators (m + 1)).surjective p
    rw [(Grid.gridGenerators (m + 1)).injective.mem_set_image]
    show G.alexander x = (fun _ => (s : ℚ)) ∧ G.maslov x = e ↔
      N (Grid.gridGenerators (m + 1) x) = (e, s) + c
    rw [hc, add_left_inj, Prod.mk.injEq, and_comm, funext_iff]
    refine and_congr_right fun _ => ?_
    simp only [G.alexander_eq_totalAlexander hG.comp_eq, Int.cast_inj]
    exact ⟨fun h => h (G.comp 0), fun h _ => h⟩
  obtain ⟨e₁⟩ := hJ o (G.degreePart {x | G.alexander x = fun _ => (s : ℚ)} d)
    (G.degreePart {x | G.alexander x = fun _ => (s : ℚ)} (d + 1))
  erw [himg, himg] at e₁
  rw [show ((d + 1, s) : ℤ × ℤ) + c = (d, s) + c + (1, 0) by ext <;> simp; ring] at e₁
  obtain ⟨e₂⟩ := G.nonempty_avoidingHomology_markCells_equiv (S.isSignFunction ℤ) d
    fun _ => (s : ℚ)
  obtain ⟨e₃⟩ := nonempty_gridHomology_univ_equiv_pi_singleton G hG.comp_eq S i d s
  obtain ⟨e₄⟩ := nonempty_pi_compl_addEquiv (M := fun k => gridGroup G S i ((d, s) + (k, k))) i 0
  have e₅ := AddEquiv.piCongrRight
    fun T : {T : Finset (Fin (m + 1)) // T ⊆ ({i} : Finset (Fin (m + 1)))ᶜ} =>
      AddEquiv.cast (M := fun k => gridGroup G S i ((d, s) + (k, k))) (zero_add (T.1.card : ℤ)).symm
  have e₆ := (e₂.trans e₃).toAddEquiv.trans (e₅.trans e₄)
  exact ⟨e₁.symm.toAddEquiv.trans e₆⟩

/-- **The family is signed grid homology.**  If the torus diagram of a grid of a knot has the
groups of `M` with one copy for each column but one, then `M` is the signed hat grid homology, up
to one shift of both gradings.

Route: the diagram has as many copies of grid homology, and copies cancel. -/
theorem exists_addEquiv_gridHomology_of_torusDiagram (hG : G.Presents K)
    {M : ℤ × ℤ → Type} [∀ b, AddCommGroup (M b)] (hfg : ∀ b, AddGroup.FG (M b)) {a : ℤ}
    (hlow : ∀ b : ℤ × ℤ, b.2 < a → Subsingleton (M b))
    (h : HasBidegreeGroups M ⟨Grid.torusDiagram G (Nat.succ_ne_zero m), Grid.blackPoints G⟩ m)
    (S : SignAssignment (m + 1)) (i : Fin (m + 1)) :
    ∃ c, ∀ b, Nonempty (M (b + c) ≃+ gridGroup G S i b) := by
  obtain ⟨A, hA⟩ := exists_bidegreeGroup_torusDiagram_addEquiv hG S i
  obtain ⟨J, ⟨o, N, hN, hgroup⟩, hJ⟩ := hA (h.2 A)
  obtain ⟨c, hc⟩ := hJ o N hN
  have key : ∀ b, Nonempty (copiedGroup (fun k => M (b + (k, k) + c)) m 0 ≃+
      copiedGroup (fun k => gridGroup G S i (b + (k, k) + ((m : ℤ), (m : ℤ)))) m 0) := fun b =>
    ⟨(copiesCongr M fun t => add_right_comm _ _ _).trans ((hgroup (b + c)).some.symm.trans
      ((hc b).some.trans (copiesCongr (gridGroup G S i) fun t => by ext <;> simp <;> ring)))⟩
  refine ⟨c - ((m : ℤ), (m : ℤ)), fun b => ?_⟩
  obtain ⟨e⟩ := nonempty_addEquiv_of_copiedGroup_diagonal (M := fun b => M (b + c))
    (N := fun b => gridGroup G S i (b + ((m : ℤ), (m : ℤ)))) (fun b => hfg (b + c)) (a := a - c.2)
    (fun b hb => hlow _ (by simp only [Prod.snd_add]; omega)) key (b - ((m : ℤ), (m : ℤ)))
  exact ⟨(AddEquiv.cast (M := M) (by rw [sub_add_eq_add_sub, add_sub_assoc])).trans
    (e.trans (AddEquiv.cast (M := gridGroup G S i) (sub_add_cancel b _)))⟩

end FurtherNotions.SignedKnotFloer

end

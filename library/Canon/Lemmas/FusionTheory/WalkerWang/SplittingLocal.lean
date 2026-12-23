import Canon.Lemmas.FusionTheory.WalkerWang.LocalIdentities
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingFusing
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingVisit

/-!
# The identities of the visits at a splitting vertex

At a vertex with root `r` whose edge comes in, the matrix of a visit is the matrix of the walk
along its chords, and the sense of the loop on an edge is read off from the leg. So the identities
of walks become identities of visits.

## Main results

* `FusionTheory.exists_visit_visitMatrix_eq`: the matrix of a visit is that of a walk between
  the middles of two legs.
* `FusionTheory.entryAlong_eq_decide_root`, `FusionTheory.exitAlong_eq_decide_root`: the sense of
  the loop at a leg.
* `FusionTheory.sum_visitMatrix_mul_eq_fused`: two strings on one visit fuse, from the
  identity of the pairs of its walk.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB

universe u

namespace FusionTheory

open SplittingVertex

/-- The position of a point on the middle of a leg. -/
theorem SplittingVertex.Stop.pos_mid (l : Leg) (i : ℕ) :
    (⟨l, false, i⟩ : Stop).pos = (l, true) := by
  cases l <;> rfl

/-- The walk of a visit between the middles of two legs. -/
def SplittingVertex.Visit.midWalk {a z : Leg} {i i' : ℕ}
    (v : Visit ⟨a, false, i⟩ ⟨z, false, i'⟩) : Walk (a, true) (z, true) :=
  Stop.pos_mid a i ▸ Stop.pos_mid z i' ▸ v.walk

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The matrix of the walk of a visit between the middles of two legs. -/
theorem SplittingVertex.Visit.matrix_midWalk (B : T.Braiding) (s : M) {a z : Leg} {i i' : ℕ}
    (v : Visit ⟨a, false, i⟩ ⟨z, false, i'⟩) :
    v.midWalk.matrix B s = v.walk.matrix B s := by
  cases a <;> cases z <;> rfl

variable {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
  {L : Γ.PlaquetteSystem P} {B : T.Braiding} {r : D}

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
  (hxv : Γ.vert x.1 = Γ.vert r)
include hΓ hr hin hx hx0 hxv

omit [DecidableEq V] [DecidableEq E] in
/-- A visit at a splitting vertex is chords from the middle of a leg to the middle of a leg, and
its matrix is that of their walk. -/
theorem exists_visit_visitMatrix_eq :
    ∃ v : Visit ⟨legOf Γ r x.1, false, x.2.2.2⟩
        ⟨legOf Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2⟩,
      v.chords.map (fun c => (c.over, c.src, c.tgt)) = (L.visitPoints x).map
          (fun z => (z.2.2.1, stopOf Γ r z, stopOf Γ r (L.chord z))) ∧
        ∀ s, T.visitMatrix B Γ b L s x = v.midWalk.matrix B s := by
  obtain ⟨v, hv⟩ := exists_visit hΓ L hx hx0 hxv
  have hK := fun s => visitMatrix_eq_matrix (T := T) (s := s) hΓ hr hin B L hx hx0 hxv hv
  have ea : stopOf Γ r x = ⟨legOf Γ r x.1, false, x.2.2.2⟩ := by simp [stopOf, hx0]
  have ez : stopOf Γ r (L.exitPoint x) =
      ⟨legOf Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2⟩ := by
    simp [stopOf, L.exitPoint_side hx0]
  generalize stopOf Γ r x = sa, stopOf Γ r (L.exitPoint x) = sz at v hv hK ea ez
  subst ea ez
  exact ⟨v, hv, fun s => (hK s).trans (v.matrix_midWalk B s).symm⟩

omit [DecidableEq V] [DecidableEq E] hr hin in
/-- A visit joins two different legs. -/
theorem legOf_exitPoint_ne : legOf Γ r (L.exitPoint x).1 ≠ legOf Γ r x.1 := fun h =>
  L.dart_ne_exitPoint_dart hx hx hx0 hx0
    (legOf_inj hΓ hxv ((L.vert_exitPoint hx0).trans hxv) h.symm)

omit [DecidableEq V] [DecidableEq E] hx hx0 in
/-- A loop comes in along the branching at the root only. -/
theorem entryAlong_eq_decide_root :
    entryAlong Γ b L x = decide (legOf Γ r x.1 = .root) := by
  have h := dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r x.1)
  rw [dartOf_legOf hΓ hxv] at h
  rw [entryAlong, decide_eq_decide.2 h, ← decide_not, decide_eq_decide, ne_eq, not_not]

omit [DecidableEq V] [DecidableEq E] hx in
/-- A loop goes out along the branching at the two legs. -/
theorem exitAlong_eq_decide_root :
    exitAlong Γ b L x = decide (legOf Γ r (L.exitPoint x).1 ≠ .root) := by
  have h := dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r (L.exitPoint x).1)
  rw [dartOf_legOf hΓ ((L.vert_exitPoint hx0).trans hxv)] at h
  exact decide_eq_decide.2 h

omit hΓ hr hin hx hx0 hxv in
/-- Where the loop comes in, the new label is outside a junction and the old one inside. -/
theorem junction_entry_eq (l : Leg) (j : Σ a b c, T.V a b c) :
    junctionNew (decide (l = .root)) j = outerOf l j ∧
      junctionOld (decide (l = .root)) j = innerOf l j := by
  cases l <;> exact ⟨rfl, rfl⟩

omit hΓ hr hin hx hx0 hxv in
/-- Where the loop goes out, the new label is inside a junction and the old one outside. -/
theorem junction_exit_eq (l : Leg) (j : Σ a b c, T.V a b c) :
    junctionNew (decide (l ≠ .root)) j = innerOf l j ∧
      junctionOld (decide (l ≠ .root)) j = outerOf l j := by
  cases l <;> exact ⟨rfl, rfl⟩

omit [DecidableEq V] [DecidableEq E] in
/-- **Two strings on one visit at a splitting vertex fuse** when the pairs of ends on its walk
do. -/
theorem sum_visitMatrix_mul_eq_fused {A : T.BondGauge}
    {w : M → Bool → Bool → (Σ a b c, T.V a b c) → ℝ} (hA : IsBondGauge A w) {s t : M}
    (v : Walk (legOf Γ r x.1, true) (legOf Γ r (L.exitPoint x).1, true))
    (hv : ∀ s, T.visitMatrix B Γ b L s x = v.matrix B s)
    (H : ∀ (F₀ : Frame M) (D₁ : Double T s t (legOf Γ r x.1) (legOf Γ r x.1) F₀)
      (D₂ : Double T t s (legOf Γ r (L.exitPoint x).1) (legOf Γ r (L.exitPoint x).1) F₀),
      pairMatrix B (legOf_exitPoint_ne hΓ hx hx0 hxv) v v D₁ D₂ =
        ∑ l : Fused T t s (legOf Γ r x.1) F₀, ∑ x',
          (if l.2.2.state = D₁.2.2.state then
            A s t (decide (legOf Γ r x.1 = .root)) x.2.2.1 (D₁.2.1.toSigma, D₁.2.2.junction)
              (⟨l.1, l.2.1⟩, l.2.2.junction) else 0) *
          v.coeff B l.1 (F₀ .root) (F₀ .fst) (F₀ .snd) l.2.2 x' *
          star (if x'.state = D₂.2.2.state then
            A s t (decide (legOf Γ r (L.exitPoint x).1 ≠ .root)) (L.exitPoint x).2.2.1
              (D₂.2.2.junction, D₂.2.1.toSigma) (⟨l.1, l.2.1⟩, x'.junction) else 0))
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x (y', k') (y, k) =
      ∑ i : Σ u, T.V t s u, ∑ l', ∑ l,
        star (A s t (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (j', k') (i, l')) *
          A s t (entryAlong Γ b L x) x.2.2.1 (j, k) (i, l) *
          T.visitMatrix B Γ b L i.1 x (y'', l') (y, l) := by
  simp only [hv, entryAlong_eq_decide_root hΓ hr hin hxv,
    exitAlong_eq_decide_root hΓ hr hin hx0 hxv]
  refine sum_matrix_mul_matrix_eq_fused B (legOf_exitPoint_ne hΓ hx hx0 hxv) v _ _
    (fun jk il hne => ?_) (fun jk il hne => ?_) H y'' y j' j k' k
  · obtain ⟨h1, h2, -, h4, h5, h6⟩ := hA.labels hne
    simp only [(junction_entry_eq _ _).1, (junction_entry_eq _ _).2] at h4 h5 h6
    exact ⟨h1, h2, h4, h5, h6⟩
  · obtain ⟨h1, h2, -, h4, h5, h6⟩ := hA.labels hne
    simp only [(junction_exit_eq _ _).1, (junction_exit_eq _ _).2] at h4 h5 h6
    exact ⟨h1, h2, h4.symm, h6, h5⟩

end FusionTheory

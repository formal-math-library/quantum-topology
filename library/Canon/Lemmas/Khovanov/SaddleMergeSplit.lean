/-
A code both of whose smoothings at one crossing are checkerboard coloured merges or splits.
-/
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# Checkerboard colourings and the crossing of a saddle

A checkerboard colouring of a code is a two-colouring of its darts that is constant around every
face and differs at the two ends of every arc.  Planar codes have one
(`Diagram.PD.IsPlanar.exists_checkerboard`), and a code that has one merges or splits along every
edge of its cube of resolutions (`KhovanovB.isMergeSplit_of_checkerboard`).

A code `Q` with a crossing `c` has a checkerboard colouring as soon as its two smoothings at `c`
have one and carry directions that agree on all darts
(`Diagram.PD.exists_checkerboard_of_resolve`).  This is how the code of a saddle between two plane
diagrams is seen to merge or split, without placing its crossing in the plane.
-/

namespace KhovanovB

open Diagram CubeCommutes

/-- Every edge of the cube of resolutions of a code with a checkerboard colouring merges two
circles or splits one. -/
theorem isMergeSplit_of_checkerboard {D : PD} {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) : IsMergeSplit D := by
  intro s c hs
  rcases PD.circleOf_merge_or_split_of_checkerboard h1 h2 s c hs with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · exact Or.inl ⟨k1, k2, k3⟩
  · exact Or.inr ⟨k2, k1, k3⟩

end KhovanovB

namespace Diagram

namespace PD

namespace SaddleCheckerboard

variable (Q : PD) (c : Q.Crossing)

/-- A smoothing joins darts whose labels have different parities. -/
theorem smooth_parity (s : Q.State) (d : Q.Dart) :
    decide ((Q.smooth s d).2 = 1 ∨ (Q.smooth s d).2 = 3) = !decide (d.2 = 1 ∨ d.2 = 3) := by
  have h1 : ∀ k : ZMod 4, decide (k + 1 = 1 ∨ k + 1 = 3) = !decide (k = 1 ∨ k = 3) := by decide
  have h2 : ∀ k : ZMod 4, decide (k - 1 = 1 ∨ k - 1 = 3) = !decide (k = 1 ∨ k = 3) := by decide
  unfold smooth
  split
  · exact h1 d.2
  · exact h2 d.2

/-- If no arc joins two opposite darts at the crossing `c`, an arc between two darts at `c`
joins darts whose labels have different parities. -/
theorem edge_parity (he0 : Q.edge (c, 0) ≠ (c, 2)) (he1 : Q.edge (c, 1) ≠ (c, 3)) {k j : ZMod 4}
    (h : Q.edge (c, k) = (c, j)) : decide (j = 1 ∨ j = 3) = !decide (k = 1 ∨ k = 3) := by
  have key : ∀ k j : ZMod 4, j ≠ k → ¬ (k = 0 ∧ j = 2) → ¬ (k = 2 ∧ j = 0) → ¬ (k = 1 ∧ j = 3) →
      ¬ (k = 3 ∧ j = 1) → decide (j = 1 ∨ j = 3) = !decide (k = 1 ∨ k = 3) := by decide
  have h' : Q.edge (c, j) = (c, k) := by rw [← h, Q.edge_edge]
  refine key k j (fun hjk => Q.edge_ne (c, k) (by rw [h, hjk])) ?_ ?_ ?_ ?_
  · rintro ⟨rfl, rfl⟩
    exact he0 h
  · rintro ⟨rfl, rfl⟩
    exact he0 h'
  · rintro ⟨rfl, rfl⟩
    exact he1 h
  · rintro ⟨rfl, rfl⟩
    exact he1 h'

/-- The arc of a smoothing of `c` that starts at the far end of an arc of the code ending at
`c`: it ends at the far end of another arc of the code ending at `c`, at a dart whose label has
the other parity. -/
theorem exists_resolveEdge_edge (he0 : Q.edge (c, 0) ≠ (c, 2)) (he1 : Q.edge (c, 1) ≠ (c, 3))
    (b : Bool) {k : ZMod 4} (hk : (Q.edge (c, k)).1 ≠ c) :
    ∃ k' : ZMod 4, (Q.edge (c, k')).1 ≠ c ∧
      decide (k' = 1 ∨ k' = 3) = !decide (k = 1 ∨ k = 3) ∧
      Q.resolveEdge c b (Q.edge (c, k)) = Q.edge (c, k') := by
  have hne := Q.resolveEdge_fst_ne c b _ hk
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, Q.smooth (fun _ => b) (c, k) = (c, k₁) :=
    ⟨(Q.smooth (fun _ => b) (c, k)).2, Prod.ext (Q.smooth_fst _ _) rfl⟩
  have hp₁ : decide (k₁ = 1 ∨ k₁ = 3) = !decide (k = 1 ∨ k = 3) := by
    have := smooth_parity Q (fun _ => b) (c, k)
    rwa [hk₁] at this
  have hval : Q.resolveEdge c b (Q.edge (c, k)) =
      if (Q.edge (c, k₁)).1 ≠ c then Q.edge (c, k₁)
      else Q.edge (Q.smooth (fun _ => b) (Q.edge (c, k₁))) := by
    unfold resolveEdge
    rw [if_neg hk, Q.edge_edge, if_neg (by simp), hk₁]
  by_cases h3 : (Q.edge (c, k₁)).1 ≠ c
  · exact ⟨k₁, h3, hp₁, by rw [hval, if_pos h3]⟩
  · rw [if_neg h3] at hval
    obtain ⟨k₂, hk₂⟩ : ∃ k₂, Q.edge (c, k₁) = (c, k₂) :=
      ⟨(Q.edge (c, k₁)).2, Prod.ext (not_not.1 h3) rfl⟩
    have hp₂ := edge_parity Q c he0 he1 hk₂
    obtain ⟨k₃, hk₃⟩ : ∃ k₃, Q.smooth (fun _ => b) (c, k₂) = (c, k₃) :=
      ⟨(Q.smooth (fun _ => b) (c, k₂)).2, Prod.ext (Q.smooth_fst _ _) rfl⟩
    have hp₃ : decide (k₃ = 1 ∨ k₃ = 3) = !decide (k₂ = 1 ∨ k₂ = 3) := by
      have := smooth_parity Q (fun _ => b) (c, k₂)
      rwa [hk₃] at this
    rw [hk₂, hk₃] at hval
    refine ⟨k₃, ?_, by rw [hp₃, hp₂, hp₁, Bool.not_not], hval⟩
    rw [← hval]
    exact hne

/-- The arc of a smoothing of `c` that starts at the far end of an arc of the code ending at
`c`, when the partner of that end in the smoothing is joined to a dart away from `c`. -/
theorem resolveEdge_edge (b : Bool) {k : ZMod 4} (hk : (Q.edge (c, k)).1 ≠ c)
    (hk' : (Q.edge (Q.smooth (fun _ => b) (c, k))).1 ≠ c) :
    Q.resolveEdge c b (Q.edge (c, k)) = Q.edge (Q.smooth (fun _ => b) (c, k)) := by
  unfold resolveEdge
  rw [if_neg hk, Q.edge_edge, if_neg (by simp), if_pos hk']

/-- Between two darts away from `c` the arcs of a smoothing of `c` are the arcs of the code. -/
theorem resolveEdge_of_ne (b : Bool) {d : Q.Dart} (hd : d.1 ≠ c) (hd' : (Q.edge d).1 ≠ c) :
    Q.resolveEdge c b d = Q.edge d := by
  unfold resolveEdge
  rw [if_neg hd, if_pos hd']

/-- A function on the darts of a smoothing of `c` is the restriction of a function on the darts
of the code. -/
theorem exists_pull (b : Bool) (φ : (Q.resolve c b).Dart → Bool) :
    ∃ ψ : Q.Dart → Bool, ∀ x, ψ (Q.resolveDart c b x) = φ x := by
  refine ⟨fun d => if h : d.1 = c then false else φ (unskip c d.1 h, d.2), fun x => ?_⟩
  have h : (Q.resolveDart c b x).1 ≠ c := Q.resolveDart_fst_ne c b x
  exact (dif_neg h).trans (congrArg φ (Prod.ext (unskip_skip c x.1) rfl))

/-- A function that changes along the arcs of a smoothing of `c`, seen on the darts of the code
away from `c`. -/
theorem pull_resolveEdge (b : Bool) {φ : (Q.resolve c b).Dart → Bool} {ψ : Q.Dart → Bool}
    (hψ : ∀ x, ψ (Q.resolveDart c b x) = φ x)
    (h : ∀ x, φ ((Q.resolve c b).edge x) = !φ x) {d : Q.Dart} (hd : d.1 ≠ c) :
    ψ (Q.resolveEdge c b d) = !ψ d := by
  obtain ⟨x, rfl⟩ := Q.exists_resolveDart_eq c b hd
  rw [← Q.resolveDart_edge c b x, hψ, hψ, h]

/-- A function that changes under a quarter turn at the crossings of a smoothing of `c`, seen on
the darts of the code away from `c`. -/
theorem pull_rot (b : Bool) {φ : (Q.resolve c b).Dart → Bool} {ψ : Q.Dart → Bool}
    (hψ : ∀ x, ψ (Q.resolveDart c b x) = φ x)
    (h : ∀ x, φ ((Q.resolve c b).rot x) = !φ x) {d : Q.Dart} (hd : d.1 ≠ c) :
    ψ (Q.rot d) = !ψ d := by
  obtain ⟨x, rfl⟩ := Q.exists_resolveDart_eq c b hd
  have h1 : Q.rot (Q.resolveDart c b x) = Q.resolveDart c b ((Q.resolve c b).rot x) := rfl
  rw [h1, hψ, hψ, h]

/-- A function that changes across the crossings of a smoothing of `c`, seen on the darts of the
code away from `c`. -/
theorem pull_opp (b : Bool) {φ : (Q.resolve c b).Dart → Bool} {ψ : Q.Dart → Bool}
    (hψ : ∀ x, ψ (Q.resolveDart c b x) = φ x)
    (h : ∀ x, φ ((Q.resolve c b).opp x) = !φ x) {d : Q.Dart} (hd : d.1 ≠ c) :
    ψ (Q.opp d) = !ψ d := by
  obtain ⟨x, rfl⟩ := Q.exists_resolveDart_eq c b hd
  have h1 : Q.opp (Q.resolveDart c b x) = Q.resolveDart c b ((Q.resolve c b).opp x) := rfl
  rw [h1, hψ, hψ, h]

/-- A two-colouring of the darts away from `c` that changes under a quarter turn and along the
arcs of the code between darts away from `c` extends to a checkerboard colouring of the code as
soon as its values at the far ends of the arcs ending at `c` alternate around `c`. -/
theorem exists_checkerboard_of_extend (he0 : Q.edge (c, 0) ≠ (c, 2))
    (he1 : Q.edge (c, 1) ≠ (c, 3)) {ψ : Q.Dart → Bool}
    (hrot : ∀ d : Q.Dart, d.1 ≠ c → ψ (Q.rot d) = !ψ d)
    (hedge : ∀ d : Q.Dart, d.1 ≠ c → (Q.edge d).1 ≠ c → ψ (Q.edge d) = !ψ d) (v : Bool)
    (hv : ∀ k : ZMod 4, (Q.edge (c, k)).1 ≠ c →
      ψ (Q.edge (c, k)) = !(v ^^ decide (k = 1 ∨ k = 3))) :
    ∃ χ : Q.Dart → Bool, (∀ d, χ (Q.rot (Q.edge d)) = χ d) ∧ ∀ d, χ (Q.edge d) = !χ d := by
  obtain ⟨χ, hχ⟩ : ∃ χ : Q.Dart → Bool,
      ∀ d, χ d = if d.1 = c then v ^^ decide (d.2 = 1 ∨ d.2 = 3) else ψ d := ⟨_, fun _ => rfl⟩
  have hχrot : ∀ d, χ (Q.rot d) = !χ d := by
    intro d
    have h1 : ∀ (v : Bool) (k : ZMod 4),
        (v ^^ decide (k + 1 = 1 ∨ k + 1 = 3)) = !(v ^^ decide (k = 1 ∨ k = 3)) := by decide
    rw [hχ, hχ]
    by_cases hd : d.1 = c
    · rw [if_pos hd, if_pos (show (Q.rot d).1 = c from hd)]
      exact h1 v d.2
    · rw [if_neg hd, if_neg (show ¬ (Q.rot d).1 = c from hd)]
      exact hrot d hd
  have hχedge : ∀ d, χ (Q.edge d) = !χ d := by
    intro d
    rw [hχ, hχ]
    by_cases hd : d.1 = c
    · obtain ⟨c', k⟩ := d
      obtain rfl : c' = c := hd
      rw [if_pos rfl]
      by_cases he : (Q.edge (c', k)).1 = c'
      · have hp := edge_parity Q c' he0 he1
          (show Q.edge (c', k) = (c', (Q.edge (c', k)).2) from Prod.ext he rfl)
        rw [if_pos he, hp]
        cases v <;> cases decide (k = 1 ∨ k = 3) <;> rfl
      · rw [if_neg he]
        exact hv k he
    · rw [if_neg hd]
      by_cases he : (Q.edge d).1 = c
      · have hk : Q.edge d = (c, (Q.edge d).2) := Prod.ext he rfl
        have hd' : Q.edge (c, (Q.edge d).2) = d := by rw [← hk, Q.edge_edge]
        have h2 := hv (Q.edge d).2 (by rw [hd']; exact hd)
        rw [hd'] at h2
        rw [if_pos he, h2, Bool.not_not]
      · rw [if_neg he]
        exact hedge d hd he
  exact ⟨χ, fun d => by rw [hχrot, hχedge, Bool.not_not], hχedge⟩

/-- If an arc of the code joins two darts at `c`, the values of a colouring of a smoothing of
`c` at the far ends of the arcs ending at `c` alternate around `c`. -/
theorem exists_extend_of_edge_fst_eq (he0 : Q.edge (c, 0) ≠ (c, 2))
    (he1 : Q.edge (c, 1) ≠ (c, 3)) (b : Bool) {ψ : Q.Dart → Bool}
    (hres : ∀ d : Q.Dart, d.1 ≠ c → ψ (Q.resolveEdge c b d) = !ψ d) {k₀ : ZMod 4}
    (hk₀ : (Q.edge (c, k₀)).1 = c) :
    ∃ v : Bool, ∀ k : ZMod 4, (Q.edge (c, k)).1 ≠ c →
      ψ (Q.edge (c, k)) = !(v ^^ decide (k = 1 ∨ k = 3)) := by
  have hconst : ∀ k k'' : ZMod 4, (Q.edge (c, k)).1 ≠ c → (Q.edge (c, k'')).1 ≠ c →
      (ψ (Q.edge (c, k'')) ^^ decide (k'' = 1 ∨ k'' = 3)) =
        (ψ (Q.edge (c, k)) ^^ decide (k = 1 ∨ k = 3)) := by
    intro k k'' hk hk''
    by_cases hkk : k'' = k
    · rw [hkk]
    obtain ⟨k', hk', hp, hr⟩ := exists_resolveEdge_edge Q c he0 he1 b hk
    have hψ := hres _ hk
    rw [hr] at hψ
    obtain ⟨k₁, hk₁⟩ : ∃ k₁, Q.edge (c, k₀) = (c, k₁) :=
      ⟨(Q.edge (c, k₀)).2, Prod.ext hk₀ rfl⟩
    have hk₁' : Q.edge (c, k₁) = (c, k₀) := by rw [← hk₁, Q.edge_edge]
    have hne01 : k₀ ≠ k₁ := fun h => Q.edge_ne (c, k₀) (by rw [hk₁, ← h])
    have hK : ∀ j : ZMod 4, (Q.edge (c, j)).1 ≠ c → j ≠ k₀ ∧ j ≠ k₁ := fun j hj =>
      ⟨fun h => hj (by rw [h]; exact hk₀), fun h => hj (by rw [h, hk₁'])⟩
    have pig : ∀ k₀ k₁ k k' k'' : ZMod 4, k₀ ≠ k₁ → (k ≠ k₀ ∧ k ≠ k₁) → (k' ≠ k₀ ∧ k' ≠ k₁) →
        (k'' ≠ k₀ ∧ k'' ≠ k₁) → k' ≠ k → k'' ≠ k → k' = k'' := by decide
    have hk'k : k' ≠ k := by
      intro h
      rw [h] at hp
      cases hdec : decide (k = 1 ∨ k = 3) <;> simp [hdec] at hp
    rw [← pig k₀ k₁ k k' k'' hne01 (hK k hk) (hK k' hk') (hK k'' hk'') hk'k hkk, hψ, hp]
    cases ψ (Q.edge (c, k)) <;> cases decide (k = 1 ∨ k = 3) <;> rfl
  by_cases hK : ∃ k, (Q.edge (c, k)).1 ≠ c
  · obtain ⟨k, hk⟩ := hK
    refine ⟨!(ψ (Q.edge (c, k)) ^^ decide (k = 1 ∨ k = 3)), fun k'' hk'' => ?_⟩
    rw [← hconst k k'' hk hk'']
    cases ψ (Q.edge (c, k'')) <;> cases decide (k'' = 1 ∨ k'' = 3) <;> rfl
  · exact ⟨false, fun k hk => absurd ⟨k, hk⟩ hK⟩

/-- The smoothing of the darts at `c`, read on their labels. -/
theorem smooth_const (b : Bool) (k : ZMod 4) :
    Q.smooth (fun _ => b) (c, k) =
      (c, if (decide (k = 1 ∨ k = 3) == Q.oddOver c) = b then k + 1 else k - 1) := by
  unfold smooth
  rw [Q.isOver_eq c k]
  split_ifs <;> rfl

/-- Two functions on the darts of a code cannot behave as follows: the first is constant along
the arcs, the second changes along them; away from a crossing `c` the first is constant on the
darts of a crossing and the second changes across a crossing; and around `c` both alternate. -/
theorem false_of_alternate (F Ω : Q.Dart → Bool) (hFe : ∀ d, F (Q.edge d) = F d)
    (hΩe : ∀ d, Ω (Q.edge d) = !Ω d) (hFr : ∀ d : Q.Dart, d.1 ≠ c → F (Q.rot d) = F d)
    (hΩo : ∀ d : Q.Dart, d.1 ≠ c → Ω (Q.opp d) = !Ω d)
    (hFc : ∀ k : ZMod 4, F (c, k + 1) = !F (c, k))
    (hΩc : ∀ k : ZMod 4, Ω (c, k + 1) = !Ω (c, k)) : False := by
  obtain ⟨W, hW⟩ : ∃ W : Q.Dart → ℤ,
      ∀ d, W d = (if Ω d then 1 else -1) * (if F d then 1 else -1) := ⟨_, fun _ => rfl⟩
  have hWe : ∀ d, W (Q.edge d) = -W d := by
    intro d
    rw [hW, hW, hFe, hΩe]
    cases Ω d <;> cases F d <;> rfl
  have hsum : ∑ d, W d = 0 := by
    have h1 : ∑ d, W (Q.edgePerm d) = ∑ d, W d := Equiv.sum_comp Q.edgePerm W
    have h2 : ∑ d, W (Q.edgePerm d) = -∑ d, W d := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => hWe d
    linarith
  have hfour : ∀ w : ZMod 4 → ℤ, ∑ i, w i = w 0 + w 1 + w 2 + w 3 :=
    fun w => Fin.sum_univ_four w
  have hoff : ∀ A B : ZMod 4 → Bool, (∀ i, A (i + 1) = A i) → (∀ i, B (i + 2) = !B i) →
      ((if B 0 then 1 else -1) * (if A 0 then 1 else -1) +
        (if B 1 then 1 else -1) * (if A 1 then 1 else -1) +
        (if B 2 then 1 else -1) * (if A 2 then 1 else -1) +
        (if B 3 then 1 else -1) * (if A 3 then 1 else -1) : ℤ) = 0 := by decide
  have hat : ∀ A B : ZMod 4 → Bool, (∀ i, A (i + 1) = !A i) → (∀ i, B (i + 1) = !B i) →
      ((if B 0 then 1 else -1) * (if A 0 then 1 else -1) +
        (if B 1 then 1 else -1) * (if A 1 then 1 else -1) +
        (if B 2 then 1 else -1) * (if A 2 then 1 else -1) +
        (if B 3 then 1 else -1) * (if A 3 then 1 else -1) : ℤ) ≠ 0 := by decide
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c] at hsum
  · rw [hfour] at hsum
    simp only [hW] at hsum
    exact hat (fun i => F (c, i)) (fun i => Ω (c, i)) hFc hΩc hsum
  · intro c' _ hc'
    rw [hfour]
    simp only [hW]
    exact hoff (fun i => F (c', i)) (fun i => Ω (c', i)) (fun i => hFr (c', i) hc')
      (fun i => hΩo (c', i) hc')
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- Let all four arcs of the code at `c` end away from `c`.  Then checkerboard colourings of the
two smoothings of `c`, with directions that agree, cannot both fail to extend over `c`. -/
theorem false_of_forall_edge_fst_ne (hK : ∀ k : ZMod 4, (Q.edge (c, k)).1 ≠ c)
    {ψ₀ ψ₁ ω : Q.Dart → Bool} (r₀ : ∀ d : Q.Dart, d.1 ≠ c → ψ₀ (Q.rot d) = !ψ₀ d)
    (e₀ : ∀ d : Q.Dart, d.1 ≠ c → ψ₀ (Q.resolveEdge c false d) = !ψ₀ d)
    (r₁ : ∀ d : Q.Dart, d.1 ≠ c → ψ₁ (Q.rot d) = !ψ₁ d)
    (e₁ : ∀ d : Q.Dart, d.1 ≠ c → ψ₁ (Q.resolveEdge c true d) = !ψ₁ d)
    (ωo : ∀ d : Q.Dart, d.1 ≠ c → ω (Q.opp d) = !ω d)
    (ωe₀ : ∀ d : Q.Dart, d.1 ≠ c → ω (Q.resolveEdge c false d) = !ω d)
    (ωe₁ : ∀ d : Q.Dart, d.1 ≠ c → ω (Q.resolveEdge c true d) = !ω d)
    (hf₀ : ¬ ∃ v : Bool, ∀ k : ZMod 4,
      ψ₀ (Q.edge (c, k)) = !(v ^^ decide (k = 1 ∨ k = 3)))
    (hf₁ : ¬ ∃ v : Bool, ∀ k : ZMod 4,
      ψ₁ (Q.edge (c, k)) = !(v ^^ decide (k = 1 ∨ k = 3))) : False := by
  -- the arcs of the smoothings through `c`
  have hres : ∀ (b : Bool) (φ : Q.Dart → Bool),
      (∀ d : Q.Dart, d.1 ≠ c → φ (Q.resolveEdge c b d) = !φ d) → ∀ k : ZMod 4,
        φ (Q.edge (c, if (decide (k = 1 ∨ k = 3) == Q.oddOver c) = b then k + 1 else k - 1)) =
          !φ (Q.edge (c, k)) := by
    intro b φ hφ k
    have h1 := hφ _ (hK k)
    rw [resolveEdge_edge Q c b (hK k) (by rw [smooth_const]; exact hK _), smooth_const] at h1
    exact h1
  -- around `c` the colourings alternate, or not, as the smoothings prescribe
  have key : ∀ (o b : Bool) (p : ZMod 4 → Bool),
      (∀ k, p (if (decide (k = 1 ∨ k = 3) == o) = b then k + 1 else k - 1) = !p k) →
      (¬ ∃ v : Bool, ∀ k, p k = !(v ^^ decide (k = 1 ∨ k = 3))) →
      ∀ k, p (k + 1) = if (decide (k = 1 ∨ k = 3) == o) = b then !p k else p k := by decide
  have keyω : ∀ (o : Bool) (q : ZMod 4 → Bool),
      (∀ k, q (if (decide (k = 1 ∨ k = 3) == o) = false then k + 1 else k - 1) = !q k) →
      (∀ k, q (if (decide (k = 1 ∨ k = 3) == o) = true then k + 1 else k - 1) = !q k) →
      ∀ k, q (k + 1) = !q k := by decide
  have h₀ := key (Q.oddOver c) false (fun k => ψ₀ (Q.edge (c, k))) (hres false ψ₀ e₀) hf₀
  have h₁ := key (Q.oddOver c) true (fun k => ψ₁ (Q.edge (c, k))) (hres true ψ₁ e₁) hf₁
  have hω := keyω (Q.oddOver c) (fun k => ω (Q.edge (c, k))) (hres false ω ωe₀)
    (hres true ω ωe₁)
  -- the two functions of the count
  obtain ⟨F, hF⟩ : ∃ F : Q.Dart → Bool, ∀ d, F d =
      if d.1 = c then ψ₀ (Q.edge d) ^^ ψ₁ (Q.edge d) else ψ₀ d ^^ ψ₁ d := ⟨_, fun _ => rfl⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Q.Dart → Bool, ∀ d, Ω d =
      if d.1 = c then !ω (Q.edge d) else ω d := ⟨_, fun _ => rfl⟩
  have hat : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c := by
    rintro ⟨c', k⟩ rfl
    exact hK k
  refine false_of_alternate Q c F Ω (fun d => ?_) (fun d => ?_) (fun d hd => ?_)
    (fun d hd => ?_) (fun k => ?_) (fun k => ?_)
  · rw [hF, hF]
    by_cases hd : d.1 = c
    · rw [if_neg (hat d hd), if_pos hd]
    · rw [if_neg hd]
      by_cases hd' : (Q.edge d).1 = c
      · rw [if_pos hd', Q.edge_edge]
      · have h2 := e₀ d hd
        have h3 := e₁ d hd
        rw [resolveEdge_of_ne Q c _ hd hd'] at h2 h3
        rw [if_neg hd', h2, h3]
        cases ψ₀ d <;> cases ψ₁ d <;> rfl
  · rw [hΩ, hΩ]
    by_cases hd : d.1 = c
    · rw [if_neg (hat d hd), if_pos hd, Bool.not_not]
    · rw [if_neg hd]
      by_cases hd' : (Q.edge d).1 = c
      · rw [if_pos hd', Q.edge_edge]
      · have h2 := ωe₀ d hd
        rw [resolveEdge_of_ne Q c _ hd hd'] at h2
        rw [if_neg hd', h2]
  · rw [hF, hF, if_neg hd, if_neg (show ¬ (Q.rot d).1 = c from hd), r₀ d hd, r₁ d hd]
    cases ψ₀ d <;> cases ψ₁ d <;> rfl
  · rw [hΩ, hΩ, if_neg hd, if_neg (show ¬ (Q.opp d).1 = c from hd), ωo d hd]
  · have h2 := h₀ k
    have h3 := h₁ k
    rw [hF, hF, if_pos rfl, if_pos rfl, h2, h3]
    cases ψ₀ (Q.edge (c, k)) <;> cases ψ₁ (Q.edge (c, k)) <;>
      cases decide (k = 1 ∨ k = 3) <;> cases Q.oddOver c <;> rfl
  · have h2 := hω k
    rw [hΩ, hΩ, if_pos rfl, if_pos rfl, h2]

end SaddleCheckerboard

/-- **The crossing of a saddle.**  Let both smoothings of the code `Q` at the crossing `c` have
checkerboard colourings, and directions that agree on all darts, and let no arc of `Q` join two
opposite darts at `c`.  Then `Q` has a checkerboard colouring. -/
theorem exists_checkerboard_of_resolve (Q : PD) (c : Q.Crossing)
    {χ₀ : (Q.resolve c false).Dart → Bool}
    (h01 : ∀ d, χ₀ ((Q.resolve c false).rot ((Q.resolve c false).edge d)) = χ₀ d)
    (h02 : ∀ d, χ₀ ((Q.resolve c false).edge d) = !χ₀ d)
    {χ₁ : (Q.resolve c true).Dart → Bool}
    (h11 : ∀ d, χ₁ ((Q.resolve c true).rot ((Q.resolve c true).edge d)) = χ₁ d)
    (h12 : ∀ d, χ₁ ((Q.resolve c true).edge d) = !χ₁ d)
    (o₀ : (Q.resolve c false).Orientation) (o₁ : (Q.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) (he0 : Q.edge (c, 0) ≠ (c, 2)) (he1 : Q.edge (c, 1) ≠ (c, 3)) :
    ∃ χ : Q.Dart → Bool, (∀ d, χ (Q.rot (Q.edge d)) = χ d) ∧ ∀ d, χ (Q.edge d) = !χ d := by
  obtain ⟨ψ₀, hψ₀⟩ := SaddleCheckerboard.exists_pull Q c false χ₀
  obtain ⟨ψ₁, hψ₁⟩ := SaddleCheckerboard.exists_pull Q c true χ₁
  have r₀ : ∀ d : Q.Dart, d.1 ≠ c → ψ₀ (Q.rot d) = !ψ₀ d := fun d hd =>
    SaddleCheckerboard.pull_rot Q c false hψ₀ ((Q.resolve c false).checkerboard_rot h01 h02) hd
  have e₀ : ∀ d : Q.Dart, d.1 ≠ c → ψ₀ (Q.resolveEdge c false d) = !ψ₀ d := fun d hd =>
    SaddleCheckerboard.pull_resolveEdge Q c false hψ₀ h02 hd
  have r₁ : ∀ d : Q.Dart, d.1 ≠ c → ψ₁ (Q.rot d) = !ψ₁ d := fun d hd =>
    SaddleCheckerboard.pull_rot Q c true hψ₁ ((Q.resolve c true).checkerboard_rot h11 h12) hd
  have e₁ : ∀ d : Q.Dart, d.1 ≠ c → ψ₁ (Q.resolveEdge c true d) = !ψ₁ d := fun d hd =>
    SaddleCheckerboard.pull_resolveEdge Q c true hψ₁ h12 hd
  -- a colouring of a smoothing whose values alternate around `c` extends
  have ext : ∀ (b : Bool) (ψ : Q.Dart → Bool), (∀ d : Q.Dart, d.1 ≠ c → ψ (Q.rot d) = !ψ d) →
      (∀ d : Q.Dart, d.1 ≠ c → ψ (Q.resolveEdge c b d) = !ψ d) →
      (∃ v : Bool, ∀ k : ZMod 4, (Q.edge (c, k)).1 ≠ c →
        ψ (Q.edge (c, k)) = !(v ^^ decide (k = 1 ∨ k = 3))) →
      ∃ χ : Q.Dart → Bool, (∀ d, χ (Q.rot (Q.edge d)) = χ d) ∧ ∀ d, χ (Q.edge d) = !χ d := by
    rintro b ψ hr he ⟨v, hv⟩
    refine SaddleCheckerboard.exists_checkerboard_of_extend Q c he0 he1 hr (fun d hd hd' => ?_) v hv
    rw [← SaddleCheckerboard.resolveEdge_of_ne Q c b hd hd']
    exact he d hd
  by_cases hK : ∃ k₀ : ZMod 4, (Q.edge (c, k₀)).1 = c
  · obtain ⟨k₀, hk₀⟩ := hK
    exact ext false ψ₀ r₀ e₀
      (SaddleCheckerboard.exists_extend_of_edge_fst_eq Q c he0 he1 false e₀ hk₀)
  · have hK' : ∀ k : ZMod 4, (Q.edge (c, k)).1 ≠ c := fun k hk => hK ⟨k, hk⟩
    by_contra hcon
    obtain ⟨ω, hω⟩ := SaddleCheckerboard.exists_pull Q c false o₀.out
    have hω₁ : ∀ x, ω (Q.resolveDart c true x) = o₁.out x := fun x => by
      rw [ho]
      exact hω x
    refine SaddleCheckerboard.false_of_forall_edge_fst_ne Q c hK' r₀ e₀ r₁ e₁
      (fun d hd => SaddleCheckerboard.pull_opp Q c false hω o₀.out_opp hd)
      (fun d hd => SaddleCheckerboard.pull_resolveEdge Q c false hω o₀.out_edge hd)
      (fun d hd => SaddleCheckerboard.pull_resolveEdge Q c true hω₁ o₁.out_edge hd)
      (fun ⟨v, hv⟩ => hcon (ext false ψ₀ r₀ e₀ ⟨v, fun k _ => hv k⟩))
      (fun ⟨v, hv⟩ => hcon (ext true ψ₁ r₁ e₁ ⟨v, fun k _ => hv k⟩))

end PD

end Diagram

namespace KhovanovB

open Diagram

/-- A code whose two smoothings at a crossing `c` are planar and carry directions that agree on
all darts, and in which no arc joins two opposite darts at `c`, merges or splits along every edge
of its cube of resolutions. -/
theorem isMergeSplit_of_isPlanar_resolve (Q : PD) (c : Q.Crossing)
    (h₀ : (Q.resolve c false).IsPlanar) (h₁ : (Q.resolve c true).IsPlanar)
    (o₀ : (Q.resolve c false).Orientation) (o₁ : (Q.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) (he0 : Q.edge (c, 0) ≠ (c, 2)) (he1 : Q.edge (c, 1) ≠ (c, 3)) :
    IsMergeSplit Q := by
  obtain ⟨χ₀, h01, h02⟩ := h₀.exists_checkerboard
  obtain ⟨χ₁, h11, h12⟩ := h₁.exists_checkerboard
  obtain ⟨χ, h1, h2⟩ := Q.exists_checkerboard_of_resolve c h01 h02 h11 h12 o₀ o₁ ho he0 he1
  exact isMergeSplit_of_checkerboard h1 h2

end KhovanovB

import Canon.Lemmas.FurtherTheory.PointDefects.Joins
import Canon.Lemmas.FurtherTheory.PointDefects.Rays

/-!
# Models do not depend on the triangulation

Whether a stratified polyhedron is modelled on defect data near a point does not depend on the
triangulation.

## Main results

* `FurtherTheory.PointDefects.isModelledAt_link`: the link of a modelled vertex is modelled.
* `FurtherTheory.PointDefects.isModelledAt_of_iso`: a complex isomorphic to a modelled one is
  modelled.
-/

open Finset Filter DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.PointDefects

section Models

variable {n c : ℕ} {D : DefectData.{u} n}

/-- Models pass along an isomorphism from vertex to vertex. -/
theorem isModelledAt_of_iso_of_eq {P Q : StratifiedComplex D.Label c} (e : Iso Q P) {a v : ℕ}
    (ha : IsModelledAt D.adjacency P a) (x : Q.Space) (hx : x.1 = Pi.single v 1)
    (hxa : (e.toHomeomorph x).1 = Pi.single a 1) : IsModelledAt D.adjacency Q v := by
  obtain ⟨CP, hCP⟩ := exists_topDrawing P
  obtain ⟨CQ, hCQ⟩ := CP.exists_comp_iso e fun _ _ q W _ _ _ => topVol_sum_smul q W
  exact CQ.isModelledAt_of_chart CP x hx (e.toHomeomorph x) hxa (congrArg _ (hCQ x))
    (Eventually.of_forall fun _ => Iff.rfl) (.refl _) ha

variable (D c) in
/-- For complexes of shift `c` the links of modelled vertices are modelled, and models pass along
isomorphisms. -/
def HasInvariantModels : Prop :=
  ∀ (P : StratifiedComplex D.Label c) (a : ℕ), IsModelledAt D.adjacency P a →
    (∀ m ∈ (P.link a).vertices, IsModelledAt D.adjacency (P.link a) m) ∧
      ∀ (Q : StratifiedComplex D.Label c) (e : Iso Q P) (v : ℕ) (x : Q.Space),
        x.1 = Pi.single v 1 → 0 < (e.toHomeomorph x).1 a → IsModelledAt D.adjacency Q v

theorem HasInvariantModels.of_equivalent (h : HasInvariantModels c D)
    {P Q : StratifiedComplex D.Label c} (he : Equivalent Q P)
    (hP : ∀ a ∈ P.vertices, IsModelledAt D.adjacency P a) :
    ∀ v ∈ Q.vertices, IsModelledAt D.adjacency Q v := fun v hv => by
  obtain ⟨e⟩ := he
  let x : Q.Space := ⟨_, single_mem_points hv⟩
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces (e.toHomeomorph x).2.2.2.1
  exact (h P a (hP a (mem_vertices_of_mem (e.toHomeomorph x).2.2.2.1 ha))).2 Q e v x rfl
    (((e.toHomeomorph x).2.1 a).lt_of_ne' ((ne_zero_iff_mem_support _ a).2 ha))

/-- The links of modelled vertices are modelled if models are invariant in shift one. -/
theorem isModelledAt_link_zero (h : HasInvariantModels 1 D) {P : StratifiedComplex D.Label 0}
    {a : ℕ} (ha : IsModelledAt D.adjacency P a) :
    ∀ m ∈ (P.link a).vertices, IsModelledAt D.adjacency (P.link a) m := by
  obtain ⟨x, o, hx, -, ⟨hl, -, e⟩ | ⟨i, y, ε, S, rfl, hS, -, hε, ho, e⟩⟩ := ha
  · refine h.of_equivalent e ?_
    rcases Nat.eq_zero_or_pos (x.1 : ℕ) with h0 | hi
    · intro v hv
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv
      have := (joinSphere 1 x o (StratifiedComplex.empty _ _)).card_le hz
      have := z.1.isLt
      rw [hl, Fin.val_last] at h0
      rw [card_singleton] at *
      omega
    · exact isModelledAt_joinSphere_one hi (fun K v hK => (h K v hK).1)
        fun K v o hlab hlink hor => ⟨x, o, hlab, hi, .inl ⟨hl, hor, hlink ▸ ⟨Iso.refl _⟩⟩⟩
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hi
    · obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := h0
      obtain rfl := ho rfl
      obtain ⟨S', hS', hm⟩ := D.exists_isDefectSphere ⟨0, hi⟩ y ε
      obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
      obtain ⟨g, -⟩ := exists_iso_map S.reverse (f := (2 * · + 1)) fun p _ q _ h => by
        simp only at h; omega
      have hj := joinSphere_self (⟨(⟨0, hi⟩ : Fin n).castSucc, y⟩ : Σ i, D.Label i) 1 S
      rw [if_pos rfl] at hj
      obtain ⟨e⟩ := e
      exact h.of_equivalent ⟨Iso.trans (hj ▸ e) (g.symm.trans f.reverse)⟩ hm.reverse.1
    · exact h.of_equivalent e (isModelledAt_joinSphere_one hi (fun K v hK => (h K v hK).1)
        fun K v o hlab hlink hor => ⟨_, o, hlab, hi, .inr ⟨i, y, ε, S, rfl, hS,
          fun h => by rw [hε hi, mul_one]; exact hor h, hε, fun h => absurd h hi.ne',
          hlink ▸ ⟨Iso.refl _⟩⟩⟩)

/-- Models are invariant. -/
theorem hasInvariantModels (D : DefectData.{u} n) (c : ℕ) : HasInvariantModels c D := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    have hpos : ∀ c, HasInvariantModels (c + 1) D := fun c P a ha => by
      rcases n with _ | n
      · obtain ⟨x, -, -, hc, -⟩ := ha
        have := x.1.isLt
        omega
      obtain ⟨P, rfl⟩ := exists_raise_eq P
      obtain ⟨h₁, h₂⟩ := ih n n.lt_succ_self (tail D) c P a (isModelledAt_tail_iff.2 ha)
      refine ⟨fun m hm => ?_, fun Q e v x hx hxa => ?_⟩
      · rw [link_raise] at hm ⊢
        exact isModelledAt_tail_iff.1 (h₁ m (faces_raise.subset hm))
      · obtain ⟨Q, rfl⟩ := exists_raise_eq Q
        exact isModelledAt_tail_iff.1 (h₂ Q (isoOfRaise e) v
          ((Homeomorph.setCongr (points_eq_of_faces faces_raise)) x) hx hxa)
    rcases c with _ | c
    · refine fun P a ha => ⟨isModelledAt_link_zero (hpos 0) ha, fun Q e v x hx hxa => ?_⟩
      by_cases hne : (e.toHomeomorph x).1 = Pi.single a 1
      · exact isModelledAt_of_iso_of_eq e ha x hx hne
      · exact isModelledAt_of_ray e (fun M hM =>
          (hpos 0).of_equivalent hM (isModelledAt_link_zero (hpos 0) ha)) x hx hxa hne
    · exact hpos c

/-- The link of a modelled vertex is modelled at all its vertices. -/
theorem isModelledAt_link {P : StratifiedComplex D.Label c} {a : ℕ}
    (ha : IsModelledAt D.adjacency P a) {m : ℕ} (hm : m ∈ (P.link a).vertices) :
    IsModelledAt D.adjacency (P.link a) m :=
  (hasInvariantModels D c P a ha).1 m hm

/-- **Models do not depend on the triangulation**: a complex isomorphic to one modelled on defect
data at a vertex is modelled on them at the vertices in the open star of that vertex. -/
theorem isModelledAt_of_iso {P Q : StratifiedComplex D.Label c} (e : Iso Q P) {a v : ℕ}
    (ha : IsModelledAt D.adjacency P a) (x : Q.Space) (hx : x.1 = Pi.single v 1)
    (hxa : 0 < (e.toHomeomorph x).1 a) : IsModelledAt D.adjacency Q v :=
  (hasInvariantModels D c P a ha).2 Q e v x hx hxa

end Models

end FurtherTheory.PointDefects

end

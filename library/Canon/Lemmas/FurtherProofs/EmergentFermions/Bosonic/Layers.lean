import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Moves

/-!
# The layers of a family of supercohomology cocycles

The layers of a cocycle of a family are functions of the values of the twist at the first vertex and
of the given function on the vertices.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

namespace Pairing

variable {ι : Type}

/-- A triangle with a given twist. -/
def triangle (a : ZMod 2) : Pairing (Fin 3) where
  val := StatementNotions.triangle a
  self i := by fin_cases i <;> rfl
  symm i j := by fin_cases i <;> fin_cases j <;> rfl

/-- A tetrahedron whose faces at the first vertex have given twists. -/
def tetrahedron (a b c : ZMod 2) : Pairing (Fin 4) where
  val := StatementNotions.tetrahedron a b c
  self i := by fin_cases i <;> rfl
  symm i j := by fin_cases i <;> fin_cases j <;> rfl

/-- A simplex of dimension four whose faces at the first vertex have given twists. -/
def pentachoron (w : Fin 6 → ZMod 2) : Pairing (Fin 5) where
  val := StatementNotions.pentachoron w
  self := pentachoron_self w
  symm := pentachoron_comm w

/-- The values of the twist at the first vertex of a simplex. -/
theorem exists_comp_eq_shift {n : ℕ} (γ : Pairing ι) (w : Fin (n + 1) → ι)
    (δ : Pairing (Fin (n + 1)))
    (h : ∀ i j, δ.val i j = twist γ.val (w 0) (w i) (w j)) : ∃ p, γ.comp w = δ.shift p := by
  refine ⟨fun i => γ.val (w 0) (w i), Pairing.ext (funext fun i => funext fun j => ?_)⟩
  have h2 (u v w : ZMod 2) : u = u + v + w + (w + v) := by
    revert u v w
    decide
  exact (h2 _ _ _).trans (congrArg (· + _) (h i j).symm)

end Pairing

namespace Family

variable {V ι : Type} (Φ : Family V)

/-- The Majorana layer of a triangle with a given twist. -/
def majorana (a : ZMod 2) (x y z : V) : ZMod 2 := (Φ.val (.triangle a) ![x, y, z]).majorana 0 1 2

/-- The fermion layer of a tetrahedron with given twists. -/
def fermion (a b c : ZMod 2) (x y z u : V) : ZMod 2 :=
  (Φ.val (.tetrahedron a b c) ![x, y, z, u]).fermion 0 1 2 3

/-- The phase of a simplex with given twists. -/
def phase (w : Fin 6 → ZMod 2) (x y z u v : V) : Additive ℂˣ :=
  .ofMul ((Φ.val (.pentachoron w) ![x, y, z, u, v]).phase 0 1 2 3 4)

variable {Φ} {γ : Pairing ι} {v : ι → V}

theorem layers_pullback {n : ℕ} (w : Fin (n + 1) → ι) (δ : Pairing (Fin (n + 1)))
    (h : ∀ i j, δ.val i j = twist γ.val (w 0) (w i) (w j)) :
    layers (pullback w (Φ.val γ v)) = layers (Φ.val δ (v ∘ w)) := by
  obtain ⟨p, hp⟩ := γ.exists_comp_eq_shift w δ h
  rw [← Φ.val_comp, hp, Φ.val_shift]
  rfl

theorem majorana_eq (a b c : ι) : (Φ.val γ v).majorana a b c =
    Φ.majorana (twist γ.val a b c) (v a) (v b) (v c) := by
  refine (congrArg (fun y => y.1 0 1 2) (layers_pullback ![a, b, c]
    (.triangle (twist γ.val a b c)) fun i j => ?_)).trans ?_
  · have h := twist_symm γ.self γ.symm a
    fin_cases i <;> fin_cases j <;> first
      | exact (h _).1 | exact (h _).2.1 | exact (h _).2.2.1 | rfl | exact (h _).2.2.2 _
  · rw [(comp_vec v).1]
    rfl

theorem fermion_eq (a b c d : ι) : (Φ.val γ v).fermion a b c d = Φ.fermion (twist γ.val a b c)
    (twist γ.val a b d) (twist γ.val a c d) (v a) (v b) (v c) (v d) := by
  refine (congrArg (fun y => y.2.1 0 1 2 3) (layers_pullback ![a, b, c, d]
    (.tetrahedron (twist γ.val a b c) (twist γ.val a b d) (twist γ.val a c d)) fun i j => ?_)).trans
      ?_
  · have h := twist_symm γ.self γ.symm a
    fin_cases i <;> fin_cases j <;> first
      | exact (h _).1 | exact (h _).2.1 | exact (h _).2.2.1 | rfl | exact (h _).2.2.2 _
  · rw [(comp_vec v).2]
    rfl

theorem phase_eq (a b c d e : ι) : Additive.ofMul ((Φ.val γ v).phase a b c d e) =
    Φ.phase (edges (twist γ.val) a b c d e) (v a) (v b) (v c) (v d) (v e) := by
  refine congrArg Additive.ofMul ((congrArg (fun y => y.2.2 0 1 2 3 4)
    (layers_pullback ![a, b, c, d, e] (.pentachoron (edges (twist γ.val) a b c d e))
      fun i j => ?_)).trans ?_)
  · unfold edges
    have h := twist_symm γ.self γ.symm a
    generalize twist γ.val = t at h ⊢
    fin_cases i <;> fin_cases j <;> first
      | exact (h _).1 | exact (h _).2.1 | exact (h _).2.2.1 | rfl | exact (h _).2.2.2 _
  · have h : v ∘ ![a, b, c, d, e] = ![v a, v b, v c, v d, v e] := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    rfl

end Family

end FurtherProofs.EmergentFermions

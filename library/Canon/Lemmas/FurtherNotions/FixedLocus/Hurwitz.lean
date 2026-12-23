/-
Covers of the projective line with given branch points, by torus localisation.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Existence
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.Vertices

/-!
# Covers of the projective line by localisation

The space of stable maps of genus `g` and degree `d` to the projective line has a virtual class of
dimension `r = 2 g - 2 + 2 d`.  The branch map sends a stable map to its branch divisor, `r` points
of the line.  Over `r` different points lie the covers that have them as simple branch points, and
there the space is smooth of dimension `r`.  So the integral over the virtual class of the class of
a point, pulled back by the branch map, is the number of these covers, a Hurwitz number.

Virtual localisation, the theorem of Graber and Pandharipande, computes the same integral from the
maps that a torus fixes.  Let `t` be its weight on the tangent line at a fixed point `p`.  The class
of the divisor `r p` is zero at all fixed maps that have a branch point elsewhere, and `r! t ^ r` at
the others.  Those contract a curve of genus `g` to `p`, to which `d` copies of the line are joined.

This file proves that the result of virtual localisation is the number of covers, for every genus
and degree.  So this case of the theorem holds for the virtual normal bundles of
`FurtherNotions.FixedLocus.integral`.

## Main definitions

* `FurtherNotions.FixedLocus.starIntegral`: the integral over the fixed maps with all branch points over
  one point.

## Main results

* `FurtherNotions.FixedLocus.ncard_factorisations_eq`: localisation gives the number of factorisations
  of the identity into transpositions.
* `FurtherNotions.FixedLocus.exists_covers`: **localisation gives the number of covers** with given
  branch points.
-/

open Finset FurtherTheory GromovWitten
open scoped Nat

noncomputable section

namespace FurtherNotions.FixedLocus

variable {g d : ℕ}

/-- The cover of degree one. -/
theorem coverClass_line_one {t : ℂ} (ht : t ≠ 0) : coverClass t ![t] ![2] 1 = -(t ^ 2)⁻¹ := by
  rw [coverClass_line ht Nat.one_pos]
  simp
  ring

/-- The integral of the inverse of the Euler class of the virtual normal bundle over the fixed maps
of genus `g` and degree `d` to the projective line that are branched over one of the fixed points
only.  A curve of genus `g` is contracted to this point, where the tangent line has the weight `t`,
and to it are joined `d` copies of the line, which are numbered. -/
def starIntegral (g d : ℕ) (t : ℂ) : ℂ :=
  integral (V := 1 + d) (E := d) (Fin.append (fun _ => g) fun _ => 0)
    (Fin.append (fun _ => ![t]) fun _ => ![-t])
    (fun j s => (finSumFinEquiv (bif s then .inr j else .inl 0), 0)) (fun _ => ![2]) (fun _ => 1)
    fun _ => []

/-- Only the curve over the fixed point is left to be integrated over. -/
theorem starIntegral_eq {t : ℂ} (ht : t ≠ 0) : starIntegral g d t =
    t⁻¹ ^ d * DeligneMumford.integral g _ (vertexClass g ![t] (.replicate d t) []).1 := by
  let I (g : ℕ) (w : Fin 1 → ℂ) (z : List ℂ) : ℂ :=
    DeligneMumford.integral g _ (vertexClass g w z []).1
  have hI : I 0 ![-t] [-t] = -t :=
    (integral_vertexClass_point ![-t] (List.cons_ne_nil _ _) (by simp)).trans (by simp)
  have hz : branches (Fin.append (fun _ : Fin 1 => ![t]) fun _ : Fin d => ![-t])
      (fun j s => (finSumFinEquiv (bif s then .inr j else .inl 0), 0)) (fun _ => 1) (fun _ => []) =
        Fin.append (fun _ => .replicate d t) fun _ => [-t] := by
    refine funext fun i => (branches_bipartite _ (fun j => ((0 : Fin 1), j)) 0 _ _ i).trans ?_
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i
    · obtain rfl := Subsingleton.elim u 0
      simp
    · have h : ((List.finRange d).filter fun j => decide (j = u)).length = 1 := by
        rw [← List.countP_eq_length_filter]
        exact List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange u)
      simp [h]
  rw [starIntegral, integral_eq_prod_integral, hz, Fin.prod_univ_add]
  change (∏ _, _) * ((∏ i : Fin 1, I (Fin.append _ _ (Fin.castAdd d i))
    (Fin.append _ _ (Fin.castAdd d i)) (Fin.append _ _ (Fin.castAdd d i))) *
      ∏ i : Fin d, I (Fin.append _ _ (Fin.natAdd 1 i)) (Fin.append _ _ (Fin.natAdd 1 i))
        (Fin.append _ _ (Fin.natAdd 1 i))) / _ = t⁻¹ ^ d * I g ![t] (.replicate d t)
  have hc : -(t ^ 2)⁻¹ * -t = t⁻¹ := by
    field_simp
  simp only [cond_false, finSumFinEquiv_apply_left, Fin.append_left, Fin.append_right, hI,
    Matrix.cons_val_fin_one, coverClass_line_one ht, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_one, one_pow, div_one, pow_one]
  rw [← hc, mul_pow]
  ring

/-- The double covers with two branch points. -/
theorem factorisations_two : ∃ s, factorisations (fun _ : Fin 2 => 1) 2 = {fun _ => s} := by
  let s : Equiv.Perm (Σ _ : Fin 2, Fin 1) := Equiv.swap ⟨0, 0⟩ ⟨1, 0⟩
  have hs : ∀ τ : Equiv.Perm (Σ _ : Fin 2, Fin 1), τ.IsSwap ↔ τ = s := by
    unfold Equiv.Perm.IsSwap
    decide
  refine ⟨s, Set.ext fun τ => ⟨fun h => funext fun j => (hs _).1 (h.1 j), ?_⟩⟩
  rintro rfl
  refine ⟨fun _ => (hs s).2 rfl, by decide, ⟨fun x y => ?_⟩⟩
  have hmem : s ∈ Subgroup.closure (Set.range fun _ : Fin 2 => s) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have hxy : ∀ x y : Σ _ : Fin 2, Fin 1, x = y ∨ s x = y := by decide
  obtain rfl | h := hxy x y
  exacts [⟨1, one_smul _ _⟩, ⟨⟨s, hmem⟩, h⟩]

/-- The line has one cover of degree one. -/
theorem factorisations_one : ∃ s, factorisations (fun _ : Fin 1 => 1) 0 = {s} := by
  have : Subsingleton (Σ _ : Fin 1, Fin 1) := ⟨by decide⟩
  refine ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.2 ⟨⟨Fin.rec0, Subsingleton.elim _ _,
    ⟨fun x y => ⟨1, Subsingleton.elim _ _⟩⟩⟩, fun τ _ => Subsingleton.elim _ _⟩⟩

/-- **Hurwitz numbers by localisation.**  The integral over the fixed maps with all branch points
over one point gives the number of factorisations of the identity into `r` transpositions that
generate a transitive group. -/
theorem ncard_factorisations_eq {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {t : ℂ}
    (ht : t ≠ 0) : (factorisations (fun _ : Fin d => 1) r).ncard =
      r ! * t ^ r * starIntegral g d t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h := integral_vertexClass_line (g := g) (r := r) (fun _ : Fin (n + 1) => 1) ht (by
    rw [hr]
    simp
    omega)
  have hz : (List.ofFn fun _ : Fin (n + 1) => t / ((1 : ℕ+) : ℕ)) = .replicate (n + 1) t := by
    simp [List.replicate_succ]
  rw [hz, eq_div_iff (Nat.cast_ne_zero.2 r.factorial_ne_zero)] at h
  rw [starIntegral_eq ht]
  refine h.symm.trans ?_
  simp
  ring

/-- **Virtual localisation counts covers.**  Take `r` different points `b` of the plane.  The stable
maps of degree `d` and genus `g` to the projective line that are branched over `b` are the connected
covers with these simple branch points.  With the points over infinity numbered they have no
automorphisms, and their number `N` is the integral over the virtual class of the class of a point,
pulled back by the branch map.  Virtual localisation gives the same number, for every torus. -/
theorem exists_covers {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {b : Fin r → ℂ}
    (hb : Function.Injective b) {t : ℂ} (ht : t ≠ 0) :
    ∃ (N : ℕ) (M : FramedCover b (fun _ : Fin d => 1) → Fin N), Function.Surjective M ∧
      (∀ C D, (M C = M D ↔ ∃ e, C.IsIso D e) ∧ ∀ e e', C.IsIso D e → C.IsIso D e' → e = e') ∧
        (N : ℂ) = r ! * t ^ r * starIntegral g d t := by
  obtain ⟨M, hM, h⟩ := FramedCover.exists_monodromy hb (w := fun _ : Fin d => 1)
    (fun _ => Nat.one_pos) hd
  let S := factorisations (fun _ : Fin d => 1) r
  have hS (C) : M C ∈ S := hM.subset (Set.mem_range_self C)
  refine ⟨Nat.card S, fun C => Finite.equivFin S ⟨M C, hS C⟩, fun i => ?_,
    fun C D => ⟨?_, (h C D).2⟩, ?_⟩
  · obtain ⟨⟨τ, hτ⟩, rfl⟩ := (Finite.equivFin S).surjective i
    obtain ⟨C, rfl⟩ := hM.superset hτ
    exact ⟨C, rfl⟩
  · rw [(Finite.equivFin S).injective.eq_iff, Subtype.mk.injEq, (h C D).1]
  · rw [Nat.card_coe_set_eq, ncard_factorisations_eq hd hr ht]

end FurtherNotions.FixedLocus

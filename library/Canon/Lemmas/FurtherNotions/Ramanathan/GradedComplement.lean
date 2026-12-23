/-
Subalgebras that are complements of the part of negative degree.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Elimination

/-!
# Subalgebras complementary to the part of negative degree

Let a Lie algebra be graded by the bracket with `d`, and let a group act on it by automorphisms that
contain the exponentials of the homogeneous elements of degree not zero.  A subalgebra that is a
complement of the part of negative degree contains `d + v` for some `v` of negative degree; products
of exponentials carry `d + v` to `d`, and so the subalgebra to the part of degree at least zero.

## Main results

* `FurtherTheory.KostantSection.exists_map_eq_weightPart`: the statement.
-/

open HopfAlgebra Module

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  (d : L)

omit [CharZero k] [FiniteDimensional k L] in
/-- A unipotent map that lowers degrees keeps the part of negative degree. -/
theorem map_mem_lowerPart {u : L →ₗ[k] L} (hu : IsShiftUnipotent d (Set.Iic (-1)) u) {x : L}
    (hx : x ∈ lowerPart (k := k) d (-1)) : u x ∈ lowerPart (k := k) d (-1) := by
  have h := hu.sub_self_mem d (T := Set.Iic (-1)) (T' := Set.Iic (-1)) (fun n hn m hm ↦ by
    simp only [Set.mem_Iic] at hn hm ⊢
    omega) hx
  rw [← sub_add_cancel (u x) x]
  exact add_mem h hx

variable (htop : ⨆ n, weightPiece (k := k) d n = ⊤)

include htop in
omit [CharZero k] in
/-- A subspace that the bracket with `d` keeps and that has no element of negative degree lies in
the part of degree at least zero. -/
theorem le_weightPart_of_forall_lie_mem {q : Submodule k L} (hq : ∀ x ∈ q, ⁅d, x⁆ ∈ q)
    (h0 : Disjoint q (lowerPart (k := k) d (-1))) : q ≤ weightPart (k := k) d (Set.Ici 0) := by
  have hle : ⨆ n, weightPiece (k := k) d n ≤
      ⨆ μ, (LieAlgebra.ad k L d).genEigenspace μ 1 :=
    iSup_le fun n ↦ le_iSup (fun μ ↦ (LieAlgebra.ad k L d).genEigenspace μ 1) (n : k)
  rw [Submodule.eq_iSup_inf_genEigenspace (f := LieAlgebra.ad k L d) 1 hq
    (top_le_iff.1 (htop.ge.trans hle))]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : ∃ n : ℤ, (n : k) = μ
  · obtain ⟨n, rfl⟩ := hμ
    by_cases hn : 0 ≤ n
    · exact inf_le_right.trans (weightPiece_le_weightPart d (S := Set.Ici 0) hn)
    · exact (inf_le_inf_left q (weightPiece_le_lowerPart d (by omega))).trans
        ((disjoint_iff_inf_le.1 h0).trans bot_le)
  · have h1 := (Module.End.eigenspaces_iSupIndep (LieAlgebra.ad k L d)) μ
    have h2 : (⊤ : Submodule k L) ≤ ⨆ (ν : k) (_ : ν ≠ μ),
        Module.End.eigenspace (LieAlgebra.ad k L d) ν :=
      htop.ge.trans (iSup_le fun n ↦ le_iSup₂_of_le (n : k) (fun h ↦ hμ ⟨n, h⟩) le_rfl)
    rw [top_le_iff.1 h2, disjoint_top] at h1
    exact inf_le_right.trans (h1.le.trans bot_le)

variable {Γ : Type*} [Group Γ] {ρ : Representation k Γ L}

include htop in
/-- **Subalgebras complementary to the part of negative degree** are conjugate to the part of degree
at least zero. -/
theorem exists_map_eq_weightPart (hexp : LieAlgebra.HasExponentials ρ)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) {q : LieSubalgebra k L}
    (hq : IsCompl q.toSubmodule (lowerPart (k := k) d (-1))) :
    ∃ g, q.toSubmodule.map (ρ g) = weightPart (k := k) d (Set.Ici 0) := by
  have hd : d ∈ weightPiece (k := k) d 0 := by rw [mem_weightPiece]; simp
  obtain ⟨Q, hQ⟩ := exists_graded_inverse d htop (P := LieAlgebra.ad k L d)
    (fun n x hx ↦ by simpa using lie_mem_weightPiece d hd hx) fun n hn x hx h0 ↦ by
      rw [mem_weightPiece] at hx
      exact (smul_eq_zero_iff_right (by exact_mod_cast hn.ne)).1 (hx.symm.trans h0)
  obtain ⟨τ, -, hτ⟩ := exists_elimination d htop hexp hd (C := ⊥) Q fun n hn w hw ↦ by
    obtain ⟨h1, h2⟩ := hQ n hn w hw
    exact ⟨by rwa [sub_zero], (Submodule.mem_bot k).2 (sub_eq_zero.2 h2.symm)⟩
  obtain ⟨x, hx, v, hv, hxv⟩ := Submodule.mem_sup.1 (hq.sup_eq_top.ge (Submodule.mem_top (x := d)))
  obtain ⟨h1, -, g, hg, hgd⟩ := hτ (-v) (neg_mem (by simpa using hv))
  have hgx : ρ g x = d := by
    rwa [(Submodule.mem_bot k).1 h1, add_zero, ← hxv, add_neg_cancel_right, hxv] at hgd
  have hle : q.toSubmodule.map (ρ g) ≤ weightPart (k := k) d (Set.Ici 0) := by
    refine le_weightPart_of_forall_lie_mem d htop ?_ (Submodule.disjoint_def.2 ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨⁅x, y⁆, q.lie_mem hx hy, (hρ g x y).trans (by rw [hgx])⟩
    · rintro _ ⟨y, hy, rfl⟩ hy'
      have h2 := map_mem_lowerPart d (isShiftUnipotent_inv d hg) hy'
      rw [Representation.inv_self_apply] at h2
      rw [Submodule.disjoint_def.1 hq.disjoint y hy h2, map_zero]
  refine ⟨g, le_antisymm hle fun y hy ↦ ?_⟩
  obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.1
    (hq.sup_eq_top.ge (Submodule.mem_top (x := ρ g⁻¹ y)))
  have h2 : y = ρ g z + ρ g w := by rw [← map_add, hzw, Representation.self_inv_apply]
  have h3 : ρ g w = 0 := Submodule.disjoint_def.1 (disjoint_weightPart d (k := k)
    (S := Set.Ici 0) (T := Set.Iic (-1)) (Set.disjoint_left.2 fun n hn hn' ↦ by
      simp only [Set.mem_Ici, Set.mem_Iic] at hn hn'
      omega)) _ (by
        rw [← add_sub_cancel_left (ρ g z) (ρ g w), ← h2]
        exact sub_mem hy (hle ⟨z, hz, rfl⟩)) (map_mem_lowerPart d hg hw)
  rw [h2, h3, add_zero]
  exact ⟨z, hz, rfl⟩

end FurtherTheory.KostantSection

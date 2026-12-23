/-
The top summand of two commuting operators and the forms on it.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Summands
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Forms on the top summand

The top summand of two commuting operators is their common generalised eigenspace, and so is the top
summand of their transposes on the forms. The forms in the latter vanish on a complement of the
former.

## Main results

* `FurtherProofs.InstantonKnot.exists_basis_topEigenspace`: a basis of homogeneous vectors which
  is adapted to both top summands.
* `FurtherProofs.InstantonKnot.apply_mem_topEigenspace`: maps with which the operators commute.
* `FurtherProofs.InstantonKnot.mem_topEigenspace_dualMap`: the forms of the vectors in a top
  summand.
* `FurtherProofs.InstantonKnot.apply_self_ne_zero`: pairings do not vanish on top lines.
-/

open Set Module InstantonFloer.Admissible
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {R P : End ℂ H} {g : ℤ}

/-- The transpose of a power. -/
private theorem dualMap_sub_pow_apply (X : End ℂ H) (z : ℂ) (n : ℕ) (φ : Dual ℂ H) (x : H) :
    ((X.dualMap - z • (1 : End ℂ (Dual ℂ H))) ^ n) φ x = φ (((X - z • (1 : End ℂ H)) ^ n) x) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
    simp

/-- The common kernel of two commuting operators which are invertible off their kernels. -/
private theorem isCompl_inf_ker {X Y : End ℂ H} (h : Commute X Y)
    (hX : IsCompl (LinearMap.ker X) (LinearMap.range X))
    (hY : IsCompl (LinearMap.ker Y) (LinearMap.range Y)) :
    IsCompl (LinearMap.ker X ⊓ LinearMap.ker Y) (LinearMap.range X ⊔ LinearMap.range Y) := by
  have hXY (x) : X (Y x) = Y (X x) := LinearMap.congr_fun h.eq x
  have hX0 {x} (h1 : X x = 0) (h2 : x ∈ LinearMap.range X) : x = 0 :=
    Submodule.disjoint_def.1 hX.disjoint x h1 h2
  have hY0 {x} (h1 : Y x = 0) (h2 : x ∈ LinearMap.range Y) : x = 0 :=
    Submodule.disjoint_def.1 hY.disjoint x h1 h2
  have hX1 (x) : ∃ u v, X u = 0 ∧ u + X v = x := by
    obtain ⟨u, hu, _, ⟨v, rfl⟩, h1⟩ :=
      Submodule.mem_sup.1 (hX.sup_eq_top ▸ Submodule.mem_top (x := x))
    exact ⟨u, v, hu, h1⟩
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
  · obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨a, b, ha, rfl⟩ := hX1 v
    have h1 : X u + Y (a + X b) = Y a := by
      refine sub_eq_zero.1 (hX0 ?_ ⟨u + Y b, ?_⟩)
      · rw [map_sub, hx.1, hXY, ha, map_zero, sub_zero]
      · rw [map_add, map_add, hXY]
        abel
    exact hY0 hx.2 ⟨a, h1.symm⟩
  · obtain ⟨a, b, ha, rfl⟩ := hX1 x
    obtain ⟨c, hc, _, ⟨d, rfl⟩, rfl⟩ :=
      Submodule.mem_sup.1 (hY.sup_eq_top ▸ Submodule.mem_top (x := a))
    rw [add_assoc]
    refine Submodule.add_mem_sup ⟨?_, hc⟩
      (add_comm (X b) _ ▸ Submodule.add_mem_sup ⟨b, rfl⟩ ⟨d, rfl⟩)
    refine hY0 ?_ ⟨- X d, ?_⟩
    · rw [← hXY, hc, map_zero]
    · rw [map_neg, ← hXY, neg_eq_iff_add_eq_zero, add_comm, ← map_add, ha]

/-- **The top summand and its complement**, as the kernels and the images of two operators. -/
private theorem exists_ker_range [FiniteDimensional ℂ H] (hRP : Commute R P) (g : ℤ) :
    ∃ X Y : End ℂ H, (∀ U : Submodule ℂ H, (∀ x ∈ U, R x ∈ U) → (∀ x ∈ U, P x ∈ U) →
        ∀ x ∈ U, X x ∈ U ∧ Y x ∈ U) ∧
      (∀ x, x ∈ topEigenspace R P g ↔ X x = 0 ∧ Y x = 0) ∧
      IsCompl (topEigenspace R P g) (LinearMap.range X ⊔ LinearMap.range Y) ∧
      ∀ φ, φ ∈ topEigenspace R.dualMap P.dualMap g ↔
        LinearMap.range X ⊔ LinearMap.range Y ≤ LinearMap.ker φ := by
  obtain ⟨n, hn, hX, hY⟩ := ((Filter.eventually_ge_atTop (finrank ℂ H)).and
    ((R - (2 * (g : ℂ) - 2) • (1 : End ℂ H)).eventually_isCompl_ker_pow_range_pow.and
      (P - (2 : ℂ) • (1 : End ℂ H)).eventually_isCompl_ker_pow_range_pow)).exists
  have hU (Z : End ℂ H) (z : ℂ) (U : Submodule ℂ H) (hZ : ∀ x ∈ U, Z x ∈ U) (x : H) (hx : x ∈ U) :
      ((Z - z • (1 : End ℂ H)) ^ n) x ∈ U := by
    rw [End.pow_apply]
    exact MapsTo.iterate (s := U) (fun x hx => U.sub_mem (hZ x hx) (U.smul_mem z hx)) n hx
  have hc : Commute ((R - (2 * (g : ℂ) - 2) • (1 : End ℂ H)) ^ n)
      ((P - (2 : ℂ) • (1 : End ℂ H)) ^ n) :=
    ((hRP.sub_left ((Commute.one_left P).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)).pow_pow _ _
  have hm {V : Type _} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (hV : finrank ℂ V ≤ n)
      (Z : End ℂ V) (z : ℂ) :
      End.maxGenEigenspace Z z = LinearMap.ker ((Z - z • (1 : End ℂ V)) ^ n) := by
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank,
      ← End.genEigenspace_eq_genEigenspace_finrank_of_le Z z hV, End.genEigenspace_nat]
  have hT : topEigenspace R P g = _ := congrArg₂ (· ⊓ ·) (hm hn _ _) (hm hn _ _)
  refine ⟨_, _, fun U hR hP x hx => ⟨hU R (2 * (g : ℂ) - 2) U hR x hx, hU P 2 U hP x hx⟩,
    fun x => hT ▸ Iff.rfl, hT ▸ isCompl_inf_ker hc hX hY, fun φ => ?_⟩
  rw [topEigenspace, hm (Subspace.dual_finrank_eq.trans_le hn),
    hm (Subspace.dual_finrank_eq.trans_le hn), sup_le_iff, LinearMap.range_le_ker_iff,
    LinearMap.range_le_ker_iff]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.ext_iff, dualMap_sub_pow_apply,
    LinearMap.zero_apply, LinearMap.comp_apply]

/-- Coordinates in a basis whose elements lie in two disjoint subspaces. -/
private theorem coord_eq_zero {β : Type*} (b : Basis β ℂ H) {U W : Submodule ℂ H}
    (h : Disjoint U W) {S : Set β} (hU : ∀ i ∈ S, b i ∈ U) (hW : ∀ i ∉ S, b i ∈ W) {x : H}
    (hx : x ∈ U) {i : β} (hi : i ∉ S) : b.coord i x = 0 := by
  have h1 : x ∈ Submodule.span ℂ (b '' S) ⊔ Submodule.span ℂ (b '' Sᶜ) := by
    rw [← Submodule.span_union, ← image_union, union_compl_self, image_univ, b.span_eq]
    trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 h1
  have hu' : u ∈ U := Submodule.span_le.2 (image_subset_iff.2 hU) hu
  have h0 : w = 0 := Submodule.disjoint_def.1 h w ((U.add_mem_iff_right hu').1 hx)
    (Submodule.span_le.2 (image_subset_iff.2 hW) hw)
  rw [h0, add_zero]
  exact Finsupp.notMem_support_iff.1 fun h2 => hi (b.mem_span_image.1 hu h2)

/-- **A basis of classes with a degree** which is adapted to the top summand. -/
theorem exists_basis_topEigenspace [FiniteDimensional ℂ H] {part : ZMod 2 → Submodule ℂ H}
    (hRP : Commute R P) (hc : IsCompl (part 0) (part 1)) (hR : ∀ p, ∀ x ∈ part p, R x ∈ part p)
    (hP : ∀ p, ∀ x ∈ part p, P x ∈ part p) (g : ℤ) :
    ∃ (β : Type) (_ : Fintype β) (b : Basis β ℂ H) (d : β → ZMod 2) (S : Set β),
      (∀ i, b i ∈ part (d i)) ∧ (∀ i, ∀ v ∈ part (d i + 1), b.coord i v = 0) ∧
      (∀ i ∈ S, b i ∈ topEigenspace R P g) ∧
      (∀ x ∈ topEigenspace R P g, ∀ i ∉ S, b.coord i x = 0) ∧
      (∀ i ∈ S, b.coord i ∈ topEigenspace R.dualMap P.dualMap g) ∧
      ∀ φ ∈ topEigenspace R.dualMap P.dualMap g, ∀ i ∉ S, φ (b i) = 0 := by
  obtain ⟨X, Y, hXY, hT, hTC, hT'⟩ := exists_ker_range hRP g
  set T := topEigenspace R P g
  set C := LinearMap.range X ⊔ LinearMap.range Y
  have hX (p) {x} (hx : x ∈ part p) := hXY _ (hR p) (hP p) x hx
  have hp (p : ZMod 2) : Disjoint (part (p + 1)) (part p) :=
    match p with
    | 0 => hc.symm.disjoint
    | 1 => hc.disjoint
  have h2 (x) : ∃ y ∈ part 0, ∃ z ∈ part 1, y + z = x :=
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  have h0 {y z} (hy : y ∈ part 0) (hz : z ∈ part 1) (h : y + z = 0) : y = 0 ∧ z = 0 := by
    have h3 := Submodule.disjoint_def.1 hc.disjoint y hy
      (eq_neg_of_add_eq_zero_left h ▸ neg_mem hz)
    exact ⟨h3, by rwa [h3, zero_add] at h⟩
  -- the homogeneous elements of the two summands span
  set G : Set H := {x | (∃ p, x ∈ part p) ∧ (x ∈ T ∨ x ∈ C)}
  have hG (Z : End ℂ H) (hZ : ∀ p, ∀ x ∈ part p, Z x ∈ part p) (hZC : LinearMap.range Z ≤ C) :
      LinearMap.range Z ≤ Submodule.span ℂ G := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := h2 u
    rw [map_add]
    exact add_mem (Submodule.subset_span ⟨⟨0, hZ 0 y hy⟩, .inr (hZC ⟨y, rfl⟩)⟩)
      (Submodule.subset_span ⟨⟨1, hZ 1 z hz⟩, .inr (hZC ⟨z, rfl⟩)⟩)
  have hs : ⊤ ≤ Submodule.span ℂ G := by
    refine hTC.sup_eq_top.symm.le.trans (sup_le (fun t ht => ?_)
      (sup_le (hG X (fun p x hx => (hX p hx).1) le_sup_left)
        (hG Y (fun p x hx => (hX p hx).2) le_sup_right)))
    obtain ⟨y, hy, z, hz, rfl⟩ := h2 t
    have h4 := (hT _).1 ht
    rw [map_add, map_add] at h4
    have hy' := h0 (hX 0 hy).1 (hX 1 hz).1 h4.1
    have hz' := h0 (hX 0 hy).2 (hX 1 hz).2 h4.2
    exact add_mem (Submodule.subset_span ⟨⟨0, hy⟩, .inl ((hT _).2 ⟨hy'.1, hz'.1⟩)⟩)
      (Submodule.subset_span ⟨⟨1, hz⟩, .inl ((hT _).2 ⟨hy'.2, hz'.2⟩)⟩)
  let b := (Basis.ofSpan hs).reindex ((Basis.ofSpan hs).indexEquiv (finBasis ℂ H))
  have hb (i) : b i ∈ G := Basis.ofSpan_subset hs ⟨_, (Basis.reindex_apply _ _ _).symm⟩
  choose d hd using fun i => (hb i).1
  refine ⟨_, inferInstance, b, d, {i | b i ∈ T}, hd, fun i v hv => ?_, fun i hi => hi,
    fun x hx i hi => coord_eq_zero b hTC.disjoint (fun _ hj => hj)
      (fun j hj => (hb j).2.resolve_left hj) hx hi,
    fun i hi => (hT' _).2 fun y hy => coord_eq_zero b hTC.symm.disjoint (S := {j | b j ∉ T})
      (fun j hj => (hb j).2.resolve_left hj) (fun j hj => not_not.1 hj) hy (not_not.2 hi),
    fun φ hφ i hi => (hT' φ).1 hφ ((hb i).2.resolve_left hi)⟩
  · refine coord_eq_zero b (hp (d i)) (S := {j | d j ≠ d i}) (fun j hj => ?_) (fun j hj => ?_) hv
      (fun h => h rfl)
    · exact (by decide : ∀ p q : ZMod 2, q ≠ p → q = p + 1) _ _ hj ▸ hd j
    · exact not_not.1 hj ▸ hd j

/-- Linear maps with which the operators commute keep the top summands. -/
theorem apply_mem_topEigenspace {W : Type*} [AddCommGroup W] [Module ℂ W] {R' P' : End ℂ W}
    (m : H →ₗ[ℂ] W) (hR : ∀ x, m (R x) = R' (m x)) (hP : ∀ x, m (P x) = P' (m x)) {x : H}
    (hx : x ∈ topEigenspace R P g) : m x ∈ topEigenspace R' P' g := by
  have h1 {X : End ℂ H} {X' : End ℂ W} {z : ℂ} (h : ∀ x, m (X x) = X' (m x))
      (hx : x ∈ End.maxGenEigenspace X z) : m x ∈ End.maxGenEigenspace X' z := by
    rw [End.mem_maxGenEigenspace] at hx ⊢
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    have h2 := LinearMap.congr_fun (End.commute_pow_left_of_commute (f := m)
      (g := X - z • (1 : End ℂ H)) (g₂ := X' - z • (1 : End ℂ W))
      (LinearMap.ext fun x => by simp [h]) n) x
    exact h2.trans ((congrArg m hn).trans (map_zero m))
  exact ⟨h1 hR hx.1, h1 hP hx.2⟩

/-- **Operators which are adjoint to each other**: classes in the generalised eigenspaces of `R` and
`P` give forms in those of `R'` and `P'`. -/
theorem mem_topEigenspace_dualMap {W : Type*} [AddCommGroup W] [Module ℂ W] {R' P' : End ℂ W}
    (B : H →ₗ[ℂ] Dual ℂ W) (hR : ∀ x y, B (R x) y = B x (R' y))
    (hP : ∀ x y, B (P x) y = B x (P' y)) {x : H} (hx : x ∈ topEigenspace R P g) :
    B x ∈ topEigenspace R'.dualMap P'.dualMap g :=
  apply_mem_topEigenspace B (fun x => LinearMap.ext (hR x)) (fun x => LinearMap.ext (hP x)) hx

/-- **A pairing on the forms** for which the operators are adjoint to themselves does not vanish on
a top summand which is a line. -/
theorem apply_self_ne_zero [FiniteDimensional ℂ H] (hRP : Commute R P)
    {C : Dual ℂ H →ₗ[ℂ] Dual ℂ H →ₗ[ℂ] ℂ} (hC : C.SeparatingLeft)
    (hR : ∀ φ ψ, C (R.dualMap φ) ψ = C φ (R.dualMap ψ))
    (hP : ∀ φ ψ, C (P.dualMap φ) ψ = C φ (P.dualMap ψ))
    (h1 : finrank ℂ (topEigenspace R P g) ≤ 1) {φ : Dual ℂ H}
    (hφ : φ ∈ topEigenspace R.dualMap P.dualMap g) (h0 : φ ≠ 0) : C φ φ ≠ 0 := by
  obtain ⟨X, Y, -, -, hTC, hT'⟩ := exists_ker_range hRP g
  obtain ⟨v, hv⟩ := (evalEquiv ℂ H).surjective (C φ)
  have hvT : v ∈ topEigenspace R P g := by
    refine (apply_mem_topEigenspace_iff (evalEquiv ℂ H) (R' := R.dualMap.dualMap)
      (P' := P.dualMap.dualMap) (fun _ => rfl) (fun _ => rfl) g v).1 ?_
    rw [hv]
    exact mem_topEigenspace_dualMap C hR hP hφ
  have hv0 : v ≠ 0 := fun h => h0 (hC φ fun ψ => by rw [← hv, h, map_zero]; rfl)
  rw [← hv]
  refine fun h => h0 (LinearMap.ker_eq_top.1 (eq_top_iff.2 (hTC.sup_eq_top.symm.le.trans
    (sup_le (fun x hx => ?_) ((hT' φ).1 hφ)))))
  have h2 : finrank ℂ (topEigenspace R P g) = 1 :=
    h1.antisymm (Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨v, hvT, hv0⟩))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h2 (x := ⟨v, hvT⟩)
    (fun h => hv0 (congrArg Subtype.val h)) ⟨x, hx⟩
  obtain rfl : c • v = x := congrArg Subtype.val hc
  exact (map_smul φ c v).trans (smul_eq_zero_of_right c h)

end FurtherProofs.InstantonKnot

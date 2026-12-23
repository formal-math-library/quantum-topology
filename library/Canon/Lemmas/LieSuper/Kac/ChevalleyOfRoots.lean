/-
Chevalley generators from a system of simple roots.
-/
import Canon.Lemmas.LieSuper.Kac.WeightPairing
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Chevalley generators from simple roots

Let `H` be a Cartan subspace of a finite-dimensional Lie superalgebra `g` with trivial centre,
metrized by `B`, with one-dimensional root spaces and non-vanishing brackets of root vectors.  A
family `α` of roots such that no difference of two members is a root, such that the matrix of
the pairings of the members is invertible, and such that every root or its opposite is reached
from the family by adding members of the family step by step, gives Chevalley generators of `g`:
root vectors `e i` of `α i` and `f i` of `-α i` that form a `LieSuperalgebraB.CartanDatum` whose
matrix is the matrix of the pairings with rescaled rows.

## Main definitions and statements

* `LieSuperalgebraB.IsReached Δ α β`: `β` is obtained from a member of the family `α` by adding
  members of the family one after the other, every partial sum being in `Δ`.
* `LieSuperalgebraB.IsReached.of_height`: reaching all elements of positive height for an
  additive height function.
* `LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isReached`: the Chevalley generators.
* `LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isReached_of_eq_smul`: the same when
  the matrix of the pairings is a non-zero multiple of a given matrix.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- The elements reached from a family `α` by adding members of the family without leaving the
set `Δ`: the members of the family, and `γ + α i` for `γ` reached and `γ + α i` in `Δ`. -/
inductive IsReached {V : Type*} [Add V] {ι : Type*} (Δ : Set V) (α : ι → V) : V → Prop
  | base (i : ι) : IsReached Δ α (α i)
  | add (i : ι) {γ : V} : IsReached Δ α γ → γ + α i ∈ Δ → IsReached Δ α (γ + α i)

/-- An element reached from a family in `Δ` lies in `Δ`. -/
theorem IsReached.mem {V : Type*} [Add V] {ι : Type*} {Δ : Set V} {α : ι → V}
    (hα : ∀ i, α i ∈ Δ) {β : V} (hβ : IsReached Δ α β) : β ∈ Δ := by
  induction hβ with
  | base i => exact hα i
  | add i _ hmem _ => exact hmem

/-- An element reached from a family of vectors lies in the span of the family. -/
theorem IsReached.mem_span {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} {Δ : Set V}
    {α : ι → V} {β : V} (hβ : IsReached Δ α β) : β ∈ Submodule.span K (Set.range α) := by
  induction hβ with
  | base i => exact Submodule.subset_span ⟨i, rfl⟩
  | add i _ _ ih => exact Submodule.add_mem _ ih (Submodule.subset_span ⟨i, rfl⟩)

/-- An additive map that sends `Δ` into `Δ'` carries the elements reached from a family `α` in
`Δ` to elements reached from the image of the family in `Δ'`. -/
theorem IsReached.map {V W F : Type*} [Add V] [Add W] [FunLike F V W] [AddHomClass F V W]
    {ι : Type*} {Δ : Set V} {α : ι → V} (f : F) {Δ' : Set W} (hΔ : ∀ γ ∈ Δ, f γ ∈ Δ') {β : V}
    (hβ : IsReached Δ α β) : IsReached Δ' (fun i => f (α i)) (f β) := by
  induction hβ with
  | base i => exact IsReached.base i
  | add i _ hmem ih =>
    rw [map_add]
    refine IsReached.add i ih ?_
    rw [← map_add]
    exact hΔ _ hmem

/-- **Reaching by heights.**  Let `ht` be an additive function with values in an ordered group
that is positive on the family `α`, and let `Δ` be finite.  If from every element of `Δ` of
positive height that is not in the family one can subtract a member of the family and stay in
`Δ` at positive height, then every element of `Δ` of positive height is reached from the
family. -/
theorem IsReached.of_height {V A : Type*} [AddCommGroup V] [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] {ι : Type*} {Δ : Set V} (hfin : Δ.Finite) {α : ι → V} (ht : V →+ A)
    (hα : ∀ i, 0 < ht (α i))
    (hstep : ∀ β ∈ Δ, 0 < ht β → (∃ i, β = α i) ∨ ∃ i, β - α i ∈ Δ ∧ 0 < ht (β - α i))
    {β : V} (hβ : β ∈ Δ) (hpos : 0 < ht β) : IsReached Δ α β := by
  have key : ∀ n : ℕ, ∀ β ∈ Δ, 0 < ht β → {γ | γ ∈ Δ ∧ ht γ < ht β}.ncard < n →
      IsReached Δ α β := by
    intro n
    induction n with
    | zero => exact fun β _ _ hlt => absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro β hβ hpos hle
      rcases hstep β hβ hpos with ⟨i, rfl⟩ | ⟨i, hmem, hpos'⟩
      · exact IsReached.base i
      · have hlt : ht (β - α i) < ht β := by
          rw [map_sub]
          exact sub_lt_self _ (hα i)
        have hfin' : {γ | γ ∈ Δ ∧ ht γ < ht β}.Finite := hfin.subset fun γ hγ => hγ.1
        have hss : {γ | γ ∈ Δ ∧ ht γ < ht (β - α i)} ⊂ {γ | γ ∈ Δ ∧ ht γ < ht β} := by
          refine ⟨fun γ hγ => ⟨hγ.1, hγ.2.trans hlt⟩, fun hcon => ?_⟩
          exact lt_irrefl _ (hcon ⟨hmem, hlt⟩).2
        have h1 : {γ | γ ∈ Δ ∧ ht γ < ht (β - α i)}.ncard < n :=
          (Set.ncard_lt_ncard hss hfin').trans_le (Nat.lt_succ_iff.mp hle)
        have h3 := IsReached.add i (ih _ hmem hpos' h1) (by rw [sub_add_cancel]; exact hβ)
        rwa [sub_add_cancel] at h3
  exact key _ β hβ hpos (Nat.lt_succ_self _)

/-- With a height function as in `IsReached.of_height` that does not vanish on the finite
symmetric set `Δ`, every element of `Δ` or its opposite is reached from the family. -/
theorem IsReached.or_neg_of_height {V A : Type*} [AddCommGroup V] [AddCommGroup A]
    [LinearOrder A] [IsOrderedAddMonoid A] {ι : Type*} {Δ : Set V} (hfin : Δ.Finite)
    {α : ι → V} (ht : V →+ A) (hα : ∀ i, 0 < ht (α i))
    (hstep : ∀ β ∈ Δ, 0 < ht β → (∃ i, β = α i) ∨ ∃ i, β - α i ∈ Δ ∧ 0 < ht (β - α i))
    (hne : ∀ β ∈ Δ, ht β ≠ 0) (hneg : ∀ β ∈ Δ, -β ∈ Δ) {β : V} (hβ : β ∈ Δ) :
    IsReached Δ α β ∨ IsReached Δ α (-β) := by
  rcases lt_or_gt_of_ne (hne β hβ) with hlt | hgt
  · refine Or.inr (IsReached.of_height hfin ht hα hstep (hneg β hβ) ?_)
    rw [map_neg]
    exact neg_pos.mpr hlt
  · exact Or.inl (IsReached.of_height hfin ht hα hstep hβ hgt)

/-- The matrix of Chevalley generators is a rescaling of the rows of the matrix `G` if it is one
of a non-zero multiple of `G`. -/
theorem CartanDatum.HasGram.of_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : g.CartanDatum ι} {G : Matrix ι ι K} {p : ι → ZMod 2} {s : K} (hs : s ≠ 0)
    (hd : d.HasGram (s • G) p) : d.HasGram G p := by
  obtain ⟨hp, c, hc, hA⟩ := hd
  refine ⟨hp, fun i => c i * s, fun i => mul_ne_zero (hc i) hs, fun i j => ?_⟩
  rw [hA, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- **Chevalley generators from simple roots.**  Let `H` be a Cartan subspace of a
finite-dimensional Lie superalgebra with trivial centre, metrized by `B`, whose root spaces are
lines and in which root vectors of `a` and `b` do not commute when `a + b` is a root.
Let `α` be a family of roots with parities `p` such that no `α i - α j` is a weight, the matrix
of the pairings `(α i, α j)` is invertible, and every root or its opposite is reached from the
family.  Then there are Chevalley generators with parities `p` whose matrix is the matrix of the
pairings with rescaled rows. -/
theorem IsCartanSubspace.exists_cartanDatum_of_isReached [FiniteDimensional K L]
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    (hbr : ∀ a b : Module.Dual K H, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → g.weightSpace H (a + b) ≠ ⊥ →
      ∀ x ∈ g.weightSpace H a, x ≠ 0 → ∀ y ∈ g.weightSpace H b, y ≠ 0 → g.bracket x y ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Module.Dual K H) (p : ι → ZMod 2)
    (hα : ∀ i, g.weightSpace H (α i) ⊓ g.part (p i) ≠ ⊥)
    (hdiff : ∀ i j, i ≠ j → g.weightSpace H (α i - α j) = ⊥)
    (hdet : (Matrix.of fun i j => weightForm B H (α i) (α j)).det ≠ 0)
    (hreach : ∀ β : Module.Dual K H, β ≠ 0 → g.weightSpace H β ≠ ⊥ →
      IsReached {γ | γ ≠ 0 ∧ g.weightSpace H γ ≠ ⊥} α β ∨
        IsReached {γ | γ ≠ 0 ∧ g.weightSpace H γ ≠ ⊥} α (-β)) :
    ∃ d : g.CartanDatum ι, d.HasGram (Matrix.of fun i j => weightForm B H (α i) (α j)) p := by
  classical
  set Δ : Set (Module.Dual K H) := {γ | γ ≠ 0 ∧ g.weightSpace H γ ≠ ⊥} with hΔ
  -- the simple roots are not zero
  have hα0 : ∀ i, α i ≠ 0 := by
    intro i h0
    refine hdet (Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_)
    rw [Matrix.of_apply, weightForm, h0, (hH.coweight_eq_zero_iff h).mpr rfl, map_zero]
  -- the root vectors
  have he : ∀ i, ∃ e : L, e ∈ g.weightSpace H (α i) ∧ e ∈ g.part (p i) ∧ e ≠ 0 := fun i => by
    obtain ⟨e, he, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hα i)
    exact ⟨e, he.1, he.2, hne⟩
  choose e hew hep hene using he
  have hf : ∀ i, ∃ f : L, f ∈ g.weightSpace H (-α i) ∧ f ∈ g.part (p i) ∧ B (e i) f ≠ 0 :=
    fun i => hH.exists_form_ne_zero_of_mem_part h (hew i) (hep i) (hene i)
  choose f hfw hfp hef using hf
  have hfne : ∀ i, f i ≠ 0 := fun i h0 => hef i (by rw [h0, map_zero])
  have hαΔ : ∀ i, α i ∈ Δ := fun i =>
    ⟨hα0 i, fun hbot => hene i ((Submodule.eq_bot_iff _).mp hbot _ (hew i))⟩
  have hef' : ∀ i, g.bracket (e i) (f i) = B (e i) (f i) • (coweight B H (α i) : L) :=
    fun i => hH.bracket_eq_form_smul_coweight h (hew i) (hfw i)
  -- the opposite of a root is a root
  have hneg : ∀ γ : Module.Dual K H, g.weightSpace H γ ≠ ⊥ → g.weightSpace H (-γ) ≠ ⊥ := by
    intro γ hγ hbot
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ
    obtain ⟨w, hw, hyw⟩ := hH.exists_form_ne_zero h hy hy0
    rw [(Submodule.eq_bot_iff _).mp hbot w hw, map_zero] at hyw
    exact hyw rfl
  -- the subspace generated
  set S : Submodule K L := g.lieSpan (Set.range e ∪ Set.range f) with hS
  have heS : ∀ i, e i ∈ S := fun i => g.subset_lieSpan _ (Or.inl ⟨i, rfl⟩)
  have hfS : ∀ i, f i ∈ S := fun i => g.subset_lieSpan _ (Or.inr ⟨i, rfl⟩)
  have hebr : ∀ i, ∀ y ∈ S, g.bracket (e i) y ∈ S := fun i y hy =>
    g.bracket_mem_lieSpan (Or.inl ⟨i, rfl⟩) hy
  have hfbr : ∀ i, ∀ y ∈ S, g.bracket (f i) y ∈ S := fun i y hy =>
    g.bracket_mem_lieSpan (Or.inr ⟨i, rfl⟩) hy
  -- the root spaces of the reached roots and of their opposites are generated
  have hroot : ∀ γ : Module.Dual K H, IsReached Δ α γ →
      g.weightSpace H γ ≤ S ∧ g.weightSpace H (-γ) ≤ S := by
    intro γ hγ
    induction hγ with
    | base i =>
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · obtain ⟨k, rfl⟩ := hone (α i) (hα0 i) (e i) (hew i) (hene i) w hw
        exact S.smul_mem k (heS i)
      · obtain ⟨k, rfl⟩ := hone (-α i) (neg_ne_zero.mpr (hα0 i)) (f i) (hfw i) (hfne i) w hw
        exact S.smul_mem k (hfS i)
    | @add i γ hγ hmem ih =>
      have hγΔ : γ ∈ Δ := hγ.mem hαΔ
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγΔ.2
      obtain ⟨y', hy', hy0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hneg γ hγΔ.2)
      have hsum : α i + γ ≠ 0 := by rw [add_comm]; exact hmem.1
      have hsumw : g.weightSpace H (α i + γ) ≠ ⊥ := by rw [add_comm]; exact hmem.2
      have hsum' : -α i + -γ ≠ 0 := by
        rw [← neg_add, neg_ne_zero]
        exact hsum
      have hsumw' : g.weightSpace H (-α i + -γ) ≠ ⊥ := by
        rw [← neg_add]
        exact hneg _ hsumw
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · have hx : g.bracket (e i) y ∈ g.weightSpace H (γ + α i) := by
          rw [add_comm]
          exact g.bracket_mem_weightSpace hH.le_part_zero (hew i) hy
        obtain ⟨k, rfl⟩ := hone (γ + α i) hmem.1 _ hx
          (hbr (α i) γ (hα0 i) hγΔ.1 hsum hsumw (e i) (hew i) (hene i) y hy hy0) w hw
        exact S.smul_mem k (hebr i y (ih.1 hy))
      · have hx : g.bracket (f i) y' ∈ g.weightSpace H (-(γ + α i)) := by
          rw [neg_add_rev]
          exact g.bracket_mem_weightSpace hH.le_part_zero (hfw i) hy'
        obtain ⟨k, rfl⟩ := hone (-(γ + α i)) (neg_ne_zero.mpr hmem.1) _ hx
          (hbr (-α i) (-γ) (neg_ne_zero.mpr (hα0 i)) (neg_ne_zero.mpr hγΔ.1) hsum' hsumw'
            (f i) (hfw i) (hfne i) y' hy' hy0') w hw
        exact S.smul_mem k (hfbr i y' (ih.2 hy'))
  -- the simple roots span the dual of the Cartan subspace
  have hspan : Submodule.span K (Set.range α) = ⊤ := by
    have hco : (Submodule.span K (Set.range α)).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      rw [Submodule.mem_dualCoannihilator] at hx
      refine hH.eq_zero_of_forall_weight_eq_zero hz fun β hβ => ?_
      by_cases hβ0 : β = 0
      · rw [hβ0, LinearMap.zero_apply]
      · rcases hreach β hβ0 hβ with hr | hr
        · exact hx β hr.mem_span
        · have h1 := hx (-β) hr.mem_span
          rwa [LinearMap.neg_apply, neg_eq_zero] at h1
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span K (Set.range α)), hco, Submodule.dualAnnihilator_bot]
  -- the Cartan subspace is generated
  have hHS : H ≤ S := by
    intro x hx
    let cw : Module.Dual K H →ₗ[K] H :=
      { toFun := coweight B H
        map_add' := hH.coweight_add h
        map_smul' := hH.coweight_smul h }
    have hx' : (⟨x, hx⟩ : H) = cw (B.restrict H ⟨x, hx⟩) := hH.eq_coweight h fun y => rfl
    have hmem : B.restrict H ⟨x, hx⟩ ∈ Submodule.span K (Set.range α) := by
      rw [hspan]
      exact Submodule.mem_top
    have hx'' : x = H.subtype (cw (B.restrict H ⟨x, hx⟩)) := by
      rw [← hx']
      rfl
    rw [hx'']
    refine Submodule.span_induction (p := fun φ _ => H.subtype (cw φ) ∈ S) ?_ ?_ ?_ ?_ hmem
    · rintro φ ⟨i, rfl⟩
      have h1 : g.bracket (e i) (f i) ∈ S := hebr i _ (hfS i)
      rw [hef' i] at h1
      have h2 := S.smul_mem (B (e i) (f i))⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ (hef i), one_smul] at h2
    · rw [map_zero, map_zero]
      exact S.zero_mem
    · intro φ ψ _ _ hφ hψ
      rw [map_add, map_add]
      exact S.add_mem hφ hψ
    · intro a φ _ hφ
      rw [map_smul, map_smul]
      exact S.smul_mem a hφ
  -- everything is generated
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← hH.iSup_weightSpace]
    refine iSup_le fun β => ?_
    by_cases hβ0 : β = 0
    · rw [hβ0, hH.weightSpace_zero]
      exact hHS
    · by_cases hβ : g.weightSpace H β = ⊥
      · rw [hβ]
        exact bot_le
      · rcases hreach β hβ0 hβ with hr | hr
        · exact (hroot β hr).1
        · have h1 := (hroot (-β) hr).2
          rwa [neg_neg] at h1
  -- the matrix
  set c : ι → K := fun i => B (e i) (f i) with hc
  set A : Matrix ι ι K := Matrix.of fun i j => c i * weightForm B H (α i) (α j) with hA
  have hAij : ∀ i j, A i j = c i * weightForm B H (α i) (α j) := fun i j => rfl
  have hAdet : A.det ≠ 0 := by
    have h1 : A = Matrix.diagonal c * Matrix.of fun i j => weightForm B H (α i) (α j) := by
      ext i j
      rw [Matrix.diagonal_mul, hAij, Matrix.of_apply]
    rw [h1, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hef i) hdet
  have hhe : ∀ i j, g.bracket (c i • (coweight B H (α i) : L)) (e j) = A i j • e j := by
    intro i j
    rw [map_smul, LinearMap.smul_apply, hew j (coweight B H (α i)), smul_smul, hAij]
    rfl
  have hhf : ∀ i j, g.bracket (c i • (coweight B H (α i) : L)) (f j) = -A i j • f j := by
    intro i j
    rw [map_smul, LinearMap.smul_apply, hfw j (coweight B H (α i)), smul_smul, hAij,
      LinearMap.neg_apply, mul_neg]
    rfl
  refine ⟨{ A := A
            p := p
            h := fun i => c i • (coweight B H (α i) : L)
            e := e
            f := f
            e_mem := hep
            f_mem := hfp
            bracket_e_f := hef'
            bracket_e_f_ne := fun i j hij => ?_
            bracket_h_h := fun i j => hH.bracket_eq_zero _ (H.smul_mem _ (coweight B H (α i)).2)
              _ (H.smul_mem _ (coweight B H (α j)).2)
            bracket_h_e := hhe
            bracket_h_f := hhf
            linearIndependent_h := ?_
            det_ne_zero := hAdet
            lieSpan_eq_top := htop }, rfl, c, hef, fun i j => hAij i j⟩
  · have h1 := g.bracket_mem_weightSpace hH.le_part_zero (hew i) (hfw j)
    rw [← sub_eq_add_neg, hdiff i j hij, Submodule.mem_bot] at h1
    exact h1
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    have h1 : Matrix.vecMul a A = 0 := by
      ext j
      have h2 : g.bracket (∑ i, a i • c i • (coweight B H (α i) : L)) (e j) = 0 := by
        rw [ha, map_zero, LinearMap.zero_apply]
      rw [map_sum, LinearMap.sum_apply] at h2
      simp only [map_smul, LinearMap.smul_apply] at h2
      have h3 : ∑ i, a i • A i j • e j = 0 := by
        rw [← h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hhe i j, map_smul, LinearMap.smul_apply]
      simp only [smul_smul, ← Finset.sum_smul] at h3
      rw [Pi.zero_apply, Matrix.vecMul, dotProduct]
      exact (smul_eq_zero.mp h3).resolve_right (hene j)
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hAdet h1) i

/-- **Chevalley generators from simple roots**, when the matrix of the pairings of the simple
roots is a non-zero multiple `s • G` of an invertible matrix `G`: there are Chevalley generators
whose matrix is `G` with rescaled rows. -/
theorem IsCartanSubspace.exists_cartanDatum_of_isReached_of_eq_smul [FiniteDimensional K L]
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    (hbr : ∀ a b : Module.Dual K H, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → g.weightSpace H (a + b) ≠ ⊥ →
      ∀ x ∈ g.weightSpace H a, x ≠ 0 → ∀ y ∈ g.weightSpace H b, y ≠ 0 → g.bracket x y ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Module.Dual K H) (p : ι → ZMod 2)
    (hα : ∀ i, g.weightSpace H (α i) ⊓ g.part (p i) ≠ ⊥)
    (hdiff : ∀ i j, i ≠ j → g.weightSpace H (α i - α j) = ⊥)
    {G : Matrix ι ι K} {s : K} (hs : s ≠ 0) (hG : G.det ≠ 0)
    (hgram : ∀ i j, weightForm B H (α i) (α j) = s * G i j)
    (hreach : ∀ β : Module.Dual K H, β ≠ 0 → g.weightSpace H β ≠ ⊥ →
      IsReached {γ | γ ≠ 0 ∧ g.weightSpace H γ ≠ ⊥} α β ∨
        IsReached {γ | γ ≠ 0 ∧ g.weightSpace H γ ≠ ⊥} α (-β)) :
    ∃ d : g.CartanDatum ι, d.HasGram G p := by
  have h1 : (Matrix.of fun i j => weightForm B H (α i) (α j)) = s • G := by
    ext i j
    rw [Matrix.of_apply, hgram, Matrix.smul_apply, smul_eq_mul]
  have hdet : (Matrix.of fun i j => weightForm B H (α i) (α j)).det ≠ 0 := by
    rw [h1, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hs) hG
  obtain ⟨d, hd⟩ := hH.exists_cartanDatum_of_isReached h hz hone hbr α p hα hdiff hdet hreach
  rw [h1] at hd
  exact ⟨d, hd.of_smul hs⟩

end LieSuperalgebraB

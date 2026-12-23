/-
Coherent sheaves on the spaces of flags of ideals: sections on smaller charts are fractions.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.GradedSections

/-!
# Fractions in coherent sheaves

A smaller chart is the locus in the larger one where some functions are invertible.  So a section of
a coherent sheaf on the smaller chart is a fraction of a section on the larger one, and a section on
the larger chart that vanishes on the smaller one is killed by such a function.

## Main definitions and results

* `Supplements.HilbertKTheory.InvertibleOn k B`: `k` is the multiplication with a function that is
  invertible on `B`.
* `Supplements.HilbertKTheory.IsCoherent.exists_eq`,
  `Supplements.HilbertKTheory.IsCoherent.exists_map_eq_zero`: the two properties.
* `Supplements.HilbertKTheory.isCoherent_of`: coherence in terms of them.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {A A' A'' B C : Site s}

/-- The restriction to a smaller chart, after multiplication with a function. -/
def homOf (h : A.chart ⊆ B.chart) {w : ℤ × ℤ} {f : Functions B.chart} (hf : f ∈ piece B.chart w)
    (hw : B.weight - A.weight = w) : A ⟶ B :=
  Hom.mk h f (hw ▸ hf)

@[simp]
theorem homOf_fn (h : A.chart ⊆ B.chart) {w : ℤ × ℤ} {f : Functions B.chart}
    (hf : f ∈ piece B.chart w) (hw : B.weight - A.weight = w) : Hom.fn (homOf h hf hw) = f :=
  rfl

/-- The restriction to a smaller chart, without change of the weight. -/
def restrict (h : A.chart ⊆ B.chart) (hw : A.weight = B.weight) : A ⟶ B :=
  homOf h one_mem_piece (by rw [hw, sub_self])

@[simp]
theorem restrict_fn (h : A.chart ⊆ B.chart) (hw : A.weight = B.weight) :
    Hom.fn (restrict h hw) = 1 :=
  rfl

/-- Multiplication with a function on a chart that is invertible on the smaller chart `B`. -/
def InvertibleOn (k : A ⟶ A') (B : Site s) : Prop :=
  A'.chart ⊆ A.chart ∧ ∃ h : A'.chart ⊆ B.chart, IsUnit (res h (Hom.fn k))

theorem InvertibleOn.comp {k : A ⟶ A'} {k' : A' ⟶ A''} (h : InvertibleOn k B)
    (h' : InvertibleOn k' B) : InvertibleOn (k ≫ k') B := by
  obtain ⟨hA, hB, hu⟩ := h
  obtain ⟨hA', hB', hu'⟩ := h'
  refine ⟨hA'.trans hA, hB', ?_⟩
  rw [comp_fn, map_mul, res_res]
  exact hu.mul hu'

/-- A multiplication as one between the sites over one chart. -/
theorem InvertibleOn.exists_mulHom {k : A ⟶ A'} (h : InvertibleOn k B) (hB : A.chart ⊆ B.chart) :
    ∃ (v : ℤ × ℤ) (u : Functions A.chart) (hu : u ∈ piece A.chart v) (j : A' ⟶ A.up v),
      k ≫ j = mulHom A hu ∧ IsUnit (res hB u) := by
  obtain ⟨hA, hC, hk⟩ := h
  refine ⟨A'.weight - A.weight, res hA (Hom.fn k), res_mem_piece _ (Hom.mem k),
    homOf (B := A.up _) hA one_mem_piece ?_, ?_, ?_⟩
  · show A.weight + (A'.weight - A.weight) - A'.weight = 0
    abel
  · exact hom_ext (mul_one _)
  · rw [res_res]
    exact hk

/-- The inverse of a homogeneous function is homogeneous. -/
theorem mem_piece_of_mul_eq_one {M : Finset (Finset (ℕ × ℕ))} {v : ℤ × ℤ} {u u' : Functions M}
    (hu : u ∈ piece M v) (h : u * u' = 1) : u' ∈ piece M (-v) := fun τ => by
  have h1 := congrArg (scale (subset_refl M) τ) h
  rw [map_mul, map_one, hu τ] at h1
  have h2 : (character τ (-v) : ℂ) * character τ v = 1 := by
    rw [← Units.val_mul, ← character_add, neg_add_cancel, character_zero, Units.val_one]
  calc scale (subset_refl M) τ u' = u * u' * scale (subset_refl M) τ u' := by rw [h, one_mul]
    _ = (character τ (-v) : ℂ) • u' * ((character τ v : ℂ) • u * scale (subset_refl M) τ u') := by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, h2, one_smul]
      ring
    _ = (character τ (-v) : ℂ) • u' := by rw [h1, mul_one]

/-- Multiplication with an invertible function is injective. -/
theorem InvertibleOn.eq_zero {F : Site s ⥤ ModuleCat.{0} ℂ} {k : A ⟶ A'} (h : InvertibleOn k A)
    {x : F.obj A} (hx : F.map k x = 0) : x = 0 := by
  obtain ⟨hA, hA', hu⟩ := h
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  let l : A' ⟶ A := homOf hA' (mem_piece_of_mul_eq_one (res_mem_piece hA' (Hom.mem k)) hu')
    (neg_sub _ _).symm
  have h1 : k ≫ l = 𝟙 A := hom_ext hu'
  have h2 := map_map k l x
  rw [h1, F.map_id, hx, map_zero] at h2
  exact h2.symm

/-- A map and a multiplication fit into a square. -/
theorem InvertibleOn.exists_square {k : A ⟶ A'} (h : InvertibleOn k C) (f : A ⟶ B) :
    ∃ (w : ℤ × ℤ) (f' : A' ⟶ B.up w) (g : B ⟶ B.up w), k ≫ f' = f ≫ g ∧
      Hom.fn f' = Hom.fn f ∧ (B.chart ⊆ C.chart → InvertibleOn g C) := by
  obtain ⟨hA, hC, hk⟩ := h
  have hB : A'.chart ⊆ B.chart := hA.trans (Hom.le f)
  refine ⟨A'.weight - A.weight, homOf (B := B.up _) hB (Hom.mem f) ?_,
    homOf (B := B.up _) (subset_refl _) (res_mem_piece hB (Hom.mem k)) ?_, ?_, ?_,
    fun hBC => ⟨subset_refl _, hBC, ?_⟩⟩
  · show B.weight + (A'.weight - A.weight) - A'.weight = _
    abel
  · show B.weight + (A'.weight - A.weight) - B.weight = _
    abel
  · refine hom_ext ?_
    rw [comp_fn, comp_fn, homOf_fn, homOf_fn, mul_comm]
    exact congrArg (· * _) (res_self _ _).symm
  · exact homOf_fn _ _ _
  · rw [homOf_fn]
    erw [res_res]
    exact hk

/-- Two multiplications have a common multiple. -/
theorem InvertibleOn.exists_common {k : A ⟶ A'} {k' : A ⟶ A''} (h : InvertibleOn k B)
    (h' : InvertibleOn k' B) :
    ∃ (C : Site s) (l : A' ⟶ C) (l' : A'' ⟶ C), k ≫ l = k' ≫ l' ∧ InvertibleOn l B ∧
      InvertibleOn l' B := by
  obtain ⟨w, l, l', h1, h2, h3⟩ := h.exists_square k'
  refine ⟨_, l, l', h1, ?_, h3 h'.2.1⟩
  obtain ⟨hA', hC', hk'⟩ := h'
  refine ⟨hA'.trans (Hom.le k), hC', ?_⟩
  rw [h2]
  exact hk'


section Coherent

variable {F : Site s ⥤ ModuleCat.{0} ℂ}

/-- A map with the function one shifts nothing. -/
theorem one_mem_piece_neg {M : Finset (Finset (ℕ × ℕ))} {w : ℤ × ℤ}
    (h : (1 : Functions M) ∈ piece M w) : (1 : Functions M) ∈ piece M (-w) := fun τ => by
  have h1 := congrArg ((character τ (-w) : ℂ) • ·) (h τ)
  beta_reduce at h1
  rw [map_one, smul_smul, ← Units.val_mul, ← character_add, neg_add_cancel, character_zero,
    Units.val_one, one_smul] at h1
  rw [map_one, h1]

/-- A section on a smaller chart is a fraction of a section on the larger one. -/
theorem IsCoherent.exists_eq (hF : IsCoherent F) {ρ : A ⟶ B} (hρ : Hom.fn ρ = 1) (y : F.obj B) :
    ∃ (A' : Site s) (k : A ⟶ A') (x : F.obj A'), InvertibleOn k B ∧
      ∀ {C : Site s} (f : A' ⟶ C) (g : B ⟶ C), k ≫ f = ρ ≫ g → F.map f x = F.map g y := by
  obtain ⟨v, u, hu, x, hunit, hx⟩ := hF.exists_fraction ρ hρ y
  have hAB : A.chart ⊆ B.chart := Hom.le ρ
  refine ⟨A.up v, mulHom A hu, x, ⟨subset_refl _, hAB, hunit⟩, fun {C} f g h => ?_⟩
  have hBC : B.chart ⊆ C.chart := Hom.le g
  have h1 : (1 : Functions C.chart) ∈ piece C.chart (B.weight - A.weight) := by
    have h2 := Hom.mem ρ
    rw [hρ] at h2
    simpa using res_mem_piece hBC h2
  have h3 := mul_mem_piece (Hom.mem f) (one_mem_piece_neg h1)
  rw [mul_one] at h3
  have hfn := congrArg Hom.fn h
  rw [comp_fn, comp_fn, hρ, map_one, one_mul] at hfn
  have h4 : Hom.up ρ v ≫ homOf (A := B.up v) hBC h3 (by
      show C.weight - (B.weight + v) = C.weight - (A.weight + v) + -(B.weight - A.weight)
      abel) = f := hom_ext (by rw [comp_fn, homOf_fn, up_fn, hρ, map_one, one_mul])
  have h5 : mulHom B (res_mem_piece (Hom.le ρ) hu) ≫ homOf (A := B.up v) hBC h3 (by
      show C.weight - (B.weight + v) = C.weight - (A.weight + v) + -(B.weight - A.weight)
      abel) = g := hom_ext (by
    rw [comp_fn, homOf_fn, ← hfn]
    exact congrArg (· * _) (res_res _ _ _))
  rw [← h4, ← map_map, hx, map_map, h5]

/-- A section that vanishes on a smaller chart is killed by an invertible function. -/
theorem IsCoherent.exists_map_eq_zero (hF : IsCoherent F) {ρ : A ⟶ B} (hρ : Hom.fn ρ = 1)
    {x : F.obj A} (hx : F.map ρ x = 0) :
    ∃ (A' : Site s) (k : A ⟶ A'), InvertibleOn k B ∧ F.map k x = 0 := by
  obtain ⟨v, u, hu, hunit, h⟩ := hF.exists_annihilator ρ hρ x hx
  have hAB : A.chart ⊆ B.chart := Hom.le ρ
  exact ⟨A.up v, mulHom A hu, ⟨subset_refl _, hAB, hunit⟩, h⟩

/-- Coherence from fractions in any form. -/
theorem isCoherent_of
    (linear : ∀ {A B : Site s} (c : ℂ) (f g h : A ⟶ B), Hom.fn h = c • Hom.fn f + Hom.fn g →
      F.map h = c • F.map f + F.map g)
    (exists_eq : ∀ {A B : Site s} (ρ : A ⟶ B), Hom.fn ρ = 1 → ∀ y : F.obj B,
      ∃ (A' : Site s) (k : A ⟶ A') (x : F.obj A'), InvertibleOn k B ∧
        ∀ {C : Site s} (f : A' ⟶ C) (g : B ⟶ C), k ≫ f = ρ ≫ g → F.map f x = F.map g y)
    (exists_map_eq_zero : ∀ {A B : Site s} (ρ : A ⟶ B), Hom.fn ρ = 1 → ∀ x : F.obj A,
      F.map ρ x = 0 → ∃ (A' : Site s) (k : A ⟶ A'), InvertibleOn k B ∧ F.map k x = 0)
    (finite : ∀ A : Site s, ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℤ × ℤ)
      (x : ∀ i, F.obj (A.up (w i))), ∀ (v : ℤ × ℤ) (y : F.obj (A.up v)),
        ∃ f : ∀ i, A.up (w i) ⟶ A.up v, y = ∑ i, F.map (f i) (x i)) : IsCoherent F := by
  refine ⟨linear, fun {A B} ρ hρ y => ?_, fun {A B} ρ hρ x hx => ?_, fun A => ?_⟩
  · obtain ⟨A', k, x, hk, hx⟩ := exists_eq ρ hρ y
    obtain ⟨v, u, hu, j, hj, hunit⟩ := hk.exists_mulHom (Hom.le ρ)
    refine ⟨v, u, hu, F.map j x, hunit, ?_⟩
    rw [map_map]
    refine hx _ _ ?_
    rw [← Category.assoc, hj]
    refine hom_ext ?_
    rw [comp_fn, comp_fn, hρ, map_one, one_mul, up_fn, hρ, mul_one]
    rfl
  · obtain ⟨A', k, hk, h0⟩ := exists_map_eq_zero ρ hρ x hx
    obtain ⟨v, u, hu, j, hj, hunit⟩ := hk.exists_mulHom (Hom.le ρ)
    refine ⟨v, u, hu, hunit, ?_⟩
    rw [← hj, ← map_map, h0, map_zero]
  · obtain ⟨ι, _, w, x, hx⟩ := finite A
    let e := Fintype.equivFin ι
    refine ⟨_, w ∘ e.symm, fun i => x (e.symm i), fun v y => ?_⟩
    obtain ⟨f, rfl⟩ := hx v y
    exact ⟨fun i => f (e.symm i), (Equiv.sum_comp e.symm _).symm⟩

end Coherent

end Supplements.HilbertKTheory

end

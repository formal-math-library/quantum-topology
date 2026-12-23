/-
The cells of the flags of a gluing of tetrahedra are its simplices.
-/
import Canon.Published2.GluingFlag.Basic
import Canon.Topology.ThreeManifold.IdealTriangulation
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# Cells of flags and simplices of a gluing

Two flags lie in one cell of dimension `0`, `1`, `2` or `3` exactly when they have the same vertex,
edge, triangle or tetrahedron in the glued complex.
-/

namespace Published2.GluingFlag

universe u

open Equiv

variable {τ : Type u} (g : TetrahedralGluing τ) {J : Set (Fin 4)}

/-- The cell of a flag. -/
def Cell.mk (J : Set (Fin 4)) (F : Flag τ) : Cell g J := Quotient.mk _ F

variable {g}

/-- Every cell is the cell of a flag. -/
theorem Cell.exists_mk (c : Cell g J) : ∃ F, Cell.mk g J F = c := Quotient.exists_rep c

/-- An involution numbered in `J` does not change the cell of a flag. -/
theorem Cell.mk_adjacent {j : Fin 4} (hj : j ∈ J) (F : Flag τ) :
    Cell.mk g J (adjacent g j F) = Cell.mk g J F :=
  Quotient.sound ⟨⟨_, Subgroup.subset_closure ⟨j, hj, rfl⟩⟩, rfl⟩

/-- A function that is constant along the involutions numbered in `J` is constant on the cells. -/
theorem eq_of_mk_eq {α : Type*} {f : Flag τ → α} (hf : ∀ j ∈ J, ∀ F, f (adjacent g j F) = f F)
    {F F' : Flag τ} (h : Cell.mk g J F = Cell.mk g J F') : f F = f F' := by
  obtain ⟨⟨π, hπ⟩, rfl⟩ := Quotient.exact h
  suffices ∀ F, f (π F) = f F from this F'
  clear h
  induction hπ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact hf j hj
  | one => exact fun _ => rfl
  | mul x y _ _ hx hy => exact fun F => (hx (y F)).trans (hy F)
  | inv x _ hx => exact fun F => by simpa using (hx (x⁻¹ F)).symm

/-- The bijection from the cells to the values of a function on the flags, given that it takes every
value and that it takes the same value on two flags exactly when they lie in one cell. -/
noncomputable def Cell.equiv {α : Type*} (f : Flag τ → α) (hf : Function.Surjective f)
    (h : ∀ {F F'}, f F = f F' ↔ Cell.mk g J F = Cell.mk g J F') : Cell g J ≃ α :=
  Equiv.ofBijective (Quotient.lift f fun _ _ hF => h.2 (Quotient.sound hF))
    ⟨Quotient.ind₂ fun _ _ hF => h.1 hF, fun a => (hf a).imp' (Cell.mk g J) fun _ hF => hF⟩

/-- The involutions with numbers below three exchange neighbouring places. -/
theorem adjacent_of_ne {j : Fin 4} (hj : j ≠ 3) (F : Flag τ) :
    adjacent g j F = (F.1, F.2 * swap j (j + 1)) := if_neg hj

/-- The last involution crosses a triangle. -/
theorem adjacent_three (F : Flag τ) :
    adjacent g 3 F = ((g.partner (F.1, F.2 3)).1, g.vertexMap (F.1, F.2 3) * F.2) := rfl

/-- No involution fixes a flag. -/
theorem adjacent_ne (j : Fin 4) (F : Flag τ) : adjacent g j F ≠ F := by
  by_cases hj : j = 3
  · subst hj
    intro h
    have h2 : g.vertexMap (F.1, F.2 3) (F.2 3) = F.2 3 := congrArg (fun F : Flag τ => F.2 3) h
    exact g.partner_ne (F.1, F.2 3)
      (Prod.ext (congrArg Prod.fst h :) ((g.vertexMap_self (F.1, F.2 3)).symm.trans h2))
  · have key : ∀ j : Fin 4, swap j (j + 1) ≠ 1 := by decide
    rw [adjacent_of_ne hj]
    exact fun h => key j (mul_left_cancel ((congrArg Prod.snd h).trans (mul_one F.2).symm))

/-- The number of pairs that a permutation puts in the wrong order, counted with weights. -/
private def disorder (π : Perm (Fin 4)) : ℕ := ∑ i, (3 - i : Fin 4).val * (π i).val

/-- Induction on the orderings of four vertices: neighbours in the wrong order are exchanged until
all are in order. -/
theorem perm_induction {P : Perm (Fin 4) → Prop} (one : P 1)
    (swap : ∀ π, ∀ j ≠ 3, π (j + 1) < π j → P (π * Equiv.swap j (j + 1)) → P π)
    (π : Perm (Fin 4)) : P π := by
  induction h : disorder π using Nat.strong_induction_on generalizing π with
  | _ n ih =>
    subst h
    have key : ∀ π : Perm (Fin 4), π = 1 ∨ ∃ j : Fin 4, j ≠ 3 ∧ π (j + 1) < π j ∧
        disorder (π * Equiv.swap j (j + 1)) < disorder π := by
      decide
    obtain rfl | ⟨j, hj, hlt, hd⟩ := key π
    · exact one
    · exact swap π j hj hlt (ih _ hd _ rfl)

/-- Exchanging neighbouring places does not change the cell. -/
theorem Cell.mk_swap {j : Fin 4} (hj : j ∈ J) (h3 : j ≠ 3) (t : τ) (σ : Perm (Fin 4)) :
    Cell.mk g J (t, σ * swap j (j + 1)) = Cell.mk g J (t, σ) := by
  rw [← Cell.mk_adjacent hj (t, σ), adjacent_of_ne h3]

/-- Reordering the vertices between the places that the numbers outside `J` separate does not change
the cell. -/
theorem Cell.mk_mul (t : τ) (σ π : Perm (Fin 4)) (h : ∀ i ∉ J, ∀ k ≤ i, π k ≤ i) :
    Cell.mk g J (t, σ * π) = Cell.mk g J (t, σ) := by
  revert h
  induction π using perm_induction with
  | one => exact fun _ => by rw [mul_one]
  | swap π j hj hlt ih =>
    intro h
    have hJ : j ∈ J := by
      by_contra hJ
      have : ∀ (π : Perm (Fin 4)) (j : Fin 4), j ≠ 3 → π (j + 1) < π j → ¬∀ k ≤ j, π k ≤ j := by
        decide
      exact this π j hj hlt (h j hJ)
    rw [← ih fun i hi k hk => h i hi _ ?_, ← mul_assoc, Cell.mk_swap hJ hj]
    have : ∀ i j k : Fin 4, i ≠ j → j ≠ 3 → k ≤ i → swap j (j + 1) k ≤ i := by decide
    exact this i j k (fun hij => hi (hij ▸ hJ)) hj hk

/-- Flags of one tetrahedron with the same vertex lie in one cell of dimension zero. -/
theorem Cell.mk_eq_of_vertex (h1 : 1 ∈ J) (h2 : 2 ∈ J) (t : τ) {σ σ' : Perm (Fin 4)}
    (h : σ 0 = σ' 0) : Cell.mk g J (t, σ) = Cell.mk g J (t, σ') := by
  obtain ⟨π, rfl⟩ : ∃ π, σ = σ' * π := ⟨σ'⁻¹ * σ, by simp⟩
  refine Cell.mk_mul t σ' π fun i hi => ?_
  have key : ∀ π : Perm (Fin 4), π 0 = 0 → ∀ i, i ≠ 1 → i ≠ 2 → ∀ k ≤ i, π k ≤ i := by decide
  exact key π (σ'.injective h) i (fun h => hi (h ▸ h1)) fun h => hi (h ▸ h2)

/-- Flags of one tetrahedron with the same edge lie in one cell of dimension one. -/
theorem Cell.mk_eq_of_edge (h0 : 0 ∈ J) (h2 : 2 ∈ J) (t : τ) {σ σ' : Perm (Fin 4)}
    (h : s(σ 0, σ 1) = s(σ' 0, σ' 1)) : Cell.mk g J (t, σ) = Cell.mk g J (t, σ') := by
  obtain ⟨π, rfl⟩ : ∃ π, σ = σ' * π := ⟨σ'⁻¹ * σ, by simp⟩
  refine Cell.mk_mul t σ' π fun i hi => ?_
  have key : ∀ π : Perm (Fin 4), s(π 0, π 1) = s(0, 1) → ∀ i, i ≠ 0 → i ≠ 2 → ∀ k ≤ i, π k ≤ i := by
    decide
  exact key π (Sym2.map.injective σ'.injective (by simpa using h)) i (fun h => hi (h ▸ h0))
    fun h => hi (h ▸ h2)

/-- Flags of one tetrahedron with the same triangle lie in one cell of dimension two. -/
theorem Cell.mk_eq_of_face (h0 : 0 ∈ J) (h1 : 1 ∈ J) (t : τ) {σ σ' : Perm (Fin 4)}
    (h : σ 3 = σ' 3) : Cell.mk g J (t, σ) = Cell.mk g J (t, σ') := by
  obtain ⟨π, rfl⟩ : ∃ π, σ = σ' * π := ⟨σ'⁻¹ * σ, by simp⟩
  refine Cell.mk_mul t σ' π fun i hi => ?_
  have key : ∀ π : Perm (Fin 4), π 3 = 3 → ∀ i, i ≠ 0 → i ≠ 1 → ∀ k ≤ i, π k ≤ i := by decide
  exact key π (σ'.injective h) i (fun h => hi (h ▸ h0)) fun h => hi (h ▸ h1)

/-- All flags of one tetrahedron lie in one cell of dimension three. -/
theorem Cell.mk_eq_of_tetrahedron (h0 : 0 ∈ J) (h1 : 1 ∈ J) (h2 : 2 ∈ J) (t : τ)
    (σ σ' : Perm (Fin 4)) : Cell.mk g J (t, σ) = Cell.mk g J (t, σ') := by
  obtain ⟨π, rfl⟩ : ∃ π, σ = σ' * π := ⟨σ'⁻¹ * σ, by simp⟩
  refine Cell.mk_mul t σ' π fun i hi k _ => (Fin.le_last _).trans_eq ?_
  have key : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → i ≠ 2 → Fin.last 3 = i := by decide
  exact key i (fun h => hi (h ▸ h0)) (fun h => hi (h ▸ h1)) fun h => hi (h ▸ h2)

/-- A vertex of a triangle is glued to its image on the partner of the triangle. -/
theorem vertex_partner (t : τ) {a b : Fin 4} (hb : b ≠ a) :
    g.vertex (g.partner (t, a)).1 (g.vertexMap (t, a) b) = g.vertex t b := by
  refine (Quot.sound ⟨a, ?_, rfl, fun c => ?_⟩).symm
  · exact Pi.single_eq_of_ne hb.symm 1
  · by_cases hc : c = b
    · subst hc
      simp
    · have : g.vertexMap (t, a) c ≠ g.vertexMap (t, a) b := (g.vertexMap _).injective.ne hc
      simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne this]

/-- Let `p` read off from a flag a datum that determines the cell, and let `r` be a symmetric
relation between such data.  If the involutions numbered in `J` respect the classes of `r`, and
related data belong to flags of one cell, then the classes correspond to the cells. -/
theorem quot_mk_eq_iff {α : Type*} {r : α → α → Prop} {p : Flag τ → α}
    (hp : ∀ F F', p F = p F' → Cell.mk g J F = Cell.mk g J F')
    (hJ : ∀ j ∈ J, ∀ F, Quot.mk r (p (adjacent g j F)) = Quot.mk r (p F))
    (hs : ∀ x y, r x y → r y x)
    (hr : ∀ F y, r (p F) y → ∃ F', p F' = y ∧ Cell.mk g J F' = Cell.mk g J F) {F F' : Flag τ} :
    Quot.mk r (p F) = Quot.mk r (p F') ↔ Cell.mk g J F = Cell.mk g J F' := by
  refine ⟨fun h => ?_, fun h => eq_of_mk_eq (f := fun F => Quot.mk r (p F)) hJ h⟩
  have hsub : ∀ x y, r x y → {c | ∃ F, p F = x ∧ Cell.mk g J F = c} ⊆
      {c | ∃ F, p F = y ∧ Cell.mk g J F = c} := by
    rintro _ y h c ⟨F, rfl, rfl⟩
    exact hr F y h
  have := congrArg (Quot.lift (fun x => {c | ∃ F, p F = x ∧ Cell.mk g J F = c})
    fun x y h => (hsub x y h).antisymm (hsub y x (hs x y h))) h
  obtain ⟨F₁, h₁, h₂⟩ := this.subset ⟨F, rfl, rfl⟩
  exact h₂.symm.trans (hp _ _ h₁)

/-- If the vertex in the place `i` of the ordering can be exchanged with the last one without
changing the cell, then so the flag can be carried through the triangle opposite that vertex. -/
theorem Cell.mk_cross (h3 : 3 ∈ J) {i : Fin 4}
    (hi : ∀ t σ, Cell.mk g J (t, σ * swap i 3) = Cell.mk g J (t, σ)) (t : τ) (σ : Perm (Fin 4)) :
    Cell.mk g J ((g.partner (t, σ i)).1, g.vertexMap (t, σ i) * σ) = Cell.mk g J (t, σ) := by
  have h := Cell.mk_adjacent (g := g) h3 (t, σ * swap i 3)
  have h' : (σ * swap i 3) 3 = σ i := congrArg σ (swap_apply_right i 3)
  rwa [adjacent_three, h', ← mul_assoc, hi, hi] at h

/-- The identifications of the points of a gluing are symmetric. -/
theorem glued_symm {x y : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued x y) : g.Glued y x := by
  obtain ⟨a, ha, ht, hc⟩ := h
  have hp : (y.1, (g.partner (x.1, a)).2) = g.partner (x.1, a) := Prod.ext ht.symm rfl
  refine ⟨(g.partner (x.1, a)).2, ?_, ?_, fun c => ?_⟩
  · rw [← g.vertexMap_self, hc, ha]
  · rw [hp, g.partner_partner]
  · obtain ⟨c, rfl⟩ := (g.vertexMap (x.1, a)).surjective c
    rw [hp, g.vertexMap_partner, hc]
    simp

/-- The identifications of the edges of a gluing are symmetric. -/
theorem edgeGlued_symm {x y : τ × TuraevViro.TetrahedronEdge} (h : g.EdgeGlued x y) :
    g.EdgeGlued y x := by
  obtain ⟨a, ha, ht, hc⟩ := h
  have hp : (y.1, (g.partner (x.1, a)).2) = g.partner (x.1, a) := Prod.ext ht.symm rfl
  refine ⟨(g.partner (x.1, a)).2, ?_, ?_, ?_⟩
  · rw [← g.vertexMap_self, hc, Sym2.mem_map]
    rintro ⟨b, hb, h⟩
    obtain rfl : b = a := (g.vertexMap _).injective h
    exact ha hb
  · rw [hp, g.partner_partner]
  · rw [hp, g.vertexMap_partner, hc, Sym2.map_map]
    simp

/-- Two flags lie in one cell of dimension zero exactly when they have the same vertex in the glued
space. -/
theorem vertex_eq_iff {F F' : Flag τ} :
    g.vertex F.1 (F.2 0) = g.vertex F'.1 (F'.2 0) ↔ Cell.mk g {0}ᶜ F = Cell.mk g {0}ᶜ F' := by
  refine quot_mk_eq_iff (r := g.Glued)
    (p := fun F => ⟨F.1, Pi.single (F.2 0) 1, single_mem_stdSimplex ℝ (F.2 0)⟩)
    (fun F F' h => ?_) (fun j hj F => ?_) (fun _ _ => glued_symm) ?_
  · obtain ⟨t, σ⟩ := F
    obtain ⟨t', σ'⟩ := F'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    refine Cell.mk_eq_of_vertex (by decide) (by decide) t ?_
    by_contra h'
    have := congrFun (Subtype.ext_iff.1 (eq_of_heq h)) (σ 0)
    simp [Pi.single_eq_of_ne h'] at this
  · by_cases h3 : j = 3
    · subst h3
      exact vertex_partner F.1 (F.2.injective.ne (by decide))
    · have : ∀ j : Fin 4, j ≠ 3 → j ≠ 0 → swap j (j + 1) 0 = 0 := by decide
      simp only [adjacent_of_ne h3, Perm.mul_apply, this j h3 hj]
  · rintro ⟨t, σ⟩ ⟨t', y, hy⟩ ⟨a, ha, rfl, hc⟩
    obtain ⟨i, rfl⟩ := σ.surjective a
    have hi : 0 ≠ i := by
      rintro rfl
      simp at ha
    refine ⟨((g.partner (t, σ i)).1, g.vertexMap (t, σ i) * σ), ?_, Cell.mk_cross (by decide)
      (fun t σ => Cell.mk_eq_of_vertex (by decide) (by decide) t ?_) t σ⟩
    · refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun c => ?_)))
      obtain ⟨c, rfl⟩ := (g.vertexMap (t, σ i)).surjective c
      refine Eq.trans ?_ (hc c).symm
      simp [Pi.single_apply]
    · exact congrArg σ (swap_apply_of_ne_of_ne hi (by decide))

/-- Two flags lie in one cell of dimension one exactly when they have the same edge in the glued
space. -/
theorem edge_eq_iff {F F' : Flag τ} :
    g.edge F.1 (F.2 0) (F.2 1) (F.2.injective.ne (by decide)) =
      g.edge F'.1 (F'.2 0) (F'.2 1) (F'.2.injective.ne (by decide)) ↔
      Cell.mk g {1}ᶜ F = Cell.mk g {1}ᶜ F' := by
  refine quot_mk_eq_iff (r := g.EdgeGlued)
    (p := fun F => (F.1, TuraevViro.tetrahedronEdge (F.2 0) (F.2 1) (F.2.injective.ne (by decide))))
    (fun F F' h => ?_) (fun j hj F => ?_) (fun _ _ => edgeGlued_symm) ?_
  · obtain ⟨t, σ⟩ := F
    obtain ⟨t', σ'⟩ := F'
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact Cell.mk_eq_of_edge (by decide) (by decide) t (congrArg Subtype.val h)
  · by_cases h3 : j = 3
    · subst h3
      refine (Quot.sound ⟨F.2 3, ?_, rfl, rfl⟩).symm
      simp [TuraevViro.tetrahedronEdge, F.2.injective.eq_iff]
    · have : s((F.2 * swap j (j + 1)) 0, (F.2 * swap j (j + 1)) 1) = s(F.2 0, F.2 1) := by
        have : ∀ j : Fin 4, j ≠ 3 → j ≠ 1 → s(swap j (j + 1) 0, swap j (j + 1) 1) = s(0, 1) := by
          decide
        simpa using congrArg (Sym2.map F.2) (this j h3 hj)
      simp only [adjacent_of_ne h3, TuraevViro.tetrahedronEdge, this]
  · rintro ⟨t, σ⟩ ⟨t', y⟩ ⟨a, ha, rfl, hy⟩
    obtain ⟨i, rfl⟩ := σ.surjective a
    have hi : 0 ≠ i ∧ 1 ≠ i := by
      simpa [TuraevViro.tetrahedronEdge, eq_comm] using ha
    refine ⟨((g.partner (t, σ i)).1, g.vertexMap (t, σ i) * σ), Prod.ext rfl (Subtype.ext hy.symm),
      Cell.mk_cross (by decide) (fun t σ => Cell.mk_eq_of_edge (by decide) (by decide) t ?_) t σ⟩
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hi.1 (by decide : (0 : Fin 4) ≠ 3),
      swap_apply_of_ne_of_ne hi.2 (by decide : (1 : Fin 4) ≠ 3)]

/-- Two flags lie in one cell of dimension two exactly when they have the same triangle in the glued
space. -/
theorem face_eq_iff {F F' : Flag τ} :
    (Quot.mk _ (F.1, F.2 3) : g.Face) = Quot.mk _ (F'.1, F'.2 3) ↔
      Cell.mk g {2}ᶜ F = Cell.mk g {2}ᶜ F' := by
  refine quot_mk_eq_iff (r := fun x y => g.partner x = y) (p := fun F => (F.1, F.2 3))
    (fun F F' h => ?_) (fun j hj F => ?_) ?_ ?_
  · obtain ⟨t, σ⟩ := F
    obtain ⟨t', σ'⟩ := F'
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact Cell.mk_eq_of_face (by decide) (by decide) t h
  · by_cases h3 : j = 3
    · subst h3
      refine (Quot.sound ?_).symm
      exact Prod.ext rfl (g.vertexMap_self (F.1, F.2 3)).symm
    · have : ∀ j : Fin 4, j ≠ 3 → j ≠ 2 → swap j (j + 1) 3 = 3 := by decide
      simp only [adjacent_of_ne h3, Perm.mul_apply, this j h3 hj]
  · rintro x _ rfl
    exact g.partner_partner x
  · rintro F _ rfl
    exact ⟨adjacent g 3 F, Prod.ext rfl (g.vertexMap_self (F.1, F.2 3)),
      Cell.mk_adjacent (by decide) F⟩

/-- Two flags lie in one cell of dimension three exactly when they have the same tetrahedron. -/
theorem tetrahedron_eq_iff {F F' : Flag τ} :
    F.1 = F'.1 ↔ Cell.mk g {3}ᶜ F = Cell.mk g {3}ᶜ F' := by
  obtain ⟨t, σ⟩ := F
  obtain ⟨t', σ'⟩ := F'
  constructor
  · rintro rfl
    exact Cell.mk_eq_of_tetrahedron (by decide) (by decide) (by decide) t σ σ'
  · exact eq_of_mk_eq fun j hj F => by rw [adjacent_of_ne hj]

end Published2.GluingFlag

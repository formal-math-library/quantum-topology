/-
A basis of the exponents of a square.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.CornerLattice
import Canon.Lemmas.QuantumTrace.SLn.FaceTorus
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The exponents of a square

The exponents of the faces of a triangulation that are balanced on two triangles and agree along a
side that these share are a free abelian group.  A basis is given by the exponents of the minors at
the corners opposite to this diagonal, of the last minors of the arcs that cross it next to one of
its ends, and of the small vertices of the other faces.

## Main definitions

* `FurtherTheorems.SLnNaturality.squareLattice`: these exponents.
* `FurtherTheorems.SLnNaturality.diagonalExponent`: the exponents of the last minors.
* `FurtherTheorems.SLnNaturality.frameExponent`: the members of the basis.

## Main results

* `FurtherTheorems.SLnNaturality.squareLattice_le_closure`: they span.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open SLnTriangle Surface

variable {n : ℕ} {F : Type*} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

variable (n) in
/-- The exponents of the faces that are balanced on the triangles `f₁` and `f₂` and agree along the
diagonal, the side `k₁` of the first and the side `k₂` of the second triangle. -/
def squareLattice (f₁ f₂ : F) (k₁ k₂ : Fin 3) : AddSubgroup (F × SmallVertex n → ℤ) where
  carrier := {x | (fun b => x (f₁, b)) ∈ balancedExponents n ∧
    (fun b => x (f₂, b)) ∈ balancedExponents n ∧
    ∀ b c : SmallVertex n, (b.1 (k₁ + 2) : ℕ) = 0 → (c.1 (k₂ + 2) : ℕ) = 0 →
      (c.1 k₂ : ℕ) = b.1 (k₁ + 1) → x (f₁, b) = x (f₂, c)}
  zero_mem' := ⟨zero_mem _, zero_mem _, fun _ _ _ _ _ => rfl⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, add_mem h.2.1 h'.2.1, fun b c h1 h2 h3 =>
    congrArg₂ (· + ·) (h.2.2 b c h1 h2 h3) (h'.2.2 b c h1 h2 h3)⟩
  neg_mem' := fun h => ⟨neg_mem h.1, neg_mem h.2.1, fun b c h1 h2 h3 =>
    congrArg Neg.neg (h.2.2 b c h1 h2 h3)⟩

/-- The exponent of the last `l × l` minor of the arcs from the side `k₂ + 2` of the second to the
side `k₁ + 1` of the first triangle. -/
def diagonalExponent (f₁ f₂ : F) (k₁ k₂ : Fin 3) (l : ℕ) : F × SmallVertex n → ℤ :=
  singleFace f₁ (cornerExponent (k₁ + 2) (n - l) l) +
    singleFace f₂ (cornerExponent (k₂ + 1) (n - l) l)

/-- The members of the frame of a square: the minors at the two corners opposite to the diagonal,
the last minors next to one end of the diagonal, and the small vertices of the other faces. -/
inductive FrameIndex (n : ℕ) (f₁ f₂ : F)
  | left (i m : ℕ) (hm : 0 < m) (hmn : m < n) (h : i + m ≤ n)
  | right (i m : ℕ) (hm : 0 < m) (hmn : m < n) (h : i + m ≤ n)
  | diagonal (l : ℕ) (hl : 0 < l) (hln : l < n)
  | other (f : F) (b : SmallVertex n) (h₁ : f ≠ f₁) (h₂ : f ≠ f₂)

/-- The exponents of the frame of a square. -/
def frameExponent (k₁ k₂ : Fin 3) : FrameIndex n f₁ f₂ → F × SmallVertex n → ℤ
  | .left i m _ _ _ => singleFace f₁ (cornerExponent k₁ i m)
  | .right i m _ _ _ => singleFace f₂ (cornerExponent k₂ i m)
  | .diagonal l _ _ => diagonalExponent f₁ f₂ k₁ k₂ l
  | .other f b _ _ => singleFace f (Pi.single b 1)

/-- The exponent of a last minor only depends on one coordinate. -/
theorem cornerExponent_last (k : Fin 3) {l : ℕ} (hl : l ≤ n) (b : SmallVertex n) :
    cornerExponent k (n - l) l b =
      l * (b.1 (k + 2) : ℕ) - n * (((b.1 (k + 2) : ℕ) + l - n : ℕ) : ℤ) := by
  have h := SLnTriangle.coord_sum k b
  have h1 : ((l - ((b.1 (k + 2) : ℕ) - max (n - l) (n - b.1 (k + 1) - l)) : ℕ) : ℤ) =
      l - (((b.1 (k + 2) : ℕ) + l - n : ℕ) : ℤ) := by omega
  rw [cornerExponent, h1]
  ring

/-- The value of the exponent of a last minor on the first triangle. -/
theorem diagonalExponent_left (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) {l : ℕ} (hl : l ≤ n)
    (b : SmallVertex n) : diagonalExponent f₁ f₂ k₁ k₂ l (f₁, b) =
      l * (b.1 (k₁ + 1) : ℕ) - n * (((b.1 (k₁ + 1) : ℕ) + l - n : ℕ) : ℤ) := by
  rw [diagonalExponent, Pi.add_apply, singleFace_self, singleFace_of_ne hf, add_zero,
    cornerExponent_last _ hl, (SLnTriangle.fin_three_add k₁).2.2.2]

/-- The value of the exponent of a last minor on the second triangle. -/
theorem diagonalExponent_right (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) {l : ℕ} (hl : l ≤ n)
    (b : SmallVertex n) : diagonalExponent f₁ f₂ k₁ k₂ l (f₂, b) =
      l * (b.1 k₂ : ℕ) - n * (((b.1 k₂ : ℕ) + l - n : ℕ) : ℤ) := by
  rw [diagonalExponent, Pi.add_apply, singleFace_self, singleFace_of_ne hf.symm, zero_add,
    cornerExponent_last _ hl, (SLnTriangle.fin_three_add k₂).2.1]

/-- Half of the exponents of a square come from the exponents of a triangle that vanish on the
diagonal. -/
theorem singleFace_mem_closure {f : F} {k : Fin 3} {x : SmallVertex n → ℤ} (hx : x ∈ cornerSpan n k)
    {S : AddSubgroup (F × SmallVertex n → ℤ)}
    (h : ∀ i m : ℕ, 0 < m → m < n → i + m ≤ n → singleFace f (cornerExponent k i m) ∈ S) :
    singleFace f x ∈ S := by
  refine (AddSubgroup.closure_le (K := S.comap (singleFace f))).2 ?_ hx
  rintro _ ⟨i, m, hm, hmn, him, rfl⟩
  exact h i m hm hmn him

/-- The exponents of minors are balanced. -/
theorem cornerExponent_balanced (k : Fin 3) (i m : ℕ) :
    (cornerExponent k i m : SmallVertex n → ℤ) ∈ balancedExponents n := by
  refine ⟨Pi.single (k + 2) (m : ℤ), fun b => ?_⟩
  rw [Finset.sum_eq_single (k + 2) (fun a _ ha => by rw [Pi.single_eq_of_ne ha, zero_mul])
    (by simp), Pi.single_eq_same, cornerExponent]
  exact ⟨((m - ((b.1 (k + 2) : ℕ) - max i (n - b.1 (k + 1) - m)) : ℕ) : ℤ) - m, by ring⟩

/-- The exponents of one face are balanced if they are on this face. -/
theorem singleFace_balanced {x : SmallVertex n → ℤ} (hx : x ∈ balancedExponents n) (f g : F) :
    (fun b => singleFace f x (g, b)) ∈ balancedExponents n := by
  by_cases h : g = f
  · subst h
    simpa only [singleFace_self] using hx
  · simp only [singleFace_of_ne h]
    exact zero_mem _

/-- The exponents of another face belong to the lattice. -/
theorem singleFace_mem_squareLattice {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (k₁ k₂ : Fin 3)
    (x : SmallVertex n → ℤ) : singleFace f x ∈ squareLattice n f₁ f₂ k₁ k₂ := by
  refine ⟨?_, ?_, fun b c _ _ _ => ?_⟩
  · simp only [singleFace_of_ne h₁.symm]
    exact zero_mem _
  · simp only [singleFace_of_ne h₂.symm]
    exact zero_mem _
  · rw [singleFace_of_ne h₁.symm, singleFace_of_ne h₂.symm]

/-- The members of the frame belong to the lattice. -/
theorem frameExponent_mem (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) (a : FrameIndex n f₁ f₂) :
    frameExponent k₁ k₂ a ∈ squareLattice n f₁ f₂ k₁ k₂ := by
  obtain ⟨i, m, -, -, -⟩ | ⟨i, m, -, -, -⟩ | ⟨l, -, hl⟩ | ⟨f, b, h₁, h₂⟩ := a <;>
    rw [frameExponent]
  · refine ⟨singleFace_balanced (cornerExponent_balanced _ _ _) _ _,
      singleFace_balanced (cornerExponent_balanced _ _ _) _ _, fun b c hb _ _ => ?_⟩
    rw [singleFace_self, singleFace_of_ne hf.symm, cornerExponent_eq_zero _ _ _ hb]
  · refine ⟨singleFace_balanced (cornerExponent_balanced _ _ _) _ _,
      singleFace_balanced (cornerExponent_balanced _ _ _) _ _, fun b c _ hc _ => ?_⟩
    rw [singleFace_self, singleFace_of_ne hf, cornerExponent_eq_zero _ _ _ hc]
  · refine ⟨add_mem (singleFace_balanced (cornerExponent_balanced _ _ _) _ _)
      (singleFace_balanced (cornerExponent_balanced _ _ _) _ _),
      add_mem (singleFace_balanced (cornerExponent_balanced _ _ _) _ _)
      (singleFace_balanced (cornerExponent_balanced _ _ _) _ _), fun b c _ _ h => ?_⟩
    rw [diagonalExponent_left hf _ _ hl.le, diagonalExponent_right hf _ _ hl.le, h]
  · exact singleFace_mem_squareLattice h₁ h₂ k₁ k₂ _

/-- **The exponents of the frame span** the exponents of the square. -/
theorem squareLattice_le_closure [Finite F] (hn : 2 ≤ n) (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) :
    squareLattice n f₁ f₂ k₁ k₂ ≤
      AddSubgroup.closure (Set.range (frameExponent (f₁ := f₁) (f₂ := f₂) k₁ k₂)) := by
  have := Fintype.ofFinite F
  intro x hx
  set L := squareLattice n f₁ f₂ k₁ k₂
  set S : AddSubgroup (F × SmallVertex n → ℤ) :=
    AddSubgroup.closure (Set.range (frameExponent (f₁ := f₁) (f₂ := f₂) k₁ k₂))
  have hSL : S ≤ L := (AddSubgroup.closure_le L).2 (by
    rintro _ ⟨a, rfl⟩
    exact frameExponent_mem hf k₁ k₂ a)
  have hκ : ∀ l ≤ n, diagonalExponent f₁ f₂ k₁ k₂ l ∈ S := fun l hl => by
    by_cases h : 0 < l ∧ l < n
    · exact AddSubgroup.subset_closure ⟨.diagonal l h.1 h.2, rfl⟩
    · have h0 : ∀ k : Fin 3, (cornerExponent k (n - l) l : SmallVertex n → ℤ) = 0 := fun k =>
        funext fun b => by
          rw [cornerExponent_last k hl, Pi.zero_apply]
          have := (b.1 (k + 2)).2
          obtain rfl | rfl : l = 0 ∨ l = n := by omega
          · rw [show (b.1 (k + 2) : ℕ) + 0 - n = 0 by omega]
            simp
          · rw [Nat.add_sub_cancel, sub_self]
      rw [diagonalExponent, h0, h0, map_zero, map_zero, add_zero]
      exact zero_mem _
  -- the exponents that take the value `n` at one small vertex of the diagonal
  let N : ℕ → F × SmallVertex n → ℤ := fun t => 2 • diagonalExponent f₁ f₂ k₁ k₂ (n - t) -
    diagonalExponent f₁ f₂ k₁ k₂ (n - t + 1) - diagonalExponent f₁ f₂ k₁ k₂ (n - t - 1)
  have hNS : ∀ t, 0 < t → N t ∈ S := fun t ht => sub_mem (sub_mem (nsmul_mem (hκ _ (by omega)) _)
    (hκ _ (by omega))) (hκ _ (by omega))
  have hN : ∀ t, 0 < t → t < n → ∀ b : SmallVertex n,
      N t (f₁, b) = if (b.1 (k₁ + 1) : ℕ) = t then (n : ℤ) else 0 := fun t ht htn b => by
    simp only [N, Pi.sub_apply, Pi.smul_apply]
    rw [diagonalExponent_left hf _ _ (by omega), diagonalExponent_left hf _ _ (by omega),
      diagonalExponent_left hf _ _ (by omega), Nat.cast_sub (by omega : 1 ≤ n - t)]
    have h1 : (((b.1 (k₁ + 1) : ℕ) + (n - t + 1) - n : ℕ) : ℤ) +
        (((b.1 (k₁ + 1) : ℕ) + (n - t - 1) - n : ℕ) : ℤ) -
        2 * (((b.1 (k₁ + 1) : ℕ) + (n - t) - n : ℕ) : ℤ) =
        if (b.1 (k₁ + 1) : ℕ) = t then 1 else 0 := by
      split_ifs <;> omega
    rw [show (if (b.1 (k₁ + 1) : ℕ) = t then (n : ℤ) else 0) =
      n * if (b.1 (k₁ + 1) : ℕ) = t then 1 else 0 by rw [mul_ite, mul_one, mul_zero]]
    push_cast
    linear_combination (n : ℤ) * h1
  -- on the diagonal the exponent is a multiple of the coordinate modulo `n`
  obtain ⟨c, hc⟩ := hx.1
  let y : F × SmallVertex n → ℤ :=
    x - (c (k₁ + 1) - c k₁) • diagonalExponent f₁ f₂ k₁ k₂ 1
  have hy : y ∈ L := sub_mem hx (zsmul_mem (hSL (hκ 1 (by omega))) _)
  have hyd : ∀ b : SmallVertex n, (b.1 (k₁ + 2) : ℕ) = 0 → (n : ℤ) ∣ y (f₁, b) := by
    intro b hb
    obtain ⟨d, hd⟩ := hc b
    have hs := SLnTriangle.coord_sum k₁ b
    have h1 := (b.1 (k₁ + 1)).2
    have hs' : ((b.1 k₁ : ℕ) : ℤ) + (b.1 (k₁ + 1) : ℕ) = n := by omega
    have hsum : ∑ a, c a * (b.1 a : ℤ) =
        c k₁ * (b.1 k₁ : ℕ) + c (k₁ + 1) * (b.1 (k₁ + 1) : ℕ) +
          c (k₁ + 2) * (b.1 (k₁ + 2) : ℕ) := by
      rw [Fin.sum_univ_three]
      clear hs' h1 hs hd hb
      fin_cases k₁ <;> simp <;> ring
    rw [hsum, hb] at hd
    refine ⟨d + c k₁, ?_⟩
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [diagonalExponent_left hf _ _ (by omega), show (b.1 (k₁ + 1) : ℕ) + 1 - n = 0 by omega]
    push_cast at hd ⊢
    linear_combination hd + c k₁ * hs'
  let D : Finset (SmallVertex n) := Finset.univ.filter fun b => (b.1 (k₁ + 2) : ℕ) = 0
  have hD : ∀ {b : SmallVertex n}, (b.1 (k₁ + 2) : ℕ) = 0 →
      0 < (b.1 (k₁ + 1) : ℕ) ∧ (b.1 (k₁ + 1) : ℕ) < n := fun {b} hb => by
    have hs := SLnTriangle.coord_sum k₁ b
    have h1 := (b.1 (k₁ + 1)).2
    have h2 := (b.1 k₁).2
    omega
  let z : F × SmallVertex n → ℤ := y - ∑ b ∈ D, (y (f₁, b) / n) • N (b.1 (k₁ + 1))
  have hyz : y - z ∈ S := by
    rw [sub_sub_cancel]
    exact sum_mem fun b hb => zsmul_mem (hNS _ (hD (Finset.mem_filter.1 hb).2).1) _
  have hz : z ∈ L := by
    have := sub_mem hy (hSL hyz)
    rwa [sub_sub_cancel] at this
  have hz₁ : ∀ b : SmallVertex n, (b.1 (k₁ + 2) : ℕ) = 0 → z (f₁, b) = 0 := by
    intro b hb
    simp only [z, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b, hN _ (hD hb).1 (hD hb).2, if_pos rfl,
      Int.ediv_mul_cancel (hyd b hb), sub_self]
    · intro b' hb' hne
      have hb'' := (Finset.mem_filter.1 hb').2
      rw [hN _ (hD hb'').1 (hD hb'').2, if_neg, mul_zero]
      intro h
      refine hne (Subtype.ext (funext fun a => Fin.ext ?_))
      have hs := SLnTriangle.coord_sum k₁ b
      have hs' := SLnTriangle.coord_sum k₁ b'
      rcases SLnTriangle.fin_three_cases k₁ a with rfl | rfl | rfl <;> omega
    · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) h
  have hz₂ : ∀ c : SmallVertex n, (c.1 (k₂ + 2) : ℕ) = 0 → z (f₂, c) = 0 := by
    intro c hc
    have hs := SLnTriangle.coord_sum k₂ c
    have h1 := (c.1 (k₂ + 1)).2
    have h2 := (c.1 k₂).2
    obtain ⟨b, hb⟩ := exists_cornerPair (n := n) k₁ (Nat.zero_le (n - c.1 k₂)) (by omega)
      (by simp only [mem_corners, Prod.mk.injEq]; omega)
    simp only [cornerPair, Prod.mk.injEq] at hb
    have hb' := hD hb.2
    rw [← hz.2.2 b c hb.2 hc (by omega), hz₁ b hb.2]
  -- the rest is a sum over the faces
  have hzS : z ∈ S := by
    have hsum : z = ∑ f : F, singleFace f fun b => z (f, b) := funext fun p => by
      rw [Finset.sum_apply, Finset.sum_eq_single p.1 (fun f _ hf => singleFace_of_ne hf.symm _ _)
        (by simp)]
      exact (singleFace_self p.1 (fun b => z (p.1, b)) p.2).symm
    rw [hsum]
    refine sum_mem fun f _ => ?_
    by_cases h₁ : f = f₁
    · subst h₁
      exact singleFace_mem_closure (mem_cornerSpan hn k₁ hz.1 hz₁) fun i m hm hmn h =>
        AddSubgroup.subset_closure ⟨.left i m hm hmn h, rfl⟩
    by_cases h₂ : f = f₂
    · subst h₂
      exact singleFace_mem_closure (mem_cornerSpan hn k₂ hz.2.1 hz₂) fun i m hm hmn h =>
        AddSubgroup.subset_closure ⟨.right i m hm hmn h, rfl⟩
    have hb : (fun b => z (f, b)) = ∑ b, z (f, b) • Pi.single b (1 : ℤ) := funext fun b => by
      rw [Finset.sum_apply, Finset.sum_eq_single b (fun b' _ hb' => by
        rw [Pi.smul_apply, Pi.single_eq_of_ne hb'.symm, smul_zero]) (by simp), Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [hb, map_sum]
    refine sum_mem fun b _ => ?_
    rw [map_zsmul]
    exact zsmul_mem (AddSubgroup.subset_closure ⟨.other f b h₁ h₂, rfl⟩ :
      singleFace f (Pi.single b 1) ∈ S) _
  have hyS : y ∈ S := by
    have := add_mem hyz hzS
    rwa [sub_add_cancel] at this
  have := add_mem hyS (zsmul_mem (hκ 1 (by omega)) (c (k₁ + 1) - c k₁))
  rwa [sub_add_cancel] at this

end FurtherTheorems.SLnNaturality

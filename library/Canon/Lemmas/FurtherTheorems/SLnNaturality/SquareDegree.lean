/-
The values of exponents on the boundary of a square.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.ArcRelations
import Canon.Lemmas.FurtherTheorems.SLnNaturality.SquareLattice
import Canon.Lemmas.QuantumTrace.SLn.SnakeMonodromy

/-!
# The degree of exponents of a square

The monomials of a value of an arc of a square have the same exponents on the four sides, and these
only depend on the states and on the positions of the two ends.  So the values are homogeneous for
the values of the exponents on the sides.  A diagonal exchange rotates the sides.

## Main definitions

* `FurtherTheorems.SLnNaturality.boundaryValue`: the values of an exponent on the four sides and on the
  other faces.
* `FurtherTheorems.SLnNaturality.IsSquareExponent`: the exponents of the values of an arc.

## Main results

* `FurtherTheorems.SLnNaturality.squareMatrix_mem_span`: the values of the arcs are homogeneous.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface Skein.SnakePaths Matrix

variable {n : ℕ} {F : Type*} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The four sides of the square of two triangles that share the side `k₁` of the first and the side
`k₂` of the second. -/
def squareSide (f₁ f₂ : F) (k₁ k₂ : Fin 3) : Fin 4 → F × Fin 3 :=
  ![(f₁, k₁ + 1), (f₁, k₁ + 2), (f₂, k₂ + 1), (f₂, k₂ + 2)]

/-- The sides of the square are different. -/
theorem squareSide_injective (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) :
    Function.Injective (squareSide f₁ f₂ k₁ k₂) := by
  have h : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [squareSide, hf.symm, Prod.ext_iff, (h _).symm]

/-- The diagonal is not a side. -/
theorem squareSide_ne (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) (i : Fin 4) :
    squareSide f₁ f₂ k₁ k₂ i ≠ (f₁, k₁) ∧ squareSide f₁ f₂ k₁ k₂ i ≠ (f₂, k₂) := by
  have h : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k := by decide
  fin_cases i <;> simp [squareSide, hf, hf.symm, Prod.ext_iff]

open Classical in
/-- The values of an exponent on the four sides of the square and on the other faces. -/
def boundaryValue (f₁ f₂ : F) (k₁ k₂ : Fin 3) :
    (F × SmallVertex n → ℤ) →+ (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ) :=
  AddMonoidHom.mk' (fun x => (fun i p => x ((squareSide f₁ f₂ k₁ k₂ i).1,
      sideVertex (squareSide f₁ f₂ k₁ k₂ i).2 p p.2.1 p.2.2),
    fun p => if p.1 = f₁ ∨ p.1 = f₂ then 0 else x p)) fun x y => by
      refine Prod.ext rfl (funext fun p => ?_)
      simp only [Prod.snd_add, Pi.add_apply]
      split_ifs <;> simp

/-- The values of the exponents of an arc on the side where it starts. -/
def tailValue (i : Fin 4) (s : Fin n) : (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ) :=
  (Pi.single i fun p => sideExponent n s (n - p), 0)

/-- The values of the exponents of an arc on the side where it ends. -/
def headValue (j : Fin 4) (t : Fin n) : (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ) :=
  (Pi.single j fun p => sideExponent n t p, 0)

/-- The values of an exponent of an arc on the sides of its triangle. -/
theorem IsArcExponent.apply_sideVertex {x y : Fin 3} (hxy : x ≠ y) {s t : Fin n}
    {k : SmallVertex n → ℤ} (h : IsArcExponent x y s t k) (u : Fin 3) (p : Set.Ioo 0 n) :
    k (sideVertex u p p.2.1 p.2.2) = (if u = x then sideExponent n s (n - p) else 0) +
      if u = y then sideExponent n t p else 0 := by
  have hu : ((sideVertex u p p.2.1 p.2.2).1 (u + 2) : ℕ) = 0 := by
    rw [sideVertex_apply, if_neg (fin_three_ne u).1, if_neg (fin_three_ne u).2]
  have h1 : ∀ a : Fin 3, a + 1 ≠ a := by decide
  by_cases hx : u = x
  · subst hx
    rw [h.tail _ hu, if_pos rfl, if_neg hxy, add_zero, sideVertex_apply, if_neg (h1 u),
      if_pos rfl]
  by_cases hy : u = y
  · subst hy
    rw [h.head _ hu, if_pos rfl, if_neg hx, zero_add, sideVertex_apply, if_pos rfl]
  · rw [h.third u _ hx hy hu, if_neg hx, if_neg hy, add_zero]

open Classical in
/-- The exponents of an arc of a triangle, read on the sides of the square. -/
theorem boundaryValue_singleFace {f : F} {x y : Fin 3} (hxy : x ≠ y) {s t : Fin n}
    {k : SmallVertex n → ℤ} (h : IsArcExponent x y s t k) (i : Fin 4) (p : Set.Ioo 0 n) :
    (boundaryValue f₁ f₂ k₁ k₂ (singleFace f k)).1 i p =
      (if squareSide f₁ f₂ k₁ k₂ i = (f, x) then sideExponent n s (n - p) else 0) +
        if squareSide f₁ f₂ k₁ k₂ i = (f, y) then sideExponent n t p else 0 := by
  show singleFace f k ((squareSide f₁ f₂ k₁ k₂ i).1, _) = _
  generalize squareSide f₁ f₂ k₁ k₂ i = e
  obtain ⟨g, u⟩ := e
  by_cases hg : g = f
  · subst hg
    rw [singleFace_self, h.apply_sideVertex hxy]
    simp only [Prod.mk.injEq, true_and]
  · rw [singleFace_of_ne hg]
    simp only [Prod.mk.injEq, hg, false_and, if_false, add_zero]

/-- The exponents of one of the two triangles vanish on the other faces. -/
theorem boundaryValue_singleFace_snd {f : F} (hf : f = f₁ ∨ f = f₂) (k : SmallVertex n → ℤ) :
    (boundaryValue f₁ f₂ k₁ k₂ (singleFace f k)).2 = 0 := by
  classical
  funext p
  show (if p.1 = f₁ ∨ p.1 = f₂ then 0 else singleFace f k p) = 0
  split_ifs with h
  · rfl
  · exact singleFace_of_ne (fun hp => h (by rwa [hp])) _ _

/-- The exponents of the values of an arc of the square. -/
structure IsSquareExponent (f₁ f₂ : F) (k₁ k₂ : Fin 3) (i j : Fin 4) (s t : Fin n)
    (x : F × SmallVertex n → ℤ) : Prop where
  mem : x ∈ squareLattice n f₁ f₂ k₁ k₂
  value : boundaryValue f₁ f₂ k₁ k₂ x = tailValue i s + headValue j t

/-- The exponents of the arcs in one triangle. -/
theorem isSquareExponent_singleFace (hf : f₁ ≠ f₂) {i j : Fin 4} (hij : i ≠ j) {f : F} {x y : Fin 3}
    (hi : squareSide f₁ f₂ k₁ k₂ i = (f, x)) (hj : squareSide f₁ f₂ k₁ k₂ j = (f, y))
    {s t : Fin n} {k : SmallVertex n → ℤ} (h : IsArcExponent x y s t k) :
    IsSquareExponent f₁ f₂ k₁ k₂ i j s t (singleFace f k) := by
  classical
  have hinj := squareSide_injective hf k₁ k₂
  have hxy : x ≠ y := fun e => hij (hinj (by rw [hi, hj, e]))
  have hff : f = f₁ ∨ f = f₂ := by
    have := congrArg Prod.fst hi
    fin_cases i <;> simp [squareSide] at this <;> simp [this]
  refine ⟨⟨singleFace_balanced h.balanced _ _, singleFace_balanced h.balanced _ _, ?_⟩,
    Prod.ext (funext fun m => funext fun p => ?_) ?_⟩
  · intro b c hb hc _
    have h1 : singleFace f k (f₁, b) = 0 := by
      by_cases hf1 : f₁ = f
      · subst hf1
        rw [singleFace_self]
        exact h.third k₁ b (fun e => (squareSide_ne hf k₁ k₂ i).1 (e ▸ hi))
          (fun e => (squareSide_ne hf k₁ k₂ j).1 (e ▸ hj)) hb
      · exact singleFace_of_ne hf1 _ _
    have h2 : singleFace f k (f₂, c) = 0 := by
      by_cases hf2 : f₂ = f
      · subst hf2
        rw [singleFace_self]
        exact h.third k₂ c (fun e => (squareSide_ne hf k₁ k₂ i).2 (e ▸ hi))
          (fun e => (squareSide_ne hf k₁ k₂ j).2 (e ▸ hj)) hc
      · exact singleFace_of_ne hf2 _ _
    rw [h1, h2]
  · rw [boundaryValue_singleFace hxy h, ← hi, ← hj]
    simp only [hinj.eq_iff, tailValue, headValue, Prod.fst_add, Pi.add_apply, Pi.single_apply,
      ite_apply, Pi.zero_apply]
  · rw [boundaryValue_singleFace_snd hff]
    simp [tailValue, headValue]

/-- The exponents of the arcs that cross the diagonal. -/
theorem isSquareExponent_add (hf : f₁ ≠ f₂) {i j : Fin 4} {f g : F} {x y k l : Fin 3}
    (hfg : (f, k) = (f₁, k₁) ∧ (g, l) = (f₂, k₂) ∨ (f, k) = (f₂, k₂) ∧ (g, l) = (f₁, k₁))
    (hi : squareSide f₁ f₂ k₁ k₂ i = (f, x)) (hj : squareSide f₁ f₂ k₁ k₂ j = (g, y))
    {s t u : Fin n} {a b : SmallVertex n → ℤ} (ha : IsArcExponent x k s u a)
    (hb : IsArcExponent l y u t b) :
    IsSquareExponent f₁ f₂ k₁ k₂ i j s t (singleFace f a + singleFace g b) := by
  classical
  have hinj := squareSide_injective hf k₁ k₂
  have hne := squareSide_ne hf k₁ k₂
  have hff : (f = f₁ ∨ f = f₂) ∧ (g = f₁ ∨ g = f₂) := by
    rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hd : ∀ m, squareSide f₁ f₂ k₁ k₂ m ≠ (f, k) ∧ squareSide f₁ f₂ k₁ k₂ m ≠ (g, l) := by
    rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [hne, fun m => (hne m).symm]
  have hxk : x ≠ k := fun e => (hd i).1 (by rw [hi, e])
  have hly : l ≠ y := fun e => (hd j).2 (by rw [hj, e])
  refine ⟨⟨add_mem (singleFace_balanced ha.balanced _ _) (singleFace_balanced hb.balanced _ _),
    add_mem (singleFace_balanced ha.balanced _ _) (singleFace_balanced hb.balanced _ _), ?_⟩,
    Prod.ext (funext fun m => funext fun p => ?_) ?_⟩
  · intro v w hv hw hvw
    have hs1 := SLnTriangle.coord_sum k₁ v
    have hs2 := SLnTriangle.coord_sum k₂ w
    simp only [Prod.mk.injEq] at hfg
    rcases hfg with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [Pi.add_apply, Pi.add_apply, singleFace_self, singleFace_self, singleFace_of_ne hf,
        singleFace_of_ne hf.symm, ha.head v hv, hb.tail w hw, add_zero, zero_add,
        show (w.1 (l + 1) : ℕ) = v.1 k by omega]
    · rw [Pi.add_apply, Pi.add_apply, singleFace_self, singleFace_self, singleFace_of_ne hf,
        singleFace_of_ne hf.symm, ha.head w hw, hb.tail v hv, add_zero, zero_add, hvw]
  · rw [map_add, Prod.fst_add, Pi.add_apply, Pi.add_apply, boundaryValue_singleFace hxk ha,
      boundaryValue_singleFace hly hb, ← hi, ← hj]
    simp only [hinj.eq_iff, tailValue, headValue, Prod.fst_add, Pi.add_apply, Pi.single_apply,
      ite_apply, Pi.zero_apply, (hd m).1, (hd m).2, if_false, add_zero, zero_add]
  · rw [map_add, Prod.snd_add, boundaryValue_singleFace_snd hff.1,
      boundaryValue_singleFace_snd hff.2]
    simp [tailValue, headValue]

section Torus

variable {R : Type*} [CommRing R] [Fintype F] (w : Rˣ)

/-- The entries of a product of two arc matrices. -/
theorem mul_arcMatrix_mem_span {f g : F} (hfg : f ≠ g) {x k l y : Fin 3} (hxk : x ≠ k)
    (hly : l ≠ y) (s t : Fin n) {P : Set (F × SmallVertex n → ℤ)}
    (h : ∀ (u : Fin n) (a b : SmallVertex n → ℤ), IsArcExponent x k s u a →
      IsArcExponent l y u t b → singleFace f a + singleFace g b ∈ P) :
    (arcMatrix (faceFamily n w f) x k * arcMatrix (faceFamily n w g) l y) s t ∈
      Submodule.span R (QuantumTorus.e w (faceForm n F) '' P) := by
  rw [Matrix.mul_apply]
  refine sum_mem fun u _ => ?_
  have h1 := Submodule.mul_mem_mul (arcMatrix_mem_span (R := R) (faceFamily n w f) hxk s u)
    (arcMatrix_mem_span (R := R) (faceFamily n w g) hly u t)
  rw [Submodule.span_mul_span] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨_, h u a b ha hb, ?_⟩
  simp only [faceFamily]
  rw [QuantumTorus.e_mul_e, faceForm_singleFace_of_ne hfg, zpow_zero, Units.val_one, one_smul]

/-- **The values of the arcs of a square are homogeneous**: the monomials of an entry have the same
exponents on the sides. -/
theorem squareMatrix_mem_span (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) {i j : Fin 4} (hij : i ≠ j)
    (s t : Fin n) :
    squareMatrix (faceFamily n w f₁) (faceFamily n w f₂) k₁ k₂ i j s t ∈
      Submodule.span R (QuantumTorus.e w (faceForm n F) ''
        {x | IsSquareExponent f₁ f₂ k₁ k₂ i j s t x}) := by
  have h1 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by decide
  have hin : ∀ {f : F} {x y : Fin 3}, squareSide f₁ f₂ k₁ k₂ i = (f, x) →
      squareSide f₁ f₂ k₁ k₂ j = (f, y) → arcMatrix (faceFamily n w f) x y s t ∈
        Submodule.span R (QuantumTorus.e w (faceForm n F) ''
          {x | IsSquareExponent f₁ f₂ k₁ k₂ i j s t x}) := fun {f x y} hi hj => by
    have hxy : x ≠ y := fun e => hij (squareSide_injective hf k₁ k₂ (by rw [hi, hj, e]))
    refine Submodule.span_mono ?_ (arcMatrix_mem_span (R := R) (faceFamily n w f) hxy s t)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨_, isSquareExponent_singleFace hf hij hi hj hk, rfl⟩
  have hcr : ∀ {f g : F} {x y k l : Fin 3},
      ((f, k) = (f₁, k₁) ∧ (g, l) = (f₂, k₂) ∨ (f, k) = (f₂, k₂) ∧ (g, l) = (f₁, k₁)) →
      squareSide f₁ f₂ k₁ k₂ i = (f, x) → squareSide f₁ f₂ k₁ k₂ j = (g, y) → x ≠ k → l ≠ y →
      (arcMatrix (faceFamily n w f) x k * arcMatrix (faceFamily n w g) l y) s t ∈
        Submodule.span R (QuantumTorus.e w (faceForm n F) ''
          {x | IsSquareExponent f₁ f₂ k₁ k₂ i j s t x}) := fun {f g x y k l} hfg hi hj hxk hly =>
    mul_arcMatrix_mem_span w (by rcases hfg with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all [hf.symm]) hxk hly
      s t fun u a b ha hb => isSquareExponent_add hf hfg hi hj ha hb
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hin rfl rfl
  · exact hcr (.inl ⟨rfl, rfl⟩) rfl rfl (h1 _).1 (h1 _).1.symm
  · exact hcr (.inl ⟨rfl, rfl⟩) rfl rfl (h1 _).1 (h1 _).2.1.symm
  · exact hin rfl rfl
  · exact absurd rfl hij
  · exact hcr (.inl ⟨rfl, rfl⟩) rfl rfl (h1 _).2.1 (h1 _).1.symm
  · exact hcr (.inl ⟨rfl, rfl⟩) rfl rfl (h1 _).2.1 (h1 _).2.1.symm
  · exact hcr (.inr ⟨rfl, rfl⟩) rfl rfl (h1 _).1 (h1 _).1.symm
  · exact hcr (.inr ⟨rfl, rfl⟩) rfl rfl (h1 _).1 (h1 _).2.1.symm
  · exact absurd rfl hij
  · exact hin rfl rfl
  · exact hcr (.inr ⟨rfl, rfl⟩) rfl rfl (h1 _).2.1 (h1 _).1.symm
  · exact hcr (.inr ⟨rfl, rfl⟩) rfl rfl (h1 _).2.1 (h1 _).2.1.symm
  · exact hin rfl rfl
  · exact absurd rfl hij

end Torus

end FurtherTheorems.SLnNaturality

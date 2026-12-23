/-
The Prym lattice of a double covering of a closed surface.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Published2.PrymRepresentation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The Prym lattice of a double covering of a closed surface

## Main results

* `Published2.Links.Prym.exists_crossed`: for a sign character every class is the restriction of a
  crossed homomorphism.
* `Published2.Links.Prym.eq_zero_of_apply_eq_zero`, `Published2.Links.Prym.exists_apply_eq`: the
  classes of the double covering of a surface of genus `g + 1` that is nontrivial over one loop of
  the last handle are given by their values at the loops of the other handles.
* `Published2.Links.Prym.finrank_isotypicPart`: so they form a lattice of rank `2 * g`.
-/

open Published2.Prym

namespace Published2.Links.Prym

section Crossed

variable {G R : Type*} [Group G] [CommRing R]

/-- The restriction of a crossed homomorphism `c` is a class. -/
def ofCrossed (χ : G →* Rˣ) (c : G → R) (hc : ∀ x y, c (x * y) = c x + χ x * c y) :
    isotypicPart χ :=
  ⟨.mk' (fun x => c x.toMul.1) fun x y => by simp [hc, show χ x.toMul.1 = 1 from x.toMul.2],
    fun t x => by
      have h := hc (t * x * t⁻¹) t
      have hx : χ x = 1 := x.2
      rw [inv_mul_cancel_right, hc, map_mul, map_mul, hx, mul_one, map_inv, mul_inv_cancel,
        Units.val_one, one_mul] at h
      exact add_right_cancel (h.symm.trans (add_comm _ _))⟩

variable {χ : G →* ℤˣ}

open Classical in
/-- For a sign character every class is the restriction of a crossed homomorphism that vanishes at a
given element outside the kernel. -/
theorem exists_crossed (f : isotypicPart χ) {t : G} (ht : χ t = -1) :
    ∃ (c : G → ℤ) (hc : ∀ x y, c (x * y) = c x + χ x * c y), f = ofCrossed χ c hc ∧ c t = 0 := by
  let F (x : G) : ℤ := if h : χ x = 1 then f.1 (.ofMul ⟨x, h⟩) else 0
  have hF {x : G} (h : χ x = 1) : F x = f.1 (.ofMul ⟨x, h⟩) := dif_pos h
  have hF0 {x : G} (h : χ x = -1) : F x = 0 := dif_neg (by simp [h])
  have hmul {x y : G} (h : χ x = 1) (h' : χ y = 1) : F (x * y) = F x + F y := by
    rw [hF h, hF h', hF (by simp [h, h']), ← map_add]
    rfl
  have hconj {x : G} (h : χ x = 1) : F (t * x * t⁻¹) = -F x := by
    rw [hF h, hF (by simp [h])]
    exact (f.2 t ⟨x, h⟩).trans (by simp [ht])
  have h1 : F 1 = 0 := by simpa using hmul (map_one χ) (map_one χ)
  have h2 : F (t * t) = 0 := by
    have h := hconj (x := t * t) (by simp [ht])
    rw [← mul_assoc, mul_inv_cancel_right] at h
    omega
  refine ⟨fun x => F x + F (x * t⁻¹), fun x y => ?_, Subtype.ext (AddMonoidHom.ext fun x => ?_), ?_⟩
  · beta_reduce
    have e1 : x * y * t⁻¹ = x * (y * t⁻¹) := mul_assoc ..
    have e2 : x * y * t⁻¹ = x * t⁻¹ * (t * y * t⁻¹) := by group
    have e3 : x * y = x * t⁻¹ * (t * (y * t⁻¹) * t⁻¹) * (t * t) := by group
    rcases Int.units_eq_one_or (χ x) with hx | hx <;> rcases Int.units_eq_one_or (χ y) with hy | hy
    · rw [hmul hx hy, hF0 (x := x * y * t⁻¹) (by simp [hx, hy, ht]),
        hF0 (x := x * t⁻¹) (by simp [hx, ht]), hF0 (x := y * t⁻¹) (by simp [hy, ht]), hx]
      simp
    · rw [hF0 (x := x * y) (by simp [hx, hy]), e1, hmul hx (y := y * t⁻¹) (by simp [hy, ht]),
        hF0 (x := x * t⁻¹) (by simp [hx, ht]), hF0 hy, hx]
      simp
    · rw [hF0 (x := x * y) (by simp [hx, hy]), e2, hmul (x := x * t⁻¹) (by simp [hx, ht])
        (by simp [hy]), hconj hy, hF0 (x := y * t⁻¹) (by simp [hy, ht]), hF0 hx, hx]
      simp
    · rw [hF0 (x := x * y * t⁻¹) (by simp [hx, hy, ht]), e3, hmul (y := t * t)
        (by simp [hx, hy, ht]) (by simp [ht]), hmul (x := x * t⁻¹) (by simp [hx, ht])
        (by simp [hy, ht]), hconj (by simp [hy, ht]), h2, hF0 hx, hF0 hy, hx]
      simp
  · refine Eq.symm (?_ : F x.toMul.1 + F (x.toMul.1 * t⁻¹) = _)
    rw [hF0 (x := x.toMul.1 * t⁻¹) (by rw [map_mul, x.toMul.2, map_inv, ht]; rfl), hF x.toMul.2,
      add_zero]
    rfl
  · beta_reduce
    rw [hF0 ht, mul_inv_cancel, h1, add_zero]

/-- The elements at which a crossed homomorphism vanishes are a subgroup. -/
def zeros (c : G → ℤ) (hc : ∀ x y, c (x * y) = c x + χ x * c y) : Subgroup G where
  carrier := {x | c x = 0}
  one_mem' := by simpa using hc 1 1
  mul_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq, hc, hx, hy, mul_zero, add_zero]
  inv_mem' {x} hx := by
    have h := hc x⁻¹ x
    have h1 := hc 1 1
    rw [inv_mul_cancel, hx, mul_zero, add_zero] at h
    simpa [← h] using h1

end Crossed

section Surface

open DihedralGroup commutatorElement

variable {g : ℕ} {χ : SurfaceGroup (g + 1) →* ℤˣ}

/-- A class is given by its values at the loops of the other handles. -/
theorem eq_zero_of_apply_eq_zero (ha : ∀ i, χ (.of (.inl i)) = 1)
    (hb : ∀ i, χ (.of (.inr i)) = if i = Fin.last g then -1 else 1) (f : isotypicPart χ)
    (h : ∀ (x : χ.ker) (i : Fin g), x.1 = .of (.inl i.castSucc) ∨ x.1 = .of (.inr i.castSucc) →
      f.1 (.ofMul x) = 0) : f = 0 := by
  obtain ⟨c, hc, rfl, hct⟩ := exists_crossed f (t := .of (.inr (Fin.last g))) (by simp [hb])
  let A (i : Fin (g + 1)) : SurfaceGroup (g + 1) := .of (.inl i)
  let B (i : Fin (g + 1)) : SurfaceGroup (g + 1) := .of (.inr i)
  have h1 (i : Fin g) : A i.castSucc ∈ zeros c hc := h ⟨_, ha _⟩ i (.inl rfl)
  have h2 (i : Fin g) : B i.castSucc ∈ zeros c hc :=
    h ⟨_, (hb _).trans (if_neg i.castSucc_lt_last.ne)⟩ i (.inr rfl)
  have h3 : A (Fin.last g) ∈ zeros c hc := by
    have hr : (List.ofFn fun i => ⁅A i, B i⁆).prod = 1 := by
      let x (i : Fin (g + 1) ⊕ Fin (g + 1)) := FreeGroup.of i
      have h := map_list_prod (PresentedGroup.mk {SurfaceGroup.relator (g + 1)})
        (List.ofFn fun i => ⁅x (.inl i), x (.inr i)⁆)
      rw [List.map_ofFn] at h
      exact h.symm.trans (PresentedGroup.one_of_mem rfl)
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at hr
    have hP : ⁅A (Fin.last g), B (Fin.last g)⁆ ∈ zeros c hc :=
      eq_inv_of_mul_eq_one_right hr ▸ inv_mem (Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact mul_mem (mul_mem (mul_mem (h1 i) (h2 i)) (inv_mem (h1 i))) (inv_mem (h2 i)))
    have h6 : c (A (Fin.last g) * B (Fin.last g) * (A (Fin.last g))⁻¹ * (B (Fin.last g))⁻¹) = 0 :=
      hP
    have h7 : c (B (Fin.last g))⁻¹ = 0 := (zeros c hc).inv_mem hct
    have h8 := hc (A (Fin.last g)) (A (Fin.last g))⁻¹
    have h9 : c 1 = 0 := one_mem (zeros c hc)
    rw [mul_inv_cancel, h9, ha] at h8
    rw [hc, hc, hc, h7, show c (B (Fin.last g)) = 0 from hct, map_mul, ha, hb, if_pos rfl] at h6
    show c (A (Fin.last g)) = 0
    simp at h6 h8
    omega
  have h4 : zeros c hc = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i | i, rfl⟩
    · exact i.lastCases h3 h1
    · exact i.lastCases hct h2
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  have h5 : x.toMul.1 ∈ zeros c hc := h4 ▸ Subgroup.mem_top _
  exact h5

/-- The sign of an element of the infinite dihedral group. -/
def sign : DihedralGroup 0 →* ℤˣ where
  toFun
    | r _ => 1
    | sr _ => -1
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> simp

/-- The amount by which an element of the infinite dihedral group moves the origin. -/
def amount : DihedralGroup 0 → ℤ
  | r i => i
  | sr i => -i

theorem amount_mul (x y : DihedralGroup 0) : amount (x * y) = amount x + sign x * amount y := by
  have h1 (i j : ℤ) : i + j = i + 1 * j := by rw [one_mul]
  have h2 (i j : ℤ) : -(j - i) = i + 1 * -j := by omega
  have h3 (i j : ℤ) : -(i + j) = -i + -1 * j := by omega
  have h4 (i j : ℤ) : j - i = -i + -1 * -j := by omega
  rcases x with i | i <;> rcases y with j | j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

/-- There is a class with any given values at the loops of the other handles. -/
theorem exists_apply_eq (ha : ∀ i, χ (.of (.inl i)) = 1)
    (hb : ∀ i, χ (.of (.inr i)) = if i = Fin.last g then -1 else 1) (v : Fin g ⊕ Fin g → ℤ) :
    ∃ f : isotypicPart χ, ∀ (x : χ.ker) (i : Fin g),
      (x.1 = .of (.inl i.castSucc) → f.1 (.ofMul x) = v (.inl i)) ∧
      (x.1 = .of (.inr i.castSucc) → f.1 (.ofMul x) = v (.inr i)) := by
  let A (i : Fin (g + 1)) : DihedralGroup 0 := i.lastCases 1 fun i => r (v (.inl i))
  let B (i : Fin (g + 1)) : DihedralGroup 0 := i.lastCases (sr 0) fun i => r (v (.inr i))
  have h : ∀ w ∈ ({SurfaceGroup.relator (g + 1)} : Set (FreeGroup _)),
      FreeGroup.lift (Sum.elim A B) w = 1 := by
    have hr (i j : ZMod 0) : ⁅r i, r j⁆ = 1 := by
      simp [commutatorElement_def, r_mul_r, ← sub_eq_add_neg]
    rintro _ rfl
    rw [SurfaceGroup.relator, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    refine i.lastCases ?_ fun i => ?_
    · simp [A, map_commutatorElement]
    · simpa [A, B, map_commutatorElement] using hr _ _
  let ρ : SurfaceGroup (g + 1) →* DihedralGroup 0 := PresentedGroup.toGroup h
  have hρ : sign.comp ρ = χ := by
    refine PresentedGroup.ext fun x => (congrArg sign (PresentedGroup.toGroup.of h)).trans ?_
    rcases x with i | i
    · rw [ha]
      refine i.lastCases ?_ fun i => ?_
      · simp [A]
      · simp only [A, Sum.elim_inl, Fin.lastCases_castSucc]
        rfl
    · rw [hb]
      refine i.lastCases ?_ fun i => ?_
      · simp only [B, Sum.elim_inr, Fin.lastCases_last]
        rfl
      · simp only [B, Sum.elim_inr, Fin.lastCases_castSucc, if_neg i.castSucc_lt_last.ne]
        rfl
  refine ⟨ofCrossed χ (fun x => amount (ρ x)) fun x y => ?_,
    fun x i => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [map_mul, amount_mul, ← hρ]
    rfl
  · refine (congrArg (fun y => amount (ρ y)) hx).trans ?_
    rw [PresentedGroup.toGroup.of]
    simp [A, amount]
  · refine (congrArg (fun y => amount (ρ y)) hx).trans ?_
    rw [PresentedGroup.toGroup.of]
    simp [B, amount]

/-- The Prym lattice of the double covering has rank `2g`. -/
theorem finrank_isotypicPart (ha : ∀ i, χ (.of (.inl i)) = 1)
    (hb : ∀ i, χ (.of (.inr i)) = if i = Fin.last g then -1 else 1) :
    Module.finrank ℤ (isotypicPart χ) = 2 * g := by
  let x : Fin g ⊕ Fin g → χ.ker := Sum.elim (fun i => ⟨.of (.inl i.castSucc), ha _⟩)
    fun i => ⟨.of (.inr i.castSucc), (hb _).trans (if_neg i.castSucc_lt_last.ne)⟩
  let F : isotypicPart χ →ₗ[ℤ] Fin g ⊕ Fin g → ℤ :=
    { toFun f i := f.1 (.ofMul (x i)), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hF : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_zero F).2 fun f hf => ?_, fun v => ?_⟩
    · refine eq_zero_of_apply_eq_zero ha hb f fun y i hy => hy.elim (fun hy => ?_) fun hy => ?_
      · exact (congrArg (fun z => f.1 (.ofMul z)) (Subtype.ext hy)).trans (congrFun hf (.inl i))
      · exact (congrArg (fun z => f.1 (.ofMul z)) (Subtype.ext hy)).trans (congrFun hf (.inr i))
    · obtain ⟨f, hf⟩ := exists_apply_eq ha hb v
      refine ⟨f, funext fun i => ?_⟩
      rcases i with i | i
      exacts [(hf (x (.inl i)) i).1 rfl, (hf (x (.inr i)) i).2 rfl]
  rw [(LinearEquiv.ofBijective F hF).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_fin, two_mul]

end Surface

end Published2.Links.Prym

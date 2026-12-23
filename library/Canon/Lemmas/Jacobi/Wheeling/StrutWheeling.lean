import Canon.Lemmas.Jacobi.Wheeling.LegBound
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing

/-!
# The terms of the wheels element on the powers of the strut

Bar-Natan, Le and Thurston, Lemma 6.3, term by term: the operator of the term `Ω_j` of degree `j`
of the wheels element sends the `d`-th power of the strut `⌢`, for the disjoint union of open
diagrams, to `C(d, j) 2^j j! · ⌢^(d - j) Ω_j`. The proof is theirs. With two colours `x` and `y`,
Taylor's formula writes `∂_c f` as the part without legs at `y` of `∂_c` at `y` applied to the
doubling `f(x + y)`. The doubling is multiplicative, and the doubling of the strut at `x` is the
sum of the struts at `x` and at `y` and of twice the strut from `x` to `y`. A strut at `y` has
both ends glued to `Ω_j`, and such terms vanish by the pseudo-linearity of `log Ω`; the struts at
`x` are not touched; and `Ω_j`, a combination of diagrams with `j` legs, is glued to exactly `j`
struts from `x` to `y`, in `j!` ways, which moves its legs to `x`.

## Main statements

* `Jacobi.TangleSpace.doubling_colourHom_strut`: the doubling of the strut.
* `Jacobi.TangleSpace.legFree_diffOp_struts_of_mem_balancedPart`: the pairing of a combination of
  open diagrams with `j` legs with struts between two colours.
* `Jacobi.diffOp_component_wheelsElement_strut_pow`: the value of `∂_{Ω_j}` on `⌢^d`.
-/

noncomputable section

namespace Jacobi

section movedLegs

variable {α : Type*} [DecidableEq α] {b c : Prop} [Decidable b] [Decidable c]

/-- At the first site, when it is not the second one, the legs of the set `T` are removed. -/
theorem movedLegs_of_left (hb : b) (hc : ¬ c) (T : Finset α) (l m : List α) :
    movedLegs b c T l m = l.filter fun a => a ∉ T := by
  unfold movedLegs
  simp [hb, hc]

/-- At the second site, when it is not the first one, the legs of the set `T` are added. -/
theorem movedLegs_of_right (hb : ¬ b) (hc : c) (T : Finset α) (l m : List α) :
    movedLegs b c T l m = l ++ m.filter fun a => a ∈ T := by
  unfold movedLegs
  simp [hb, hc]

end movedLegs

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- Moving one end of the strut at the colour `x` to the colour `y` gives the strut from `x` to
`y`. -/
theorem iso_struts_recolour_strut (κ : S → SiteKind) {x y : S} (hxy : x ≠ y) (i : Fin 2) :
    Iso κ (struts x y hxy 1)
      ((SmallDiagram.strut.placeAt x).recolour x y ({i} : Finset (Fin 2))) := by
  refine Iso.of_pair (Equiv.refl Empty)
    ((Equiv.sumComm (Fin 1) (Fin 1)).trans
      ((finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).trans (Equiv.swap 0 i))) ?_ fun s => ?_
  · rintro (⟨v, _⟩ | l)
    · exact v.elim
    · fin_cases i <;> rcases l with l | l <;> fin_cases l <;> rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    change movedLegs (s = x) (s = y) ({i} : Finset (Fin 2))
        ((SmallDiagram.strut.placeAt x).legs s : List (Fin 2))
        ((SmallDiagram.strut.placeAt x).legs x : List (Fin 2))
      = ((struts x y hxy 1).legs s).map _
    have hx1 : ((SmallDiagram.strut.placeAt x).legs x : List (Fin 2)) = ([0, 1] : List (Fin 2)) :=
      placeAt_legs_self x _
    by_cases hsx : s = x
    · subst hsx
      rw [hx1, struts_legs_left, movedLegs_of_left rfl hxy]
      fin_cases i <;> rfl
    · have h0 : ((SmallDiagram.strut.placeAt x).legs s : List (Fin 2)) = ([] : List (Fin 2)) :=
        placeAt_legs_of_ne x _ hsx
      rw [h0, hx1]
      by_cases hsy : s = y
      · subst hsy
        rw [struts_legs_right, movedLegs_of_right hsx rfl]
        fin_cases i <;> rfl
      · rw [struts_legs_of_ne x y hxy 1 hsx hsy, movedLegs_of_not _ _ hsx hsy]
        rfl

/-- Moving all the legs of an open diagram placed at the colour `x` to the colour `y` gives the
diagram placed at `y`. -/
theorem iso_placeAt_recolour_univ (κ : S → SiteKind) {x y : S} (hxy : x ≠ y)
    (C : TangleDiagram Unit) :
    Iso κ (C.placeAt y) ((C.placeAt x).recolour x y Finset.univ) := by
  refine Iso.of_sameLegs rfl (fun u => SiteKind.SameLegs.of_eq _ ?_) ..
  change (C.placeAt x).recolourLegs x y Finset.univ u = (C.placeAt y).legs u
  rw [recolourLegs_univ]
  by_cases hux : u = x
  · subst hux
    rw [if_pos rfl, if_neg hxy, placeAt_legs_of_ne y C hxy]
    rfl
  · rw [if_neg hux, placeAt_legs_of_ne x C hux]
    by_cases huy : u = y
    · subst huy
      rw [if_pos rfl, placeAt_legs_self, placeAt_legs_self]
      rfl
    · rw [if_neg huy, placeAt_legs_of_ne y C huy]
      rfl

/-- At a free colour, listing the legs of an open diagram in another order before placing it
there gives the same diagram. -/
theorem iso_placeAt_setLegs {κ : S → SiteKind} {x : S}
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk) (C : TangleDiagram Unit)
    {l : List C.L} (hl : l.Perm (C.legs ())) :
    Iso κ (C.placeAt x) ((C.setLegs () l).placeAt x) := by
  refine Iso.of_sameLegs rfl (fun u => ?_) ..
  by_cases hux : u = x
  · subst hux
    have h : (((C.setLegs () l).placeAt u).legs u).Perm ((C.placeAt u).legs u) := by
      rw [placeAt_legs_self, placeAt_legs_self, setLegs_legs_self C hl]
      exact hl
    rcases hx with hx | hx <;> rw [hx] <;> exact h
  · refine SiteKind.SameLegs.of_eq _ ?_
    exact (placeAt_legs_of_ne x _ hux).trans (placeAt_legs_of_ne x C hux).symm

end TangleDiagram

namespace TangleSpace

open TangleDiagram GradedCompletion

section strut

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {x y : S} (hxy : x ≠ y) (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

/-- An open diagram with its legs at the plain colour `x` is the diagram placed at `x`. -/
theorem colourHom_of (C : TangleDiagram Unit) :
    colourHom k κ x hx (of k _ C) = of k κ (C.placeAt x) := by
  rw [colourHom_apply, stack_one_def, union_of_of, unionAt_eq_placeAt_stack, ← of_mul_of,
    ← stack_one_def, mul_one]

/-- The doubling of the strut at the colour `x`: the struts at `x` and at `y` and twice the
strut from `x` to `y`. -/
theorem doubling_colourHom_strut :
    doubling κ x y hx hy (colourHom k κ x hx (of k _ SmallDiagram.strut))
      = (2 : k) • of k κ (struts x y hxy 1) + colourHom k κ x hx (of k _ SmallDiagram.strut)
        + colourHom k κ y hy (of k _ SmallDiagram.strut) := by
  have hp : ∀ F : Finset (Fin 2) → TangleSpace k κ,
      ∑ T ∈ ((SmallDiagram.strut.placeAt x).legs x).toFinset.powerset, F T
        = F ∅ + F {0} + F {1} + F Finset.univ := by
    intro F
    rw [placeAt_legs_self]
    change ∑ T ∈ ({∅, {0}, {1}, Finset.univ} : Finset (Finset (Fin 2))), F T = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]
  rw [colourHom_of, colourHom_of, doubling_of]
  refine (hp fun T => of k κ ((SmallDiagram.strut.placeAt x).recolour x y T)).trans ?_
  have h0 : of k κ ((SmallDiagram.strut.placeAt x).recolour x y ∅)
      = of k κ (SmallDiagram.strut.placeAt x) := by
    rw [recolour_empty]
  have h1 := of_iso (k := k) (iso_struts_recolour_strut κ hxy 0)
  have h2 := of_iso (k := k) (iso_struts_recolour_strut κ hxy 1)
  have h3 := of_iso (k := k) (iso_placeAt_recolour_univ κ hxy SmallDiagram.strut)
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2) h3).trans ?_
  rw [two_smul]
  abel

/-- The pairing of an open diagram `C` with `n` struts from the colour `x` to the colour `y`,
at `y`: `n!` times the diagram `C` with its legs at `x` when `C` has `n` legs, and zero
otherwise. -/
theorem legFree_diffOp_of_struts_colour (C : TangleDiagram Unit) (n : ℕ) :
    legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) (of k _ C) (of k κ (struts x y hxy n)))
      = if n = Fintype.card C.L then (n.factorial : k) • colourHom k κ x hx (of k _ C) else 0 := by
  rw [diffOp_of_of, TangleDiagram.legFree_diffOp_struts, colourHom_of]
  split_ifs with h
  · have key : ∀ l ∈ (C.legs ()).permutations,
        of k κ ((C.setLegs () l).placeAt x) = of k κ (C.placeAt x) := fun l hl =>
      of_iso (iso_placeAt_setLegs (Or.inl hx) C (List.mem_permutations.mp hl))
    rw [List.map_congr_left key, List.map_const', List.sum_replicate, List.length_permutations,
      ← TangleDiagram.numLegs, C.numLegs_unit, ← h, Nat.cast_smul_eq_nsmul]
  · rfl

/-- The pairing of a combination `c` of open diagrams with `j` legs with `n` struts from the
colour `x` to the colour `y`: `n!` times `c` with its legs at `x` when `n = j`, and zero
otherwise. -/
theorem legFree_diffOp_struts_of_mem_balancedPart {c : OpenSpace k} {j : ℕ}
    (hc : c ∈ OpenSpace.balancedPart k j) (n : ℕ) :
    legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) c (of k κ (struts x y hxy n)))
      = if n = j then (n.factorial : k) • colourHom k κ x hx c else 0 := by
  have key := OpenSpace.balancedPart_le_comap
    (legFree κ y (Or.inl hy) ∘ₗ (diffOp k y (Or.inl hy)).flip (of k κ (struts x y hxy n))
      - (if n = j then (n.factorial : k) else 0) • (colourHom k κ x hx).toLinearMap) ⊥ j
    (fun C _ hL => by
      rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        legFree_diffOp_of_struts_colour k κ hxy hx hy, hL, LinearMap.smul_apply,
        AlgHom.toLinearMap_apply, ite_smul, zero_smul, sub_self]) hc
  rw [Submodule.mem_comap, Submodule.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, ite_smul, zero_smul,
    sub_eq_zero] at key
  exact key

end strut

section colour

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {x : S} (hx : κ x = SiteKind.asterisk)

/-- The site `x` among the sites `S`, as the image of the one site of the open diagrams, with
its partial inverse. -/
theorem isPartialInv_const_unit (x : S) :
    Function.IsPartialInv (fun _ : Unit => x) fun s => if s = x then some () else none :=
  fun t s => by
    change (if s = x then some () else none) = some t ↔ x = s
    by_cases hs : s = x
    · rw [if_pos hs]
      exact ⟨fun _ => hs.symm, fun _ => rfl⟩
    · rw [if_neg hs]
      exact ⟨fun h' => absurd h' (Option.some_ne_none t).symm, fun h' => absurd h'.symm hs⟩

/-- Placing open diagrams at a plain colour is injective. -/
theorem colourHom_injective : Function.Injective (colourHom k κ x hx) := fun a b hab => by
  rw [colourHom_eq_embedSites x hx (isPartialInv_const_unit x),
    colourHom_eq_embedSites x hx (isPartialInv_const_unit x)] at hab
  exact embedSites_injective k _ κ (fun _ => hx) (isPartialInv_const_unit x) hab

/-- Placing open diagrams at a plain colour `x` carries the operators of open diagrams to the
operators at `x`. -/
theorem colourHom_diffOp (c b : OpenSpace k) :
    colourHom k κ x hx (diffOp k () (Or.inl rfl) c b)
      = diffOp k x (Or.inl hx) c (colourHom k κ x hx b) := by
  rw [colourHom_eq_embedSites x hx (isPartialInv_const_unit x),
    colourHom_eq_embedSites x hx (isPartialInv_const_unit x)]
  exact embedSites_diffOp k _ κ (isPartialInv_const_unit x) (fun _ => hx) () (Or.inl rfl)
    (Or.inl hx) c b

end colour

section wheels

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {x y : S} (hxy : x ≠ y) (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

include hxy in
/-- The pairing at the colour `y` of a term `Ω_j` of the wheels element with the doubling of a
power of the strut at the colour `x`. The doubling of the strut is the sum of the struts at `x`
and at `y` and of twice the strut from `x` to `y`; the terms with a strut at `y` are killed, and
`Ω_j` is paired with `j` struts from `x` to `y`. -/
theorem legFree_diffOp_component_wheelsElement_doubling_strut_pow (j d : ℕ) :
    legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) (component _ j (wheelsElement k))
        (doubling κ x y hx hy (colourHom k κ x hx (of k _ SmallDiagram.strut ^ d))))
      = ((d.choose j * 2 ^ j * j.factorial : ℕ) : k) •
          colourHom k κ x hx
            (of k _ SmallDiagram.strut ^ (d - j) * component _ j (wheelsElement k)) := by
  have hX : ∀ g : TangleSpace k κ, Commute g (colourHom k κ x hx (of k _ SmallDiagram.strut)) :=
    fun g => (mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κ hx _) g).symm
  have hY : ∀ g : TangleSpace k κ, Commute g (colourHom k κ y hy (of k _ SmallDiagram.strut)) :=
    fun g => (mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κ hy _) g).symm
  rw [map_pow, ← doublingAlgHom_apply, map_pow, doublingAlgHom_apply,
    doubling_colourHom_strut k κ hxy hx hy, (hY _).add_pow, map_sum, map_sum,
    Finset.sum_eq_single d]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, (hX _).add_pow,
      map_sum, map_sum]
    have hterm : ∀ m ∈ Finset.range (d + 1),
        legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) (component _ j (wheelsElement k))
          (((2 : k) • of k κ (struts x y hxy 1)) ^ m *
            colourHom k κ x hx (of k _ SmallDiagram.strut) ^ (d - m) * (d.choose m : ℕ)))
        = if m = j then ((d.choose m * 2 ^ m * m.factorial : ℕ) : k) •
            colourHom k κ x hx
              (of k _ SmallDiagram.strut ^ (d - m) * component _ j (wheelsElement k))
          else 0 := by
      intro m _
      rw [← nsmul_eq_mul', map_nsmul, map_nsmul, ← map_pow,
        diffOp_mul_of_legFree_eq κ y (Or.inl hy) _ _
          (legFree_colourHom κ y (Or.inl hy) hx hxy.symm _),
        legFree_mul, legFree_colourHom κ y (Or.inl hy) hx hxy.symm, smul_pow,
        ← of_struts_eq_pow, map_smul, map_smul,
        legFree_diffOp_struts_of_mem_balancedPart k κ hxy hx hy
          (component_wheelsElement_mem_balancedPart k j) m]
      split_ifs with h
      · rw [map_mul, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Nat.cast_smul_eq_nsmul k,
          smul_smul, mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κ hx _)]
        congr 1
        push_cast
        ring
      · rw [smul_zero, zero_mul, smul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by simpa using hj), zero_mul, zero_mul, Nat.cast_zero,
        zero_smul]
  · intro m hm hmd
    obtain ⟨e, he⟩ : ∃ e, d - m = e + 1 :=
      ⟨d - m - 1, by have := Finset.mem_range.mp hm; omega⟩
    rw [((hY _).pow_right _).eq, he, pow_succ', mul_assoc, mul_assoc]
    exact legFree_diffOp_colourHom_mul_eq_zero κ hy
      (fun C _ => diffOp_of_component_wheelsElement_eq_zero k C j)
      (of_mem_legSpan SmallDiagram.strut (by decide)) _
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

end wheels

end TangleSpace

open TangleSpace GradedCompletion in
/-- **The terms of the wheels element on the powers of the strut** (Bar-Natan, Le and Thurston,
Lemma 6.3, term by term). The operator of the term `Ω_j` of degree `j` of the wheels element
sends the `d`-th power `⌢^d` of the strut, for the disjoint union of open diagrams, to
`C(d, j) 2^j j! · ⌢^(d - j) Ω_j`, which is zero for `j > d`. -/
theorem diffOp_component_wheelsElement_strut_pow (k : Type*) [Field k] [CharZero k] (j d : ℕ) :
    diffOp k () (Or.inl rfl)
        (component (degreePart k fun _ : Unit => SiteKind.asterisk) j (wheelsElement k))
        (of k _ SmallDiagram.strut ^ d)
      = ((d.choose j * 2 ^ j * j.factorial : ℕ) : k) •
          (of k _ SmallDiagram.strut ^ (d - j) *
            component (degreePart k fun _ : Unit => SiteKind.asterisk) j (wheelsElement k)) := by
  have hκ : Fact (∀ s : Bool, (fun _ : Bool => SiteKind.asterisk) s = SiteKind.interval ∨
      (fun _ : Bool => SiteKind.asterisk) s = SiteKind.asterisk) := ⟨fun _ => Or.inr rfl⟩
  have hft : false ≠ true := Bool.false_ne_true
  refine colourHom_injective (fun _ : Bool => SiteKind.asterisk) (x := false) rfl ?_
  rw [colourHom_diffOp, map_smul,
    ← legFree_diffOp_component_wheelsElement_doubling_strut_pow k _ hft rfl rfl,
    ← legFree_colourHom (fun _ : Bool => SiteKind.asterisk) true (Or.inl rfl) rfl hft.symm
      (of k _ SmallDiagram.strut ^ d),
    legFree_diffOp_doubling]

end Jacobi

end

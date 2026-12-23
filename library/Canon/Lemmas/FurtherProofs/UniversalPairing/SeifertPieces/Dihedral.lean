/-
Homomorphisms from bordered Seifert groups to dihedral groups.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Realisation
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral quotients of bordered Seifert groups

A homomorphism from a bordered Seifert group to a dihedral group that takes the elements that keep
the orientation of the base, and only these, to rotations is given by the angles of the fibre, of
the cones and of the boundary circles, with one relation for each cone and one for the base, and by
arbitrary angles of the generators of the surface.

## Main definitions

* `UniversalPairing.rotationSign`: the character of a dihedral group that is trivial on rotations.
* `UniversalPairing.IsOriented`: homomorphisms that respect the characters.

## Main results

* `UniversalPairing.exists_isOriented`: the homomorphism with given angles.
* `UniversalPairing.IsOriented.sum_eq_zero`: the relation of the base.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered DihedralGroup

namespace UniversalPairing

/-- The character of a dihedral group that is trivial exactly on the rotations. -/
def rotationSign (N : ℕ) : DihedralGroup N →* ℤˣ where
  toFun
    | r _ => 1
    | sr _ => -1
  map_one' := rfl
  map_mul' := by rintro (a | a) (b | b) <;> simp

@[simp]
theorem rotationSign_r {N : ℕ} (i : ZMod N) : rotationSign N (r i) = 1 :=
  rfl

@[simp]
theorem rotationSign_sr {N : ℕ} (i : ZMod N) : rotationSign N (sr i) = -1 :=
  rfl

theorem exists_eq_r {N : ℕ} {a : DihedralGroup N} (h : rotationSign N a = 1) : ∃ i, a = r i := by
  rcases a with i | i
  · exact ⟨i, rfl⟩
  · rw [rotationSign_sr] at h
    exact absurd h (by decide)

/-- Conjugation of a rotation. -/
theorem conj_r {N : ℕ} (a : DihedralGroup N) (i : ZMod N) :
    a * r i * a⁻¹ = r ((((rotationSign N a : ℤˣ) : ℤ) : ZMod N) * i) := by
  rcases a with j | j <;> simp

variable {ε : Bool} {g q n : ℕ} {α : Fin q → ℕ} {β : Fin q → ℤ} {N : ℕ}

/-- The generator of a cone. -/
def coneElement (i : Fin q) : BorderedGroup ε g n α β :=
  PresentedGroup.of (some (cone (Fin.castAdd n i)))

theorem coneElement_pow (i : Fin q) :
    (coneElement i : BorderedGroup ε g n α β) ^ α i = fibre ^ (-β i) := by
  simpa [liftWord, coneGen, PresentedGroup.of, coneElement] using
    cone_pow_eq (ε := ε) (g := g) (n := n) (α := α) (β := β) i

/-- A homomorphism to a dihedral group that takes exactly the elements that keep the orientation to
rotations. -/
def IsOriented (f : BorderedGroup ε g n α β →* DihedralGroup N) : Prop :=
  ∀ y, rotationSign N (f y) = sign y

/-- The value of a generator of the surface with a given angle. -/
def surfaceValue (ε : Bool) (s : ZMod N) : DihedralGroup N :=
  cond ε (r s) (sr s)

theorem rotationSign_surfaceValue (s : ZMod N) :
    rotationSign N (surfaceValue ε s) = cond ε 1 (-1) := by
  cases ε <;> rfl

/-- The relator of the surface is trivial in a dihedral group. -/
theorem lift_surfaceWord {m : ℕ} (F : Gen ε g m → DihedralGroup N)
    (hF : ∀ p, rotationSign N (F (Sum.inr p)) = cond ε 1 (-1)) :
    FreeGroup.lift F (surfaceWord ε g m) = 1 := by
  rw [surfaceWord_eq, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  cases ε with
  | true =>
    obtain ⟨a, ha⟩ := exists_eq_r (hF (j, false))
    obtain ⟨b, hb⟩ := exists_eq_r (hF (j, true))
    simp [handleWord, ha, hb]
  | false =>
    have h := hF (j, ())
    rcases hj : F (Sum.inr (j, ())) with a | a
    · rw [hj, rotationSign_r] at h
      exact absurd h (by decide)
    · simp [handleWord, hj, pow_two]

/-- The product of rotations. -/
theorem prod_ofFn_r {m : ℕ} (s : Fin m → ZMod N) :
    (List.ofFn fun l => r (s l)).prod = r (∑ l, s l) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.prod_cons, ih, r_mul_r, Fin.sum_univ_succ]

/-- **Given angles are those of an oriented homomorphism** when they satisfy the relations. -/
theorem exists_isOriented (t : ZMod N) (x : Fin q → ZMod N) (z : Fin n → ZMod N)
    (v : Fin g × cond ε Bool Unit → ZMod N) (hx : ∀ i, α i * x i + β i * t = 0)
    (hsum : ∑ i, x i + ∑ j, z j = 0) :
    ∃ f : BorderedGroup ε g n α β →* DihedralGroup N, IsOriented f ∧ f fibre = r t ∧
      (∀ i, f (coneElement i) = r (x i)) ∧ (∀ j, f (periph j) = r (z j)) ∧
        ∀ p, f (PresentedGroup.of (some (Sum.inr p))) = surfaceValue ε (v p) := by
  let F : Gen ε g (q + n) → DihedralGroup N :=
    Sum.elim (fun l => r (Fin.append x z l)) fun p => surfaceValue ε (v p)
  have hF : ∀ a, rotationSign N (F a) = baseSign a := by
    rintro (l | p)
    · rfl
    · exact rotationSign_surfaceValue _
  let F' : Option (Gen ε g (q + n)) → DihedralGroup N := fun a => a.elim (r t) F
  have hlift : ∀ W, FreeGroup.lift F' (liftWord W) = FreeGroup.lift F W := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift F').comp liftWord) _
      fun a => by simp [liftWord, F']) W
  have hrels : ∀ W ∈ borderedRels ε g n α β, FreeGroup.lift F' W = 1 := by
    rintro W (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
    · have h := conj_r (F a) t
      rw [hF] at h
      simp only [map_mul, map_inv, map_zpow, fibreGen, FreeGroup.lift_apply_of, F',
        Option.elim_some, Option.elim_none, h, r_zpow, r_mul_r]
      simp [mul_comm]
    · rw [hlift, baseWord_eq, map_mul, lift_surfaceWord F fun p => rotationSign_surfaceValue _,
        mul_one, map_list_prod, List.map_ofFn]
      rw [show (FreeGroup.lift F) ∘ coneGen ε g = fun l => r (Fin.append x z l) from
        funext fun l => by simp [coneGen, F], prod_ofFn_r, Fin.sum_univ_add]
      simp [hsum]
    · simp only [map_mul, map_pow, map_zpow, fibreGen, FreeGroup.lift_apply_of, F',
        Option.elim_some, Option.elim_none, F, Sum.elim_inl, Fin.append_left, r_pow, r_zpow,
        r_mul_r]
      rw [mul_comm (x i), mul_comm t, hx, r_zero]
  have hof : ∀ a, PresentedGroup.toGroup hrels (PresentedGroup.of a) = F' a := fun a =>
    PresentedGroup.toGroup.of _
  refine ⟨PresentedGroup.toGroup hrels, ?_, hof _, fun i => (hof _).trans ?_,
    fun j => (hof _).trans ?_, fun p => hof _⟩
  · refine DFunLike.congr_fun (PresentedGroup.ext (φ := (rotationSign N).comp
      (PresentedGroup.toGroup hrels)) (ψ := sign) fun a => ?_)
    rw [MonoidHom.comp_apply, hof]
    cases a with
    | none => exact sign_fibre.symm
    | some a => exact (hF a).trans (sign_of a).symm
  · simp [F', F]
  · simp [F', F]

namespace IsOriented

variable {f : BorderedGroup ε g n α β →* DihedralGroup N} (hf : IsOriented f)
include hf

/-- The angles of the elements that keep the orientation. -/
theorem exists_eq_r {y : BorderedGroup ε g n α β} (hy : sign y = 1) : ∃ s, f y = r s :=
  UniversalPairing.exists_eq_r ((hf y).trans hy)

theorem exists_fibre : ∃ t, f fibre = r t :=
  hf.exists_eq_r sign_fibre

theorem exists_cone : ∃ x : Fin q → ZMod N, ∀ i, f (coneElement i) = r (x i) := by
  choose x hx using fun i => hf.exists_eq_r (y := coneElement i) ((sign_of _).trans rfl)
  exact ⟨x, hx⟩

theorem exists_periph : ∃ z : Fin n → ZMod N, ∀ j, f (periph j) = r (z j) := by
  choose z hz using fun j => hf.exists_eq_r (y := periph j) (sign_periph j)
  exact ⟨z, hz⟩

/-- **The relation of the base.** -/
theorem sum_eq_zero {x : Fin q → ZMod N} {z : Fin n → ZMod N}
    (hx : ∀ i, f (coneElement i) = r (x i)) (hz : ∀ j, f (periph j) = r (z j)) :
    ∑ i, x i + ∑ j, z j = 0 := by
  let F : Gen ε g (q + n) → DihedralGroup N := fun a => f (PresentedGroup.of (some a))
  have hlift : ∀ W, f (PresentedGroup.mk _ (liftWord W)) = FreeGroup.lift F W := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((f.comp (PresentedGroup.mk _)).comp liftWord) _
      fun a => by simp [liftWord, F, PresentedGroup.of]) W
  have h := (hlift (baseWord ε g (q + n))).symm.trans
    ((congrArg f mk_liftWord_baseWord).trans (map_one f))
  rw [baseWord_eq, map_mul, lift_surfaceWord F fun p => (hf _).trans (sign_of _), mul_one,
    map_list_prod, List.map_ofFn, show (FreeGroup.lift F) ∘ coneGen ε g =
      fun l => r (Fin.append x z l) from funext fun l => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) l
        · simpa [coneGen, F, coneElement] using hx i
        · simpa [coneGen, F, periph] using hz j,
    prod_ofFn_r, Fin.sum_univ_add, one_def, r.injEq] at h
  simpa using h

omit hf in
/-- The relation of a cone. -/
theorem cone_eq_zero {t : ZMod N} {x : Fin q → ZMod N} (ht : f fibre = r t)
    (hx : ∀ i, f (coneElement i) = r (x i)) (i : Fin q) : α i * x i + β i * t = 0 := by
  have h := congrArg f (coneElement_pow (ε := ε) (g := g) (n := n) (α := α) (β := β) i)
  rw [map_pow, map_zpow, hx, ht, r_pow, r_zpow, r.injEq] at h
  rw [mul_comm _ (x i), h]
  push_cast
  ring

/-- The angle of a conjugate. -/
theorem map_conj {w : BorderedGroup ε g n α β} {s : ZMod N} (hw : f w = r s)
    (y : BorderedGroup ε g n α β) :
    f (y * w * y⁻¹) = r ((((sign y : ℤˣ) : ℤ) : ZMod N) * s) := by
  rw [map_mul, map_mul, map_inv, hw, conj_r, hf]

end IsOriented

section Coprime

/-- The Euler number of the fibration without its boundary, modulo a number that is prime to the
multiplicities. -/
def eulerSum (N : ℕ) (α : Fin q → ℕ) (β : Fin q → ℤ) : ZMod N :=
  ∑ i, (β i : ZMod N) * (α i : ZMod N)⁻¹

variable (hN : ∀ i, (α i).Coprime N)
include hN

/-- Oriented homomorphisms with given angles of the fibre and of the boundary circles. -/
theorem exists_isOriented_of_coprime (t : ZMod N) (z : Fin n → ZMod N)
    (hz : ∑ j, z j = eulerSum N α β * t) :
    ∃ f : BorderedGroup ε g n α β →* DihedralGroup N, IsOriented f ∧ f fibre = r t ∧
      ∀ j, f (periph j) = r (z j) := by
  obtain ⟨f, hf, ht, -, hz, -⟩ := exists_isOriented (ε := ε) (g := g) (α := α) (β := β) t
    (fun i => -(β i * (α i : ZMod N)⁻¹ * t)) z 0 (fun i => by
      linear_combination (-(β i : ZMod N) * t) * ZMod.coe_mul_inv_eq_one _ (hN i)) (by
      rw [hz, eulerSum, Finset.sum_mul, Finset.sum_neg_distrib, neg_add_cancel])
  exact ⟨f, hf, ht, hz⟩

/-- The relation between the angles of the fibre and of the boundary circles. -/
theorem IsOriented.sum_periph {f : BorderedGroup ε g n α β →* DihedralGroup N} (hf : IsOriented f)
    {t : ZMod N} {z : Fin n → ZMod N} (ht : f fibre = r t) (hz : ∀ j, f (periph j) = r (z j)) :
    ∑ j, z j = eulerSum N α β * t := by
  obtain ⟨x, hx⟩ := hf.exists_cone
  rw [eq_neg_of_add_eq_zero_right (hf.sum_eq_zero hx hz), eulerSum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-(α i : ZMod N)⁻¹) * cone_eq_zero ht hx i +
    x i * ZMod.coe_mul_inv_eq_one _ (hN i)

end Coprime

end UniversalPairing

/-
Invariant forms normalised on the long roots: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.DrinfeldCategory.RootDatum

/-!
# Invariant forms normalised on the long roots

Let `T` be a maximal torus of a reductive group `G` over `ℂ`, `κ` a nondegenerate invariant
symmetric form on the Lie algebra of `G`, and `R` the root datum of `G` for a base of its roots.

The official `LieSubalgebra.IsLongRootNormalized` is about the form `κ`, and asks that the long
roots of every simple ideal have square length `2`.  The notion `Canon.RootDatum.IsNormalisedForm`
of the proofs is about the form that `κ` induces on the characters of `T`, and names the largest
symmetriser `L` of the Cartan datum.  The two agree when every component of the Dynkin diagram has a
symmetriser `L` and none has a larger one; otherwise no form is normalised in the second sense for
`L`.

## Main results

* `Published2.Links.RootSystem.isNormalisedForm_iff`: the two notions agree for reductive groups.
* `Published2.Links.RootSystem.isLongRootNormalized_iff_length`: the square lengths of the simple
  roots for a normalised form.
-/

noncomputable section

open LinearAlgebraicGroup Lie.SplitReductive
open scoped Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.RootSystem

section Datum

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ι : Type*} [Fintype ι] {α : ι → Module.Dual ℂ H} {S : IsDatum H κ ρ}
  {m : Type*} [Fintype m] {D : Canon.CartanDatum ι} (C : Chevalley S α)

/-- On a component of the Dynkin diagram the square lengths of the simple roots are proportional to
the symmetrisers. -/
theorem length_mul_d (hD : ∀ i j, D.a i j = C.cartan i j) {i j : ι} (h : C.Linked i j) :
    H.dualForm κ (α i) (α i) * D.d j = H.dualForm κ (α j) (α j) * D.d i := by
  induction h with
  | refl => rfl
  | @tail a b _ hab ih =>
    have h1 := C.length_mul_cartan a b
    have h2 : (D.d a : ℂ) * C.cartan a b = D.d b * C.cartan b a := by
      rw [← hD, ← hD]
      exact_mod_cast D.symmetrizable a b
    have h3 : (C.cartan a b : ℂ) ≠ 0 := by exact_mod_cast hab
    have h4 : (C.cartan b a : ℂ) ≠ 0 := by
      exact_mod_cast fun h => hab (C.cartan_eq_zero_symm h)
    have h5 : (D.d a : ℂ) ≠ 0 := by exact_mod_cast (D.d_pos a).ne'
    have h6 : H.dualForm κ (α a) (α a) * D.d b = H.dualForm κ (α b) (α b) * D.d a := by
      refine mul_right_cancel₀ h4 ?_
      linear_combination -H.dualForm κ (α a) (α a) * h2 + (D.d a : ℂ) * h1
    refine mul_right_cancel₀ h5 ?_
    linear_combination (D.d b : ℂ) * ih + (D.d i : ℂ) * h6

/-- An ideal with a nonzero vector of a component contains the component. -/
theorem compIdeal_le {ε : m → Module.Dual ℂ H} (W : C.IsWeightFamily ε) {I : LieIdeal ℂ g} {i : ι}
    {x : g} (hx : x ∈ C.comp i) (hx0 : x ≠ 0) (hxI : x ∈ I) : C.compIdeal W i ≤ I := by
  have hs := C.isSimple_compIdeal W i
  let x' : C.compIdeal W i := ⟨x, hx⟩
  rcases hs.eq_bot_or_eq_top (I.comap (C.compIdeal W i).incl) with h | h
  · have h1 : x' ∈ I.comap (C.compIdeal W i).incl := LieIdeal.mem_comap.2 hxI
    rw [h, LieSubmodule.mem_bot] at h1
    exact absurd (congrArg Subtype.val h1) hx0
  · intro y hy
    have h1 : (⟨y, hy⟩ : C.compIdeal W i) ∈ I.comap (C.compIdeal W i).incl := by
      rw [h]
      exact LieSubmodule.mem_top _
    exact LieIdeal.mem_comap.1 h1

/-- Let `L` be the largest symmetriser on every component of the Dynkin diagram.  An invariant form
is normalised in the official sense if and only if the square length of every simple root `αᵢ` is
`2 dᵢ / L`, where `dᵢ` is its symmetriser. -/
theorem isLongRootNormalized_iff_length {ε : m → Module.Dual ℂ H} (W : C.IsWeightFamily ε)
    (hD : ∀ i j, D.a i j = C.cartan i j) {L : ℕ} (hL : ∀ i, D.d i ≤ L)
    (hL' : ∀ i, ∃ j, C.Linked i j ∧ D.d j = L) (hinv : κ.lieInvariant g) :
    H.IsLongRootNormalized κ ↔
      ∀ i, (L : ℂ) * H.dualForm κ (α i) (α i) = 2 * D.d i := by
  constructor
  · intro hn i
    obtain ⟨a, hia, hmin, ha⟩ := C.exists_length_eq_two W hn i
    obtain ⟨b, hib, hb⟩ := hL' i
    have hlen : ∀ l, C.Linked i l → H.dualForm κ (α i) (α i) * (C.gram W i i : ℂ) =
        H.dualForm κ (α l) (α l) * (C.gram W l l : ℂ) := fun l hl => by
      induction hl with
      | refl => rfl
      | tail _ h ih => exact ih.trans (Chevalley.length_mul_gram W h)
    have h1 := (hlen a hia).symm.trans (hlen b hib)
    have h2 := length_mul_d C hD ((Chevalley.Linked.symm C hia).trans hib)
    rw [ha] at h1 h2
    rw [hb] at h2
    have h3 : (L : ℤ) * Chevalley.gram W b b = D.d a * Chevalley.gram W a a := by
      have : (L : ℂ) * (Chevalley.gram W b b : ℂ) = D.d a * (Chevalley.gram W a a : ℂ) := by
        linear_combination (Chevalley.gram W b b : ℂ) / 2 * h2 - (D.d a : ℂ) / 2 * h1
      exact_mod_cast this
    have h4 : D.d a = L := by
      refine le_antisymm (hL a) ?_
      by_contra! hlt
      have h5 := hmin b hib
      have h6 := Chevalley.gram_self_pos W a
      have h7 : (D.d a : ℤ) < L := by exact_mod_cast hlt
      nlinarith [mul_lt_mul_of_pos_right h7 (h6.trans_le h5),
        mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg (D.d a))]
    have h8 := length_mul_d C hD hia
    rw [h4, ha] at h8
    rw [mul_comm, h8]
  · intro h
    refine ⟨C.isBase.1, inferInstance, ⟨S.symm⟩, hinv, fun I hI β hβ hlong => ?_⟩
    obtain ⟨hβ0, x, hxI, hx0, hxβ⟩ := hβ
    obtain ⟨i, -, -, -, hle, l, hil, hl⟩ := C.exists_component W hβ0 (mem_rootVectors.2 hxβ) hx0
    obtain ⟨b, hib, hb⟩ := hL' i
    have hbI : C.e b ∈ I := compIdeal_le C W (hle (mem_rootVectors.2 hxβ)) hx0 hxI
      (C.e_mem_comp hib)
    obtain ⟨r, hr, hr'⟩ := hlong (α b)
      ⟨(C.isBase.2.1 b).1, C.e b, hbI, C.e_ne_zero b, mem_rootVectors.1 (C.e_mem b)⟩
    have hL0 : 0 < L := hb ▸ D.d_pos b
    have hL0' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL0.ne'
    have h1 := h b
    have h2 := h l
    rw [hb, hr', hl] at h1
    have h3 : (L : ℚ) = r * D.d l := by
      have : (L : ℂ) = r * D.d l := by linear_combination (r : ℂ) / 2 * h2 - h1 / 2
      exact_mod_cast this
    have h4 : D.d l = L := by
      refine le_antisymm (hL l) ?_
      have h5 : (r : ℚ) * D.d l ≤ 1 * D.d l :=
        mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
      rw [← h3, one_mul] at h5
      exact_mod_cast h5
    rw [h4] at h2
    rw [hl]
    exact mul_left_cancel₀ hL0' (h2.trans (mul_comm _ _))

end Datum

section Group

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [Fintype ι]
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} {D : Canon.CartanDatum ι}
  {X : Type*} [AddCommGroup X]

/-- The form that an invariant form `κ` on the Lie algebra induces on a lattice `X` identified with
the characters of the torus. -/
def weightForm (κ : LinearMap.BilinForm ℂ (lieAlgebra G)) (φ : X ≃ₗ[ℤ] characterLattice G T) :
    X →ₗ[ℤ] X →ₗ[ℤ] ℂ :=
  (Bridge.FormalRep.latticeForm (characterLattice G T)
    ((lieSubalgebra G T).dualForm κ)).compl₁₂ φ.toLinearMap φ.toLinearMap

/-- The value of the form on a lattice of weights. -/
@[simp]
theorem weightForm_apply (φ : X ≃ₗ[ℤ] characterLattice G T) (x y : X) :
    weightForm κ φ x y = (lieSubalgebra G T).dualForm κ (φ x) (φ y) :=
  rfl

/-- The form on the lattice of weights is nondegenerate when the invariant form is. -/
theorem injective_weightForm (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hnd : κ.Nondegenerate) (hsym : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (φ : X ≃ₗ[ℤ] characterLattice G T) :
    Function.Injective ((weightForm κ φ).liftBaseChange ℂ) := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  have h := Bridge.FormalRep.latticeForm_injective (S := hT.isDatum hG hnd hsym hinv) hP hT.1.1
    hT.2.1
  set B := Bridge.FormalRep.latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ)
  have hval : ∀ z x, (weightForm κ φ).liftBaseChange ℂ z x =
      B.liftBaseChange ℂ (φ.toLinearMap.baseChange ℂ z) (φ x) := fun z x => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c l => rfl
    | add a b ha hb => simp [map_add, ha, hb]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have hφ : Function.Injective (φ.toLinearMap.baseChange ℂ) := (φ.baseChange ℤ ℂ X _).injective
  refine hφ ((h ?_).trans (map_zero _).symm)
  rw [map_zero]
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := φ.surjective x
  rw [← hval, hz]
  rfl

/-- **The two notions of a normalised form agree for reductive groups.**  Let `R` be the root datum
of the reductive group `G` for a base `α` of its roots, with its lattice identified with the
characters of the maximal torus `T`, and let `κ` be a nondegenerate invariant symmetric form.  The
form on the lattice that `κ` induces is normalised in the sense of the proofs, with the number `L`,
if and only if `κ` is normalised in the official sense and `L` is the largest symmetriser on every
component of the Dynkin diagram. -/
theorem isNormalisedForm_iff (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hnd : κ.Nondegenerate) (hsym : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α) (R : Canon.RootDatum D X)
    (φ : X ≃ₗ[ℤ] characterLattice G T) (hroot : ∀ i, (φ (R.root i) : Module.Dual ℂ _) = α i)
    (hcoroot : ∀ i x, (R.coroot i x : ℂ) = 2 * (lieSubalgebra G T).dualForm κ (φ x) (α i) /
      (lieSubalgebra G T).dualForm κ (α i) (α i)) {L : ℕ} :
    R.IsNormalisedForm L (weightForm κ φ) ↔
      (lieSubalgebra G T).IsLongRootNormalized κ ∧ (∀ i, D.d i ≤ L) ∧
        ∀ i, ∃ j, Relation.ReflTransGen (fun a b => D.a a b ≠ 0) i j ∧ D.d j = L := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  have S := hT.isDatum hG hnd hsym hinv
  obtain ⟨C⟩ := nonempty_chevalley S hα
  have W := isWeightFamily_torusWeight hP hT.1.1 C
  have hD : ∀ i j, D.a i j = C.cartan i j := fun i j => by
    have h := hcoroot i (R.root j)
    rw [R.coroot_root, hroot, ← C.apply_h_eq, C.apply_h] at h
    exact_mod_cast h
  have hlink : ∀ i j, Relation.ReflTransGen (fun a b => D.a a b ≠ 0) i j ↔ C.Linked i j := by
    simp only [Chevalley.Linked, hD, implies_true]
  have hpair : ∀ i x, weightForm κ φ (R.root i) x =
      (lieSubalgebra G T).dualForm κ (α i) (α i) / 2 * (R.coroot i x : ℂ) := fun i x => by
    have h := C.length_ne_zero i
    rw [weightForm_apply, hroot, hcoroot, S.dualForm_comm (φ x : Module.Dual ℂ _) (α i)]
    field_simp
  have key : ∀ (_ : ∀ i, D.d i ≤ L) (_ : ∀ i, ∃ j, C.Linked i j ∧ D.d j = L),
      (lieSubalgebra G T).IsLongRootNormalized κ ↔
        ∀ i x, (L : ℂ) * weightForm κ φ (R.root i) x = D.d i * R.coroot i x := fun h h' => by
    refine (isLongRootNormalized_iff_length C W hD h h' hinv).trans (forall_congr' fun i => ?_)
    refine ⟨fun hi x => ?_, fun hi => ?_⟩
    · rw [hpair]
      linear_combination (R.coroot i x : ℂ) / 2 * hi
    · have := hi (R.root i)
      rw [hpair, R.coroot_root, D.a_self] at this
      push_cast at this
      linear_combination this
  simp only [hlink]
  constructor
  · rintro ⟨-, -, h3, h4, h5⟩
    simp only [hlink] at h4
    exact ⟨(key h3 h4).2 h5, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    refine ⟨fun x y => S.dualForm_comm _ _, injective_weightForm hG hT hnd hsym hinv φ, h3, ?_,
      (key h3 h4).1 h1⟩
    simpa only [hlink] using h4

end Group

end Published2.Links.RootSystem

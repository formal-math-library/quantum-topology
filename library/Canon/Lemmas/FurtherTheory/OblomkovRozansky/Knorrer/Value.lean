import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationValue
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ExteriorVacuum
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Chain
import Canon.MatrixFactorization.Equivariant.Sections
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The values of the extension from the upper space

Extended from the upper space to `𝒳_2`, a factorization `π_y^* E` becomes the product of `π̄^* E`
with the Koszul factorization whose columns are the entries of `Ad_{g₁}⁻¹ X` below the diagonal and
those of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` above it, up to corrections.

## Main definitions

* `FurtherTheory.UpperPart`: a space to which the points of `𝒳_2` project, without regard to these
  entries of `Ad_{g₁}⁻¹ X`.
* `FurtherTheory.KoszulForm`: a factorization has this form.

## Main results

* `FurtherTheory.exists_rightAdjoint_value`: the right adjoint of the restriction to the upper space
  has such values.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)
open scoped TensorProduct

namespace FurtherTheory

variable {n : ℕ}

/-- The matrix `Y₁ - Ad_{g₁⁻¹ g₂} Y₂`. -/
def dualMatrix (z : ConfigPoint n 2) : Matrix (Fin n) (Fin n) ℂ :=
  z.Y 0 - ((z.g 0)⁻¹ * z.g 1).val * z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val

/-- The map `π̄`: a point `(X, g₁, Y₁, g₂, Y₂)` goes to `(X̃, g₁⁻¹ g₂, Y₂)`, where `X̃` is
`Ad_{g₁}⁻¹ X` without the entries below the diagonal. -/
def reducedPart (z : ConfigPoint n 2) : ReducedPoint n :=
  ReducedPoint.mk (Matrix.of fun i j => if j < i then 0 else slicedMatrix z i j)
    ((z.g 0)⁻¹ * z.g 1) (z.Y 1) (fun _ _ h => if_pos h) (z.Y_strict 1)

/-- The two columns of the Koszul factorization: the entries of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` above the
diagonal, and those of `Ad_{g₁}⁻¹ X` below it. -/
def knorrerColumns (z : ConfigPoint n 2) : (Root n 1 → ℂ) × (Root n 1 → ℂ) :=
  (fun a => dualMatrix z a.row a.col, fun a => slicedMatrix z a.col a.row)

theorem potential_eq_trace (z : ConfigPoint n 2) :
    potential n z = (slicedMatrix z * dualMatrix z).trace := by
  have h : slicedMatrix z * dualMatrix z = ((z.g 0)⁻¹).val * (z.X * ((z.g 0).val * z.Y 0 *
      ((z.g 0)⁻¹).val - (z.g 1).val * z.Y 1 * ((z.g 1)⁻¹).val)) * (z.g 0).val := by
    simp only [slicedMatrix, dualMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Units.inv_mul, Matrix.mul_one, Units.val_mul, _root_.mul_inv_rev, inv_inv,
      Units.mul_inv_cancel_left]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rfl

theorem potential_sub_dropEntry (a : Root n 1) (z : ConfigPoint n 2) :
    potential n z - potential n (dropEntry a z) = slicedEntry a z * dualMatrix z a.row a.col := by
  have h : dualMatrix (dropEntry a z) = dualMatrix z := rfl
  rw [potential_eq_trace, potential_eq_trace, h, ← Matrix.trace_sub, ← Matrix.sub_mul,
    slicedMatrix_dropEntry, sub_sub_cancel]
  simp [Matrix.trace_single_mul]

theorem reducedPart_dropEntry (a : Root n 1) (z : ConfigPoint n 2) :
    reducedPart (dropEntry a z) = reducedPart z := by
  refine ReducedPoint.ext (Matrix.ext fun i j => ?_) rfl rfl
  show (if j < i then 0 else slicedMatrix (dropEntry a z) i j) =
    if j < i then 0 else slicedMatrix z i j
  split_ifs with h
  · rfl
  · rw [slicedMatrix_dropEntry, Matrix.sub_apply, Matrix.single_apply_of_ne, sub_zero]
    rintro ⟨rfl, rfl⟩
    exact h a.row_lt_col

theorem dualMatrix_mem (i j : Fin n) : (fun z => dualMatrix z i j) ∈ configRing n 2 := by
  have hg : ∀ i j, (fun z : ConfigPoint n 2 => ((z.g 0)⁻¹ * z.g 1).val i j) ∈ configRing n 2 :=
    matrixMul_mem (g_inv_mem_configRing 0) (g_mem_configRing 1)
  have hg' : ∀ i j, (fun z : ConfigPoint n 2 => (((z.g 0)⁻¹ * z.g 1)⁻¹).val i j) ∈
      configRing n 2 := fun i j => by
    simpa [_root_.mul_inv_rev] using matrixMul_mem (g_inv_mem_configRing 1) (g_mem_configRing 0) i j
  exact sub_mem (Y_mem_configRing 0 i j)
    (matrixMul_mem (matrixMul_mem hg (Y_mem_configRing 1)) hg' i j)

/-- A space to which the points of `𝒳_2` project, without regard to the entries of `Ad_{g₁}⁻¹ X`
below the diagonal. -/
class UpperPart {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (Z : BorelSpace G R₀ n 2) where
  /-- The projection of the points. -/
  part : ConfigPoint n 2 → Z.Point
  /-- The map of the groups. -/
  hom : EquivGroup (GL (Fin n) ℂ) n 2 → EquivGroup G n 2
  part_dropEntry : ∀ a z, part (dropEntry a z) = part z

instance : UpperPart (reducedSpace n) where
  part := reducedPart
  hom h := ((), h.2)
  part_dropEntry := reducedPart_dropEntry

section

open UpperPart (part)

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z : BorelSpace G R₀ n 2} [UpperPart Z]
  {F₀ : Z.Point → ℂ} (E : MixedFactorization Z F₀)

/-- A factorization over a space of points of `𝒳_2` is, up to corrections, the product of the
pullback of `E` with the Koszul factorization of the rows in `B`. -/
structure KoszulForm (B : Finset (Root n 1))
    {S : BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n 2} {F : S.Point → ℂ}
    (pt : S.Point → ConfigPoint n 2) (P : MixedFactorization S F) where
  /-- The Koszul differential with given columns. -/
  pair : (Root n 1 → ℂ) × (Root n 1 → ℂ) →ₗ[ℂ] Module.End ℂ P.carrier
  pair_pair : ∀ u v, pair u (pair u v) = (∑ a ∈ B, u.1 a * u.2 a) • v
  pair_eq_zero : ∀ u, (∀ a ∈ B, u.1 a = 0 ∧ u.2 a = 0) → pair u = 0
  sign_pair : ∀ u v, P.sign (pair u v) = -pair u (P.sign v)
  /-- The differential of the pullback. -/
  base : Z.Point → Module.End ℂ P.carrier
  base_pair : ∀ x u v, base x (pair u v) = -pair u (base x v)
  base_sign : ∀ x v, base x (P.sign v) = -P.sign (base x v)
  diff_empty : ∀ s v, P.diff ∅ s v =
    base (part (pt s)) v + pair (knorrerColumns (pt s)) v
  /-- The inclusion of the factorization. -/
  incl : E.carrier →ₗ[ℂ] P.carrier
  incl_injective : Function.Injective incl
  mem_range_incl : ∀ v, v ∈ LinearMap.range incl ↔ ∀ y, pair (0, y) v = 0
  sign_incl : ∀ w, P.sign (incl w) = incl (E.sign w)
  base_incl : ∀ x w, base x (incl w) = incl (E.diff ∅ x w)
  rep_incl : ∀ h w, P.rep h (incl w) = incl (E.rep (UpperPart.hom Z h) w)
  rep_pair : ∀ h u v, P.rep h (pair u v) = pair (fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ) * u.1 a,
    fun a => (normalWeight a h : ℂ) * u.2 a) (P.rep h v)

variable {E}

/-- A factorization with the operators of `E` has no rows. -/
def KoszulForm.ofEquiv {S : BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n 2}
    {F : S.Point → ℂ} {pt : S.Point → ConfigPoint n 2} {P : MixedFactorization S F}
    (e : E.carrier ≃ₗ[ℂ] P.carrier) (hs : ∀ w, P.sign (e w) = e (E.sign w))
    (hd : ∀ s w, P.diff ∅ s (e w) = e (E.diff ∅ (part (pt s)) w))
    (hr : ∀ h w, P.rep h (e w) = e (E.rep (UpperPart.hom Z h) w)) : KoszulForm E ∅ pt P where
  pair := 0
  pair_pair u v := by simp
  pair_eq_zero _ _ := rfl
  sign_pair u v := by simp
  base x := e.conj (E.diff ∅ x)
  base_pair x u v := by simp
  base_sign x v := by
    obtain ⟨w, rfl⟩ := e.surjective v
    simp [hs, sign_diff_empty, LinearEquiv.conj_apply]
  diff_empty s v := by
    obtain ⟨w, rfl⟩ := e.surjective v
    simp [hd, LinearEquiv.conj_apply]
  incl := e.toLinearMap
  incl_injective := e.injective
  mem_range_incl v := ⟨fun _ _ => rfl, fun _ => ⟨e.symm v, e.apply_symm_apply v⟩⟩
  sign_incl := hs
  base_incl x w := by simp [LinearEquiv.conj_apply]
  rep_incl := hr
  rep_pair h x v := by simp

section Step

variable {A : Finset (Root n 1)} {hA : IsWideClosed A} {a : Root n 1} (ha : a ∈ A)
  (hB : IsWideClosed (A.erase a))
  {M : MixedFactorization (entrySpace A hA) fun z => potential n z.1}
  (f : KoszulForm E Aᶜ Subtype.val M)

/-- The Koszul differential with one row more. -/
def KoszulForm.stepPair (a : Root n 1) :
    (Root n 1 → ℂ) × (Root n 1 → ℂ) →ₗ[ℂ] Module.End ℂ (M.carrier × M.carrier) where
  toFun u := (f.pair u).prodMap (f.pair u) +
    (u.2 a • LinearMap.inl ℂ _ _ ∘ₗ M.sign ∘ₗ LinearMap.snd ℂ M.carrier M.carrier +
      u.1 a • LinearMap.inr ℂ _ _ ∘ₗ M.sign ∘ₗ LinearMap.fst ℂ M.carrier M.carrier)
  map_add' u u' := LinearMap.ext fun v => Prod.ext (by simp; module) (by simp; module)
  map_smul' c u := LinearMap.ext fun v => Prod.ext (by simp [mul_smul]) (by simp [mul_smul])

theorem KoszulForm.stepPair_apply (u : (Root n 1 → ℂ) × (Root n 1 → ℂ))
    (v : M.carrier × M.carrier) : f.stepPair a u v =
      (f.pair u v.1 + u.2 a • M.sign v.2, f.pair u v.2 + u.1 a • M.sign v.1) :=
  Prod.ext (by simp [stepPair]) (by simp [stepPair])

include ha in
theorem KoszulForm.stepPair_stepPair (u : (Root n 1 → ℂ) × (Root n 1 → ℂ))
    (v : M.carrier × M.carrier) :
    f.stepPair a u (f.stepPair a u v) = (∑ b ∈ (A.erase a)ᶜ, u.1 b * u.2 b) • v := by
  rw [Finset.compl_erase, Finset.sum_insert (by simpa using ha), f.stepPair_apply,
    f.stepPair_apply]
  refine Prod.ext ?_ ?_
  · simp only [map_add, map_smul, f.pair_pair, f.sign_pair, M.sign_sign, Prod.smul_fst]
    module
  · simp only [map_add, map_smul, f.pair_pair, f.sign_pair, M.sign_sign, Prod.smul_snd]
    module

theorem KoszulForm.stepPair_eq_zero (u : (Root n 1 → ℂ) × (Root n 1 → ℂ))
    (hu : ∀ b ∈ (A.erase a)ᶜ, u.1 b = 0 ∧ u.2 b = 0) : f.stepPair a u = 0 :=
  LinearMap.ext fun v => by
    rw [Finset.compl_erase] at hu
    rw [f.stepPair_apply, f.pair_eq_zero u fun b hb => hu b (Finset.mem_insert_of_mem hb),
      (hu a (Finset.mem_insert_self _ _)).1, (hu a (Finset.mem_insert_self _ _)).2]
    simp

theorem KoszulForm.sign_stepPair (u : (Root n 1 → ℂ) × (Root n 1 → ℂ))
    (v : M.carrier × M.carrier) : M.sign.prodMap (-M.sign) (f.stepPair a u v) =
      -f.stepPair a u (M.sign.prodMap (-M.sign) v) := by
  rw [f.stepPair_apply, f.stepPair_apply]
  exact Prod.ext (by simp [f.sign_pair, add_comm]) (by simp [f.sign_pair])

theorem KoszulForm.base_stepPair (x : Z.Point) (u : (Root n 1 → ℂ) × (Root n 1 → ℂ))
    (v : M.carrier × M.carrier) : (f.base x).prodMap (f.base x) (f.stepPair a u v) =
      -f.stepPair a u ((f.base x).prodMap (f.base x) v) := by
  rw [f.stepPair_apply, f.stepPair_apply]
  exact Prod.ext (by simp [f.base_pair, f.base_sign, add_comm])
    (by simp [f.base_pair, f.base_sign, add_comm])

include ha in
theorem KoszulForm.mem_range_inl (v : M.carrier × M.carrier) :
    v ∈ LinearMap.range (LinearMap.inl ℂ M.carrier M.carrier ∘ₗ f.incl) ↔
      ∀ y, f.stepPair a (0, y) v = 0 := by
  have e : ∀ y, f.stepPair a (0, y) v =
      (f.pair (0, y) v.1 + y a • M.sign v.2, f.pair (0, y) v.2) := fun y => by
    rw [f.stepPair_apply]
    simp
  refine ⟨fun ⟨w, h⟩ y => ?_, fun h => ?_⟩
  · rw [e, ← h]
    simp [(f.mem_range_incl _).1 ⟨w, rfl⟩ y]
  · have h2 : v.2 = 0 := by
      have h1 := congrArg Prod.fst (h (Pi.single a 1))
      rw [e, f.pair_eq_zero _ fun b hb => ⟨rfl, Pi.single_eq_of_ne
        (by rintro rfl; exact Finset.mem_compl.1 hb ha) _⟩] at h1
      rw [← M.sign_sign v.2]
      simpa using congrArg M.sign h1
    obtain ⟨w, hw⟩ := (f.mem_range_incl v.1).2 fun y => by
      simpa [h2] using congrArg Prod.fst ((e y).symm.trans (h y))
    exact ⟨w, Prod.ext hw h2.symm⟩

theorem KoszulForm.diff_dropEntry (s : (entrySpace (A.erase a) hB).Point) (v : M.carrier) :
    M.diff ∅ ((entryStep (hA := hA) ha hB).retract s) v =
      f.base (part s.1) v + f.pair (knorrerColumns s.1) v := by
  have h : f.pair (knorrerColumns (dropEntry a s.1)) = f.pair (knorrerColumns s.1) :=
    sub_eq_zero.1 ((map_sub f.pair _ _).symm.trans (f.pair_eq_zero _ fun b hb => ⟨sub_self _, by
      refine sub_eq_zero.2 (slicedEntry_moveEntry_of_ne ?_ s.1 _)
      rintro rfl
      exact Finset.mem_compl.1 hb ha⟩))
  exact (f.diff_empty _ v).trans (congrArg₂ (· + ·)
    (congrArg (fun x => f.base x v) (UpperPart.part_dropEntry a s.1)) (congrArg (· v) h))

theorem KoszulForm.rep_pair_add (h : EquivGroup (GL (Fin n) ℂ) n 2)
    (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) (r : ℂ) (v w : M.carrier) :
    M.rep h (f.pair u v + r • M.sign w) =
      f.pair (fun b => (((normalWeight b h)⁻¹ : ℂˣ) : ℂ) * u.1 b,
        fun b => (normalWeight b h : ℂ) * u.2 b) (M.rep h v) + r • M.sign (M.rep h w) := by
  rw [map_add, f.rep_pair, _root_.map_smul, M.sign_rep]

theorem KoszulForm.rep_stepPair (h : EquivGroup (GL (Fin n) ℂ) n 2)
    (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) (v : M.carrier × M.carrier) :
    M.rep.prod (twistRep (entryStep (hA := hA) ha hB).line M.rep) h (f.stepPair a u v) =
      f.stepPair a (fun b => (((normalWeight b h)⁻¹ : ℂˣ) : ℂ) * u.1 b,
          fun b => (normalWeight b h : ℂ) * u.2 b)
        (M.rep.prod (twistRep (entryStep (hA := hA) ha hB).line M.rep) h v) := by
  have h₁ : ∀ x y : M.carrier, x + u.2 a • M.sign y = x + ((normalWeight a h : ℂ) * u.2 a) •
      M.sign ((((normalWeight a h)⁻¹ : ℂˣ) : ℂ) • y) := fun x y => by
    rw [_root_.map_smul, smul_smul, mul_right_comm, Units.mul_inv, one_mul]
  have h₂ : ∀ (c : ℂ) u' (x y : M.carrier), c • (f.pair u' x + u.1 a • M.sign y) =
      f.pair u' (c • x) + (c * u.1 a) • M.sign y := fun c u' x y => by
    rw [smul_add, smul_smul, _root_.map_smul]
  rw [f.stepPair_apply, f.stepPair_apply]
  exact Prod.ext ((f.rep_pair_add h u _ v.1 v.2).trans (h₁ _ _))
    ((congrArg ((((normalWeight a h)⁻¹ : ℂˣ) : ℂ) • ·) (f.rep_pair_add h u _ v.2 v.1)).trans
      (h₂ _ _ _ _))

/-- The push-forward to the points where one entry less vanishes has one row more. -/
def KoszulForm.step (hF : (fun z : (entrySpace (A.erase a) hB).Point => potential n z.1) ∈
      (entrySpace (A.erase a) hB).ring)
    (hF' : ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (entrySpace (A.erase a) hB).Point),
      potential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * potential n z.1) :
    KoszulForm E (A.erase a)ᶜ Subtype.val ((entryStep (hA := hA) ha hB).koszul M hF hF') where
  pair := f.stepPair a
  pair_pair := f.stepPair_stepPair ha
  pair_eq_zero := f.stepPair_eq_zero
  sign_pair := f.sign_stepPair
  base x := (f.base x).prodMap (f.base x)
  base_pair := f.base_stepPair
  base_sign x v := Prod.ext (f.base_sign x v.1) (by
    show f.base x (-M.sign v.2) = - -M.sign (f.base x v.2)
    rw [map_neg, f.base_sign])
  diff_empty s v := by
    let w : M.carrier × M.carrier := v
    have h := (entryStep (hA := hA) ha hB).koszul_diff_empty (F := fun z => potential n z.1) M
      hF hF' (y := fun s => dualMatrix s.1 a.row a.col) ⟨_, dualMatrix_mem a.row a.col, rfl⟩
      (fun s => potential_sub_dropEntry a s.1) s w
    refine h.trans (Prod.ext ?_ ?_)
    · refine (congrArg (· + _) (f.diff_dropEntry ha hB s w.1)).trans ((add_assoc _ _ _).trans
        (congrArg (f.base _ w.1 + ·) ?_))
      exact (congrArg Prod.fst (f.stepPair_apply (a := a) (knorrerColumns s.1) w)).symm
    · refine (congrArg (· + _) (f.diff_dropEntry ha hB s w.2)).trans ((add_assoc _ _ _).trans
        (congrArg (f.base _ w.2 + ·) ?_))
      exact (congrArg Prod.snd (f.stepPair_apply (a := a) (knorrerColumns s.1) w)).symm
  incl := LinearMap.inl ℂ _ _ ∘ₗ f.incl
  incl_injective := fun w w' h => f.incl_injective (congrArg Prod.fst h)
  mem_range_incl := f.mem_range_inl ha
  sign_incl w := Prod.ext (f.sign_incl w) (by
    show -M.sign 0 = 0
    rw [map_zero, neg_zero])
  base_incl x w := Prod.ext (f.base_incl x w) (map_zero (f.base x))
  rep_incl h w := Prod.ext (f.rep_incl h w)
    (map_zero (twistRep (entryStep (hA := hA) ha hB).line M.rep h))
  rep_pair := f.rep_stepPair ha hB

end Step

/-- The form does not change under the identification with the space of all points. -/
def KoszulForm.whole
    {V : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    [Fact ((configurationSpace n 2).IsClosedLocus V)] (hV : ∀ z, z ∈ V)
    {M : MixedFactorization ((configurationSpace n 2).restrictSpace V)
      fun z => potential n z.1} {B : Finset (Root n 1)} (f : KoszulForm E B Subtype.val M) :
    KoszulForm E B id ((toWhole (configurationSpace n 2) hV).pullbackObj M) where
  pair := f.pair
  pair_pair := f.pair_pair
  pair_eq_zero := f.pair_eq_zero
  sign_pair := f.sign_pair
  base := f.base
  base_pair := f.base_pair
  base_sign := f.base_sign
  diff_empty s v := (congrArg (fun k : M.carrier →ₗ[ℂ] M.carrier => k v)
    (comap_apply (toWhole (configurationSpace n 2) hV) M.diff ∅ s)).trans (f.diff_empty _ v)
  incl := f.incl
  incl_injective := f.incl_injective
  mem_range_incl := f.mem_range_incl
  sign_incl := f.sign_incl
  base_incl := f.base_incl
  rep_incl h w := (congrArg (fun g => M.rep g (f.incl w))
    (restrictHom_copies (toWhole (configurationSpace n 2) hV) h)).trans (f.rep_incl h w)
  rep_pair h u v := by
    have e := restrictHom_copies (toWhole (configurationSpace n 2) hV) h
    refine (congrArg (fun g => M.rep g (f.pair u v)) e).trans ((f.rep_pair h u v).trans ?_)
    exact congrArg (fun g => f.pair _ (M.rep g v)) e.symm

/-- The extension to `𝒳_2` of a factorization with the rows away from `A` has all rows. -/
theorem exists_koszulForm (A : Finset (Root n 1)) (hA : IsWideClosed A)
    {V : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    [Fact ((configurationSpace n 2).IsClosedLocus V)] (hV : V = entryLocus A hA)
    {M : MixedFactorization ((configurationSpace n 2).restrictSpace V)
      fun z => potential n z.1} (f : KoszulForm E Aᶜ Subtype.val M)
    {R : LargeHomotopyCategory ((configurationSpace n 2).restrictSpace V)
        (fun z => potential n z.1) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}
    (adj : ((configurationSpace n 2).inclusion V).pullbackHomotopy ⊣ R) :
    ∃ P : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (R.obj ((CategoryTheory.Quotient.functor _).obj M) ≅
        (CategoryTheory.Quotient.functor _).obj P) ∧
      Nonempty (KoszulForm E Finset.univ id P) := by
  induction A using Finset.strongInduction generalizing V with
  | _ A ih =>
    subst hV
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hV : ∀ z, z ∈ entryLocus (n := n) ∅ hA := fun z a ha => absurd ha (Finset.notMem_empty a)
      exact ⟨_, ⟨(adj.rightAdjointUniq (wholeEquivalence _ hV (potential n)).toAdjunction).app _⟩,
        ⟨Finset.compl_empty (α := Root n 1) ▸ f.whole hV⟩⟩
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      let e := entryStep (hA := hA) ha hB
      let i := (configurationSpace n 2).inclusion (entryLocus (A.erase a) hB)
      have hF : (fun z : (entrySpace (A.erase a) hB).Point => potential n z.1) ∈
          (entrySpace (A.erase a) hB).ring := ⟨_, potential_mem n, rfl⟩
      have hF' : ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (entrySpace (A.erase a) hB).Point),
          potential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * potential n z.1 := fun h z =>
        potential_smul h z.1
      obtain ⟨J, ⟨aJ⟩, -⟩ := e.exists_adjoints hF hF'
      obtain ⟨_, h⟩ := hasTwistedAdjoints_entryLocus (A.erase a) hB
      obtain ⟨R', ⟨a'⟩, -⟩ := h (potential n) (potential_mem n) potential_smul
      obtain ⟨P, ⟨p⟩, hP⟩ := ih _ (Finset.erase_ssubset ha) hB rfl (f.step ha hB hF hF') a'
      obtain ⟨q⟩ := e.nonempty_rightAdjoint_iso M hF hF' aJ
      exact ⟨P, ⟨(adj.rightAdjointUniq ((a'.comp aJ).ofNatIsoLeft
        (pullbackHomotopyComp e.incl i))).app _ ≪≫ R'.mapIso q ≪≫ p⟩, hP⟩

end

theorem reducedPart_eq_reducedPoint (z : (upperSpace n).Point) :
    reducedPart z.1 = reducedPoint z := by
  refine ReducedPoint.ext (Matrix.ext fun i j => ?_) rfl rfl
  show (if j < i then 0 else slicedMatrix z.1 i j) = slicedMatrix z.1 i j
  split_ifs with h
  · exact (z.2 h).symm
  · rfl

variable (E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)

/-- On the upper space there are no rows. -/
def upperForm : KoszulForm E ∅ Subtype.val (upperPullbackObj E) :=
  KoszulForm.ofEquiv (LinearEquiv.refl ℂ E.carrier) (fun _ => rfl)
    (fun s v => congrArg (fun x => E.diff ∅ x v) (reducedPart_eq_reducedPoint s).symm) fun _ _ => rfl

/-- The value of a right adjoint of the restriction to the upper space: the product of `π̄^* E` with
an exterior algebra, where the differential is the sum of that of `π̄^* E` and of the Koszul
differential, up to corrections. -/
theorem exists_rightAdjoint_value
    {R : LargeHomotopyCategory (upperSpace n)
        (fun z => potential n ((upperInclusion n).toFun z)) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}
    (adj : (upperInclusion n).pullbackHomotopy ⊣ R) :
    ∃ P : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (R.obj ((CategoryTheory.Quotient.functor _).obj (upperPullbackObj E)) ≅
        (CategoryTheory.Quotient.functor _).obj P) ∧
      ∃ gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier,
        (∀ z ω w, P.diff ∅ z (gens (ω ⊗ₜ w)) = gens (exteriorPair (knorrerColumns z) ω ⊗ₜ w +
          CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ (reducedPart z) w)) ∧
        (∀ ω w, P.sign (gens (ω ⊗ₜ w)) = gens (CliffordAlgebra.involute ω ⊗ₜ E.sign w)) ∧
        ∀ h ω w, P.rep h (gens (ω ⊗ₜ w)) = gens (ExteriorAlgebra.map (LinearMap.mulLeft ℂ
          fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ)) ω ⊗ₜ E.rep ((), h.2) w) := by
  obtain ⟨P, hP, ⟨f⟩⟩ := exists_koszulForm Finset.univ isWideClosed_univ entryLocus_univ.symm
    (Finset.compl_univ (α := Root n 1) ▸ upperForm E) adj
  obtain ⟨gens, h1, hmul⟩ := exists_exterior_equiv f.pair_pair f.incl_injective f.mem_range_incl
  have hinv : ∀ x : Root n 1 → ℂ, CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ x) =
      ExteriorAlgebra.ι ℂ (-x) := fun x => (CliffordAlgebra.involute_ι x).trans (map_neg _ x).symm
  have hneg : ∀ (x : Root n 1 → ℂ) v, -f.pair (x, 0) v = f.pair (-x, 0) v := fun x v => by
    rw [← LinearMap.neg_apply, ← map_neg]
    simp
  refine ⟨P, hP, gens, fun z ω w => ?_, fun ω w => ?_, fun h ω w => ?_⟩
  · rw [map_add, hmul, f.diff_empty, add_comm]
    exact congrArg (f.pair _ _ + ·) (apply_exterior_tmul h1 hmul (θ := fun x => -x)
      (s := CliffordAlgebra.involute) hinv
      (fun x v => (f.base_pair _ (x, 0) v).trans (hneg x _)) (f.base_incl _) ω w)
  · exact apply_exterior_tmul h1 hmul (θ := fun x => -x) hinv
      (fun x v => (f.sign_pair (x, 0) v).trans (hneg x _)) f.sign_incl ω w
  · refine apply_exterior_tmul h1 hmul (fun x => ExteriorAlgebra.map_apply_ι _ x)
      (fun x v => (f.rep_pair h (x, 0) v).trans ?_) (f.rep_incl h) ω w
    simp only [Pi.zero_apply, mul_zero]
    rfl

end FurtherTheory

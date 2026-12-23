/-
Maps of the ring and the modules of a triple given by values on the letters.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Official
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Derivation
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Frame

/-!
# Maps of cokernels

The ring of a triple is a free algebra modulo the values of a differential, and the modules are free
modules modulo the values of another one.  A map of the free algebra, and values on the bases of the
modules, that respect the relations give a map of the ring and semilinear maps of the modules.  A
product on the bases that respects the relations gives a product of the modules.

## Main results

* `KnotContact.exists_ringHom_cokernel`, `KnotContact.exists_cokernelMap`: maps out of the ring.
* `KnotContact.exists_left_cokernel`, `KnotContact.exists_leftMap`,
  `KnotContact.exists_right_cokernel`, `KnotContact.exists_rightMap`: maps out of the modules.
* `KnotContact.exists_isPairing_cokernel`: products of the modules.
* `KnotContact.closure_torusClass_union_letters`: the classes of the torus and the letters generate
  the ring.
-/

open MulOpposite Set

noncomputable section

namespace KnotContact

variable {A₀ A₁ B B' A₀' A₁' C C' : Type} {dA : A₁ → ChordAlgebra A₀}
  {dB : B' → B →₀ ChordAlgebra A₀} {dA' : A₁' → ChordAlgebra A₀'} {dB' : C' → C →₀ ChordAlgebra A₀'}

/-- A map of the free algebra that is zero on the relations gives a map of the ring. -/
theorem exists_ringHom_cokernel {R : Type} [Ring R] {φ : ChordAlgebra A₀ →+* R}
    (h : ∀ c, φ (dA c) = 0) : ∃ f : CokernelRing dA →+* R, ∀ z, f (toCokernelRing dA z) = φ z := by
  refine ⟨RingQuot.lift ⟨φ, ?_⟩, fun z ↦ RingQuot.lift_mkRingHom_apply ..⟩
  rintro _ _ ⟨c, rfl, rfl⟩
  exact (h c).trans (map_zero _).symm

/-- A map of the free algebras that carries relations to relations gives a map of the rings. -/
theorem exists_cokernelMap (φ : ChordAlgebra A₀ →+* ChordAlgebra A₀')
    (h : ∀ c, toCokernelRing dA' (φ (dA c)) = 0) : ∃ f : CokernelRing dA →+* CokernelRing dA',
      ∀ z, f (toCokernelRing dA z) = toCokernelRing dA' (φ z) :=
  exists_ringHom_cokernel (φ := (toCokernelRing dA').comp φ) h

section Classes

theorem leftClass_zero : leftClass dA dB 0 = 0 :=
  congrArg Submodule.Quotient.mk Finsupp.mapRange_zero

theorem leftClass_add (x y : B →₀ ChordAlgebra A₀) :
    leftClass dA dB (x + y) = leftClass dA dB x + leftClass dA dB y :=
  congrArg Submodule.Quotient.mk (Finsupp.mapRange_add (map_add _) x y)

theorem leftClass_smul (r : ChordAlgebra A₀) (x : B →₀ ChordAlgebra A₀) :
    leftClass dA dB (r • x) = toCokernelRing dA r • leftClass dA dB x :=
  congrArg Submodule.Quotient.mk (Finsupp.ext fun b ↦ map_mul (toCokernelRing dA) r (x b))

theorem rightClass_zero : rightClass dA dB 0 = 0 :=
  congrArg Submodule.Quotient.mk Finsupp.mapRange_zero

theorem rightClass_add (x y : B →₀ ChordAlgebra A₀) :
    rightClass dA dB (x + y) = rightClass dA dB x + rightClass dA dB y :=
  congrArg Submodule.Quotient.mk (Finsupp.mapRange_add (map_add _) x y)

theorem rightClass_smul (r : ChordAlgebra A₀) (x : B →₀ ChordAlgebra A₀) :
    rightClass dA dB (op r • x) = op (toCokernelRing dA r) • rightClass dA dB x :=
  congrArg Submodule.Quotient.mk (Finsupp.ext fun b ↦ map_mul (toCokernelRing dA) (x b) r)

end Classes

section Generators

variable (dA dB)

theorem torusClass_mul (γ δ : Multiplicative (ℤ × ℤ)) :
    torusClass dA (γ * δ) = torusClass dA γ * torusClass dA δ := by
  simp only [torusClass, wordElement, map_mul]

theorem torusClass_one : torusClass dA 1 = 1 := by
  simp only [torusClass, wordElement, map_one]

/-- The classes of the torus and the letters generate the ring. -/
theorem closure_torusClass_union_letters : Subring.closure (range (torusClass dA) ∪
    range fun a ↦ toCokernelRing dA (wordElement (chordLetter a))) = ⊤ := by
  refine top_unique fun r _ ↦ ?_
  obtain ⟨z, rfl⟩ := toCokernelRing_surjective dA r
  induction z using WordAlgebra.induction with
  | inl γ => exact Subring.subset_closure (Or.inl ⟨γ, rfl⟩)
  | letter a => exact Subring.subset_closure (Or.inr ⟨a, rfl⟩)
  | mul a b ha hb => exact map_mul (toCokernelRing dA) a b ▸ mul_mem (ha trivial) (hb trivial)
  | add a b ha hb => exact map_add (toCokernelRing dA) a b ▸ add_mem (ha trivial) (hb trivial)
  | smul r a ha => exact map_zsmul (toCokernelRing dA) r a ▸ zsmul_mem (ha trivial) r

/-- The basis generates the left module. -/
theorem span_leftClass_single :
    Submodule.span (CokernelRing dA) (range fun b ↦ leftClass dA dB (Finsupp.single b 1)) = ⊤ := by
  refine top_unique fun r _ ↦ ?_
  obtain ⟨x, rfl⟩ := leftClass_surjective dA dB r
  induction x using Finsupp.induction_linear with
  | zero => exact leftClass_zero (dA := dA) (dB := dB) ▸ zero_mem _
  | add x y hx hy => exact leftClass_add x y ▸ add_mem (hx trivial) (hy trivial)
  | single b r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, leftClass_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- The basis generates the right module. -/
theorem span_rightClass_single : Submodule.span (CokernelRing dA)ᵐᵒᵖ
    (range fun b ↦ rightClass dA dB (Finsupp.single b 1)) = ⊤ := by
  refine top_unique fun r _ ↦ ?_
  obtain ⟨x, rfl⟩ := rightClass_surjective dA dB r
  induction x using Finsupp.induction_linear with
  | zero => exact rightClass_zero (dA := dA) (dB := dB) ▸ zero_mem _
  | add x y hx hy => exact rightClass_add x y ▸ add_mem (hx trivial) (hy trivial)
  | single b r =>
    rw [← one_mul r, ← op_smul_eq_mul, ← Finsupp.smul_single, rightClass_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

end Generators

/-- The semilinear map out of a free module with given values on the basis. -/
private def sumMap {S S' P M : Type*} {X : Type} [Semiring S] [Semiring S'] [AddCommMonoid P]
    [Module S P] [AddCommMonoid M] [Module S' M] {σ : S →+* S'} (ρ : P →ₛₗ[σ] S') (m : X → M) :
    (X →₀ P) →ₛₗ[σ] M where
  toFun z := z.sum fun b p ↦ ρ p • m b
  map_add' z z' := Finsupp.sum_add_index' (fun b ↦ by simp) fun b p q ↦ by rw [map_add, add_smul]
  map_smul' s z := by
    rw [Finsupp.sum_smul_index' fun b ↦ by simp, Finsupp.smul_sum]
    simp only [map_smulₛₗ, smul_assoc]

section Modules

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  {φ : ChordAlgebra A₀ →+* R} {f : CokernelRing dA →+* R}

/-- Values on the basis of the left module that are zero on the relations give a map of it. -/
theorem exists_left_cokernel (hf : ∀ z, f (toCokernelRing dA z) = φ z) {F : B → M}
    (hF : ∀ c, ((dB c).sum fun b r ↦ φ r • F b) = 0) :
    ∃ g : (B →₀ CokernelRing dA) ⧸ leftRelations dA dB →+ M, (∀ r x, g (r • x) = f r • g x) ∧
      ∀ x, g (leftClass dA dB x) = x.sum fun b r ↦ φ r • F b := by
  let G := sumMap f.toSemilinearMap F
  have key (x : B →₀ ChordAlgebra A₀) : G (x.mapRange (toCokernelRing dA) (map_zero _)) =
      x.sum fun b r ↦ φ r • F b :=
    (Finsupp.sum_mapRange_index (h := fun b r ↦ f r • F b) fun b ↦ by simp).trans (by simp [hf])
  let g := (leftRelations dA dB).liftQ G (Submodule.span_le.2 (by
    rintro _ ⟨c, rfl⟩
    exact (key (dB c)).trans (hF c)))
  exact ⟨g.toAddMonoidHom, map_smulₛₗ g, key⟩

/-- Values on the basis of the right module that are zero on the relations give a map of it. -/
theorem exists_right_cokernel (hf : ∀ z, f (toCokernelRing dA z) = φ z) {F : B → N}
    (hF : ∀ c, ((dB c).sum fun b r ↦ op (φ r) • F b) = 0) :
    ∃ g : (B →₀ CokernelRing dA) ⧸ rightRelations dA dB →+ N,
      (∀ r x, g (op r • x) = op (f r) • g x) ∧
      ∀ x, g (rightClass dA dB x) = x.sum fun b r ↦ op (φ r) • F b := by
  let ρ : CokernelRing dA →ₛₗ[f.op] Rᵐᵒᵖ :=
    { toFun := fun r ↦ op (f r)
      map_add' := fun r s ↦ congrArg op (map_add f r s)
      map_smul' := fun s r ↦ congrArg op (map_mul f r s.unop) }
  let G := sumMap ρ F
  have key (x : B →₀ ChordAlgebra A₀) : G (x.mapRange (toCokernelRing dA) (map_zero _)) =
      x.sum fun b r ↦ op (φ r) • F b :=
    (Finsupp.sum_mapRange_index (h := fun b r ↦ op (f r) • F b) fun b ↦ by simp).trans
      (by simp [hf])
  let g := (rightRelations dA dB).liftQ G (Submodule.span_le.2 (by
    rintro _ ⟨c, rfl⟩
    exact (key (dB c)).trans (hF c)))
  exact ⟨g.toAddMonoidHom, fun r ↦ map_smulₛₗ g (op r), key⟩

/-- A product that carries relations to relations gives a product of the modules. -/
theorem exists_isPairing_cokernel {dC : C' → C →₀ ChordAlgebra A₀} {P : B → C → ChordAlgebra A₀}
    (hB : ∀ b c, toCokernelRing dA (extendProduct P (dB b) (Finsupp.single c 1)) = 0)
    (hC : ∀ b c, toCokernelRing dA (extendProduct P (Finsupp.single b 1) (dC c)) = 0) :
    ∃ μ : ((B →₀ CokernelRing dA) ⧸ leftRelations dA dB) →+
        ((C →₀ CokernelRing dA) ⧸ rightRelations dA dC) →+ CokernelRing dA,
      Cord.IsPairing μ ∧ ∀ x y, μ (leftClass dA dB x) (rightClass dA dC y) =
        toCokernelRing dA (extendProduct P x y) := by
  have h0 (b : B) (y : C →₀ ChordAlgebra A₀) : extendProduct P (Finsupp.single b 1) y =
      y.sum fun c s ↦ P b c * s := by
    rw [extendProduct, Finsupp.sum_single_index (by simp)]
    simp only [one_mul]
  have h1 (b : B) := @exists_right_cokernel A₀ A₁ C C' dA dC (CokernelRing dA) (CokernelRing dA) _ _
    Semiring.toOppositeModule (toCokernelRing dA) (RingHom.id _) (fun _ ↦ rfl)
    (fun c ↦ toCokernelRing dA (P b c)) fun c ↦ by
      have h := hC b c
      rw [h0, map_finsuppSum] at h
      simp only [map_mul] at h
      exact h
  choose h _ hh using h1
  have h2 (x : B →₀ ChordAlgebra A₀) (y : C →₀ ChordAlgebra A₀) : extendProduct P x y =
      y.sum fun c s ↦ extendProduct P x (Finsupp.single c 1) * s := by
    have h3 (c : C) : extendProduct P x (Finsupp.single c 1) = x.sum fun b r ↦ r * P b c :=
      Finsupp.sum_congr fun b _ ↦ by rw [Finsupp.sum_single_index (by simp), mul_one]
    simp only [h3, Finsupp.sum_mul]
    exact Finsupp.sum_comm ..
  have key (x : B →₀ ChordAlgebra A₀) (y : C →₀ ChordAlgebra A₀) :
      (x.sum fun b r ↦ toCokernelRing dA r • h b) (rightClass dA dC y) =
        toCokernelRing dA (extendProduct P x y) := by
    rw [extendProduct, map_finsuppSum]
    refine (map_finsuppSum (AddMonoidHom.eval (rightClass dA dC y)) _ _).trans
      (Finsupp.sum_congr fun b _ ↦ ?_)
    rw [map_finsuppSum]
    refine (congrArg (toCokernelRing dA (x b) * ·) (hh b y)).trans ((Finsupp.mul_sum ..).trans ?_)
    simp only [map_mul, mul_assoc]
    rfl
  obtain ⟨μ, hl, hμ⟩ := exists_left_cokernel (dA := dA) (dB := dB) (φ := toCokernelRing dA)
    (f := RingHom.id _) (F := h) (fun _ ↦ rfl) fun c ↦ by
      refine AddMonoidHom.ext fun y ↦ ?_
      obtain ⟨y, rfl⟩ := rightClass_surjective dA dC y
      rw [key, h2, map_finsuppSum]
      simp only [map_mul, hB, zero_mul]
      exact Finset.sum_const_zero
  have hμ' (x y) : μ (leftClass dA dB x) (rightClass dA dC y) =
      toCokernelRing dA (extendProduct P x y) := by rw [hμ, key]
  refine ⟨μ, ⟨fun r x y ↦ DFunLike.congr_fun (hl r x) y, fun r x y ↦ ?_⟩, hμ'⟩
  obtain ⟨x, rfl⟩ := leftClass_surjective dA dB x
  obtain ⟨y, rfl⟩ := rightClass_surjective dA dC y
  obtain ⟨r, rfl⟩ := toCokernelRing_surjective dA r
  rw [← rightClass_smul, hμ', hμ', h2, Finsupp.sum_smul_index' (by simp), h2 x y, ← map_mul,
    Finsupp.sum_mul]
  simp only [op_smul_eq_mul, mul_assoc]

end Modules

variable {φ : ChordAlgebra A₀ →+* ChordAlgebra A₀'} {f : CokernelRing dA →+* CokernelRing dA'}
  (hf : ∀ z, f (toCokernelRing dA z) = toCokernelRing dA' (φ z)) (F : B → C →₀ ChordAlgebra A₀')

include hf

/-- Values on the basis of the left module that carry relations to relations give a map of the left
modules. -/
theorem exists_leftMap
    (hF : ∀ c, leftClass dA' dB' ((dB c).sum fun b r ↦ φ r • F b) = 0) :
    ∃ g : ((B →₀ CokernelRing dA) ⧸ leftRelations dA dB) →ₛₗ[f]
        ((C →₀ CokernelRing dA') ⧸ leftRelations dA' dB'),
      ∀ x, g (leftClass dA dB x) = leftClass dA' dB' (x.sum fun b r ↦ φ r • F b) := by
  have key (x : B →₀ ChordAlgebra A₀) : leftClass dA' dB' (x.sum fun b r ↦ φ r • F b) =
      x.sum fun b r ↦ (toCokernelRing dA').comp φ r • leftClass dA' dB' (F b) :=
    (map_finsuppSum (AddMonoidHom.mk' (leftClass dA' dB') leftClass_add) _ _).trans
      (Finsupp.sum_congr fun b _ ↦ leftClass_smul _ _)
  obtain ⟨g, hg, hg'⟩ := exists_left_cokernel (φ := (toCokernelRing dA').comp φ) hf
    fun c ↦ (key (dB c)).symm.trans (hF c)
  exact ⟨{ g with map_smul' := hg }, fun x ↦ (hg' x).trans (key x).symm⟩

/-- Values on the basis of the right module that carry relations to relations give a map of the
right modules. -/
theorem exists_rightMap
    (hF : ∀ c, rightClass dA' dB' ((dB c).sum fun b r ↦ op (φ r) • F b) = 0) :
    ∃ g : ((B →₀ CokernelRing dA) ⧸ rightRelations dA dB) →ₛₗ[f.op]
        ((C →₀ CokernelRing dA') ⧸ rightRelations dA' dB'),
      ∀ x, g (rightClass dA dB x) = rightClass dA' dB' (x.sum fun b r ↦ op (φ r) • F b) := by
  have key (x : B →₀ ChordAlgebra A₀) : rightClass dA' dB' (x.sum fun b r ↦ op (φ r) • F b) =
      x.sum fun b r ↦ op ((toCokernelRing dA').comp φ r) • rightClass dA' dB' (F b) :=
    (map_finsuppSum (AddMonoidHom.mk' (rightClass dA' dB') rightClass_add) _ _).trans
      (Finsupp.sum_congr fun b _ ↦ rightClass_smul _ _)
  obtain ⟨g, hg, hg'⟩ := exists_right_cokernel (φ := (toCokernelRing dA').comp φ) hf
    fun c ↦ (key (dB c)).symm.trans (hF c)
  exact ⟨{ g with map_smul' := fun r ↦ hg r.unop }, fun x ↦ (hg' x).trans (key x).symm⟩

end KnotContact

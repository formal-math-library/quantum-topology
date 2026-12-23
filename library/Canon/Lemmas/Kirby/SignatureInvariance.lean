/-
The signature of a Kirby diagram is unchanged by 2-deformations.
-/
import Canon.Kirby.DiagramSignature
import Canon.Lemmas.Kirby.ChargeRelation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Invariance of the signature

A tuple of charges of a diagram is a charge with values in `ℝᴺ`, and its matrix of pairings is the
value of that charge for the outer product.  A quadratic form has a positive definite subspace of
dimension at least `N` exactly when some `N`-tuple has positive definite matrix of pairings, so
the invariance of `charges` gives that of the signature.
-/

noncomputable section

open Matrix

namespace Kirby.KirbyDiagram

variable {N : ℕ}

/-- The outer product of two tuples of numbers. -/
def outerProduct (N : ℕ) : (Fin N → ℝ) →+ (Fin N → ℝ) →+ Matrix (Fin N) (Fin N) ℝ :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun w => vecMulVec u w) fun w w' =>
    vecMulVec_add u w w') fun u u' => AddMonoidHom.ext fun w => add_vecMulVec u u' w

theorem outerProduct_apply (u w : Fin N → ℝ) (i j : Fin N) :
    outerProduct N u w i j = u i * w j :=
  rfl

/-- Two rows of numbers side by side. -/
def join {a c : ℕ} (u : Fin a → ℝ) (v : Fin c → ℝ) : Fin (a + c) → ℝ :=
  Fin.addCases u v

/-- The columns of a tuple of rows. -/
def columns {a : ℕ} (r : Fin N → Fin a → ℝ) : List (Fin N → ℝ) :=
  List.ofFn fun k i => r i k

theorem columns_injective {a : ℕ} : Function.Injective (columns : (Fin N → Fin a → ℝ) → _) :=
  fun _ _ h => funext fun i => funext fun k => congrFun (congrFun (List.ofFn_injective h) k) i

theorem eq_columns {a : ℕ} (X : List (Fin N → ℝ)) (h : X.length = a) :
    ∃ r : Fin N → Fin a → ℝ, X = columns r := by
  subst h
  exact ⟨fun i k => X[k] i, List.ofFn_getElem.symm⟩

theorem sum_columns {a : ℕ} (r : Fin N → Fin a → ℝ) :
    (columns r).sum = fun i => ∑ k, r i k := by
  funext i
  simp [columns, List.sum_ofFn]

theorem columns_append {a c : ℕ} (r : Fin N → Fin a → ℝ) (r' : Fin N → Fin c → ℝ) :
    (columns fun i => join (r i) (r' i)) = columns r ++ columns r' := by
  rw [columns, columns, columns, ← List.ofFn_fin_append]
  congr 1
  funext k i
  induction k using Fin.addCases <;> simp [join]

theorem beside_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {a c : ℕ}
    (f : V →ₗ[ℝ] (Fin a → ℝ)) (g : V →ₗ[ℝ] (Fin c → ℝ)) (x : V) :
    beside f g x = join (f x) (g x) := by
  funext k
  induction k using Fin.addCases <;> simp [beside, join]

theorem exchange_addCases {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    exchange a b (join u v) = join v u := by
  funext k
  induction k using Fin.addCases <;> simp [exchange, join, LinearMap.funLeft_apply]

theorem exists_addCases {a b : ℕ} (r : Fin N → Fin (a + b) → ℝ) :
    ∃ (u : Fin N → Fin a → ℝ) (v : Fin N → Fin b → ℝ), r = fun i => join (u i) (v i) :=
  ⟨fun i k => r i (Fin.castAdd b k), fun i k => r i (Fin.natAdd a k), funext fun i =>
    funext fun k => by induction k using Fin.addCases <;> simp [join]⟩

/-- Charges with values in `ℝᴺ` are tuples of real charges. -/
theorem charges_iff_exists {a b : ℕ} (D : KirbyDiagram a b) :
    ∀ X Y G, charges (outerProduct N) D X Y G ↔
      ∃ x : Fin N → Piece D → ℝ, (∀ i, x i ∈ chargeSpace D) ∧
        X = columns (fun i => bottomCharge D (x i)) ∧ Y = columns (fun i => topCharge D (x i)) ∧
        G = Matrix.of fun i j => linkingBilin D (x i) (x j) := by
  induction D with
  | id a =>
    intro X Y G
    constructor
    · rintro ⟨rfl, h, rfl⟩
      obtain ⟨r, rfl⟩ := eq_columns X h
      exact ⟨r, fun _ => trivial, rfl, rfl, by ext i j; rfl⟩
    · rintro ⟨x, -, rfl, rfl, rfl⟩
      exact ⟨rfl, List.length_ofFn .., by ext i j; rfl⟩
  | comp f g hf hg =>
    intro X Y G
    constructor
    · rintro ⟨Z, G₁, G₂, rfl, h, h'⟩
      obtain ⟨x, hx, rfl, rfl, rfl⟩ := (hf _ _ _).1 h
      obtain ⟨y, hy, e, rfl, rfl⟩ := (hg _ _ _).1 h'
      refine ⟨fun i => Sum.elim (x i) (y i), fun i => ⟨⟨hx i, hy i⟩,
        congrFun (columns_injective e) i⟩, rfl, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl, rfl⟩
      refine ⟨columns fun i => topCharge f (x i ∘ Sum.inl), _, _, ?_,
        (hf _ _ _).2 ⟨_, fun i => (hx i).1.1, rfl, rfl, rfl⟩,
        (hg _ _ _).2 ⟨fun i => x i ∘ Sum.inr, fun i => (hx i).1.2, ?_, rfl, rfl⟩⟩
      · rfl
      · exact congrArg columns (funext fun i => (hx i).2)
  | tensor f g hf hg =>
    intro X Y G
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, G₁, G₂, rfl, rfl, rfl, h, h'⟩
      obtain ⟨x, hx, rfl, rfl, rfl⟩ := (hf _ _ _).1 h
      obtain ⟨y, hy, rfl, rfl, rfl⟩ := (hg _ _ _).1 h'
      refine ⟨fun i => Sum.elim (x i) (y i), fun i => ⟨hx i, hy i⟩, ?_, ?_, rfl⟩
      · exact (columns_append _ _).symm.trans (congrArg columns (funext fun i => by
          exact (beside_apply (bottomCharge f ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g))
            (bottomCharge g ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g))
            (Sum.elim (x i) (y i))).symm))
      · exact (columns_append _ _).symm.trans (congrArg columns (funext fun i => by
          exact (beside_apply (topCharge f ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g))
            (topCharge g ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g))
            (Sum.elim (x i) (y i))).symm))
    · rintro ⟨x, hx, rfl, rfl, rfl⟩
      refine ⟨_, _, _, _, _, _, ?_, ?_, ?_,
        (hf _ _ _).2 ⟨fun i => x i ∘ Sum.inl, fun i => (hx i).1, rfl, rfl, rfl⟩,
        (hg _ _ _).2 ⟨fun i => x i ∘ Sum.inr, fun i => (hx i).2, rfl, rfl, rfl⟩⟩
      · exact (congrArg columns (funext fun i => beside_apply _ _ (x i))).trans (columns_append _ _)
      · exact (congrArg columns (funext fun i => beside_apply _ _ (x i))).trans (columns_append _ _)
      · rfl
  | crossing a b =>
    intro X Y G
    have hB : ∀ (u : Fin N → Fin a → ℝ) (v : Fin N → Fin b → ℝ),
        outerProduct N (columns u).sum (columns v).sum = Matrix.of fun i j =>
          linkingBilin (crossing a b) (join (u i) (v i)) (join (u j) (v j)) :=
        fun u v => by
      ext i j
      change _ = ((∑ k : Fin a, LinearMap.proj (Fin.castAdd b k) : (Fin (a + b) → ℝ) →ₗ[ℝ] ℝ))
        (join (u i) (v i)) * ((∑ k : Fin b, LinearMap.proj (Fin.natAdd a k) :
          (Fin (a + b) → ℝ) →ₗ[ℝ] ℝ)) (join (u j) (v j))
      simp [join, sum_columns, outerProduct_apply]
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl, rfl⟩
      obtain ⟨u, rfl⟩ := eq_columns u hu
      obtain ⟨v, rfl⟩ := eq_columns v hv
      exact ⟨fun i => join (u i) (v i), fun _ => trivial, (columns_append u v).symm,
        (columns_append v u).symm.trans (congrArg columns (funext fun i =>
          (exchange_addCases (u i) (v i)).symm)), hB u v⟩
    · rintro ⟨x, -, rfl, rfl, rfl⟩
      obtain ⟨u, v, rfl⟩ := exists_addCases x
      exact ⟨columns u, columns v, List.length_ofFn .., List.length_ofFn .., columns_append u v,
        (congrArg columns (funext fun i => exchange_addCases (u i) (v i))).trans
          (columns_append v u), (hB u v).symm⟩
  | crossingInv a b =>
    intro X Y G
    have hB : ∀ (u : Fin N → Fin a → ℝ) (v : Fin N → Fin b → ℝ),
        -outerProduct N (columns u).sum (columns v).sum = Matrix.of fun i j =>
          linkingBilin (crossingInv a b) (join (v i) (u i)) (join (v j) (u j)) :=
        fun u v => by
      ext i j
      change _ = -(((∑ k : Fin a, LinearMap.proj (Fin.natAdd b k) : (Fin (b + a) → ℝ) →ₗ[ℝ] ℝ))
        (join (v i) (u i)) * ((∑ k : Fin b, LinearMap.proj (Fin.castAdd a k) :
          (Fin (b + a) → ℝ) →ₗ[ℝ] ℝ)) (join (v j) (u j)))
      simp [join, sum_columns, outerProduct_apply]
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl, rfl⟩
      obtain ⟨u, rfl⟩ := eq_columns u hu
      obtain ⟨v, rfl⟩ := eq_columns v hv
      exact ⟨fun i => join (v i) (u i), fun _ => trivial, (columns_append v u).symm,
        (columns_append u v).symm.trans (congrArg columns (funext fun i =>
          (exchange_addCases (v i) (u i)).symm)), hB u v⟩
    · rintro ⟨x, -, rfl, rfl, rfl⟩
      obtain ⟨v, u, rfl⟩ := exists_addCases x
      exact ⟨columns u, columns v, List.length_ofFn .., List.length_ofFn .., columns_append v u,
        (congrArg columns (funext fun i => exchange_addCases (v i) (u i))).trans
          (columns_append u v), (hB u v).symm⟩
  | cup =>
    intro X Y G
    constructor
    · rintro ⟨rfl, ⟨c, rfl⟩, rfl⟩
      exact ⟨fun i _ => c i, fun _ => trivial, rfl, rfl, by ext i j; rfl⟩
    · rintro ⟨x, -, rfl, rfl, rfl⟩
      exact ⟨rfl, ⟨fun i => x i (), rfl⟩, by ext i j; rfl⟩
  | cap =>
    intro X Y G
    constructor
    · rintro ⟨rfl, ⟨c, rfl⟩, rfl⟩
      exact ⟨fun i _ => c i, fun _ => trivial, rfl, rfl, by ext i j; rfl⟩
    · rintro ⟨x, -, rfl, rfl, rfl⟩
      exact ⟨rfl, ⟨fun i => x i (), rfl⟩, by ext i j; rfl⟩
  | ring n =>
    intro X Y G
    constructor
    · rintro ⟨h, h₀, rfl, rfl⟩
      obtain ⟨r, rfl⟩ := eq_columns _ h
      rw [sum_columns] at h₀
      exact ⟨r, fun i => show (∑ k : Fin n, (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ)) (r i) = 0 from
        (LinearMap.sum_apply ..).trans (congrFun h₀ i), rfl, rfl,
        by ext i j; rfl⟩
    · rintro ⟨x, hx, rfl, rfl, rfl⟩
      exact ⟨List.length_ofFn .., (sum_columns _).trans (funext fun i =>
        by
        have h : (∑ k : Fin n, (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ)) (x i) = 0 := hx i
        exact (LinearMap.sum_apply ..).symm.trans h), rfl, by ext i j; rfl⟩

/-- A square matrix whose quadratic form is positive away from zero. -/
def IsPositive (G : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ c : Fin N → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G i j

/-- A quadratic form of a bilinear form is positive definite on a subspace of dimension at least
`N` exactly when some `N`-tuple has a positive matrix of values. -/
theorem le_sigPos_iff {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (B : LinearMap.BilinForm ℝ M) (W : Submodule ℝ M) :
    N ≤ sigPos (B.toQuadraticMap.restrict W) ↔
      ∃ x : Fin N → M, (∀ i, x i ∈ W) ∧ IsPositive (Matrix.of fun i j => B (x i) (x j)) := by
  have key : ∀ (x : Fin N → M) (c : Fin N → ℝ),
      B.toQuadraticMap (∑ i, c i • x i) = ∑ i, ∑ j, c i * c j * B (x i) (x j) := fun x c => by
    simp [LinearMap.sum_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring)
  constructor
  · intro h
    obtain ⟨V, hV, hp⟩ := exists_finrank_eq_sigPos_and_posDef (B.toQuadraticMap.restrict W)
    let b := Module.finBasisOfFinrankEq ℝ V hV
    let e : Fin N → V := fun i => b (Fin.castLE h i)
    have he : LinearIndependent ℝ e :=
      b.linearIndependent.comp _ (Fin.castLE_injective h)
    refine ⟨fun i => ((e i : W) : M), fun i => (e i : W).2, fun c hc => ?_⟩
    have h0 : ∑ i, c i • e i ≠ 0 := fun h0 =>
      hc (funext (Fintype.linearIndependent_iff.1 he c h0))
    have hpos := hp (∑ i, c i • e i) h0
    simp only [QuadraticMap.restrict_apply, Submodule.coe_sum, Submodule.coe_smul] at hpos
    simpa [key] using hpos
  · rintro ⟨x, hx, hG⟩
    let L : (Fin N → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ fun i => (⟨x i, hx i⟩ : W)
    have hL : ∀ c, c ≠ 0 → 0 < B.toQuadraticMap.restrict W (L c) := fun c hc => by
      have := hG c hc
      simp only [L, Fintype.linearCombination_apply, QuadraticMap.restrict_apply,
        Submodule.coe_sum, Submodule.coe_smul]
      simpa [key] using this
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun c hc => by
      by_contra hne
      simpa [hc] using hL c hne
    have hp : ((B.toQuadraticMap.restrict W).restrict L.range).PosDef := by
      rintro ⟨_, c, rfl⟩ hne
      exact hL c fun h0 => hne (Subtype.ext (by simp [h0]))
    have := le_sigPos_of_posDef _ hp
    rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at this

/-- The tuples of closed charges are the charges with values in `ℝᴺ` and zero ends. -/
theorem exists_cycles_iff {a b : ℕ} (D : KirbyDiagram a b) (P : Matrix (Fin N) (Fin N) ℝ → Prop) :
    (∃ x : Fin N → Piece D → ℝ, (∀ i, x i ∈ cycleSpace D) ∧
        P (Matrix.of fun i j => linkingBilin D (x i) (x j))) ↔
      ∃ G, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
        (columns (a := b) fun _ _ => 0) G ∧ P G := by
  constructor
  · rintro ⟨x, hx, hP⟩
    exact ⟨_, (charges_iff_exists D _ _ _).2 ⟨x, fun i => (hx i).1.1,
      congrArg columns (funext fun i => ((hx i).1.2).symm),
      congrArg columns (funext fun i => ((hx i).2).symm), rfl⟩, hP⟩
  · rintro ⟨G, h, hP⟩
    obtain ⟨x, hx, e, e', rfl⟩ := (charges_iff_exists D _ _ _).1 h
    exact ⟨x, fun i => ⟨⟨hx i, (congrFun (columns_injective e) i).symm⟩,
      (congrFun (columns_injective e') i).symm⟩, hP⟩

theorem le_sigPos_signature_iff {a b : ℕ} (D : KirbyDiagram a b) :
    N ≤ sigPos ((linkingForm D).restrict (cycleSpace D)) ↔
      ∃ G, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
        (columns (a := b) fun _ _ => 0) G ∧
        IsPositive G :=
  (le_sigPos_iff _ _).trans (exists_cycles_iff D IsPositive)

theorem le_sigNeg_signature_iff {a b : ℕ} (D : KirbyDiagram a b) :
    N ≤ sigNeg ((linkingForm D).restrict (cycleSpace D)) ↔
      ∃ G, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
        (columns (a := b) fun _ _ => 0) G ∧
        IsPositive (-G) := by
  have h : -((linkingForm D).restrict (cycleSpace D)) =
      (-linkingBilin D).toQuadraticMap.restrict (cycleSpace D) := by
    ext
    simp [linkingForm]
  rw [← sigPos_neg, h, le_sigPos_iff, ← exists_cycles_iff D fun G => IsPositive (-G)]
  rfl

/-- The signature of a diagram is unchanged by 2-deformations. -/
theorem TwoDeformation.signature_eq {a b : ℕ} {f g : KirbyDiagram a b} (h : TwoDeformation f g) :
    f.signature = g.signature := by
  have hc : ∀ (N : ℕ) X Y G, charges (outerProduct N) f X Y G ↔ charges (outerProduct N) g X Y G :=
    fun N => h.charges_iff (outerProduct N)
  have hp : sigPos ((linkingForm f).restrict (cycleSpace f)) =
      sigPos ((linkingForm g).restrict (cycleSpace g)) := eq_of_forall_le_iff fun N => by
    simp only [le_sigPos_signature_iff, hc]
  have hn : sigNeg ((linkingForm f).restrict (cycleSpace f)) =
      sigNeg ((linkingForm g).restrict (cycleSpace g)) := eq_of_forall_le_iff fun N => by
    simp only [le_sigNeg_signature_iff, hc]
  rw [signature, signature, hp, hn]

end Kirby.KirbyDiagram

end

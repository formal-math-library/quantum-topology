/-
The front boundary decides how a diagram shifts the signature of the diagrams around it.
-/
import Canon.Kirby.CobordismCategory
import Canon.Kirby.HandlebodySignature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Signature and front boundary

Two diagrams with equivalent front boundaries may be put in the place of one another inside any
larger diagram, and the signature of the larger diagram then changes by one and the same integer.
Deleting a separate unknot of framing `±1` takes a summand `±c²` away from the form; trading a
dotted unknot for a circle replaces the restriction to the kernel of a functional `ℓ` by the form
with a further variable `c` and the term `2cℓ`, of the same signature.
-/

noncomputable section

open Matrix

namespace Kirby.KirbyDiagram

/-- A diagram with a hole of `a` bottom and `b` top ends. -/
inductive Context (a b : ℕ) : ℕ → ℕ → Type
  | hole : Context a b a b
  | compBelow {A B C : ℕ} (f : KirbyDiagram A B) (T : Context a b B C) : Context a b A C
  | compAbove {A B C : ℕ} (T : Context a b A B) (g : KirbyDiagram B C) : Context a b A C
  | tensorLeft {A B A' B' : ℕ} (f : KirbyDiagram A B) (T : Context a b A' B') :
      Context a b (A + A') (B + B')
  | tensorRight {A B A' B' : ℕ} (T : Context a b A B) (g : KirbyDiagram A' B') :
      Context a b (A + A') (B + B')

namespace Context

variable {a b a' b' : ℕ}

/-- The hole filled by a diagram. -/
def fill : {A B : ℕ} → Context a b A B → KirbyDiagram a b → KirbyDiagram A B
  | _, _, hole, f => f
  | _, _, compBelow g T, f => g.comp (T.fill f)
  | _, _, compAbove T g, f => (T.fill f).comp g
  | _, _, tensorLeft g T, f => g.tensor (T.fill f)
  | _, _, tensorRight T g, f => (T.fill f).tensor g

/-- A context in the hole of another one. -/
def trans : {A B : ℕ} → Context a b A B → Context a' b' a b → Context a' b' A B
  | _, _, hole, U => U
  | _, _, compBelow g T, U => compBelow g (T.trans U)
  | _, _, compAbove T g, U => compAbove (T.trans U) g
  | _, _, tensorLeft g T, U => tensorLeft g (T.trans U)
  | _, _, tensorRight T g, U => tensorRight (T.trans U) g

/-- Filling a composite context is filling twice. -/
theorem fill_trans {A B : ℕ} (T : Context a b A B) (U : Context a' b' a b)
    (f : KirbyDiagram a' b') : (T.trans U).fill f = T.fill (U.fill f) := by
  induction T <;> simp only [trans, fill, *]

/-- Filling respects 2-deformations. -/
theorem fill_deformation {A B : ℕ} (T : Context a b A B) {f g : KirbyDiagram a b}
    (h : TwoDeformation f g) : TwoDeformation (T.fill f) (T.fill g) := by
  induction T with
  | hole => exact h
  | compBelow D T ih => exact .comp_congr (.refl _) ih
  | compAbove T D ih => exact .comp_congr ih (.refl _)
  | tensorLeft D T ih => exact .tensor_congr (.refl _) ih
  | tensorRight T D ih => exact .tensor_congr ih (.refl _)

end Context

/-- The bottom charges of diagrams side by side. -/
theorem bottomCharge_tensor {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d)
    (x : Piece f → ℝ) (y : Piece g → ℝ) :
    bottomCharge (f.tensor g) (Sum.elim x y) = join (bottomCharge f x) (bottomCharge g y) :=
  beside_apply (bottomCharge f ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g))
    (bottomCharge g ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g)) (Sum.elim x y)

/-- The top charges of diagrams side by side. -/
theorem topCharge_tensor {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d)
    (x : Piece f → ℝ) (y : Piece g → ℝ) :
    topCharge (f.tensor g) (Sum.elim x y) = join (topCharge f x) (topCharge g y) :=
  beside_apply (topCharge f ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inl : Piece f → Piece f ⊕ Piece g))
    (topCharge g ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inr : Piece g → Piece f ⊕ Piece g)) (Sum.elim x y)

/-- The charges of a filled context, when the hole keeps the charges of its strands and gives a
value related to their total, are the charges of the context with parallel strands in the hole,
with that value added; the total is a linear functional of them. -/
theorem exists_holeTotal {n A B : ℕ} (T : Context n n A B) :
    ∃ ℓ : (Piece (T.fill (KirbyDiagram.id n)) → ℝ) →ₗ[ℝ] ℝ, ∀ (N : ℕ) (f : KirbyDiagram n n)
      (E : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ → Prop),
      (∀ X Y G, charges (outerProduct N) f X Y G ↔ X = Y ∧ X.length = n ∧ E X.sum G) →
      ∀ X Y G, charges (outerProduct N) (T.fill f) X Y G ↔
        ∃ (x : Fin N → Piece (T.fill (KirbyDiagram.id n)) → ℝ) (e : Matrix (Fin N) (Fin N) ℝ),
          (∀ i, x i ∈ chargeSpace (T.fill (KirbyDiagram.id n))) ∧
          X = columns (fun i => bottomCharge (T.fill (KirbyDiagram.id n)) (x i)) ∧
          Y = columns (fun i => topCharge (T.fill (KirbyDiagram.id n)) (x i)) ∧
          E (fun i => ℓ (x i)) e ∧
          G = Matrix.of (fun i j => linkingBilin (T.fill (KirbyDiagram.id n)) (x i) (x j)) + e := by
  induction T with
  | hole =>
    refine ⟨∑ k : Fin n, (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ), fun N f E hf X Y G => ?_⟩
    have hℓ : ∀ r : Fin N → Fin n → ℝ, (columns r).sum =
        fun i => (∑ k : Fin n, (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ)) (r i) := fun r => by
      funext i
      simp [sum_columns, LinearMap.sum_apply]
    refine (hf X Y G).trans ⟨?_, ?_⟩
    · rintro ⟨rfl, hX, hE⟩
      obtain ⟨r, rfl⟩ := eq_columns X hX
      refine ⟨r, G, fun _ => trivial, rfl, rfl, (hℓ r) ▸ hE, ?_⟩
      ext i j
      exact (zero_add _).symm
    · rintro ⟨x, e, -, rfl, rfl, hE, rfl⟩
      have h0 : Matrix.of (fun i j => linkingBilin (KirbyDiagram.id n) (x i) (x j)) + e = e := by
        ext i j
        exact zero_add _
      refine ⟨rfl, List.length_ofFn .., ?_⟩
      have hs : (columns fun i => bottomCharge (KirbyDiagram.id n) (x i)).sum = _ := hℓ x
      exact (congrArg₂ E hs h0).mpr hE
  | compBelow D T ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    refine ⟨ℓ ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr, fun N f E hf X Y G => ?_⟩
    constructor
    · rintro ⟨Z, G₁, G₂, rfl, h, h'⟩
      obtain ⟨x, hx, rfl, rfl, rfl⟩ := (charges_iff_exists D _ _ _).1 h
      obtain ⟨y, e, hy, eq, rfl, hE, rfl⟩ := (hℓ N f E hf _ _ _).1 h'
      exact ⟨fun i => Sum.elim (x i) (y i), e,
        fun i => ⟨⟨hx i, hy i⟩, congrFun (columns_injective eq) i⟩, rfl, rfl, hE,
        (add_assoc _ _ _).symm⟩
    · rintro ⟨x, e, hx, rfl, rfl, hE, rfl⟩
      exact ⟨columns fun i => topCharge D (x i ∘ Sum.inl), _, _, add_assoc _ _ _,
        (charges_iff_exists D _ _ _).2 ⟨fun i => x i ∘ Sum.inl, fun i => (hx i).1.1, rfl, rfl, rfl⟩,
        (hℓ N f E hf _ _ _).2 ⟨fun i => x i ∘ Sum.inr, e, fun i => (hx i).1.2,
          congrArg columns (funext fun i => (hx i).2), rfl, hE, rfl⟩⟩
  | compAbove T D ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    refine ⟨ℓ ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl, fun N f E hf X Y G => ?_⟩
    constructor
    · rintro ⟨Z, G₁, G₂, rfl, h, h'⟩
      obtain ⟨x, e, hx, rfl, rfl, hE, rfl⟩ := (hℓ N f E hf _ _ _).1 h
      obtain ⟨y, hy, eq, rfl, rfl⟩ := (charges_iff_exists D _ _ _).1 h'
      exact ⟨fun i => Sum.elim (x i) (y i), e,
        fun i => ⟨⟨hx i, hy i⟩, congrFun (columns_injective eq) i⟩, rfl, rfl, hE,
        add_right_comm _ _ _⟩
    · rintro ⟨x, e, hx, rfl, rfl, hE, rfl⟩
      exact ⟨columns fun i => topCharge (T.fill (KirbyDiagram.id n)) (x i ∘ Sum.inl), _, _,
        add_right_comm _ _ _,
        (hℓ N f E hf _ _ _).2 ⟨fun i => x i ∘ Sum.inl, e, fun i => (hx i).1.1, rfl, rfl, hE, rfl⟩,
        (charges_iff_exists D _ _ _).2 ⟨fun i => x i ∘ Sum.inr, fun i => (hx i).1.2,
          congrArg columns (funext fun i => (hx i).2), rfl, rfl⟩⟩
  | tensorLeft D T ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    refine ⟨ℓ ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr, fun N f E hf X Y G => ?_⟩
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, G₁, G₂, rfl, rfl, rfl, h, h'⟩
      obtain ⟨x, hx, rfl, rfl, rfl⟩ := (charges_iff_exists D _ _ _).1 h
      obtain ⟨y, e, hy, rfl, rfl, hE, rfl⟩ := (hℓ N f E hf _ _ _).1 h'
      refine ⟨fun i => Sum.elim (x i) (y i), e, fun i => ⟨hx i, hy i⟩, ?_, ?_, hE,
        (add_assoc _ _ _).symm⟩
      · exact (columns_append _ _).symm.trans (congrArg columns (funext fun i =>
          (bottomCharge_tensor _ _ (x i) (y i)).symm))
      · exact (columns_append _ _).symm.trans (congrArg columns (funext fun i =>
          (topCharge_tensor _ _ (x i) (y i)).symm))
    · rintro ⟨x, e, hx, rfl, rfl, hE, rfl⟩
      refine ⟨_, _, _, _, _, _, ?_, ?_, add_assoc _ _ _,
        (charges_iff_exists D _ _ _).2 ⟨fun i => x i ∘ Sum.inl, fun i => (hx i).1, rfl, rfl, rfl⟩,
        (hℓ N f E hf _ _ _).2 ⟨fun i => x i ∘ Sum.inr, e, fun i => (hx i).2, rfl, rfl, hE, rfl⟩⟩
      · exact (congrArg columns (funext fun i => beside_apply _ _ (x i))).trans (columns_append _ _)
      · exact (congrArg columns (funext fun i => beside_apply _ _ (x i))).trans (columns_append _ _)
  | tensorRight T D ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    refine ⟨ℓ ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl, fun N f E hf X Y G => ?_⟩
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, G₁, G₂, rfl, rfl, rfl, h, h'⟩
      obtain ⟨x, e, hx, rfl, rfl, hE, rfl⟩ := (hℓ N f E hf _ _ _).1 h
      obtain ⟨y, hy, rfl, rfl, rfl⟩ := (charges_iff_exists D _ _ _).1 h'
      refine ⟨fun i => Sum.elim (x i) (y i), e, fun i => ⟨hx i, hy i⟩, ?_, ?_, hE,
        add_right_comm _ _ _⟩
      · exact (columns_append _ _).symm.trans (congrArg columns (funext fun i =>
          (bottomCharge_tensor _ _ (x i) (y i)).symm))
      · exact (columns_append _ _).symm.trans (congrArg columns (funext fun i =>
          (topCharge_tensor _ _ (x i) (y i)).symm))
    · rintro ⟨x, e, hx, rfl, rfl, hE, rfl⟩
      refine ⟨_, _, _, _, _, _, ?_, ?_, add_right_comm _ _ _,
        (hℓ N f E hf _ _ _).2 ⟨fun i => x i ∘ Sum.inl, e, fun i => (hx i).1, rfl, rfl, hE, rfl⟩,
        (charges_iff_exists D _ _ _).2 ⟨fun i => x i ∘ Sum.inr, fun i => (hx i).2, rfl, rfl, rfl⟩⟩
      · exact (congrArg columns (funext fun i => beside_apply _ _ (x i))).trans (columns_append _ _)
      · exact (congrArg columns (funext fun i => beside_apply _ _ (x i))).trans (columns_append _ _)

/-- An undotted circle around strands gives twice the product of its charge and their total. -/
theorem charges_meridianCircle {V S : Type*} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S)
    (n : ℕ) (X Y : List V) (s : S) : charges β (meridianCircle n) X Y s ↔
      X = Y ∧ X.length = n ∧ ∃ c, s = β X.sum c + β c X.sum := by
  constructor
  · rintro ⟨Z, _, _, rfl, h, W, _, _, rfl, hcap, h₀⟩
    rw [charges_strands] at h₀
    obtain ⟨rfl, -, rfl⟩ := h₀
    obtain ⟨M, _, _, rfl, h, hmid⟩ := h
    rw [charges_comp_strands] at hmid
    rw [charges_comp_strands, charges_strands_comp] at h
    obtain ⟨_, A, _, A', _, _, rfl, rfl, rfl, ⟨rfl, ⟨c, rfl⟩, rfl⟩, rfl, hA, rfl⟩ := h
    obtain ⟨P, Q, P', Q', _, _, eM, rfl, rfl, ⟨rfl, hP, rfl⟩, R, _, _, rfl,
      ⟨u, v, hu, hv, rfl, rfl, rfl⟩, u', v', hu', hv', e, rfl, rfl⟩ := hmid
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨rfl, rfl⟩ := List.append_inj e (hv.trans hu'.symm)
    obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨K, K', T, T', _, _, eW, rfl, rfl, ⟨rfl, ⟨k, rfl⟩, rfl⟩, rfl, hK', rfl⟩ := hcap
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at eM eW
    obtain ⟨-, rfl, rfl⟩ := eM
    obtain ⟨-, -, rfl⟩ := eW
    exact ⟨by simp, by simpa using hA, -c, by simp [add_comm]⟩
  · rintro ⟨rfl, h, c, rfl⟩
    refine ⟨[-c, c] ++ X, β c X.sum + β X.sum c, 0, ?_, ?_, ?_⟩
    rotate_left 2
    · exact ⟨X, 0, 0, by simp,
        ⟨[-c, c], X, [], X, 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨-c, by simp⟩, rfl⟩, rfl, h, rfl⟩,
        (charges_strands β _ _ _ _).2 ⟨rfl, by simp [h], rfl⟩⟩
    · simp [add_comm]
    · refine ⟨[-c, c] ++ X, 0, _, (zero_add _).symm, ?_, ?_⟩
      · rw [charges_comp_strands, charges_strands_comp]
        exact ⟨[], X, [-c, c], X, 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨-c, by simp⟩, rfl⟩, rfl, h, rfl⟩
      · rw [charges_comp_strands]
        exact ⟨[-c], [c] ++ X, [-c], [c] ++ X, 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, rfl, rfl⟩,
          X ++ [c], _, _, rfl, ⟨[c], X, rfl, h, rfl, rfl, by simp⟩,
          X, [c], h, rfl, rfl, rfl, by simp⟩

/-- A separate framed unknot gives the signed square of its charge. -/
theorem charges_framedUnknot {V S : Type*} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S)
    (p : Bool) (X Y : List V) (s : S) : charges β (framedUnknot p) X Y s ↔
      X = Y ∧ X.length = 0 ∧ ∃ c, s = if p then β c c else -β c c := by
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨W, _, _, rfl, ⟨rfl, ⟨c, rfl⟩, rfl⟩, A, B, A', B', _, _, e, rfl, rfl, hk,
      rfl, hB, rfl⟩, rfl, -, rfl⟩
    obtain ⟨hA, rfl, rfl⟩ := (charges_bundleKink β p 1 _ _ _).1 hk
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hA
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact ⟨rfl, rfl, c, by simp⟩
  · rintro ⟨rfl, h, c, rfl⟩
    obtain rfl := List.eq_nil_of_length_eq_zero h
    exact ⟨[c, -c], _, 0, (add_zero _).symm,
      ⟨[c, -c], 0, _, (zero_add _).symm, ⟨rfl, ⟨c, rfl⟩, rfl⟩,
        [c], [-c], [c], [-c], _, 0, rfl, rfl, (add_zero _).symm,
        (charges_bundleKink β p 1 _ _ _).2 ⟨rfl, rfl, by simp⟩, rfl, rfl, rfl⟩,
      rfl, ⟨c, rfl⟩, rfl⟩

section Index

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- The largest dimension of a subspace of `W` on which the form is positive. -/
def posIndex (B : LinearMap.BilinForm ℝ M) (W : Submodule ℝ M) : ℕ :=
  sigPos (B.toQuadraticMap.restrict W)

/-- A linear map into `W` that is positive for the form has small source. -/
theorem le_posIndex {B : LinearMap.BilinForm ℝ M} {W : Submodule ℝ M} {U : Type*}
    [AddCommGroup U] [Module ℝ U] (φ : U →ₗ[ℝ] M) (hW : ∀ u, φ u ∈ W)
    (hpos : ∀ u, u ≠ 0 → 0 < B (φ u) (φ u)) : Module.finrank ℝ U ≤ posIndex B W := by
  have hinj : Function.Injective (φ.codRestrict W hW) :=
    (injective_iff_map_eq_zero _).2 fun u hu => by
      by_contra hne
      have h0 : φ u = 0 := congrArg Subtype.val hu
      simpa [h0] using hpos u hne
  have hp : ((B.toQuadraticMap.restrict W).restrict (φ.codRestrict W hW).range).PosDef := by
    rintro ⟨_, u, rfl⟩ hne
    exact hpos u fun h0 => hne (Subtype.ext (by simp [h0]))
  exact (LinearMap.finrank_range_of_inj hinj).symm.trans_le (le_sigPos_of_posDef _ hp)

/-- The largest dimension is attained. -/
theorem exists_posIndex (B : LinearMap.BilinForm ℝ M) (W : Submodule ℝ M) :
    ∃ (U : Submodule ℝ W), Module.finrank ℝ U = posIndex B W ∧
      ∀ u : U, u ≠ 0 → 0 < B (u : W) (u : W) := by
  obtain ⟨U, hU, hp⟩ := exists_finrank_eq_sigPos_and_posDef (B.toQuadraticMap.restrict W)
  exact ⟨U, hU, fun u hu => hp u hu⟩

/-- The form `B` on the first variable, a product of the second with a functional of the first,
and a multiple of the square of the second. -/
def pairForm (B : LinearMap.BilinForm ℝ M) (ℓ : M →ₗ[ℝ] ℝ) (ε : ℝ) :
    LinearMap.BilinForm ℝ (M × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => B x.1 y.1 + (ℓ x.1 * y.2 + x.2 * ℓ y.1) + ε * x.2 * y.2)
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun t x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun t x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

omit [FiniteDimensional ℝ M] in
theorem pairForm_apply (B : LinearMap.BilinForm ℝ M) (ℓ : M →ₗ[ℝ] ℝ) (ε : ℝ) (x y : M × ℝ) :
    pairForm B ℓ ε x y = B x.1 y.1 + (ℓ x.1 * y.2 + x.2 * ℓ y.1) + ε * x.2 * y.2 :=
  rfl

omit [FiniteDimensional ℝ M] in
/-- Negating the extended form. -/
theorem neg_pairForm (B : LinearMap.BilinForm ℝ M) (ℓ : M →ₗ[ℝ] ℝ) (ε : ℝ) :
    -pairForm B ℓ ε = pairForm (-B) (-ℓ) (-ε) := by
  refine LinearMap.ext₂ fun x y => ?_
  simp only [LinearMap.neg_apply, pairForm_apply]
  ring

/-- The kernel of a functional has codimension at most one. -/
theorem finrank_le_ker_add_one {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (g : U →ₗ[ℝ] ℝ) :
    Module.finrank ℝ U ≤ Module.finrank ℝ (LinearMap.ker g) + 1 := by
  have h := g.finrank_range_add_finrank_ker
  have h' : Module.finrank ℝ g.range ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
  rw [Module.finrank_self] at h'
  omega

/-- A linear map that is positive for the form on the kernel of a functional, where it goes into
`W`, has source of dimension at most one more than the positive index. -/
theorem le_posIndex_of_ker {B : LinearMap.BilinForm ℝ M} {W : Submodule ℝ M} {U : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] (φ : U →ₗ[ℝ] M) (g : U →ₗ[ℝ] ℝ)
    (hW : ∀ u, g u = 0 → φ u ∈ W) (hpos : ∀ u, u ≠ 0 → g u = 0 → 0 < B (φ u) (φ u)) :
    Module.finrank ℝ U ≤ posIndex B W + 1 :=
  (finrank_le_ker_add_one g).trans (Nat.add_le_add_right (le_posIndex (φ ∘ₗ g.ker.subtype)
    (fun u => hW u u.2) fun u hu => hpos u (fun h0 => hu (Subtype.ext h0)) u.2) 1)

variable (B : LinearMap.BilinForm ℝ M) (W : Submodule ℝ M)

/-- A further square raises the positive index by one. -/
theorem posIndex_add_square :
    posIndex (pairForm B 0 1) (W.prod (⊤ : Submodule ℝ ℝ)) = posIndex B W + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hp⟩ := exists_posIndex (pairForm B 0 1) (W.prod (⊤ : Submodule ℝ ℝ))
    let φ : U →ₗ[ℝ] M × ℝ := (W.prod (⊤ : Submodule ℝ ℝ)).subtype ∘ₗ U.subtype
    refine hU.symm.trans_le (le_posIndex_of_ker (LinearMap.fst ℝ M ℝ ∘ₗ φ)
      (LinearMap.snd ℝ M ℝ ∘ₗ φ) (fun (u : U) _ => (u : ↥(W.prod (⊤ : Submodule ℝ ℝ))).2.1)
      fun (u : U) hu hc => ?_)
    have h1 : 0 < pairForm B 0 1 (φ u) (φ u) := hp u hu
    have h2 : (φ u).2 = 0 := hc
    simpa [pairForm_apply, h2] using h1
  · obtain ⟨U, hU, hp⟩ := exists_posIndex B W
    have h := le_posIndex (B := pairForm B 0 1) (W := W.prod ⊤)
      ((W.subtype ∘ₗ U.subtype).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      (fun u => ⟨(u.1 : W).2, trivial⟩) fun u hu => by
        rcases eq_or_ne u.1 0 with h1 | h1
        · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
          simp [pairForm_apply, h1, mul_self_pos.2 h2]
        · have := hp u.1 h1
          have := mul_self_nonneg u.2
          simp only [pairForm_apply, LinearMap.prodMap_apply, LinearMap.comp_apply,
            Submodule.subtype_apply, LinearMap.id_apply, LinearMap.zero_apply, zero_mul,
            mul_zero, add_zero, one_mul]
          linarith
    rw [Module.finrank_prod, Module.finrank_self, hU] at h
    exact h

/-- Taking away a further square keeps the positive index. -/
theorem posIndex_sub_square :
    posIndex (pairForm B 0 (-1)) (W.prod (⊤ : Submodule ℝ ℝ)) = posIndex B W := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hp⟩ := exists_posIndex (pairForm B 0 (-1)) (W.prod (⊤ : Submodule ℝ ℝ))
    let ψ : U →ₗ[ℝ] M := LinearMap.fst ℝ M ℝ ∘ₗ (W.prod (⊤ : Submodule ℝ ℝ)).subtype ∘ₗ U.subtype
    refine hU.symm.trans_le (le_posIndex ψ (fun (u : U) => (u : ↥(W.prod (⊤ : Submodule ℝ ℝ))).2.1) fun (u : U) hu => ?_)
    have := hp u hu
    have := mul_self_nonneg (((u : ↥(W.prod (⊤ : Submodule ℝ ℝ))) : M × ℝ)).2
    simp only [pairForm_apply, LinearMap.zero_apply, zero_mul, mul_zero, add_zero] at *
    simp only [ψ, LinearMap.comp_apply, LinearMap.fst_apply, Submodule.subtype_apply]
    linarith
  · obtain ⟨U, hU, hp⟩ := exists_posIndex B W
    let ψ : U →ₗ[ℝ] M × ℝ := LinearMap.inl ℝ M ℝ ∘ₗ W.subtype ∘ₗ U.subtype
    refine hU.symm.trans_le (le_posIndex ψ (fun (u : U) => ⟨(u : W).2, trivial⟩) fun (u : U) hu => ?_)
    simpa [pairForm_apply, ψ] using hp u hu

/-- Coupling a further variable to a functional vanishing on `W` keeps the positive index. -/
theorem posIndex_pair_of_le_ker (ℓ : M →ₗ[ℝ] ℝ) (h : W ≤ LinearMap.ker ℓ) :
    posIndex (pairForm B ℓ 0) (W.prod (⊤ : Submodule ℝ ℝ)) = posIndex B W := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hp⟩ := exists_posIndex (pairForm B ℓ 0) (W.prod (⊤ : Submodule ℝ ℝ))
    let ψ : U →ₗ[ℝ] M := LinearMap.fst ℝ M ℝ ∘ₗ (W.prod (⊤ : Submodule ℝ ℝ)).subtype ∘ₗ U.subtype
    refine hU.symm.trans_le (le_posIndex ψ (fun (u : U) => (u : ↥(W.prod (⊤ : Submodule ℝ ℝ))).2.1) fun (u : U) hu => ?_)
    have h0 : ℓ (((u : ↥(W.prod (⊤ : Submodule ℝ ℝ))) : M × ℝ)).1 = 0 := h (u : ↥(W.prod (⊤ : Submodule ℝ ℝ))).2.1
    simpa [pairForm_apply, h0, ψ] using hp u hu
  · obtain ⟨U, hU, hp⟩ := exists_posIndex B W
    let ψ : U →ₗ[ℝ] M × ℝ := LinearMap.inl ℝ M ℝ ∘ₗ W.subtype ∘ₗ U.subtype
    refine hU.symm.trans_le (le_posIndex ψ (fun (u : U) => ⟨(u : W).2, trivial⟩) fun (u : U) hu => ?_)
    have h0 : ℓ ((u : W) : M) = 0 := h (u : W).2
    simpa [pairForm_apply, h0, ψ] using hp u hu

/-- Coupling a further variable to a functional not vanishing on `W` gives one more positive
direction than the kernel has. -/
theorem posIndex_pair (ℓ : M →ₗ[ℝ] ℝ) (h : ¬ W ≤ LinearMap.ker ℓ) :
    posIndex (pairForm B ℓ 0) (W.prod (⊤ : Submodule ℝ ℝ)) = posIndex B (W ⊓ LinearMap.ker ℓ) + 1 := by
  obtain ⟨w, hw, hℓ⟩ : ∃ w ∈ W, ℓ w = 1 := by
    obtain ⟨v, hv, hne⟩ := SetLike.not_le_iff_exists.1 h
    exact ⟨(ℓ v)⁻¹ • v, W.smul_mem _ hv, by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (by simpa using hne)]⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hp⟩ := exists_posIndex (pairForm B ℓ 0) (W.prod (⊤ : Submodule ℝ ℝ))
    let φ : U →ₗ[ℝ] M × ℝ := (W.prod (⊤ : Submodule ℝ ℝ)).subtype ∘ₗ U.subtype
    let g : U →ₗ[ℝ] ℝ := ℓ ∘ₗ LinearMap.fst ℝ M ℝ ∘ₗ φ
    have hW : ∀ u : U, g u = 0 → (LinearMap.fst ℝ M ℝ ∘ₗ φ) u ∈ W ⊓ LinearMap.ker ℓ :=
      fun u hc => ⟨(u : ↥(W.prod (⊤ : Submodule ℝ ℝ))).2.1, hc⟩
    refine hU.symm.trans_le (le_posIndex_of_ker (LinearMap.fst ℝ M ℝ ∘ₗ φ) g hW
      fun (u : U) hu hc => ?_)
    have h1 : 0 < pairForm B ℓ 0 (φ u) (φ u) := hp u hu
    have h2 : ℓ (φ u).1 = 0 := hc
    simpa [pairForm_apply, h2] using h1
  · obtain ⟨U, hU, hp⟩ := exists_posIndex B (W ⊓ LinearMap.ker ℓ)
    let φ : U →ₗ[ℝ] M := (W ⊓ LinearMap.ker ℓ).subtype ∘ₗ U.subtype
    let P : U →ₗ[ℝ] ℝ := (B.flip w + B w) ∘ₗ φ
    let ψ : U × ℝ →ₗ[ℝ] M × ℝ :=
      (φ ∘ₗ LinearMap.fst ℝ U ℝ + (LinearMap.snd ℝ U ℝ).smulRight w).prod
        (((1 - B w w) / 2) • LinearMap.snd ℝ U ℝ - (1 / 2 : ℝ) • (P ∘ₗ LinearMap.fst ℝ U ℝ))
    have h' := le_posIndex (B := pairForm B ℓ 0) (W := W.prod ⊤) ψ
      (fun u => ⟨W.add_mem (u.1 : ↥(W ⊓ LinearMap.ker ℓ)).2.1 (W.smul_mem _ hw), trivial⟩)
      fun u hu => by
        obtain ⟨v, t⟩ := u
        have h0 : ℓ (φ v) = 0 := (v : ↥(W ⊓ LinearMap.ker ℓ)).2.2
        have hval : pairForm B ℓ 0 (ψ (v, t)) (ψ (v, t)) = B (φ v) (φ v) + t * t := by
          simp only [pairForm_apply, ψ, P, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.smulRight_apply,
            LinearMap.snd_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul,
            smul_eq_mul, LinearMap.flip_apply, hℓ, h0]
          ring
        rw [hval]
        rcases eq_or_ne v 0 with rfl | hv
        · have ht : t ≠ 0 := fun ht => hu (by simp [ht])
          simpa using mul_self_pos.2 ht
        · exact add_pos_of_pos_of_nonneg (hp v hv) (mul_self_nonneg t)
    rw [Module.finrank_prod, Module.finrank_self, hU] at h'
    exact h'

end Index

/-- The signature is the difference of the indices of the form and of its negative. -/
theorem signature_eq_posIndex {a b : ℕ} (D : KirbyDiagram a b) :
    D.signature = (posIndex (linkingBilin D) (cycleSpace D) : ℤ) -
      posIndex (-linkingBilin D) (cycleSpace D) := by
  have h : -((linkingForm D).restrict (cycleSpace D)) =
      (-linkingBilin D).toQuadraticMap.restrict (cycleSpace D) := by
    ext
    simp [linkingForm]
  rw [signature, ← sigPos_neg, h]
  rfl

/-- A diagram whose closed charges have the values of a form has its signature. -/
theorem signature_eq_of_exists_iff {a b : ℕ} (D : KirbyDiagram a b) {M : Type*} [AddCommGroup M]
    [Module ℝ M] [FiniteDimensional ℝ M] (B : LinearMap.BilinForm ℝ M) (W : Submodule ℝ M)
    (h : ∀ (N : ℕ) (P : Matrix (Fin N) (Fin N) ℝ → Prop),
      (∃ G, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
          (columns (a := b) fun _ _ => 0) G ∧ P G) ↔
        ∃ z : Fin N → M, (∀ i, z i ∈ W) ∧ P (Matrix.of fun i j => B (z i) (z j))) :
    D.signature = (posIndex B W : ℤ) - posIndex (-B) W := by
  have hp : posIndex (linkingBilin D) (cycleSpace D) = posIndex B W :=
    eq_of_forall_le_iff fun N => (le_sigPos_signature_iff D).trans
      ((h N IsPositive).trans (le_sigPos_iff B W).symm)
  have hn : posIndex (-linkingBilin D) (cycleSpace D) = posIndex (-B) W :=
    eq_of_forall_le_iff fun N => by
      refine (le_sigPos_iff _ _).trans (Iff.trans ?_ (le_sigPos_iff (-B) W).symm)
      exact (exists_cycles_iff D fun G => IsPositive (-G)).trans (h N fun G => IsPositive (-G))
  rw [signature_eq_posIndex, hp, hn]

/-- Inside any diagram, a separate unknot of framing `±1` changes the signature by `±1`. -/
theorem signature_fill_framedUnknot {A B : ℕ} (T : Context 0 0 A B) (p : Bool) :
    (T.fill (framedUnknot p)).signature =
      (T.fill (KirbyDiagram.id 0)).signature + if p then 1 else -1 := by
  obtain ⟨ℓ, hℓ⟩ := exists_holeTotal T
  let L := linkingBilin (T.fill (KirbyDiagram.id 0))
  let W := cycleSpace (T.fill (KirbyDiagram.id 0))
  let ε : ℝ := if p then 1 else -1
  have hval : ∀ (N : ℕ) (x : Fin N → Piece (T.fill (KirbyDiagram.id 0)) → ℝ) (c : Fin N → ℝ),
      Matrix.of (fun i j => L (x i) (x j)) +
          (if p then outerProduct N c c else -outerProduct N c c) =
        Matrix.of fun i j => pairForm L 0 ε (x i, c i) (x j, c j) := fun N x c => by
    ext i j
    cases p <;> simp [pairForm_apply, ε, outerProduct_apply, Matrix.add_apply]
  have hsig : (T.fill (framedUnknot p)).signature =
      (posIndex (pairForm L 0 ε) (W.prod (⊤ : Submodule ℝ ℝ)) : ℤ) - posIndex (-pairForm L 0 ε) (W.prod (⊤ : Submodule ℝ ℝ)) :=
    signature_eq_of_exists_iff _ _ _ fun N P => by
      constructor
      · rintro ⟨G, h, hP⟩
        obtain ⟨x, e, hx, eX, eY, ⟨c, rfl⟩, rfl⟩ :=
          (hℓ N _ (fun _ G => ∃ c, G = if p then outerProduct N c c else -outerProduct N c c)
            (charges_framedUnknot _ p) _ _ _).1 h
        refine ⟨fun i => (x i, c i), fun i => ⟨⟨⟨hx i, (congrFun (columns_injective eX) i).symm⟩,
          (congrFun (columns_injective eY) i).symm⟩, trivial⟩, ?_⟩
        exact hval N x c ▸ hP
      · rintro ⟨z, hz, hP⟩
        refine ⟨_, (hℓ N _ (fun _ G => ∃ c, G = if p then outerProduct N c c else -outerProduct N c c)
          (charges_framedUnknot _ p) _ _ _).2 ⟨fun i => (z i).1, _, fun i => (hz i).1.1.1,
            congrArg columns (funext fun i => ((hz i).1.1.2).symm),
            congrArg columns (funext fun i => ((hz i).1.2).symm),
            ⟨fun i => (z i).2, rfl⟩, rfl⟩, ?_⟩
        exact (hval N _ _).symm ▸ hP
  rw [hsig, signature_eq_posIndex, neg_pairForm, neg_zero]
  cases p
  · simp only [ε, Bool.false_eq_true, if_false, neg_neg, posIndex_sub_square, posIndex_add_square]
    push_cast
    ring
  · simp only [ε, if_true, posIndex_sub_square, posIndex_add_square]
    push_cast
    ring

/-- Inside any diagram, trading a dotted unknot for an undotted circle keeps the signature. -/
theorem signature_fill_trade {n A B : ℕ} (T : Context n n A B) :
    (T.fill (meridianCircle n)).signature = (T.fill (ring n)).signature := by
  obtain ⟨ℓ, hℓ⟩ := exists_holeTotal T
  let L := linkingBilin (T.fill (KirbyDiagram.id n))
  let W := cycleSpace (T.fill (KirbyDiagram.id n))
  have hr : (T.fill (ring n)).signature = (posIndex L (W ⊓ LinearMap.ker ℓ) : ℤ) -
      posIndex (-L) (W ⊓ LinearMap.ker ℓ) :=
    signature_eq_of_exists_iff _ _ _ fun N P => by
      have hE : ∀ X Y G, charges (outerProduct N) (ring n) X Y G ↔
          X = Y ∧ X.length = n ∧ X.sum = 0 ∧ G = 0 := fun X Y G =>
        ⟨fun ⟨h, h', e, hG⟩ => ⟨e.symm, h, h', hG⟩, fun ⟨e, h, h', hG⟩ => ⟨h, h', e.symm, hG⟩⟩
      constructor
      · rintro ⟨G, h, hP⟩
        obtain ⟨x, e, hx, eX, eY, ⟨ht, rfl⟩, rfl⟩ :=
          (hℓ N _ (fun t G => t = 0 ∧ G = 0) hE _ _ _).1 h
        refine ⟨x, fun i => ⟨⟨⟨hx i, (congrFun (columns_injective eX) i).symm⟩,
          (congrFun (columns_injective eY) i).symm⟩, congrFun ht i⟩, ?_⟩
        simpa using hP
      · rintro ⟨z, hz, hP⟩
        exact ⟨_, (hℓ N _ (fun t G => t = 0 ∧ G = 0) hE _ _ _).2 ⟨z, 0, fun i => (hz i).1.1.1,
          congrArg columns (funext fun i => ((hz i).1.1.2).symm),
          congrArg columns (funext fun i => ((hz i).1.2).symm),
          ⟨funext fun i => (hz i).2, rfl⟩, rfl⟩, by simpa using hP⟩
  have hval : ∀ (N : ℕ) (x : Fin N → Piece (T.fill (KirbyDiagram.id n)) → ℝ) (c : Fin N → ℝ),
      Matrix.of (fun i j => L (x i) (x j)) +
          (outerProduct N (fun i => ℓ (x i)) c + outerProduct N c (fun i => ℓ (x i))) =
        Matrix.of fun i j => pairForm L ℓ 0 (x i, c i) (x j, c j) := fun N x c => by
    ext i j
    simp [pairForm_apply, outerProduct_apply, Matrix.add_apply]
  have hm : (T.fill (meridianCircle n)).signature =
      (posIndex (pairForm L ℓ 0) (W.prod (⊤ : Submodule ℝ ℝ)) : ℤ) - posIndex (-pairForm L ℓ 0) (W.prod (⊤ : Submodule ℝ ℝ)) :=
    signature_eq_of_exists_iff _ _ _ fun N P => by
      constructor
      · rintro ⟨G, h, hP⟩
        obtain ⟨x, e, hx, eX, eY, ⟨c, rfl⟩, rfl⟩ :=
          (hℓ N _ (fun t G => ∃ c, G = outerProduct N t c + outerProduct N c t)
            (charges_meridianCircle _ n) _ _ _).1 h
        refine ⟨fun i => (x i, c i), fun i => ⟨⟨⟨hx i, (congrFun (columns_injective eX) i).symm⟩,
          (congrFun (columns_injective eY) i).symm⟩, trivial⟩, ?_⟩
        exact hval N x c ▸ hP
      · rintro ⟨z, hz, hP⟩
        refine ⟨_, (hℓ N _ (fun t G => ∃ c, G = outerProduct N t c + outerProduct N c t)
          (charges_meridianCircle _ n) _ _ _).2 ⟨fun i => (z i).1, _, fun i => (hz i).1.1.1,
            congrArg columns (funext fun i => ((hz i).1.1.2).symm),
            congrArg columns (funext fun i => ((hz i).1.2).symm),
            ⟨fun i => (z i).2, rfl⟩, rfl⟩, ?_⟩
        exact (hval N _ _).symm ▸ hP
  have hker : LinearMap.ker (-ℓ) = LinearMap.ker ℓ := by ext; simp
  rw [hm, hr, neg_pairForm, neg_zero]
  by_cases h : W ≤ LinearMap.ker ℓ
  · rw [posIndex_pair_of_le_ker L W ℓ h, posIndex_pair_of_le_ker (-L) W (-ℓ) (hker ▸ h),
      inf_eq_left.2 h]
  · rw [posIndex_pair L W ℓ h, posIndex_pair (-L) W (-ℓ) (hker ▸ h), hker]
    push_cast
    ring

/-- Replacing a part of a diagram by one with the same front boundary changes the signature by an
integer that does not depend on the rest of the diagram. -/
theorem FrontBoundaryEquiv.exists_shift {a b : ℕ} {f g : KirbyDiagram a b}
    (h : FrontBoundaryEquiv f g) : ∃ k : ℤ, ∀ {A B : ℕ} (T : Context a b A B),
      (T.fill g).signature = (T.fill f).signature + k := by
  induction h with
  | deformation h => exact ⟨0, fun T => by rw [(T.fill_deformation h).signature_eq, add_zero]⟩
  | symm _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨-k, fun T => by rw [hk T]; ring⟩
  | trans _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := ih'
    exact ⟨k + k', fun T => by rw [hk' T, hk T]; ring⟩
  | @comp_congr a b c f f' g g' _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := ih'
    refine ⟨k + k', fun T => ?_⟩
    have h₁ := hk (T.trans (.compAbove .hole g))
    have h₂ := hk' (T.trans (.compBelow f' .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    rw [h₂, h₁]
    ring
  | @tensor_congr a b c d f f' g g' _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := ih'
    refine ⟨k + k', fun T => ?_⟩
    have h₁ := hk (T.trans (.tensorRight .hole g))
    have h₂ := hk' (T.trans (.tensorLeft f' .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    rw [h₂, h₁]
    ring
  | trade n => exact ⟨0, fun T => by rw [signature_fill_trade T, add_zero]⟩
  | blowUp p =>
    exact ⟨-(if p then 1 else -1), fun T => by rw [signature_fill_framedUnknot T p]; ring⟩

end Kirby.KirbyDiagram

end

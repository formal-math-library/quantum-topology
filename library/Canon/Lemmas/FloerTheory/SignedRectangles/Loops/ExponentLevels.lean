/-
Lemmas only: loops and labels read off the exponents at points of discs, triangles and rectangles.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.LabelledLevels
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles

/-!
# Loops and labels of exponents

Let points `w` with a basepoint `w i₀` lie off the curves, let discs, triangles and rectangles be
non-negative at them and finitely many in each multiplicity at the basepoint, the rectangles up to
a truncation.  A functional or a
step of the points gives an additive functional or label of the classes.  So where signed ends
add up to zero over each class, the signed operators of the loops anticommute with the signed
discs and with one another, pass through the labelled counts of triangles, and the labelled counts
have the identity of the two cuts.

## Main definitions

* `FloerTheory.SignedRectangles.HasLevels`: multiplicities at the points of some pieces.
* `FloerTheory.SignedRectangles.loopLevels`, `FloerTheory.SignedRectangles.labelledLevels`: the signed
  operators and the labelled counts.

## Main results

* `FloerTheory.SignedRectangles.convolve_loopLevels_add_eq_zero`: the operators and the discs.
* `FloerTheory.SignedRectangles.convolve_loopLevels_anticomm`: two operators.
* `FloerTheory.SignedRectangles.convolve_loopLevels_labelledLevels`: the operators and the triangles.
* `FloerTheory.SignedRectangles.labelledLevels_assoc`: the two cuts, up to a truncation.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.FlavourLevels (convolve)
open FloerAnalysis.Degeneration (Gen Disc Composable exponent exponentOf exponentOf_add
  exponentOf_eq)
open FloerAnalysis.Weighted (Triangle Rectangle RectClass triangleExponent rectangleExponent
  rectangleGlue)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {l : ℕ}

/-- Pieces with one non-negative multiplicity at each point and finitely many of each multiplicity
at the basepoint. -/
structure HasLevels {T : Type*} (P : Fin l → T → ℤ → Prop) (i₀ : Fin l) : Prop where
  /-- One multiplicity at each point. -/
  unique : ∀ i t, ∃! n, P i t n
  /-- None is negative. -/
  nonneg : ∀ i t n, P i t n → 0 ≤ n
  /-- Finitely many of each multiplicity at the basepoint. -/
  finite : ∀ n, Finite {t // P i₀ t n}

namespace HasLevels

variable {T U : Type*} {P : Fin l → T → ℤ → Prop} {Q : Fin l → U → ℤ → Prop} {i₀ : Fin l}

/-- Glued pieces have the sum of the multiplicities at the basepoint. -/
theorem isLevelledPair (hT : HasLevels P i₀) (hU : HasLevels Q i₀)
    {S : T × U → ℤ → Prop} (hu : ∀ e, ∃! n, S e n)
    (hadd : ∀ t u n m, P i₀ t n → Q i₀ u m → S (t, u) (n + m)) :
    IsLevelledPair (P i₀) (Q i₀) S where
  unique_left := hT.unique i₀
  unique_right := hU.unique i₀
  nonneg_left := hT.nonneg i₀
  nonneg_right := hU.nonneg i₀
  finite_left _ := hT.finite
  finite_right _ := hU.finite
  add t u k m _ hk hm := ⟨fun h => (hu _).unique (hadd t u k m hk hm) h,
    fun e => e ▸ hadd t u k m hk hm⟩

/-- The exponent of glued pieces is the sum of those of the pieces. -/
theorem exponentOf_glue (hT : HasLevels P i₀) (hU : HasLevels Q i₀) (t : T) (u : U)
    {S : Fin l → ℤ → Prop} (hu : ∀ i, ∃! n, S i n)
    (hadd : ∀ i n m, P i t n → Q i u m → S i (n + m)) :
    exponentOf S = exponentOf (fun i => P i t) + exponentOf (fun i => Q i u) :=
  exponentOf_add (fun i => hT.unique i t) (fun i => hU.unique i u) hu
    (fun i => hT.nonneg i t) (fun i => hU.nonneg i u) hadd

/-- Exponents as classes: the multiplicity at the basepoint is the entry. -/
theorem isLevelledPair_exponent (hT : HasLevels P i₀) (hU : HasLevels Q i₀)
    {E : T × U → Fin l →₀ ℕ} (hE : ∀ t u,
      E (t, u) = exponentOf (fun i => P i t) + exponentOf (fun i => Q i u)) :
    IsLevelledPair (P i₀) (Q i₀) fun e m => (E e i₀ : ℤ) = m :=
  hT.isLevelledPair hU
    (fun e => ⟨_, rfl, fun _ h => h.symm⟩) fun t u n m hn hm => by
    choose a ha hau using fun i => hT.unique i t
    choose b hb hbu using fun i => hU.unique i u
    rw [hE, Finsupp.add_apply, exponentOf_eq (n := a) fun i r => ⟨hau i r, fun e => e ▸ ha i⟩,
      exponentOf_eq (n := b) fun i r => ⟨hbu i r, fun e => e ▸ hb i⟩, ← hau i₀ n hn,
      ← hbu i₀ m hm]
    have := hT.nonneg i₀ t n hn
    have := hU.nonneg i₀ u m hm
    omega

end HasLevels

/-- A sum over the entries of a sum of exponents. -/
theorem sum_smul_add {M : Type*} [AddCommMonoid M] {e e₁ e₂ : Fin l →₀ ℕ} (h : e = e₁ + e₂)
    (a : Fin l → M) : ∑ i, e i • a i = ∑ i, e₁ i • a i + ∑ i, e₂ i • a i := by
  simp [h, add_smul, Finset.sum_add_distrib]

variable {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- The signed operator of the functional `a` of the points in each multiplicity. -/
def loopLevels (α β : Fin d → Circle → S) (w : Fin l → S) (i₀ : Fin l)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (sg : ∀ x y, Disc α β J x y → R) (a : Fin l → R) (x y : Gen α β) (n : ℤ) : R :=
  levelCount (fun t : Disc α β J x y => (∑ k, exponent α β w t.1.1 k • a k) * sg x y t)
    (fun t r => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r) n

/-- The signed counts of triangles with the labels given by the steps `m`. -/
def labelledLevels (α β γ : Fin d → Circle → S) (w : Fin l → S) (i₀ : Fin l)
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (s : ∀ x y v, Triangle α β γ K x y v → R) (m : Fin l → M) (x : Gen α β) (y : Gen β γ)
    (v : Gen α γ) (n : ℤ) : AddMonoidAlgebra R M :=
  levelCount (fun t : Triangle α β γ K x y v =>
      AddMonoidAlgebra.single (∑ k, triangleExponent α β γ w t.1.1 k • m k) (s x y v t))
    (fun t r => IsTriangleMultiplicity (w i₀) t.1.1 r) n

variable {α β γ δ : Fin d → Circle → S} {w : Fin l → S} {i₀ : Fin l}
  {J Jab Jbc Jcd Jac Jad : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

variable (α β w i₀ J) in
/-- The discs have levels at the points. -/
abbrev DiscLevelled : Prop :=
  ∀ x y, HasLevels (fun i (t : Disc α β J x y) =>
    IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1) i₀

variable (α β γ w i₀ K) in
/-- The triangles have levels at the points. -/
abbrev TriangleLevelled : Prop :=
  ∀ x y v, HasLevels (fun i (t : Triangle α β γ K x y v) =>
    IsTriangleMultiplicity (w i) t.1.1) i₀

variable (α β γ δ w i₀ Jr) in
/-- The rigid rectangles that wind at most `N` times about the basepoint have levels at the
points. -/
abbrev RectangleLevelled (N : ℕ) : Prop :=
  ∀ x y z v, HasLevels (fun i (t : {t : Rectangle α β γ δ Jr x y z v //
    ∀ j, HasRectangleWinding (w i₀) t.1.1 j → j ≤ N}) => HasRectangleWinding (w i) t.1.1.1) i₀

section Subset

variable {A B C P Q V : Type*} {DA : A → A → Type*} {DB : B → B → Type*} {DC : C → C → Type*}
  {DV : V → V → Type*} {T₁ : A → B → P → Type*} {T₂ : P → C → V → Type*}
  {T₃ : B → C → Q → Type*} {T₄ : A → Q → V → Type*} {Rc : A → B → C → V → Type*}
  {p : ∀ x y z v, Rc x y z v → Prop} {x : A} {y : B} {z : C} {v : V}

/-- Configurations with rectangles of a subset as configurations. -/
def Configurations.ofSubset :
    Configurations DA DB DC DV T₁ T₂ T₃ T₄ (fun x y z v => Subtype (p x y z v)) x y z v →
      Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v
  | .inl (.inl (.inl (.inl t))) => .inl (.inl (.inl (.inl t)))
  | .inl (.inl (.inl (.inr t))) => .inl (.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩)))
  | .inl (.inl (.inr t)) => .inl (.inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩))
  | .inl (.inr t) => .inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩)
  | .inr t => .inr ⟨t.1, t.2.1.1, t.2.2⟩

variable (p) in
/-- The rectangle of a configuration, if there is one, is in the subset. -/
def Configurations.InSubset : Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v → Prop
  | .inl (.inl (.inl (.inl _))) => True
  | .inl (.inl (.inl (.inr t))) => p t.1 y z v t.2.2
  | .inl (.inl (.inr t)) => p x t.1 z v t.2.2
  | .inl (.inr t) => p x y t.1 v t.2.2
  | .inr t => p x y z t.1 t.2.1

/-- A configuration in the subset as one with rectangles of the subset. -/
def Configurations.restrict : ∀ t : Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v,
    Configurations.InSubset p t →
      Configurations DA DB DC DV T₁ T₂ T₃ T₄ (fun x y z v => Subtype (p x y z v)) x y z v
  | .inl (.inl (.inl (.inl t))), _ => .inl (.inl (.inl (.inl t)))
  | .inl (.inl (.inl (.inr t))), h => .inl (.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2, h⟩)))
  | .inl (.inl (.inr t)), h => .inl (.inl (.inr ⟨t.1, t.2.1, t.2.2, h⟩))
  | .inl (.inr t), h => .inl (.inr ⟨t.1, t.2.1, t.2.2, h⟩)
  | .inr t, h => .inr ⟨t.1, ⟨t.2.1, h⟩, t.2.2⟩

/-- A restricted configuration is the configuration. -/
theorem Configurations.ofSubset_restrict
    (t : Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v) (h : Configurations.InSubset p t) :
    Configurations.ofSubset (Configurations.restrict t h) = t := by
  rcases t with (((t | t) | t) | t) | t <;> rfl

/-- A sum over a class that vanishes does so without the rectangles that do not occur in it. -/
theorem finsum_fibre_ofSubset {K : Type*} {a : ∀ x x', DA x x' → R} {b : ∀ y y', DB y y' → R}
    {c : ∀ z z', DC z z' → R} {d : ∀ v v', DV v v' → R} {s₁ : ∀ x y p, T₁ x y p → R}
    {s₂ : ∀ p z v, T₂ p z v → R} {s₃ : ∀ y z q, T₃ y z q → R} {s₄ : ∀ x q v, T₄ x q v → R}
    {r : ∀ x y z v, Rc x y z v → R} {κ : A → R} {κ' : A → B → R} {μ : A → R}
    {glue : Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v → K} {k : K}
    (hp : ∀ t, glue t = k → Configurations.InSubset p t)
    (hfin : Finite {t : Configurations DA DB DC DV T₁ T₂ T₃ T₄ (fun x y z v => Subtype (p x y z v))
      x y z v // glue (Configurations.ofSubset t) = k})
    (h : Finite {t // glue t = k} →
      ∑ᶠ t : {t // glue t = k}, configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v t.1 = 0) :
    ∑ᶠ t : {t : Configurations DA DB DC DV T₁ T₂ T₃ T₄ (fun x y z v => Subtype (p x y z v))
        x y z v // glue (Configurations.ofSubset t) = k},
      configurationSign a b c d s₁ s₂ s₃ s₄ (fun x y z v t => r x y z v t.1) κ κ' μ x y z v t.1 =
        0 := by
  let e : {t : Configurations DA DB DC DV T₁ T₂ T₃ T₄ (fun x y z v => Subtype (p x y z v))
      x y z v // glue (Configurations.ofSubset t) = k} ≃ {t // glue t = k} :=
    { toFun := fun t => ⟨Configurations.ofSubset t.1, t.2⟩
      invFun := fun t => ⟨Configurations.restrict t.1 (hp t.1 t.2),
        (congrArg glue (Configurations.ofSubset_restrict _ _)).trans t.2⟩
      left_inv := fun ⟨t, ht⟩ => by rcases t with (((t | t) | t) | t) | t <;> rfl
      right_inv := fun t => Subtype.ext (Configurations.ofSubset_restrict _ _) }
  rw [← h (Finite.of_equiv _ e), ← finsum_comp_equiv e]
  refine finsum_congr fun ⟨t, ht⟩ => ?_
  rcases t with ((((t | t) | t) | t) | t) | t <;> rfl

end Subset

section Square

variable (hoff : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k)) (hd : DiscLevelled α β w i₀ J)
  [Finite (Gen α β)] {sg : ∀ x y, Disc α β J x y → R} {x z : Gen α β} (n : ℤ)
  (hsum : ∀ e, Finite {t : Composable α β J x z // exponent α β w (Degeneration.glue t) = e} →
    ∑ᶠ t : {t : Composable α β J x z // exponent α β w (Degeneration.glue t) = e},
      sg x t.1.1 t.1.2.1 * sg t.1.1 z t.1.2.2 = 0)
include hoff hd hsum

omit hsum [Finite (Gen α β)] in
/-- The exponent of a pair is the sum. -/
private theorem exponent_glue (t : Composable α β J x z) :
    exponent α β w (Degeneration.glue t) =
      exponent α β w t.2.1.1.1 + exponent α β w t.2.2.1.1 :=
  Degeneration.exponent_juxtapose
    (fun i => fun h => h.elim (fun h => (mem_iUnion.1 h).elim fun k => (hoff i k).1)
      fun h => (mem_iUnion.1 h).elim fun k => (hoff i k).2)
    (fun i => (hd _ _).nonneg i t.2.1) fun i => (hd _ _).nonneg i t.2.2

omit hsum [Finite (Gen α β)] in
/-- The pairs have levels. -/
private theorem levelled_glue (y : Gen α β) :
    IsLevelledPair (fun (t : Disc α β J x y) r =>
        IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r)
      (fun (t : Disc α β J y z) r =>
        IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r)
      fun e m => (exponent α β w (Degeneration.glue (⟨y, e⟩ : Composable α β J x z)) i₀ : ℤ) = m :=
  (hd x y).isLevelledPair_exponent (hd y z) fun t u => exponent_glue hoff hd ⟨y, t, u⟩

/-- **The operator of a loop anticommutes with the signed discs.** -/
theorem convolve_loopLevels_add_eq_zero (a : Fin l → R) :
    convolve (loopLevels α β w i₀ sg a) (fun p q => levelCount (sg p q) fun t r =>
        IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r) x z n +
      convolve (fun p q => levelCount (sg p q) fun t r =>
        IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r)
        (loopLevels α β w i₀ sg a) x z n = 0 :=
  convolve_derived_add_eq_zero (T := Disc α β J) (σ := sg)
    (glue := fun t => exponent α β w (Degeneration.glue t)) (MK := fun e m => (e i₀ : ℤ) = m) n
    (levelled_glue hoff hd) (fun e _ => hsum e) (fun e => ∑ k, e k • a k)
    (fun p q t => ∑ k, exponent α β w t.1.1 k • a k)
    fun t => by simp [exponent_glue hoff hd t, add_smul, Finset.sum_add_distrib]

/-- **Two operators anticommute** where the signed discs are zero. -/
theorem convolve_loopLevels_anticomm (hD : ∀ p q k, levelCount (sg p q) (fun t r =>
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r) k = 0) (a b : Fin l → R) :
    convolve (loopLevels α β w i₀ sg a) (loopLevels α β w i₀ sg b) x z n +
      convolve (loopLevels α β w i₀ sg b) (loopLevels α β w i₀ sg a) x z n = 0 :=
  convolve_derived_anticomm (T := Disc α β J) (σ := sg)
    (glue := fun t => exponent α β w (Degeneration.glue t)) (MK := fun e m => (e i₀ : ℤ) = m) n
    (levelled_glue hoff hd) (fun e _ => hsum e) hD (fun e => ∑ k, e k • a k)
    (fun e => ∑ k, e k • b k) (fun p q t => ∑ k, exponent α β w t.1.1 k • a k)
    (fun p q t => ∑ k, exponent α β w t.1.1 k • b k)
    (fun t => by simp [exponent_glue hoff hd t, add_smul, Finset.sum_add_distrib])
    fun t => by simp [exponent_glue hoff hd t, add_smul, Finset.sum_add_distrib]

end Square

section Triangles

variable (hoff : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))
  [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]
  (hab : DiscLevelled α β w i₀ Jab) (hbc : DiscLevelled β γ w i₀ Jbc)
  (hac : DiscLevelled α γ w i₀ Jac) (hK : TriangleLevelled α β γ w i₀ K)
  {sA : ∀ x x', Disc α β Jab x x' → R} {sB : ∀ y y', Disc β γ Jbc y y' → R}
  {sC : ∀ v v', Disc α γ Jac v v' → R} {sN : ∀ x y v, Triangle α β γ K x y v → R}
  {κ : Gen α β → R} {x : Gen α β} {y : Gen β γ} {v : Gen α γ} (n : ℤ)
  (hsum : ∀ ψ, Finite {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K
      x y v t = ψ} →
    ∑ᶠ t : {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t = ψ},
      FarFloer.Signs.configurationSign sA sB sC sN κ x y v t.1 = 0)

include hoff hab hbc hac hK hsum


/-- **The operators of a loop pass through the labelled triangles**, where the discs at the three
vertices have label zero and their signed counts vanish. -/
theorem convolve_loopLevels_labelledLevels (m : Fin l → M) (a : Fin l → R)
    (lA : ∀ x' (t : Disc α β Jab x x'), ∑ k, exponent α β w t.1.1 k • m k = 0)
    (lB : ∀ y' (t : Disc β γ Jbc y y'), ∑ k, exponent β γ w t.1.1 k • m k = 0)
    (lC : ∀ v' (t : Disc α γ Jac v' v), ∑ k, exponent α γ w t.1.1 k • m k = 0)
    (zA : ∀ x' k, levelCount (sA x x') (fun t r =>
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r) k = 0)
    (zB : ∀ y' k, levelCount (sB y y') (fun t r =>
      IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i₀) t.1.1 r) k = 0)
    (zC : ∀ v' k, levelCount (sC v' v) (fun t r =>
      IsClassMultiplicity (range ∘ α) (range ∘ γ) (w i₀) t.1.1 r) k = 0) (e : M) :
    convolve (loopLevels α β w i₀ sA a)
        (fun p q k => (labelledLevels α β γ w i₀ sN m p y q k).coeff e) x v n +
      κ x * convolve (loopLevels β γ w i₀ sB a)
        (fun p q k => (labelledLevels α β γ w i₀ sN m x p q k).coeff e) y v n =
      convolve (fun p q k => (labelledLevels α β γ w i₀ sN m p y q k).coeff e)
        (loopLevels α γ w i₀ sC a) x v n := by
  have ha : ∀ i k, w i ∉ (range ∘ α) k := fun i k => (hoff i k).1
  have hb : ∀ i k, w i ∉ (range ∘ β) k := fun i k => (hoff i k).2.1
  have hc : ∀ i k, w i ∉ (range ∘ γ) k := fun i k => (hoff i k).2.2
  have hu : ∀ {x y v} (i : Fin l) (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β))
      (torus (range ∘ γ)) (x : Gen α β).1 (y : Gen β γ).1 (v : Gen α γ).1),
      ∃! r, IsTriangleMultiplicity (w i) ψ r :=
    fun i ψ => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) ψ
  have e₁ : ∀ (x' : Gen α β) (t : Disc α β Jab x x') (u : Triangle α β γ K x' y v),
      triangleExponent α β γ w (spliceFirst t.1.1 u.1.1) =
        exponent α β w t.1.1 + triangleExponent α β γ w u.1.1 :=
    fun x' t u => (hab x x').exponentOf_glue (hK x' y v) t u
      (S := fun i => IsTriangleMultiplicity (w i) (spliceFirst t.1.1 u.1.1)) (fun i => hu i _)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceFirst (ha i) (hb i) (hc i) hn hm
  have e₂ : ∀ (y' : Gen β γ) (t : Disc β γ Jbc y y') (u : Triangle α β γ K x y' v),
      triangleExponent α β γ w (spliceSecond t.1.1 u.1.1) =
        exponent β γ w t.1.1 + triangleExponent α β γ w u.1.1 :=
    fun y' t u => (hbc y y').exponentOf_glue (hK x y' v) t u
      (S := fun i => IsTriangleMultiplicity (w i) (spliceSecond t.1.1 u.1.1)) (fun i => hu i _)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceSecond (ha i) (hb i) (hc i) hn hm
  have e₃ : ∀ (v' : Gen α γ) (t : Triangle α β γ K x y v') (u : Disc α γ Jac v' v),
      triangleExponent α β γ w (spliceThird t.1.1 u.1.1) =
        triangleExponent α β γ w t.1.1 + exponent α γ w u.1.1 :=
    fun v' t u => (hK x y v').exponentOf_glue (hac v' v) t u
      (S := fun i => IsTriangleMultiplicity (w i) (spliceThird t.1.1 u.1.1)) (fun i => hu i _)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceThird (ha i) (hb i) (hc i) hn hm
  exact labelled_comm_of_configurations (DA := Disc α β Jab) (DB := Disc β γ Jbc)
    (DC := Disc α γ Jac) (N := Triangle α β γ K)
    (MA := fun _ _ t r => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r)
    (MB := fun _ _ t r => IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i₀) t.1.1 r)
    (MC := fun _ _ t r => IsClassMultiplicity (range ∘ α) (range ∘ γ) (w i₀) t.1.1 r)
    (MN := fun _ _ _ t r => IsTriangleMultiplicity (w i₀) t.1.1 r)
    (σA := sA) (σB := sB) (σC := sC) (σN := sN) (κ := κ)
    (glue := MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v)
    (MK := fun ψ r => IsTriangleMultiplicity (w i₀) ψ r) n
    (fun x' => (hab x x').isLevelledPair (hK x' y v)
      (fun e => hu i₀ _)
      fun _ _ _ _ hn hm => isTriangleMultiplicity_spliceFirst (ha i₀) (hb i₀) (hc i₀) hn hm)
    (fun y' => (hbc y y').isLevelledPair (hK x y' v)
      (fun e => hu i₀ _)
      fun _ _ _ _ hn hm => isTriangleMultiplicity_spliceSecond (ha i₀) (hb i₀) (hc i₀) hn hm)
    (fun v' => (hK x y v').isLevelledPair (hac v' v)
      (fun e => hu i₀ _)
      fun _ _ _ _ hn hm => isTriangleMultiplicity_spliceThird (ha i₀) (hb i₀) (hc i₀) hn hm)
    (fun ψ _ => hsum ψ) (fun ψ => ∑ k, triangleExponent α β γ w ψ k • m k)
    (fun p q r t => ∑ k, triangleExponent α β γ w t.1.1 k • m k)
    (fun ⟨x', t, u⟩ => (sum_smul_add (e₁ x' t u) m).trans (by rw [lA, zero_add]))
    (fun ⟨y', t, u⟩ => (sum_smul_add (e₂ y' t u) m).trans (by rw [lB, zero_add]))
    (fun ⟨v', t, u⟩ => (sum_smul_add (e₃ v' t u) m).trans (by rw [lC, add_zero]))
    (fun ψ => ∑ k, triangleExponent α β γ w ψ k • a k)
    (fun p q t => ∑ k, exponent α β w t.1.1 k • a k)
    (fun p q t => ∑ k, exponent β γ w t.1.1 k • a k)
    (fun p q t => ∑ k, exponent α γ w t.1.1 k • a k)
    (fun p q r t => ∑ k, triangleExponent α β γ w t.1.1 k • a k)
    (fun ⟨x', t, u⟩ => sum_smul_add (e₁ x' t u) a) (fun ⟨y', t, u⟩ => sum_smul_add (e₂ y' t u) a)
    (fun ⟨v', t, u⟩ => sum_smul_add (e₃ v' t u) a)
    (fun x' => (hab x x').finite) (fun y' => (hbc y y').finite) (fun v' => (hac v' v).finite)
    zA zB zC e

end Triangles

section Rectangles

variable (hoff : ∀ i k,
    w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k) ∧ w i ∉ range (δ k))
  [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen γ δ)] [Finite (Gen α γ)] [Finite (Gen β δ)]
  [Finite (Gen α δ)] (hab : DiscLevelled α β w i₀ Jab) (hbc : DiscLevelled β γ w i₀ Jbc)
  (hcd : DiscLevelled γ δ w i₀ Jcd) (had : DiscLevelled α δ w i₀ Jad)
  (h₁ : TriangleLevelled α β γ w i₀ K₁) (h₂ : TriangleLevelled α γ δ w i₀ K₂)
  (h₃ : TriangleLevelled β γ δ w i₀ K₃) (h₄ : TriangleLevelled α β δ w i₀ K₄)
  {N : ℕ} (hR : RectangleLevelled α β γ δ w i₀ Jr N)
  {a : ∀ x x', Disc α β Jab x x' → R} {b : ∀ y y', Disc β γ Jbc y y' → R}
  {c : ∀ z z', Disc γ δ Jcd z z' → R} {e : ∀ v v', Disc α δ Jad v v' → R}
  {s₁ : ∀ x y p, Triangle α β γ K₁ x y p → R} {s₂ : ∀ p z v, Triangle α γ δ K₂ p z v → R}
  {s₃ : ∀ y z q, Triangle β γ δ K₃ y z q → R} {s₄ : ∀ x q v, Triangle α β δ K₄ x q v → R}
  {r : ∀ x y z v, Rectangle α β γ δ Jr x y z v → R} {κ : Gen α β → R}
  {κ' : Gen α β → Gen β γ → R} {μ : Gen α β → R} {x : Gen α β} {y : Gen β γ} {z : Gen γ δ}
  {v : Gen α δ}
include hoff hab hbc hcd had h₁ h₂ h₃ h₄ hR

/-- **The labelled triangles have the identity of the two cuts** in each multiplicity up to `N`,
where the discs at the four vertices have label zero, their signed counts vanish and the signs add
up to zero over the classes that wind at most `N` times about the basepoint. -/
theorem labelledLevels_assoc {n : ℤ} (hn : n ≤ N)
    (hsum : ∀ k, (∀ j, HasRectangleWinding (w i₀) k j → j ≤ N) → Finite {t // rectangleGlue α β γ
      δ Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr
        (x := x) (y := y) (z := z) (v := v) t = k} →
      ∑ᶠ t : {t // rectangleGlue α β γ δ Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr
        (x := x) (y := y) (z := z) (v := v) t = k},
          configurationSign a b c e s₁ s₂ s₃ s₄ r κ κ' μ x y z v t.1 = 0)
    (m : Fin l → M)
    (lA : ∀ x' (t : Disc α β Jab x x'), ∑ k, exponent α β w t.1.1 k • m k = 0)
    (lB : ∀ y' (t : Disc β γ Jbc y y'), ∑ k, exponent β γ w t.1.1 k • m k = 0)
    (lC : ∀ z' (t : Disc γ δ Jcd z z'), ∑ k, exponent γ δ w t.1.1 k • m k = 0)
    (lV : ∀ v' (t : Disc α δ Jad v' v), ∑ k, exponent α δ w t.1.1 k • m k = 0)
    (za : ∀ x' k, levelCount (a x x') (fun t r =>
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r) k = 0)
    (zb : ∀ y' k, levelCount (b y y') (fun t r =>
      IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i₀) t.1.1 r) k = 0)
    (zc : ∀ z' k, levelCount (c z z') (fun t r =>
      IsClassMultiplicity (range ∘ γ) (range ∘ δ) (w i₀) t.1.1 r) k = 0)
    (zd : ∀ v' k, levelCount (e v' v) (fun t r =>
      IsClassMultiplicity (range ∘ α) (range ∘ δ) (w i₀) t.1.1 r) k = 0) :
    convolve (fun (_ : Unit) p k => labelledLevels α β γ w i₀ s₁ m x y p k)
        (fun p (u : Gen α δ) k => labelledLevels α γ δ w i₀ s₂ m p z u k) () v n +
      AddMonoidAlgebra.single 0 (μ x) *
        convolve (fun (_ : Unit) q k => labelledLevels β γ δ w i₀ s₃ m y z q k)
          (fun q (u : Gen α δ) k => labelledLevels α β δ w i₀ s₄ m x q u k) () v n = 0 := by
  have ha : ∀ i k, w i ∉ (range ∘ α) k := fun i k => (hoff i k).1
  have hb : ∀ i k, w i ∉ (range ∘ β) k := fun i k => (hoff i k).2.1
  have hc : ∀ i k, w i ∉ (range ∘ γ) k := fun i k => (hoff i k).2.2.1
  have he : ∀ i k, w i ∉ (range ∘ δ) k := fun i k => (hoff i k).2.2.2
  have hu : ∀ {x y z v} (i : Fin l) (k : RectClass α β γ δ x y z v),
      ∃! n, HasRectangleWinding (w i) k n := fun i k =>
    existsUnique_hasRectangleWinding (ha i) (hb i) (hc i) (he i) k
  let p : ∀ x y z v, Rectangle α β γ δ Jr x y z v → Prop := fun x y z v t =>
    ∀ j, HasRectangleWinding (w i₀) t.1.1 j → j ≤ N
  refine labelled_assoc_of_configurations (DA := Disc α β Jab) (DB := Disc β γ Jbc)
    (DC := Disc γ δ Jcd) (DV := Disc α δ Jad) (T₁ := Triangle α β γ K₁)
    (T₂ := Triangle α γ δ K₂) (T₃ := Triangle β γ δ K₃) (T₄ := Triangle α β δ K₄)
    (Rc := fun x y z v => Subtype (p x y z v))
    (MA := fun _ _ t r => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r)
    (MB := fun _ _ t r => IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i₀) t.1.1 r)
    (MC := fun _ _ t r => IsClassMultiplicity (range ∘ γ) (range ∘ δ) (w i₀) t.1.1 r)
    (MV := fun _ _ t r => IsClassMultiplicity (range ∘ α) (range ∘ δ) (w i₀) t.1.1 r)
    (M₁ := fun _ _ _ t r => IsTriangleMultiplicity (w i₀) t.1.1 r)
    (M₂ := fun _ _ _ t r => IsTriangleMultiplicity (w i₀) t.1.1 r)
    (M₃ := fun _ _ _ t r => IsTriangleMultiplicity (w i₀) t.1.1 r)
    (M₄ := fun _ _ _ t r => IsTriangleMultiplicity (w i₀) t.1.1 r)
    (MR := fun _ _ _ _ t r => HasRectangleWinding (w i₀) t.1.1.1 r)
    (a := a) (b := b) (c := c) (d := e) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄)
    (r := fun x y z v t => r x y z v t.1)
    (κ := κ) (κ' := κ') (μ := μ)
    (glue := fun t => rectangleGlue α β γ δ Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr (x := x) (y := y)
      (z := z) (v := v) (Configurations.ofSubset t))
    (M := fun k r => HasRectangleWinding (w i₀) k r) n
    (fun p => (h₁ x y p).isLevelledPair (h₂ p z v)
      (fun e => hu i₀ _) fun _ _ _ _ hn hk =>
        hasRectangleWinding_spliceFirstPair (ha i₀) (hb i₀) (hc i₀) (he i₀) hn hk)
    (fun q => (h₃ y z q).isLevelledPair (h₄ x q v)
      (fun e => hu i₀ _) fun _ _ _ _ hn hk =>
        hasRectangleWinding_spliceSecondPair (ha i₀) (hb i₀) (hc i₀) (he i₀) hn hk)
    (fun x' => (hab x x').isLevelledPair (hR x' y z v)
      (fun e => hu i₀ _) fun _ _ _ _ hn hk =>
        hasRectangleWinding_spliceRectangleFirst (ha i₀) (hb i₀) (hc i₀) (he i₀) hn hk)
    (fun y' => (hbc y y').isLevelledPair (hR x y' z v)
      (fun e => hu i₀ _) fun _ _ _ _ hn hk =>
        hasRectangleWinding_spliceRectangleSecond (ha i₀) (hb i₀) (hc i₀) (he i₀) hn hk)
    (fun z' => (hcd z z').isLevelledPair (hR x y z' v)
      (fun e => hu i₀ _) fun _ _ _ _ hn hk =>
        hasRectangleWinding_spliceRectangleThird (ha i₀) (hb i₀) (hc i₀) (he i₀) hn hk)
    (fun v' => (hR x y z v').isLevelledPair (had v' v)
      (fun e => hu i₀ _) fun _ _ _ _ hn hk =>
        hasRectangleWinding_spliceRectangleLast (ha i₀) (hb i₀) (hc i₀) (he i₀) hn hk)
    (fun k hk _ hfin => finsum_fibre_ofSubset (fun t ht => ?_) hfin
      (hsum k fun j hj => ((hu i₀ k).unique hj hk).trans_le hn)) (fun k => ∑ i, rectangleExponent
        α β γ δ w k i • m i)
    (fun p q o t => ∑ k, triangleExponent α β γ w t.1.1 k • m k)
    (fun p q o t => ∑ k, triangleExponent α γ δ w t.1.1 k • m k)
    (fun p q o t => ∑ k, triangleExponent β γ δ w t.1.1 k • m k)
    (fun p q o t => ∑ k, triangleExponent α β δ w t.1.1 k • m k)
    (fun p q o u t => ∑ k, rectangleExponent α β γ δ w t.1.1.1 k • m k) ?_ ?_ ?_ ?_ ?_ ?_
    (fun x' => (hab x x').finite) (fun y' => (hbc y y').finite) (fun z' => (hcd z z').finite)
    (fun v' => (had v' v).finite) za zb zc zd
  · -- a configuration of a class up to `N` has a rectangle up to `N`
    subst ht
    have hkN : ∀ j, HasRectangleWinding (w i₀)
        (rectangleGlue α β γ δ Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr t) j → j ≤ N :=
      fun j hj => ((hu i₀ _).unique hj hk).trans_le hn
    rcases t with ((((t | t) | t) | t) | t) | t
    · trivial
    · trivial
    · intro j hj
      obtain ⟨l, hl, -⟩ := (hab x t.1).unique i₀ t.2.1
      linarith [(hab x t.1).nonneg i₀ t.2.1 l hl,
        hkN _ (hasRectangleWinding_spliceRectangleFirst (ha i₀) (hb i₀) (hc i₀) (he i₀) hl hj)]
    · intro j hj
      obtain ⟨l, hl, -⟩ := (hbc y t.1).unique i₀ t.2.1
      linarith [(hbc y t.1).nonneg i₀ t.2.1 l hl,
        hkN _ (hasRectangleWinding_spliceRectangleSecond (ha i₀) (hb i₀) (hc i₀) (he i₀) hl hj)]
    · intro j hj
      obtain ⟨l, hl, -⟩ := (hcd z t.1).unique i₀ t.2.1
      linarith [(hcd z t.1).nonneg i₀ t.2.1 l hl,
        hkN _ (hasRectangleWinding_spliceRectangleThird (ha i₀) (hb i₀) (hc i₀) (he i₀) hl hj)]
    · intro j hj
      obtain ⟨l, hl, -⟩ := (had t.1 v).unique i₀ t.2.2
      linarith [(had t.1 v).nonneg i₀ t.2.2 l hl,
        hkN _ (hasRectangleWinding_spliceRectangleLast (ha i₀) (hb i₀) (hc i₀) (he i₀) hj hl)]
  · rintro ⟨p, t, u⟩
    refine (sum_smul_add ((h₁ x y p).exponentOf_glue (h₂ p z v) t u
      (S := fun i => HasRectangleWinding (w i) (spliceFirstPair t.1.1 u.1.1)) (fun i => hu i _)
      fun i _ _ hn hk => hasRectangleWinding_spliceFirstPair (ha i) (hb i) (hc i) (he i) hn hk)
        m).trans ?_
    rfl
  · rintro ⟨q, t, u⟩
    refine (sum_smul_add ((h₃ y z q).exponentOf_glue (h₄ x q v) t u
      (S := fun i => HasRectangleWinding (w i) (spliceSecondPair t.1.1 u.1.1)) (fun i => hu i _)
      fun i _ _ hn hk => hasRectangleWinding_spliceSecondPair (ha i) (hb i) (hc i) (he i) hn hk)
        m).trans ?_
    rfl
  · rintro ⟨x', t, u⟩
    refine (sum_smul_add ((hab x x').exponentOf_glue (hR x' y z v) t u
      (S := fun i => HasRectangleWinding (w i) (spliceRectangleFirst t.1.1 u.1.1.1)) (fun i => hu
        i _)
      fun i _ _ hn hk => hasRectangleWinding_spliceRectangleFirst (ha i) (hb i) (hc i) (he i) hn
        hk) m).trans ?_
    exact (congrArg (· + _) (lA x' t)).trans (zero_add _)
  · rintro ⟨y', t, u⟩
    refine (sum_smul_add ((hbc y y').exponentOf_glue (hR x y' z v) t u
      (S := fun i => HasRectangleWinding (w i) (spliceRectangleSecond t.1.1 u.1.1.1)) (fun i =>
        hu i _)
      fun i _ _ hn hk => hasRectangleWinding_spliceRectangleSecond (ha i) (hb i) (hc i) (he i) hn
        hk) m).trans ?_
    exact (congrArg (· + _) (lB y' t)).trans (zero_add _)
  · rintro ⟨z', t, u⟩
    refine (sum_smul_add ((hcd z z').exponentOf_glue (hR x y z' v) t u
      (S := fun i => HasRectangleWinding (w i) (spliceRectangleThird t.1.1 u.1.1.1)) (fun i => hu
        i _)
      fun i _ _ hn hk => hasRectangleWinding_spliceRectangleThird (ha i) (hb i) (hc i) (he i) hn
        hk) m).trans ?_
    exact (congrArg (· + _) (lC z' t)).trans (zero_add _)
  · rintro ⟨v', t, u⟩
    refine (sum_smul_add ((hR x y z v').exponentOf_glue (had v' v) t u
      (S := fun i => HasRectangleWinding (w i) (spliceRectangleLast t.1.1.1 u.1.1)) (fun i => hu
        i _)
      fun i _ _ hn hk => hasRectangleWinding_spliceRectangleLast (ha i) (hb i) (hc i) (he i) hn
        hk) m).trans ?_
    exact (congrArg (_ + ·) (lV v' u)).trans (add_zero _)

end Rectangles

end FloerTheory.SignedRectangles

/-
The twisted triangle map at a generator of the middle pair.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Twisted
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.SelectedClasses

/-!
# Twisted triangle maps

For a selection of triangle classes that splicing the discs of index one neither leaves nor
enters, the weights of the selected rigid triangles through a generator `θ` of the middle pair
add up to a matrix from a set of generators of the first pair to one of the third pair.  If the
twisted boundary of `θ` vanishes it commutes with the twisted differentials (Ozsváth and Szabó,
Theorem 8.12, class by class and with twisted coefficients).

## Main definitions

* `FloerTheory.TorsionNonvanishing.twistedTriangle`: the matrix, rows for the targets.
* `FloerTheory.TorsionNonvanishing.TriangleInputs`: finiteness, positivity, closedness, evenness.

## Main results

* `FloerTheory.TorsionNonvanishing.TriangleInputs.twistedMatrix_mul_twistedTriangle`: the chain map.
* `FloerTheory.TorsionNonvanishing.TriangleInputs.of_levelEnds`: the inputs from those of each
  multiplicity at a point.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.MinusTriangle (SelectedTriangles Configurations glue)
open FloerAnalysis.Weighted (weight weight_add triangleExponent)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {R : Type*} [CommRing R] {l : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (α β γ : Fin d → Circle → S) (q : Fin l → S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (P : ∀ x y v : SymmetricProductSpace S d, TriangleClass (torus (range ∘ α)) (torus (range ∘ β))
    (torus (range ∘ γ)) x y v → Prop)

/-- The selected rigid triangles through three generators. -/
abbrev Selected (x : Gen α β) (y : Gen β γ) (v : Gen α γ) : Type _ :=
  SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K P (x : SymmetricProductSpace S d) y v

/-- The matrix of the weights of the selected triangles through `θ`, rows for the targets. -/
def twistedTriangle (u : Fin l → R) (A : Set (Gen α β)) (θ : Gen β γ) (C : Set (Gen α γ)) :
    Matrix C A R :=
  Matrix.of fun v x => ∑ᶠ t : Selected α β γ K P x.1 θ v.1,
    Weighted.triangleWeight u α β γ q K t.1

/-- What the twisted triangle map takes: finitely many discs and selected triangles, none negative
at the points, a selection kept by the discs, closedness, and evenly many configurations over the
selected classes of index one. -/
structure TriangleInputs (A : Set (Gen α β)) (θ : Gen β γ) (C : Set (Gen α γ)) : Prop where
  /-- The points lie off the circles. -/
  off : ∀ i k, q i ∉ range (α k) ∧ q i ∉ range (β k) ∧ q i ∉ range (γ k)
  /-- The discs of the first pair between members are finitely many. -/
  finite_ab : ∀ x ∈ A, ∀ x' ∈ A, Finite (Disc α β Jab x x')
  /-- The discs of the middle pair from `θ` are finitely many. -/
  finite_bc : ∀ y, Finite (Disc β γ Jbc θ y)
  /-- The discs of the third pair between members are finitely many. -/
  finite_ac : ∀ v ∈ C, ∀ v' ∈ C, Finite (Disc α γ Jac v v')
  /-- The selected triangles at `θ` and at the ends of its discs are finitely many. -/
  finite : ∀ x ∈ A, ∀ y, (y = θ ∨ Nonempty (Disc β γ Jbc θ y)) → ∀ v ∈ C,
    Finite (Selected α β γ K P x y v)
  /-- The discs of the first pair lead from members to members. -/
  closed_ab : ∀ x x' : Gen α β, x ∈ A → Nonempty (Disc α β Jab x x') → x' ∈ A
  /-- The discs of the third pair lead to members from members alone. -/
  closed_ac : ∀ v' v : Gen α γ, v ∈ C → Nonempty (Disc α γ Jac v' v) → v' ∈ C
  /-- The discs of the first pair keep the selection. -/
  first : ∀ x ∈ A, ∀ v ∈ C, ∀ (x' : Gen α β) (o : Disc α β Jab x x') ψ,
    P (x : SymmetricProductSpace S d) θ v (spliceFirst o.1.1 ψ) ↔ P x' θ v ψ
  /-- The discs of the middle pair keep the selection. -/
  second : ∀ x ∈ A, ∀ v ∈ C, ∀ (y : Gen β γ) (o : Disc β γ Jbc θ y) ψ,
    P (x : SymmetricProductSpace S d) θ v (spliceSecond o.1.1 ψ) ↔ P x y v ψ
  /-- The discs of the third pair keep the selection. -/
  third : ∀ x ∈ A, ∀ v ∈ C, ∀ (v' : Gen α γ) (o : Disc α γ Jac v' v) ψ,
    P (x : SymmetricProductSpace S d) θ v (spliceThird ψ o.1.1) ↔ P x θ v' ψ
  /-- The discs of the first pair are not negative at the points. -/
  nonneg_ab : ∀ (x x' : Gen α β) (o : Disc α β Jab x x') i n,
    IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) o.1.1 n → 0 ≤ n
  /-- The discs of the middle pair are not negative at the points. -/
  nonneg_bc : ∀ (y y' : Gen β γ) (o : Disc β γ Jbc y y') i n,
    IsClassMultiplicity (range ∘ β) (range ∘ γ) (q i) o.1.1 n → 0 ≤ n
  /-- The discs of the third pair are not negative at the points. -/
  nonneg_ac : ∀ (v v' : Gen α γ) (o : Disc α γ Jac v v') i n,
    IsClassMultiplicity (range ∘ α) (range ∘ γ) (q i) o.1.1 n → 0 ≤ n
  /-- The selected triangles are not negative at the points. -/
  nonneg : ∀ x y v (t : Selected α β γ K P x y v) i n,
    IsTriangleMultiplicity (q i) t.1.1.1 n → 0 ≤ n
  /-- The configurations over a selected class of index one are evenly many. -/
  even : ∀ x ∈ A, ∀ v ∈ C, ∀ ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β))
      (torus (range ∘ γ)) (x : SymmetricProductSpace S d) θ v,
    IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 → P x θ v ψ →
    (Nat.card {t // glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x θ v t = ψ} :
      ZMod 2) = 0

namespace TriangleInputs

variable {α β γ q Jab Jbc Jac K P} {A : Set (Gen α β)} {θ : Gen β γ} {C : Set (Gen α γ)}
  (h : TriangleInputs α β γ q Jab Jbc Jac K P A θ C)
include h

variable (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
include hα hβ hγ hαβ hβγ hαγ

/-- **The twisted triangle map at a cycle is a chain map.** -/
theorem twistedMatrix_mul_twistedTriangle [CharP R 2] [Fintype A] [Fintype C]
    [Finite (Gen β γ)] (u : Fin l → R)
    (hθ : ∀ y, Weighted.discSum u β γ q Jbc θ y = 0) :
    twistedMatrix α γ q Jac u C * twistedTriangle α β γ q K P u A θ C =
      twistedTriangle α β γ q K P u A θ C * twistedMatrix α β q Jab u A := by
  classical
  let := ZMod.algebra R 2
  have := Fintype.ofFinite (Gen β γ)
  refine Matrix.ext fun v x => ?_
  have := fun a b : A => h.finite_ab a.1 a.2 b.1 b.2
  have := fun a b : A => Fintype.ofFinite (Disc α β Jab a.1 b.1)
  have := h.finite_bc
  have := fun y => Fintype.ofFinite (Disc β γ Jbc θ y)
  have := fun a b : C => h.finite_ac a.1 a.2 b.1 b.2
  have := fun a b : C => Fintype.ofFinite (Disc α γ Jac a.1 b.1)
  have := fun (a : A) (c : C) => h.finite a.1 a.2 θ (.inl rfl) c.1 c.2
  have := fun (a : A) (c : C) => Fintype.ofFinite (Selected α β γ K P a.1 θ c.1)
  have := fun (a : A) (y : {y // Nonempty (Disc β γ Jbc θ y)}) (c : C) =>
    h.finite a.1 a.2 y.1 (.inr y.2) c.1 c.2
  have := fun (a : A) (y : {y // Nonempty (Disc β γ Jbc θ y)}) (c : C) =>
    Fintype.ofFinite (Selected α β γ K P a.1 y.1 c.1)
  simp only [Matrix.mul_apply, twistedMatrix, twistedTriangle, Matrix.of_apply]
  -- the configurations with a selected triangle between members
  let T := ((Σ a : A, Disc α β Jab x.1 a.1 × Selected α β γ K P a.1 θ v.1) ⊕
      (Σ y : {y // Nonempty (Disc β γ Jbc θ y)},
        Disc β γ Jbc θ y.1 × Selected α β γ K P x.1 y.1 v.1)) ⊕
      (Σ c : C, Selected α β γ K P x.1 θ c.1 × Disc α γ Jac c.1 v.1)
  let F : T → Configurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x.1 θ v.1 :=
    Sum.map (Sum.map (fun t => ⟨t.1.1, t.2.1, t.2.2.1⟩) fun t => ⟨t.1.1, t.2.1, t.2.2.1⟩)
      fun t => ⟨t.1.1, t.2.1.1, t.2.2⟩
  let g := fun t => glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x.1 θ v.1 (F t)
  let w := fun ψ => weight u (triangleExponent α β γ q ψ
    (x := x.1) (y := θ) (v := v.1))
  have ha : ∀ i, ∀ k, q i ∉ (range ∘ α) k := fun i k => (h.off i k).1
  have hb : ∀ i, ∀ k, q i ∉ (range ∘ β) k := fun i k => (h.off i k).2.1
  have hc : ∀ i, ∀ k, q i ∉ (range ∘ γ) k := fun i k => (h.off i k).2.2
  have key : ∑ t : T, w (g t) = 0 := by
    refine (finsum_eq_sum_of_fintype _).symm.trans
      (Weighted.finsum_eq_zero_of_even_fibres g w (Set.toFinite _) fun ψ _ => ?_)
    by_cases hψ : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 ∧ P x.1 θ v.1 ψ
    · refine Eq.trans (congrArg Nat.cast (Nat.card_eq_of_bijective
        (fun t => ⟨F t.1, t.2⟩) ⟨?_, ?_⟩))
        (h.even x.1 x.2 v.1 v.2 ψ hψ.1 hψ.2)
      · rintro ⟨s, _⟩ ⟨t, _⟩ e
        refine Subtype.ext ?_
        have e := congrArg Subtype.val e
        rcases s with ((⟨a, o, s⟩ | ⟨y, o, s⟩) | ⟨c, s, o⟩) <;>
          rcases t with ((⟨a', o', s'⟩ | ⟨y', o', s'⟩) | ⟨c', s', o'⟩) <;>
          simp only [F, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq,
            Sum.inr.injEq] at e
        · obtain rfl : a = a' := Subtype.ext (congrArg Sigma.fst e)
          obtain ⟨-, rfl, hs⟩ : a.1 = a.1 ∧ o = o' ∧ s.1 = s'.1 := by simpa using e
          obtain rfl := Subtype.ext hs; rfl
        · obtain rfl : y = y' := Subtype.ext (congrArg Sigma.fst e)
          obtain ⟨-, rfl, hs⟩ : y.1 = y.1 ∧ o = o' ∧ s.1 = s'.1 := by simpa using e
          obtain rfl := Subtype.ext hs; rfl
        · obtain rfl : c = c' := Subtype.ext (congrArg Sigma.fst e)
          obtain ⟨-, hs, rfl⟩ : c.1 = c.1 ∧ s.1 = s'.1 ∧ o = o' := by simpa using e
          obtain rfl := Subtype.ext hs; rfl
      · rintro ⟨(⟨a, o, s⟩ | ⟨y, o, s⟩) | ⟨c, s, o⟩, rfl⟩
        · exact ⟨⟨.inl (.inl ⟨⟨a, h.closed_ab x.1 a x.2 ⟨o⟩⟩, o, s,
            (h.first x.1 x.2 v.1 v.2 a o _).1 hψ.2⟩), rfl⟩, rfl⟩
        · exact ⟨⟨.inl (.inr ⟨⟨y, ⟨o⟩⟩, o, s, (h.second x.1 x.2 v.1 v.2 y o _).1 hψ.2⟩), rfl⟩, rfl⟩
        · exact ⟨⟨.inr ⟨⟨c, h.closed_ac c v.1 v.2 ⟨o⟩⟩,
            ⟨s, (h.third x.1 x.2 v.1 v.2 c o _).1 hψ.2⟩, o⟩, rfl⟩, rfl⟩
    · have : IsEmpty {t // g t = ψ} := by
        refine ⟨fun ⟨t, ht⟩ => hψ (ht ▸ ?_)⟩
        rcases t with ((⟨a, o, s⟩ | ⟨y, o, s⟩) | ⟨c, s, o⟩)
        · exact ⟨Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ o.1.2 s.1.1.2,
            (h.first x.1 x.2 v.1 v.2 a.1 o s.1.1.1).2 s.2⟩
        · exact ⟨Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ o.1.2 s.1.1.2,
            (h.second x.1 x.2 v.1 v.2 y.1 o s.1.1.1).2 s.2⟩
        · exact ⟨Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ s.1.1.2 o.1.2,
            (h.third x.1 x.2 v.1 v.2 c.1 o s.1.1.1).2 s.2⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have h₁ : ∀ (a : A) (o : Disc α β Jab x.1 a.1) (s : Selected α β γ K P a.1 θ v.1),
      w (g (.inl (.inl ⟨a, o, s⟩))) = Weighted.discWeight u α β q Jab o *
        Weighted.triangleWeight u α β γ q K s.1 := fun a o s =>
    (congrArg (weight u) (exponentOf_add
      (fun i => CLS.existsUnique_hasClassMultiplicity (ha i) (hb i) o.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) s.1.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
      (h.nonneg_ab _ _ o) (h.nonneg _ _ _ s)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceFirst (ha i) (hb i) (hc i) hn hm)).trans
        (weight_add u _ _)
  have h₂ : ∀ (y : {y // Nonempty (Disc β γ Jbc θ y)}) (o : Disc β γ Jbc θ y.1)
      (s : Selected α β γ K P x.1 y.1 v.1),
      w (g (.inl (.inr ⟨y, o, s⟩))) = Weighted.discWeight u β γ q Jbc o *
        Weighted.triangleWeight u α β γ q K s.1 := fun y o s =>
    (congrArg (weight u) (exponentOf_add
      (fun i => CLS.existsUnique_hasClassMultiplicity (hb i) (hc i) o.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) s.1.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
      (h.nonneg_bc _ _ o) (h.nonneg _ _ _ s)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceSecond (ha i) (hb i) (hc i) hn hm)).trans
        (weight_add u _ _)
  have h₃ : ∀ (c : C) (s : Selected α β γ K P x.1 θ c.1) (o : Disc α γ Jac c.1 v.1),
      w (g (.inr ⟨c, s, o⟩)) = Weighted.triangleWeight u α β γ q K s.1 *
        Weighted.discWeight u α γ q Jac o := fun c s o =>
    (congrArg (weight u) (exponentOf_add
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) s.1.1.1)
      (fun i => CLS.existsUnique_hasClassMultiplicity (ha i) (hc i) o.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
      (h.nonneg _ _ _ s) (h.nonneg_ac _ _ o)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceThird (ha i) (hb i) (hc i) hn hm)).trans
        (weight_add u _ _)
  simp only [T, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, h₁, h₂, h₃,
    ← Finset.mul_sum, ← Finset.sum_mul] at key
  have hB : ∀ y, ∑ o : Disc β γ Jbc θ y, Weighted.discWeight u β γ q Jbc o = 0 := fun y =>
    (finsum_eq_sum_of_fintype _).symm.trans (hθ y)
  simp only [hB, zero_mul, Finset.sum_const_zero, add_zero] at key
  simp only [Weighted.discSum, finsum_eq_sum_of_fintype]
  rw [CharTwo.add_eq_zero] at key
  refine Eq.trans (Finset.sum_congr rfl fun c _ => mul_comm _ _) (key.symm.trans ?_)
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end TriangleInputs

variable {α β γ q Jab Jbc Jac K P} {A : Set (Gen α β)} {θ : Gen β γ} {C : Set (Gen α γ)}

/-- The inputs from those of each multiplicity at a point, when the selected triangles through
three generators have bounded multiplicity there and the twisted inputs hold on both sets. -/
theorem TriangleInputs.of_levelEnds {z : S}
    (h : MinusTriangle.LevelEnds α β γ z Jab Jbc Jac K)
    (hA : TwistedInputs α β q Jab A) (hC : TwistedInputs α γ q Jac C)
    (hα : IsCurveFamily α) (hγ : IsCurveFamily γ) (hαγ : Crosses α γ)
    (hoff : ∀ i k, q i ∉ range (α k) ∧ q i ∉ range (β k) ∧ q i ∉ range (γ k))
    (hθ : ∀ y, Finite (Disc β γ Jbc θ y))
    (hbc : ∀ (y y' : Gen β γ) (o : Disc β γ Jbc y y') i n,
      IsClassMultiplicity (range ∘ β) (range ∘ γ) (q i) o.1.1 n → 0 ≤ n)
    (hpos : ∀ x y v (t : Selected α β γ K P x y v) i n,
      IsTriangleMultiplicity (q i) t.1.1.1 n → 0 ≤ n)
    (hbound : ∀ x ∈ A, ∀ y, (y = θ ∨ Nonempty (Disc β γ Jbc θ y)) → ∀ v ∈ C, ∃ N : ℤ,
      ∀ t : Selected α β γ K P x y v, ∀ n, IsTriangleMultiplicity z t.1.1.1 n → n ≤ N)
    (first : ∀ x ∈ A, ∀ v ∈ C, ∀ (x' : Gen α β) (o : Disc α β Jab x x') ψ,
      P (x : SymmetricProductSpace S d) θ v (spliceFirst o.1.1 ψ) ↔ P x' θ v ψ)
    (second : ∀ x ∈ A, ∀ v ∈ C, ∀ (y : Gen β γ) (o : Disc β γ Jbc θ y) ψ,
      P (x : SymmetricProductSpace S d) θ v (spliceSecond o.1.1 ψ) ↔ P x y v ψ)
    (third : ∀ x ∈ A, ∀ v ∈ C, ∀ (v' : Gen α γ) (o : Disc α γ Jac v' v) ψ,
      P (x : SymmetricProductSpace S d) θ v (spliceThird ψ o.1.1) ↔ P x θ v' ψ) :
    TriangleInputs α β γ q Jab Jbc Jac K P A θ C where
  off := hoff
  finite_ab := hA.finite
  finite_bc := hθ
  finite_ac := hC.finite
  finite x hx y hy v hv := by
    obtain ⟨N, hN⟩ := hbound x hx y hy v hv
    choose n hn _ using fun t : Selected α β γ K P x y v => existsUnique_isTriangleMultiplicity
      (fun k => (h.off k).1) (fun k => (h.off k).2.1) (fun k => (h.off k).2.2) t.1.1.1
    have := h.finite x y v
    exact Finite.of_injective (β := Σ m : ↥(Finset.Icc (0 : ℤ) N),
        MinusTriangle.LevelTriangle α β γ z K x y v m)
      (fun t => ⟨⟨n t, Finset.mem_Icc.2 ⟨h.nonneg x y v t.1 _ (hn t), hN t _ (hn t)⟩⟩,
        t.1, hn t⟩)
      fun t t' e => Subtype.ext (congrArg (fun s : Σ m : ↥(Finset.Icc (0 : ℤ) N),
        MinusTriangle.LevelTriangle α β γ z K x y v m => s.2.1) e)
  closed_ab x x' hx := fun ⟨o⟩ => hA.closed x x' hx ⟨o.1.1⟩
  closed_ac v' v hv := fun ⟨o⟩ => by
    obtain ⟨φ, -⟩ := exists_inverse_class hα hγ hαγ v'.2 v.2 o.1.1
    exact hC.closed v v' hv ⟨φ⟩
  first := first
  second := second
  third := third
  nonneg_ab x x' o := hA.nonneg x x' o.1.1 ⟨_, o.2.2⟩
  nonneg_bc := hbc
  nonneg_ac v v' o := hC.nonneg v v' o.1.1 ⟨_, o.2.2⟩
  nonneg := hpos
  even x _ v _ ψ h1 _ := h.even x θ v ψ h1

end FloerTheory.TorsionNonvanishing

end

import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.Triangular
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.SelectedClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.LargePlus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.LevelRegion

/-!
# The map over `F₂[U]` of the classes of one level

In a triple with two points `w` and `z` off the curves let the discs of the first two pairs have
one multiplicity at both points and those of the third pair the difference of the levels `A`.
Then the classes of triangles whose multiplicities at `z` and `w` differ by `t - A v`, for their
third corner `v`, are kept by splicing discs.  Their rigid triangles at a cycle give a map over
`F₂[U]` that commutes with the differentials and whose terms `U ^ k · v` have `A v - k ≤ t`; so
for large surgeries it is bijective on a class as soon as its part onto the hook is triangular.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.LevelTriangles.selection`: the classes.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.LevelTriangles.HasCounts`: what is used of the
  counts.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.classPart`: the part of a map over `F₂[U]` on
  one class.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.LevelTriangles.HasCounts.exists_levelMap`: the
  map.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.LevelTriangles.HasCounts.exists_classMap`: on a
  class, with bijective part onto the hook. -/

noncomputable section

open scoped Manifold ContDiff

open HeegaardFloer HeegaardFloer.CurveFamily FurtherProofs.DInvariant.KnotFloer.SurgeryFormula Set
  Finsupp

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

section ClassPart

variable {X L : Type*} {lab : X → L} {l : L}

/-- The part on the class `l` of a map over `F₂[U]`. -/
def classPart (lab : X → L) (l : L) (δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)) :
    ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] ({x // lab x ∈ ({l} : Set L)} →₀ FU) :=
  lcomapDomain Subtype.val Subtype.val_injective ∘ₗ δ ∘ₗ lmapDomain FU FU Subtype.val

/-- The entries of the part on a class. -/
theorem classPart_single (δ : (X →₀ FU) →ₗ[FU] (X →₀ FU))
    (x y : {x // lab x ∈ ({l} : Set L)}) :
    classPart lab l δ (single x 1) y = δ (single x.1 1) y.1 := by
  rw [classPart, LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
  rfl

/-- The class is a subcomplex when the entries keep the label. -/
theorem lmapDomain_comp_classPart {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
    (hlab : ∀ x y, δ (single x 1) y ≠ 0 → lab y = lab x) :
    lmapDomain FU FU (Subtype.val : {x // lab x ∈ ({l} : Set L)} → X) ∘ₗ classPart lab l δ =
      δ ∘ₗ lmapDomain FU FU Subtype.val := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single]
  by_cases hy : lab y ∈ ({l} : Set L)
  · rw [show y = Subtype.val (⟨y, hy⟩ : {x // lab x ∈ ({l} : Set L)}) from rfl,
      mapDomain_apply Subtype.val_injective, classPart_single]
  · rw [mapDomain_of_notMem_range _ _ (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hy hz)]
    by_contra hne
    exact hy (show lab y = l from (hlab _ _ (Ne.symm hne)).trans x.2)

end ClassPart

namespace LevelTriangles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The classes of triangles whose multiplicities at `z` and at `w` differ by `t - A v` for their
third corner `v`. -/
def selection (a b c : Fin d → Set S) (w z : S) (A : SymmetricProductSpace S d → ℤ) (t : ℤ)
    (x y v : SymmetricProductSpace S d) (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) :
    Prop :=
  ∃ m n, IsTriangleMultiplicity w ψ m ∧ IsTriangleMultiplicity z ψ n ∧ n - m = t - A v

variable {α β γ : Fin d → Circle → S} {w z : S} {A : SymmetricProductSpace S d → ℤ} {t : ℤ}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

variable (hw : (∀ k, w ∉ (range ∘ α) k) ∧ (∀ k, w ∉ (range ∘ β) k) ∧ ∀ k, w ∉ (range ∘ γ) k)
  (hz : (∀ k, z ∉ (range ∘ α) k) ∧ (∀ k, z ∉ (range ∘ β) k) ∧ ∀ k, z ∉ (range ∘ γ) k)

include hw hz

/-- The selection, read at the two multiplicities of a class. -/
theorem selection_iff {x y v : SymmetricProductSpace S d}
    {ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v} {m n : ℤ}
    (hm : IsTriangleMultiplicity w ψ m) (hn : IsTriangleMultiplicity z ψ n) :
    selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t x y v ψ ↔ n - m = t - A v := by
  refine ⟨?_, fun e => ⟨m, n, hm, hn, e⟩⟩
  rintro ⟨m', n', hm', hn', e⟩
  rwa [(existsUnique_isTriangleMultiplicity hz.1 hz.2.1 hz.2.2 ψ).unique hn hn',
    (existsUnique_isTriangleMultiplicity hw.1 hw.2.1 hw.2.2 ψ).unique hm hm']

/-- Discs of the first pair with one multiplicity at both points keep the selection. -/
theorem selection_spliceFirst {x x' y v : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x x'}
    (hφ : ∀ m n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) w φ m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z φ n → n = m)
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x' y v) :
    selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t x y v (spliceFirst φ ψ) ↔
      selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t x' y v ψ := by
  obtain ⟨hw₁, hw₂, hw₃⟩ := hw
  obtain ⟨hz₁, hz₂, hz₃⟩ := hz
  obtain ⟨m₁, hm₁, -⟩ := CLS.existsUnique_hasClassMultiplicity hw₁ hw₂ φ
  obtain ⟨n₁, hn₁, -⟩ := CLS.existsUnique_hasClassMultiplicity hz₁ hz₂ φ
  obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ ψ
  obtain rfl := hφ m₁ n₁ hm₁ hn₁
  rw [selection_iff ⟨hw₁, hw₂, hw₃⟩ ⟨hz₁, hz₂, hz₃⟩
      (isTriangleMultiplicity_spliceFirst hw₁ hw₂ hw₃ hm₁ hm)
      (isTriangleMultiplicity_spliceFirst hz₁ hz₂ hz₃ hn₁ hn),
    selection_iff ⟨hw₁, hw₂, hw₃⟩ ⟨hz₁, hz₂, hz₃⟩ hm hn, add_sub_add_left_eq_sub]

/-- Discs of the second pair with one multiplicity at both points keep the selection. -/
theorem selection_spliceSecond {x y y' v : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ β)) (torus (range ∘ γ)) y y'}
    (hφ : ∀ m n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ β) (range ∘ γ) w φ m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ β) (range ∘ γ) z φ n → n = m)
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y' v) :
    selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t x y v (spliceSecond φ ψ) ↔
      selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t x y' v ψ := by
  obtain ⟨hw₁, hw₂, hw₃⟩ := hw
  obtain ⟨hz₁, hz₂, hz₃⟩ := hz
  obtain ⟨m₁, hm₁, -⟩ := CLS.existsUnique_hasClassMultiplicity hw₂ hw₃ φ
  obtain ⟨n₁, hn₁, -⟩ := CLS.existsUnique_hasClassMultiplicity hz₂ hz₃ φ
  obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ ψ
  obtain rfl := hφ m₁ n₁ hm₁ hn₁
  rw [selection_iff ⟨hw₁, hw₂, hw₃⟩ ⟨hz₁, hz₂, hz₃⟩
      (isTriangleMultiplicity_spliceSecond hw₁ hw₂ hw₃ hm₁ hm)
      (isTriangleMultiplicity_spliceSecond hz₁ hz₂ hz₃ hn₁ hn),
    selection_iff ⟨hw₁, hw₂, hw₃⟩ ⟨hz₁, hz₂, hz₃⟩ hm hn, add_sub_add_left_eq_sub]

/-- Discs of the third pair with the difference of the levels keep the selection. -/
theorem selection_spliceThird {x y v' v : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) v' v}
    (hφ : ∀ m n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) w φ m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) z φ n →
        n - m = A v' - A v)
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v') :
    selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t x y v (spliceThird ψ φ) ↔
      selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t x y v' ψ := by
  obtain ⟨hw₁, hw₂, hw₃⟩ := hw
  obtain ⟨hz₁, hz₂, hz₃⟩ := hz
  obtain ⟨m₁, hm₁, -⟩ := CLS.existsUnique_hasClassMultiplicity hw₁ hw₃ φ
  obtain ⟨n₁, hn₁, -⟩ := CLS.existsUnique_hasClassMultiplicity hz₁ hz₃ φ
  obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ ψ
  have := hφ m₁ n₁ hm₁ hn₁
  rw [selection_iff ⟨hw₁, hw₂, hw₃⟩ ⟨hz₁, hz₂, hz₃⟩
      (isTriangleMultiplicity_spliceThird hw₁ hw₂ hw₃ hm hm₁)
      (isTriangleMultiplicity_spliceThird hz₁ hz₂ hz₃ hn hn₁),
    selection_iff ⟨hw₁, hw₂, hw₃⟩ ⟨hz₁, hz₂, hz₃⟩ hm hn]
  omega

omit hw hz

/-- The counts of the triple at the levels `A`, the level `t`, the paths `Jab`, `Jbc`, `Jac`, the
family `K` and the second vertex `θ` have the properties that the map over `F₂[U]` needs. -/
structure HasCounts (a b c : Fin d → Set S) (w z : S) (A : SymmetricProductSpace S d → ℤ) (t : ℤ)
    (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (θ : ↥(torus b ∩ torus c)) : Prop where
  /-- The discs of the first pair have one multiplicity at both points. -/
  level_first : ∀ (x x' : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 x'.1)
    (m n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk a b w φ m →
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ n → n = m
  /-- The levels are those of the discs of the third pair. -/
  level : ∀ (x y : ↥(torus a ∩ torus c)) (φ : WhitneyClass (torus a) (torus c) x.1 y.1) (m n : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk a c w φ m →
      HasClassMultiplicity SymmetricProductSpace.mk a c z φ n → n - m = A x.1 - A y.1
  /-- The discs of the second pair have one multiplicity at both points. -/
  level_theta : ∀ (y y' : ↥(torus b ∩ torus c)) (φ : WhitneyClass (torus b) (torus c) y.1 y'.1)
    (m n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk b c w φ m →
      HasClassMultiplicity SymmetricProductSpace.mk b c z φ n → n = m
  /-- The discs of index one of the three pairs are finitely many. -/
  finite_discs : (∀ x x' : ↥(torus a ∩ torus b), Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a b Jab x.1 x'.1)) ∧
    (∀ y y' : ↥(torus b ∩ torus c), Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk b c Jbc y.1 y'.1)) ∧
    ∀ v v' : ↥(torus a ∩ torus c), Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a c Jac v.1 v'.1)
  /-- They are non-negative at `w`. -/
  nonneg_discs : (∀ (x x' : ↥(torus a ∩ torus b))
      (o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b Jab x.1 x'.1) n,
      HasClassMultiplicity SymmetricProductSpace.mk a b w o.1.1 n → 0 ≤ n) ∧
    (∀ (y y' : ↥(torus b ∩ torus c))
      (o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk b c Jbc y.1 y'.1) n,
      HasClassMultiplicity SymmetricProductSpace.mk b c w o.1.1 n → 0 ≤ n) ∧
    ∀ (v v' : ↥(torus a ∩ torus c))
      (o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a c Jac v.1 v'.1) n,
      HasClassMultiplicity SymmetricProductSpace.mk a c w o.1.1 n → 0 ≤ n
  /-- The selected triangles are finitely many. -/
  finite_triangles : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c)),
    Finite (MinusTriangle.SelectedTriangles a b c K (selection a b c w z A t) x.1 y.1 v.1)
  /-- They are non-negative at both points. -/
  nonneg : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (u : MinusTriangle.SelectedTriangles a b c K (selection a b c w z A t) x.1 y.1 v.1) m,
    IsTriangleMultiplicity w u.1.1.1 m ∨ IsTriangleMultiplicity z u.1.1.1 m → 0 ≤ m
  /-- The configurations over a selected class of index one are evenly many. -/
  even : ∀ x y v ψ, IsTriangleIndex a b c ψ 1 → selection a b c w z A t x.1 y.1 v.1 ψ →
    (Nat.card {u // MinusTriangle.glue a b c Jab Jbc Jac K x y v u = ψ} : ZMod 2) = 0
  /-- The second vertex is a cycle. -/
  cycle : minusDifferential b c (fun _ : Fin 1 => w) Jbc (single θ 1) = 0

namespace HasCounts

variable {θ : ↥(torus (range ∘ β) ∩ torus (range ∘ γ))}
  (h : HasCounts (range ∘ α) (range ∘ β) (range ∘ γ) w z A t Jab Jbc Jac K θ)
  (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)

include h hw hz hα hβ hγ hαβ hβγ hαγ

/-- The selection has the properties that the chain map of selected classes needs. -/
theorem selectedEnds : MinusTriangle.SelectedEnds (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K
    (selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t) fun _ : Fin 1 => w := by
  exact
  { finite := ⟨(finite_generators hα hβ hαβ).to_subtype, (finite_generators hβ hγ hβγ).to_subtype,
      (finite_generators hα hγ hαγ).to_subtype⟩
    discs_ab := h.finite_discs.1
    discs_bc := h.finite_discs.2.1
    discs_ac := h.finite_discs.2.2
    triangles := h.finite_triangles
    first := fun x x' y v o ψ => selection_spliceFirst hw hz (h.level_first x x' o.1.1) ψ
    second := fun x y y' v o ψ => selection_spliceSecond hw hz (h.level_theta y y' o.1.1) ψ
    third := fun x y v' v o ψ => selection_spliceThird hw hz (h.level v' v o.1.1) ψ
    nonneg_ab := fun x x' o _ => h.nonneg_discs.1 x x' o
    nonneg_bc := fun y y' o _ => h.nonneg_discs.2.1 y y' o
    nonneg_ac := fun v v' o _ => h.nonneg_discs.2.2 v v' o
    nonneg := fun x y v u _ n hn => h.nonneg x y v u n (Or.inl hn)
    even := h.even }

/-- **The map over `F₂[U]`.**  It counts the selected triangles through `θ` by their multiplicity
at `w`, commutes with the differentials and has level at most `t`. -/
theorem exists_levelMap :
    ∃ f : (↥(torus (range ∘ α) ∩ torus (range ∘ β)) →₀ FU) →ₗ[FU]
        (↥(torus (range ∘ α) ∩ torus (range ∘ γ)) →₀ FU),
      (∀ x v (k : ℕ), (f (single x 1) v).coeff (single 0 k) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
            (selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t) x.1 θ.1 v.1 //
          IsTriangleMultiplicity w u.1.1.1 (k : ℤ)} : ZMod 2)) ∧
      HasLevelLE f (fun v => A v.1) t ∧
      minusDifferential (range ∘ α) (range ∘ γ) (fun _ : Fin 1 => w) Jac ∘ₗ f =
        f ∘ₗ minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab := by
  obtain ⟨f, hf, hfd⟩ := MinusTriangle.exists_selectedMap hα hβ hγ hαβ hβγ hαγ
    (fun _ k => ⟨hw.1 k, hw.2.1 k, hw.2.2 k⟩) (h.selectedEnds hw hz hα hβ hγ hαβ hβγ hαγ) h.cycle
  refine ⟨f, fun x v k => (hf x v (single 0 k)).trans (congrArg Nat.cast (Nat.card_congr
    (Equiv.subtypeEquivRight fun u => ⟨fun e => by simpa using e 0, fun e i => by
      obtain rfl := Fin.fin_one_eq_zero i
      simpa using e⟩))), fun x v m hm => ?_, hfd⟩
  rw [MvPolynomial.mem_support_iff, hf] at hm
  obtain ⟨u, hu⟩ : Nonempty {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β)
      (range ∘ γ) K (selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t) x.1 θ.1 v.1 //
      ∀ i, IsTriangleMultiplicity w u.1.1.1 (m i)} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hm (by rw [Nat.card_of_isEmpty, Nat.cast_zero])
  obtain ⟨k, n, hk, hn, he⟩ := u.2
  have hk0 := (existsUnique_isTriangleMultiplicity hw.1 hw.2.1 hw.2.2 u.1.1.1).unique hk (hu 0)
  have := h.nonneg x θ v u n (Or.inr hn)
  show A v.1 - (m 0 : ℤ) ≤ t
  omega

/-- **The map on one class.**  Where the label is kept by the discs of index one and the counts
onto the hook are triangular, it is a chain map with bijective part onto the hook. -/
theorem exists_classMap {L : Type*}
    {lab : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → L} {l : L}
    (hlab : ∀ x y, minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab
      (single x 1) y ≠ 0 → lab y = lab x)
    (e : {x // lab x ∈ ({l} : Set L)} ≃ ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
    {R : {x // lab x ∈ ({l} : Set L)} → {x // lab x ∈ ({l} : Set L)} → Prop}
    (diag : ∀ x, (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β)
        (range ∘ γ) K (selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t) x.1.1 θ.1 (e x).1 //
      IsTriangleMultiplicity w u.1.1.1 ((A (e x).1 - t).toNat : ℤ)} : ZMod 2) = 1)
    (offDiag : ∀ x y, x ≠ y → (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α)
        (range ∘ β) (range ∘ γ) K (selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t)
        x.1.1 θ.1 (e y).1 //
      IsTriangleMultiplicity w u.1.1.1 ((A (e y).1 - t).toNat : ℤ)} : ZMod 2) ≠ 0 → R x y)
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ f : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU]
        (↥(torus (range ∘ α) ∩ torus (range ∘ γ)) →₀ FU),
      HasLevelLE f (fun v => A v.1) t ∧ Function.Bijective (hookPart f (fun v => A v.1) t) ∧
      (∀ x v (k : ℕ), (f (single x 1) v).coeff (single 0 k) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
            (selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t) x.1.1 θ.1 v.1 //
          IsTriangleMultiplicity w u.1.1.1 (k : ℤ)} : ZMod 2)) ∧
      f ∘ₗ classPart lab l (minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab) =
        minusDifferential (range ∘ α) (range ∘ γ) (fun _ : Fin 1 => w) Jac ∘ₗ f := by
  classical
  have : Finite ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) :=
    (finite_generators hα hγ hαγ).to_subtype
  have : Finite {x // lab x ∈ ({l} : Set L)} := Finite.of_equiv _ e.symm
  obtain ⟨f, hf, hlev, hfd⟩ := h.exists_levelMap hw hz hα hβ hγ hαβ hβγ hαγ
  have hι : ∀ x : {x // lab x ∈ ({l} : Set L)},
      (f ∘ₗ lmapDomain FU FU Subtype.val) (single x 1) = f (single x.1 1) := fun x => by
    rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
  refine ⟨f ∘ₗ lmapDomain FU FU Subtype.val, fun x v m hm => hlev x.1 v m (by rwa [hι] at hm),
    ?_, fun x v k => by rw [hι]; exact hf x.1 v k, ?_⟩
  · have entry : ∀ x y : {x // lab x ∈ ({l} : Set L)},
        hookPart (f ∘ₗ lmapDomain FU FU Subtype.val) (fun v => A v.1) t (single x 1) (e y) =
          (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
            (selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t) x.1.1 θ.1 (e y).1 //
          IsTriangleMultiplicity w u.1.1.1 ((A (e y).1 - t).toNat : ℤ)} : ZMod 2) := fun x y => by
      rw [hookPart_single, hι]
      exact hf x.1 (e y) _
    refine HS.bijective_of_acyclic e _ (fun x => (entry x x).trans (diag x)) fun x hx =>
      acyclic x (Relation.TransGen.mono (fun p q hpq => offDiag p q hpq.1 ?_) _ _ hx)
    rw [← entry]
    exact hpq.2
  · rw [LinearMap.comp_assoc, lmapDomain_comp_classPart hlab, ← LinearMap.comp_assoc, ← hfd,
      LinearMap.comp_assoc]

end HasCounts

end LevelTriangles

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

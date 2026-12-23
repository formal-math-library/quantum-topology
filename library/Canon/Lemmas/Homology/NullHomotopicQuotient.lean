import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Homology of the quotient by an injective null-homotopic chain map

Let `d` be a square-zero endomorphism of a module `C`, let `U` be an injective endomorphism
commuting with `d`, and let `H` be a null-homotopy of `U`, that is `d ∘ H + H ∘ d = U`.
If `π : C → C'` is a surjective chain map with kernel the range of `U`, then the homology
of `C'` is the direct sum of two copies of the homology of `C`: the classes `[a]`, `[b]`
are sent to `[π a + π (H b)]`.  No long exact sequence and no field is needed.

The statement is made for *subquotient homology*: cycles lying in a submodule `A` modulo
boundaries of elements of a submodule `B`.  For a graded module, `A` and `B` are two
homogeneous pieces, and the result is the degree-wise splitting.

## Main definitions and results

* `SubquotientHomology.homologyIn d A B`: cycles of `d` in `A` modulo `d B`.
* `SubquotientHomology.splitMap`: the map `([a], [b]) ↦ [π a + π (H b)]`.
* `SubquotientHomology.splitMap_bijective`, `SubquotientHomology.splitEquiv`: it is a linear
  equivalence.
-/

namespace SubquotientHomology

variable {k : Type*} [Ring k] {C C' : Type*} [AddCommGroup C] [Module k C]
  [AddCommGroup C'] [Module k C']

/-- The cycles of the endomorphism `d` that lie in the submodule `A`. -/
def cyclesIn (d : C →ₗ[k] C) (A : Submodule k C) : Submodule k C :=
  LinearMap.ker d ⊓ A

/-- Inside the cycles of `d` lying in `A`: the boundaries `d b` of the elements `b` of `B`. -/
def boundariesIn (d : C →ₗ[k] C) (A B : Submodule k C) : Submodule k (cyclesIn d A) :=
  (B.map d).comap (cyclesIn d A).subtype

/-- The cycles of `d` lying in `A`, modulo the boundaries of the elements of `B`. -/
abbrev homologyIn (d : C →ₗ[k] C) (A B : Submodule k C) : Type _ :=
  cyclesIn d A ⧸ boundariesIn d A B

/-- Membership in `cyclesIn`. -/
theorem mem_cyclesIn {d : C →ₗ[k] C} {A : Submodule k C} {c : C} :
    c ∈ cyclesIn d A ↔ d c = 0 ∧ c ∈ A := by
  simp [cyclesIn]

/-- Membership in `boundariesIn`. -/
theorem mem_boundariesIn {d : C →ₗ[k] C} {A B : Submodule k C} {c : cyclesIn d A} :
    c ∈ boundariesIn d A B ↔ ∃ b ∈ B, d b = c := by
  simp [boundariesIn]

/-- A linear map `φ` that sends cycles of `d` in `A` to cycles of `d'` in `A'`, and
boundaries of elements of `B` to boundaries of elements of `B'`, induces a map on
subquotient homology. -/
def mapIn (d : C →ₗ[k] C) (d' : C' →ₗ[k] C') (A B : Submodule k C) (A' B' : Submodule k C')
    (φ : C →ₗ[k] C') (hA : ∀ c ∈ cyclesIn d A, φ c ∈ cyclesIn d' A')
    (hB : ∀ c ∈ cyclesIn d A, ∀ b ∈ B, d b = c → ∃ b' ∈ B', d' b' = φ c) :
    homologyIn d A B →ₗ[k] homologyIn d' A' B' :=
  Submodule.mapQ _ _ ((φ.domRestrict (cyclesIn d A)).codRestrict (cyclesIn d' A')
      fun c => hA c c.2) (by
    intro c hc
    obtain ⟨b, hb, hbc⟩ := mem_boundariesIn.1 hc
    obtain ⟨b', hb', hbc'⟩ := hB c c.2 b hb hbc
    exact mem_boundariesIn.2 ⟨b', hb', hbc'⟩)

/-- `mapIn` sends the class of a cycle `c` to the class of `φ c`. -/
theorem mapIn_mk (d : C →ₗ[k] C) (d' : C' →ₗ[k] C') (A B : Submodule k C)
    (A' B' : Submodule k C') (φ : C →ₗ[k] C') (hA : ∀ c ∈ cyclesIn d A, φ c ∈ cyclesIn d' A')
    (hB : ∀ c ∈ cyclesIn d A, ∀ b ∈ B, d b = c → ∃ b' ∈ B', d' b' = φ c)
    (c : cyclesIn d A) :
    mapIn d d' A B A' B' φ hA hB (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨φ c, hA c c.2⟩ := rfl

section Split

variable (d : C →ₗ[k] C) (d' : C' →ₗ[k] C') (U H : C →ₗ[k] C) (π : C →ₗ[k] C')
  (A₀ B₀ A₁ B₁ : Submodule k C) (A' B' : Submodule k C')

/-- The hypotheses under which the homology of the quotient by `U` splits: `U` is an
injective chain map with null-homotopy `H`, `π` is a chain map with kernel the range of `U`,
and the submodules (homogeneous pieces, in the application) are matched by `d`, `H`, `π`
and `U` as the degrees dictate. -/
structure SplitData : Prop where
  /-- `d` squares to zero. -/
  d_comp_d : d ∘ₗ d = 0
  /-- `U` is injective. -/
  injective_U : Function.Injective U
  /-- `U` commutes with `d`. -/
  U_comp_d : U ∘ₗ d = d ∘ₗ U
  /-- `H` is a null-homotopy of `U`. -/
  homotopy : d ∘ₗ H + H ∘ₗ d = U
  /-- `π` is a chain map. -/
  π_comp_d : π ∘ₗ d = d' ∘ₗ π
  /-- The kernel of `π` is the range of `U`. -/
  ker_π : LinearMap.ker π = LinearMap.range U
  /-- `d` sends `B₀` into `A₀`. -/
  d_B₀ : ∀ b ∈ B₀, d b ∈ A₀
  /-- `H` sends `A₁` into `A₀`. -/
  H_A₁ : ∀ a ∈ A₁, H a ∈ A₀
  /-- `H` sends `B₁` into `B₀`. -/
  H_B₁ : ∀ b ∈ B₁, H b ∈ B₀
  /-- `π` sends `A₀` onto `A'`. -/
  π_A₀ : A₀.map π = A'
  /-- `π` sends `B₀` onto `B'`. -/
  π_B₀ : B₀.map π = B'
  /-- An element whose image under `U` lies in `A₀` lies in `B₁`. -/
  U_mem_A₀ : ∀ f, U f ∈ A₀ → f ∈ B₁
  /-- An element whose image under `U` is the boundary of an element of `A₀` lies in `A₁`. -/
  U_eq_d : ∀ b, ∀ a ∈ A₀, U b = d a → b ∈ A₁

variable {d d' U H π A₀ B₀ A₁ B₁ A' B'}

namespace SplitData

variable (h : SplitData d d' U H π A₀ B₀ A₁ B₁ A' B')
include h

theorem d_d (c : C) : d (d c) = 0 := LinearMap.congr_fun h.d_comp_d c

theorem U_d (c : C) : U (d c) = d (U c) := LinearMap.congr_fun h.U_comp_d c

theorem dH_add_Hd (c : C) : d (H c) + H (d c) = U c := LinearMap.congr_fun h.homotopy c

theorem π_d (c : C) : π (d c) = d' (π c) := LinearMap.congr_fun h.π_comp_d c

theorem π_U (c : C) : π (U c) = 0 := by
  have : U c ∈ LinearMap.ker π := h.ker_π ▸ LinearMap.mem_range_self U c
  simpa using this

theorem exists_U_eq {c : C} (hc : π c = 0) : ∃ f, U f = c := by
  have : c ∈ LinearMap.range U := h.ker_π ▸ (LinearMap.mem_ker.2 hc)
  simpa using this

/-- On a cycle `b`, the homotopy gives `d (H b) = U b`. -/
theorem d_H_of_cycle {b : C} (hb : d b = 0) : d (H b) = U b := by
  have := h.dH_add_Hd b
  rwa [hb, map_zero, add_zero] at this

end SplitData

/-- The first component of the splitting: a cycle `a` in `A₀` goes to `π a`. -/
def splitFst (h : SplitData d d' U H π A₀ B₀ A₁ B₁ A' B') :
    homologyIn d A₀ B₀ →ₗ[k] homologyIn d' A' B' :=
  mapIn d d' A₀ B₀ A' B' π
    (fun c hc => by
      obtain ⟨hc0, hcA⟩ := mem_cyclesIn.1 hc
      refine mem_cyclesIn.2 ⟨by rw [← h.π_d, hc0, map_zero], ?_⟩
      rw [← h.π_A₀]
      exact Submodule.mem_map_of_mem hcA)
    (fun c _ b hb hbc => ⟨π b, by rw [← h.π_B₀]; exact Submodule.mem_map_of_mem hb, by
      rw [← h.π_d, hbc]⟩)

/-- The second component of the splitting: a cycle `b` in `A₁` goes to `π (H b)`. -/
def splitSnd (h : SplitData d d' U H π A₀ B₀ A₁ B₁ A' B') :
    homologyIn d A₁ B₁ →ₗ[k] homologyIn d' A' B' :=
  mapIn d d' A₁ B₁ A' B' (π ∘ₗ H)
    (fun c hc => by
      obtain ⟨hc0, hcA⟩ := mem_cyclesIn.1 hc
      refine mem_cyclesIn.2 ⟨?_, ?_⟩
      · rw [LinearMap.comp_apply, ← h.π_d, h.d_H_of_cycle hc0, h.π_U]
      · rw [← h.π_A₀]
        exact Submodule.mem_map_of_mem (h.H_A₁ c hcA))
    (fun c _ b hb hbc => ⟨-π (H b), by
      rw [← h.π_B₀]
      exact neg_mem (Submodule.mem_map_of_mem (h.H_B₁ b hb)), by
      have h1 := h.dH_add_Hd b
      rw [hbc] at h1
      have h2 : H c = U b - d (H b) := by rw [← h1]; abel
      rw [LinearMap.comp_apply, h2, map_sub, h.π_U, zero_sub, map_neg, h.π_d]⟩)

/-- The map `([a], [b]) ↦ [π a + π (H b)]` from two copies of the homology of `d` to the
homology of `d'`. -/
def splitMap (h : SplitData d d' U H π A₀ B₀ A₁ B₁ A' B') :
    (homologyIn d A₀ B₀ × homologyIn d A₁ B₁) →ₗ[k] homologyIn d' A' B' :=
  (splitFst h).coprod (splitSnd h)

/-- The splitting map is injective. -/
theorem splitMap_injective (h : SplitData d d' U H π A₀ B₀ A₁ B₁ A' B') :
    Function.Injective (splitMap h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨qa, qb⟩ hq
  induction qa using Submodule.Quotient.induction_on with
  | H a =>
  induction qb using Submodule.Quotient.induction_on with
  | H b =>
  obtain ⟨ha0, haA⟩ := mem_cyclesIn.1 a.2
  obtain ⟨hb0, hbA⟩ := mem_cyclesIn.1 b.2
  have hq' : (Submodule.Quotient.mk
      (⟨π a, _⟩ + ⟨π (H b), _⟩ : cyclesIn d' A') : homologyIn d' A' B') = 0 := hq
  rw [Submodule.Quotient.mk_eq_zero] at hq'
  obtain ⟨e', he', hde'⟩ := mem_boundariesIn.1 hq'
  rw [← h.π_B₀] at he'
  obtain ⟨e, he, rfl⟩ := he'
  have hde : d' (π e) = π a + π (H b) := hde'
  have hker : π ((a : C) + H b - d e) = 0 := by
    rw [map_sub, map_add, h.π_d, hde, sub_self]
  obtain ⟨f, hf⟩ := h.exists_U_eq hker
  have hfB : f ∈ B₁ := h.U_mem_A₀ f (by
    rw [hf]
    exact sub_mem (add_mem haA (h.H_A₁ b hbA)) (h.d_B₀ e he))
  have hbf : (b : C) = d f := by
    apply h.injective_U
    rw [h.U_d, hf, map_sub, map_add, ha0, h.d_d, h.d_H_of_cycle hb0, zero_add, sub_zero]
  have haf : (a : C) = d (H f + e) := by
    have h1 := h.dH_add_Hd f
    rw [← hbf] at h1
    have h2 : (a : C) = U f - H b + d e := by rw [hf]; abel
    rw [h2, ← h1, map_add]
    abel
  have hqa : (Submodule.Quotient.mk a : homologyIn d A₀ B₀) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact mem_boundariesIn.2 ⟨H f + e, add_mem (h.H_B₁ f hfB) he, haf.symm⟩
  have hqb : (Submodule.Quotient.mk b : homologyIn d A₁ B₁) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact mem_boundariesIn.2 ⟨f, hfB, hbf.symm⟩
  rw [hqa, hqb]
  rfl

/-- The splitting map is surjective. -/
theorem splitMap_surjective (h : SplitData d d' U H π A₀ B₀ A₁ B₁ A' B') :
    Function.Surjective (splitMap h) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H c' =>
  obtain ⟨hc'0, hc'A⟩ := mem_cyclesIn.1 c'.2
  have hc'A' : (c' : C') ∈ A₀.map π := by rw [h.π_A₀]; exact hc'A
  obtain ⟨c, hcA, hc⟩ := hc'A'
  have hker : π (d c) = 0 := by rw [h.π_d, hc, hc'0]
  obtain ⟨b, hb⟩ := h.exists_U_eq hker
  have hbA : b ∈ A₁ := h.U_eq_d b c hcA hb
  have hb0 : d b = 0 := by
    apply h.injective_U
    rw [h.U_d, hb, h.d_d, map_zero]
  have ha0 : d (c - H b) = 0 := by
    rw [map_sub, h.d_H_of_cycle hb0, hb, sub_self]
  have haA : c - H b ∈ A₀ := sub_mem hcA (h.H_A₁ b hbA)
  refine ⟨(Submodule.Quotient.mk ⟨c - H b, mem_cyclesIn.2 ⟨ha0, haA⟩⟩,
    Submodule.Quotient.mk ⟨b, mem_cyclesIn.2 ⟨hb0, hbA⟩⟩), ?_⟩
  change (Submodule.Quotient.mk
      (⟨π (c - H b), _⟩ + ⟨π (H b), _⟩ : cyclesIn d' A') : homologyIn d' A' B') = _
  congr 1
  apply Subtype.ext
  change π (c - H b) + π (H b) = c'
  rw [map_sub, sub_add_cancel, hc]

/-- The splitting map is bijective. -/
theorem splitMap_bijective (h : SplitData d d' U H π A₀ B₀ A₁ B₁ A' B') :
    Function.Bijective (splitMap h) :=
  ⟨splitMap_injective h, splitMap_surjective h⟩

/-- **Splitting.** If `U` is an injective chain map with a null-homotopy `H` and `π` is a
surjective chain map with kernel the range of `U`, then the homology of the target of `π`
is the direct sum of two copies of the homology of the source, via
`([a], [b]) ↦ [π a + π (H b)]`. -/
noncomputable def splitEquiv (h : SplitData d d' U H π A₀ B₀ A₁ B₁ A' B') :
    (homologyIn d A₀ B₀ × homologyIn d A₁ B₁) ≃ₗ[k] homologyIn d' A' B' :=
  LinearEquiv.ofBijective (splitMap h) (splitMap_bijective h)

end Split

end SubquotientHomology

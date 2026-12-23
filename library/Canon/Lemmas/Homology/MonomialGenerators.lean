import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Canon.Lemmas.Homology.NullHomotopicQuotient

/-!
# Free modules on monomial generators: setting null-homotopic variables to zero

Let `σ` be a type of generators and `ι` a type of variables.  The free `k`-module on the
pairs `(x, m)`, with `x : σ` and `m : ι → ℕ` an exponent vector, is the free module over the
polynomial ring on `σ`, the pair `(x, m)` standing for the monomial multiple `U^m x`.

* `MonomialGenerators.mulVar j` is multiplication by the variable `U_j`;
* `MonomialGenerators.killVar j` puts `U_j = 0` (it forgets the generators with `m j ≠ 0`);
* `MonomialGenerators.piece deg Z g` is the span of the generators of degree `g` whose
  exponents vanish on the finite set `Z` of variables.

For a family `d Z` of square-zero endomorphisms indexed by finite sets of variables,
compatible with the maps `killVar j`, and such that multiplication by every variable outside
`Z` is null-homotopic for `d Z`, the homology of `d (Z ∪ T)` in one degree is a product of
shifted copies of the homology of `d Z`, one for each subset of `T`
(`MonomialGenerators.nonempty_linearEquiv_pi_subsets`).
-/

namespace MonomialGenerators

open SubquotientHomology

variable {k : Type*} [Ring k] {σ ι : Type*} [DecidableEq ι] {Γ : Type*} [AddCommGroup Γ]

section Defs

variable (k σ)

/-- Multiplication by the variable `U_j`: the generator `(x, m)` goes to `(x, m + e_j)`. -/
noncomputable def mulVar (j : ι) : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k) :=
  Finsupp.lmapDomain k k fun p => (p.1, p.2 + Pi.single j 1)

/-- Putting `U_j = 0`: the generators `(x, m)` with `m j ≠ 0` go to zero, the others are
kept. -/
noncomputable def killVar (j : ι) : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k) :=
  (Finsupp.supported k k {p : σ × (ι → ℕ) | p.2 j = 0}).subtype ∘ₗ
    Finsupp.restrictDom k k {p : σ × (ι → ℕ) | p.2 j = 0}

variable {σ}

/-- The span of the generators `(x, m)` of degree `g` whose exponents vanish on `Z`. -/
def piece (deg : σ × (ι → ℕ) → Γ) (Z : Finset ι) (g : Γ) : Submodule k ((σ × (ι → ℕ)) →₀ k) :=
  Finsupp.supported k k {p : σ × (ι → ℕ) | (∀ i ∈ Z, p.2 i = 0) ∧ deg p = g}

end Defs

section Basic

variable (j : ι)

/-- Adding the unit exponent `e_j` is injective on generators. -/
theorem injective_addSingle :
    Function.Injective fun p : σ × (ι → ℕ) => (p.1, p.2 + Pi.single j 1) := by
  rintro ⟨x, m⟩ ⟨y, m'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [add_left_inj] at h2
  rw [h2]

/-- Value of `U_j c` at a shifted generator. -/
theorem mulVar_apply_add (c : (σ × (ι → ℕ)) →₀ k) (p : σ × (ι → ℕ)) :
    mulVar k σ j c (p.1, p.2 + Pi.single j 1) = c p :=
  Finsupp.mapDomain_apply (injective_addSingle j) c p

/-- `U_j c` vanishes at the generators whose `j`-th exponent is zero. -/
theorem mulVar_apply_of_eq_zero (c : (σ × (ι → ℕ)) →₀ k) (p : σ × (ι → ℕ)) (hp : p.2 j = 0) :
    mulVar k σ j c p = 0 := by
  classical
  by_contra h
  have h1 : p ∈ (Finsupp.mapDomain (fun p : σ × (ι → ℕ) => (p.1, p.2 + Pi.single j 1)) c).support :=
    Finsupp.mem_support_iff.2 h
  rw [Finsupp.mapDomain_support_of_injective (injective_addSingle j)] at h1
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h1
  simp at hp

/-- The value of `U_j` on a generator. -/
theorem mulVar_single (p : σ × (ι → ℕ)) (c : k) :
    mulVar k σ j (Finsupp.single p c) = Finsupp.single (p.1, p.2 + Pi.single j 1) c := by
  rw [mulVar, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Multiplication by a variable is injective. -/
theorem mulVar_injective : Function.Injective (mulVar k σ j) :=
  Finsupp.mapDomain_injective (injective_addSingle j)

omit [DecidableEq ι] in
/-- Value of `killVar j c` at a generator. -/
theorem killVar_apply (c : (σ × (ι → ℕ)) →₀ k) (p : σ × (ι → ℕ)) :
    killVar k σ j c p = if p.2 j = 0 then c p else 0 := by
  simp [killVar, Finsupp.filter_apply]

omit [DecidableEq ι] in
/-- The value of `killVar j` on a generator. -/
theorem killVar_single (p : σ × (ι → ℕ)) (c : k) :
    killVar k σ j (Finsupp.single p c) = if p.2 j = 0 then Finsupp.single p c else 0 := by
  classical
  ext q
  rw [killVar_apply]
  by_cases hq : q = p
  · subst hq
    split_ifs <;> simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hq)]
    split_ifs <;> simp [Ne.symm hq]

omit [DecidableEq ι] in
/-- `killVar j` fixes the elements supported on generators with `j`-th exponent zero. -/
theorem killVar_eq_self (c : (σ × (ι → ℕ)) →₀ k) (hc : ∀ p, c p ≠ 0 → p.2 j = 0) :
    killVar k σ j c = c := by
  ext p
  rw [killVar_apply]
  split_ifs with hp
  · rfl
  · by_contra h
    exact hp (hc p (Ne.symm h))

/-- The kernel of `killVar j` is the range of `mulVar j`. -/
theorem ker_killVar : LinearMap.ker (killVar k σ j) = LinearMap.range (mulVar k σ j) := by
  classical
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hc
    have hc' : ∀ p : σ × (ι → ℕ), p.2 j = 0 → c p = 0 := by
      intro p hp
      have := DFunLike.congr_fun hc p
      rwa [killVar_apply, if_pos hp] at this
    refine ⟨Finsupp.comapDomain _ c (injective_addSingle j).injOn, ?_⟩
    refine Finsupp.mapDomain_comapDomain _ (injective_addSingle j) c ?_
    intro p hp
    have hpj : p.2 j ≠ 0 := fun h0 => (Finsupp.mem_support_iff.1 hp) (hc' p h0)
    refine ⟨(p.1, p.2 - Pi.single j 1), ?_⟩
    ext i
    · rfl
    · by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hij]
  · rintro ⟨b, rfl⟩
    ext p
    rw [killVar_apply]
    split_ifs with hp
    · exact mulVar_apply_of_eq_zero j b p hp
    · rfl

end Basic

section Piece

variable {deg : σ × (ι → ℕ) → Γ} {Z : Finset ι} {g : Γ}

omit [DecidableEq ι] [AddCommGroup Γ] in
/-- Membership in a piece: the element vanishes at every generator that is not of degree `g`
with exponents vanishing on `Z`. -/
theorem mem_piece {c : (σ × (ι → ℕ)) →₀ k} :
    c ∈ piece k deg Z g ↔ ∀ p, c p ≠ 0 → (∀ i ∈ Z, p.2 i = 0) ∧ deg p = g := by
  rw [piece, Finsupp.mem_supported']
  constructor
  · intro h p hp
    by_contra hn
    exact hp (h p hn)
  · intro h p hp
    by_contra hn
    exact hp (h p hn)

omit [DecidableEq ι] [AddCommGroup Γ] in
/-- Pieces of equal degrees are equal. -/
theorem piece_congr {g g' : Γ} (h : g = g') : piece k deg Z g = piece k deg Z g' := by
  rw [h]

/-- If `U_j f` lies in the piece of degree `g` then `f` lies in the piece of degree `g - w`,
where `w` is the degree of the variable `U_j`. -/
theorem mem_piece_of_mulVar_mem {j : ι} {w : Γ}
    (hw : ∀ p : σ × (ι → ℕ), deg (p.1, p.2 + Pi.single j 1) = deg p + w)
    {f : (σ × (ι → ℕ)) →₀ k} (hf : mulVar k σ j f ∈ piece k deg Z g) :
    f ∈ piece k deg Z (g - w) := by
  rw [mem_piece] at hf ⊢
  intro p hp
  obtain ⟨h1, h2⟩ := hf (p.1, p.2 + Pi.single j 1) (by rwa [mulVar_apply_add])
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h1 i hi
    simp only [Pi.add_apply] at this
    omega
  · rw [hw] at h2
    rw [← h2, add_sub_cancel_right]

omit [AddCommGroup Γ] in
/-- `killVar j` maps the piece for `Z` onto the piece for `insert j Z`. -/
theorem map_killVar_piece (j : ι) :
    (piece k deg Z g).map (killVar k σ j) = piece k deg (insert j Z) g := by
  apply le_antisymm
  · rintro _ ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, mem_piece] at hc
    rw [mem_piece]
    intro p hp
    rw [killVar_apply] at hp
    split_ifs at hp with hpj
    · obtain ⟨h1, h2⟩ := hc p hp
      refine ⟨fun i hi => ?_, h2⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hpj
      · exact h1 i hi
    · exact absurd rfl hp
  · intro c hc
    rw [mem_piece] at hc
    refine ⟨c, ?_, killVar_eq_self j c fun p hp => (hc p hp).1 j (Finset.mem_insert_self j Z)⟩
    rw [SetLike.mem_coe, mem_piece]
    intro p hp
    exact ⟨fun i hi => (hc p hp).1 i (Finset.mem_insert_of_mem hi), (hc p hp).2⟩

end Piece

section Split

variable {deg : σ × (ι → ℕ) → Γ} {Z : Finset ι}

/-- **One variable.** Let `d`, `d'` be endomorphisms of the free module on the generators
`(x, m)`, with `d` of square zero, homogeneous of degree `δ`, commuting with multiplication by
`U_j`, and `killVar j ∘ d = d' ∘ killVar j`.  If `H` is a null-homotopy of multiplication by
`U_j`, homogeneous of degree `w - δ` (`w` the degree of `U_j`), then the hypotheses of the
splitting `SubquotientHomology.splitEquiv` hold for the pieces of degree `g`. -/
theorem splitData_mulVar_killVar {j : ι} {w δ : Γ}
    {d d' H : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k)}
    (hw : ∀ p : σ × (ι → ℕ), deg (p.1, p.2 + Pi.single j 1) = deg p + w)
    (hdd : d ∘ₗ d = 0) (hUd : mulVar k σ j ∘ₗ d = d ∘ₗ mulVar k σ j)
    (hH : d ∘ₗ H + H ∘ₗ d = mulVar k σ j) (hπd : killVar k σ j ∘ₗ d = d' ∘ₗ killVar k σ j)
    (hd : ∀ g, ∀ c ∈ piece k deg Z g, d c ∈ piece k deg Z (g + δ))
    (hHdeg : ∀ g, ∀ c ∈ piece k deg Z g, H c ∈ piece k deg Z (g + (w - δ))) (g : Γ) :
    SplitData d d' (mulVar k σ j) H (killVar k σ j)
      (piece k deg Z g) (piece k deg Z (g - δ))
      (piece k deg Z (g - (w - δ))) (piece k deg Z (g - (w - δ) - δ))
      (piece k deg (insert j Z) g) (piece k deg (insert j Z) (g - δ)) where
  d_comp_d := hdd
  injective_U := mulVar_injective j
  U_comp_d := hUd
  homotopy := hH
  π_comp_d := hπd
  ker_π := ker_killVar j
  d_B₀ b hb := by
    have := hd _ b hb
    rwa [sub_add_cancel] at this
  H_A₁ a ha := by
    have := hHdeg _ a ha
    rwa [sub_add_cancel] at this
  H_B₁ b hb := by
    have := hHdeg _ b hb
    rwa [piece_congr (show g - (w - δ) - δ + (w - δ) = g - δ by abel)] at this
  π_A₀ := map_killVar_piece j
  π_B₀ := map_killVar_piece j
  U_mem_A₀ f hf := by
    have := mem_piece_of_mulVar_mem hw hf
    rwa [piece_congr (show g - w = g - (w - δ) - δ by abel)] at this
  U_eq_d b a ha hb := by
    have h1 := hd _ a ha
    rw [← hb] at h1
    have := mem_piece_of_mulVar_mem hw h1
    rwa [piece_congr (show g + δ - w = g - (w - δ) by abel)] at this

end Split

section Iterate

/-- The two copies of the subsets of `T` that make up the subsets of `insert j T`: a subset of
`T` itself, or a subset of `T` with `j` added. -/
def subsetsInsertEquiv (j : ι) (T : Finset ι) (hj : j ∉ T) :
    {S : Finset ι // S ⊆ T} ⊕ {S : Finset ι // S ⊆ T} ≃ {S : Finset ι // S ⊆ insert j T} where
  toFun := Sum.elim (fun S => ⟨S.1, S.2.trans (Finset.subset_insert j T)⟩)
    (fun S => ⟨insert j S.1, Finset.insert_subset_insert j S.2⟩)
  invFun S := if h : j ∈ S.1 then Sum.inr ⟨S.1.erase j, Finset.subset_insert_iff.1 S.2⟩
    else Sum.inl ⟨S.1, (Finset.subset_insert_iff_of_notMem h).1 S.2⟩
  left_inv := by
    rintro (S | S)
    · have h : j ∉ S.1 := fun h => hj (S.2 h)
      simp [h]
    · have h : j ∉ S.1 := fun h => hj (S.2 h)
      simp [h]
  right_inv := by
    intro S
    by_cases h : j ∈ S.1
    · simp [h, Finset.insert_erase h]
    · simp [h]

/-- A product over the subsets of `insert j T` is the product of the part over the subsets of
`T` and the part over the subsets of `T` with `j` added. -/
noncomputable def piSubsetsInsertEquiv (k : Type*) [Semiring k] (F : Finset ι → Type*)
    [∀ S, AddCommMonoid (F S)] [∀ S, Module k (F S)] (j : ι) (T : Finset ι) (hj : j ∉ T) :
    ((((S : {S : Finset ι // S ⊆ T}) → F S.1) ×
      ((S : {S : Finset ι // S ⊆ T}) → F (insert j S.1))) ≃ₗ[k]
      ((S : {S : Finset ι // S ⊆ insert j T}) → F S.1)) :=
  (LinearEquiv.sumPiEquivProdPi k _ _
      (fun x => F (subsetsInsertEquiv j T hj x).1)).symm.trans
    (LinearEquiv.piCongrLeft k (fun S : {S : Finset ι // S ⊆ insert j T} => F S.1)
      (subsetsInsertEquiv j T hj))

/-- A product indexed by the subsets of a finite set `W` can be indexed by the finite subsets of a
type in bijection with `W`. -/
theorem nonempty_pi_subsets_equiv_pi_finset (k : Type*) [Semiring k] {F : Type*}
    (W : Finset ι) (e : {i // i ∈ W} ≃ F) (X : Finset ι → Type*) (Y : Finset F → Type*)
    [∀ T, AddCommMonoid (X T)] [∀ T, Module k (X T)] [∀ T, AddCommMonoid (Y T)]
    [∀ T, Module k (Y T)]
    (h : ∀ T : Finset {i // i ∈ W},
      Nonempty (X (T.map (Function.Embedding.subtype _)) ≃ₗ[k] Y (T.map e.toEmbedding))) :
    Nonempty (((T : {T : Finset ι // T ⊆ W}) → X T.1) ≃ₗ[k] ((S : Finset F) → Y S)) := by
  let Φ : Finset {i // i ∈ W} ≃ {T : Finset ι // T ⊆ W} :=
    { toFun := fun T => ⟨T.map (Function.Embedding.subtype _), fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
        exact y.2⟩
      invFun := fun T => T.1.subtype (· ∈ W)
      left_inv := fun T => by
        ext x
        simp
      right_inv := fun T => Subtype.ext (Finset.subtype_map_of_mem fun x hx => T.2 hx) }
  exact ⟨(LinearEquiv.piCongrLeft k (fun T : {T : Finset ι // T ⊆ W} => X T.1) Φ).symm.trans
    ((LinearEquiv.piCongrRight fun T => (h T).some).trans
      (LinearEquiv.piCongrLeft k Y (Equiv.finsetCongr e)))⟩

variable {deg : σ × (ι → ℕ) → Γ}

/-- The homology of `d` in degree `g` on the generators whose exponents vanish on `Z`: cycles
in the piece of degree `g` modulo boundaries of elements of the piece of degree `g - δ`. -/
abbrev pieceHomology (d : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k))
    (deg : σ × (ι → ℕ) → Γ) (δ : Γ) (Z : Finset ι) (g : Γ) : Type _ :=
  homologyIn d (piece k deg Z g) (piece k deg Z (g - δ))

omit [DecidableEq ι] in
/-- Equal degrees have linearly equivalent homology. -/
theorem nonempty_pieceHomology_congr
    (d : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k)) (δ : Γ) (Z : Finset ι) {g g' : Γ}
    (h : g = g') :
    Nonempty (pieceHomology d deg δ Z g ≃ₗ[k] pieceHomology d deg δ Z g') := by
  subst h
  exact ⟨LinearEquiv.refl _ _⟩

/-- **Several variables.** Let `d Z` be endomorphisms of the free module on the generators
`(x, m)`, indexed by the finite sets `Z` of variables, and let `Z₀` be such a set.  Suppose
that for every `Z ⊇ Z₀` and every variable `j ∉ Z`: `d Z` has square zero, is homogeneous of
degree `δ`, commutes with multiplication by `U_j`, satisfies
`killVar j ∘ d Z = d (insert j Z) ∘ killVar j`, and multiplication by `U_j` has a null-homotopy
for `d Z` that is homogeneous of degree `w j - δ`, where `w j` is the degree of `U_j`.
Then for `T` disjoint from `Z₀` the homology of `d (Z₀ ∪ T)` in degree `g` is the product,
over the subsets `S` of `T`, of the homology of `d Z₀` in degree `g - ∑ j ∈ S, (w j - δ)`. -/
theorem nonempty_linearEquiv_pi_subsets
    (d : Finset ι → ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k)) (w : ι → Γ) (δ : Γ)
    (hw : ∀ j (p : σ × (ι → ℕ)), deg (p.1, p.2 + Pi.single j 1) = deg p + w j)
    (Z₀ : Finset ι)
    (hstep : ∀ Z : Finset ι, Z₀ ⊆ Z → ∀ j, j ∉ Z →
      d Z ∘ₗ d Z = 0 ∧ mulVar k σ j ∘ₗ d Z = d Z ∘ₗ mulVar k σ j ∧
      killVar k σ j ∘ₗ d Z = d (insert j Z) ∘ₗ killVar k σ j ∧
      (∀ g, ∀ c ∈ piece k deg Z g, d Z c ∈ piece k deg Z (g + δ)) ∧
      ∃ H : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k),
        d Z ∘ₗ H + H ∘ₗ d Z = mulVar k σ j ∧
        ∀ g, ∀ c ∈ piece k deg Z g, H c ∈ piece k deg Z (g + (w j - δ)))
    (T : Finset ι) (hT : Disjoint Z₀ T) (g : Γ) :
    Nonempty (pieceHomology (d (Z₀ ∪ T)) deg δ (Z₀ ∪ T) g ≃ₗ[k]
      ((S : {S : Finset ι // S ⊆ T}) →
        pieceHomology (d Z₀) deg δ Z₀ (g - ∑ j ∈ S.1, (w j - δ)))) := by
  induction T using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.union_empty]
    have : Unique {S : Finset ι // S ⊆ ∅} :=
      ⟨⟨⟨∅, subset_rfl⟩⟩, fun S => Subtype.ext (Finset.subset_empty.1 S.2)⟩
    obtain ⟨e⟩ := nonempty_pieceHomology_congr (deg := deg) (d Z₀) δ Z₀
      (show g = g - ∑ j ∈ (default : {S : Finset ι // S ⊆ ∅}).1, (w j - δ) by
        rw [Finset.subset_empty.1 (default : {S : Finset ι // S ⊆ ∅}).2, Finset.sum_empty,
          sub_zero])
    exact ⟨e.trans (LinearEquiv.piUnique k
      (fun S : {S : Finset ι // S ⊆ ∅} =>
        pieceHomology (d Z₀) deg δ Z₀ (g - ∑ j ∈ S.1, (w j - δ)))).symm⟩
  | insert j T hjT ih =>
    rw [Finset.disjoint_insert_right] at hT
    obtain ⟨hjZ₀, hT⟩ := hT
    have hjZ : j ∉ Z₀ ∪ T := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hjZ₀ h
      · exact hjT h
    obtain ⟨hdd, hUd, hπd, hd, H, hH, hHdeg⟩ := hstep (Z₀ ∪ T) Finset.subset_union_left j hjZ
    have hsplit := splitData_mulVar_killVar (hw j) hdd hUd hH hπd hd hHdeg g
    obtain ⟨e₁⟩ := ih hT g
    obtain ⟨e₂⟩ := ih hT (g - (w j - δ))
    have hfib : ∀ S : {S : Finset ι // S ⊆ T},
        Nonempty (pieceHomology (d Z₀) deg δ Z₀ (g - (w j - δ) - ∑ i ∈ S.1, (w i - δ)) ≃ₗ[k]
          pieceHomology (d Z₀) deg δ Z₀ (g - ∑ i ∈ insert j S.1, (w i - δ))) := by
      intro S
      apply nonempty_pieceHomology_congr
      rw [Finset.sum_insert (fun h => hjT (S.2 h))]
      abel
    rw [Finset.union_insert]
    exact ⟨(splitEquiv hsplit).symm.trans ((LinearEquiv.prodCongr e₁
      (e₂.trans (LinearEquiv.piCongrRight fun S => (hfib S).some))).trans
      (piSubsetsInsertEquiv k
        (fun S => pieceHomology (d Z₀) deg δ Z₀ (g - ∑ i ∈ S, (w i - δ))) j T hjT))⟩

end Iterate

end MonomialGenerators

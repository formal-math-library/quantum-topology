/-
A quasi-isomorphism of free modules on monomial generators is bijective on the homology of every
degree.
-/
import Canon.Lemmas.Homology.QuasiIso
import Canon.Lemmas.Homology.MonomialQuasiIso

/-!
# Quasi-isomorphisms piece by piece

A linear map between two modules with endomorphisms that commutes with them up to a unit and is
bijective on subquotient homology induces a linear equivalence
(`SubquotientHomology.nonempty_homologyIn_linearEquiv`).  For the free modules on the generators
`(x, m)`, graded by the degrees of the generators, a linear map that preserves the degree,
commutes up to a unit with two homogeneous endomorphisms and is a quasi-isomorphism between the
parts in which the variables of two sets do not occur is bijective on the homology of every degree
(`MonomialGenerators.nonempty_pieceHomology_linearEquiv_of_quasiIsoOn`): the witnesses are
projected onto the part of one degree.
-/

namespace SubquotientHomology

variable {k : Type*} [Ring k] {C C' : Type*} [AddCommGroup C] [Module k C]
  [AddCommGroup C'] [Module k C']

/-- A linear map `φ` that commutes with the endomorphisms `d`, `d'` up to a unit and is bijective
on subquotient homology, in elementwise form, gives a linear equivalence of the homologies. -/
theorem nonempty_homologyIn_linearEquiv (d : C →ₗ[k] C) (d' : C' →ₗ[k] C') (φ : C →ₗ[k] C')
    (A B : Submodule k C) (A' B' : Submodule k C') {ε : k} (hε : IsUnit ε)
    (hφA : ∀ c ∈ A, φ c ∈ A') (hφB : ∀ b ∈ B, φ b ∈ B')
    (hφdA : ∀ c ∈ A, φ (d c) = ε • d' (φ c)) (hφdB : ∀ b ∈ B, φ (d b) = ε • d' (φ b))
    (hinj : ∀ c ∈ A, d c = 0 → (∃ b' ∈ B', d' b' = φ c) → ∃ b ∈ B, d b = c)
    (hsurj : ∀ c' ∈ A', d' c' = 0 → ∃ c ∈ A, d c = 0 ∧ ∃ b' ∈ B', d' b' = c' - φ c) :
    Nonempty (homologyIn d A B ≃ₗ[k] homologyIn d' A' B') := by
  have hA : ∀ c ∈ cyclesIn d A, φ c ∈ cyclesIn d' A' := fun c hc => by
    rw [mem_cyclesIn] at hc ⊢
    refine ⟨?_, hφA c hc.2⟩
    rw [← hε.smul_eq_zero, ← hφdA c hc.2, hc.1, map_zero]
  have hB : ∀ c ∈ cyclesIn d A, ∀ b ∈ B, d b = c → ∃ b' ∈ B', d' b' = φ c :=
    fun c _ b hb hbc => ⟨ε • φ b, B'.smul_mem ε (hφB b hb), by rw [map_smul, ← hφdB b hb, hbc]⟩
  refine ⟨LinearEquiv.ofBijective (mapIn d d' A B A' B' φ hA hB) ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mapIn_mk, Submodule.Quotient.mk_eq_zero, mem_boundariesIn] at hx
    obtain ⟨b', hb', hbc⟩ := hx
    have hc := mem_cyclesIn.1 c.2
    obtain ⟨b, hb, hbd⟩ := hinj c hc.2 hc.1 ⟨b', hb', hbc⟩
    rw [Submodule.Quotient.mk_eq_zero, mem_boundariesIn]
    exact ⟨b, hb, hbd⟩
  · intro y
    obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hc' := mem_cyclesIn.1 c'.2
    obtain ⟨c, hc, hdc, b', hb', hbc⟩ := hsurj c' hc'.2 hc'.1
    refine ⟨Submodule.Quotient.mk ⟨c, mem_cyclesIn.2 ⟨hdc, hc⟩⟩, ?_⟩
    rw [mapIn_mk, Submodule.Quotient.eq, mem_boundariesIn]
    refine ⟨-b', B'.neg_mem hb', ?_⟩
    rw [map_neg, hbc]
    simp

end SubquotientHomology

namespace MonomialGenerators

open SubquotientHomology

variable {k : Type*} [Ring k] {σ σ' ι ι' : Type*} {Γ : Type*}
  {deg : σ × (ι → ℕ) → Γ} {deg' : σ' × (ι' → ℕ) → Γ} {Z : Finset ι} {Z' : Finset ι'}

/-- A piece consists of combinations of generators in which no variable of `Z` occurs. -/
theorem piece_le_varFree (deg : σ × (ι → ℕ) → Γ) (Z : Finset ι) (g : Γ) :
    piece k deg Z g ≤ varFree k σ Z :=
  Finsupp.supported_mono fun _ hp => hp.1

/-- The part of degree `g` of a combination of generators in which no variable of `Z` occurs
lies in the piece of degree `g`. -/
theorem filter_mem_piece (deg : σ × (ι → ℕ) → Γ) (g : Γ)
    [DecidablePred fun p : σ × (ι → ℕ) => deg p = g] {c : (σ × (ι → ℕ)) →₀ k}
    (hc : c ∈ varFree k σ Z) : c.filter (fun p => deg p = g) ∈ piece k deg Z g := by
  rw [mem_piece]
  intro p hp
  rw [Finsupp.filter_apply] at hp
  split_ifs at hp with hpg
  · refine ⟨?_, hpg⟩
    by_contra hn
    exact hp ((Finsupp.mem_supported' k c).1 hc p hn)
  · exact absurd rfl hp

/-- An element of the piece of degree `g` is its own part of degree `g`. -/
theorem filter_eq_self_of_mem_piece {g : Γ} [DecidablePred fun p : σ × (ι → ℕ) => deg p = g]
    {c : (σ × (ι → ℕ)) →₀ k} (hc : c ∈ piece k deg Z g) : c.filter (fun p => deg p = g) = c := by
  rw [Finsupp.filter_eq_self_iff]
  intro p hp
  exact ((mem_piece.1 hc) p hp).2

/-- An element of the piece of degree `g'` has no part of another degree `g`. -/
theorem filter_eq_zero_of_mem_piece {g g' : Γ} [DecidablePred fun p : σ × (ι → ℕ) => deg p = g]
    {c : (σ × (ι → ℕ)) →₀ k} (hc : c ∈ piece k deg Z g') (hg : g' ≠ g) :
    c.filter (fun p => deg p = g) = 0 := by
  rw [Finsupp.filter_eq_zero_iff]
  intro p hp
  by_contra hne
  exact hg (((mem_piece.1 hc) p hne).2.symm.trans hp)

/-- A linear map that is homogeneous of degree `δ` on the generators in which no variable of `Z`
occurs commutes with the projections onto the parts of one degree. -/
theorem filter_map_of_forall_mem_piece [AddCommGroup Γ]
    (f : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ' × (ι' → ℕ)) →₀ k)) (δ : Γ)
    (hf : ∀ g, ∀ c ∈ piece k deg Z g, f c ∈ piece k deg' Z' (g + δ)) {g₁ g₂ : Γ}
    (hg : g₁ + δ = g₂) [DecidablePred fun p : σ × (ι → ℕ) => deg p = g₁]
    [DecidablePred fun p : σ' × (ι' → ℕ) => deg' p = g₂] {c : (σ × (ι → ℕ)) →₀ k}
    (hc : c ∈ varFree k σ Z) :
    (f c).filter (fun p => deg' p = g₂) = f (c.filter fun p => deg p = g₁) := by
  rw [varFree, Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    have hx : (Finsupp.single p 1 : (σ × (ι → ℕ)) →₀ k) ∈ piece k deg Z (deg p) :=
      Finsupp.single_mem_supported k _ ⟨hp, rfl⟩
    have hfx := hf (deg p) _ hx
    by_cases hpg : deg p = g₁
    · rw [Finsupp.filter_single_of_pos (fun q => deg q = g₁) hpg]
      rw [hpg, hg] at hfx
      exact filter_eq_self_of_mem_piece hfx
    · rw [Finsupp.filter_single_of_neg (fun q => deg q = g₁) hpg, map_zero]
      exact filter_eq_zero_of_mem_piece hfx fun h => hpg (add_right_cancel (h.trans hg.symm))
  | zero => rw [map_zero, Finsupp.filter_zero, Finsupp.filter_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, Finsupp.filter_add, hx, hy, Finsupp.filter_add, map_add]
  | smul a x _ hx => rw [map_smul, Finsupp.filter_smul, hx, Finsupp.filter_smul, map_smul]

/-- **Homology piece by piece.**  Let `d`, `d'` be linear maps of the free modules on two
families of generators that are homogeneous of degree `δ` on the parts in which the variables of
`Z`, respectively of `Z'`, do not occur, and let `φ` be a linear map that preserves the degree
there, satisfies `φ d = ε d' φ` for a unit `ε` and is a quasi-isomorphism between these parts.
Then the homologies of `d` and `d'` are isomorphic in every degree. -/
theorem nonempty_pieceHomology_linearEquiv_of_quasiIsoOn [AddCommGroup Γ]
    (d : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k))
    (d' : ((σ' × (ι' → ℕ)) →₀ k) →ₗ[k] ((σ' × (ι' → ℕ)) →₀ k))
    (φ : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ' × (ι' → ℕ)) →₀ k))
    (deg : σ × (ι → ℕ) → Γ) (deg' : σ' × (ι' → ℕ) → Γ) (δ : Γ) (Z : Finset ι) (Z' : Finset ι')
    (hd : ∀ g, ∀ c ∈ piece k deg Z g, d c ∈ piece k deg Z (g + δ))
    (hd' : ∀ g, ∀ c ∈ piece k deg' Z' g, d' c ∈ piece k deg' Z' (g + δ))
    (hφ : ∀ g, ∀ c ∈ piece k deg Z g, φ c ∈ piece k deg' Z' g)
    {ε : k} (hε : IsUnit ε) (hφd : ∀ c ∈ varFree k σ Z, φ (d c) = ε • d' (φ c))
    (hq : QuasiIsoOn d d' φ (varFree k σ Z) (varFree k σ' Z')) (g : Γ) :
    Nonempty (pieceHomology d deg δ Z g ≃ₗ[k] pieceHomology d' deg' δ Z' g) := by
  classical
  obtain ⟨hinj, hsurj⟩ := hq
  have hφ0 : ∀ g, ∀ c ∈ piece k deg Z g, φ c ∈ piece k deg' Z' (g + 0) := fun g c hc => by
    rw [add_zero]
    exact hφ g c hc
  refine nonempty_homologyIn_linearEquiv d d' φ _ _ _ _ hε (hφ g) (hφ (g - δ))
    (fun c hc => hφd c (piece_le_varFree deg Z _ hc))
    (fun b hb => hφd b (piece_le_varFree deg Z _ hb))
    (fun c hc hdc ⟨b', hb', hbc⟩ => ?_) (fun c' hc' hdc' => ?_)
  · obtain ⟨b, hb, hbd⟩ := hinj c (piece_le_varFree deg Z _ hc) hdc
      ⟨b', piece_le_varFree deg' Z' _ hb', hbc⟩
    refine ⟨b.filter fun p => deg p = g - δ, filter_mem_piece deg (g - δ) hb, ?_⟩
    rw [← filter_map_of_forall_mem_piece d δ hd (sub_add_cancel g δ) hb, hbd]
    exact filter_eq_self_of_mem_piece hc
  · obtain ⟨c, hc, hdc, b', hb', hbc⟩ := hsurj c' (piece_le_varFree deg' Z' _ hc') hdc'
    refine ⟨c.filter fun p => deg p = g, filter_mem_piece deg g hc, ?_,
      b'.filter fun p => deg' p = g - δ, filter_mem_piece deg' (g - δ) hb', ?_⟩
    · rw [← filter_map_of_forall_mem_piece d δ hd rfl hc, hdc, Finsupp.filter_zero]
    · rw [← filter_map_of_forall_mem_piece d' δ hd' (sub_add_cancel g δ) hb', hbc,
        Finsupp.filter_sub, filter_eq_self_of_mem_piece hc',
        filter_map_of_forall_mem_piece φ 0 hφ0 (add_zero g) hc]

end MonomialGenerators

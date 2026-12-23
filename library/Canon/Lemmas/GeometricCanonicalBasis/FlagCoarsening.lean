import Canon.Lemmas.GeometricCanonicalBasis.FlagExtension
import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms

/-!
# Flags of which only some steps are kept

Keeping only some steps of the flags is a morphism from the scheme of the representations with a
stable flag of one type to that of another type. If only one step is kept, this is a morphism to the
scheme of the representations with a stable graded subspace.

## Main results

* `exists_hom_flagScheme_of_step`: the morphism.
* `exists_coarsening`: the case of one step.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {S S' : Scheme.{u}} {m m' n : ℕ} {μ : Fin m → ℕ} {μ' : Fin m' → ℕ}

/-- A numbering in blocks whose blocks are unions of given blocks. -/
theorem exists_equiv_sigma (π : Fin m → Fin m') (h : ∀ r', ∑ r with π r = r', μ r = μ' r') :
    ∃ e : (Σ r, Fin (μ r)) ≃ Σ r, Fin (μ' r), ∀ j, (e j).1 = π j.1 := by
  let F (j : Σ r, Fin (μ r)) : Fin m' := π j.1
  have hF (r' : Fin m') : Fintype.card {j // F j = r'} = μ' r' := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma, ← h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [F]
    split_ifs <;> simp
  exact ⟨(Equiv.sigmaFiberEquiv F).symm.trans
    (Equiv.sigmaCongrRight fun r' => Fintype.equivFinOfCardEq (hF r')), fun _ => rfl⟩

/-- Steps of a flag form a flag if its basis vectors can be numbered in blocks that belong to the
steps. -/
theorem BundleFlag.exists_reindex (e : (Σ r, Fin (μ r)) ≃ Σ r, Fin (μ' r))
    {s : Fin (m' + 1) → Fin (m + 1)} (hs : ∀ r j, (s r).1 ≤ j.1.1 ↔ r.1 ≤ (e j).1.1)
    (V : BundleFlag n μ S) : ∃ U : BundleFlag n μ' S, ∀ x r, U.sub x r = V.sub x (s r) := by
  refine ⟨⟨fun x r => V.sub x (s r), fun x => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨U, hU, b, hb⟩ := V.exists_basis x
  refine ⟨U, hU, b.reindex e, fun x hx r => (hb x hx _).trans (congrArg _ ?_)⟩
  ext v
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e j, (hs r j).1 hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨e.symm j, (hs r _).2 ?_, by simp⟩
    rwa [e.apply_symm_apply]

/-- Some of the steps of a flag form a flag: the step `r` is the step `s r` of the given flag, and
the basis vectors of the block `r` go to the block `π r`. -/
theorem BundleFlag.exists_coarse {π : Fin m → Fin m'} (h : ∀ r', ∑ r with π r = r', μ r = μ' r')
    {s : Fin (m' + 1) → Fin (m + 1)} (hs : ∀ r j, (s r).1 ≤ j.1 ↔ r.1 ≤ (π j).1)
    (V : BundleFlag n μ S) : ∃ U : BundleFlag n μ' S, ∀ x r, U.sub x r = V.sub x (s r) := by
  obtain ⟨e, he⟩ := exists_equiv_sigma π h
  exact V.exists_reindex e fun r j => by rw [he, hs]

/-- Flags in two steps are equal if the middle steps are. -/
theorem BundleFlag.ext_two_step {l : Fin 2 → ℕ} {U V : BundleFlag n l S}
    (h : ∀ s, U.sub s 1 = V.sub s 1) : U = V := by
  ext s r : 3
  fin_cases r
  · exact (U.sub_zero s).trans (V.sub_zero s).symm
  · exact h s
  · exact (U.sub_last s).trans (V.sub_last s).symm

end

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m m' : ℕ}
  {d t w : I → ℕ}

/-- Keeping only some steps of the flags is a morphism between schemes of representations with a
stable flag. -/
theorem exists_hom_flagScheme_of_step {κ : Fin m → I → ℕ} {κ' : Fin m' → I → ℕ}
    {π : Fin m → Fin m'} (h : ∀ r', ∑ r with π r = r', κ r = κ' r')
    {s : Fin (m' + 1) → Fin (m + 1)} (hs : ∀ r j, (s r).1 ≤ j.1 ↔ r.1 ≤ (π j).1) :
    ∃ f : flagScheme out inn k d κ ⟶ flagScheme out inn k d κ',
      f ≫ flagMap out inn k d κ' = flagMap out inn k d κ ∧
      ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k d κ) (i : I) (x : T) (r : Fin (m' + 1)),
        (flagPoint (g ≫ f) i).sub x r = (flagPoint g i).sub x (s r) := by
  have hU (i : I) := (flagPoint (𝟙 (flagScheme out inn k d κ)) i).exists_coarse
    (μ' := fun r => κ' r i) (fun r' => by rw [← h, Finset.sum_apply]) hs
  choose U hU using hU
  have hst : IsStableFlag (flagMap out inn k d κ) U := by
    intro x r a v hv
    rw [hU] at hv ⊢
    have := isStableFlag_flagPoint (𝟙 (flagScheme out inn k d κ)) x (s r) a v hv
    rwa [Category.id_comp] at this
  obtain ⟨f, hf, rfl⟩ := hst.exists_flagPoint_eq
  refine ⟨f, hf, fun T g i x r => ?_⟩
  rw [flagPoint_comp, ← Category.comp_id g, flagPoint_comp, Category.comp_id]
  change Submodule.span _ _ = Submodule.span _ _
  rw [hU]

variable {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ}

omit [Finite I] in
/-- The dimensions at one vertex of two flag types in a row are those of the two types in a row. -/
theorem append_apply (i : I) : (fun r => Fin.append ν ν' r i) =
    Fin.append (fun r => ν r i) fun r => ν' r i := by
  ext r
  induction r using Fin.addCases <;> simp

/-- The map that keeps only one step of the flags. -/
theorem exists_coarsening (hν : ∑ r, ν r = t) (hν' : ∑ r, ν' r = w) :
    ∃ ρ : flagScheme out inn k (t + w) (Fin.append ν ν') ⟶ flagScheme out inn k (t + w) ![t, w],
      ρ ≫ flagMap out inn k (t + w) ![t, w] = flagMap out inn k (t + w) (Fin.append ν ν') ∧
      ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k (t + w) (Fin.append ν ν')) (i : I) (s : T),
        (flagPoint (f ≫ ρ) i).sub s 1 = (flagPoint f i).sub s ⟨m, by omega⟩ := by
  let s : Fin 3 → Fin (m + m' + 1) := ![0, ⟨m, by omega⟩, Fin.last _]
  let π : Fin (m + m') → Fin 2 := Fin.append (fun _ => 0) fun _ => 1
  have h (r : Fin 2) : ∑ j with π j = r, Fin.append ν ν' j = ![t, w] r := by
    fin_cases r <;> simp [π, Finset.sum_filter, Fin.sum_univ_add, hν, hν']
  have hs (r : Fin 3) (j : Fin (m + m')) : (s r).1 ≤ j.1 ↔ r.1 ≤ (π j).1 := by
    induction j using Fin.addCases <;> fin_cases r <;> simp [s, π]
    omega
  obtain ⟨ρ, hρ, hρ'⟩ := exists_hom_flagScheme_of_step (out := out) (inn := inn) (k := k)
    (d := t + w) h hs
  exact ⟨ρ, hρ, fun T f i s => hρ' f i s 1⟩

end ComparisonTheorems.GeometricCanonicalBasis

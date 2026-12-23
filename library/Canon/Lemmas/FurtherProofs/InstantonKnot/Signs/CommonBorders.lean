/-
Borders for two spaces of good sections in the same Banach spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.SingularSigns.Borders

/-!
# Borders for two spaces of good sections

Operators between two Banach spaces can realise linear maps on several spaces of good sections, for
instance on smooth sections and on Sobolev spaces.  If two borders for such maps have the same
vectors and functions in the Banach spaces, then they have the same signs, and one of them is a
framing if the other one is.

## Main definition

* `FurtherProofs.InstantonKnot.WeakSpaces.IsBorderOf W R b ψ Q`: the vectors and functions agree.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.IsBorderOf.hasSign_iff`: the signs.
* `FurtherProofs.InstantonKnot.WeakSpaces.IsBorderOf.isFraming_iff`: framings.
* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.exists_relSign_eq_mul`: relative signs.
-/

open Function SingularInstanton
open ContinuousLinearMap (IsFredholm)
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.InstantonKnot.WeakSpaces

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} {W : WeakSpaces U E F} {D : X → X}
  {L : E →L[ℝ] F}

section Reads

variable {m n : ℕ} {ψ : Fin m → X} {Q : X → Fin n → ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
  {S S' : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}

/-- If some operator reads a border, then each operator with its vectors and functions is
invertible. -/
theorem Reads.isInvertible_of_snd_eq (hS' : W.Reads L ψ Q N S') (h : W.Realises D L)
    (hS : W.HasVectors L ψ S) (hQ : ∀ (z : E × (Fin m → ℝ)) (u : U), W.incl z.1 = W.value u →
      (S z).2 = Q u + N.mulVec z.2) : S.IsInvertible := by
  obtain ⟨A, hA, hA'⟩ := hS'.exists_lastMap
  obtain ⟨e, rfl⟩ := hS'.isInvertible
  have h1 (z : E × (Fin m → ℝ)) : (S z).1 = (e z).1 :=
    (hS.fst_eq z.1 z.2).trans (hS'.fst_eq z.1 z.2).symm
  have h2 (y : Fin n → ℝ) : (S (e.symm (0, y))).2 = A y := by
    have h3 : e (e.symm (0, y)) = (0, y) := e.apply_symm_apply _
    obtain ⟨u, hu, -⟩ := hS'.exists_good h (x := (e.symm (0, y)).1) (p := (e.symm (0, y)).2)
      (f := 0) ((congrArg Prod.fst h3).trans (map_zero _).symm)
    exact (hQ _ u hu).trans (hA' _ u y hu h3)
  refine ⟨e.trans ((ContinuousLinearEquiv.refl ℝ F).skewProd
    (A.toContinuousLinearEquivOfDetNeZero hA.ne')
      (.snd ℝ F _ ∘L S ∘L e.symm.toContinuousLinearMap ∘L .inl ℝ F _)),
    ContinuousLinearMap.ext fun z => Prod.ext (h1 z).symm ?_⟩
  have h4 : e.symm (0, (e z).2) + e.symm ((e z).1, 0) = z := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact e.symm_apply_apply z
  have h5 := congrArg (fun w => (S w).2) h4
  simp only [map_add, Prod.snd_add, h2] at h5
  exact h5

/-- Operators which read one border have the same sign. -/
theorem Reads.eq_of_orients {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
    (hS : W.Reads L ψ Q N S) (hS' : W.Reads L ψ Q N S') (h : W.Realises D L) (hσ : Orients 𝒟 σ)
    (hL : L ∈ 𝒟) : σ S' = σ S := by
  rw [hσ.eq_mul_sign (hS.toHasVectors.corner_eq.symm ▸ hL) (hS'.toHasVectors.corner_eq.symm ▸ hL)
    hS.isInvertible hS'.isInvertible, sign_eq_relSign hS.isInvertible hS'.isInvertible
      (hS.toHasVectors.sub_mem hS'.toHasVectors), hS.relSign_eq_one h hS', mul_one]

end Reads

/-- Two framings have signs whose product is their **relative sign**. -/
theorem Realises.exists_relSign_eq_mul [CompleteSpace E] [CompleteSpace F] {Q₀ : Set (X → ℝ)}
    {b c : Border X X} (h : W.Realises D L) (hL : IsFredholm L) (hb : b.IsFraming D U U Q₀)
    (hc : c.IsFraming D U U Q₀) : ∃ (σ : BorderFunction E F) (s s' : ℤ),
      Orients {L} σ ∧ W.HasSign L σ b s ∧ W.HasSign L σ c s' ∧ relSign D U U Q₀ b c = s * s' := by
  obtain ⟨-, S, hS, -⟩ := h.exists_hasSign hL hb ⟨fun _ => 0⟩
  obtain ⟨-, S', hS', -⟩ := h.exists_hasSign hL hc ⟨fun _ => 0⟩
  have h1 : IsOperatorClass {L} := ⟨fun {T T'} hT hT' => by
    rw [Set.mem_singleton_iff.1 hT, Set.mem_singleton_iff.1 hT', sub_self]
    exact zero_mem _, _, _, S, hS.corner_eq, hS.isInvertible⟩
  obtain ⟨σ, hσ, -⟩ := h1.exists_orients hS.corner_eq hS.isInvertible (one_mul 1)
  exact ⟨σ, _, _, hσ, ⟨S, hS, rfl⟩, ⟨S', hS', rfl⟩, (hS.relSign_eq h hL hb hc hS').trans
    (hσ.mul_eq_sign hS.corner_eq hS'.corner_eq hS.isInvertible hS'.isInvertible).symm⟩

variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  {U₀ : Submodule ℝ Y} {T₀ : Submodule ℝ Z} {Q₀ : Set (Y → ℝ)} {R : Realisation U₀ T₀ Q₀ E F}
  {b : Border X X} {ψ : Fin b.m → Z} {Q : Y → Fin b.n → ℝ}

variable (W R b ψ Q) in
/-- The vectors `ψ` and the functions `Q` are in the Banach spaces those of the border `b`. -/
structure IsBorderOf : Prop where
  mem (j : Fin b.m) : b.ψ j ∈ U
  mem_target (j : Fin b.m) : ψ j ∈ T₀
  tgt_eq (j : Fin b.m) : R.tgt ⟨ψ j, mem_target j⟩ = W.value ⟨b.ψ j, mem j⟩
  form_mem (i : Fin b.n) : (fun u => Q u i) ∈ Q₀
  apply_eq (x : E) (u : U) (h : W.incl x = W.value u) : ∃ v, R.emb v = x ∧ Q v = b.Q u

namespace IsBorderOf

variable (h : IsBorderOf W R b ψ Q)

include h

section Extension

variable {S : E × (Fin b.m → ℝ) →L[ℝ] F × (Fin b.n → ℝ)}
  (hS : R.IsExtension L ⟨b.m, b.n, ψ, Q, b.M⟩ S)

include hS

private theorem hasVectors : W.HasVectors L b.ψ S where
  mem := h.mem
  fst_eq x p := (hS.fst_eq x p).trans (congrArg (L x + ·) (Finset.sum_congr rfl fun j _ =>
    congrArg (p j • ·) (h.tgt_eq j)))

private theorem snd_eq (z : E × (Fin b.m → ℝ)) (u : U) (hz : W.incl z.1 = W.value u) :
    (S z).2 = b.Q u + b.M.mulVec z.2 := by
  obtain ⟨v, hv, hv'⟩ := h.apply_eq z.1 u hz
  have h1 := hS.snd_eq v z.2
  rw [hv] at h1
  exact h1.trans (congrArg (· + _) hv')

private theorem reads (hi : S.IsInvertible) : W.Reads L b.ψ b.Q b.M S where
  toHasVectors := h.hasVectors hS
  isInvertible := hi
  exists_lastMap := ⟨.id ℝ _, by simp [ContinuousLinearMap.det], fun z u _ hz hy =>
    (h.snd_eq hS z u hz).symm.trans (congrArg Prod.snd hy)⟩

end Extension

private theorem exists_isInvertible (hD : W.Realises D L)
    {S' : E × (Fin b.m → ℝ) →L[ℝ] F × (Fin b.n → ℝ)} (hS' : W.Reads L b.ψ b.Q b.M S') :
    ∃ S, R.IsExtension L ⟨b.m, b.n, ψ, Q, b.M⟩ S ∧ S.IsInvertible := by
  obtain ⟨S, hS⟩ := R.exists_isExtension (b := ⟨b.m, b.n, ψ, Q, b.M⟩) h.mem_target h.form_mem L
  exact ⟨S, hS, hS'.isInvertible_of_snd_eq hD (h.hasVectors hS) (h.snd_eq hS)⟩

/-- **The signs** of a border do not depend on the good sections. -/
theorem hasSign_iff (hD : W.Realises D L) {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
    (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) {s : ℤ} :
    R.HasSign L σ ⟨b.m, b.n, ψ, Q, b.M⟩ s ↔ W.HasSign L σ b s := by
  refine ⟨fun ⟨S, hS, hi, hs⟩ => ⟨S, h.reads hS hi, hs⟩, ?_⟩
  rintro ⟨S', hS', rfl⟩
  obtain ⟨S, hS, hi⟩ := h.exists_isInvertible hD hS'
  exact ⟨S, hS, hi, hS'.eq_of_orients (h.reads hS hi) hD hσ hL⟩

/-- **Framings** do not depend on the good sections. -/
theorem isFraming_iff [CompleteSpace E] [CompleteSpace F] {D' : Y → Z} (hD : W.Realises D L)
    (hD' : R.Realises D' L) (hL : IsFredholm L) {Q₁ : Set (X → ℝ)}
    (hb : ∀ i, (fun u => b.Q u i) ∈ Q₁) (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ fun u : U => q u) :
    Border.IsFraming ⟨b.m, b.n, ψ, Q, b.M⟩ D' U₀ T₀ Q₀ ↔ b.IsFraming D U U Q₁ := by
  constructor
  · intro hc
    obtain ⟨S, hS⟩ := R.exists_isExtension (b := ⟨b.m, b.n, ψ, Q, b.M⟩) h.mem_target h.form_mem L
    exact HasSign.isFraming (σ := ⟨fun _ => 0⟩)
      ⟨S, h.reads hS (hS.isInvertible hD' hL hc), rfl⟩ hD hb hQ₁
  · intro hb'
    obtain ⟨-, S', hS', -⟩ := hD.exists_hasSign hL hb' ⟨fun _ => 0⟩
    obtain ⟨S, hS, hi⟩ := h.exists_isInvertible hD hS'
    exact hS.isFraming hi hD' h.form_mem

end IsBorderOf

end FurtherProofs.InstantonKnot.WeakSpaces

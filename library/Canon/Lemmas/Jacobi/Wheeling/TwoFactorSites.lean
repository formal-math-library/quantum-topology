import Canon.Lemmas.Jacobi.Wheeling.TwoFactorColour
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.Jacobi.Wheeling.KernelIdentity
import Canon.Lemmas.Jacobi.Wheeling.WheelMap

/-!
# The Wheeling theorem for two factors, on the original sites

The result of `TwoFactorColour.lean` holds on any set of colours: the five further sites, a
strand and four plain colours, are added for the proof and removed afterwards.

## Main statements

* `Jacobi.TangleSpace.symmetrizationAt_wheelingMap_mul_sub_mem`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {T : Type} [DecidableEq T] {κT κT' : T → SiteKind}
  [hκT : Fact (∀ s, κT s = SiteKind.interval ∨ κT s = SiteKind.asterisk)]
  [hκT' : Fact (∀ s, κT' s = SiteKind.interval ∨ κT' s = SiteKind.asterisk)]

/-- **The Wheeling theorem for two factors that share a colour, up to link relators.** Let all
sites of `T` be plain colours, let `a` become a strand in `κT'`, and let the legs of `A` lie at
`a` and `P` and those of `B` at `a` and `Q`, with `P` and `Q` disjoint and without `a`. Then
`χ ∘ ∂_Ω` at `a` carries `A * B` to the product of the images, up to link relators at the
colours of `P` and `Q`. -/
theorem symmetrizationAt_wheelingMap_mul_sub_mem (hT : ∀ s, κT s = SiteKind.asterisk) {a : T}
    (ha' : κT' a = SiteKind.interval) (hκ' : ∀ s, s ≠ a → κT' s = κT s) {P Q : Finset T}
    (haP : a ∉ P) (haQ : a ∉ Q) (hPQ : Disjoint P Q) {A B : TangleSpace k κT}
    (hA : A ∈ legsOnly k κT ↑(insert a P)) (hB : B ∈ legsOnly k κT ↑(insert a Q)) :
    symmetrizationAt k a κT κT' (Or.inl ⟨hT a, ha'⟩) hκ'
          (wheelingMap k a (Or.inl (hT a)) (A * B))
        - symmetrizationAt k a κT κT' (Or.inl ⟨hT a, ha'⟩) hκ'
            (wheelingMap k a (Or.inl (hT a)) A) *
          symmetrizationAt k a κT κT' (Or.inl ⟨hT a, ha'⟩) hκ'
            (wheelingMap k a (Or.inl (hT a)) B)
      ∈ ⨆ p ∈ P ∪ Q, linkRelators (k := k) κT' p := by
  let κ : T ⊕ Fin 5 → SiteKind := Sum.elim (fun _ => SiteKind.asterisk)
    ![SiteKind.interval, SiteKind.asterisk, SiteKind.asterisk, SiteKind.asterisk,
      SiteKind.asterisk]
  have hκinl : ∀ s, κ (Sum.inl s) = SiteKind.asterisk := fun _ => rfl
  have hκS : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) := ⟨by
    rintro (s | i)
    · exact Or.inr rfl
    · fin_cases i
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl]⟩
  let at₀ : Fin 5 → T → T ⊕ Fin 5 := fun j s => if s = a then Sum.inr j else Sum.inl s
  let inv₀ : Fin 5 → T ⊕ Fin 5 → Option T := fun j => Sum.elim
    (fun s => if s = a then none else some s) fun i => if i = j then some a else none
  have hinv : ∀ j, Function.IsPartialInv (at₀ j) (inv₀ j) := by
    intro j s y
    rcases y with y | i
    · by_cases hs : s = a <;> by_cases hy : y = a <;>
        simp only [at₀, inv₀, Sum.elim_inl, hs, hy, if_true, if_false] <;>
        constructor <;> intro h <;> simp_all
    · by_cases hs : s = a <;> by_cases hi : i = j <;>
        simp only [at₀, inv₀, Sum.elim_inr, hs, hi, if_true, if_false] <;>
        constructor <;> intro h <;> simp_all
  have h : Function.IsPartialInv (Sum.inl : T → T ⊕ Fin 5) (Sum.elim some fun _ => none) := by
    intro s y
    rcases y with y | i <;> simp [eq_comm]
  have he : ∀ s, κ (Sum.inl s) = κT s := fun s => (hκinl s).trans (hT s).symm
  have he₂ : ∀ s, κ (at₀ 3 s) = κT s := fun s => by
    by_cases hs : s = a
    · simp only [at₀, hs, if_true]
      exact (hT a).symm
    · simp only [at₀, if_neg hs]
      exact he s
  have he' : ∀ s, κ (at₀ 0 s) = κT' s := fun s => by
    by_cases hs : s = a
    · simp only [at₀, hs, if_true]
      exact ha'.symm
    · simp only [at₀, if_neg hs]
      exact (he s).trans (hκ' s hs).symm
  have hz : κ (at₀ 0 a) = SiteKind.interval := (he' a).trans ha'
  have hcol : ∀ i, κ ((![Sum.inr 1, Sum.inr 2] : Fin 2 → T ⊕ Fin 5) i) = SiteKind.asterisk := by
    intro i
    fin_cases i <;> rfl
  have hinj : Function.Injective (![Sum.inr 1, Sum.inr 2] : Fin 2 → T ⊕ Fin 5) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hwh := isWheelMap_whPoly_of_nodup (k := k) (κ := κ) (e := Sum.inr 4) (ρ := Sum.inl a)
    (t := Sum.inr 3) hcol rfl rfl rfl (by simp)
  have hI := component_kernel_mul_kernel_sub_mem (k := k) hcol hinj hz hwh
  have hcore := embedSites_symmetrizationAt_wheelingMap_mul_sub_mem k κ κT κT' h (hinv 3)
    (hinv 0) he he₂ he' hT ha' hκ' (a := a) (x := Sum.inr 1) (u := Sum.inr 2)
    (fun s hs => (if_neg hs).symm) (fun s hs => if_neg hs) rfl rfl (by simp) rfl rfl
    (by simp [at₀]) (by simp [at₀]) (by simp [inv₀]) (by simp [inv₀]) (by simp [inv₀])
    (by simp [inv₀, at₀]) (by simp [at₀]) (by simp [at₀]) hI haP haQ hPQ hA hB
  set R := restrictSites k κT' κ (hinv 0).injective he'
  have hle : (⨆ p ∈ P ∪ Q, linkRelators (k := k) κ (Sum.inl p))
      ≤ (⨆ p ∈ P ∪ Q, linkRelators (k := k) κT' p).comap R := by
    refine iSup₂_le fun p hp X hX => ?_
    have hpa : p ≠ a := fun h0 => (Finset.mem_union.mp (h0 ▸ hp)).elim haP haQ
    refine Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp ?_)
    refine restrictSites_mem_linkRelators (hinv 0).injective he' p
      (Or.inl ((hκ' p hpa).trans (hT p))) ?_
    rwa [show at₀ 0 p = Sum.inl p from if_neg hpa]
  have hres := hle hcore
  rw [Submodule.mem_comap, map_sub, ← embedSites_mul, restrictSites_embedSites,
    restrictSites_embedSites] at hres
  exact hres

end TangleSpace

end Jacobi

end

/-
The bent squares where one of them passes a word that does not fit.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockProjector
import Canon.Lemmas.FoamCategories.Bending.Drawing
import Canon.Lemmas.FoamCategories.Bending.BentTransfer

/-!
# Bent squares with a vanishing word

Where an upright is full, the ladder of one of the bent words does not fit, so the idempotent of
that word acts by zero. The duals of the dotted caps (or cups) alone then invert `ρ`.

* `FoamCat.Strands.exists_capInverse`, `FoamCat.Strands.exists_cupInverse`: the inverses.
* `FoamCat.thinModel_action_wordIdem`: a word that does not fit acts by zero.
* `FoamCat.exists_capDuals_of_lifts`, `FoamCat.exists_cupDuals_of_lifts`: the duals of the
  dotted caps and cups as foams, from lifts of their elements.
-/

universe u v w z t

open CategoryTheory PresentedBicategory KLRAlgebra KacMoody FoamCat.Strands

noncomputable section

namespace FoamCat

namespace Strands

variable {I : Type u} {k : Type v} [CommRing k] {Γ : Quiver.{w} I} {ν : Multiset I}
  {Λ : Type*} {col : Λ → I} [DecidableEq Λ] [IsDomain k] (c d : I) (x y : ℕ → Λ) (a b : ℕ)
  (hcd : c ≠ d) (hone : Nat.card (Γ.Hom c d) = 1) (hnone : Nat.card (Γ.Hom d c) = 0)
  (hN : Multiset.card ν = a + b) (hx : ∀ i < a, col (x i) = c) (hy : ∀ j < b, col (y j) = d)
  (hxy : IsBlockPair x y a b) {eS eB eW : Naming ν col}
  {C : Type z} [Category.{t} C] [Preadditive C] [Linear k C] {T EF FE W : C}
  {ρ : KLRAlgebra (orientedDatum (k := k) Γ) ν →ₐ[k] End T}
  {ι₁ : EF ⟶ T} {π₁ : T ⟶ EF} {ι₂ : FE ⟶ T} {π₂ : T ⟶ FE} {ι₀ : W ⟶ T} {π₀ : T ⟶ W}
  {P₁ P₂ P₀ : KLRAlgebra (orientedDatum (k := k) Γ) ν}

omit [DecidableEq Λ] [IsDomain k] in
/-- The zero cut. -/
theorem isCut_zero (e : Naming ν col) (S : Set ℕ) :
    IsCut e S (0 : KLRAlgebra (orientedDatum (k := k) Γ) ν) :=
  ⟨mul_zero _, fun _ _ => mul_zero _⟩

include hcd hone hnone hN hx hy hxy

/-- **The inverse for `0 < b ≤ a` where the word of `F E` acts by zero.** -/
theorem exists_capInverse (hS : IsSplitWord eS x y a b) (hB : IsBackWord eB x y a b)
    (hW : IsWeightWord eW x y a b) (hb : 0 < b) (hab : b ≤ a)
    (hzero : ρ (idem (orientedDatum Γ) eB.seq) = 0)
    (h₁ : IsRetractAt ρ ι₁ π₁ P₁) (h₀ : IsRetractAt ρ ι₀ π₀ P₀)
    (hP₁ : IsProjector eS (splitBlocks a b) P₁) (hP₀ : IsProjector eW (weightBlocks a b) P₀)
    {cap : ℕ → (EF ⟶ W)} {cup : W ⟶ EF}
    (hcap : ∀ m < a - b, Lifts ρ ι₁ ι₀ (capElt Γ eS.seq ⟨0, by omega⟩ a b m) (cap m))
    (hcup : Lifts ρ ι₀ ι₁ (tauWord _ (leftWord 0 b)) cup) :
    ∃ φ : ℕ → (W ⟶ EF),
      (∀ n, n + 1 = a - b → φ n = (-1 : k) ^ b • cup) ∧
      (∀ m < a - b, ∀ n < a - b, φ n ≫ cap m = if m = n then 𝟙 W else 0) ∧
      ∑ n ∈ Finset.range (a - b), cap n ≫ φ n = 𝟙 EF := by
  obtain ⟨r, s, hs, hrs⟩ :=
    exists_inverse_of_le (k := k) c d x y a b hcd hone hnone hN hx hy hxy hS hB hW hb hab
  obtain ⟨-, hs', -, -, -, q₄, q₅⟩ :=
    hrs P₁ 0 P₀ hP₁.toIsCut (isCut_zero _ _) hP₀.toIsCut
  choose φ hφ using fun n => h₀.exists_lifts h₁ (hP₁.fixes _ (hs' n))
  have hσ := acts_crossElt (k := k) c d x y a b hcd hone hnone hN hx hy hS hB (by omega) hb
  have hcross : ρ (r * crossElt Γ ν a b * P₁) = 0 := by
    have e := mul_idem_eq_of_acts (hσ.mul (acts_idem eB)) hσ fun f => rfl
    rw [← hP₁.idem_mul, mul_assoc r, ← mul_assoc (crossElt Γ ν a b), ← e,
      mul_assoc (idem _ _) (crossElt Γ ν a b), mul_assoc (idem _ _)]
    rw [map_mul, map_mul, hzero, zero_mul, mul_zero]
  have hσ₀ : Lifts ρ ι₁ ι₁ (r * crossElt Γ ν a b) 0 := by
    rw [Lifts, Limits.zero_comp, ← h₁.comp_map_self, Category.assoc, ← End.mul_def, ← map_mul,
      hcross]
    exact Limits.comp_zero
  refine ⟨φ, fun n hn => ?_, fun m hm n hn => ?_, ?_⟩
  · exact (hφ n).eq_of_mul_eq h₀ h₁ (hcup.smul _) (congrArg (· * P₀) (hs n hn))
  · have h := q₄ m hm n hn
    split_ifs at h ⊢
    · exact ((hφ n).comp (hcap m hm)).eq_of_mul_eq h₀ h₀ (.idem h₀)
        (h.trans (hP₀.fixes _ hP₀.toIsCut).symm)
    · exact ((hφ n).comp (hcap m hm)).eq_of_mul_eq h₀ h₀ .zero (h.trans (zero_mul _).symm)
  · simpa using (hσ₀.add (Lifts.sum _ fun n hn =>
      (hcap n (Finset.mem_range.1 hn)).comp (hφ n))).eq_of_mul_eq h₁ h₁ (.idem h₁)
      (q₅.trans (hP₁.fixes _ hP₁.toIsCut).symm)

/-- **The inverse for `0 < a ≤ b` where the word of `E F` acts by zero.** -/
theorem exists_cupInverse (hS : IsSplitWord eS x y a b) (hB : IsBackWord eB x y a b)
    (hW : IsWeightWord eW x y a b) (ha : 0 < a) (hab : a ≤ b)
    (hzero : ρ (idem (orientedDatum Γ) eS.seq) = 0)
    (h₂ : IsRetractAt ρ ι₂ π₂ P₂) (h₀ : IsRetractAt ρ ι₀ π₀ P₀)
    (hP₂ : IsProjector eB (backBlocks a b) P₂) (hP₀ : IsProjector eW (weightBlocks a b) P₀)
    {cup : ℕ → (W ⟶ FE)} {cap : FE ⟶ W}
    (hcup : ∀ m < b - a,
      Lifts ρ ι₀ ι₂ (unitElt Γ eB.seq ⟨a + b - 1, by omega⟩ a b m) (cup m))
    (hcap : Lifts ρ ι₂ ι₀
      (tauWord _ (leftWord 0 (b - 1)) * tauWord _ (leftWord (b - 1) a)) cap) :
    ∃ χ : ℕ → (FE ⟶ W),
      (∀ n, n + 1 = b - a → χ n = (-1 : k) ^ (b - 1) • cap) ∧
      (∀ m < b - a, ∀ n < b - a, cup m ≫ χ n = if m = n then 𝟙 W else 0) ∧
      ∑ n ∈ Finset.range (b - a), χ n ≫ cup n = 𝟙 FE := by
  obtain ⟨r, s, hs, hrs⟩ :=
    exists_inverse_of_ge (k := k) c d x y a b hcd hone hnone hN hx hy hxy hS hB hW ha hab
  obtain ⟨hr', hs', -, -, -, q₄, q₅⟩ :=
    hrs 0 P₂ P₀ (isCut_zero _ _) hP₂.toIsCut hP₀.toIsCut
  choose χ hχ using fun n => h₂.exists_lifts h₀ (hP₀.fixes _ (hs' n))
  have hcross : ρ (crossElt Γ ν a b * r * P₂) = 0 := by
    rw [mul_assoc, ← hr'.idem_mul, map_mul, map_mul, hzero, zero_mul, mul_zero]
  have hσ₀ : Lifts ρ ι₂ ι₂ (crossElt Γ ν a b * r) 0 := by
    rw [Lifts, Limits.zero_comp, ← h₂.comp_map_self, Category.assoc, ← End.mul_def, ← map_mul,
      hcross]
    exact Limits.comp_zero
  refine ⟨χ, fun n hn => ?_, fun m hm n hn => ?_, ?_⟩
  · exact (hχ n).eq_of_mul_eq h₂ h₀ (hcap.smul _) (congrArg (· * P₂) (hs n hn))
  · have h := q₄ m hm n hn
    split_ifs at h ⊢
    · exact ((hcup m hm).comp (hχ n)).eq_of_mul_eq h₀ h₀ (.idem h₀)
        (h.trans (hP₀.fixes _ hP₀.toIsCut).symm)
    · exact ((hcup m hm).comp (hχ n)).eq_of_mul_eq h₀ h₀ .zero (h.trans (zero_mul _).symm)
  · simpa using (hσ₀.add (Lifts.sum _ fun n hn =>
      (hχ n).comp (hcup n (Finset.mem_range.1 hn)))).eq_of_mul_eq h₂ h₂ (.idem h₂)
      (q₅.trans (hP₂.fixes _ hP₂.toIsCut).symm)

end Strands

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}
  {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
  {a : ℤ × ℤ × ℤ} (hR : ThinRelationsHold k n L R Q)

/-- **The idempotent of a word whose ladder does not fit acts by zero.** -/
theorem thinModel_action_wordIdem {y : WordOf ν} (h : ¬ WordFits n y.1 a) :
    (thinModel a hR ν).action (wordIdem Q ν y.1) = 0 := by
  classical
  funext s t
  by_cases ht : t = y
  · subst ht
    have hid : (𝟙 (thinObj k n L R a t) : thinObj k n L R a t ⟶ thinObj k n L R a t) = 0 :=
      WebsFrom.hom_eq_zero_iff.2
        (FoamEq.of_none (wordAct_thinWord_of_not (R := R) h) (one_mem_cells _ _))
    exact (Category.comp_id _).symm.trans ((congrArg _ hid).trans Limits.comp_zero)
  · rw [HalfModel.action_apply]
    refine ((congrArg _ (homKLR_injective s.2 t.2 ?_)).trans (map_zero _))
    rw [homKLR_cornerArrow, map_zero,
      wordIdem_mul_wordIdem_of_ne fun e => ht (Subtype.ext e), zero_mul]

namespace WebsFrom

variable {o : Option (List ℕ)} {X Y : WebsFrom k n o}

/-- Duals of foams among formal sums give duals among foams. -/
theorem exists_duals {N : ℕ} {g : ℕ → FoamCell k}
    (hg : ∀ l, g l ∈ foamCells k n o X.word Y.word) {t : FoamCell k}
    (ht : t ∈ foamCells k n o Y.word X.word) {φ : ℕ →
      ((Mat_.embedding (WebsFrom k n o)).obj Y ⟶ (Mat_.embedding (WebsFrom k n o)).obj X)}
    (htop : ∀ l, l + 1 = N → φ l = (Mat_.embedding _).map (hom t ht)) :
    ∃ ψ : ℕ → FoamCell k, (∀ l, ψ l ∈ foamCells k n o Y.word X.word) ∧
      (∀ l, l + 1 = N → FoamEq k n o Y.word X.word (ψ l) t) ∧
      (∑ l ∈ Finset.range N, (Mat_.embedding _).map (hom (g l) (hg l)) ≫ φ l = 𝟙 _ →
        FoamEq k n o X.word X.word (∑ l ∈ Finset.range N, g l * ψ l) 1) ∧
      (∑ l ∈ Finset.range N, φ l ≫ (Mat_.embedding _).map (hom (g l) (hg l)) = 𝟙 _ →
        FoamEq k n o Y.word Y.word (∑ l ∈ Finset.range N, ψ l * g l) 1) ∧
      (∀ l l', φ l ≫ (Mat_.embedding _).map (hom (g l') (hg l')) = (if l' = l then 𝟙 _ else 0) →
        FoamEq k n o Y.word Y.word (ψ l * g l') (if l' = l then 1 else 0)) ∧
      (∀ l l', (Mat_.embedding _).map (hom (g l') (hg l')) ≫ φ l = (if l' = l then 𝟙 _ else 0) →
        FoamEq k n o X.word X.word (g l' * ψ l) (if l' = l then 1 else 0)) := by
  choose ψ hψ e using fun l => embedding_exists_hom (φ l)
  refine ⟨ψ, hψ, fun l hl => embedding_hom_eq.1 ((e l).symm.trans (htop l hl)),
    fun h => ?_, fun h => ?_, fun l l' h => ?_, fun l l' h => ?_⟩
  · rw [embedding_sum (m := fun l => g l * ψ l) (Finset.range N)
      (fun l _ => mul_mem_cells (hg l) (hψ l)) (fun l _ => by rw [e, embedding_hom_comp]),
      embedding_id] at h
    exact embedding_hom_eq.1 h
  · rw [embedding_sum (m := fun l => ψ l * g l) (Finset.range N)
      (fun l _ => mul_mem_cells (hψ l) (hg l)) (fun l _ => by rw [e, embedding_hom_comp]),
      embedding_id] at h
    exact embedding_hom_eq.1 h
  · rw [e, embedding_hom_comp] at h
    split_ifs at h ⊢
    · rw [embedding_id] at h
      exact embedding_hom_eq.1 h
    · rw [embedding_zero] at h
      exact embedding_hom_eq.1 h
  · rw [e, embedding_hom_comp] at h
    split_ifs at h ⊢
    · rw [embedding_id] at h
      exact embedding_hom_eq.1 h
    · rw [embedding_zero] at h
      exact embedding_hom_eq.1 h

end WebsFrom

section Duals

variable [IsDomain k] {A B : ℕ} {Γ : Quiver.{0} (Fin 2)} {Λ : Type*} [DecidableEq Λ]
  {col : Λ → Fin 2} {x y : ℕ → Λ} {eS eB eW : Naming ν col}
  {hΓ : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)}
  (h₁ : Nat.card (Γ.Hom 0 1) = 1) (h₀ : Nat.card (Γ.Hom 1 0) = 0)
  (hN : Multiset.card ν = (A + 1) + (B + 1)) (hx : ∀ i < A + 1, col (x i) = 0)
  (hy : ∀ j < B + 1, col (y j) = 1) (hxy : IsBlockPair x y (A + 1) (B + 1))
  (hS : IsSplitWord eS x y (A + 1) (B + 1)) (hB : IsBackWord eB x y (A + 1) (B + 1))
  (hW : IsWeightWord eW x y (A + 1) (B + 1)) (ho : thinLabels L R a = bentLabels L A B R)

include h₁ h₀ hN hx hy hxy hS hB hW ho

/-- **The duals of the dotted caps where `F E` does not fit.** -/
theorem exists_capDuals_of_lifts (hBA : B < A)
    {yB : WordOf ν} (heB : eB.seq = Seq.ofWord yB.1 yB.2) (hfit : ¬ WordFits n yB.1 a)
    {ι₁ : (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj
        ⟨eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1⟩ ⟶ (thinModel a hΓ ν).total}
    {π₁ : (thinModel a hΓ ν).total ⟶ (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj
        ⟨eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1⟩}
    {ι₀ : (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj ⟨[]⟩ ⟶
      (thinModel a hΓ ν).total}
    {π₀ : (thinModel a hΓ ν).total ⟶
      (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj ⟨[]⟩}
    {P₁ P₀ : KLRAlgebra (orientedDatum (k := k) Γ) ν}
    (r₁ : IsRetractAt (thinModel a hΓ ν).action ι₁ π₁ P₁)
    (r₀ : IsRetractAt (thinModel a hΓ ν).action ι₀ π₀ P₀)
    (hP₁ : IsProjector eS (splitBlocks (A + 1) (B + 1)) P₁)
    (hP₀ : IsProjector eW (weightBlocks (A + 1) (B + 1)) P₀)
    (hg : ∀ l, bentCap k L A (B + 1) R l ∈ foamCells k n (thinLabels L R a)
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) [])
    (ht : cupEFFoam k L A (B + 1) R ∈ foamCells k n (thinLabels L R a) []
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1))
    (hcap : ∀ m < A - B, Lifts (thinModel a hΓ ν).action ι₁ ι₀
      (capElt Γ eS.seq ⟨0, by omega⟩ (A + 1) (B + 1) m)
      ((Mat_.embedding _).map (WebsFrom.hom _ (hg m))))
    (hcup : Lifts (thinModel a hΓ ν).action ι₀ ι₁ (tauWord _ (leftWord 0 (B + 1)))
      ((Mat_.embedding _).map (WebsFrom.hom _ ht))) :
    ∃ φ : ℕ → FoamCell k,
      (∀ l < A - B, φ l ∈ foamCells k n (bentLabels L A B R) []
        (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)) ∧
      FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (∑ l ∈ Finset.range (A - B), bentCap k L A (B + 1) R l * φ l) 1 ∧
      (∀ l < A - B, ∀ l' < A - B, FoamEq k n (bentLabels L A B R) [] []
        (φ l * bentCap k L A (B + 1) R l') (if l' = l then 1 else 0)) ∧
      FoamEq k n (bentLabels L A B R) [] (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (φ (A - B - 1)) ((-1 : k) ^ (B + 1) • cupEFFoam k L A (B + 1) R) := by
  classical
  have hzero : (thinModel a hΓ ν).action (idem (orientedDatum Γ) eB.seq) = 0 := by
    rw [heB, ← wordIdem_of_eq yB.2]
    exact thinModel_action_wordIdem hΓ hfit
  have e : A + 1 - (B + 1) = A - B := by omega
  obtain ⟨φ, htop, hdual, hsum⟩ := exists_capInverse (k := k) 0 1 x y (A + 1) (B + 1)
    (by decide) h₁ h₀ hN hx hy hxy hS hB hW (by omega) (by omega) hzero r₁ r₀ hP₁ hP₀
    (cap := fun m => (Mat_.embedding _).map (WebsFrom.hom _ (hg m))) (by rwa [e]) hcup
  rw [e] at htop hdual hsum
  obtain ⟨ψ, hψ, ψtop, ψsum, -, ψdual, -⟩ := WebsFrom.exists_duals (N := A - B) hg
    (t := (-1 : k) ^ (B + 1) • cupEFFoam k L A (B + 1) R) (Submodule.smul_mem _ _ ht) (φ := φ)
    fun l hl => (htop l hl).trans (funext₂ fun _ _ => rfl)
  rw [← ho]
  exact ⟨ψ, fun l _ => hψ l, ψsum hsum, fun l hl l' hl' => ψdual l l' (hdual l' hl' l hl),
    ψtop _ (by omega)⟩

/-- **The duals of the dotted cups where `E F` does not fit.** -/
theorem exists_cupDuals_of_lifts (hAB : A < B)
    {yS : WordOf ν} (heS : eS.seq = Seq.ofWord yS.1 yS.2) (hfit : ¬ WordFits n yS.1 a)
    {ι₂ : (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj
        ⟨fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1⟩ ⟶ (thinModel a hΓ ν).total}
    {π₂ : (thinModel a hΓ ν).total ⟶ (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj
        ⟨fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1⟩}
    {ι₀ : (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj ⟨[]⟩ ⟶
      (thinModel a hΓ ν).total}
    {π₀ : (thinModel a hΓ ν).total ⟶
      (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj ⟨[]⟩}
    {P₂ P₀ : KLRAlgebra (orientedDatum (k := k) Γ) ν}
    (r₂ : IsRetractAt (thinModel a hΓ ν).action ι₂ π₂ P₂)
    (r₀ : IsRetractAt (thinModel a hΓ ν).action ι₀ π₀ P₀)
    (hP₂ : IsProjector eB (backBlocks (A + 1) (B + 1)) P₂)
    (hP₀ : IsProjector eW (weightBlocks (A + 1) (B + 1)) P₀)
    (hg : ∀ l, bentCup k L (A + 1) B R l ∈ foamCells k n (thinLabels L R a) []
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1))
    (ht : capFEFoam k L (A + 1) B R ∈ foamCells k n (thinLabels L R a)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) [])
    (hcup : ∀ m < B - A, Lifts (thinModel a hΓ ν).action ι₀ ι₂
      (unitElt Γ eB.seq ⟨A + 1 + (B + 1) - 1, by omega⟩ (A + 1) (B + 1) m)
      ((Mat_.embedding _).map (WebsFrom.hom _ (hg m))))
    (hcap : Lifts (thinModel a hΓ ν).action ι₂ ι₀
      (tauWord _ (leftWord 0 B) * tauWord _ (leftWord B (A + 1)))
      ((Mat_.embedding _).map (WebsFrom.hom _ ht))) :
    ∃ χ : ℕ → FoamCell k,
      (∀ l < B - A, χ l ∈ foamCells k n (bentLabels L A B R)
        (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []) ∧
      FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
        (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
        (∑ l ∈ Finset.range (B - A), χ l * bentCup k L (A + 1) B R l) 1 ∧
      (∀ l < B - A, ∀ l' < B - A, FoamEq k n (bentLabels L A B R) [] []
        (bentCup k L (A + 1) B R l' * χ l) (if l' = l then 1 else 0)) ∧
      FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []
        (χ (B - A - 1)) ((-1 : k) ^ B • capFEFoam k L (A + 1) B R) := by
  classical
  have hzero : (thinModel a hΓ ν).action (idem (orientedDatum Γ) eS.seq) = 0 := by
    rw [heS, ← wordIdem_of_eq yS.2]
    exact thinModel_action_wordIdem hΓ hfit
  have e : B + 1 - (A + 1) = B - A := by omega
  obtain ⟨χ, htop, hdual, hsum⟩ := exists_cupInverse (k := k) 0 1 x y (A + 1) (B + 1)
    (by decide) h₁ h₀ hN hx hy hxy hS hB hW (by omega) (by omega) hzero r₂ r₀ hP₂ hP₀
    (cup := fun m => (Mat_.embedding _).map (WebsFrom.hom _ (hg m))) (by rwa [e])
    (by simpa using hcap)
  rw [e] at htop hdual hsum
  obtain ⟨ψ, hψ, ψtop, -, ψsum, -, ψdual⟩ := WebsFrom.exists_duals (N := B - A) hg
    (t := (-1 : k) ^ B • capFEFoam k L (A + 1) B R) (Submodule.smul_mem _ _ ht) (φ := χ)
    fun l hl => (htop l hl).trans (funext₂ fun _ _ => rfl)
  rw [← ho]
  exact ⟨ψ, fun l _ => hψ l, ψsum hsum, fun l hl l' hl' => ψdual l l' (hdual l' hl' l hl),
    ψtop _ (by omega)⟩

end Duals

end FoamCat

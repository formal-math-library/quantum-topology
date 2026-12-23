import Canon.Lemmas.GeometricCanonicalBasis.EmptyFlag
import Canon.Lemmas.GeometricCanonicalBasis.FlagLine
import Canon.Lemmas.GeometricCanonicalBasis.FlagPoints
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Canon.Lemmas.GeometricCanonicalBasis.FlagRefinement
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Flag schemes as towers of projective lines

Let `P` be a class of morphisms that contains closed immersions and projective lines, is stable
under base change and composition, and is local on the target. Assume that a proper morphism `f`
belongs to `P` as soon as `τ ≫ f` does for some `τ` along which all points with values in fields
lift. Then all the morphisms from the schemes of stable flags to the spaces of representations
belong to `P`.

## Main results

* `flagMap_mem`: the theorem.
* `isClosedImmersion_flagMap`: where flags are unique, stable flags form a closed subscheme.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits Module

namespace ComparisonTheorems.GeometricCanonicalBasis

section LinearAlgebra

/-- Between two subspaces there are subspaces of all dimensions in between. -/
theorem exists_submodule_between {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W U : Submodule K V} (h : W ≤ U) {c : ℕ} (hW : finrank K W ≤ c)
    (hU : c ≤ finrank K U) : ∃ H, W ≤ H ∧ H ≤ U ∧ finrank K H = c := by
  induction c, hW using Nat.le_induction with
  | base => exact ⟨W, le_rfl, h, rfl⟩
  | succ c _ ih =>
    obtain ⟨H, hWH, hHU, rfl⟩ := ih (Nat.le_of_succ_le hU)
    obtain ⟨v, hv, hvH⟩ := Set.not_subset.1 fun h' : (U : Set V) ⊆ H =>
      absurd (Submodule.finrank_mono h') (not_le.2 hU)
    have hv₀ : v ≠ 0 := fun h => hvH (h.symm ▸ zero_mem H)
    refine ⟨H ⊔ K ∙ v, hWH.trans le_sup_left,
      sup_le hHU ((Submodule.span_singleton_le_iff_mem _ _).2 hv), ?_⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq H (K ∙ v)
    rwa [((Submodule.disjoint_span_singleton' hv₀).2 hvH).eq_bot, finrank_bot,
      finrank_span_singleton hv₀] at this

end LinearAlgebra

section Partial

variable {m n : ℕ} {μ : Fin m → ℕ} {T : Scheme.{u}}

/-- Two consecutive steps agree if the quotient is zero. -/
theorem BundleFlag.sub_castSucc_eq_succ (V : BundleFlag n μ T) (t : T) {r : Fin m} (h : μ r = 0) :
    V.sub t r.castSucc = V.sub t r.succ := by
  obtain ⟨U, hU, b, hb⟩ := V.exists_basis t
  rw [hb t hU, hb t hU]
  congr 2
  ext ⟨s, x⟩
  change r.1 ≤ s.1 ↔ r.1 + 1 ≤ s.1
  refine ⟨fun hs => lt_of_le_of_ne hs fun hr => ?_, fun hs => (Nat.le_succ _).trans hs⟩
  obtain rfl : r = s := Fin.ext hr
  exact (h ▸ x : Fin 0).elim0

/-- The trivial bundle has at most one flag with two quotients of which one is zero. -/
theorem subsingleton_bundleFlag_two {μ : Fin 2 → ℕ} (h : μ 0 = 0 ∨ μ 1 = 0) :
    Subsingleton (BundleFlag n μ T) where
  allEq V W := BundleFlag.ext_two_step fun t => by
    obtain h | h := h
    · rw [show V.sub t 1 = _ from (V.sub_castSucc_eq_succ t h).symm,
        show W.sub t 1 = _ from (W.sub_castSucc_eq_succ t h).symm]
      exact (V.sub_zero t).trans (W.sub_zero t).symm
    · rw [show V.sub t 1 = _ from V.sub_castSucc_eq_succ t h,
        show W.sub t 1 = _ from W.sub_castSucc_eq_succ t h]
      exact (V.sub_last t).trans (W.sub_last t).symm

end Partial

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m m' : ℕ}
  {d t w : I → ℕ} {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ}

/-- Where flags are unique, representations with a stable flag form a closed subscheme. -/
theorem isClosedImmersion_flagMap [Finite Ω]
    (h : ∀ T : Scheme.{u}, Subsingleton (∀ i, BundleFlag (d i) (fun r => ν r i) T)) :
    IsClosedImmersion (flagMap out inn k d ν) :=
  (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨isProper_flagMap .., ⟨fun _ _ h' =>
    hom_flagScheme_ext h' (congrFun ((h _).elim _ _))⟩⟩

section Points

variable {K : Type u} [Field K]

/-- Without arrows every flag of graded subspaces is a point of the scheme of flags. -/
theorem exists_fieldPoint [IsEmpty Ω] (x : Spec (.of K) ⟶ repSpace out inn k d)
    {F : ∀ i, Fin (m + 1) → Submodule K (Fin (d i) → K)}
    (hF : ∀ i, IsFlagOfType (fun r => ν r i) (F i)) :
    ∃ y : Spec (.of K) ⟶ flagScheme out inn k d ν, y ≫ flagMap out inn k d ν = x ∧
      ∀ i, (flagPoint y i).fieldSteps = F i := by
  choose V hV using fun i => (hF i).exists_bundleFlag
  obtain ⟨y, hy, hy'⟩ := exists_hom_flagScheme (x := x) (V := V) fun _ _ h => isEmptyElim h
  exact ⟨y, hy, fun i => (congrArg BundleFlag.fieldSteps (congrFun hy' i)).trans (hV i)⟩

/-- Flags in two steps over a field are equal if the middle steps are. -/
theorem eq_of_fieldSteps {ν : Fin 2 → I → ℕ} {y y' : Spec (.of K) ⟶ flagScheme out inn k d ν}
    (h : y ≫ flagMap out inn k d ν = y' ≫ flagMap out inn k d ν)
    (h' : ∀ i, (flagPoint y i).fieldSteps 1 = (flagPoint y' i).fieldSteps 1) : y = y' := by
  refine hom_flagScheme_ext h fun i => BundleFlag.ext_two_step fun s => ?_
  ext v
  obtain ⟨v, rfl⟩ := (fieldToStalk_bijective K s).2.comp_left v
  rw [BundleFlag.comp_mem_sub_iff, BundleFlag.comp_mem_sub_iff, h']

end Points

section Steps

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Two subspaces `W ≤ H` as a flag in three steps. -/
theorem isFlagOfType_three {μ : Fin 3 → ℕ} {H W : Submodule K V} (h : W ≤ H)
    (h₀ : finrank K V = finrank K H + μ 0) (h₁ : finrank K H = finrank K W + μ 1)
    (h₂ : finrank K W = μ 2) : IsFlagOfType μ ![⊤, H, W, ⊥] where
  zero := rfl
  last := rfl
  le r := by
    fin_cases r
    exacts [le_top, h, bot_le]
  finrank_castSucc r := by
    fin_cases r
    exacts [(finrank_top K V).trans h₀, h₁, h₂.trans
      (show μ 2 = finrank K (⊥ : Submodule K V) + μ 2 by rw [finrank_bot, zero_add])]

omit [FiniteDimensional K V] in
/-- The dimension of the middle step of a flag in two steps. -/
theorem IsFlagOfType.finrank_one {μ : Fin 2 → ℕ} {F : Fin 3 → Submodule K V}
    (h : IsFlagOfType μ F) : finrank K (F 1) = μ 1 ∧ finrank K V = μ 1 + μ 0 := by
  have h₀ : finrank K (F 0) = finrank K (F 1) + μ 0 := h.finrank_castSucc 0
  have h₁ : finrank K (F 1) = finrank K (F 2) + μ 1 := h.finrank_castSucc 1
  rw [show F 2 = ⊥ from h.last, finrank_bot, zero_add] at h₁
  rw [h.zero, finrank_top, h₁] at h₀
  exact ⟨h₁, h₀⟩

end Steps

/-- Steps of two flags over a field agree if they agree as subbundles. -/
theorem fieldSteps_congr {m m' n : ℕ} {μ : Fin m → ℕ} {μ' : Fin m' → ℕ} {K : Type u} [Field K]
    {V : BundleFlag n μ (Spec (.of K))} {V' : BundleFlag n μ' (Spec (.of K))} {r r'}
    (h : ∀ s, V.sub s r = V'.sub s r') : V.fieldSteps r = V'.fieldSteps r' := by
  ext v
  exact forall_congr' fun s => by rw [h]

section Refine

variable [IsEmpty Ω] {a b c : I → ℕ} {K : Type u} [Field K]

/-- Without arrows, the first quotient of a flag over a field can be divided. -/
theorem exists_comp_eq {ρ : flagScheme out inn k d ![a, b, c] ⟶ flagScheme out inn k d ![a + b, c]}
    (hρ : ρ ≫ flagMap out inn k d ![a + b, c] = flagMap out inn k d ![a, b, c])
    (hρ' : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k d ![a, b, c]) (i : I)
      (s : T), (flagPoint (f ≫ ρ) i).sub s 1 = (flagPoint f i).sub s 2)
    (x : Spec (.of K) ⟶ flagScheme out inn k d ![a + b, c]) : ∃ y, y ≫ ρ = x := by
  have hx (i : I) : finrank K ((flagPoint x i).fieldSteps 1) = c i ∧
      finrank K (Fin (d i) → K) = c i + (a i + b i) :=
    (flagPoint x i).isFlagOfType_fieldSteps.finrank_one
  have key (i : I) : ∃ H : Submodule K (Fin (d i) → K), (flagPoint x i).fieldSteps 1 ≤ H ∧
      finrank K H = b i + c i := by
    obtain ⟨H, h, -, hH⟩ := exists_submodule_between (c := b i + c i)
      (le_top (a := (flagPoint x i).fieldSteps 1)) ((hx i).1.le.trans (Nat.le_add_left _ _)) (by
        rw [finrank_top, (hx i).2]
        omega)
    exact ⟨H, h, hH⟩
  choose H hH hH' using key
  obtain ⟨y, hy, hy'⟩ := exists_fieldPoint (ν := ![a, b, c]) (x ≫ flagMap out inn k d ![a + b, c])
    (F := fun i => ![⊤, H i, (flagPoint x i).fieldSteps 1, ⊥]) fun i => by
      refine isFlagOfType_three (hH i) ?_ ?_ (hx i).1
      · change _ = _ + a i
        rw [(hx i).2, hH']
        omega
      · change _ = _ + b i
        rw [(hx i).1, hH', add_comm]
  refine ⟨y, eq_of_fieldSteps ?_ fun i => ?_⟩
  · rw [Category.assoc, hρ, hy]
  · rw [fieldSteps_congr (hρ' y i), hy']
    rfl

/-- Without arrows, two flags over a field with a first quotient of the same rank have a common
smaller step. -/
theorem exists_comp_eq_comp_eq
    {ρ : flagScheme out inn k d ![a, a, c] ⟶ flagScheme out inn k d ![a, a + c]}
    (hρ : ρ ≫ flagMap out inn k d ![a, a + c] = flagMap out inn k d ![a, a, c])
    (hρ' : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k d ![a, a, c]) (i : I)
      (s : T), (flagPoint (f ≫ ρ) i).sub s 1 = (flagPoint f i).sub s 1)
    {ρ₂ : flagScheme out inn k d ![a, a, c] ⟶ flagScheme out inn k d ![a + a, c]}
    (hρ₂ : ρ₂ ≫ flagMap out inn k d ![a + a, c] = flagMap out inn k d ![a, a, c])
    (hρ₂' : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k d ![a, a, c]) (i : I)
      (s : T), (flagPoint (f ≫ ρ₂) i).sub s 1 = (flagPoint f i).sub s 2)
    {x x' : Spec (.of K) ⟶ flagScheme out inn k d ![a, a + c]}
    (hx : x ≫ flagMap out inn k d ![a, a + c] = x' ≫ flagMap out inn k d ![a, a + c]) :
    ∃ y y', y ≫ ρ = x ∧ y' ≫ ρ = x' ∧ y ≫ ρ₂ = y' ≫ ρ₂ := by
  have h (x : Spec (.of K) ⟶ flagScheme out inn k d ![a, a + c]) (i : I) :
      finrank K ((flagPoint x i).fieldSteps 1) = a i + c i ∧
        finrank K (Fin (d i) → K) = a i + c i + a i :=
    (flagPoint x i).isFlagOfType_fieldSteps.finrank_one
  have key (i : I) : ∃ H : Submodule K (Fin (d i) → K),
      H ≤ (flagPoint x i).fieldSteps 1 ⊓ (flagPoint x' i).fieldSteps 1 ∧ finrank K H = c i := by
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq ((flagPoint x i).fieldSteps 1)
      ((flagPoint x' i).fieldSteps 1)
    have h₂ := Submodule.finrank_le ((flagPoint x i).fieldSteps 1 ⊔ (flagPoint x' i).fieldSteps 1)
    rw [(h x i).1, (h x' i).1] at h₁
    rw [(h x i).2] at h₂
    obtain ⟨H, -, h, hH⟩ := exists_submodule_between (c := c i) (bot_le
      (a := (flagPoint x i).fieldSteps 1 ⊓ (flagPoint x' i).fieldSteps 1)) (by simp) (by omega)
    exact ⟨H, h, hH⟩
  choose H hH hH' using key
  have lift (x : Spec (.of K) ⟶ flagScheme out inn k d ![a, a + c])
      (hH : ∀ i, H i ≤ (flagPoint x i).fieldSteps 1) :
      ∃ y : Spec (.of K) ⟶ flagScheme out inn k d ![a, a, c], y ≫ ρ = x ∧
        y ≫ flagMap out inn k d ![a, a, c] = x ≫ flagMap out inn k d ![a, a + c] ∧
          ∀ i, (flagPoint y i).fieldSteps 2 = H i := by
    obtain ⟨y, hy, hy'⟩ := exists_fieldPoint (ν := ![a, a, c]) (x ≫ flagMap out inn k d ![a, a + c])
      (F := fun i => ![⊤, (flagPoint x i).fieldSteps 1, H i, ⊥]) fun i => by
        refine isFlagOfType_three (hH i) ?_ ?_ (hH' i)
        · change _ = _ + a i
          rw [(h x i).2, (h x i).1]
        · change _ = _ + a i
          rw [(h x i).1, hH', add_comm]
    refine ⟨y, eq_of_fieldSteps ?_ fun i => ?_, hy, fun i => by rw [hy']; rfl⟩
    · rw [Category.assoc, hρ, hy]
    · rw [fieldSteps_congr (hρ' y i), hy']
      rfl
  obtain ⟨y, hy, h, hy'⟩ := lift x fun i => (hH i).trans inf_le_left
  obtain ⟨z, hz, h', hz'⟩ := lift x' fun i => (hH i).trans inf_le_right
  refine ⟨y, z, hy, hz, eq_of_fieldSteps ?_ fun i => ?_⟩
  · rw [Category.assoc, Category.assoc, hρ₂, h, h', hx]
  · rw [fieldSteps_congr (hρ₂' y i), fieldSteps_congr (hρ₂' z i), hy', hz']

end Refine

/-- Without arrows there is a flag over the base field. -/
theorem exists_flag [IsEmpty Ω] (h : ∑ r, ν r = d) :
    ∃ x : Spec (.of k) ⟶ flagScheme out inn k d ν,
      x ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) = 𝟙 _ := by
  have V (i : I) := (nonempty_bundleFlag (μ := fun r => ν r i) (n := d i)
    ((Finset.sum_apply _ _ _).symm.trans (congrFun h i)) (Spec (.of k))).some
  obtain ⟨x, hx, -⟩ := exists_hom_flagScheme (out := out) (inn := inn) (k := k) (V := V)
    (x := AffineSpace.homOfVector (𝟙 _) 0) fun _ _ h => isEmptyElim h
  exact ⟨x, by rw [← Category.assoc, hx, AffineSpace.homOfVector_over]⟩

section Class

variable {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
  [P.IsStableUnderComposition] [IsZariskiLocalAtTarget P]

/-- For a class of morphisms that is local on the target: if it contains the morphisms from flags to
representations for the quotient and for the subrepresentation, then it contains the morphism that
keeps only one step of the flags of the extension. -/
theorem exists_coarsening_mem {κ : Fin (m + m') → I → ℕ} (hd : d = t + w)
    (hκ : κ = Fin.append ν ν') (h₁ : ∑ r, ν r = t) (h₂ : ∑ r, ν' r = w)
    (hν : P (flagMap out inn k t ν)) (hν' : P (flagMap out inn k w ν')) :
    ∃ ρ : flagScheme out inn k d κ ⟶ flagScheme out inn k d ![t, w], P ρ ∧
      ρ ≫ flagMap out inn k d ![t, w] = flagMap out inn k d κ ∧
      ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k d κ) (i : I) (s : T),
        (flagPoint (f ≫ ρ) i).sub s 1 = (flagPoint f i).sub s ⟨m, by omega⟩ := by
  subst hd hκ
  obtain ⟨ρ, hρ, hρ'⟩ := exists_coarsening (out := out) (inn := inn) (k := k) h₁ h₂
  refine ⟨ρ, ?_, hρ, hρ'⟩
  have hT := IsPullback.of_hasPullback (flagMap out inn k t ν) (quotMap out inn k t w)
  have hW := IsPullback.of_hasPullback (flagMap out inn k w ν') (subMap out inn k t w)
  have hP := IsPullback.of_hasPullback
    (pullback.snd (flagMap out inn k t ν) (quotMap out inn k t w))
    (pullback.snd (flagMap out inn k w ν') (subMap out inn k t w))
  obtain ⟨e, -, he⟩ := exists_isPullback_coarsening (by rw [Category.assoc, hT.w, Category.assoc])
    (by rw [Category.assoc, hW.w, Category.assoc, hP.w_assoc])
    (fun T x y z => existsUnique_of_isPullback hT hW hP) hρ hρ'
  refine prop_of_isPullback_imageMap P he.flip (.id_vert _) ?_
  exact P.comp_mem _ _ (P.of_isPullback hP.flip (P.of_isPullback hW hν')) (P.of_isPullback hT hν)

variable (hc : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), IsClosedImmersion f → P f)
  (hl : ∀ ⦃X Y Z : Scheme.{u}⦄ (τ : X ⟶ Y) (f : Y ⟶ Z), IsProper f →
    (∀ (K : Type u) [Field K] (x : Spec (.of K) ⟶ Y), ∃ y, y ≫ τ = x) → P (τ ≫ f) → P f)
include hc

omit [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] [IsZariskiLocalAtTarget P] in
/-- The scheme of flags with one quotient. -/
theorem flagMap_one_mem [Finite Ω] (ν : Fin 1 → I → ℕ) : P (flagMap out inn k d ν) :=
  hc _ (isClosedImmersion_flagMap fun _ => inferInstance)

include hl

open Classical in
/-- The scheme of hyperplanes at one vertex. -/
theorem flagMap_hyperplane_mem [IsEmpty Ω] (i : I)
    (h : P (flagMap out inn k (Pi.single i 1 + Pi.single i 1) ![Pi.single i 1, Pi.single i 1]))
    (w : I → ℕ) : P (flagMap out inn k (Pi.single i 1 + w) ![Pi.single i 1, w]) := by
  induction hn : w i generalizing w with
  | zero =>
    refine hc _ (isClosedImmersion_flagMap fun T => @Pi.instSubsingleton _ _ fun j =>
      subsingleton_bundleFlag_two ?_)
    by_cases hj : j = i
    · subst hj
      exact .inr hn
    · exact .inl (Pi.single_eq_of_ne hj 1)
  | succ n ih =>
    let e : I → ℕ := Pi.single i 1
    obtain ⟨w, rfl⟩ : ∃ w', w = e + w' := exists_add_of_le fun j => by
      by_cases hj : j = i
      · subst hj
        simp [e, hn]
      · simp [e, hj]
    obtain ⟨ρ₁, h₁, hρ₁, hρ₁'⟩ := exists_coarsening_mem (P := P) (out := out) (inn := inn) (k := k)
      (d := e + (e + w)) (t := e) (w := e + w) (ν := ![e]) (ν' := ![e, w]) (κ := ![e, e, w]) rfl
      (by ext r; fin_cases r <;> rfl) (by simp) (by simp) (flagMap_one_mem hc _)
      (ih w (by simpa [e, add_comm 1] using hn))
    obtain ⟨ρ₂, h₂, hρ₂, hρ₂'⟩ := exists_coarsening_mem (P := P) (out := out) (inn := inn) (k := k)
      (d := e + (e + w)) (t := e + e) (w := w) (ν := ![e, e]) (ν' := ![w]) (κ := ![e, e, w])
      (add_assoc _ _ _).symm
      (by ext r; fin_cases r <;> rfl) (by simp) (by simp) h (flagMap_one_mem hc _)
    obtain ⟨x, hx⟩ := exists_flag (out := out) (inn := inn) (k := k) (d := e + (e + w))
      (ν := ![e, e + w]) (by simp)
    let q := repSpace out inn k (e + (e + w)) ↘ Spec (.of k)
    obtain ⟨F, a, g, hF⟩ : ∃ F a g, IsPullback (P := F) a g x ρ₁ := ⟨_, _, _, .of_hasPullback _ _⟩
    obtain ⟨B, b, c, hB⟩ : ∃ B b c, IsPullback (P := B) b c (g ≫ ρ₂) ρ₂ :=
      ⟨_, _, _, .of_hasPullback _ _⟩
    refine hl (c ≫ ρ₁) _ (isProper_flagMap ..) (fun K _ y => ?_) ?_
    · obtain ⟨z, z', hz, hz', h'⟩ := exists_comp_eq_comp_eq hρ₁ hρ₁' hρ₂ hρ₂' (x := y)
        (x' := (y ≫ flagMap out inn k _ _ ≫ q) ≫ x) (hom_repSpace_ext (by simp [hx, q]) isEmptyElim)
      exact ⟨hB.lift (hF.lift _ z' hz'.symm) z (by rw [← Category.assoc, hF.lift_snd, h']),
        by rw [← Category.assoc, hB.lift_snd, hz]⟩
    · have : IsIso q := isIso_repSpace_over isEmptyElim
      have h₁' := congrArg (· ≫ q) hρ₁
      have h₂' := congrArg (· ≫ q) hρ₂
      simp only [Category.assoc] at h₁' h₂'
      have : (c ≫ ρ₁) ≫ flagMap out inn k (e + (e + w)) ![e, e + w] = (b ≫ a) ≫ inv q := by
        rw [← cancel_mono q, Category.assoc _ (inv q), IsIso.inv_hom_id, Category.comp_id,
          Category.assoc, Category.assoc, h₁', ← h₂', ← hB.w_assoc, Category.assoc, h₂', ← h₁',
          ← hF.w_assoc, hx, Category.comp_id]
      rw [this]
      exact P.comp_mem _ _ (P.comp_mem _ _ (P.of_isPullback hB.flip h₂)
        (P.of_isPullback hF.flip h₁)) (hc _ inferInstance)

open Classical in
/-- The scheme of flags with two quotients. -/
theorem flagMap_two_mem [IsEmpty Ω] (h : ∀ i, P (flagMap out inn k
      (Pi.single i 1 + Pi.single i 1) ![Pi.single i 1, Pi.single i 1]))
    (t w : I → ℕ) : P (flagMap out inn k (t + w) ![t, w]) := by
  have := Fintype.ofFinite I
  induction hn : ∑ i, t i generalizing t w with
  | zero =>
    exact hc _ (isClosedImmersion_flagMap fun T => @Pi.instSubsingleton _ _ fun j =>
      subsingleton_bundleFlag_two (.inl ((Finset.sum_eq_zero_iff.1 hn) j (Finset.mem_univ j))))
  | succ n ih =>
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn.trans_ne n.succ_ne_zero)
    let e : I → ℕ := Pi.single i 1
    obtain ⟨t, rfl⟩ : ∃ t', t = e + t' := exists_add_of_le fun j => by
      by_cases hj : j = i
      · subst hj
        simpa [e, Nat.one_le_iff_ne_zero] using hi
      · simp [e, hj]
    obtain ⟨ρ₁, h₁, hρ₁, -⟩ := exists_coarsening_mem (P := P) (out := out) (inn := inn) (k := k)
      (d := e + t + w) (t := e) (w := t + w) (ν := ![e]) (ν' := ![t, w]) (κ := ![e, t, w])
      (add_assoc _ _ _) (by ext r; fin_cases r <;> rfl) (by simp) (by simp) (flagMap_one_mem hc _)
      (ih t w (by simpa [e, Finset.sum_add_distrib, add_comm 1] using hn))
    have hρ₂ := exists_coarsening (out := out) (inn := inn) (k := k)
      (t := e + t) (w := w) (ν := ![e, t]) (ν' := ![w]) (by simp) (by simp)
    rw [show Fin.append ![e, t] ![w] = ![e, t, w] by ext r; fin_cases r <;> rfl] at hρ₂
    obtain ⟨ρ₂, hρ₂, hρ₂'⟩ := hρ₂
    refine hl ρ₂ _ (isProper_flagMap ..) (fun K _ => exists_comp_eq hρ₂ hρ₂') ?_
    have h₂ := flagMap_hyperplane_mem hc hl i (h i) (t + w)
    rw [← add_assoc] at h₂
    rw [hρ₂, ← hρ₁]
    exact P.comp_mem _ _ h₁ h₂

/-- Without arrows the scheme of flags belongs to every class of morphisms with the closure
properties that hold for towers of projective lines and their images. -/
theorem flagMap_mem_of_isEmpty [IsEmpty Ω] [DecidableEq I] (h : ∀ i, P (flagMap out inn k
      (Pi.single i 1 + Pi.single i 1) ![Pi.single i 1, Pi.single i 1]))
    (d : I → ℕ) (ν : Fin m → I → ℕ) : P (flagMap out inn k d ν) := by
  by_cases hd : d = ∑ r, ν r
  · induction m generalizing d with
    | zero => exact hc _ (isClosedImmersion_flagMap fun _ => inferInstance)
    | succ m ih =>
      obtain ⟨ρ, h₁, hρ, -⟩ := exists_coarsening_mem (P := P) (out := out) (inn := inn) (k := k)
        (d := d) (ν := fun r => ν r.castSucc) (ν' := ![ν (Fin.last m)]) (κ := ν)
        (hd.trans (Fin.sum_univ_castSucc ν)) (funext fun r => by
          refine Fin.addCases (fun r => ?_) (fun r => ?_) r
          · rw [Fin.append_left]
            rfl
          · rw [Fin.append_right, Subsingleton.elim r 0]
            rfl)
        rfl (by simp) (ih _ _ rfl) (flagMap_one_mem hc _)
      rw [← hρ]
      have h₂ := flagMap_two_mem (P := P) (out := out) (inn := inn) (k := k) hc hl
        (fun i => by convert h i) (∑ r : Fin m, ν r.castSucc) (ν (Fin.last m))
      rw [← Fin.sum_univ_castSucc, ← hd] at h₂
      exact P.comp_mem _ _ h₁ h₂
  · refine hc _ (isClosedImmersion_flagMap fun T => ⟨fun V W => ?_⟩)
    ext i t
    have : Nonempty T := ⟨t⟩
    exact (hd (funext fun i => (V i).sum_eq.symm.trans (Finset.sum_apply _ _ _).symm)).elim

/-- Let `P` be a class of morphisms that contains closed immersions and projective lines, is stable
under base change and composition, is local on the target, and contains a proper morphism `f` as
soon as it contains `τ ≫ f` for some `τ` along which all points with values in fields lift. Then it
contains the morphisms from the schemes of stable flags to the spaces of representations. -/
theorem flagMap_mem [Finite Ω]
    (hp : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), Nonempty (ProjectiveLine f) → P f) (d : I → ℕ)
    (ν : Fin m → I → ℕ) : P (flagMap out inn k d ν) := by
  classical
  let f := flagMap (PEmpty.elim : PEmpty.{u + 1} → I) PEmpty.elim k d ν
  let q := repSpace (PEmpty.elim : PEmpty.{u + 1} → I) PEmpty.elim k d ↘ Spec (.of k)
  let p := repSpace out inn k d ↘ Spec (.of k)
  obtain ⟨a, ha, ha'⟩ := exists_hom_flagScheme (out := (PEmpty.elim : PEmpty.{u + 1} → I))
    (inn := PEmpty.elim) (x := AffineSpace.homOfVector (flagMap out inn k d ν ≫ p) 0)
    (V := flagPoint (𝟙 (flagScheme out inn k d ν))) fun _ _ h => h.elim
  have hq : IsIso q := isIso_repSpace_over isEmptyElim
  have hf : P (f ≫ q) := P.comp_mem _ _ (flagMap_mem_of_isEmpty hc hl (fun i => hp _
    (nonempty_projectiveLine_flagMap (i := i) (by simp) fun j hj => Pi.single_eq_of_ne hj 1)) d ν)
      (hc _ inferInstance)
  have hL : flagMap out inn k d ν ≫ p = a ≫ f ≫ q := by
    rw [← Category.assoc, ha, AffineSpace.homOfVector_over]
  let L := pullback.lift _ _ hL
  have hL' : L ≫ pullback.fst _ _ = flagMap out inn k d ν := pullback.lift_fst _ _ _
  have : IsClosedImmersion L := by
    refine (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨?_, ⟨fun u v huv => ?_⟩⟩
    · have : IsProper (L ≫ pullback.fst p (f ≫ q)) := hL' ▸ isProper_flagMap ..
      have : IsProper f := isProper_flagMap ..
      exact .of_comp L (pullback.fst p (f ≫ q))
    · have hLa : L ≫ pullback.snd _ _ = a := pullback.lift_snd _ _ _
      refine hom_flagScheme_ext (by rw [← hL', ← Category.assoc, huv, Category.assoc]) fun i => ?_
      have key {T} (u : T ⟶ flagScheme out inn k d ν) : flagPoint u i = flagPoint (u ≫ a) i := by
        rw [flagPoint_comp, show flagPoint a = _ from ha', ← flagPoint_comp, Category.comp_id]
      rw [key, key, ← hLa, ← Category.assoc, huv, Category.assoc]
  rw [← hL']
  exact P.comp_mem _ _ (hc _ this) (P.pullback_fst _ _ hf)

end Class

end ComparisonTheorems.GeometricCanonicalBasis

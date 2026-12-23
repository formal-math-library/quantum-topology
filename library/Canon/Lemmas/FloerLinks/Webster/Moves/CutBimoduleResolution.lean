/-
Resolutions of bimodules cut at a finite degree.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BimoduleResolution
import Canon.Lemmas.FloerLinks.Webster.Moves.BimoduleCut

/-!
# Resolutions of bimodules cut at a finite degree

Over finite-dimensional graded algebras every finite-dimensional graded bimodule has, for each
degree `t`, a resolution that stops at `t` whose terms below `t` are projective as right modules:
the covers by bimodules projective on the right, and their last kernel.

## Main definitions

* `FloerLinks.Webster.BimoduleCutResolution.ofLeft`: a complex of left modules over `A ⊗ B` as a
  cut resolution of bimodules.

## Main results

* `FloerLinks.Webster.exists_cutBimoduleResolution`
* `FloerLinks.Webster.nonempty_bimoduleCutResolution`
-/

universe u v

open CategoryTheory MulOpposite RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (hinv : ∀ b, unop (ψ (unop (ψ b))) = b)

variable [Module.Finite k A]

include hinv in
/-- The covers by bimodules projective on the right, cut at `t`. -/
theorem exists_cutCovers [Module.Finite k B] (t : ℕ) :
    ∀ (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)), Module.Finite (A ⊗[k] B) N →
      ∃ (T : ℕ → GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) (d : ∀ q, T (q + 1) ⟶ T q)
        (e : T 0 ⟶ N), Function.Surjective e.1 ∧ Function.Exact (d 0).1 e.1 ∧
        (∀ q, Function.Exact (d (q + 1)).1 (d q).1) ∧
        (∀ q, Module.Finite (A ⊗[k] B) (T q)) ∧ (∀ q, t < q → Subsingleton (T q)) ∧
        ∀ q, q < t → Module.Projective Bᵐᵒᵖ (bimoduleOfLeft ψ hψ (T q)).carrier := by
  classical
  let Z := GradedModuleCatB.free (Submodule.tensorGrading 𝒜 ℬ) (fun x : Empty => x.elim)
  have hZ : Subsingleton Z := inferInstanceAs (Subsingleton (Empty → A ⊗[k] B))
  induction t with
  | zero =>
    intro N hN
    refine ⟨fun q => Nat.casesOn q N fun _ => Z, fun _ => 0, 𝟙 N, fun x => ⟨x, rfl⟩, fun x => ?_,
      fun q x => ?_, fun q => ?_, fun q hq => ?_, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
    · exact ⟨fun h => ⟨0, (map_zero _).trans (id h.symm)⟩, fun ⟨_, h⟩ => h.symm⟩
    · exact ⟨fun _ => ⟨0, hZ.elim _ _⟩, fun _ => rfl⟩
    · cases q
      · exact hN
      · exact inferInstanceAs (Module.Finite (A ⊗[k] B) (Empty → A ⊗[k] B))
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      exact hZ
  | succ t ih =>
    intro N hN
    obtain ⟨F, π, hF, hFproj, hπ, -⟩ := exists_rightCover ψ hψ hinv N hN
    have : Module.Finite k (A ⊗[k] B) := inferInstance
    have : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k _
    obtain ⟨T, d, e, he, h0, hex, hfin, hsub, hproj⟩ :=
      ih (GradedModuleCatB.kernelObj π) (GradedModuleCatB.finite_kernelObj π)
    let T' : ℕ → GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ) := fun q => Nat.casesOn q F T
    let d' : ∀ q, T' (q + 1) ⟶ T' q := fun q => match q with
      | 0 => e ≫ GradedModuleCatB.kernelι π
      | q + 1 => d q
    refine ⟨T', d', π, hπ, fun x => ⟨fun hx => ?_, ?_⟩, fun q => ?_, fun q => ?_, fun q hq => ?_,
      fun q hq => ?_⟩
    · obtain ⟨y, hy⟩ := he ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (e.1 y : LinearMap.ker π.1).2
    · match q with
      | 0 => exact fun x => ⟨fun hx => (h0 x).1 (Subtype.ext hx),
          fun hx => congrArg Subtype.val ((h0 x).2 hx)⟩
      | q + 1 => exact hex q
    · cases q
      · exact hF
      · exact hfin _
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hq)
      exact hsub q (Nat.lt_of_succ_lt_succ hq)
    · cases q
      · exact hFproj
      · exact hproj _ (Nat.lt_of_succ_lt_succ hq)

include hinv in
/-- **A resolution of a bimodule cut at `t`**: the terms below `t` are projective on the right. -/
theorem exists_cutBimoduleResolution [Module.Finite k B] (G : GradedBimodule 𝒜 ℬ ℤ)
    (hG : Module.Finite k (RestrictScalars k A G.carrier)) (t : ℕ) :
    ∃ (W : ChainComplex (GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) ℤ)
      (ε : W.X 0 ⟶ leftOfBimodule ψ hψ G),
      W.d 1 0 ≫ ε = 0 ∧ (∀ q, Module.Finite (A ⊗[k] B) (W.X q)) ∧
      (∀ q, q < 0 ∨ (t : ℤ) < q → Subsingleton (W.X q)) ∧
      (∀ q : ℕ, q < t → Module.Projective Bᵐᵒᵖ (bimoduleOfLeft ψ hψ (W.X q)).carrier) ∧
      Function.Surjective ε.1 ∧ (∀ x, ε.1 x = 0 → ∃ y, (W.d 1 0).1 y = x) ∧
      (∀ i j l : ℤ, 1 ≤ j → j + 1 = i → l + 1 = j → ∀ x, (W.d j l).1 x = 0 →
        ∃ y, (W.d i j).1 y = x) := by
  classical
  obtain ⟨T, d, e, he, h0, hex, hfin, hsub, hproj⟩ :=
    exists_cutCovers ψ hψ hinv t (leftOfBimodule ψ hψ G) (finite_leftOfBimodule ψ hψ G (hG := hG))
  let Z := GradedModuleCatB.free (Submodule.tensorGrading 𝒜 ℬ) (fun x : Empty => x.elim)
  let X : ℤ → GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ) := fun q =>
    match q with
    | Int.ofNat m => T m
    | Int.negSucc _ => Z
  let dX : ∀ q : ℤ, X (q + 1) ⟶ X q := fun q =>
    match q with
    | Int.ofNat m => d m
    | Int.negSucc _ => 0
  have hsq : ∀ q : ℤ, dX (q + 1) ≫ dX q = 0 := fun q =>
    match q with
    | Int.ofNat m => GradedModuleCatB.hom_ext_apply fun x => (hex m).apply_apply_eq_zero x
    | Int.negSucc _ => Limits.comp_zero
  have hd : ∀ q, (ChainComplex.of X dX hsq).d (q + 1) q = dX q := ChainComplex.of_d X dX
  refine ⟨ChainComplex.of X dX hsq, e, ?_, fun q => ?_, fun q hq => ?_, fun q hq => hproj q hq, he,
    fun x hx => ?_, fun i j l hj hi hl x hx => ?_⟩
  · rw [show (ChainComplex.of X dX hsq).d 1 0 = dX 0 from hd 0]
    exact GradedModuleCatB.hom_ext_apply fun x => h0.apply_apply_eq_zero x
  · rcases q with m | m
    · exact hfin m
    · exact inferInstanceAs (Module.Finite (A ⊗[k] B) (Empty → A ⊗[k] B))
  · rcases q with m | m
    · rcases hq with h | h
      · exact absurd h (by simp)
      · exact hsub m (Int.ofNat_lt.1 h)
    · exact inferInstanceAs (Subsingleton (Empty → A ⊗[k] B))
  · obtain ⟨y, hy⟩ := (h0 x).1 hx
    refine ⟨y, ?_⟩
    rw [show (ChainComplex.of X dX hsq).d 1 0 = dX 0 from hd 0]
    exact hy
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨(j - 1).toNat, by omega⟩
    obtain rfl : i = m + 1 + 1 := hi.symm
    obtain rfl : l = m := by omega
    rw [hd ((m : ℤ) + 1)]
    rw [hd (m : ℤ)] at hx
    exact (hex m x).1 hx

variable {G : GradedBimodule 𝒜 ℬ ℤ} {t : ℕ}
  {W : ChainComplex (GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) ℤ}
  (ε : W.X 0 ⟶ leftOfBimodule ψ hψ G)

omit [Module.Finite k A] in
/-- A complex of left modules over `A ⊗ B` as a cut resolution of bimodules. -/
def BimoduleCutResolution.ofLeft (hW : W.d 1 0 ≫ ε = 0)
    (hsub : ∀ q, q < 0 ∨ (t : ℤ) < q → Subsingleton (W.X q))
    (hproj : ∀ q : ℕ, q < t → Module.Projective Bᵐᵒᵖ (bimoduleOfLeft ψ hψ (W.X q)).carrier)
    (hsurj : Function.Surjective ε.1) (h0 : ∀ x, ε.1 x = 0 → ∃ y, (W.d 1 0).1 y = x)
    (hex : ∀ i j l : ℤ, 1 ≤ j → j + 1 = i → l + 1 = j → ∀ x, (W.d j l).1 x = 0 →
      ∃ y, (W.d i j).1 y = x) :
    BimoduleCutResolution G t where
  term q := bimoduleOfLeft ψ hψ (W.X q)
  d q := bimoduleMap ψ hψ (W.d ((q + 1 : ℕ) : ℤ) (q : ℤ))
  aug := bimoduleMap ψ hψ ε ≫ toBimodule ψ hψ hinv G
  surjective_aug := hsurj
  exact_aug x := ⟨h0 x, fun ⟨y, hy⟩ => hy ▸ congrArg (fun f => f.1 y) hW⟩
  exact q x := ⟨hex _ _ _ (by omega) (by omega) (by omega) x,
    fun ⟨y, hy⟩ => hy ▸ congrArg (fun f => f.1 y)
      (W.d_comp_d ((q + 1 + 1 : ℕ) : ℤ) ((q + 1 : ℕ) : ℤ) (q : ℤ))⟩
  subsingleton q hq := hsub q (Or.inr (by exact_mod_cast hq))
  projective := hproj

omit ε in
include ψ hψ hinv in
/-- **Every finite-dimensional bimodule has a resolution cut at any degree.** -/
theorem nonempty_bimoduleCutResolution [Module.Finite k B] (G : GradedBimodule 𝒜 ℬ ℤ)
    (hG : Module.Finite k (RestrictScalars k A G.carrier)) (t : ℕ) :
    Nonempty (BimoduleCutResolution G t) := by
  obtain ⟨W, ε, hW, -, hsub, hproj, hsurj, h0, hex⟩ :=
    exists_cutBimoduleResolution ψ hψ hinv G hG t
  exact ⟨.ofLeft ψ hψ hinv ε hW hsub hproj hsurj h0 hex⟩

end FloerLinks.Webster

end

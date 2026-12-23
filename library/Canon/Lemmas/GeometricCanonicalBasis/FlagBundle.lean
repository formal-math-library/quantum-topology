import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleFunctor
import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.FlagPairDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagRefinement
import Canon.Lemmas.GeometricCanonicalBasis.LocalBundle
import Canon.Lemmas.GeometricCanonicalBasis.ParitySplitting
import Canon.Lemmas.GeometricCanonicalBasis.PointHomology

/-!
# Leaving out steps of flags

We leave out steps of stable flags such that the representation is zero on the resulting quotient
`c`. The scheme of the finer flags is a bundle over that of the coarser ones, and its fibres are the
schemes of flags in `c`. If the cohomology of these schemes is that of a projective space, then the
direct image of the constant sheaf for the finer flags is a direct sum of shifts of that for the
coarser flags.

## Main results

* `exists_isPullback_of_no_arrows`: the scheme of flags in a representation that is zero.
* `nonempty_flagImage_iso`: the direct images of the constant sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {c : I → ℕ}
  {κ : Fin m → I → ℕ} {T : Scheme.{u}}

section NoArrows

variable (hc : ∀ a, c (inn a) = 0 ∨ c (out a) = 0)

include hc

/-- If at each arrow one of the two spaces is zero, any two matrices of an arrow are equal. -/
theorem eq_of_no_arrows {R : Type*} (a : Ω) (M N : Matrix (Fin (c (inn a))) (Fin (c (out a))) R) :
    M = N := by
  ext i j
  rcases hc a with h | h
  · exact (h ▸ i).elim0
  · exact (h ▸ j).elim0

/-- If no arrows act, all flags are stable. -/
theorem isStableFlag_of_no_arrows (x : T ⟶ repSpace out inn k c)
    (V : ∀ i, BundleFlag (c i) (fun r => κ r i) T) : IsStableFlag x V := by
  intro t r a v _
  rw [eq_of_no_arrows hc a ((pointMatrix x a).map _) 0, Matrix.zero_mulVec]
  exact zero_mem _

variable [Finite I]

/-- If no arrows act, the scheme of flags over `T` is the same for all morphisms from `T` to the
space of representations. -/
theorem exists_isPullback_of_no_arrows {P : Scheme.{u}} {f : P ⟶ T}
    {u : P ⟶ flagScheme out inn k c κ} {x : T ⟶ repSpace out inn k c}
    (sq : IsPullback u f (flagMap out inn k c κ) x) (y : T ⟶ repSpace out inn k c) :
    ∃ v, IsPullback v f (flagMap out inn k c κ) y := by
  obtain ⟨v, hv, hv'⟩ := (isStableFlag_of_no_arrows hc (f ≫ y) (flagPoint u)).exists_flagPoint_eq
  refine ⟨v, isPullback_of_existsUnique hv fun Z a b hab => ?_⟩
  obtain ⟨a', ha, ha'⟩ :=
    (isStableFlag_of_no_arrows hc (b ≫ x) (flagPoint a)).exists_flagPoint_eq
  have key (l : Z ⟶ P) (hl : l ≫ f = b) : l ≫ u = a' ↔ l ≫ v = a := by
    have h (i : I) : flagPoint (l ≫ v) i = flagPoint (l ≫ u) i := by
      rw [flagPoint_comp, flagPoint_comp, hv']
    refine ⟨fun h₁ => hom_flagScheme_ext ?_ fun i => ?_, fun h₁ =>
      hom_flagScheme_ext ?_ fun i => ?_⟩
    · rw [Category.assoc, hv, reassoc_of% hl, hab]
    · rw [h, h₁, ha']
    · rw [Category.assoc, sq.w, reassoc_of% hl, ha]
    · rw [← h, h₁, ha']
  refine ⟨sq.lift a' b ha, ⟨(key _ (sq.lift_snd _ _ _)).1 (sq.lift_fst _ _ _), sq.lift_snd _ _ _⟩,
    fun l hl => sq.hom_ext ?_ ?_⟩
  · rw [sq.lift_fst, (key l hl.2).2 hl.1]
  · rw [sq.lift_snd, hl.2]

end NoArrows

variable [Finite I] [Finite Ω] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] {a b : ℕ} {d : I → ℕ}
  {ν₁ : Fin a → I → ℕ} {ν₂ : Fin b → I → ℕ}

/-- **Direct images of the constant sheaf when steps of flags are left out.** -/
theorem nonempty_flagImage_iso (hℓ : (ℓ : k) ≠ 0)
    (hc : ∀ a, c (inn a) = 0 ∨ c (out a) = 0) (hκ : ∑ r, κ r = c)
    (hd : ∀ i, ∑ r, Fin.append ν₁ (Fin.append ![c] ν₂) r i = d i) {N : ℕ}
    (hN : ∀ n : ℤ, Module.finrank (PadicAlgCl ℓ) (AdicComplex.constant ℓ (Spec (.of k)) ⟶
      ((AdicComplex.pushforward ℓ (flagMap out inn k c κ ≫ (repSpace out inn k c ↘ _))).obj
        (AdicComplex.constant ℓ _))⟦n⟧) = Nat.card {j : Fin N // (2 * j : ℤ) = n}) :
    Nonempty (flagImage ℓ out inn k d (Fin.append ν₁ (Fin.append κ ν₂)) ≅ ⨁ fun j : Fin N =>
      (flagImage ℓ out inn k d (Fin.append ν₁ (Fin.append ![c] ν₂)))⟦(-(2 * j) : ℤ)⟧) := by
  obtain ⟨f, hf, hf'⟩ := exists_hom_merge out inn k d ν₁ ν₂ hκ
  have hloc := hf' (localBaseChanges (flagMap out inn k c κ)) (localBaseChanges_self _)
  have := isProper_flagMap out inn k d (Fin.append ν₁ (Fin.append ![c] ν₂))
  let y := flagMap out inn k d (Fin.append ν₁ (Fin.append ![c] ν₂)) ≫
    (repSpace out inn k d ↘ Spec (.of k))
  have : IsNoetherian (flagScheme out inn k d (Fin.append ν₁ (Fin.append ![c] ν₂))) :=
    isNoetherian_of_finiteType y
  have := irreducibleSpace_flagScheme out inn k hd
  have := isIso_repSpace_over (k := k) hc
  let s := repSpace out inn k c ↘ Spec (.of k)
  have hgood : IsGood ℓ k (flagMap out inn k c κ ≫ s) :=
    MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ (isGood_flagMap hℓ κ)
      (.of_isClosedImmersion s)
  have key (n : ℤ) : ∃ (J : Type (u + 1)) (_ : Finite J),
      Nat.card {j : Fin N // (2 * j : ℤ) = n} = Nat.card J ∧
        Nonempty ((Plus.homologyFunctor _ n).obj ((AdicComplex.pushforward ℓ f).obj
          (AdicComplex.constant ℓ _)) ≅ SheafOfModules.free J) := by
    obtain ⟨J, _, e, hJ⟩ := exists_homology_iso_free
      (hgood.isConstructible (𝟙 _) isConstructible_constant) n
    refine ⟨J, inferInstance, (hN n).symm.trans hJ, ?_⟩
    refine nonempty_homology_pushforward_iso_free hgood (𝟙 _) (fun x => ?_) e
    obtain ⟨V, X', j, j', f', u, v, hj, hx, s₁, s₂⟩ := hloc x
    obtain ⟨v', s₃⟩ := exists_isPullback_of_no_arrows hc s₂ (j ≫ y ≫ inv s)
    have s₄ : IsPullback (j ≫ y ≫ inv s) (𝟙 V) s (j ≫ y) := .of_vert_isIso ⟨by simp⟩
    exact ⟨V, X', j, j', f', v', j ≫ y, hj, hx, inferInstance, inferInstance, s₁,
      by simpa using s₃.paste_vert s₄⟩
  refine (nonempty_iso_biproduct_of_odd (AdicComplex.pushforward ℓ _)
    (fun m hm => hom_flagImage_eq_zero hℓ hd hm) N
    (K := (AdicComplex.pushforward ℓ f).obj (AdicComplex.constant ℓ _)) (fun j hj => ?_)
    fun i hi => ?_).map ((AdicComplex.pushforwardComp' hf).symm.app _ ≪≫ ·)
  · obtain ⟨J, _, hJ, ⟨e⟩⟩ := key (2 * j)
    have : Nat.card {x : Fin N // (2 * x : ℤ) = 2 * j} = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y => Subtype.ext (Fin.ext (by lia))⟩, ⟨⟨j, hj⟩, rfl⟩⟩
    obtain ⟨x⟩ := Finite.card_eq.1 (hJ.symm.trans (this.trans (Nat.card_unique (α := PUnit)).symm))
    exact ⟨e ≪≫ SheafOfModules.freeFunctor.mapIso x.toIso ≪≫ unitIsoFree.symm⟩
  · obtain ⟨J, _, hJ, ⟨e⟩⟩ := key i
    have : IsEmpty {x : Fin N // (2 * x : ℤ) = i} := ⟨fun x => hi x.1 x.1.2 x.2.symm⟩
    have : IsEmpty J := Finite.card_eq_zero_iff.1 (hJ.symm.trans Nat.card_of_isEmpty)
    exact (isZero_free J).of_iso e

end ComparisonTheorems.GeometricCanonicalBasis

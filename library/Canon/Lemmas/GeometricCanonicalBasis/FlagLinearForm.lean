import Canon.Lemmas.GeometricCanonicalBasis.FlagDual
import Canon.Lemmas.GeometricCanonicalBasis.LinearForm

/-!
# The pairing of representations for two orientations of a graph as a linear form

When the arrows of a set `A` are turned round, the matrices of these arrows for the two orientations
are paired by the trace of the product. For a representation with a stable flag this pairing is a
linear form on a bundle of affine spaces; it is zero exactly if the flag is stable for the new
orientation.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {m : ℕ}
  {ν : Fin m → I → ℕ} {A : Set Ω}

/-- The pairing of a matrix with a product of three matrices, as a pairing with the factor in the
middle. -/
theorem sum_mul_mul_mul {R J P Q K : Type*} [CommRing R] [Fintype J] [Fintype P] [Fintype Q]
    [Fintype K] (N : Matrix J K R) (G : Matrix J P R) (Z : Matrix P Q R) (G' : Matrix Q K R) :
    ∑ b : J × K, N b.1 b.2 * (G * Z * G') b.1 b.2 =
      ∑ p : P × Q, (G' * N.transpose * G) p.2 p.1 * Z p.1 p.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h₁ : (N.transpose * (G * Z * G')).trace = ∑ i, ∑ j, N i j * (G * Z * G') i j := by
    rw [Finset.sum_comm]
    rfl
  have h₂ : ((G' * N.transpose * G) * Z).trace =
      ∑ p, ∑ q, (G' * N.transpose * G) q p * Z p q := by
    rw [Finset.sum_comm]
    rfl
  rw [← h₁, ← h₂, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- A ring homomorphism maps an entry of a product of three matrices to the entry of the product of
the images. -/
theorem map_mul_mul_apply {R S J P Q K : Type*} [CommRing R] [CommRing S] [Fintype P] [Fintype Q]
    (φ : R →+* S) (M : Matrix J P R) (N : Matrix P Q R) (L : Matrix Q K R) (i : J) (j : K) :
    φ ((M * N * L) i j) = (M.map φ * N.map φ * L.map φ) i j := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]

/-- The pairing with block triangular matrices as a linear form in their entries. -/
theorem sum_mul_triangularMatrix {R : Type*} [CommRing R] [Fintype A]
    (c : ArrowIndex out inn ν A → R) (N : ∀ a : A, Matrix (Fin (d (inn a))) (Fin (d (out a))) R)
    (G : ∀ i, Matrix (Fin (d i)) (Σ r, Fin (ν r i)) R)
    (G' : ∀ i, Matrix (Σ r, Fin (ν r i)) (Fin (d i)) R) :
    ∑ b : ArrowEntry out inn d A, N b.1 b.2.1 b.2.2 *
      (G (inn b.1) * triangularMatrix c b.1 * G' (out b.1)) b.2.1 b.2.2 =
      ∑ p : ArrowIndex out inn ν A,
        (G' (out p.1) * (N p.1).transpose * G (inn p.1)) p.2.1.2 p.2.1.1 * c p := by
  have key (a : A) : ∑ b : Fin (d (inn a)) × Fin (d (out a)), N a b.1 b.2 *
      (G (inn a) * triangularMatrix c a * G' (out a)) b.1 b.2 =
      ∑ p : {p : (Σ r, Fin (ν r (inn a))) × (Σ r, Fin (ν r (out a))) // level p.2 ≤ level p.1},
        (G' (out a) * (N a).transpose * G (inn a)) p.1.2 p.1.1 * c ⟨a, p⟩ := by
    rw [sum_mul_mul_mul, ← Fintype.sum_subtype_add_sum_subtype fun p => level p.2 ≤ level p.1]
    have h₀ (p : {p : (Σ r, Fin (ν r (inn a))) × (Σ r, Fin (ν r (out a))) //
        ¬ level p.2 ≤ level p.1}) : triangularMatrix c a p.1.1 p.1.2 = 0 := dif_neg p.2
    have h₁ (p : {p : (Σ r, Fin (ν r (inn a))) × (Σ r, Fin (ν r (out a))) //
        level p.2 ≤ level p.1}) : triangularMatrix c a p.1.1 p.1.2 = c ⟨a, p⟩ := dif_pos p.2
    simp only [h₀, h₁, mul_zero, Finset.sum_const_zero, add_zero]
  refine (Fintype.sum_sigma' fun (a : A) (b : Fin (d (inn a)) × Fin (d (out a))) =>
    N a b.1 b.2 * (G (inn a) * triangularMatrix c a * G' (out a)) b.1 b.2).trans ?_
  rw [Finset.sum_congr rfl fun a _ => key a]
  exact (Fintype.sum_sigma' _).symm

variable [Finite I] [∀ a, Decidable (a ∈ A)]

variable (out inn k d ν A) in
/-- The matrices of the arrows in `A` of a representation with a stable flag, paired with the
coordinates of another such family of matrices. -/
noncomputable def flagPairing [Fintype A] :
    Γ(𝔸(ArrowEntry out inn d A; flagScheme out inn k d ν), ⊤) :=
  ∑ b : ArrowEntry out inn d A, AffineSpace.coord _ b *
    (𝔸(ArrowEntry out inn d A; flagScheme out inn k d ν) ↘ flagScheme out inn k d ν).appTop
      ((flagMap out inn k d ν).appTop (AffineSpace.coord _ ⟨b.1, b.2⟩))

/-- If no block of the flag lives at both ends of an arrow in `A`, the pairing is a linear form on
the matrices for `A`, and it vanishes where the flag is stable for the new orientation. -/
theorem isLinearForm_flagPairing [Fintype A]
    (hA : ∀ a ∈ A, ∀ r, ν r (inn a) = 0 ∨ ν r (out a) = 0) :
    IsLinearForm (AffineSpace.map (ArrowEntry out inn d A) (flagForget out inn k d ν
      (Subtype.val : {a // a ∉ A} → Ω))) (flagPairing out inn k d ν A)
        (reverseEntries out inn k d ν A) (Fintype.card (ArrowIndex out inn ν A)) where
  mono := inferInstance
  exists_chart h := by
    obtain ⟨U, hs, G, G', x, hG, hx, hM⟩ := exists_isPullback_flagForget (out := out) (inn := inn)
      (A := A) ((𝔸(ArrowEntry out inn d A; outerFlagScheme out inn k d ν A) ↘
        outerFlagScheme out inn k d ν A) h)
    let π := 𝔸(ArrowEntry out inn d A; outerFlagScheme out inn k d ν A) ↘
        outerFlagScheme out inn k d ν A
    let V := π ⁻¹ᵁ U
    let r : V.toScheme ⟶ U := π ∣_ U
    have hr : r ≫ U.ι = V.ι ≫ π := morphismRestrict_ι _ _
    let φ (p : ArrowIndex out inn ν A) : Γ(V, ⊤) := ((G' (out p.1)).map r.appTop *
      (pointMatrix (V.ι ≫ repExtend (flagMap _ _ k d ν)) p.1).transpose *
        (G (inn p.1)).map r.appTop) p.2.1.2 p.2.1.1
    have hφ {T : Scheme.{u}} (t : T ⟶ V) (p : ArrowIndex out inn ν A) : t.appTop (φ p) =
        ((G' (out p.1)).map (t ≫ r).appTop * ((pointMatrix (V.ι ≫ repExtend (flagMap _ _ k d ν))
          p.1).map t.appTop).transpose * (G (inn p.1)).map (t ≫ r).appTop) p.2.1.2 p.2.1.1 :=
      map_mul_mul_apply t.appTop.hom _ _ _ _ _
    have h₁ := (AffineSpace.isPullback_map (n := ArrowIndex out inn ν A) r).paste_horiz hx
    rw [hr] at h₁
    have h₂ := (AffineSpace.isPullback_map (n := ArrowEntry out inn d A) (flagForget out inn k d ν
      (Subtype.val : {a // a ∉ A} → Ω))).flip
    refine ⟨V, hs, ArrowIndex out inn ν A, inferInstance, _, φ, rfl, h₁.of_right' h₂, ?_, ?_⟩
    · have hL := h₂.lift_fst _ _ (by rw [h₁.w, Category.assoc])
      have hL' := h₂.lift_snd _ _ (by rw [h₁.w, Category.assoc])
      generalize h₂.lift _ _ _ = L at hL hL' ⊢
      let q := 𝔸(ArrowIndex out inn ν A; V) ↘ V.toScheme
      obtain ⟨N, hN⟩ : ∃ N : ∀ a : A, Matrix (Fin (d (inn a))) (Fin (d (out a)))
          Γ(𝔸(ArrowIndex out inn ν A; V), ⊤), ∀ a,
            N a = (pointMatrix (V.ι ≫ repExtend (flagMap _ _ k d ν)) a.1).map q.appTop :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨Gq, hGq⟩ : ∃ Gq : ∀ i, Matrix (Fin (d i)) (Σ r, Fin (ν r i))
          Γ(𝔸(ArrowIndex out inn ν A; V), ⊤), ∀ i, Gq i = (G i).map (q ≫ r).appTop :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨Gq', hGq'⟩ : ∃ Gq' : ∀ i, Matrix (Σ r, Fin (ν r i)) (Fin (d i))
          Γ(𝔸(ArrowIndex out inn ν A; V), ⊤), ∀ i, Gq' i = (G' i).map (q ≫ r).appTop :=
        ⟨_, fun _ => rfl⟩
      let c : ArrowIndex out inn ν A → Γ(𝔸(ArrowIndex out inn ν A; V), ⊤) := AffineSpace.coord _
      have h₁ (b : ArrowEntry out inn d A) :
          L.appTop (AffineSpace.coord _ b) = N b.1 b.2.1 b.2.2 := by
        have e := congrArg (fun g => g.appTop.hom (AffineSpace.coord _ b)) hL'
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at e
        rw [AffineSpace.map_appTop_coord] at e
        rw [hN, e, ← repExtend_appTop_coord (flagMap _ _ k d ν), pointMatrix_comp]
        rfl
      have h₂ (b : ArrowEntry out inn d A) : L.appTop
          ((𝔸(ArrowEntry out inn d A; flagScheme out inn k d ν) ↘ flagScheme out inn k d ν).appTop
            ((flagMap out inn k d ν).appTop (AffineSpace.coord _ ⟨b.1, b.2⟩))) =
          (Gq (inn b.1) * triangularMatrix c b.1 * Gq' (out b.1)) b.2.1 b.2.2 := by
        have e := congrArg (fun g => (pointMatrix (g ≫ flagMap out inn k d ν) b.1) b.2.1 b.2.2) hL
        simp only [Category.assoc] at e
        rw [pointMatrix_comp L, pointMatrix_comp (AffineSpace.map _ r), hM, Matrix.map_apply,
          Matrix.map_apply, map_mul_mul_apply] at e
        refine Eq.trans ?_ (e.trans ?_)
        · rw [pointMatrix_comp]
          rfl
        · have e₁ {I J : Type} (M : Matrix I J Γ(U, ⊤)) : (M.map (𝔸(ArrowIndex out inn ν A; U) ↘
              U.toScheme).appTop).map (AffineSpace.map (ArrowIndex out inn ν A) r).appTop =
              M.map (q ≫ r).appTop := by
            rw [Matrix.map_map, ← AffineSpace.map_over, Scheme.Hom.comp_appTop]
            rfl
          have e₂ : (AffineSpace.map (ArrowIndex out inn ν A) r).appTop.hom ∘ AffineSpace.coord _ =
              c := funext fun p => AffineSpace.map_appTop_coord _ _
          rw [hGq, hGq', ← e₁, ← e₁, ← e₂, triangularMatrix_comp]
      have h₃ (p : ArrowIndex out inn ν A) : q.appTop (φ p) =
          (Gq' (out p.1) * (N p.1).transpose * Gq (inn p.1)) p.2.1.2 p.2.1.1 := by
        rw [hGq, hGq', hN, hφ]
      rw [flagPairing, map_sum]
      simp only [map_mul, h₁, h₂]
      refine (sum_mul_triangularMatrix c N Gq Gq').trans ?_
      simp only [← h₃]
      rfl
    · intro T t
      have ht : (t ≫ r) ≫ U.ι = (t ≫ V.ι) ≫ π := by rw [Category.assoc, hr, Category.assoc]
      have hG₁ (i : I) := (hG i).pullback (t ≫ r)
      simp only [← flagPoint_comp, ht] at hG₁
      rw [exists_comp_reverseEntries_iff rfl]
      simp only [hφ, ← pointMatrix_comp, ← Category.assoc]
      refine ⟨fun H p => ((hG₁ _).mapsTo_iff (hG₁ _)).1 (H p.1) _ _
        (lt_of_le_of_ne p.2.2 fun e => ?_), fun H a => ?_⟩
      · have e' : p.2.1.2.1 = p.2.1.1.1 := Fin.ext e
        rcases hA p.1 p.1.2 p.2.1.1.1 with h | h
        · exact (h ▸ p.2.1.1.2).elim0
        · exact (h ▸ e' ▸ p.2.1.2.2).elim0
      · rw [(hG₁ _).mapsTo_iff (hG₁ _)]
        exact fun p q hpq => H ⟨a, (q, p), hpq.le⟩

end ComparisonTheorems.GeometricCanonicalBasis

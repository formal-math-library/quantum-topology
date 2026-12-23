import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OddForm

/-!
# Forms that extend to perfect ones

Let a module over the Laurent polynomials in two variables have a hermitian form and a semilinear
map, which extend to a perfect form over every principal ideal domain with the same fractions. Let
some elements have, up to multiples of four, the products of a symplectic basis with each other, and
the products zero with their images under the semilinear map. If they and their images generate the
module up to multiples, then the Arf invariant of the halves of their products is zero.

## Main definitions

* `HandleCalculus.Gompf.HandleForm`: a module with such a form, a semilinear map and elements.

## Main results

* `HandleCalculus.Gompf.exists_ring_forall_handleForm`: the theorem, with the ring that it needs.
-/

open Function Submodule

universe u v

namespace HandleCalculus.Gompf

/-- **A hermitian form with the classes of the curves of some handles.**  Here `τ` and `σ` are
involutions of the ring `S`. Two curves belong to each handle `i`. The map `deck`, whose square is
the multiplication by `c`, exchanges the handles with others. -/
structure HandleForm {S : Type} [CommRing S] (c : S) (τ σ : S ≃+* S) (ι : Type u) (L : Type v)
    [AddCommGroup L] [Module S L] where
  /-- The form. -/
  form : L →ₗ[S] L →ₛₗ[(τ : S →+* S)] S
  /-- The deck transformation. -/
  deck : L →ₛₗ[(σ : S →+* S)] L
  /-- The classes of the curves. -/
  cls : ι ⊕ ι → L
  /-- The quarters of the squares of the classes. -/
  quarter : ι ⊕ ι → S
  form_symm : ∀ z w, τ (form z w) = form w z
  form_deck : ∀ z w, τ (form z (deck w)) = c * σ (form w (deck z))
  form_self : ∀ i, form (cls i) (cls i) = 4 * quarter i
  four_dvd : ∀ i j, i.elim id id ≠ j.elim id id → 4 ∣ form (cls i) (cls j)
  exists_eq_two_mul : ∀ i, ∃ n b, form (cls (.inl i)) (cls (.inr i)) = 2 * n ∧ 2 ∣ n * b - 1
  four_dvd_deck : ∀ i j, 4 ∣ form (cls i) (deck (cls j))
  /-- Over a principal ideal domain with the same fractions there is a perfect form, in which the
  curves and their images generate the module up to multiples. -/
  exists_extension : ∀ {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (φ : S →+* R)
    (τ' σ' : R ≃+* R), IsUnit (2 : R) → Injective φ → (∀ r, ∃ a s, s ≠ 0 ∧ φ s * r = φ a) →
    (∀ a, τ' (φ a) = φ (τ a)) → (∀ a, σ' (φ a) = φ (σ a)) →
    ∃ (K : Type v) (_ : AddCommGroup K) (_ : Module R K) (_ : Module.Finite R K)
      (H : K →ₗ[R] K →ₛₗ[(τ' : R →+* R)] R) (Y : K →ₛₗ[(σ' : R →+* R)] K) (μ : L → K),
      (∀ f : K →ₗ[R] R, ∃ z, ∀ w, H w z = f w) ∧ (∀ z : K, Y (Y z) = φ c • z) ∧
      (∀ z w : K, H (Y z) (Y w) = σ' (H z w)) ∧ (∀ z w, H (μ z) (μ w) = φ (form z w)) ∧
      (∀ z, Y (μ z) = μ (deck z)) ∧ ∀ z : K, ∃ r : R, r ≠ 0 ∧
        r • z ∈ span R (Set.range (μ ∘ Sum.elim cls (deck ∘ cls)))

/-- **Forms that extend to perfect ones.** -/
theorem exists_ring_forall_handleForm : ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S)
    (_ : IsNoetherianRing S) (_ : CharZero S) (t c : Sˣ) (τ σ : S ≃+* S) (ε : S →+* ZMod 2),
    τ t = t⁻¹ ∧ τ c = c⁻¹ ∧ σ t = -t ∧ σ c = c ∧ (∀ a, τ (τ a) = a) ∧ (∀ a, σ (σ a) = a) ∧
      (∀ a, τ (σ a) = σ (τ a)) ∧ (∀ a, ε (τ a) = ε a) ∧ (∀ a, 2 ∣ σ a - a) ∧
      ∀ {ι : Type u} [Fintype ι] {L : Type v} [AddCommGroup L] [Module S L]
        (F : HandleForm (c : S) τ σ ι L),
        ∑ i, ε (F.quarter (.inl i)) * ε (F.quarter (.inr i)) = 0 := by
  classical
  obtain ⟨S, _, _, _, _, t, c, τ, σ, ε, ht, hc, hσt, hσc, hττ, hσσ, hτσ, hε, -, hσ2, key⟩ :=
    exists_ring_sum_mul_eq_zero.{u, v}
  refine ⟨S, _, ‹_›, ‹_›, ‹_›, t, c, τ, σ, ε, ht, hc, hσt, hσc, hττ, hσσ, hτσ, hε, hσ2, ?_⟩
  rintro ι _ L _ _ ⟨h, y, x, k, hs, hsy, hk, hne, hlr, hy, hR⟩
  have h2 : (2 : S) ≠ 0 := two_ne_zero
  have h4 : (4 : S) = 2 * 2 := by norm_num
  have h42 : ∀ {a : S}, 4 ∣ a → ∃ b, a = 2 * b ∧ 2 ∣ b := by
    rintro _ ⟨b, rfl⟩
    exact ⟨2 * b, by rw [h4, mul_assoc], dvd_mul_right 2 b⟩
  have hτ2 : ∀ {a b : S}, a = 2 * b → τ a = 2 * τ b := fun h => by rw [h, map_mul, map_ofNat]
  have hk' : ∀ i, h (x i) (x i) = 2 * (2 * k i) := fun i => by rw [hk, h4, mul_assoc]
  -- the halves of the products
  have hA : ∀ i j, ∃ a, h (x i) (x j) = 2 * a := fun i j => by
    by_cases hij : i.elim id id = j.elim id id
    · rcases i with i | i <;> rcases j with j | j <;> obtain rfl : i = j := hij
      · exact ⟨_, hk' _⟩
      · exact (hlr i).imp fun n ⟨_, hn, _⟩ => hn
      · obtain ⟨n, -, hn, -⟩ := hlr i
        exact ⟨τ n, by rw [← hs, hτ2 hn]⟩
      · exact ⟨_, hk' _⟩
    · exact (h42 (hne i j hij)).imp fun _ h => h.1
  choose A hA using hA
  choose B hB hB2 using fun i j => h42 (hy i j)
  have hA' : ∀ {i j b}, h (x i) (x j) = 2 * b → A i j = b := fun h =>
    mul_left_cancel₀ h2 ((hA _ _).symm.trans h)
  have hA4 : ∀ i j, i.elim id id ≠ j.elim id id → 2 ∣ A i j := fun i j hij => by
    obtain ⟨b, hb, hb2⟩ := h42 (hne i j hij)
    exact hA' hb ▸ hb2
  have hA1 : ∀ i j, τ (A i j) = A j i := fun i j => (hA' (by rw [← hs, hτ2 (hA _ _)])).symm
  have hB1 : ∀ i j, τ (B i j) = c * σ (B j i) := fun i j => mul_left_cancel₀ h2 <| by
    rw [← hτ2 (hB i j), hsy, hB, map_mul, map_ofNat, mul_left_comm]
  have hAk : ∀ i, 2 ∣ A i i := fun i => hA' (hk' i) ▸ dvd_mul_right 2 _
  obtain ⟨R, _, _, _, φ, τ', σ', hR2, hφ, hφR, hτ', hσ', H'⟩ := key A B (k ∘ .inl) (k ∘ .inr) hA1
    hB1 (fun i => hA' (hk' _)) (fun i => hA' (hk' _))
    (fun i j => (eq_or_ne i j).elim (fun h => h ▸ hAk _) (hA4 (.inl i) (.inl j)))
    (fun i j => (eq_or_ne i j).elim (fun h => h ▸ hAk _) (hA4 (.inr i) (.inr j)))
    (fun i => (hlr i).elim fun n ⟨b, hn, hb⟩ => ⟨b, hA' hn ▸ hb⟩)
    (fun i j => hA4 (.inl i) (.inr j)) hB2
  obtain ⟨K, _, _, _, H, Y, μ, hp, hYY, hHY, hHμ, hYμ, hspan⟩ := hR φ τ' σ' hR2 hφ hφR hτ' hσ'
  refine H' H Y (μ ∘ x) hp hYY hHY (fun i j => ?_) (fun i j => ?_) fun z => ?_
  · rw [comp_apply, comp_apply, hHμ, hA]
  · rw [comp_apply, comp_apply, hYμ, hHμ, hB]
  · rw [show Sum.elim (μ ∘ x) (Y ∘ μ ∘ x) = μ ∘ Sum.elim x (y ∘ x) by
      rw [Sum.comp_elim]
      exact congrArg (Sum.elim _) (funext fun i => hYμ _)]
    exact hspan z

end HandleCalculus.Gompf

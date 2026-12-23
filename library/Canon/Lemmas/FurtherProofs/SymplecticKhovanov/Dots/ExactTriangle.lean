/-
The exact triangle of a complex with two parts.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Cohomology

/-!
# The exact triangle of a complex with two parts

If the differential of a complex and its operators go from one part to another or stay in the parts,
the cohomologies of the parts and of the whole form an exact triangle that commutes with the
operators.

## Main results

* `SeidelSmith.DottedSpace.isTriangle_of_parts`: the triangle.
-/

open Function Module

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

namespace DottedSpace

variable {F : Type} [Field F] {M M₀ M₁ : Type*} [AddCommGroup M] [Module F M] [AddCommGroup M₀]
  [Module F M₀] [AddCommGroup M₁] [Module F M₁]

/-- **The exact triangle of a complex with two parts.**  The differential and the operators go from
the part `M₀` to the part `M₁` or stay in the parts. -/
theorem isTriangle_of_parts {U V W : DottedSpace F} {C₀ : ℤ → Submodule F M₀} {d₀ : M₀ →ₗ[F] M₀}
    {q₀ : M₀ →ₗ[F] U.carrier} (hU : U.IsClassMap C₀ d₀ q₀) {C₁ : ℤ → Submodule F M₁}
    {d₁ : M₁ →ₗ[F] M₁} {q₁ : M₁ →ₗ[F] V.carrier} (hV : V.IsClassMap C₁ d₁ q₁)
    {C : ℤ → Submodule F M} {d : M →ₗ[F] M} {q : M →ₗ[F] W.carrier} (hW : W.IsClassMap C d q)
    (i : M₁ →ₗ[F] M) (t : M →ₗ[F] M₁) (s : M₀ →ₗ[F] M) (p : M →ₗ[F] M₀)
    (hti : ∀ x, t (i x) = x) (hps : ∀ x, p (s x) = x) (hpi : ∀ x, p (i x) = 0)
    (hsum : ∀ x, i (t x) + s (p x) = x) (hiC : ∀ k, ∀ x ∈ C₁ k, i x ∈ C k)
    (htC : ∀ k, ∀ x ∈ C k, t x ∈ C₁ k) (hsC : ∀ k, ∀ x ∈ C₀ k, s x ∈ C k)
    (hpC : ∀ k, ∀ x ∈ C k, p x ∈ C₀ k) (hdC : ∀ k, ∀ x ∈ C k, d x ∈ C (k + 1))
    (hdd : ∀ x, d (d x) = 0) (hdi : ∀ x, d (i x) = i (d₁ x)) (hpd : ∀ x, p (d x) = d₀ (p x))
    (hX : ∀ n, ∃ X₀ X₁ X, U.IsDot d₀ q₀ n X₀ ∧ V.IsDot d₁ q₁ n X₁ ∧ W.IsDot d q n X ∧
      (∀ x, X (d x) = d (X x)) ∧ (∀ x, X (i x) = i (X₁ x)) ∧ ∀ x, p (X x) = X₀ (p x)) :
    U.IsTriangle V W := by
  have hi : Injective i := LeftInverse.injective hti
  have hds : ∀ z, i (t (d (s z))) + s (d₀ z) = d (s z) := fun z => by
    conv_rhs => rw [← hsum (d (s z)), hpd, hps]
  have hdt : ∀ w, d₁ (t w) + t (d (s (p w))) = t (d w) := fun w => by
    conv_rhs => rw [← hsum w, map_add, map_add, hdi, hti]
  have hc : ∀ z, d₁ (t (d (s z))) = - t (d (s (d₀ z))) := fun z => by
    have h := hdt (d (s z))
    rw [hdd, map_zero, hpd, hps] at h
    exact eq_neg_of_add_eq_zero_left h
  have hq : ∀ x, q (d x) = 0 := fun x => (hW.eq_zero_iff _ (hdd x)).2 ⟨x, rfl⟩
  have hq₀ : ∀ x, q₀ (d₀ x) = 0 := fun x => (hU.eq_zero_iff _ (by
    rw [← hps x, ← hpd, ← hpd, hdd, map_zero])).2 ⟨x, rfl⟩
  have hq₁ : ∀ x, q₁ (d₁ x) = 0 := fun x => (hV.eq_zero_iff _ (hi (by
    rw [← hdi, ← hdi, hdd, map_zero]))).2 ⟨x, rfl⟩
  obtain ⟨f, hf, hfC, hfX⟩ := hU.exists_map (s := 1) hV (t ∘ₗ d ∘ₗ s)
    (fun z hz => by simp [hc, hz]) (fun z => ⟨-t (d (s z)), by simp [hc]⟩)
    (fun k z hz => htC _ _ (hdC _ _ (hsC _ _ hz))) fun n => by
      obtain ⟨X₀, X₁, X, h₀, h₁, -, hXd, hXi, hpX⟩ := hX n
      refine ⟨X₀, X₁, h₀, h₁, fun z hz => ⟨-t (X (s z)), ?_⟩⟩
      have h1 := hdt (X (s z))
      have h2 := hds z
      rw [hz, map_zero, add_zero] at h2
      rw [← hXd, ← h2, hXi, hti, hpX, hps] at h1
      simp only [LinearMap.comp_apply, map_neg]
      rw [← h1]
      abel
  obtain ⟨g, hg, hgC, hgX⟩ := hV.exists_map (s := 0) hW i (fun z hz => by rw [hdi, hz, map_zero])
    (fun z => ⟨i z, hdi z⟩) (fun k z hz => by simpa using hiC k z hz) fun n => by
      obtain ⟨X₀, X₁, X, -, h₁, h, -, hXi, -⟩ := hX n
      exact ⟨X₁, X, h₁, h, fun z _ => by simp [hXi]⟩
  obtain ⟨h, hh, hhC, hhX⟩ := hW.exists_map (s := 0) hU p (fun z hz => by rw [← hpd, hz, map_zero])
    (fun z => ⟨p z, (hpd z).symm⟩) (fun k z hz => by simpa using hpC k z hz) fun n => by
      obtain ⟨X₀, X₁, X, h₀, -, h, -, -, hpX⟩ := hX n
      exact ⟨X, X₀, h, h₀, fun z _ => by simp [hpX]⟩
  simp only [LinearMap.comp_apply] at hf
  refine ⟨f, g, h, ⟨le_antisymm ?_ fun v hv => ?_, le_antisymm ?_ fun w hw => ?_,
    le_antisymm ?_ fun u hu => ?_⟩, fun k => ⟨hfC k, by simpa using hgC k, by simpa using hhC k⟩,
    fun n => ⟨hfX n, hgX n, hhX n⟩⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hU.exists_cycle u
    have h2 := hds z
    rw [hz, map_zero, add_zero] at h2
    rw [LinearMap.mem_ker, hf z hz, hg _ (by rw [hc, hz, map_zero, map_zero, map_zero, neg_zero]),
      h2, hq]
  · obtain ⟨x, hx, rfl⟩ := hV.exists_cycle v
    rw [LinearMap.mem_ker, hg x hx] at hv
    obtain ⟨w, hw⟩ := (hW.eq_zero_iff _ (by rw [hdi, hx, map_zero])).1 hv
    have h1 : d₀ (p w) = 0 := by rw [← hpd, hw, hpi]
    have h2 := hdt w
    rw [hw, hti] at h2
    exact ⟨q₀ (p w), by rw [hf _ h1, ← h2, map_add, hq₁, zero_add]⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hV.exists_cycle v
    rw [LinearMap.mem_ker, hg x hx, hh _ (by rw [hdi, hx, map_zero]), hpi, map_zero]
  · obtain ⟨w, hdw, rfl⟩ := hW.exists_cycle w
    rw [LinearMap.mem_ker, hh w hdw] at hw
    obtain ⟨z, hz⟩ := (hU.eq_zero_iff _ (by rw [← hpd, hdw, map_zero])).1 hw
    have h1 : i (t (w - d (s z))) = w - d (s z) := by
      conv_rhs => rw [← hsum (w - d (s z))]
      rw [map_sub p, hpd, hps, hz, sub_self, map_zero, add_zero]
    refine ⟨q₁ (t (w - d (s z))), ?_⟩
    rw [hg _ (hi (by rw [← hdi, h1, map_sub, hdw, hdd, sub_zero, map_zero])), h1, map_sub, hq,
      sub_zero]
  · rintro _ ⟨w, rfl⟩
    obtain ⟨w, hdw, rfl⟩ := hW.exists_cycle w
    have h1 := hdt w
    rw [hdw, map_zero] at h1
    rw [LinearMap.mem_ker, hh w hdw, hf _ (by rw [← hpd, hdw, map_zero]),
      eq_neg_of_add_eq_zero_right h1, map_neg, hq₁, neg_zero]
  · obtain ⟨z, hz, rfl⟩ := hU.exists_cycle u
    rw [LinearMap.mem_ker, hf z hz] at hu
    obtain ⟨x, hx⟩ := (hV.eq_zero_iff _ (by
      rw [hc, hz, map_zero, map_zero, map_zero, neg_zero])).1 hu
    have h2 := hds z
    rw [hz, map_zero, add_zero, ← hx, ← hdi] at h2
    refine ⟨q (s z - i x), ?_⟩
    rw [hh _ (by rw [map_sub, ← h2, sub_self]), map_sub, hps, hpi, sub_zero]

end DottedSpace

end SeidelSmith

/-
Composition of local maps, homotopy equivalences and homotopic involutions.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.LocalMap

/-!
# Sources of local maps

Local maps compose.  A homotopy equivalence over `F[U]` that commutes with the maps `ι` up to a
homotopy is a local map, and so is the identity between two homotopic maps `ι`: homotopic
involutions have the same correction terms.

## Main results

* `HeegaardFloer.Involutive.LocalMap.IsLocalMap.comp`: composition.
* `HeegaardFloer.Involutive.LocalMap.IsLocalMap.of_homotopyEquiv`: homotopy equivalences.
* `HeegaardFloer.Involutive.LocalMap.IsLocalMap.of_homotopic`: homotopic maps `ι`.
* `HeegaardFloer.Involutive.LocalMap.lowerCorrectionTerm_congr`,
  `HeegaardFloer.Involutive.LocalMap.upperCorrectionTerm_congr`: homotopic maps `ι` have the same
  correction terms.
* `HeegaardFloer.Involutive.LocalMap.correctionTerm_iff`: invariance of the correction term under
  maps both ways.
-/

open scoped Polynomial
open Polynomial HeegaardFloer.PolynomialHomology
open KnotFloer (IsHomogeneous)

namespace HeegaardFloer.Involutive.LocalMap

open Cone

variable {B B' B'' : Type*}
  {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  {U'' δ'' ι'' : Module.End (ZMod 2) (B'' →₀ ZMod 2)}
  {gr : B → ℤ} {gr' : B' → ℤ} {gr'' : B'' → ℤ} {s t : ℤ}

/-- The degree of a composition is the sum of the degrees. -/
theorem isHomogeneous_comp {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)} (hf : IsHomogeneous gr gr' s f)
    (hg : IsHomogeneous gr' gr'' t g) : IsHomogeneous gr gr'' (s + t) (g ∘ₗ f) := by
  intro p q hq
  have h := map_mem_supported hg (map_mem_supported hf
    (Finsupp.single_mem_supported (ZMod 2) (1 : ZMod 2) (show p ∈ {b | gr b = gr p} from rfl))) hq
  rw [Set.mem_ofPred_eq] at h
  omega

/-- The sum of two maps of one degree has that degree. -/
theorem isHomogeneous_add {f g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hf : IsHomogeneous gr gr' s f) (hg : IsHomogeneous gr gr' s g) :
    IsHomogeneous gr gr' s (f + g) := by
  classical
  intro p q hq
  rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
  exacts [hf p q h, hg p q h]

/-- The identity has degree zero, and the zero map every degree. -/
theorem isHomogeneous_id (gr : B → ℤ) :
    IsHomogeneous gr gr 0 (LinearMap.id : (B →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)) := by
  classical
  intro p q hq
  rw [LinearMap.id_apply] at hq
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hq), add_zero]

/-- Local maps compose. -/
theorem IsLocalMap.comp {f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {f' K' : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
    (h : IsLocalMap U δ ι gr U' δ' ι' gr' s f K)
    (h' : IsLocalMap U' δ' ι' gr' U'' δ'' ι'' gr'' t f' K') (hU'' : Commute U'' δ'') :
    IsLocalMap U δ ι gr U'' δ'' ι'' gr'' (s + t) (f' ∘ₗ f) (f' ∘ₗ K + K' ∘ₗ f) where
  map_U v := by simp [h.map_U, h'.map_U]
  homotopy_U v := by simp [h.map_U, h'.map_U, h.homotopy_U, h'.homotopy_U]
  map_δ v := by simp [h.map_δ, h'.map_δ]
  homotopy v := by
    have e := congrArg f' (h.homotopy v)
    have e' := h'.homotopy (f v)
    have e₂ := ZModModule.add_self (f' (ι' (f v)))
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, h'.map_δ, h.map_δ] at e e' ⊢
    linear_combination (norm := abel) e + e' - e₂
  homogeneous := isHomogeneous_comp h.homogeneous h'.homogeneous
  homogeneous_homotopy := isHomogeneous_add
    (by simpa [add_right_comm] using isHomogeneous_comp h.homogeneous_homotopy h'.homogeneous)
    (by simpa [add_assoc] using isHomogeneous_comp h.homogeneous h'.homogeneous_homotopy)
  injective x hx n hn := by
    obtain ⟨m, hm⟩ := h'.injective (f x) (by rw [← h.map_δ, hx, map_zero]) n hn
    exact h.injective x hx m hm
  surjective x'' hx'' := by
    obtain ⟨m, x', hx', hm⟩ := h'.surjective x'' hx''
    obtain ⟨i, x, hx, hi⟩ := h.surjective x' hx'
    obtain ⟨e, he⟩ := hm
    obtain ⟨e', he'⟩ := hi
    refine ⟨i + m, x, hx, (U'' ^ i) e + f' e', ?_⟩
    rw [map_add, ← pow_comm hU'' i, he, ← h'.map_δ, he', map_sub, map_sub, map_pow h'.map_U,
      pow_add, Module.End.mul_apply, LinearMap.comp_apply]
    abel

/-- A homotopy equivalence over `F[U]` that commutes with the maps `ι` up to homotopy is a local
map. -/
theorem IsLocalMap.of_homotopyEquiv {f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} {H : Module.End (ZMod 2) (B →₀ ZMod 2)}
    {H' : Module.End (ZMod 2) (B' →₀ ZMod 2)} (hU : Commute U δ)
    (hfU : ∀ v, f (U v) = U' (f v)) (hKU : ∀ v, K (U v) = U' (K v))
    (hfδ : ∀ v, f (δ v) = δ' (f v)) (hgU : ∀ v, g (U' v) = U (g v))
    (hgδ : ∀ v, g (δ' v) = δ (g v))
    (hK : ∀ v, f (ι v) + ι' (f v) = δ' (K v) + K (δ v))
    (hf : IsHomogeneous gr gr' s f) (hKh : IsHomogeneous gr gr' (s + 1) K)
    (hgf : ∀ v, g (f v) + v = δ (H v) + H (δ v))
    (hfg : ∀ v, f (g v) + v = δ' (H' v) + H' (δ' v)) :
    IsLocalMap U δ ι gr U' δ' ι' gr' s f K where
  map_U := hfU
  homotopy_U := hKU
  map_δ := hfδ
  homotopy := hK
  homogeneous := hf
  homogeneous_homotopy := hKh
  injective x hx n hn := by
    refine ⟨n, ?_⟩
    have h := map_mem_range hgδ hn
    rw [map_pow hgU] at h
    have hgx : g (f x) + x ∈ LinearMap.range δ := ⟨H x, by rw [hgf, hx, map_zero, add_zero]⟩
    have h' := pow_apply_mem_range hU n hgx
    rw [map_add] at h'
    exact (Submodule.add_mem_iff_right _ h).1 h'
  surjective x' hx' := by
    refine ⟨0, g x', by rw [← hgδ, hx', map_zero], H' x', ?_⟩
    rw [pow_zero, Module.End.one_apply, ZModModule.sub_eq_add, add_comm x', hfg, hx', map_zero,
      add_zero]

/-- The identity is a local map between homotopic maps `ι`. -/
theorem IsLocalMap.of_homotopic {ι₂ K : Module.End (ZMod 2) (B →₀ ZMod 2)}
    (hKU : ∀ v, K (U v) = U (K v)) (hKh : IsHomogeneous gr gr 1 K)
    (hK : ∀ v, ι v + ι₂ v = δ (K v) + K (δ v)) :
    IsLocalMap U δ ι gr U δ ι₂ gr 0 LinearMap.id K where
  map_U _ := rfl
  homotopy_U := hKU
  map_δ _ := rfl
  homotopy := hK
  homogeneous := isHomogeneous_id gr
  homogeneous_homotopy := by simpa using hKh
  injective _ _ n hn := ⟨n, hn⟩
  surjective x hx := ⟨0, x, hx, 0, by simp⟩

/-- Homotopic maps `ι` have the same lower correction term. -/
theorem lowerCorrectionTerm_congr {ι₂ K : Module.End (ZMod 2) (B →₀ ZMod 2)} (hU : Commute U δ)
    (hιU : Commute U ι) (hιU₂ : Commute U ι₂) (hιδ : ι * δ = δ * ι) (hιδ₂ : ι₂ * δ = δ * ι₂)
    (hδ : δ * δ = 0) (hKU : ∀ v, K (U v) = U (K v)) (hKh : IsHomogeneous gr gr 1 K)
    (hK : ∀ v, ι v + ι₂ v = δ (K v) + K (δ v)) (c d : ℚ) :
    IsLowerCorrectionTerm U δ gr ι c d ↔ IsLowerCorrectionTerm U δ gr ι₂ c d :=
  lowerCorrectionTerm_iff hU hU hιU hιU₂ hιδ hιδ₂ hδ hδ (IsLocalMap.of_homotopic hKU hKh hK)
    (g := LinearMap.id) (L := K)
    ((neg_zero (G := ℤ)).symm ▸
      IsLocalMap.of_homotopic hKU hKh fun v => (add_comm _ _).trans (hK v)) (by simp)

/-- Homotopic maps `ι` have the same upper correction term. -/
theorem upperCorrectionTerm_congr {ι₂ K : Module.End (ZMod 2) (B →₀ ZMod 2)} (hU : Commute U δ)
    (hιU : Commute U ι) (hιU₂ : Commute U ι₂) (hιδ : ι * δ = δ * ι) (hιδ₂ : ι₂ * δ = δ * ι₂)
    (hδ : δ * δ = 0) (hKU : ∀ v, K (U v) = U (K v)) (hKh : IsHomogeneous gr gr 1 K)
    (hK : ∀ v, ι v + ι₂ v = δ (K v) + K (δ v)) (c d : ℚ) :
    IsUpperCorrectionTerm U δ gr ι c d ↔ IsUpperCorrectionTerm U δ gr ι₂ c d :=
  upperCorrectionTerm_iff hU hU hιU hιU₂ hιδ hιδ₂ hδ hδ (IsLocalMap.of_homotopic hKU hKh hK)
    (g := LinearMap.id) (L := K)
    ((neg_zero (G := ℤ)).symm ▸
      IsLocalMap.of_homotopic hKU hKh fun v => (add_comm _ _).trans (hK v)) (by simp)

/-- With maps of opposite degrees in both directions, injective on homology up to torsion, the
correction terms agree, for shifts that differ by the degree. -/
theorem correctionTerm_iff {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} (hU : Commute U δ) (hU' : Commute U' δ')
    (hfU : ∀ v, f (U v) = U' (f v)) (hfδ : ∀ v, f (δ v) = δ' (f v))
    (hgU : ∀ v, g (U' v) = U (g v)) (hgδ : ∀ v, g (δ' v) = δ (g v))
    (hf : IsHomogeneous gr gr' s f) (hg : IsHomogeneous gr' gr (-s) g)
    (hinj : ∀ x, δ x = 0 → ∀ n : ℕ, (U' ^ n) (f x) ∈ LinearMap.range δ' →
      ∃ m : ℕ, (U ^ m) x ∈ LinearMap.range δ)
    (hinj' : ∀ x, δ' x = 0 → ∀ n : ℕ, (U ^ n) (g x) ∈ LinearMap.range δ →
      ∃ m : ℕ, (U' ^ m) x ∈ LinearMap.range δ') {c c' d : ℚ} (hc : c = c' + s) :
    IsCorrectionTerm U δ gr c d ↔ IsCorrectionTerm U' δ' gr' c' d := by
  obtain ⟨Φ, hP, hΦ⟩ := exists_correctionMap hU hU' hfU hfδ hf hinj
  obtain ⟨Ψ, hR, hΨ⟩ := exists_correctionMap hU' hU hgU hgδ hg hinj'
  unfold IsCorrectionTerm
  refine iff_of_eq (congrArg (IsGreatest · d) (Set.ext fun q => ⟨?_, ?_⟩))
  · rintro ⟨k, v, hv, hne, rfl⟩
    exact ⟨k + s, Φ v, hP k v hv, hΦ v hne, by push_cast; rw [hc]; ring⟩
  · rintro ⟨k, v, hv, hne, rfl⟩
    exact ⟨k + -s, Ψ v, hR k v hv, hΨ v hne, by push_cast; rw [hc]; ring⟩

end HeegaardFloer.Involutive.LocalMap

import Canon.Lemmas.Homology.PageMap

/-!
# The comparison theorem for the spectral sequences of filtered complexes

A map of filtered complexes that is bijective on the terms `E_r` of the spectral sequences is
bijective on the terms `E_(r+1)`, hence on all later terms. The step is proved on
representatives, for five consecutive modules `A₀ → A → B → C → D` and the term at `B`:

* a cycle of `Z_(r+1)^p` whose image lies in the denominator of `E_(r+1)^p` lies in the
  denominator, when the map is surjective on `E_r^(p-r)` at `A` and injective on `E_r^p` at `B`;
* every cycle of `Z_(r+1)^p` of the target is the image of one of the source up to the
  denominator, when the map is surjective on `E_r^p` at `B` and injective on `E_r^(p+r)` at `C`.

## Main statements

* `FilteredComplex.mem_boundaries_succ_of_map_mem`: the step for injectivity.
* `FilteredComplex.exists_mem_cycles_succ_sub_map_mem`: the step for surjectivity.
* `FilteredComplex.sub_mem_boundaries_of_homotopy`, `FilteredComplex.pageMap_bijective_of_homotopy`:
  a filtered homotopy equivalence is bijective on the terms `E_r` for every `r ≥ 1`.
* `FilteredComplex.pageMap_bijective_of_le`: the comparison theorem for a map of filtered
  differential modules whose filtrations are indexed by the degree: if it is bijective on the
  terms `E_r` in all degrees, it is bijective on the terms `E_s` for all `s ≥ r`.
-/

namespace FilteredComplex

universe u v w

variable {R : Type u} [Ring R]
variable {A₀ A B C D : Type v} [AddCommGroup A₀] [Module R A₀] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
variable {A₀' A' B' C' D' : Type w} [AddCommGroup A₀'] [Module R A₀'] [AddCommGroup A']
  [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  [AddCommGroup D'] [Module R D']

/-- Membership in `Z_r^p`, with the index of the target given up to an equality. -/
theorem mem_cycles_of_eq {d : B →ₗ[R] C} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}
    {r p s : ℤ} (hs : p + r = s) {z : B} : z ∈ cycles d FB FC r p ↔ z ∈ FB p ∧ d z ∈ FC s := by
  subst hs
  exact Iff.rfl

/-- Membership in the denominator of `E_r^p`, with indices given up to equalities. -/
theorem mem_boundaries_of_eq {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {FA : ℤ → Submodule R A}
    {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C} {r p s t u : ℤ} (hs : p + r = s)
    (ht : p - r + 1 = t) (hu : p + 1 = u) {y : B} :
    y ∈ boundaries dIn dOut FA FB FC r p ↔
      ∃ a b, a ∈ FB u ∧ dOut a ∈ FC s ∧ b ∈ FA t ∧ dIn b ∈ FB p ∧ y = a + dIn b := by
  subst hs ht hu
  exact mem_boundaries

/-- **Comparison of spectral sequences, injectivity.** Let `f` be a map of complexes
`A₀ → A → B → C` with decreasing filtrations. If `f` is surjective on the terms `E_r^(p-r)` at
`A` and injective on the terms `E_r^p` at `B`, it is injective on the terms `E_(r+1)^p` at `B`:
an element of `Z_(r+1)^p` whose image lies in the denominator of `E_(r+1)^p` lies in the
denominator. -/
theorem mem_boundaries_succ_of_map_mem (d₁ : A →ₗ[R] B) (d₂ : B →ₗ[R] C)
    (d₀' : A₀' →ₗ[R] A') (d₁' : A' →ₗ[R] B') (d₂' : B' →ₗ[R] C')
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (F₀' : ℤ → Submodule R A₀') (FA' : ℤ → Submodule R A') (FB' : ℤ → Submodule R B')
    (FC' : ℤ → Submodule R C') (fA : A →ₗ[R] A') (fB : B →ₗ[R] B')
    (h12 : d₂ ∘ₗ d₁ = 0) (h01' : d₁' ∘ₗ d₀' = 0) (hf : fB ∘ₗ d₁ = d₁' ∘ₗ fA)
    (hFA : Antitone FA) (hFC : Antitone FC) (hFC' : Antitone FC') (r p : ℤ)
    (hsurj : ∀ b' ∈ cycles d₁' FA' FB' r (p - r), ∃ a ∈ cycles d₁ FA FB r (p - r),
      b' - fA a ∈ boundaries d₀' d₁' F₀' FA' FB' r (p - r))
    (hinj : ∀ y ∈ cycles d₂ FB FC r p, fB y ∈ boundaries d₁' d₂' FA' FB' FC' r p →
      y ∈ boundaries d₁ d₂ FA FB FC r p)
    {x : B} (hx : x ∈ cycles d₂ FB FC (r + 1) p)
    (hfx : fB x ∈ boundaries d₁' d₂' FA' FB' FC' (r + 1) p) :
    x ∈ boundaries d₁ d₂ FA FB FC (r + 1) p := by
  have h12a : ∀ a, d₂ (d₁ a) = 0 := fun a => LinearMap.congr_fun h12 a
  have h01a : ∀ c, d₁' (d₀' c) = 0 := fun c => LinearMap.congr_fun h01' c
  have hfa : ∀ a, fB (d₁ a) = d₁' (fA a) := fun a => LinearMap.congr_fun hf a
  obtain ⟨hx1, hx2⟩ := (mem_cycles_of_eq (s := p + r + 1) (by ring)).mp hx
  obtain ⟨u', b', hu1, hu2, hb1, hb2, hsum⟩ :=
    (mem_boundaries_of_eq (s := p + r + 1) (t := p - r) (u := p + 1) (by ring) (by ring)
      rfl).mp hfx
  obtain ⟨a, ha, hba⟩ := hsurj b'
    ((mem_cycles_of_eq (s := p) (by ring)).mpr ⟨hb1, hb2⟩)
  obtain ⟨ha1, ha2⟩ := (mem_cycles_of_eq (s := p) (by ring)).mp ha
  obtain ⟨v', c', hv1, hv2, -, -, hbv⟩ :=
    (mem_boundaries_of_eq (s := p) (t := p - r - r + 1) (u := p - r + 1) (by ring) (by ring)
      rfl).mp hba
  -- the image of `x - d₁ a` lies in the denominator of `E_r^p`
  have hy : x - d₁ a ∈ cycles d₂ FB FC r p := by
    refine (mem_cycles_of_eq rfl).mpr ⟨sub_mem hx1 ha2, ?_⟩
    rw [map_sub, h12a, sub_zero]
    exact hFC (by omega) hx2
  have hfy : fB (x - d₁ a) ∈ boundaries d₁' d₂' FA' FB' FC' r p := by
    refine (mem_boundaries_of_eq (s := p + r) (t := p - r + 1) (u := p + 1) rfl rfl rfl).mpr
      ⟨u', v', hu1, hFC' (by omega) hu2, hv1, hv2, ?_⟩
    have hb' : b' = fA a + (v' + d₀' c') := by rw [← hbv]; abel
    rw [map_sub, hsum, hfa, hb', map_add, map_add, h01a]
    abel
  obtain ⟨u, v, hu1', hu2', hv1', hv2', hxuv⟩ :=
    (mem_boundaries_of_eq (s := p + r) (t := p - r + 1) (u := p + 1) rfl rfl rfl).mp
      (hinj _ hy hfy)
  have hxe : x = u + d₁ (a + v) := by
    rw [map_add, ← add_assoc, add_comm u, add_assoc, ← hxuv]
    abel
  refine (mem_boundaries_of_eq (s := p + r + 1) (t := p - r) (u := p + 1) (by ring) (by ring)
    rfl).mpr ⟨u, a + v, hu1', ?_, add_mem ha1 (hFA (by omega) hv1'), ?_, hxe⟩
  · have : d₂ u = d₂ x := by rw [hxe, map_add, h12a, add_zero]
    rw [this]
    exact hx2
  · rw [map_add]
    exact add_mem ha2 hv2'

/-- **Comparison of spectral sequences, surjectivity.** Let `f` be a map of complexes from
`B → C → D` to the last three terms of `A' → B' → C' → D'`, with decreasing filtrations, which
it respects. If `f` is surjective on the terms `E_r^p` at `B` and injective on the terms
`E_r^(p+r)` at `C`, it is surjective on the terms `E_(r+1)^p` at `B`: every element of
`Z_(r+1)^p` of the target differs from the image of an element of `Z_(r+1)^p` of the source by
an element of the denominator of `E_(r+1)^p`. -/
theorem exists_mem_cycles_succ_sub_map_mem (d₂ : B →ₗ[R] C) (d₃ : C →ₗ[R] D)
    (d₁' : A' →ₗ[R] B') (d₂' : B' →ₗ[R] C') (d₃' : C' →ₗ[R] D')
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (FD : ℤ → Submodule R D) (FA' : ℤ → Submodule R A') (FB' : ℤ → Submodule R B')
    (FC' : ℤ → Submodule R C') (FD' : ℤ → Submodule R D') (fB : B →ₗ[R] B') (fC : C →ₗ[R] C')
    (h23 : d₃ ∘ₗ d₂ = 0) (h12' : d₂' ∘ₗ d₁' = 0) (h23' : d₃' ∘ₗ d₂' = 0)
    (hf : fC ∘ₗ d₂ = d₂' ∘ₗ fB) (hFB : Antitone FB) (hFA' : Antitone FA')
    (hFC' : Antitone FC') (hfB : ∀ q, FB q ≤ (FB' q).comap fB)
    (hfC : ∀ q, FC q ≤ (FC' q).comap fC) (r p : ℤ)
    (hsurj : ∀ y' ∈ cycles d₂' FB' FC' r p, ∃ y ∈ cycles d₂ FB FC r p,
      y' - fB y ∈ boundaries d₁' d₂' FA' FB' FC' r p)
    (hinj : ∀ c ∈ cycles d₃ FC FD r (p + r), fC c ∈ boundaries d₂' d₃' FB' FC' FD' r (p + r) →
      c ∈ boundaries d₂ d₃ FB FC FD r (p + r))
    {x' : B'} (hx' : x' ∈ cycles d₂' FB' FC' (r + 1) p) :
    ∃ x ∈ cycles d₂ FB FC (r + 1) p, x' - fB x ∈ boundaries d₁' d₂' FA' FB' FC' (r + 1) p := by
  have h23a : ∀ b, d₃ (d₂ b) = 0 := fun b => LinearMap.congr_fun h23 b
  have h12a : ∀ a, d₂' (d₁' a) = 0 := fun a => LinearMap.congr_fun h12' a
  have h23a' : ∀ b, d₃' (d₂' b) = 0 := fun b => LinearMap.congr_fun h23' b
  have hfa : ∀ b, fC (d₂ b) = d₂' (fB b) := fun b => LinearMap.congr_fun hf b
  obtain ⟨hx1, hx2⟩ := (mem_cycles_of_eq (s := p + r + 1) (by ring)).mp hx'
  obtain ⟨x, hx, hxx⟩ := hsurj x' ((mem_cycles_of_eq rfl).mpr ⟨hx1, hFC' (by omega) hx2⟩)
  obtain ⟨hxB, hxC⟩ := (mem_cycles_of_eq (s := p + r) rfl).mp hx
  obtain ⟨u', v', hu1, hu2, hv1, hv2, hsum⟩ :=
    (mem_boundaries_of_eq (s := p + r) (t := p - r + 1) (u := p + 1) rfl rfl rfl).mp hxx
  have hx'e : x' = fB x + (u' + d₁' v') := by rw [← hsum]; abel
  -- the image of `d₂ x` lies in the denominator of `E_r^(p+r)` at `C`
  have hc : d₂ x ∈ cycles d₃ FC FD r (p + r) := by
    refine (mem_cycles_of_eq rfl).mpr ⟨hxC, ?_⟩
    rw [h23a]
    exact zero_mem _
  have hfc : fC (d₂ x) ∈ boundaries d₂' d₃' FB' FC' FD' r (p + r) := by
    refine (mem_boundaries_of_eq (s := p + r + r) (t := p + 1) (u := p + r + 1) rfl (by ring)
      rfl).mpr ⟨d₂' x', -u', hx2, ?_, neg_mem hu1, ?_, ?_⟩
    · rw [h23a']
      exact zero_mem _
    · rw [map_neg]
      exact neg_mem hu2
    · rw [hfa, hx'e, map_add, map_add, h12a, map_neg]
      abel
  obtain ⟨c, v, hc1, -, hv1', hv2', hcv⟩ :=
    (mem_boundaries_of_eq (s := p + r + r) (t := p + 1) (u := p + r + 1) rfl (by ring)
      rfl).mp (hinj _ hc hfc)
  have hd : d₂ (x - v) = c := by rw [map_sub, hcv]; abel
  refine ⟨x - v, (mem_cycles_of_eq (s := p + r + 1) (by ring)).mpr
    ⟨sub_mem hxB (hFB (by omega) hv1'), ?_⟩, ?_⟩
  · rw [hd]
    exact hc1
  · refine (mem_boundaries_of_eq (s := p + r + 1) (t := p - r) (u := p + 1) (by ring) (by ring)
      rfl).mpr ⟨u' + fB v, v', add_mem hu1 (hfB _ hv1'), ?_, hFA' (by omega) hv1, hv2, ?_⟩
    · have : d₂' (u' + fB v) = d₂' x' - fC c := by
        rw [← hd, hfa, hx'e]
        simp only [map_add, map_sub, h12a]
        abel
      rw [this]
      exact sub_mem hx2 (hfC _ hc1)
    · rw [hx'e, map_sub]
      abel

section Homotopy

variable (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
  (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)

/-- An endomorphism `e` of a filtered complex `A → B → C` that is homotopic to the identity by
a homotopy respecting the filtrations is the identity on the terms `E_r^p`, `r ≥ 1`: for `z` in
`Z_r^p` the difference `e z - z` lies in the denominator of `E_r^p`. -/
theorem sub_mem_boundaries_of_homotopy (eB : B →ₗ[R] B) (eC : C →ₗ[R] C) (h₁ : B →ₗ[R] A)
    (h₂ : C →ₗ[R] B) (hdd : dOut ∘ₗ dIn = 0) (he : eB = LinearMap.id + dIn ∘ₗ h₁ + h₂ ∘ₗ dOut)
    (hec : eC ∘ₗ dOut = dOut ∘ₗ eB) (hFA : Antitone FA) (hFB : Antitone FB)
    (heB : ∀ q, FB q ≤ (FB q).comap eB) (heC : ∀ q, FC q ≤ (FC q).comap eC)
    (hh₁ : ∀ q, FB q ≤ (FA q).comap h₁) (hh₂ : ∀ q, FC q ≤ (FB q).comap h₂) {r p : ℤ}
    (hr : 1 ≤ r) {z : B} (hz : z ∈ cycles dOut FB FC r p) :
    eB z - z ∈ boundaries dIn dOut FA FB FC r p := by
  obtain ⟨hz1, hz2⟩ := mem_cycles.mp hz
  have hez : eB z - z = h₂ (dOut z) + dIn (h₁ z) := by
    rw [he]
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
    abel
  have hd : dOut (h₂ (dOut z)) = eC (dOut z) - dOut z := by
    have h0 : dOut (dIn (h₁ z)) = 0 := LinearMap.congr_fun hdd _
    have h1 : dOut (eB z - z) = eC (dOut z) - dOut z := by
      rw [map_sub, ← LinearMap.comp_apply, ← hec, LinearMap.comp_apply]
    rw [hez, map_add, h0, add_zero] at h1
    exact h1
  refine mem_boundaries.mpr ⟨h₂ (dOut z), h₁ z, hFB (by omega) (hh₂ _ hz2), ?_,
    hFA (by omega) (hh₁ _ hz1), ?_, hez⟩
  · rw [hd]
    exact sub_mem (heC _ hz2) hz2
  · have : dIn (h₁ z) = eB z - z - h₂ (dOut z) := by rw [hez]; abel
    rw [this]
    exact sub_mem (sub_mem (heB _ hz1) hz1) (hFB (by omega) (hh₂ _ hz2))

variable (dIn' : A' →ₗ[R] B') (dOut' : B' →ₗ[R] C') (FA' : ℤ → Submodule R A')
  (FB' : ℤ → Submodule R B') (FC' : ℤ → Submodule R C')

/-- **A filtered homotopy equivalence is bijective on the terms `E_r`, `r ≥ 1`.** Let `f` and
`g` be maps of filtered complexes in opposite directions, between `A → B → C` and
`A' → B' → C'`, whose two composites are homotopic to the identities by homotopies `h₁`, `h₂`
and `k₁`, `k₂` that respect the filtrations. Then `f` induces a bijection between the terms
`E_r^p` at the middle modules for every `r ≥ 1` and every `p`. -/
theorem pageMap_bijective_of_homotopy (fA : A →ₗ[R] A') (fB : B →ₗ[R] B') (fC : C →ₗ[R] C')
    (gA : A' →ₗ[R] A) (gB : B' →ₗ[R] B) (gC : C' →ₗ[R] C) (h₁ : B →ₗ[R] A) (h₂ : C →ₗ[R] B)
    (k₁ : B' →ₗ[R] A') (k₂ : C' →ₗ[R] B') (hdd : dOut ∘ₗ dIn = 0) (hdd' : dOut' ∘ₗ dIn' = 0)
    (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hgIn : gB ∘ₗ dIn' = dIn ∘ₗ gA) (hgOut : gC ∘ₗ dOut' = dOut ∘ₗ gB)
    (hgf : gB ∘ₗ fB = LinearMap.id + dIn ∘ₗ h₁ + h₂ ∘ₗ dOut)
    (hfg : fB ∘ₗ gB = LinearMap.id + dIn' ∘ₗ k₁ + k₂ ∘ₗ dOut')
    (hFA : Antitone FA) (hFB : Antitone FB) (hFA' : Antitone FA') (hFB' : Antitone FB')
    (hfA : ∀ q, FA q ≤ (FA' q).comap fA) (hfB : ∀ q, FB q ≤ (FB' q).comap fB)
    (hfC : ∀ q, FC q ≤ (FC' q).comap fC) (hgA : ∀ q, FA' q ≤ (FA q).comap gA)
    (hgB : ∀ q, FB' q ≤ (FB q).comap gB)
    (hgC : ∀ q, FC' q ≤ (FC q).comap gC) (hh₁ : ∀ q, FB q ≤ (FA q).comap h₁)
    (hh₂ : ∀ q, FC q ≤ (FB q).comap h₂) (hk₁ : ∀ q, FB' q ≤ (FA' q).comap k₁)
    (hk₂ : ∀ q, FC' q ≤ (FB' q).comap k₂) {r : ℤ} (hr : 1 ≤ r) (p : ℤ) :
    Function.Bijective
      (pageMap dIn dOut dIn' dOut' FA FB FC FA' FB' FC' fA fB fC hIn hOut hfA hfB hfC r p) := by
  have hgfC : (gC ∘ₗ fC) ∘ₗ dOut = dOut ∘ₗ (gB ∘ₗ fB) := by
    rw [LinearMap.comp_assoc, hOut, ← LinearMap.comp_assoc, hgOut, LinearMap.comp_assoc]
  have hfgC : (fC ∘ₗ gC) ∘ₗ dOut' = dOut' ∘ₗ (fB ∘ₗ gB) := by
    rw [LinearMap.comp_assoc, hgOut, ← LinearMap.comp_assoc, hOut, LinearMap.comp_assoc]
  refine ⟨?_, ?_⟩
  · rw [pageMap_injective_iff]
    intro y hy hfy
    have h1 := sub_mem_boundaries_of_homotopy dIn dOut FA FB FC (gB ∘ₗ fB) (gC ∘ₗ fC) h₁ h₂
      hdd hgf hgfC hFA hFB (fun q x hx => hgB q (hfB q hx)) (fun q x hx => hgC q (hfC q hx))
      hh₁ hh₂ hr hy
    have h2 : gB (fB y) ∈ boundaries dIn dOut FA FB FC r p :=
      map_mem_boundaries hgIn hgOut hgA hgB hgC hfy
    have h3 := sub_mem h2 h1
    rw [LinearMap.comp_apply, sub_sub_cancel] at h3
    exact h3
  · rw [pageMap_surjective_iff]
    intro y' hy'
    have h1 := sub_mem_boundaries_of_homotopy dIn' dOut' FA' FB' FC' (fB ∘ₗ gB) (fC ∘ₗ gC)
      k₁ k₂ hdd' hfg hfgC hFA' hFB' (fun q x hx => hfB q (hgB q hx))
      (fun q x hx => hfC q (hgC q hx)) hk₁ hk₂ hr hy'
    refine ⟨gB y', mem_cycles.mpr ⟨hgB _ (mem_cycles.mp hy').1, ?_⟩, ?_⟩
    · rw [← LinearMap.comp_apply, ← hgOut]
      exact hgC _ (mem_cycles.mp hy').2
    · have h2 := neg_mem h1
      rw [neg_sub, LinearMap.comp_apply] at h2
      exact h2

end Homotopy

section DifferentialModule

variable {M : Type v} {M' : Type w} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- **The comparison theorem for spectral sequences.** Let `(M, d)` and `(M', d')` be
differential modules, each with decreasing filtrations `F i` of its pieces of degree `i`, and
`f : M → M'` a map that commutes with the differentials and respects the filtrations. If `f`
is bijective on the terms `E_r^p` of the spectral sequences in every degree `i` and for every
`p`, it is bijective on the terms `E_s^p` for every `s ≥ r`. -/
theorem pageMap_bijective_of_le (d : M →ₗ[R] M) (d' : M' →ₗ[R] M') (F : ℤ → ℤ → Submodule R M)
    (F' : ℤ → ℤ → Submodule R M') (f : M →ₗ[R] M') (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hf : f ∘ₗ d = d' ∘ₗ f) (hF : ∀ i, Antitone (F i)) (hF' : ∀ i, Antitone (F' i))
    (hfF : ∀ i q, F i q ≤ (F' i q).comap f) (r : ℤ)
    (h : ∀ i p, Function.Bijective (pageMap d d d' d' (F (i - 1)) (F i) (F (i + 1))
      (F' (i - 1)) (F' i) (F' (i + 1)) f f f hf hf (hfF _) (hfF _) (hfF _) r p))
    (s : ℤ) (hs : r ≤ s) (i p : ℤ) :
    Function.Bijective (pageMap d d d' d' (F (i - 1)) (F i) (F (i + 1))
      (F' (i - 1)) (F' i) (F' (i + 1)) f f f hf hf (hfF _) (hfF _) (hfF _) s p) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hs
  clear hs
  induction n generalizing i p with
  | zero =>
    have e : r + ((0 : ℕ) : ℤ) = r := by simp
    rw [e]
    exact h i p
  | succ n ih =>
    have e : r + ((n + 1 : ℕ) : ℤ) = r + (n : ℤ) + 1 := by push_cast; ring
    rw [e]
    have e1 : i - 1 + 1 = i := by ring
    have e2 : i + 1 - 1 = i := by ring
    refine ⟨?_, ?_⟩
    · rw [pageMap_injective_iff]
      intro x hx hfx
      have hA := (pageMap_surjective_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
        (ih (i - 1) (p - (r + (n : ℤ)))).2
      have hB := (pageMap_injective_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
        (ih i p).1
      rw [e1] at hA
      exact mem_boundaries_succ_of_map_mem d d d' d' d' (F (i - 1)) (F i) (F (i + 1))
        (F' (i - 1 - 1)) (F' (i - 1)) (F' i) (F' (i + 1)) f f hd hd' hf (hF _) (hF _) (hF' _)
        (r + n) p hA hB hx hfx
    · rw [pageMap_surjective_iff]
      intro x' hx'
      have hB := (pageMap_surjective_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
        (ih i p).2
      have hC := (pageMap_injective_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
        (ih (i + 1) (p + (r + (n : ℤ)))).1
      rw [e2] at hC
      exact exists_mem_cycles_succ_sub_map_mem d d d' d' d' (F i) (F (i + 1)) (F (i + 1 + 1))
        (F' (i - 1)) (F' i) (F' (i + 1)) (F' (i + 1 + 1)) f f hd hd' hd' hf (hF _) (hF' _)
        (hF' _) (hfF _) (hfF _) (r + n) p hB hC hx'

end DifferentialModule

end FilteredComplex

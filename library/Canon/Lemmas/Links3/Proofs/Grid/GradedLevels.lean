import Canon.Lemmas.Homology.FilteredBasis

/-!
# Associated graded complexes of complexes with acyclic levels

Let `D` be a differential on the free module on a set of generators with multi-degrees `A b`, and
let it never raise the multi-degree.  By `FilteredBasis.quasiIso_level_of_graded` a map of two such
complexes is bijective on the homology of every level if it is bijective on the homology of the
associated graded complexes.  Here is the converse.

## Main results

* `Published3.Links.GradedLevels.exists_of_finset`: if every level is acyclic, so is every sum of
  finitely many levels.
* `Published3.Links.GradedLevels.mem_range_of_levels`: then the associated graded complex is
  acyclic.
* `Published3.Links.GradedLevels.graded_of_quasiIso_level`: the converse for maps.
-/

open Finsupp FilteredBasis

namespace Published3.Links.GradedLevels

variable {k : Type*} [CommRing k] {B B' ι : Type*}

/-- An element of the span of a set of generators lies in the span of a larger set. -/
theorem mono {T T' : Set B} {c : B →₀ k} (hc : c ∈ supported k k T) (h : ∀ b ∈ T, b ∈ T') :
    c ∈ supported k k T' :=
  supported_mono h hc

/-- The image of an element of the span of a set of generators. -/
theorem apply_mem {T : Set B} {T' : Set B'} {c : B →₀ k} (hc : c ∈ supported k k T)
    (f : (B →₀ k) →ₗ[k] (B' →₀ k)) (h : ∀ b ∈ T, f (single b 1) ∈ supported k k T') :
    f c ∈ supported k k T' :=
  FilteredBasis.map_mem_supported f h hc

/-- The part of an element on the generators with a property lies in their span. -/
theorem filter_mem (c : B →₀ k) (p : B → Prop) [DecidablePred p] :
    c.filter p ∈ supported k k {b | p b} :=
  (mem_supported' k _).2 fun _ hb => filter_apply_neg p _ hb

/-- If every level of a complex with a graded basis is acyclic, so is the sum of finitely many
levels. -/
theorem exists_of_finset (A : B → ι → ℚ) (D : (B →₀ k) →ₗ[k] (B →₀ k))
    (hD : ∀ b, D (single b 1) ∈ supported k k {b₁ | A b₁ ≤ A b}) (hDD : D ∘ₗ D = 0)
    (hacyc : ∀ s : ι → ℚ, ∀ c ∈ supported k k {b | A b ≤ s}, D c = 0 →
      ∃ a ∈ supported k k {b | A b ≤ s}, D a = c) (N : ℕ) :
    ∀ S : Finset (ι → ℚ), S.card ≤ N → ∀ c ∈ supported k k {b | ∃ s ∈ S, A b ≤ s}, D c = 0 →
      ∃ a ∈ supported k k {b | ∃ s ∈ S, A b ≤ s}, D a = c := by
  classical
  induction N with
  | zero =>
    intro S hS c hc _
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    refine ⟨0, zero_mem _, ?_⟩
    have : c = 0 := by simpa using hc
    rw [this, map_zero]
  | succ N ih =>
    intro S hS c hc hDc
    obtain rfl | ⟨t, ht⟩ := S.eq_empty_or_nonempty
    · refine ⟨0, zero_mem _, ?_⟩
      have : c = 0 := by simpa using hc
      rw [this, map_zero]
    have hcard : (S.erase t).card ≤ N := by
      rw [Finset.card_erase_of_mem ht]
      omega
    -- the part in the level `t` and the rest
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = c.filter fun b => A b ≤ t := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = c.filter fun b => ¬A b ≤ t := ⟨_, rfl⟩
    have hcc : c₁ + c₂ = c := by rw [hc₁, hc₂, filter_add_filter_not]
    have hc₁t : c₁ ∈ supported k k {b | A b ≤ t} := hc₁ ▸ filter_mem c _
    have hc₂S : c₂ ∈ supported k k {b | ∃ s ∈ S.erase t, A b ≤ s} := by
      rw [hc₂, mem_supported']
      intro b hb
      by_cases hbt : A b ≤ t
      · exact filter_apply_neg (fun b => ¬A b ≤ t) _ (not_not.2 hbt)
      · rw [filter_apply_pos (fun b => ¬A b ≤ t) _ hbt]
        refine (mem_supported' k c).1 hc b fun ⟨s, hs, hbs⟩ =>
          hb ⟨s, Finset.mem_erase.2 ⟨?_, hs⟩, hbs⟩
        rintro rfl
        exact hbt hbs
    have hsum : D c₁ + D c₂ = 0 := by rw [← map_add, hcc, hDc]
    -- the boundary lies in the sum of the intersections with the level `t`
    have hDc₁ : D c₁ ∈ supported k k {b | ∃ s ∈ (S.erase t).image (· ⊓ t), A b ≤ s} := by
      have h1 : D c₁ ∈ supported k k {b | A b ≤ t} :=
        apply_mem hc₁t D fun b hb => mono (hD b) fun b₁ (hb₁ : A b₁ ≤ A b) => hb₁.trans hb
      have h2 : D c₁ ∈ supported k k {b | ∃ s ∈ S.erase t, A b ≤ s} := by
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact neg_mem (apply_mem hc₂S D fun b ⟨s, hs, hb⟩ =>
          mono (hD b) fun b₁ hb₁ => ⟨s, hs, le_trans hb₁ hb⟩)
      rw [mem_supported'] at h1 h2 ⊢
      intro b hb
      by_contra h0
      have ht' : A b ≤ t := not_not.1 fun h => h0 (h1 b h)
      obtain ⟨s, hs, hbs⟩ : ∃ s ∈ S.erase t, A b ≤ s := not_not.1 fun h => h0 (h2 b h)
      exact hb ⟨s ⊓ t, Finset.mem_image_of_mem _ hs, le_inf hbs ht'⟩
    obtain ⟨z, hz, hDz⟩ := ih ((S.erase t).image (· ⊓ t)) (Finset.card_image_le.trans hcard) _
      hDc₁ (LinearMap.congr_fun hDD c₁)
    have hzt : z ∈ supported k k {b | A b ≤ t} := mono hz fun b ⟨s, hs, hb⟩ => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hs
      exact le_trans hb inf_le_right
    have hzS : z ∈ supported k k {b | ∃ s ∈ S.erase t, A b ≤ s} :=
      mono hz fun b ⟨s, hs, hb⟩ => by
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
        exact ⟨s', hs', le_trans hb inf_le_left⟩
    obtain ⟨a₁, ha₁, hDa₁⟩ := hacyc t (c₁ - z) (sub_mem hc₁t hzt) (by rw [map_sub, hDz, sub_self])
    obtain ⟨a₂, ha₂, hDa₂⟩ := ih (S.erase t) hcard (c₂ + z) (add_mem hc₂S hzS)
      (by rw [map_add, hDz, add_comm, hsum])
    refine ⟨a₁ + a₂, add_mem (mono ha₁ fun b hb => ⟨t, ht, hb⟩)
      (mono ha₂ fun b ⟨s, hs, hb⟩ => ⟨s, Finset.mem_of_mem_erase hs, hb⟩), ?_⟩
    rw [map_add, hDa₁, hDa₂, ← hcc]
    abel

/-- **Acyclic levels, acyclic associated graded complex.**  Let `D₀` be the part of `D` that
preserves the multi-degrees.  If every level is acyclic, every cycle of `D₀` is a boundary. -/
theorem mem_range_of_levels (A : B → ι → ℚ) (D D₀ : (B →₀ k) →ₗ[k] (B →₀ k))
    (hD₀ : ∀ b, D₀ (single b 1) ∈ supported k k {b₁ | A b₁ = A b})
    (hD : ∀ b, (D - D₀) (single b 1) ∈ supported k k {b₁ | A b₁ < A b}) (hDD : D ∘ₗ D = 0)
    (hacyc : ∀ s : ι → ℚ, ∀ c ∈ supported k k {b | A b ≤ s}, D c = 0 →
      ∃ a ∈ supported k k {b | A b ≤ s}, D a = c) (c : B →₀ k) (hc : D₀ c = 0) :
    c ∈ LinearMap.range D₀ := by
  classical
  have hDle : ∀ b, D (single b 1) ∈ supported k k {b₁ | A b₁ ≤ A b} := fun b => by
    rw [← sub_add_cancel D D₀, LinearMap.add_apply]
    exact add_mem (mono (hD b) fun b₁ (h : A b₁ < A b) => h.le)
      (mono (hD₀ b) fun b₁ (h : A b₁ = A b) => h.le)
  -- the parts of one multi-degree
  have hpart : ∀ a : ι → ℚ, c.filter (fun b => A b = a) ∈ LinearMap.range D₀ := by
    intro a
    obtain ⟨x, hx⟩ : ∃ x, x = c.filter fun b => A b = a := ⟨_, rfl⟩
    have hxa : x ∈ supported k k {b | A b = a} := hx ▸ filter_mem c _
    rw [← hx]
    have hx0 : D₀ x = 0 := by
      have h1 : D₀ x ∈ supported k k {b | A b = a} :=
        apply_mem hxa D₀ fun b hb => mono (hD₀ b) fun b₁ hb₁ => Eq.trans hb₁ hb
      have h2 : D₀ (c.filter fun b => ¬A b = a) ∈ supported k k {b | ¬A b = a} :=
        apply_mem (filter_mem c _) D₀ fun b hb => mono (hD₀ b) fun b₁ hb₁ h =>
          hb (Eq.trans (Eq.symm hb₁) h)
      have h3 : D₀ x + D₀ (c.filter fun b => ¬A b = a) = 0 := by
        rw [← map_add, hx, filter_add_filter_not, hc]
      refine eq_zero_of_mem_supported_of_mem_supported (T := {b | A b = a}) (T' := {b | ¬A b = a})
        (fun b hb hb' => hb' hb) h1 ?_
      rw [eq_neg_of_add_eq_zero_left h3]
      exact neg_mem h2
    -- the boundary under `D` lies in a sum of finitely many smaller levels
    have hDx : D x ∈ supported k k {b | A b < a} := by
      rw [show D x = (D - D₀) x by rw [LinearMap.sub_apply, hx0, sub_zero]]
      exact apply_mem hxa _ fun b hb => mono (hD b) fun b₁ hb₁ => lt_of_lt_of_eq hb₁ hb
    obtain ⟨y, hy, hDy⟩ := exists_of_finset A D hDle hDD hacyc _ ((D x).support.image A) le_rfl
      (D x) ((mem_supported k _).2 fun b hb => ⟨A b, Finset.mem_image_of_mem _ hb, le_rfl⟩)
      (LinearMap.congr_fun hDD x)
    have hya : y ∈ supported k k {b | A b < a} := mono hy fun b ⟨s, hs, hb⟩ => by
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hs
      exact lt_of_le_of_lt hb ((mem_supported k _).1 hDx hb')
    obtain ⟨z, hz, hDz⟩ := hacyc a (x - y) (sub_mem (mono hxa fun b (h : A b = a) => h.le)
      (mono hya fun b (h : A b < a) => h.le)) (by rw [map_sub, hDy, sub_self])
    -- the part of multi-degree `a`
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = z.filter fun b => A b = a := ⟨_, rfl⟩
    obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = z.filter fun b => ¬A b = a := ⟨_, rfl⟩
    have hz₀a : z₀ ∈ supported k k {b | A b = a} := hz₀ ▸ filter_mem z _
    have hz₁a : z₁ ∈ supported k k {b | A b < a} := by
      rw [hz₁, mem_supported']
      intro b hb
      by_cases h : A b = a
      · exact filter_apply_neg (fun b => ¬A b = a) _ (not_not.2 h)
      · rw [filter_apply_pos (fun b => ¬A b = a) _ h]
        exact (mem_supported' k z).1 hz b fun h' => hb (lt_of_le_of_ne h' h)
    refine ⟨z₀, sub_eq_zero.1 (eq_zero_of_mem_supported_of_mem_supported (T := {b | A b = a})
      (T' := {b | A b < a}) (fun b hb hb' => (ne_of_lt hb') hb) (sub_mem ?_ hxa) ?_)⟩
    · exact apply_mem hz₀a D₀ fun b hb => mono (hD₀ b) fun b₁ hb₁ => Eq.trans hb₁ hb
    · have h1 : D₀ z₀ - x = -((D - D₀) z₀ + D z₁ + y) := by
        have h2 : D z₀ + D z₁ = x - y := by
          rw [← map_add, hz₀, hz₁, filter_add_filter_not, hDz]
        rw [LinearMap.sub_apply, eq_sub_of_add_eq h2]
        abel
      rw [h1]
      refine neg_mem (add_mem (add_mem ?_ ?_) hya)
      · exact apply_mem hz₀a _ fun b hb => mono (hD b) fun b₁ hb₁ => lt_of_lt_of_eq hb₁ hb
      · exact apply_mem hz₁a D fun b hb => mono (hDle b) fun b₁ (hb₁ : A b₁ ≤ A b) =>
          hb₁.trans_lt hb
  have hsum : c = ∑ a ∈ c.support.image A, c.filter fun b => A b = a := by
    ext b
    rw [finsetSum_apply]
    simp only [filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with hb
    · rfl
    · by_contra h
      exact hb (Finset.mem_image_of_mem _ (mem_support_iff.2 h))
  rw [hsum]
  exact sum_mem fun a _ => hpart a

/-- The multi-degrees of the values of the differential of a mapping cone on the generators. -/
theorem coneMap_single_mem (ε : k) (A : B → ι → ℚ) (A' : B' → ι → ℚ)
    (R : (ι → ℚ) → (ι → ℚ) → Prop) {d : (B →₀ k) →ₗ[k] (B →₀ k)} {f : (B →₀ k) →ₗ[k] (B' →₀ k)}
    {d' : (B' →₀ k) →ₗ[k] (B' →₀ k)}
    (hd : ∀ b, d (single b 1) ∈ supported k k {b₁ | R (A b₁) (A b)})
    (hf : ∀ b, f (single b 1) ∈ supported k k {b₁ | R (A' b₁) (A b)})
    (hd' : ∀ b, d' (single b 1) ∈ supported k k {b₁ | R (A' b₁) (A' b)}) (g : B ⊕ B') :
    coneMap ε d f d' (single g 1) ∈
      supported k k {g₁ | R (Sum.elim A A' g₁) (Sum.elim A A' g)} := by
  rcases g with b | b
  · rw [← sum_symm_single_inl, coneMap_symm_apply, sum_symm_mem_supported, map_zero, smul_zero,
      sub_zero]
    exact ⟨hd b, hf b⟩
  · rw [← sum_symm_single_inr, coneMap_symm_apply, sum_symm_mem_supported, map_zero, map_zero,
      zero_sub]
    exact ⟨zero_mem _, neg_mem (Submodule.smul_mem _ _ (hd' b))⟩

/-- **Quasi-isomorphisms of the levels, quasi-isomorphism of the associated graded complexes.**  Let
`φ` be a map of two complexes with graded bases that commutes with the differentials up to the sign
`ε`, and let `φ₀` be its part that preserves the multi-degrees, the rest strictly lowering them.  If
`φ` is bijective on the homology of every level, then `φ₀` is bijective on the homology of the
associated graded complexes. -/
theorem graded_of_quasiIso_level (A : B → ι → ℚ) (A' : B' → ι → ℚ)
    (D D₀ : (B →₀ k) →ₗ[k] (B →₀ k)) (D' D₀' : (B' →₀ k) →ₗ[k] (B' →₀ k))
    (φ φ₀ : (B →₀ k) →ₗ[k] (B' →₀ k))
    (hD₀ : ∀ b, D₀ (single b 1) ∈ supported k k {b₁ | A b₁ = A b})
    (hD : ∀ b, (D - D₀) (single b 1) ∈ supported k k {b₁ | A b₁ < A b})
    (hD₀' : ∀ b, D₀' (single b 1) ∈ supported k k {b₁ | A' b₁ = A' b})
    (hD' : ∀ b, (D' - D₀') (single b 1) ∈ supported k k {b₁ | A' b₁ < A' b})
    (hφ₀ : ∀ b, φ₀ (single b 1) ∈ supported k k {b₁ | A' b₁ = A b})
    (hφ : ∀ b, (φ - φ₀) (single b 1) ∈ supported k k {b₁ | A' b₁ < A b})
    (hDD : D ∘ₗ D = 0) (hDD' : D' ∘ₗ D' = 0) {ε : k} (hε : ε * ε = 1)
    (hφD : φ ∘ₗ D = ε • (D' ∘ₗ φ))
    (h : ∀ s : ι → ℚ, (∀ c ∈ supported k k {b | A b ≤ s}, D c = 0 →
      (∃ c' ∈ supported k k {b | A' b ≤ s}, D' c' = φ c) →
        ∃ a ∈ supported k k {b | A b ≤ s}, D a = c) ∧
      ∀ c' ∈ supported k k {b | A' b ≤ s}, D' c' = 0 →
        ∃ c ∈ supported k k {b | A b ≤ s}, D c = 0 ∧
          ∃ b' ∈ supported k k {b | A' b ≤ s}, D' b' = φ c - c') :
    (∀ c, D₀ c = 0 → φ₀ c ∈ LinearMap.range D₀' → c ∈ LinearMap.range D₀) ∧
      ∀ c', D₀' c' = 0 → ∃ c, D₀ c = 0 ∧ c' - φ₀ c ∈ LinearMap.range D₀' := by
  let e := sumFinsuppLEquivProdFinsupp k (α := B) (β := B') (M := k)
  have hεx : ∀ x : B' →₀ k, ε • ε • x = x := fun x => by rw [smul_smul, hε, one_smul]
  have hφD' : ∀ c, D' (φ c) = ε • φ (D c) := fun c => by
    rw [show φ (D c) = ε • D' (φ c) from LinearMap.congr_fun hφD c, hεx]
  -- the associated graded complex of the mapping cone is acyclic
  have key := mem_range_of_levels (Sum.elim A A') (coneMap ε D φ D') (coneMap ε D₀ φ₀ D₀')
    (fun g => ?_) (fun g => ?_) ?_ fun s x hx hx0 => ?_
  · refine ⟨fun c hc ⟨c', hc'⟩ => ?_, fun c' hc' => ?_⟩
    · obtain ⟨x, hx⟩ := key (e.symm (c, ε • c')) (by
        rw [coneMap_symm_apply, hc, map_smul, hεx, hc', sub_self, Prod.mk_zero_zero, map_zero])
      obtain ⟨⟨a, a'⟩, rfl⟩ := e.symm.surjective x
      rw [coneMap_symm_apply] at hx
      exact ⟨a, congrArg Prod.fst (e.symm.injective hx)⟩
    · obtain ⟨x, hx⟩ := key (e.symm (0, c')) (by
        rw [coneMap_symm_apply, hc', map_zero, map_zero, smul_zero, sub_zero, Prod.mk_zero_zero,
          map_zero])
      obtain ⟨⟨a, a'⟩, rfl⟩ := e.symm.surjective x
      rw [coneMap_symm_apply] at hx
      have h := e.symm.injective hx
      refine ⟨a, congrArg Prod.fst h, -(ε • a'), ?_⟩
      rw [← show φ₀ a - ε • D₀' a' = c' from congrArg Prod.snd h, map_neg, map_smul]
      abel
  · exact coneMap_single_mem ε A A' (· = ·) hD₀ hφ₀ hD₀' g
  · rw [coneMap_sub_coneMap]
    exact coneMap_single_mem ε A A' (· < ·) hD hφ hD' g
  · refine LinearMap.ext fun x => ?_
    obtain ⟨⟨c, c'⟩, rfl⟩ := e.symm.surjective x
    rw [LinearMap.comp_apply, coneMap_symm_apply, coneMap_symm_apply, map_sub, map_smul, hφD',
      show D (D c) = 0 from LinearMap.congr_fun hDD c,
      show D' (D' c') = 0 from LinearMap.congr_fun hDD' c', smul_zero, sub_zero, hεx, sub_self,
      Prod.mk_zero_zero, map_zero, LinearMap.zero_apply]
  · -- the levels of the cone are acyclic
    obtain ⟨⟨c, c'⟩, rfl⟩ := e.symm.surjective x
    obtain ⟨hc, hc'⟩ := (sum_symm_mem_supported _).1 hx
    rw [coneMap_symm_apply, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hx0
    obtain ⟨h1, h2⟩ := hx0
    obtain ⟨a, ha, hDa⟩ := (h s).1 c hc h1 ⟨ε • c', Submodule.smul_mem _ _ hc', by
      rw [map_smul]; exact (sub_eq_zero.1 h2).symm⟩
    have hφa : φ a ∈ supported k k {b | A' b ≤ s} := apply_mem ha φ fun b hb => by
      rw [← sub_add_cancel φ φ₀, LinearMap.add_apply]
      exact add_mem (mono (hφ b) fun b₁ (h : A' b₁ < A b) => h.le.trans hb)
        (mono (hφ₀ b) fun b₁ (h : A' b₁ = A b) => h.le.trans hb)
    obtain ⟨z, hz, hDz, w, hw, hDw⟩ := (h s).2 (φ a - c') (sub_mem hφa hc') (by
      rw [map_sub, hφD', hDa, sub_eq_zero.1 h2, hεx, sub_self])
    refine ⟨e.symm (a - z, -(ε • w)), (sum_symm_mem_supported _).2
      ⟨sub_mem ha hz, neg_mem (Submodule.smul_mem _ _ hw)⟩, ?_⟩
    rw [coneMap_symm_apply, map_sub, map_sub, map_neg, map_smul, smul_neg, hεx, hDz, hDa, hDw]
    congr 2
    · exact sub_zero c
    · abel

end Published3.Links.GradedLevels

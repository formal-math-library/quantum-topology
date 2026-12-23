/-
Chains on the blob diagrams in an interval.
-/
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Blobs
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Gluing
import Canon.Lemmas.FurtherProofs.BlobGluing.SetChains

/-!
# Chains on blob diagrams

## Main definitions

* `FurtherNotions.LocalHocolim.diff F`: the differential of the chains on sets of blobs.
* `FurtherNotions.LocalHocolim.localChains F S n`: the chains of degree `n` on the blob diagrams without
  elements of `S` in the interiors of blobs.
-/

open CategoryTheory FurtherProofs.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.LocalHocolim

variable {C : Type} [LinearOrder C] {K : Type w} [CommRing K]
  {F : (Cuts C)ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

section Components

variable (F) in
/-- The elements whose components lie at indices with the property `p`. -/
def supportedOn (p : Cuts C × ℕ → Prop) : Submodule K (Total F) where
  carrier := {w | ∀ i, w i ≠ 0 → p i}
  zero_mem' _ h := absurd rfl h
  add_mem' {w w'} hw hw' i h := by
    by_cases h0 : w i = 0
    · exact hw' i fun h1 => h ((congrArg₂ (· + ·) h0 h1).trans (add_zero _))
    · exact hw i h0
  smul_mem' r w hw i h := hw i fun h0 => h ((congrArg (r • ·) h0).trans (smul_zero r))

variable {p p' : Cuts C × ℕ → Prop}

omit [LinearOrder C] in
theorem supportedOn_mono (h : ∀ i, p i → p' i) :
    supportedOn F p ≤ supportedOn F p' := fun _ hw i hi => h i (hw i hi)

omit [LinearOrder C] in
theorem eq_zero_of_mem_supportedOn (hp : ∀ i, ¬p i) {w : Total F}
    (hw : w ∈ supportedOn F p) : w = 0 :=
  DFinsupp.ext fun i => not_not.1 fun h => hp i (hw i h)

theorem single_mem_supportedOn {i : Cuts C × ℕ} (h : p i) (a : Value F i) :
    (DFinsupp.single i a : Total F) ∈ supportedOn F p := fun j hj => by
  by_cases hij : i = j
  · exact hij ▸ h
  · exact absurd (DFinsupp.single_eq_of_ne (Ne.symm hij)) hj

/-- A linear map sends the elements with given components to a submodule if it does so for elements
with one component. -/
theorem map_mem_of_mem_supportedOn {N : Type*} [AddCommGroup N] [Module K N]
    {f : Total F →ₗ[K] N} {T : Submodule K N}
    (h : ∀ i, p i → ∀ a : Value F i, f (DFinsupp.single i a) ∈ T) {w : Total F}
    (hw : w ∈ supportedOn F p) : f w ∈ T := by
  classical
  rw [← DFinsupp.sum_single (f := w), DFinsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun i hi => h i (hw i ((DFinsupp.mem_support_iff).1 hi)) _

theorem map_eq_of_mem_supportedOn {N : Type*} [AddCommGroup N] [Module K N]
    {f g : Total F →ₗ[K] N}
    (h : ∀ i, p i → ∀ a : Value F i, f (DFinsupp.single i a) = g (DFinsupp.single i a))
    {w : Total F} (hw : w ∈ supportedOn F p) : f w = g w :=
  sub_eq_zero.1 ((Submodule.mem_bot K).1 (map_mem_of_mem_supportedOn (f := f - g) (T := ⊥)
    (fun i hi a => (Submodule.mem_bot K).2 (sub_eq_zero.2 (h i hi a))) hw))

variable {U : Set C} {w : Total F}

theorem glue_mem_supportedOn
    (h : ∀ x q (hx : (outside U x.1).Nonempty), p (x, q) → p' (⟨_, hx⟩, q))
    (hw : w ∈ supportedOn F p) : glue U w ∈ supportedOn F p' :=
  map_mem_of_mem_supportedOn (fun ⟨x, q⟩ hi a => by
    by_cases hx : (outside U x.1).Nonempty
    · exact glue_single hx a ▸ single_mem_supportedOn (h x q hx hi) _
    · exact glue_single_of_not hx a ▸ zero_mem _) hw

/-- Removing cuts that are not there. -/
theorem glue_eq_self (hw : w ∈ supportedOn F fun i => ∀ t ∈ i.1.1, t ∉ U) : glue U w = w :=
  map_eq_of_mem_supportedOn (g := LinearMap.id) (fun ⟨x, q⟩ hi a => by
    have hx : outside U x.1 = x.1 := Finset.Subset.antisymm (outside_subset U x.1) fun t ht =>
      mem_outside.2 ⟨ht, hi t ht⟩
    have hx' : (outside U x.1).Nonempty := hx.symm ▸ x.2
    rw [glue_single hx', single_forget_congr (y' := x) hx _ subset_rfl, forget_refl]
    rfl) hw

theorem sign_mem_supportedOn (hw : w ∈ supportedOn F p) : sign w ∈ supportedOn F p :=
  map_mem_of_mem_supportedOn (fun ⟨x, q⟩ hi a => by
    rw [sign_single]
    exact Submodule.smul_mem _ _ (single_mem_supportedOn hi a)) hw

theorem inner_mem_supportedOn (h : ∀ x q, p (x, q + 1) → p' (x, q))
    (hw : w ∈ supportedOn F p) : inner w ∈ supportedOn F p' :=
  map_mem_of_mem_supportedOn (fun ⟨x, q⟩ hi a => by
    rw [inner_single]
    cases q with
    | zero =>
      have h0 : (F.obj (.toDual x)).d 0 (0 - 1) a = 0 :=
        congr($((F.obj (.toDual x)).shape 0 (0 - 1) (by simp)) a)
      rw [h0, DFinsupp.single_zero]
      exact zero_mem _
    | succ q => exact single_mem_supportedOn (h x q hi) _) hw

end Components

section Differential

variable {z : Finset (Blob C) →₀ Total F}

/-- A map of the coefficients acts on each coefficient. -/
theorem mapSets_id_apply (s : Total F →ₗ[K] Total F) (z : Finset (Blob C) →₀ Total F)
    (E : Finset (Blob C)) : mapSets id s z E = s (z E) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, h, h']
  | single E' x =>
    rw [mapSets_id_single, Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp

variable (F) in
/-- The **differential** of the chains on sets of blobs: the differential of the values, and the
alternating sum of forgetting a blob. -/
def diff : (Finset (Blob C) →₀ Total F) →ₗ[K] (Finset (Blob C) →₀ Total F) :=
  mapSets id inner + setDiff K (Total F) ∘ₗ mapSets id sign

theorem diff_apply (z : Finset (Blob C) →₀ Total F) :
    diff F z = mapSets id inner z + setDiff K (Total F) (mapSets id sign z) := rfl

theorem mapSets_inner_inner (z : Finset (Blob C) →₀ Total F) :
    mapSets id inner (mapSets id inner z) = 0 := by
  ext1 E
  rw [mapSets_id_apply, mapSets_id_apply, inner_inner, Finsupp.zero_apply]

theorem mapSets_inner_sign (z : Finset (Blob C) →₀ Total F) :
    mapSets id inner (mapSets id sign z) = -mapSets id sign (mapSets id inner z) := by
  ext1 E
  rw [Finsupp.neg_apply, mapSets_id_apply, mapSets_id_apply, mapSets_id_apply, mapSets_id_apply,
    inner_sign]

theorem mapSets_sign_sign (z : Finset (Blob C) →₀ Total F) :
    mapSets id sign (mapSets id sign z) = z := by
  ext1 E
  rw [mapSets_id_apply, mapSets_id_apply, sign_sign]

theorem diff_diff (z : Finset (Blob C) →₀ Total F) : diff F (diff F z) = 0 := by
  rw [diff_apply, diff_apply, map_add, map_add, map_add, mapSets_inner_inner, ← setDiff_mapSets,
    ← setDiff_mapSets, mapSets_sign_sign, setDiff_setDiff, mapSets_inner_sign, map_neg]
  abel

end Differential

section Chains

/-- The sets of blobs in the interval that are nested or disjoint, none of them the whole interval
or with elements of `S` in the interior. -/
def families (S : Finset C) : Set (Finset (Blob C)) :=
  {E | (∀ B ∈ E, B.ends.Nonempty ∧ Disjoint B.interior S) ∧
    (E : Set (Blob C)).Pairwise Blob.Compatible}

variable (F) in
/-- The coefficients of degree `n` on the blobs `E`: the components have cuts at the ends of the
blobs and at `S`, and the sum vanishes if the cuts in a blob are removed. -/
def coefficients (S : Finset C) (n : ℕ) (E : Finset (Blob C)) : Submodule K (Total F) :=
  supportedOn F (fun i => i.2 + E.card = n ∧ S ⊆ i.1.1 ∧ ∀ B ∈ E, B.ends ⊆ i.1.1) ⊓
    ⨅ B ∈ E, LinearMap.ker (glue B.interior)

variable (F) in
/-- The **chains of degree `n`** on blob diagrams. -/
def localChains (S : Finset C) (n : ℕ) : Submodule K (Finset (Blob C) →₀ Total F) :=
  chainsOn (families S) (coefficients F S n)

variable {S S' : Finset C} {n : ℕ} {E : Finset (Blob C)} {w : Total F}
  {z : Finset (Blob C) →₀ Total F}

theorem mem_coefficients : w ∈ coefficients F S n E ↔ w ∈ supportedOn F (fun i =>
    i.2 + E.card = n ∧ S ⊆ i.1.1 ∧ ∀ B ∈ E, B.ends ⊆ i.1.1) ∧ ∀ B ∈ E, glue B.interior w = 0 := by
  simp [coefficients]

theorem sign_mem_localChains (hz : z ∈ localChains F S n) :
    mapSets id sign z ∈ localChains F S n :=
  map_mem_of_mem_chainsOn (fun E hE x hx => by
    rw [mapSets_id_single]
    obtain ⟨h1, h2⟩ := mem_coefficients.1 hx
    exact single_mem_chainsOn hE (mem_coefficients.2 ⟨sign_mem_supportedOn h1, fun B hB => by
      rw [← sign_glue, h2 B hB, map_zero]⟩)) hz

/-- The differential lowers the degree by one. -/
theorem diff_mem_localChains (hz : z ∈ localChains F S (n + 1)) :
    diff F z ∈ localChains F S n := by
  have h1 : mapSets id inner z ∈ localChains F S n := by
    refine map_mem_of_mem_chainsOn (fun E hE x hx => ?_) hz
    rw [mapSets_id_single]
    obtain ⟨h1, h2⟩ := mem_coefficients.1 hx
    refine single_mem_chainsOn hE (mem_coefficients.2
      ⟨inner_mem_supportedOn (fun x q h => ⟨by have := h.1; omega, h.2⟩) h1, fun B hB => ?_⟩)
    rw [← inner_glue, h2 B hB, map_zero]
  have h2 : setDiff K (Total F) (mapSets id sign z) ∈ localChains F S n := by
    refine setDiff_mem_chainsOn (Q := families S) (Q' := families S)
      (V := coefficients F S (n + 1)) (V' := coefficients F S n) (fun E hE B hB _ =>
        ⟨⟨fun B' hB' => hE.1 B' (Finset.mem_of_mem_erase hB'),
          hE.2.mono (Finset.coe_subset.2 (Finset.erase_subset B E))⟩, fun w hw => ?_⟩)
      (sign_mem_localChains hz)
    obtain ⟨h1, h2⟩ := mem_coefficients.1 hw
    refine mem_coefficients.2 ⟨supportedOn_mono (fun i h => ⟨?_, h.2.1, fun B' hB' =>
      h.2.2 B' (Finset.mem_of_mem_erase hB')⟩) h1,
        fun B' hB' => h2 B' (Finset.mem_of_mem_erase hB')⟩
    have := h.1
    rw [Finset.card_erase_of_mem hB]
    have := Finset.card_pos.2 ⟨B, hB⟩
    omega
  exact add_mem h1 h2

theorem localChains_mono (h : S' ⊆ S) : localChains F S n ≤ localChains F S' n := by
  intro z hz E hE
  obtain ⟨h1, h2⟩ := hz E hE
  obtain ⟨h3, h4⟩ := mem_coefficients.1 h2
  exact ⟨⟨fun B hB => ⟨(h1.1 B hB).1, (h1.1 B hB).2.mono_right (Finset.coe_subset.2 h)⟩, h1.2⟩,
    mem_coefficients.2 ⟨supportedOn_mono (fun i hi => ⟨hi.1, h.trans hi.2.1, hi.2.2⟩) h3, h4⟩⟩

end Chains

end FurtherNotions.LocalHocolim

end

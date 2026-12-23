/-
Chains of the blob complex that are glued by gluing maps.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.GluingMaps
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.GluedLevels
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.StretchedCuts

/-!
# Glued chains

The chains that a gluing map makes of chains on two parts of a manifold are the chains whose terms
are glued, and the relative cycles among them are relative boundaries if those on one of the parts
are.

## Main results

* `FurtherProofs.BlobGluing.Glued.assoc`: gluing three parts.
* `FurtherProofs.BlobGluing.IsOnto.gluingMap`: glued chains.
* `FurtherProofs.BlobGluing.IsOnto.exists_sub_gluingMap`: relative cycles of glued chains.
-/

open PLBlob SystemOfFields LocalRelations Set CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] {U : LocalRelations S K}

variable {X X' Z : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field X'.boundary)}
  {D : Set (S.Field Z.boundary)} {i : X → Z} {j : X' → Z}
  {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} (hm : U.IsGluingMap i j m)
  {a : Finset (Blob X) × S.Field X} {b : Finset (Blob X') × S.Field X'}
  {c : Finset (Blob Z) × S.Field Z}

include hm in
/-- Diagrams with allowed boundary values can be glued. -/
theorem exists_glued (ha : a ∈ diagrams C) (hb : b ∈ diagrams C') :
    ∃ c ∈ diagrams D, Glued i j a b c := by
  obtain ⟨Z₀, u, u', hu, h, E, hE, hD, rfl, rfl, -⟩ := hm.exists_eq_comp
  obtain ⟨c, hc, habc⟩ := exists_isGlued hu hE h hD ha hb
  exact ⟨c, hc, _, _, habc⟩

include hm in
theorem Glued.mem (hc : Glued i j a b c) (ha : a ∈ diagrams C) (hb : b ∈ diagrams C') :
    c ∈ diagrams D := by
  obtain ⟨Z₀, u, u', hu, h, E, hE, hD, rfl, rfl, -⟩ := hm.exists_eq_comp
  obtain ⟨c', hc', habc'⟩ := exists_isGlued hu hE h hD ha hb
  obtain ⟨_, _, habc⟩ := hc
  exact IsGlued.eq hu h habc habc' ▸ hc'

include hm in
/-- If a glued field is changed in a blob, then it changes only on one of the two parts, in a blob
of this part. -/
theorem Glued.restricts_or (hc : Glued i j a b c) (ha : a ∈ diagrams C) (hb : b ∈ diagrams C')
    {s : Blob Z} (hs : s ∈ c.1) {f : S.Field Z} (hf : S.SameOutside s.map c.2 f) :
    S.Restricts j f b.2 ∨ S.Restricts i f a.2 ∧
      ∃ s' ∈ b.1, ∃ g, S.Restricts j f g ∧ S.SameOutside s'.map b.2 g := by
  obtain ⟨Z₀, u, u', hu, h, E, hE, hD, rfl, rfl, -⟩ := hm.exists_eq_comp
  obtain ⟨_, _, habc⟩ := hc
  obtain ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ := (habc.mem_iff s).1 hs
  · exact .inl (IsGlued.restricts_of_sameOutside hu hE h hD ha hb habc ht hf).1
  · obtain ⟨h1, g, h2⟩ := IsGlued.restricts_of_sameOutside (PLTopology.IsSum.symm hu)
      (fun y x z hy hx hy' hx' => hE x y z hx hy hx' hy') h hD hb ha habc.symm ht hf
    exact .inr ⟨h1, t, ht, g, h2⟩

/-- Blobs on a part that do not cross a level. -/
theorem Glued.avoids_left (h : Glued i j a b c) {f : Z → ℝ} {f' : X → ℝ} (hf : ∀ x, f (i x) = f' x)
    {t : ℝ} (hc : Avoids f t c.1) : Avoids f' t a.1 := fun s hs => by
  obtain ⟨hi, hj, h⟩ := h
  have h1 := hc _ ((h.mem_iff _).2 (.inl ⟨s, hs, rfl⟩))
  have h2 (y) : f' (s.map y) = f ((s.push hi).map (s.pushHomeo hi y)) :=
    (hf _).symm.trans (congrArg f (congrFun (Blob.map_comp_pushHomeo hi s) y)).symm
  simp only [h2]
  exact h1.imp (fun h y => h _) fun h y => h _

theorem Glued.symm (h : Glued i j a b c) : Glued j i b a c :=
  let ⟨hi, hj, h⟩ := h
  ⟨hj, hi, h.symm⟩

theorem Glued.avoids_right (h : Glued i j a b c) {f : Z → ℝ} {f' : X' → ℝ}
    (hf : ∀ x, f (j x) = f' x) {t : ℝ} (hc : Avoids f t c.1) : Avoids f' t b.1 :=
  h.symm.avoids_left hf hc

/-- **Gluing three parts.** -/
theorem Glued.assoc {X₁ X₂ X₃ X₁₂ X₂₃ : Manifold (n + 1)} {i₁ : X₁ → X₁₂} {i₂ : X₂ → X₁₂}
    {i₁₂ : X₁₂ → Z} {i₃ : X₃ → Z} {j₂ : X₂ → X₂₃} {j₃ : X₃ → X₂₃} {j₁ : X₁ → Z} {j₂₃ : X₂₃ → Z}
    {a₁ : Finset (Blob X₁) × S.Field X₁} {a₂ : Finset (Blob X₂) × S.Field X₂}
    {a₃ : Finset (Blob X₃) × S.Field X₃} {a₁₂ : Finset (Blob X₁₂) × S.Field X₁₂}
    {a₂₃ : Finset (Blob X₂₃) × S.Field X₂₃} {c' : Finset (Blob Z) × S.Field Z}
    (h : Glued i₁ i₂ a₁ a₂ a₁₂) (h' : Glued i₁₂ i₃ a₁₂ a₃ c) (h'' : Glued j₂ j₃ a₂ a₃ a₂₃)
    (hc' : Glued j₁ j₂₃ a₁ a₂₃ c') (h₁ : i₁₂ ∘ i₁ = j₁) (h₂ : i₁₂ ∘ i₂ = j₂₃ ∘ j₂)
    (h₃ : i₃ = j₂₃ ∘ j₃) {C₂ C₃ C₂₃} {m : U.blobComplex C₂ ⊗ U.blobComplex C₃ ⟶ U.blobComplex C₂₃}
    (hm : U.IsGluingMap j₂ j₃ m) : Glued j₁ j₂₃ a₁ a₂₃ c := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h'⟩ := h'
  obtain ⟨_, _, h''⟩ := h''
  obtain ⟨hj₁, hj₂₃, -⟩ := hc'
  obtain ⟨_, _, _, g, _, _, _, rfl, rfl, hu, -⟩ := hm
  exact ⟨hj₁, hj₂₃, h.assoc h' h'' h₁ h₂ h₃ (restricts_of_restricts₂ hu.1 g h''.left h''.right
    (h₂ ▸ S.restricts_comp h'.left h.right) (h₃ ▸ h'.right))⟩

variable {N : ChainComplex (ModuleCat.{w} K) ℕ} {f : N ⟶ U.blobComplex C'}
  {T : Set (Finset (Blob X') × S.Field X')}

include hm in
/-- Glued chains are the chains whose terms are glued. -/
theorem IsOnto.gluingMap (hf : IsOnto f T) (hT : T ⊆ diagrams C') :
    IsOnto (U.blobComplex C ◁ f ≫ m) {c | ∃ b ∈ T, ∃ a ∈ diagrams C, Glued i j a b c} := by
  obtain ⟨Z₀, u, u', hu, h, E, hE, hD, rfl, rfl, rfl⟩ := hm.exists_eq_comp
  convert hf.glue hu hE h hD hT using 1
  ext c
  constructor
  · rintro ⟨b, hb, a, ha, _, _, h⟩
    exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨b, hb, a, ha, _, _, h⟩

include hm in
/-- Relative cycles of glued chains. -/
theorem IsOnto.exists_sub_gluingMap (hf : IsOnto f T) (hT : T ⊆ diagrams C')
    {Q₁ : Set (Finset (Blob X) × S.Field X)} (Q₂ : Set (Finset (Blob X') × S.Field X'))
    {Q : Set (Finset (Blob Z) × S.Field Z)}
    (hQ : ∀ a b c, Glued i j a b c → (c ∈ Q ↔ a ∈ Q₁ ∨ b ∈ Q₂))
    (hsub : ∀ p x, (∀ a ∉ Q₁, terms U C (p + 1) x a = 0) →
      ∀ a ∉ Q₁, terms U C p ((U.blobComplex C).d (p + 1) p x) a = 0)
    (hrel : ∀ p x, (∀ a ∉ Q₁, terms U C (p - 1) ((U.blobComplex C).d p (p - 1) x) a = 0) →
      ∃ w, ∀ a ∉ Q₁, terms U C p (x - (U.blobComplex C).d (p + 1) p w) a = 0) {q : ℕ}
    {z : (U.blobComplex D).X q}
    (hz : ∀ c, terms U D q z c ≠ 0 → ∃ b ∈ T, ∃ a ∈ diagrams C, Glued i j a b c)
    (hdz : ∀ c ∉ Q, terms U D (q - 1) ((U.blobComplex D).d q (q - 1) z) c = 0) :
    ∃ w, (∀ c, terms U D (q + 1) w c ≠ 0 → ∃ b ∈ T, ∃ a ∈ diagrams C, Glued i j a b c) ∧
      ∀ c ∉ Q, terms U D q (z - (U.blobComplex D).d (q + 1) q w) c = 0 := by
  have H := hf.gluingMap hm hT
  have hz' := (H.mem_range_iff q z).2 hz
  suffices h : ∃ w ∈ LinearMap.range ((U.blobComplex C ◁ f ≫ m).f (q + 1)).hom,
      ∀ c ∉ Q, terms U D q (z - (U.blobComplex D).d (q + 1) q w) c = 0 from
    h.imp fun w hw => ⟨(H.mem_range_iff _ w).1 hw.1, hw.2⟩
  obtain ⟨Z₀, u, u', hu, h, E, hE, hD, rfl, rfl, rfl⟩ := hm.exists_eq_comp
  exact hf.exists_sub hu hE h hD hT Q₂ (fun a b c h => hQ a b c ⟨_, _, h⟩) hsub hrel hz' hdz

end FurtherProofs.BlobGluing

end

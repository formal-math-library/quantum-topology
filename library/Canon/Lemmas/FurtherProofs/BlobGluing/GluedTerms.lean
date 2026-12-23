/-
The terms of glued chains of the blob complex.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobTerms
import Canon.Lemmas.FurtherProofs.BlobGluing.GluedFields

/-!
# The terms of glued chains

Let `X` and `Y` be glued to `W`.  The terms of the chain that is glued from a chain on `X` and a
chain on `Y` are glued from the terms of these chains, up to a sign that depends on the blobs only.

## Main definitions

* `FurtherProofs.BlobGluing.IsGlued`: a configuration and a field glued from those on two parts.

## Main results

* `FurtherProofs.BlobGluing.exists_terms_pairing`
-/

open PLBlob PLTopology SystemOfFields CategoryTheory MonoidalCategory Opposite SignedTuples
open FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X Y Z W : Manifold (n + 1)}

/-- The configuration and the field `d` on `W` are **glued** from those on two parts of `W`. -/
structure IsGlued {i : X → W} {j : Y → W} (hi : IsPart i) (hj : IsPart j)
    (a : Finset (Blob X) × S.Field X) (b : Finset (Blob Y) × S.Field Y)
    (d : Finset (Blob W) × S.Field W) : Prop where
  left : S.Restricts i d.2 a.2
  right : S.Restricts j d.2 b.2
  mem_iff : ∀ t, t ∈ d.1 ↔ (∃ s ∈ a.1, s.push hi = t) ∨ ∃ s ∈ b.1, s.push hj = t

variable {K : Type w} [Field K] {U : LocalRelations S K} {C : Set (S.Field X.boundary)}

open scoped Classical in
theorem setsToPairs_single (ε : ℤ) (B : Finset (Blob X)) (u : S.Field X →₀ K)
    (d : Finset (Blob X) × S.Field X) :
    setsToPairs S X K (ε • Finsupp.single (B.map (orderedBlob X).symm.toEmbedding) u) d =
      if d.1 = B then ε • u d.2 else 0 := by
  rw [setsToPairs_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases h : d.1 = B
  · rw [h, if_pos rfl, if_pos rfl]
    rfl
  · rw [if_neg fun h' => h (Finset.map_injective _ h').symm, if_neg h, smul_zero]
    rfl

open scoped Classical in
/-- The terms of a tuple of blobs with a label. -/
theorem exists_terms_gen {m : ℕ} (B : Fin m ↪ Blob X) : ∃ ε : ℤˣ, ∀ {Q : Finset (Blob X)}
    (h : entries B ⊆ Q) (v : (U.labels C).obj (op Q)) (d : Finset (Blob X) × S.Field X),
      terms U C m (gen (U.labels C) B h v) d =
        if d.1 = entries B then (ε : ℤ) • toFields U C Q v d.2 else 0 := by
  obtain ⟨ε, hε⟩ := exists_toSets_gen (orderedBlob X).symm (V := U.labels C) (ι := toFields U C)
    toFields_res B
  refine ⟨ε, fun {Q} h v d => ?_⟩
  exact congr(setsToPairs S X K $(hε h v) d).trans (setsToPairs_single ..)

/-- The chains are sums over the finite sets, each in one order. -/
theorem chains_hom_ext {β : Type} {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{w} K} {m : ℕ} {A : Type*}
    [AddCommGroup A] [Module K A] {f g : Chains V m →ₗ[K] A}
    (h : ∀ S v, f (gen V (listing S) (entries_listing S).subset v) =
      g (gen V (listing S) (entries_listing S).subset v)) : f = g := by
  classical
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := ofSets_surjective m z
  suffices key : f ∘ₗ ofSets V m = g ∘ₗ ofSets V m from congr($key y)
  refine DirectSum.linearMap_ext K fun S => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, ofSets, DirectSum.toModule_lof]
  exact h S v

section Pairing

variable {C' : Set (S.Field Y.boundary)} {E : Set (S.Field Z.boundary)}
  {D : Set (S.Field W.boundary)} {u : X → Z} {u' : Y → Z} (hu : Manifold.IsSum u u')
  (hE : ∀ x y z, S.Restricts u z x → S.Restricts u' z y → S.bd x ∈ C → S.bd y ∈ C' → S.bd z ∈ E)
  (h : GluingSequence Z W) (hD : ∀ x, S.bd x ∈ E → ∃ w, S.Splits h w x ∧ S.bd w ∈ D)

open LocalRelations in
/-- Gluing labelled diagrams. -/
theorem push_gen {m : ℕ} (B : Fin m ↪ Blob Z) {Q : Finset (Blob Z)} (hB : entries B ⊆ Q)
    (v : (U.labels E).obj (op Q)) : (U.push h hD).f m (gen (U.labels E) B hB v) =
      gen (U.labels D) (B.trans (pushEmb h)) (entries_trans_subset hB)
        (U.pushDiagrams h hD Q v) := by
  have key : U.push h hD = U.pushHom h hD := blobComplex_hom_ext fun B x v hx => by
    obtain ⟨w, hw, -⟩ := hD x hx.1.2
    exact (U.push_chain h hD hx hw).trans (U.pushHom_chain h hD hx hw).symm
  rw [key]
  exact map_gen _ B hB v

open LocalRelations in
/-- Uniting labelled diagrams. -/
theorem pairing_sum_gen {p q m : ℕ} (hm : p + q = m) (A : Fin p ↪ Blob X) {Q : Finset (Blob X)}
    (hA : entries A ⊆ Q) (v : (U.labels C).obj (op Q)) (B : Fin q ↪ Blob Y) {Q' : Finset (Blob Y)}
    (hB : entries B ⊆ Q') (v' : (U.labels C').obj (op Q')) :
    pairing (U.sum hu hE) hm (gen (U.labels C) A hA v) (gen (U.labels C') B hB v') =
      gen (U.labels E) (append (Blob.sumEmb hu) hm A B) (entries_append_subset _ hm hA hB)
        (U.sumDiagrams hu hE Q Q' v v') := by
  have key : U.sum hu hE = U.sumHom hu hE := tensor_hom_ext fun B B' x v y u hx hy => by
    obtain ⟨z, hxz, hyz⟩ := S.exists_sum hu x y
    rw [U.pairing_sum_chain hu hE rfl hx hy hxz hyz,
      U.pairing_sumHom_chain hu hE rfl hx hy hxz hyz]
  rw [key]
  exact pairing_product _ hm A hA v B hB v'

/-- The blobs of `X` and of `Y`, as blobs of `W`. -/
def gluedEmb : Blob X ⊕ Blob Y ↪ Blob W :=
  (Blob.sumEmb hu).trans (LocalRelations.pushEmb h)

theorem isGlued_iff {a : Finset (Blob X) × S.Field X} {b : Finset (Blob Y) × S.Field Y}
    {d : Finset (Blob W) × S.Field W} :
    IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d ↔
      (S.Restricts (h.proj ∘ u) d.2 a.2 ∧ S.Restricts (h.proj ∘ u') d.2 b.2) ∧
        d.1 = (a.1.disjSum b.1).map (gluedEmb hu h) := by
  have key : (∀ t, t ∈ d.1 ↔ (∃ s ∈ a.1, s.push (h.isPart_proj.comp hu.isPart) = t) ∨
      ∃ s ∈ b.1, s.push (h.isPart_proj.comp (IsSum.symm hu).isPart) = t) ↔
        d.1 = (a.1.disjSum b.1).map (gluedEmb hu h) := by
    rw [Finset.ext_iff]
    refine forall_congr' fun t => iff_congr Iff.rfl ?_
    simp [gluedEmb, Blob.sumEmb, Blob.push_push, Blob.pushEmb]
  exact ⟨fun H => ⟨⟨H.left, H.right⟩, key.1 H.mem_iff⟩, fun H => ⟨H.1.1, H.1.2, key.2 H.2⟩⟩

theorem bd_mem_of_toFields_ne_zero {Q : Finset (Blob X)} {v : (U.labels C).obj (op Q)}
    {x : S.Field X} (hx : toFields U C Q v x ≠ 0) : S.bd x ∈ C ∧ S.IsCut Q x := by
  classical
  have h1 : toFields U C Q v ∈ (ownCuts U X).labels {x | S.bd x ∈ C} Q :=
    range_toFields (U := U) (C := C) Q ▸ LinearMap.mem_range_self _ v
  have h2 := (Cuts.mem_labels.1 h1).1 x (Finsupp.mem_support_iff.2 hx)
  exact ⟨h2.1, isCut_own.1 h2.2⟩

include hE in
/-- The combination of fields of a diagram that is glued from two diagrams. -/
theorem toFields_glued {Q : Finset (Blob X)} {Q' : Finset (Blob Y)} (v : (U.labels C).obj (op Q))
    (v' : (U.labels C').obj (op Q')) {w : S.Field W} {x : S.Field X} {y : S.Field Y}
    (hx : S.Restricts (h.proj ∘ u) w x) (hy : S.Restricts (h.proj ∘ u') w y) :
    toFields U D _ (U.pushDiagrams h hD _ (U.sumDiagrams hu hE Q Q' v v')) w =
      toFields U C Q v x * toFields U C' Q' v' y := by
  by_cases hw : ∃ z, S.Splits h w z
  · obtain ⟨z, hz⟩ := hw
    exact (toFields_pushDiagrams h hD _ hz).trans (toFields_sumDiagrams hu hE v v'
      (S.restricts_of_comp hu.isPL_left hz.restricts_proj hx)
      (S.restricts_of_comp hu.isPL_right hz.restricts_proj hy))
  · refine (not_imp_comm.1 (exists_splits_of_toFields_ne_zero h hD) hw).trans (Eq.symm ?_)
    rw [mul_eq_zero]
    by_contra hne
    rw [not_or] at hne
    obtain ⟨z, hzx, hzy⟩ := S.exists_sum hu x y
    obtain ⟨w', hw', -⟩ := hD z (hE x y z hzx hzy (bd_mem_of_toFields_ne_zero hne.1).1
      (bd_mem_of_toFields_ne_zero hne.2).1)
    rw [S.eq_of_restricts_surjective h.proj_surjective hw'.restricts_proj
      (S.restricts_sum hu hzx hzy hx hy)] at hw'
    exact hw ⟨z, hw'⟩

include hE in
open scoped Classical in
/-- The terms of a pair of tuples of blobs with labels. -/
theorem exists_terms_pairing_gen {p q m : ℕ} (hm : p + q = m)
    (A : {A : Finset (Blob X) // A.card = p}) (B : {B : Finset (Blob Y) // B.card = q}) :
    ∃ ε : ℤˣ, ∀ v v' d, terms U D m (pairing (U.sum hu hE ≫ U.push h hD) hm
      (gen (U.labels C) (listing A) (entries_listing A).subset v)
      (gen (U.labels C') (listing B) (entries_listing B).subset v')) d =
        if d.1 = (A.1.disjSum B.1).map (gluedEmb hu h) then
          (ε : ℤ) • toFields U D _ (U.pushDiagrams h hD _ (U.sumDiagrams hu hE A.1 B.1 v v')) d.2
        else 0 := by
  obtain ⟨ε, hε⟩ := exists_terms_gen (U := U) (C := D)
    ((append (Blob.sumEmb hu) hm (listing A) (listing B)).trans (LocalRelations.pushEmb h))
  have h1 : entries ((append (Blob.sumEmb hu) hm (listing A) (listing B)).trans
      (LocalRelations.pushEmb h)) = (A.1.disjSum B.1).map (gluedEmb hu h) := by
    rw [entries, ← Finset.map_map]
    refine (congrArg _ (entries_append ..)).trans ?_
    rw [entries_listing, entries_listing, join, Finset.map_map]
    rfl
  refine ⟨ε, fun v v' d => ?_⟩
  rw [← h1]
  exact (congrArg (terms U D m · d) ((congrArg ((U.push h hD).f m).hom (pairing_sum_gen hu hE hm
    (listing A) (entries_listing A).subset v (listing B) (entries_listing B).subset v')).trans
      (push_gen h hD _ _ _))).trans (hε _ _ d)

/-- **The terms of a glued chain** are glued from the terms of the two chains. -/
theorem exists_terms_pairing : ∃ ε : Finset (Blob X) → Finset (Blob Y) → ℤˣ,
    ∀ {p q m : ℕ} (hm : p + q = m) x y d,
      (∀ a b, IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart)
        a b d → terms U D m (pairing (U.sum hu hE ≫ U.push h hD) hm x y) d =
          (ε a.1 b.1 : ℤ) • (terms U C p x a * terms U C' q y b)) ∧
      ((∀ a b, ¬IsGlued (h.isPart_proj.comp hu.isPart)
        (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d) →
          terms U D m (pairing (U.sum hu hE ≫ U.push h hD) hm x y) d = 0) := by
  classical
  choose ε₁ h₁ using fun A : Finset (Blob X) =>
    exists_terms_gen (U := U) (C := C) (listing ⟨A, rfl⟩)
  choose ε₂ h₂ using fun B : Finset (Blob Y) =>
    exists_terms_gen (U := U) (C := C') (listing ⟨B, rfl⟩)
  choose ε₃ h₃ using fun (A : Finset (Blob X)) (B : Finset (Blob Y)) =>
    exists_terms_pairing_gen (U := U) hu hE h hD rfl ⟨A, rfl⟩ ⟨B, rfl⟩
  let F {p q m : ℕ} (hm : p + q = m) (d : Finset (Blob W) × S.Field W) :
      (U.blobComplex C).X p →ₗ[K] (U.blobComplex C').X q →ₗ[K] K :=
    (pairing (U.sum hu hE ≫ U.push h hD) hm).compr₂ (Finsupp.lapply d ∘ₗ terms U D m)
  let G (p q : ℕ) (a : Finset (Blob X) × S.Field X) (b : Finset (Blob Y) × S.Field Y) :
      (U.blobComplex C).X p →ₗ[K] (U.blobComplex C').X q →ₗ[K] K :=
    (LinearMap.mul K K).compl₁₂ (Finsupp.lapply a ∘ₗ terms U C p) (Finsupp.lapply b ∘ₗ terms U C' q)
  refine ⟨fun A B => ε₃ A B * ε₁ A * ε₂ B, fun {p q m} hm x y d => ⟨fun a b hd => ?_, fun hd => ?_⟩⟩
  · suffices key : F hm d = ((ε₃ a.1 b.1 * ε₁ a.1 * ε₂ b.1 : ℤˣ) : ℤ) • G p q a b from
      congr($key x y)
    refine chains_hom_ext (V := U.labels C) fun A v =>
      chains_hom_ext (V := U.labels C') fun B v' => ?_
    obtain ⟨A, rfl⟩ := A
    obtain ⟨B, rfl⟩ := B
    subst hm
    obtain ⟨⟨hx, hy⟩, hd⟩ := (isGlued_iff hu h).1 hd
    refine (h₃ A B v v' d).trans (Eq.trans ?_ congr(((ε₃ a.1 b.1 * ε₁ a.1 * ε₂ b.1 : ℤˣ) : ℤ) •
      ($(h₁ A (entries_listing _).subset v a) * $(h₂ B (entries_listing _).subset v' b))).symm)
    rw [hd, entries_listing, entries_listing]
    by_cases hA : a.1 = A
    · by_cases hB : b.1 = B
      · rw [if_pos (by rw [hA, hB]), if_pos hA, if_pos hB, toFields_glued hu hE h hD v v' hx hy,
          hA, hB, smul_mul_smul_comm, smul_smul]
        congr 1
        norm_cast
        rw [mul_assoc (ε₃ A B), mul_assoc, Int.units_mul_self, mul_one]
      · rw [if_neg hB, mul_zero, smul_zero, if_neg]
        exact fun h' => hB (Finset.disjSum_inj.1 (Finset.map_injective _ h')).2
    · rw [if_neg hA, zero_mul, smul_zero, if_neg]
      exact fun h' => hA (Finset.disjSum_inj.1 (Finset.map_injective _ h')).1
  · suffices key : F hm d = 0 from congr($key x y)
    refine chains_hom_ext (V := U.labels C) fun A v =>
      chains_hom_ext (V := U.labels C') fun B v' => ?_
    obtain ⟨A, rfl⟩ := A
    obtain ⟨B, rfl⟩ := B
    subst hm
    refine (h₃ A B v v' d).trans (ite_eq_right_iff.2 fun hd' => ?_)
    by_contra hne
    obtain ⟨z, hz⟩ := exists_splits_of_toFields_ne_zero h hD fun h0 => hne (by
      refine (congrArg (((ε₃ A B : ℤˣ) : ℤ) • ·) h0).trans (smul_zero _))
    obtain ⟨x, hx⟩ := S.exists_restricts_summand hu z
    obtain ⟨y, hy⟩ := S.exists_restricts_summand (IsSum.symm hu) z
    exact hd (A, x) (B, y) ((isGlued_iff hu h).2 ⟨⟨S.restricts_comp hz.restricts_proj hx,
      S.restricts_comp hz.restricts_proj hy⟩, hd'⟩)

end Pairing

end FurtherProofs.BlobGluing

end

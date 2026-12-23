/-
The chains that are glued from chains on two parts of a manifold.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.GluedTerms
import Canon.Lemmas.FurtherProofs.BlobGluing.RelativePairs
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.GluedLabels

/-!
# Chains glued from two parts

Let `X` and `Y` be glued to `W`.  Gluing embeds the tensor product of the blob complexes of `X` and
of `Y` in the blob complex of `W`, and the image consists of the chains whose terms are glued from
diagrams on `X` and on `Y`.

## Main definitions

* `FurtherProofs.BlobGluing.diagrams C`: the configurations of blobs with a field.
* `FurtherProofs.BlobGluing.IsOnto f T`: the map `f` embeds a complex as the chains with terms in
  `T`.

## Main results

* `FurtherProofs.BlobGluing.IsOnto.glue`
* `FurtherProofs.BlobGluing.IsOnto.exists_sub`: relative cycles.
-/

open PLBlob PLTopology SystemOfFields CategoryTheory MonoidalCategory Opposite
open FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X Y Z W : Manifold (n + 1)} {K : Type w} [Field K]
  {U : LocalRelations S K}

/-- The configurations of blobs with a field that splits along them. -/
def diagrams (C : Set (S.Field X.boundary)) : Set (Finset (Blob X) × S.Field X) :=
  {a | S.bd a.2 ∈ C ∧ S.IsCut a.1 a.2}

variable {C : Set (S.Field X.boundary)}

theorem mem_of_terms_ne_zero {q : ℕ} {z : (U.blobComplex C).X q} {a : Finset (Blob X) × S.Field X}
    (h : terms U C q z a ≠ 0) : a.1.card = q ∧ a ∈ diagrams C := by
  classical
  have h0 : (terms U C q z).curry a.1 ≠ 0 := fun h' => h congr($h' a.2)
  obtain ⟨h1, h2⟩ := (mem_range_terms U C).1 (LinearMap.mem_range_self (terms U C q) z) a.1 h0
  have h3 := (Cuts.mem_labels.1 h2).1 a.2 (Finsupp.mem_support_iff.2 h)
  exact ⟨h1, h3.1, isCut_own.1 h3.2⟩

theorem isImage_push {p : X → W} (hp : IsPart p) (b : Blob X) : IsImage p b (b.push hp) :=
  ⟨(Blob.pushHomeo hp b).symm, (Blob.map_push hp b).symm⟩

open scoped Classical in
/-- **Slices of labels.** Some of the terms of a label on `W`, restricted to a part. -/
theorem mem_labels_of_mapDomain {p : X → W} (hp : IsPart p) {Q : Finset (Blob X)}
    {P : Finset (Blob W)} {Λ : Set (S.Field W)} {t : S.Field W →₀ K}
    (ht : t ∈ (ownCuts U W).labels Λ P) (hQ : ∀ b ∈ Q, b.push hp ∈ P) {s : S.Field X →₀ K}
    {g : S.Field X → S.Field W} {F : S.Field W → Prop}
    (hs : ∀ x ∈ s.support, (Q, x) ∈ diagrams C ∧ S.Restricts p (g x) x)
    (hg : ∀ x ∈ s.support, ∀ x' ∈ s.support, S.bd x = S.bd x' → S.SameOutside p (g x) (g x'))
    (hF : ∀ b ∈ Q, ∀ x ∈ s.support, ∀ w, S.SameOutside (b.push hp).map (g x) w → F w)
    (hst : s.mapDomain g = t.filter F) : s ∈ (ownCuts U X).labels {x | S.bd x ∈ C} Q := by
  obtain ⟨ht, hnull⟩ := Cuts.mem_labels.1 ht
  refine Cuts.mem_labels.2 ⟨fun x hx => ⟨(hs x hx).1.1, isCut_own.2 (hs x hx).1.2⟩, fun b hb => ?_⟩
  have hcut : ∀ w ∈ t.support, S.IsCut {b.push hp} w := fun w hw =>
    (isCut_own.1 (ht w hw).2).mono (Finset.singleton_subset_iff.2 (hQ b hb))
  have hginj : Set.InjOn g s.support := fun x hx x' hx' h =>
    S.restricts_unique (hs x hx).2 (h ▸ (hs x' hx').2)
  have hsub : ∀ x ∈ s.support, g x ∈ t.support := fun x hx => by
    have h1 : g x ∈ (s.mapDomain g).support := by
      rw [Finsupp.mapDomain_support_of_injOn s hginj]
      exact Finset.mem_image_of_mem g hx
    rw [hst, Finsupp.support_filter] at h1
    exact Finset.mem_of_mem_filter _ h1
  refine (mem_null_image_iff U (.refl _) (.refl _) (isImage_push hp b) (g := g) (fun x hx =>
    ⟨(hs x hx).1.2.mono (Finset.singleton_subset_iff.2 hb), hcut _ (hsub x hx), (hs x hx).2⟩)
      hg).1 ?_
  rw [hst]
  refine Cuts.filter_mem_null (fun w hw => isCut_own.2 (hcut w hw)) (hnull _ (hQ b hb)) F
    fun w hw w' hw' h hFw => ?_
  have h1 : w ∈ (s.mapDomain g).support := by
    rw [hst, Finsupp.support_filter]
    exact Finset.mem_filter.2 ⟨hw, hFw⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
  exact hF b hb x hx w' ((outside_eq_iff (hcut _ hw) (Finset.mem_singleton_self _)).1 h)

/-- **Slices of chains.** Some of the terms of a chain on `W`, restricted to a part. -/
theorem mem_range_terms_of_slice {p : X → W} (hp : IsPart p) {D : Set (S.Field W.boundary)}
    {m q : ℕ} {z : (U.blobComplex D).X m} {s : Finset (Blob X) × S.Field X →₀ K}
    {F : S.Field W → Prop} {ε : Finset (Blob X) → ℤˣ} {P : Finset (Blob X) → Finset (Blob W)}
    (hP : ∀ Q, ∀ b ∈ Q, b.push hp ∈ P Q)
    (hs : ∀ Q x, s (Q, x) ≠ 0 → Q.card = q ∧ (Q, x) ∈ diagrams C ∧ ∃ w, S.Restricts p w x ∧ F w ∧
      s (Q, x) = (ε Q : ℤ) • terms U D m z (P Q, w))
    (hz : ∀ Q w, F w → terms U D m z (P Q, w) ≠ 0 → ∃ x, S.Restricts p w x ∧ s (Q, x) ≠ 0)
    (huniq : ∀ x w w', S.Restricts p w x → S.Restricts p w' x → F w → F w' → w = w')
    (hout : ∀ Q x x' w w', s (Q, x) ≠ 0 → s (Q, x') ≠ 0 → S.Restricts p w x → S.Restricts p w' x' →
      F w → F w' → S.bd x = S.bd x' → S.SameOutside p w w')
    (hF : ∀ Q, ∀ b ∈ Q, ∀ x w w', s (Q, x) ≠ 0 → S.Restricts p w x → F w →
      S.SameOutside (b.push hp).map w w' → F w') :
    s ∈ LinearMap.range (terms U C q) := by
  classical
  refine (mem_range_terms U C).2 fun Q hQ => ?_
  obtain ⟨x₀, hx₀⟩ := Finsupp.ne_iff.1 hQ
  obtain ⟨hcard, -, w₀, -⟩ := hs Q x₀ hx₀
  refine ⟨hcard, ?_⟩
  have : Nonempty (S.Field W) := ⟨w₀⟩
  have hsupp {x} (hx : x ∈ (s.curry Q).support) : s (Q, x) ≠ 0 :=
    (Finsupp.mem_support_iff.1 hx : s.curry Q x ≠ 0)
  choose! g hg using fun x hx => (hs Q x hx).2.2
  have hginj : Set.InjOn g (s.curry Q).support := fun x hx x' hx' h =>
    S.restricts_unique (hg x (hsupp hx)).1 (h ▸ (hg x' (hsupp hx')).1)
  have ht : (ε Q : ℤ) • (terms U D m z).curry (P Q) ∈
      (ownCuts U W).labels {w | S.bd w ∈ D} (P Q) := by
    refine zsmul_mem ?_ _
    by_cases h0 : (terms U D m z).curry (P Q) = 0
    · exact h0 ▸ zero_mem _
    · exact ((mem_range_terms U D).1 (LinearMap.mem_range_self _ z) _ h0).2
  refine mem_labels_of_mapDomain hp ht (hP Q) (g := g) (F := F)
    (fun x hx => ⟨(hs Q x (hsupp hx)).2.1, (hg x (hsupp hx)).1⟩) (fun x hx x' hx' hxx' =>
      hout Q x x' _ _ (hsupp hx) (hsupp hx') (hg x (hsupp hx)).1 (hg x' (hsupp hx')).1
        (hg x (hsupp hx)).2.1 (hg x' (hsupp hx')).2.1 hxx') (fun b hb x hx w =>
      hF Q b hb x _ w (hsupp hx) (hg x (hsupp hx)).1 (hg x (hsupp hx)).2.1)
    (Finsupp.ext fun w => ?_)
  by_cases hw : F w ∧ terms U D m z (P Q, w) ≠ 0
  · obtain ⟨x, hwx, hx⟩ := hz Q w hw.1 hw.2
    obtain rfl := huniq x _ w (hg x hx).1 hwx (hg x hx).2.1 hw.1
    rw [Finsupp.mapDomain_apply' _ _ subset_rfl hginj (Finsupp.mem_support_iff.2 hx),
      Finsupp.filter_apply_pos _ _ hw.1]
    exact (hg x hx).2.2
  · have h0 : ((ε Q : ℤ) • (terms U D m z).curry (P Q)).filter F w = 0 := by
      rw [Finsupp.filter_apply]
      refine ite_eq_right_iff.2 fun hFw => ?_
      have h1 : terms U D m z (P Q, w) = 0 := not_not.1 fun h1 => hw ⟨hFw, h1⟩
      exact (congrArg ((ε Q : ℤ) • ·) h1).trans (smul_zero _)
    rw [h0]
    by_contra h1
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 h1))
    refine hw ⟨(hg x (hsupp hx)).2.1, fun h2 => hsupp hx ((hg x (hsupp hx)).2.2.trans ?_)⟩
    rw [h2, smul_zero]

section Glue

variable {C' : Set (S.Field Y.boundary)} {E : Set (S.Field Z.boundary)}
  {D : Set (S.Field W.boundary)} {u : X → Z} {u' : Y → Z} (hu : Manifold.IsSum u u')
  (hE : ∀ x y z, S.Restricts u z x → S.Restricts u' z y → S.bd x ∈ C → S.bd y ∈ C' → S.bd z ∈ E)
  (h : GluingSequence Z W) (hD : ∀ x, S.bd x ∈ E → ∃ w, S.Splits h w x ∧ S.bd w ∈ D)
  {a a' : Finset (Blob X) × S.Field X} {b b' : Finset (Blob Y) × S.Field Y}
  {d d' : Finset (Blob W) × S.Field W}

theorem IsGlued.symm {i : X → W} {j : Y → W} {hi : IsPart i} {hj : IsPart j}
    (hd : IsGlued hi hj a b d) : IsGlued hj hi b a d :=
  ⟨hd.right, hd.left, fun t => (hd.mem_iff t).trans or_comm⟩

/-- A diagram is determined by the diagrams from which it is glued. -/
theorem IsGlued.eq (hd : IsGlued (h.isPart_proj.comp hu.isPart)
    (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d) (hd' : IsGlued (h.isPart_proj.comp hu.isPart)
      (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d') : d = d' := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (isGlued_iff hu h).1 hd
  obtain ⟨⟨h1', h2'⟩, h3'⟩ := (isGlued_iff hu h).1 hd'
  obtain ⟨z, hz, hz'⟩ := S.exists_sum hu a.2 b.2
  exact Prod.ext (h3.trans h3'.symm) (S.eq_of_restricts_surjective h.proj_surjective
    (S.restricts_sum hu hz hz' h1 h2) (S.restricts_sum hu hz hz' h1' h2'))

/-- The diagrams from which a diagram is glued are unique. -/
theorem IsGlued.unique (hd : IsGlued (h.isPart_proj.comp hu.isPart)
    (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d) (hd' : IsGlued (h.isPart_proj.comp hu.isPart)
      (h.isPart_proj.comp (IsSum.symm hu).isPart) a' b' d) : a = a' ∧ b = b' := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (isGlued_iff hu h).1 hd
  obtain ⟨⟨h1', h2'⟩, h3'⟩ := (isGlued_iff hu h).1 hd'
  obtain ⟨h4, h5⟩ := Finset.disjSum_inj.1 (Finset.map_injective _ (h3.symm.trans h3'))
  exact ⟨Prod.ext h4 (S.restricts_unique h1 h1'), Prod.ext h5 (S.restricts_unique h2 h2')⟩

include hE hD in
/-- Diagrams on the two parts can be glued. -/
theorem exists_isGlued (ha : a ∈ diagrams C) (hb : b ∈ diagrams C') :
    ∃ d ∈ diagrams D, IsGlued (h.isPart_proj.comp hu.isPart)
      (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d := by
  obtain ⟨z, hzx, hzy⟩ := S.exists_sum hu a.2 b.2
  obtain ⟨w, hw, hwD⟩ := hD z (hE _ _ z hzx hzy ha.1 hb.1)
  refine ⟨((a.1.disjSum b.1).map (gluedEmb hu h), w), ⟨hwD, ?_⟩, (isGlued_iff hu h).2
    ⟨⟨S.restricts_comp hw.restricts_proj hzx, S.restricts_comp hw.restricts_proj hzy⟩, rfl⟩⟩
  refine (ha.2.sum hu hb.2 hzx hzy (R := (a.1.disjSum b.1).map (Blob.sumEmb hu))
    fun c hc => ?_).push hw fun c hc => ?_
  · exact (LocalRelations.mem_join_sumEmb hu c).1 hc
  · exact (LocalRelations.mem_map_pushEmb h c).1 (by rwa [Finset.map_map])

include hE hD in
/-- A field that is glued from fields with allowed boundary values splits. -/
theorem exists_splits_of_isGlued (ha : a ∈ diagrams C) (hb : b ∈ diagrams C')
    (hd : IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart)
      a b d) : ∃ z, S.Splits h d.2 z ∧ S.Restricts u z a.2 ∧ S.Restricts u' z b.2 := by
  obtain ⟨z, hzx, hzy⟩ := S.exists_sum hu a.2 b.2
  obtain ⟨w, hw, -⟩ := hD z (hE _ _ z hzx hzy ha.1 hb.1)
  refine ⟨z, ?_, hzx, hzy⟩
  rwa [S.eq_of_restricts_surjective h.proj_surjective (S.restricts_sum hu hzx hzy hd.left hd.right)
    hw.restricts_proj]

include hE hD in
/-- Fields that are glued from fields with the same boundary value on one part and the same field on
the other one. -/
theorem sameOutside_of_isGlued (ha : a ∈ diagrams C) (ha' : a' ∈ diagrams C) (hb : b ∈ diagrams C')
    (hd : IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d)
    (hd' : IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart)
      a' b d') (haa' : S.bd a.2 = S.bd a'.2) : S.SameOutside (h.proj ∘ u) d.2 d'.2 := by
  obtain ⟨z, hz, hzx, hzy⟩ := exists_splits_of_isGlued hu hE h hD ha hb hd
  obtain ⟨z', hz', hzx', hzy'⟩ := exists_splits_of_isGlued hu hE h hD ha' hb hd'
  exact ⟨Y, Z, u, u', h, z, z', hu, rfl, hz, hz', S.bd_eq_of_summands hu hzx hzx' hzy hzy' haa' rfl,
    b.2, hzy, hzy'⟩

include hE hD in
/-- If a glued field is changed in a blob of `X`, then it does not change on `Y`, and on `X` only in
this blob. -/
theorem IsGlued.restricts_of_sameOutside (ha : a ∈ diagrams C) (hb : b ∈ diagrams C')
    (hd : IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d)
    {c : Blob X} (hc : c ∈ a.1) {w : S.Field W}
    (hw : S.SameOutside (c.push (h.isPart_proj.comp hu.isPart)).map d.2 w) :
    S.Restricts (h.proj ∘ u') w b.2 ∧
      ∃ x, S.Restricts (h.proj ∘ u) w x ∧ S.SameOutside c.map a.2 x := by
  have h1 := hw.comp_homeo (Blob.pushHomeo _ c)
  rw [Blob.map_comp_pushHomeo] at h1
  obtain ⟨h2, h3⟩ := sameOutside_of_part (ha.2.mono (Finset.singleton_subset_iff.2 hc))
    (sameOutside_of_isGlued hu hE h hD ha ha hb hd hd rfl) hd.left h1
  refine ⟨h2.restricts (h.isPart_proj.comp (IsSum.symm hu).isPart).injOn (h.range_comp_right hu)
    hd.right, ?_⟩
  obtain ⟨R, M, i, j, s, -, m, hij, hi, -, hm, -⟩ := h2
  have hx := hi ▸ S.restricts_comp hm.restricts_proj (S.restricts_left hij m)
  exact ⟨_, hx, h3 hd.left hx⟩

include hE hD in
/-- The terms of a chain on `W` that are glued from a fixed diagram on `Y` form a chain on `X`. -/
theorem mem_range_terms_of_isGlued (hb : b ∈ diagrams C') {m q : ℕ} {z : (U.blobComplex D).X m}
    {s : Finset (Blob X) × S.Field X →₀ K} {ε : Finset (Blob X) → ℤˣ}
    (hs : ∀ a, s a ≠ 0 → a.1.card = q ∧ a ∈ diagrams C ∧ ∃ d, IsGlued
      (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d ∧
        s a = (ε a.1 : ℤ) • terms U D m z d)
    (hz : ∀ d, terms U D m z d ≠ 0 → ∃ a b', IsGlued (h.isPart_proj.comp hu.isPart)
      (h.isPart_proj.comp (IsSum.symm hu).isPart) a b' d ∧ (b' = b → s a ≠ 0)) :
    s ∈ LinearMap.range (terms U C q) := by
  refine mem_range_terms_of_slice (h.isPart_proj.comp hu.isPart) (z := z) (ε := ε)
    (F := fun w => S.Restricts (h.proj ∘ u') w b.2)
    (P := fun Q => (Q.disjSum b.1).map (gluedEmb hu h)) (fun Q c hc => ?_) (fun Q x hx => ?_)
    (fun Q w hw hQw => ?_) (fun x w w' hw hw' hF hF' => ?_)
    (fun Q x x' w w' hx hx' hw hw' hF hF' hxx' => ?_) fun Q c hc x w w' hx hw hF hww' => ?_
  · refine Finset.mem_map.2 ⟨.inl c, Finset.inl_mem_disjSum.2 hc, ?_⟩
    exact Blob.push_push h.isPart_proj hu.isPart c
  · obtain ⟨h1, h2, ⟨P, w⟩, hd, h3⟩ := hs _ hx
    obtain ⟨⟨h4, h5⟩, rfl⟩ := (isGlued_iff hu h).1 hd
    exact ⟨h1, h2, w, h4, h5, h3⟩
  · obtain ⟨⟨P, x⟩, ⟨P', y⟩, hab, h1⟩ := hz _ hQw
    obtain ⟨⟨h2, h3⟩, h4⟩ := (isGlued_iff hu h).1 hab
    obtain ⟨rfl, h5⟩ := Finset.disjSum_inj.1 (Finset.map_injective _ h4)
    exact ⟨x, h2, h1 (Prod.ext h5.symm (S.restricts_unique h3 hw))⟩
  · obtain ⟨z, hz, hz'⟩ := S.exists_sum hu x b.2
    exact S.eq_of_restricts_surjective h.proj_surjective (S.restricts_sum hu hz hz' hw hF)
      (S.restricts_sum hu hz hz' hw' hF')
  · exact sameOutside_of_isGlued hu hE h hD (hs _ hx).2.1 (hs _ hx').2.1 hb
      ((isGlued_iff hu h (d := (_, w))).2 ⟨⟨hw, hF⟩, rfl⟩)
      ((isGlued_iff hu h (d := (_, w'))).2 ⟨⟨hw', hF'⟩, rfl⟩) hxx'
  · exact (IsGlued.restricts_of_sameOutside hu hE h hD (hs _ hx).2.1 hb
      ((isGlued_iff hu h (d := (_, w))).2 ⟨⟨hw, hF⟩, rfl⟩) hc hww').1

end Glue

/-- The map `f` embeds a complex in the blob complex, and its image consists of the chains with
terms in `T`. -/
structure IsOnto {N : ChainComplex (ModuleCat.{w} K) ℕ} (f : N ⟶ U.blobComplex C)
    (T : Set (Finset (Blob X) × S.Field X)) : Prop where
  injective : ∀ q, Function.Injective (f.f q)
  mem_range_iff : ∀ q z, z ∈ LinearMap.range (f.f q).hom ↔ ∀ a, terms U C q z a ≠ 0 → a ∈ T

theorem isOnto_id : IsOnto (𝟙 (U.blobComplex C)) (diagrams C) where
  injective _ _ _ h := h
  mem_range_iff _ z := iff_of_true ⟨z, rfl⟩ fun _ h => (mem_of_terms_ne_zero h).2

section Glue

variable {C' : Set (S.Field Y.boundary)} {E : Set (S.Field Z.boundary)}
  {D : Set (S.Field W.boundary)} {u : X → Z} {u' : Y → Z} (hu : Manifold.IsSum u u')
  (hE : ∀ x y z, S.Restricts u z x → S.Restricts u' z y → S.bd x ∈ C → S.bd y ∈ C' → S.bd z ∈ E)
  (h : GluingSequence Z W) (hD : ∀ x, S.bd x ∈ E → ∃ w, S.Splits h w x ∧ S.bd w ∈ D)
  {N : ChainComplex (ModuleCat.{w} K) ℕ} {f : N ⟶ U.blobComplex C'}
  {T : Set (Finset (Blob Y) × S.Field Y)}

variable (f) in
/-- The terms of glued chains, for chains on `X` and chains that come from `N`. -/
theorem exists_terms_glue : ∃ ε : Finset (Blob X) → Finset (Blob Y) → ℤˣ,
    ∀ m (ζ : (U.blobComplex C ⊗ N : ChainComplex (ModuleCat.{w} K) ℕ).X m) d,
      (∀ a b, IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart)
        a b d → terms U D m ((U.blobComplex C ◁ f ≫ U.sum hu hE ≫ U.push h hD).f m ζ) d =
          (ε a.1 b.1 : ℤ) • pairsMap (terms U C) (fun q => terms U C' q ∘ₗ (f.f q).hom) m ζ
            (a, b)) ∧
      ((∀ a b, ¬IsGlued (h.isPart_proj.comp hu.isPart)
        (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d) →
          terms U D m ((U.blobComplex C ◁ f ≫ U.sum hu hE ≫ U.push h hD).f m ζ) d = 0) := by
  obtain ⟨ε, hε⟩ := exists_terms_pairing (U := U) hu hE h hD
  refine ⟨ε, fun m ζ d => ?_⟩
  induction ζ using tensor_induction with
  | zero => simp
  | add ζ ζ' hζ hζ' =>
    simp only [map_add, Finsupp.add_apply, smul_add]
    exact ⟨fun a b hd => congr($(hζ.1 a b hd) + $(hζ'.1 a b hd)), fun hd => by
      rw [hζ.2 hd, hζ'.2 hd, add_zero]⟩
  | mk p q hm x y =>
    have h1 : (U.blobComplex C ◁ f ≫ U.sum hu hE ≫ U.push h hD).f m
        (pairing (𝟙 (U.blobComplex C ⊗ N)) hm x y) =
          pairing (U.sum hu hE ≫ U.push h hD) hm x (f.f q y) := by
      rw [← pairing_comp, Category.id_comp, pairing_whiskerLeft]
    rw [h1]
    refine ⟨fun a b hd => ((hε hm x (f.f q y) d).1 a b hd).trans (congrArg _ ?_),
      (hε hm x (f.f q y) d).2⟩
    rw [pairsMap_pairing]
    exact (finsuppTensorFinsupp'_apply_apply ..).symm

theorem IsOnto.mem_of_pairsMap_ne_zero (hf : IsOnto f T) {m : ℕ}
    {ζ : (U.blobComplex C ⊗ N : ChainComplex (ModuleCat.{w} K) ℕ).X m} {a b}
    (h0 : pairsMap (terms U C) (fun q => terms U C' q ∘ₗ (f.f q).hom) m ζ (a, b) ≠ 0) :
    a ∈ diagrams C ∧ b ∈ T := by
  induction ζ using tensor_induction with
  | zero => simp at h0
  | add ζ ζ' hζ hζ' =>
    rw [map_add, Finsupp.add_apply] at h0
    by_cases h1 : pairsMap (terms U C) (fun q => terms U C' q ∘ₗ (f.f q).hom) m ζ (a, b) = 0
    · exact hζ' fun h2 => h0 (by rw [h1, h2, add_zero])
    · exact hζ h1
  | mk p q hm x y =>
    rw [pairsMap_pairing, finsuppTensorFinsupp'_apply_apply] at h0
    exact ⟨(mem_of_terms_ne_zero (left_ne_zero_of_mul h0)).2,
      (hf.mem_range_iff q (f.f q y)).1 ⟨y, rfl⟩ b (right_ne_zero_of_mul h0)⟩

/-- **Chains glued from two parts.** -/
theorem IsOnto.glue (hf : IsOnto f T) (hT : T ⊆ diagrams C') :
    IsOnto (U.blobComplex C ◁ f ≫ U.sum hu hE ≫ U.push h hD) {d | ∃ a ∈ diagrams C, ∃ b ∈ T,
      IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart)
        a b d} := by
  classical
  obtain ⟨ε, key⟩ := exists_terms_glue hu hE h hD f
  let φ (p : ℕ) := terms U C p
  let ψ (q : ℕ) := terms U C' q ∘ₗ (f.f q).hom
  have hmem (m : ℕ) (ζ : (U.blobComplex C ⊗ N : ChainComplex (ModuleCat.{w} K) ℕ).X m) (a b)
      (h0 : pairsMap φ ψ m ζ (a, b) ≠ 0) : a ∈ diagrams C ∧ b ∈ T := hf.mem_of_pairsMap_ne_zero h0
  have hφ : ∀ p, Function.Injective (φ p) := terms_injective U C
  have hψ : ∀ q, Function.Injective (ψ q) := fun q => (terms_injective U C' q).comp (hf.injective q)
  have hdeg₁ : ∀ p x a, φ p x a ≠ 0 → a.1.card = p := fun p x a h => (mem_of_terms_ne_zero h).1
  have hdeg₂ : ∀ q y b, ψ q y b ≠ 0 → b.1.card = q := fun q y b h => (mem_of_terms_ne_zero h).1
  refine ⟨fun m => (injective_iff_map_eq_zero _).2 fun ζ hζ => ?_, fun m z => ⟨?_, fun hz => ?_⟩⟩
  · refine pairsMap_injective hφ hψ hdeg₁ hdeg₂ m (Finsupp.ext fun e => ?_)
    rw [map_zero, Finsupp.zero_apply]
    by_contra h0
    obtain ⟨ha, hb⟩ := hmem m ζ e.1 e.2 h0
    obtain ⟨d, -, hd⟩ := exists_isGlued hu hE h hD ha (hT hb)
    have h1 := (key m ζ d).1 _ _ hd
    rw [hζ, map_zero, Finsupp.zero_apply, eq_comm, ← Units.smul_def, smul_eq_zero_iff_eq] at h1
    exact h0 h1
  · rintro ⟨ζ, rfl⟩ d hd
    by_contra h0
    by_cases h1 : ∃ a b, IsGlued (h.isPart_proj.comp hu.isPart)
      (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d
    · obtain ⟨a, b, hab⟩ := h1
      refine hd (((key m ζ d).1 a b hab).trans ?_)
      by_contra h2
      obtain ⟨ha, hb⟩ := hmem m ζ a b fun h3 => h2 (by rw [h3, smul_zero])
      exact h0 ⟨a, ha, b, hb, hab⟩
    · exact hd ((key m ζ d).2 fun a b hab => h1 ⟨a, b, hab⟩)
  -- the combination of pairs
  let G (e : (Finset (Blob X) × S.Field X) × (Finset (Blob Y) × S.Field Y)) (d) : Prop :=
    IsGlued (h.isPart_proj.comp hu.isPart) (h.isPart_proj.comp (IsSum.symm hu).isPart) e.1 e.2 d ∧
      e.1 ∈ diagrams C ∧ e.2 ∈ T
  let v (e : (Finset (Blob X) × S.Field X) × (Finset (Blob Y) × S.Field Y)) : K :=
    if he : ∃ d, G e d then (ε e.1.1 e.2.1 : ℤ) • terms U D m z he.choose else 0
  have hv {e d} (he : G e d) : v e = (ε e.1.1 e.2.1 : ℤ) • terms U D m z d := by
    have h1 : ∃ d, G e d := ⟨d, he⟩
    simp only [v]
    rw [dif_pos h1, IsGlued.eq hu h h1.choose_spec.1 he.1]
  have hv' {e} (he : v e ≠ 0) : ∃ d, G e d ∧ terms U D m z d ≠ 0 := by
    by_cases h1 : ∃ d, G e d
    · obtain ⟨d, hd⟩ := h1
      refine ⟨d, hd, fun h2 => he ?_⟩
      rw [hv hd, h2, smul_zero]
    · exact absurd (dif_neg h1) he
  have hcard {e} (he : v e ≠ 0) : e.1.1.card + e.2.1.card = m := by
    obtain ⟨d, hd, hd'⟩ := hv' he
    rw [← (mem_of_terms_ne_zero hd').1, ((isGlued_iff hu h).1 hd.1).2, Finset.card_map,
      Finset.card_disjSum]
  have hfin : (Function.support v).Finite := by
    refine ((terms U D m z).support.finite_toSet.biUnion fun d _ =>
      Set.Subsingleton.finite (s := {e | G e d}) fun e he e' he' => ?_).subset fun e he => ?_
    · obtain ⟨h1, h2⟩ := IsGlued.unique hu h he.1 he'.1
      exact Prod.ext h1 h2
    · obtain ⟨d, hd, hd'⟩ := hv' he
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hd')) hd
  suffices hu₀ : ∃ ζ, pairsMap φ ψ m ζ = Finsupp.ofSupportFinite v hfin by
    obtain ⟨ζ, hζ⟩ := hu₀
    refine ⟨ζ, terms_injective U D m (Finsupp.ext fun d => ?_)⟩
    by_cases hd : ∃ e, G e d
    · obtain ⟨e, he⟩ := hd
      refine ((key m ζ d).1 e.1 e.2 he.1).trans ?_
      rw [hζ, Finsupp.ofSupportFinite_coe, hv he, smul_smul]
      norm_cast
      rw [Int.units_mul_self]
      exact one_smul ℤ _
    · have h0 : terms U D m z d = 0 := by
        by_contra h0
        obtain ⟨a, ha, b, hb, hab⟩ := hz d h0
        exact hd ⟨(a, b), hab, ha, hb⟩
      rw [h0]
      by_contra h1
      by_cases h2 : ∃ a b, IsGlued (h.isPart_proj.comp hu.isPart)
        (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d
      · obtain ⟨a, b, hab⟩ := h2
        refine h1 (((key m ζ d).1 a b hab).trans ?_)
        by_contra h3
        obtain ⟨ha, hb⟩ := hmem m ζ a b fun h4 => h3 (by rw [h4, smul_zero])
        exact hd ⟨(a, b), hab, ha, hb⟩
      · exact h1 ((key m ζ d).2 fun a b hab => h2 ⟨a, b, hab⟩)
  refine exists_pairsMap_eq hφ hψ hdeg₁ hdeg₂ (fun e => hcard) (fun b p hp => ?_) fun a q hq => ?_
  · let s : Finset (Blob X) × S.Field X →₀ K := (Finsupp.ofSupportFinite v hfin).comapDomain
      (fun a => (a, b)) fun _ _ _ _ h => (Prod.ext_iff.1 h).1
    suffices hs : s ∈ LinearMap.range (terms U C p) by
      obtain ⟨x, hx⟩ := hs
      exact ⟨x, fun a => congr($hx a)⟩
    by_cases hb : b ∈ T
    · refine mem_range_terms_of_isGlued hu hE h hD (hT hb) (z := z) (ε := fun Q => ε Q b.1)
        (fun a ha => ?_) fun d hd => ?_
      · obtain ⟨d, hd, -⟩ := hv' (e := (a, b)) ha
        have h1 : a.1.card + b.1.card = m := hcard (e := (a, b)) ha
        exact ⟨by omega, hd.2.1, d, hd.1, hv hd⟩
      · obtain ⟨a, ha, b', hb', hab⟩ := hz d hd
        refine ⟨a, b', hab, ?_⟩
        rintro rfl h0
        have h1 := (hv (e := (a, b')) ⟨hab, ha, hb'⟩).symm.trans h0
        rw [← Units.smul_def, smul_eq_zero_iff_eq] at h1
        exact hd h1
    · have hs0 : s = 0 := Finsupp.ext fun a => by_contra fun h0 =>
        let ⟨d, hd, _⟩ := hv' (e := (a, b)) h0
        hb hd.2.2
      exact hs0 ▸ zero_mem _
  · let s : Finset (Blob Y) × S.Field Y →₀ K := (Finsupp.ofSupportFinite v hfin).comapDomain
      (fun b => (a, b)) fun _ _ _ _ h => (Prod.ext_iff.1 h).2
    suffices hs : s ∈ LinearMap.range (terms U C' q) by
      obtain ⟨y, hy⟩ := hs
      obtain ⟨y, rfl⟩ := (hf.mem_range_iff q y).2 fun b hb => by
        obtain ⟨d, hd, -⟩ := hv' (e := (a, b)) fun h0 => hb (congr($hy b).trans h0)
        exact hd.2.2
      exact ⟨y, fun b => congr($hy b)⟩
    by_cases ha : a ∈ diagrams C
    · refine mem_range_terms_of_isGlued (IsSum.symm hu)
        (fun y x z hy hx hyC hxC => hE x y z hx hy hxC hyC) h hD ha (z := z) (ε := fun Q => ε a.1 Q)
        (fun b hb => ?_) fun d hd => ?_
      · obtain ⟨d, hd, -⟩ := hv' (e := (a, b)) hb
        have h1 : a.1.card + b.1.card = m := hcard (e := (a, b)) hb
        exact ⟨by omega, hT hd.2.2, d, hd.1.symm, hv hd⟩
      · obtain ⟨a', ha', b, hb, hab⟩ := hz d hd
        refine ⟨b, a', hab.symm, ?_⟩
        rintro rfl h0
        have h1 := (hv (e := (a', b)) ⟨hab, ha', hb⟩).symm.trans h0
        rw [← Units.smul_def, smul_eq_zero_iff_eq] at h1
        exact hd h1
    · have hs0 : s = 0 := Finsupp.ext fun b => by_contra fun h0 =>
        let ⟨d, hd, _⟩ := hv' (e := (a, b)) h0
        ha hd.2.1
      exact hs0 ▸ zero_mem _

/-- **Relative cycles glued from two parts.** If relative cycles on `X` are boundaries up to chains
with terms in `Q₁`, then so are glued ones, up to chains with terms that are glued from terms one of
which lies in `Q₁` or in `Q₂`. -/
theorem IsOnto.exists_sub (hf : IsOnto f T) (hT : T ⊆ diagrams C')
    {Q₁ : Set (Finset (Blob X) × S.Field X)} (Q₂ : Set (Finset (Blob Y) × S.Field Y))
    {Q : Set (Finset (Blob W) × S.Field W)}
    (hQ : ∀ a b d, IsGlued (h.isPart_proj.comp hu.isPart)
      (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d → (d ∈ Q ↔ a ∈ Q₁ ∨ b ∈ Q₂))
    (hsub : ∀ p x, (∀ a ∉ Q₁, terms U C (p + 1) x a = 0) →
      ∀ a ∉ Q₁, terms U C p ((U.blobComplex C).d (p + 1) p x) a = 0)
    (hrel : ∀ p x, (∀ a ∉ Q₁, terms U C (p - 1) ((U.blobComplex C).d p (p - 1) x) a = 0) →
      ∃ w, ∀ a ∉ Q₁, terms U C p (x - (U.blobComplex C).d (p + 1) p w) a = 0) {m : ℕ}
    {z : (U.blobComplex D).X m}
    (hz : z ∈ LinearMap.range ((U.blobComplex C ◁ f ≫ U.sum hu hE ≫ U.push h hD).f m).hom)
    (hdz : ∀ d ∉ Q, terms U D (m - 1) ((U.blobComplex D).d m (m - 1) z) d = 0) :
    ∃ w ∈ LinearMap.range ((U.blobComplex C ◁ f ≫ U.sum hu hE ≫ U.push h hD).f (m + 1)).hom,
      ∀ d ∉ Q, terms U D m (z - (U.blobComplex D).d (m + 1) m w) d = 0 := by
  obtain ⟨ε, key⟩ := exists_terms_glue hu hE h hD f
  obtain ⟨ζ, rfl⟩ := hz
  set F := U.blobComplex C ◁ f ≫ U.sum hu hE ≫ U.push h hD
  have hF : ∀ i j x, (U.blobComplex D).d i j (F.f i x) = F.f j ((U.blobComplex C ⊗ N).d i j x) :=
    fun i j x => congr($(F.comm i j) x)
  obtain ⟨ω, hω⟩ := exists_pairsMap_sub (φ := terms U C) (ψ := fun q => terms U C' q ∘ₗ (f.f q).hom)
    (deg₁ := fun a => a.1.card) (ζ := ζ) (fun p x a h0 => (mem_of_terms_ne_zero h0).1) Q₂ hsub hrel
    fun a ha b hb => by
      by_contra h0
      obtain ⟨h1, h2⟩ := hf.mem_of_pairsMap_ne_zero h0
      obtain ⟨d, -, hd⟩ := exists_isGlued hu hE h hD h1 (hT h2)
      have h3 := (key _ ((U.blobComplex C ⊗ N).d m (m - 1) ζ) d).1 a b hd
      rw [← hF, hdz d fun h4 => ((hQ a b d hd).1 h4).elim ha hb, eq_comm, ← Units.smul_def,
        smul_eq_zero_iff_eq] at h3
      exact h0 h3
  refine ⟨_, ⟨ω, rfl⟩, fun d hd => ?_⟩
  have h1 : F.f m ζ - (U.blobComplex D).d (m + 1) m (F.f (m + 1) ω) =
      F.f m (ζ - (U.blobComplex C ⊗ N).d (m + 1) m ω) := by rw [hF, map_sub]
  refine (congrArg (terms U D m · d) h1).trans ?_
  by_cases hd' : ∃ a b, IsGlued (h.isPart_proj.comp hu.isPart)
    (h.isPart_proj.comp (IsSum.symm hu).isPart) a b d
  · obtain ⟨a, b, hab⟩ := hd'
    have h2 := (hQ a b d hab).not.1 hd
    rw [not_or] at h2
    rw [(key _ _ d).1 a b hab, hω a h2.1 b h2.2, smul_zero]
  · exact (key _ _ d).2 fun a b hab => hd' ⟨a, b, hab⟩

end Glue

end FurtherProofs.BlobGluing

end

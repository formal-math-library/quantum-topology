/-
Isomorphisms of complexes of elements.
-/
import Canon.Lemmas.FieldTheory.WeissDescentReduction

/-!
# Isomorphisms of complexes of elements

A quasi-isomorphism between complexes given by pieces of groups is carried over to isomorphic
complexes, and an isomorphism restricts to subcomplexes.

* `IsComplexIso`: isomorphisms of complexes.
* `IsQuasiIsoOn.of_isComplexIso`, `IsQuasiIsoOn.map_isComplexIso`: quasi-isomorphisms of isomorphic
  complexes.
-/

/-- The maps `t m` are an isomorphism of the complex with pieces `C' m` to that with pieces
`C m`. -/
structure IsComplexIso {A' A : Type*} [AddCommGroup A'] [AddCommGroup A] (C' : ℤ → Set A')
    (d' : ℤ → A' → A') (C : ℤ → Set A) (d : ℤ → A → A) (t : ℤ → A' →+ A) : Prop where
  /-- Each map is a bijection of the pieces. -/
  bijOn : ∀ m, Set.BijOn (t m) (C' m) (C m)
  /-- Zero lies in every piece of the source. -/
  zero_mem : ∀ m, 0 ∈ C' m
  /-- The pieces of the source are closed under differences. -/
  sub_mem : ∀ m, ∀ a ∈ C' m, ∀ b ∈ C' m, a - b ∈ C' m
  /-- The differential of the source has degree one. -/
  d_mem : ∀ m, ∀ a ∈ C' m, d' m a ∈ C' (m + 1)
  /-- The maps commute with the differentials. -/
  map_d : ∀ m, ∀ a ∈ C' m, t (m + 1) (d' m a) = d m (t m a)

namespace IsComplexIso

variable {A' A : Type*} [AddCommGroup A'] [AddCommGroup A] {C' : ℤ → Set A'} {d' : ℤ → A' → A'}
  {C : ℤ → Set A} {d : ℤ → A → A} {t : ℤ → A' →+ A} (h : IsComplexIso C' d' C d t)

include h

/-- The source of an isomorphism is a complex when the target is. -/
theorem isComplexOn (hC : IsComplexOn C d) : IsComplexOn C' d' where
  zero_mem := h.zero_mem
  sub_mem := h.sub_mem
  d_mem := h.d_mem
  d_sub m a ha b hb := by
    refine (h.bijOn (m + 1)).injOn (h.d_mem m _ (h.sub_mem m a ha b hb))
      (h.sub_mem _ _ (h.d_mem m a ha) _ (h.d_mem m b hb)) ?_
    rw [h.map_d m _ (h.sub_mem m a ha b hb), map_sub, map_sub, h.map_d m a ha, h.map_d m b hb,
      hC.d_sub m _ ((h.bijOn m).mapsTo ha) _ ((h.bijOn m).mapsTo hb)]
  d_d m a ha := by
    refine (h.bijOn (m + 1 + 1)).injOn (h.d_mem _ _ (h.d_mem m a ha)) (h.zero_mem _) ?_
    rw [h.map_d _ _ (h.d_mem m a ha), h.map_d m a ha, hC.d_d m _ ((h.bijOn m).mapsTo ha), map_zero]

/-- The target of an isomorphism is a complex when the source is. -/
theorem isComplexOn_target (hC : IsComplexOn C' d') : IsComplexOn C d := by
  obtain rfl : C = fun m => t m '' C' m := funext fun m => (h.bijOn m).image_eq.symm
  constructor
  · exact fun m => ⟨0, hC.zero_mem m, map_zero _⟩
  · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a - b, hC.sub_mem m a ha b hb, map_sub _ _ _⟩
  · rintro m _ ⟨a, ha, rfl⟩
    exact ⟨d' m a, hC.d_mem m a ha, h.map_d m a ha⟩
  · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_sub, ← h.map_d m _ (hC.sub_mem m a ha b hb), hC.d_sub m a ha b hb, map_sub,
      h.map_d m a ha, h.map_d m b hb]
  · rintro m _ ⟨a, ha, rfl⟩
    rw [← h.map_d m a ha, ← h.map_d _ _ (hC.d_mem m a ha), hC.d_d m a ha, map_zero]

/-- The differential of the previous degree, under the isomorphism. -/
theorem map_d_pred {m : ℤ} {a : A'} (ha : a ∈ C' (m - 1)) :
    t m (d' (m - 1) a) = d (m - 1) (t (m - 1) a) := by
  have := h.map_d (m - 1) a ha
  rwa [sub_add_cancel] at this

/-- An isomorphism of complexes restricts to the preimage of a subcomplex. -/
theorem restrict {C₁' : ℤ → Set A'} {C₁ : ℤ → Set A} (hC₁ : IsComplexOn C₁ d)
    (hsub : ∀ m, C₁ m ⊆ C m) (hC₁' : ∀ m c, c ∈ C₁' m ↔ c ∈ C' m ∧ t m c ∈ C₁ m) :
    IsComplexIso C₁' d' C₁ d t where
  bijOn m := ⟨fun c hc => ((hC₁' m c).1 hc).2,
    (h.bijOn m).injOn.mono fun c hc => ((hC₁' m c).1 hc).1, fun x hx => by
      obtain ⟨c, hc, rfl⟩ := (h.bijOn m).surjOn (hsub m hx)
      exact ⟨c, (hC₁' m c).2 ⟨hc, hx⟩, rfl⟩⟩
  zero_mem m := (hC₁' m _).2 ⟨h.zero_mem m, by
    rw [map_zero]
    exact hC₁.zero_mem m⟩
  sub_mem m a ha b hb := by
    rw [hC₁'] at ha hb ⊢
    refine ⟨h.sub_mem m a ha.1 b hb.1, ?_⟩
    rw [map_sub]
    exact hC₁.sub_mem m _ ha.2 _ hb.2
  d_mem m a ha := by
    rw [hC₁'] at ha ⊢
    refine ⟨h.d_mem m a ha.1, ?_⟩
    rw [h.map_d m a ha.1]
    exact hC₁.d_mem m _ ha.2
  map_d m a ha := h.map_d m a ((hC₁' m a).1 ha).1

end IsComplexIso

/-- **Quasi-isomorphisms of isomorphic complexes.** -/
theorem IsQuasiIsoOn.of_isComplexIso {A' A B' B : Type*} [AddCommGroup A'] [AddCommGroup A]
    [AddCommGroup B'] [AddCommGroup B] {C' : ℤ → Set A'} {dC' : ℤ → A' → A'} {C : ℤ → Set A}
    {dC : ℤ → A → A} {D' : ℤ → Set B'} {dD' : ℤ → B' → B'} {D : ℤ → Set B} {dD : ℤ → B → B}
    {t : ℤ → A' →+ A} {s : ℤ → B' →+ B} {f' : A' → B'} {f : A → B}
    (h : IsQuasiIsoOn C dC D dD f) (ht : IsComplexIso C' dC' C dC t)
    (hs : IsComplexIso D' dD' D dD s) (hf : ∀ m, ∀ c ∈ C' m, f' c ∈ D' m ∧ s m (f' c) = f (t m c)) :
    IsQuasiIsoOn C' dC' D' dD' f' := by
  have hC := ht.isComplexOn h.source
  have hD := hs.isComplexOn h.target
  refine ⟨hC, hD, fun m c hc => (hf m c hc).1, fun m a ha b hb => ?_, fun m c hc => ?_,
    fun m x hx hdx => ?_, fun m c hc hdc y hy hfc => ?_⟩
  · refine (hs.bijOn m).injOn (hf m _ (ht.sub_mem m a ha b hb)).1
      (hs.sub_mem m _ (hf m a ha).1 _ (hf m b hb).1) ?_
    rw [(hf m _ (ht.sub_mem m a ha b hb)).2, _root_.map_sub, _root_.map_sub, (hf m a ha).2,
      (hf m b hb).2,
      h.map_sub m _ ((ht.bijOn m).mapsTo ha) _ ((ht.bijOn m).mapsTo hb)]
  · refine (hs.bijOn (m + 1)).injOn (hf _ _ (ht.d_mem m c hc)).1 (hs.d_mem m _ (hf m c hc).1) ?_
    rw [(hf _ _ (ht.d_mem m c hc)).2, ht.map_d m c hc, hs.map_d m _ (hf m c hc).1, (hf m c hc).2,
      h.map_d m _ ((ht.bijOn m).mapsTo hc)]
  · obtain ⟨c, hc, hdc, y, hy, hcy⟩ := h.exists_cocycle m (s m x) ((hs.bijOn m).mapsTo hx)
      (by rw [← hs.map_d m x hx, hdx, map_zero])
    obtain ⟨c', hc', rfl⟩ := (ht.bijOn m).surjOn hc
    obtain ⟨y', hy', rfl⟩ := (hs.bijOn (m - 1)).surjOn hy
    refine ⟨c', hc', ?_, y', hy', ?_⟩
    · refine (ht.bijOn (m + 1)).injOn (ht.d_mem m c' hc') (ht.zero_mem _) ?_
      rw [ht.map_d m c' hc', hdc, map_zero]
    · refine (hs.bijOn m).injOn (hs.sub_mem m _ (hf m c' hc').1 x hx) (hD.d_pred_mem hy') ?_
      rw [_root_.map_sub, (hf m c' hc').2, hcy, hs.map_d_pred hy']
  · obtain ⟨b, hb, hbc⟩ := h.exists_primitive m (t m c) ((ht.bijOn m).mapsTo hc)
      (by rw [← ht.map_d m c hc, hdc, map_zero]) (s (m - 1) y) ((hs.bijOn (m - 1)).mapsTo hy)
      (by rw [← (hf m c hc).2, hfc, hs.map_d_pred hy])
    obtain ⟨b', hb', rfl⟩ := (ht.bijOn (m - 1)).surjOn hb
    refine ⟨b', hb', (ht.bijOn m).injOn (hC.d_pred_mem hb') hc ?_⟩
    rw [ht.map_d_pred hb', hbc]

/-- **Quasi-isomorphisms of isomorphic complexes**, from the sources of the isomorphisms. -/
theorem IsQuasiIsoOn.map_isComplexIso {A' A B' B : Type*} [AddCommGroup A'] [AddCommGroup A]
    [AddCommGroup B'] [AddCommGroup B] {C' : ℤ → Set A'} {dC' : ℤ → A' → A'} {C : ℤ → Set A}
    {dC : ℤ → A → A} {D' : ℤ → Set B'} {dD' : ℤ → B' → B'} {D : ℤ → Set B} {dD : ℤ → B → B}
    {t : ℤ → A' →+ A} {s : ℤ → B' →+ B} {f' : A' → B'} {f : A → B}
    (h : IsQuasiIsoOn C' dC' D' dD' f') (ht : IsComplexIso C' dC' C dC t)
    (hs : IsComplexIso D' dD' D dD s) (hf : ∀ m, ∀ c ∈ C' m, s m (f' c) = f (t m c)) :
    IsQuasiIsoOn C dC D dD f := by
  have hC := ht.isComplexOn_target h.source
  have hD := hs.isComplexOn_target h.target
  obtain rfl : C = fun m => t m '' C' m := funext fun m => (ht.bijOn m).image_eq.symm
  obtain rfl : D = fun m => s m '' D' m := funext fun m => (hs.bijOn m).image_eq.symm
  refine ⟨hC, hD, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m _ ⟨c, hc, rfl⟩
    exact ⟨f' c, h.map_mem m c hc, hf m c hc⟩
  · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← _root_.map_sub, ← hf m _ (ht.sub_mem m a ha b hb), h.map_sub m a ha b hb,
      _root_.map_sub, hf m a ha, hf m b hb]
  · rintro m _ ⟨c, hc, rfl⟩
    rw [← ht.map_d m c hc, ← hf _ _ (ht.d_mem m c hc), h.map_d m c hc,
      hs.map_d m _ (h.map_mem m c hc), hf m c hc]
  · rintro m _ ⟨x, hx, rfl⟩ hdx
    obtain ⟨c, hc, hdc, y, hy, hcy⟩ := h.exists_cocycle m x hx
      ((hs.bijOn (m + 1)).injOn (hs.d_mem m x hx) (hs.zero_mem _)
        (by rw [hs.map_d m x hx, hdx, map_zero]))
    exact ⟨_, ⟨c, hc, rfl⟩, by rw [← ht.map_d m c hc, hdc, map_zero], _, ⟨y, hy, rfl⟩,
      by rw [← hf m c hc, ← _root_.map_sub, hcy, hs.map_d_pred hy]⟩
  · rintro m _ ⟨c, hc, rfl⟩ hdc _ ⟨y, hy, rfl⟩ hcy
    obtain ⟨b, hb, rfl⟩ := h.exists_primitive m c hc
      ((ht.bijOn (m + 1)).injOn (ht.d_mem m c hc) (ht.zero_mem _)
        (by rw [ht.map_d m c hc, hdc, map_zero])) y hy
      ((hs.bijOn m).injOn (h.map_mem m c hc) (h.target.d_pred_mem hy)
        (by rw [hf m c hc, hcy, hs.map_d_pred hy]))
    exact ⟨_, ⟨b, hb, rfl⟩, (ht.map_d_pred hb).symm⟩

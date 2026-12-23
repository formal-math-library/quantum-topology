import Canon.Lemmas.Links2.Proofs.Farey.Torsion

/-!
# The regions cut out by the folded chords

In a triangulation of the Farey model the boundary edges of the surface are folded: a word of the
group turns their chords round. The folded chords cut the disc into regions, which the group
permutes, and each region is a universal cover of the component. Its cusps are those that no folded
chord separates from the corners of one of its triangles.

## Main definitions

* `Published2.Links.Farey.IsFolded`: the chords of boundary edges.
* `Published2.Links.Farey.region`: the cusps of a region.
* `Published2.Links.Farey.deckGroup`: the words of the group that keep a region.
-/

namespace Published2.Links.Farey

open Canon Canon.Farey Canon.Farey.Triangulation

variable {I : Type*} {G : I → Subgroup ModularWord} {P : Triangulation G} {i : I}
  {A B : Set FareyCusp} {u v a b c d : FareyCusp}

/-- A chord is folded when a word of its group turns it round. It is then a boundary edge. -/
def IsFolded (P : Triangulation G) (i : I) (u v : FareyCusp) : Prop :=
  P.chord i u v ∧ ∃ g ∈ G i, g • u = v ∧ g • v = u

/-- The group keeps folded chords. -/
theorem IsFolded.smul (h : IsFolded P i u v) {g : ModularWord} (hg : g ∈ G i) :
    IsFolded P i (g • u) (g • v) := by
  obtain ⟨h, k, hk, h₁, h₂⟩ := h
  refine ⟨P.invariant i g hg _ _ h, g * k * g⁻¹, mul_mem (mul_mem hg hk) (inv_mem hg), ?_, ?_⟩
  · rw [mul_smul, inv_smul_smul, mul_smul, h₁]
  · rw [mul_smul, inv_smul_smul, mul_smul, h₂]

/-- The cusps that no folded chord separates from a point of the set `A`. -/
def region (P : Triangulation G) (i : I) (A : Set FareyCusp) : Set FareyCusp :=
  {z | ∀ u v, IsFolded P i u v → ∀ a ∈ A, ¬FareyCusp.Crosses u v z a}

/-- The set has a point outside any two given cusps. -/
def IsSpread (A : Set FareyCusp) : Prop := ∀ u v, ∃ a ∈ A, a ≠ u ∧ a ≠ v

/-- Cusps on the same side as a third one are on the same side. -/
theorem not_crosses_trans (h₁ : ¬FareyCusp.Crosses u v a b) (h₂ : ¬FareyCusp.Crosses u v b c)
    (hu : b ≠ u) (hv : b ≠ v) : ¬FareyCusp.Crosses u v a c := by
  rw [FareyCusp.crosses_iff_sbtw] at *
  rw [← toCusp_injective.ne_iff] at hu hv
  simp only [sbtw_iff_lt] at *
  grind

/-- The side of a cusp is the side of the other. -/
theorem crosses_swap (h : FareyCusp.Crosses u v a b) : FareyCusp.Crosses u v b a :=
  FareyCusp.crosses_swap_right.1 h

/-- No folded chord separates two points of a region. -/
theorem not_crosses_of_mem (hA : IsSpread A) (ha : a ∈ region P i A) (hb : b ∈ region P i A)
    (h : IsFolded P i u v) : ¬FareyCusp.Crosses u v a b := by
  obtain ⟨t, ht, hu, hv⟩ := hA u v
  exact not_crosses_trans (ha u v h t ht) (fun h' => hb u v h t ht (crosses_swap h')) hu hv

/-- A region is the region of any spread set of its points. -/
theorem region_eq (hA : IsSpread A) (hB : IsSpread B) (h : B ⊆ region P i A) :
    region P i B = region P i A := by
  ext z
  constructor
  · intro hz u v hf a ha
    obtain ⟨t, ht, hu, hv⟩ := hB u v
    exact not_crosses_trans (hz u v hf t ht) (h ht u v hf a ha) hu hv
  · exact fun hz u v hf b hb => not_crosses_of_mem hA hz (h hb) hf

/-- The group carries regions to regions. -/
theorem smul_mem_region_iff {g : ModularWord} (hg : g ∈ G i) {z : FareyCusp} :
    g • z ∈ region P i ((g • ·) '' A) ↔ z ∈ region P i A := by
  constructor
  · intro h u v hf a ha hc
    exact h _ _ (hf.smul hg) _ ⟨a, ha, rfl⟩ ((ModularWord.crosses_smul g).2 hc)
  · rintro h u v hf _ ⟨a, ha, rfl⟩ hc
    refine h _ _ (hf.smul (inv_mem hg)) a ha ?_
    rwa [← ModularWord.crosses_smul g, smul_inv_smul, smul_inv_smul]

/-- The corners of the triangle to the left of a dart. -/
def corners (x : P.Dart) : Set FareyCusp := {x.src, x.dst, x.apex}

/-- The corners of a triangle are three cusps. -/
theorem isSpread_corners (x : P.Dart) : IsSpread (corners x) := by
  intro u v
  obtain ⟨h₁, h₂, h₃⟩ := FareyCusp.ne_of_sbtw x.isTriangle.1
  by_contra hn
  push Not at hn
  have k₁ := hn x.src (Or.inl rfl)
  have k₂ := hn x.dst (Or.inr (Or.inl rfl))
  have k₃ := hn x.apex (Or.inr (Or.inr rfl))
  by_cases e₁ : x.src = u
  · have e₂ := k₂ fun e => h₁ (e₁.trans e.symm)
    exact h₂ (e₂.trans (k₃ fun e => h₃ (e.trans e₁.symm)).symm)
  · have e₂ := k₁ e₁
    by_cases e₃ : x.dst = u
    · exact h₃ ((k₃ fun e => h₂ (e₃.trans e.symm)).trans e₂.symm)
    · exact h₁ (e₂.trans (k₂ e₃).symm)

/-- No chord separates a cusp from itself. -/
theorem not_crosses_self : ¬FareyCusp.Crosses u v a a := by
  rw [FareyCusp.crosses_iff_sbtw]
  rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact sbtw_asymm h₁ h₂
  · exact sbtw_asymm h₁ h₂

/-- The region of a triangle contains its corners. -/
theorem corners_subset (x : P.Dart) : corners x ⊆ region P x.idx (corners x) := by
  obtain ⟨-, h₁, h₂, h₃⟩ := x.isTriangle
  intro z hz u v hf a ha
  have key : ∀ {z a}, P.chord x.idx z a → ¬FareyCusp.Crosses u v z a :=
    fun h => P.noncrossing _ _ _ _ _ hf.1 h
  rcases hz with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl
  exacts [not_crosses_self, key h₁, key (P.symm _ _ _ h₃), key (P.symm _ _ _ h₁), not_crosses_self,
    key h₂, key h₃, key (P.symm _ _ _ h₂), not_crosses_self]

/-- A chord that separates the third corner of a triangle from a point that it separates from no end
of the first side is that side. -/
theorem eq_of_crosses_apex {x : P.Dart} (huv : P.chord x.idx u v)
    (h₁ : ¬FareyCusp.Crosses u v x.src a) (h₂ : ¬FareyCusp.Crosses u v x.dst a)
    (h : FareyCusp.Crosses u v x.apex a) :
    (u = x.src ∧ v = x.dst) ∨ (u = x.dst ∧ v = x.src) := by
  obtain ⟨hs, h₃, h₄, h₅⟩ := x.isTriangle
  have n₁ := P.noncrossing _ _ _ _ _ huv h₅
  have n₂ := P.noncrossing _ _ _ _ _ huv (P.symm _ _ _ h₄)
  have hne := (FareyCusp.ne_of_sbtw hs).1
  have key : ∀ t, ¬FareyCusp.Crosses u v x.apex t → ¬FareyCusp.Crosses u v t a → t = u ∨ t = v := by
    intro t h₁ h₂
    by_contra hn
    rw [not_or] at hn
    exact not_crosses_trans h₁ h₂ hn.1 hn.2 h
  rcases key _ n₁ h₁ with e | e <;> rcases key _ n₂ h₂ with e' | e'
  exacts [absurd (e.trans e'.symm) hne, Or.inl ⟨e.symm, e'.symm⟩, Or.inr ⟨e'.symm, e.symm⟩,
    absurd (e.trans e'.symm) hne]

/-- A side of a triangle with its ends in a region has the third corner in the region, or else it is
folded and the third corner of the triangle on the other side is in the region. -/
theorem apex_mem_region (hAA : A ⊆ region P i A) {x : P.Dart} (hx : x.idx = i)
    (h₁ : x.src ∈ region P i A) (h₂ : x.dst ∈ region P i A) :
    x.apex ∈ region P i A ∨ (IsFolded P i x.src x.dst ∧ x.rev.apex ∈ region P i A) := by
  subst hx
  rw [or_iff_not_imp_left]
  intro h
  simp only [region, Set.mem_ofPred_eq, not_forall, not_not] at h
  obtain ⟨u, v, hf, a, ha, hc⟩ := h
  have hcr : IsFolded P x.idx x.src x.dst ∧ FareyCusp.Crosses x.src x.dst x.apex a := by
    rcases eq_of_crosses_apex hf.1 (h₁ u v hf a ha) (h₂ u v hf a ha) hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hf, hc⟩
    · obtain ⟨h, g, hg, h₃, h₄⟩ := hf
      exact ⟨⟨x.chord, g, hg, h₄, h₃⟩, FareyCusp.crosses_swap_left.1 hc⟩
  refine ⟨hcr.1, fun u' v' hf' a' ha' hc' => ?_⟩
  have hcr' : FareyCusp.Crosses x.src x.dst x.rev.apex a' := by
    rcases eq_of_crosses_apex (x := x.rev) hf'.1 (h₂ u' v' hf' a' ha') (h₁ u' v' hf' a' ha') hc'
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact FareyCusp.crosses_swap_left.1 hc'
    · exact hc'
  refine hAA ha' _ _ hcr.1 a ha (FareyCusp.crosses_iff_sbtw.2 (Or.inr ⟨?_, ?_⟩))
  · rcases FareyCusp.crosses_iff_sbtw.1 hcr.2 with ⟨h₃, -⟩ | ⟨h₃, -⟩
    · exact absurd h₃ (sbtw_asymm (sbtw_cyclic_left x.isTriangle.1))
    · exact h₃
  · rcases FareyCusp.crosses_iff_sbtw.1 hcr' with ⟨-, h₃⟩ | ⟨-, h₃⟩
    · exact h₃
    · exact absurd h₃ (sbtw_asymm (sbtw_cyclic_left x.rev.isTriangle.1))

/-- The image of a dart under a word of its group. -/
def smulDart (x : P.Dart) {g : ModularWord} (hg : g ∈ G x.idx) : P.Dart :=
  ⟨x.idx, g • x.src, g • x.dst, P.invariant _ g hg _ _ x.chord⟩

/-- The group carries triangles to triangles. -/
theorem apex_smulDart (x : P.Dart) {g : ModularWord} (hg : g ∈ G x.idx) :
    (smulDart x hg).apex = g • x.apex :=
  (Dart.Rel.smul_apex (x := x) (y := smulDart x hg) rfl hg rfl rfl).symm

/-- The corners of the image of a triangle. -/
theorem image_corners (x : P.Dart) {g : ModularWord} (hg : g ∈ G x.idx) :
    (g • ·) '' corners x = corners (smulDart x hg) := by
  simp only [corners, Set.image_insert_eq, Set.image_singleton, apex_smulDart]
  rfl

/-- A word that carries a triangle of a region into the region keeps the region. -/
theorem smul_mem_region_iff_of_subset (hA : IsSpread A) {x : P.Dart} {g : ModularWord}
    (hg : g ∈ G x.idx) (hx : corners x ⊆ region P x.idx A)
    (hgx : corners (smulDart x hg) ⊆ region P x.idx A) (z : FareyCusp) :
    g • z ∈ region P x.idx A ↔ z ∈ region P x.idx A := by
  have h := smul_mem_region_iff (P := P) (A := corners x) hg (z := z)
  rwa [image_corners x hg, region_eq hA (isSpread_corners x) hx,
    region_eq hA (isSpread_corners _) hgx] at h

/-- A word that carries the two ends of a side of a region into the region acts on this side as a
word that keeps the region, up to the order of the ends. -/
theorem exists_smul_eq (hA : IsSpread A) (hAA : A ⊆ region P i A) {x : P.Dart} (hx : x.idx = i)
    (h₁ : x.src ∈ region P i A) (h₂ : x.dst ∈ region P i A) {g : ModularWord} (hg : g ∈ G i)
    (h₃ : g • x.src ∈ region P i A) (h₄ : g • x.dst ∈ region P i A) :
    ∃ k ∈ G i, (∀ z, k • z ∈ region P i A ↔ z ∈ region P i A) ∧
      (k • x.src = g • x.src ∧ k • x.dst = g • x.dst ∨
        k • x.src = g • x.dst ∧ k • x.dst = g • x.src) := by
  -- when the third corner lies in the region
  have key : ∀ y : P.Dart, y.idx = i → y.src ∈ region P i A → y.dst ∈ region P i A →
      y.apex ∈ region P i A → g • y.src ∈ region P i A → g • y.dst ∈ region P i A →
      ∃ k ∈ G i, (∀ z, k • z ∈ region P i A ↔ z ∈ region P i A) ∧
        (k • y.src = g • y.src ∧ k • y.dst = g • y.dst ∨
          k • y.src = g • y.dst ∧ k • y.dst = g • y.src) := by
    rintro y rfl h₁ h₂ h₃ h₄ h₅
    have hy : corners y ⊆ region P y.idx A := by
      rintro z (rfl | rfl | rfl)
      exacts [h₁, h₂, h₃]
    rcases apex_mem_region hAA (x := smulDart y hg) rfl h₄ h₅ with h | ⟨⟨-, k, hk, h₆, h₇⟩, h⟩
    · refine ⟨g, hg, smul_mem_region_iff_of_subset hA hg hy ?_, Or.inl ⟨rfl, rfl⟩⟩
      rintro z (rfl | rfl | rfl)
      exacts [h₄, h₅, h]
    · change k • g • y.src = g • y.dst at h₆
      change k • g • y.dst = g • y.src at h₇
      have hkg : k * g ∈ G y.idx := mul_mem hk hg
      refine ⟨k * g, hkg, smul_mem_region_iff_of_subset hA hkg hy ?_, Or.inr ?_⟩
      · have h₈ : k • (smulDart y hg).apex = (smulDart y hg).rev.apex :=
          Dart.Rel.smul_apex (x := smulDart y hg) (y := (smulDart y hg).rev) rfl hk h₆ h₇
        rw [apex_smulDart] at h₈
        rintro z (rfl | rfl | rfl)
        · show (k * g) • y.src ∈ _
          rw [mul_smul, h₆]; exact h₅
        · show (k * g) • y.dst ∈ _
          rw [mul_smul, h₇]; exact h₄
        · rw [apex_smulDart, mul_smul, h₈]; exact h
      · rw [mul_smul, mul_smul]
        exact ⟨h₆, h₇⟩
  rcases apex_mem_region hAA hx h₁ h₂ with h | ⟨-, h⟩
  · exact key x hx h₁ h₂ h h₃ h₄
  · obtain ⟨k, hk, hk', h'⟩ := key x.rev hx h₂ h₁ h h₄ h₃
    exact ⟨k, hk, hk', h'.imp And.symm And.symm⟩

/-- A word of finite order that keeps a region is the identity. -/
theorem eq_one_of_isOfFinOrder (hA : IsSpread A) (hAA : A ⊆ region P i A) {g : ModularWord}
    (hg : g ∈ G i) (hgA : ∀ z, g • z ∈ region P i A ↔ z ∈ region P i A) (h : IsOfFinOrder g) :
    g = 1 := by
  by_contra h1
  obtain ⟨u, v, huv, h₁, h₂⟩ := exists_reversed (P := P) hg h h1
  obtain ⟨a, ha, hu, hv⟩ := hA u v
  refine not_crosses_of_mem hA (hAA ha) ((hgA a).2 (hAA ha)) ⟨huv, g, hg, h₁, h₂⟩
    (FareyCusp.crosses_iff_sbtw.2 ?_)
  rcases FareyCusp.sbtw_or_sbtw (P.ne _ _ _ huv) hu hv with h | h
  · refine Or.inl ⟨h, ?_⟩
    have := (ModularWord.sbtw_smul g).2 h
    rwa [h₁, h₂] at this
  · refine Or.inr ⟨?_, h⟩
    have := (ModularWord.sbtw_smul g).2 h
    rwa [h₁, h₂] at this

open Classical in
/-- The group carries every chord into a given region of its component. -/
theorem exists_smul_mem (hAA : A ⊆ region P i A) {x : P.Dart} (hx : x.idx = i)
    (h₁ : x.src ∈ region P i A) (h₂ : x.dst ∈ region P i A) (h : P.chord i u v) :
    ∃ g ∈ G i, g • u ∈ region P i A ∧ g • v ∈ region P i A := by
  -- the chords with this property form a triangulation
  let Q : Triangulation G :=
    { chord := fun j u v => P.chord j u v ∧
        (j = i → ∃ g ∈ G i, g • u ∈ region P i A ∧ g • v ∈ region P i A)
      symm := fun j u v h => ⟨P.symm _ _ _ h.1, fun hj => by
        obtain ⟨g, hg, h₁, h₂⟩ := h.2 hj
        exact ⟨g, hg, h₂, h₁⟩⟩
      ne := fun j u v h => P.ne _ _ _ h.1
      noncrossing := fun j _ _ _ _ h h' => P.noncrossing j _ _ _ _ h.1 h'.1
      finite_crossing := fun j u v => (P.finite_crossing j u v).subset fun _ h => ⟨h.1.1, h.2⟩
      exists_apex := fun j u v h => by
        obtain ⟨c, hs, hc, hc'⟩ := P.exists_apex j u v h.1
        by_cases hj : j = i
        · subst hj
          obtain ⟨g, hg, h₁, h₂⟩ := h.2 rfl
          let y : P.Dart := ⟨j, u, v, h.1⟩
          obtain rfl : c = y.apex :=
            Triangulation.IsTriangle.apex_unique ⟨hs, h.1, hc, hc'⟩ y.isTriangle
          refine ⟨y.apex, hs, ?_⟩
          rcases apex_mem_region hAA (x := smulDart y hg) rfl h₁ h₂ with h₃ |
            ⟨⟨-, k, hk, h₄, h₅⟩, h₃⟩
          · rw [apex_smulDart] at h₃
            exact ⟨⟨hc, fun _ => ⟨g, hg, h₂, h₃⟩⟩, hc', fun _ => ⟨g, hg, h₃, h₁⟩⟩
          · have h₈ : k • (smulDart y hg).apex = (smulDart y hg).rev.apex :=
              Dart.Rel.smul_apex (x := smulDart y hg) (y := (smulDart y hg).rev) rfl hk h₄ h₅
            rw [apex_smulDart, ← mul_smul] at h₈
            change k • g • u = g • v at h₄
            change k • g • v = g • u at h₅
            rw [← mul_smul] at h₄ h₅
            rw [← h₈] at h₃
            exact ⟨⟨hc, fun _ => ⟨k * g, mul_mem hk hg, h₅ ▸ h₁, h₃⟩⟩, hc',
              fun _ => ⟨k * g, mul_mem hk hg, h₃, h₄ ▸ h₂⟩⟩
        · exact ⟨c, hs, ⟨hc, fun e => absurd e hj⟩, hc', fun e => absurd e hj⟩
      invariant := fun j k hk u v h => ⟨P.invariant j k hk _ _ h.1, fun hj => by
        subst hj
        obtain ⟨g, hg, h₁, h₂⟩ := h.2 rfl
        refine ⟨g * k⁻¹, mul_mem hg (inv_mem hk), ?_⟩
        rw [mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
        exact ⟨h₁, h₂⟩⟩
      finite_orbits := by
        obtain ⟨s, hs, h⟩ := P.finite_orbits
        exact ⟨s, hs, fun j u v h' => h j u v h'.1⟩
      free := fun j g hg a b c hs h₁ h₂ h₃ => P.free j g hg a b c hs h₁.1 h₂.1 h₃.1
      halfTurn := fun j g hg a b h => P.halfTurn j g hg a b h.1
      nonempty := fun j => by
        by_cases hj : j = i
        · subst hj
          subst hx
          exact ⟨x.src, x.dst, x.chord,
            fun _ => ⟨1, one_mem _, by simpa using h₁, by simpa using h₂⟩⟩
        · obtain ⟨a, b, h⟩ := P.nonempty j
          exact ⟨a, b, h, fun e => absurd e hj⟩ }
  have hQ : Q = P := eq_of_forall_chord fun _ _ _ h => h.1
  have h' : Q.chord i u v := hQ ▸ h
  exact h'.2 rfl

end Published2.Links.Farey

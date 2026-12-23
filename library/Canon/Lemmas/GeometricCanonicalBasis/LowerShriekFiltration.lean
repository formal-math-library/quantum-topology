import Canon.Lemmas.GeometricCanonicalBasis.ClosedFiltration
import Canon.Lemmas.GeometricCanonicalBasis.GoodDescent
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekTriangle

/-!
# Direct images with compact support and locally closed pieces

Let `X` be the disjoint union of a closed subscheme and of finitely many locally closed pieces. We
show that the direct image with compact support of a complex on `X` is put together from those of
its inverse images on the closed subscheme and on the pieces.

## Main results

* `AdicComplex.prop_lowerShriek_of_isImmersion`: this statement.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

namespace ComparisonTheorems.GeometricCanonicalBasis.AdicComplex

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X T T' S : Scheme.{u}}

/-- The direct image with compact support along `g ≫ f` of the inverse image along `g`, for a
composition `g` of two morphisms. -/
theorem nonempty_lowerShriek_pullback_comp_iso {g : T' ⟶ T} {t : T ⟶ X} {t' : T' ⟶ X}
    (w : g ≫ t = t') (f : X ⟶ S) [IsCompactifiable ℓ k (g ≫ t ≫ f)] [IsCompactifiable ℓ k (t' ≫ f)]
    (K : AdicComplex ℓ X) :
    Nonempty ((lowerShriek ℓ k (g ≫ t ≫ f)).obj ((pullback ℓ g).obj ((pullback ℓ t).obj K)) ≅
      (lowerShriek ℓ k (t' ≫ f)).obj ((pullback ℓ t').obj K)) := by
  suffices ∀ (a b : T' ⟶ S) (_ : a = b) [IsCompactifiable ℓ k a] [IsCompactifiable ℓ k b]
      {L M : AdicComplex ℓ T'} (_ : L ≅ M),
      Nonempty ((lowerShriek ℓ k a).obj L ≅ (lowerShriek ℓ k b).obj M) from
    this _ _ (by rw [← w, Category.assoc]) ((pullbackComp' w).app K).symm
  rintro a _ rfl _ _ L M e
  exact ⟨(lowerShriek ℓ k a).mapIso e⟩

/-- The direct image with compact support of a complex is that of its inverse image on a closed
subscheme with the same points. -/
theorem nonempty_lowerShriek_iso_of_surjective (t : T ⟶ X) [IsClosedImmersion t]
    (ht : Function.Surjective t) (f : X ⟶ S) [IsCompactifiable ℓ k f] {K : AdicComplex ℓ X}
    (hK : K.IsConstructible) : Nonempty ((lowerShriek ℓ k f).obj K ≅
      (lowerShriek ℓ k (t ≫ f)).obj ((pullback ℓ t).obj K)) := by
  have h := isRecollement (ℓ := ℓ) (i := t) (j := Scheme.emptyTo X) (by
    rw [ht.range_eq, Set.range_eq_empty]
    exact isCompl_top_bot)
  have := h.isIso_unit_app (K := K) (isZero_of_isEmpty _)
  obtain ⟨e⟩ := nonempty_lowerShriek_pushforward_iso (k := k) t f (hK.pullback t)
  exact ⟨(lowerShriek ℓ k f).mapIso (asIso ((pullbackPushforwardAdjunction ℓ t).unit.app K)) ≪≫ e⟩

/-- The direct image with compact support of the inverse image of a complex on a closed subscheme
depends on the points of the latter only. -/
theorem nonempty_lowerShriek_iso_of_range_eq {t : T ⟶ X} {t' : T' ⟶ X} [IsClosedImmersion t]
    [IsClosedImmersion t'] (h : Set.range t = Set.range t') (f : X ⟶ S) [IsCompactifiable ℓ k f]
    {K : AdicComplex ℓ X} (hK : K.IsConstructible) :
    Nonempty ((lowerShriek ℓ k (t ≫ f)).obj ((pullback ℓ t).obj K) ≅
      (lowerShriek ℓ k (t' ≫ f)).obj ((pullback ℓ t').obj K)) := by
  have h₁ : Function.Surjective (Limits.pullback.fst t t') := by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst, ← h, Set.preimage_range]
  have h₂ : Function.Surjective (Limits.pullback.snd t t') := by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd, h, Set.preimage_range]
  obtain ⟨e₁⟩ := nonempty_lowerShriek_iso_of_surjective (k := k) _ h₁ (t ≫ f) (hK.pullback t)
  obtain ⟨e₂⟩ := nonempty_lowerShriek_iso_of_surjective (k := k) _ h₂ (t' ≫ f) (hK.pullback t')
  obtain ⟨e₃⟩ := nonempty_lowerShriek_pullback_comp_iso (k := k)
    (pullback.condition (f := t) (g := t')) f K
  obtain ⟨e₄⟩ := nonempty_lowerShriek_pullback_comp_iso (k := k) (rfl : pullback.snd t t' ≫ t' = _)
    f K
  exact ⟨e₁ ≪≫ e₃ ≪≫ e₄.symm ≪≫ e₂.symm⟩

/-- **The filtration of direct images with compact support.** Let `X` be the disjoint union of a
closed subscheme and of finitely many reduced locally closed pieces `C j`, and let the former and
the first pieces form a closed subset, for every number of pieces. If a property of complexes passes
to extensions, then the direct image with compact support of a complex on `X` has it if the direct
images with compact support of the inverse images on the closed subscheme and on the pieces do. -/
theorem prop_lowerShriek_of_isImmersion {N : ℕ} {C : Fin N → Scheme.{u}} [∀ j, IsReduced (C j)]
    (t : T ⟶ X) [IsClosedImmersion t] (c : ∀ j, C j ⟶ X) [∀ j, IsImmersion (c j)]
    (hd : ∀ j, Disjoint (Set.range t) (Set.range (c j)))
    (hd' : Pairwise fun j j' => Disjoint (Set.range (c j)) (Set.range (c j')))
    (hu : Set.range t ∪ ⋃ j, Set.range (c j) = Set.univ)
    (hc : ∀ n : ℕ, IsClosed (Set.range t ∪ {x | ∃ j : Fin N, j < n ∧ x ∈ Set.range (c j)}))
    (f : X ⟶ S) [IsCompactifiable ℓ k f] (P : ObjectProperty (AdicComplex ℓ S))
    [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] {K : AdicComplex ℓ X}
    (hK : K.IsConstructible) (h₀ : P ((lowerShriek ℓ k (t ≫ f)).obj ((pullback ℓ t).obj K)))
    (h : ∀ j, P ((lowerShriek ℓ k (c j ≫ f)).obj ((pullback ℓ (c j)).obj K))) :
    P ((lowerShriek ℓ k f).obj K) := by
  let W (n : ℕ) : Closeds X := ⟨_, hc n⟩
  let w (n : ℕ) := (vanishingIdeal (W n)).subschemeι
  have hw (n : ℕ) : Set.range (w n) = W n := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
  suffices ∀ n ≤ N, P ((lowerShriek ℓ k (w n ≫ f)).obj ((pullback ℓ (w n)).obj K)) by
    obtain ⟨e⟩ := nonempty_lowerShriek_iso_of_surjective (k := k) (w N) (by
      rw [← Set.range_eq_univ, hw, ← hu]
      refine congrArg (Set.range t ∪ ·) (Set.ext fun x => ?_)
      simp) f hK
    exact P.prop_of_iso e.symm (this N le_rfl)
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨e⟩ := nonempty_lowerShriek_iso_of_range_eq (k := k) (t := t) (t' := w 0) (by
      rw [hw]
      simp [W]) f hK
    exact P.prop_of_iso e h₀
  | succ n ih =>
    intro hn
    let j : Fin N := ⟨n, hn⟩
    have hW (x : X) : x ∈ W (n + 1) ↔ x ∈ W n ∨ x ∈ Set.range (c j) := by
      refine (or_congr_right ⟨?_, ?_⟩).trans or_assoc.symm
      · rintro ⟨i, hi, hx⟩
        obtain hi | hi := Nat.lt_succ_iff_lt_or_eq.1 hi
        · exact .inl ⟨i, hi, hx⟩
        · obtain rfl : i = j := Fin.ext hi
          exact .inr hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, hi.trans n.lt_succ_self, hx⟩
        · exact ⟨j, n.lt_succ_self, hx⟩
    have hW' (x : X) (h₁ : x ∈ W n) (h₂ : x ∈ Set.range (c j)) : False := by
      obtain h₁ | ⟨i, hi, h₁⟩ := h₁
      · exact Set.disjoint_left.1 (hd j) h₁ h₂
      · exact Set.disjoint_left.1 (hd' fun h => hi.ne (congrArg Fin.val h)) h₁ h₂
    obtain ⟨a, ha⟩ := exists_lift_vanishingIdeal (w n) (W (n + 1)) fun x =>
      (hW _).2 (.inl ((hw n).le ⟨x, rfl⟩))
    obtain ⟨b, hb⟩ := exists_lift_vanishingIdeal (c j) (W (n + 1)) fun x => (hW _).2 (.inr ⟨x, rfl⟩)
    have ha' (x) : w (n + 1) (a x) = w n x := congrArg (fun f : _ ⟶ X => f x) ha
    have hb' (x) : w (n + 1) (b x) = c j x := congrArg (fun f : _ ⟶ X => f x) hb
    have hinj : Function.Injective (w (n + 1)) := (w (n + 1)).isEmbedding.injective
    have hab : IsCompl (Set.range a) (Set.range b) := by
      refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
      · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        exact hW' (w n x) ((hw n).le ⟨x, rfl⟩) ⟨y, by rw [← ha', ← hy, hb']⟩
      · obtain h | ⟨y, hy⟩ := (hW _).1 ((hw (n + 1)).le ⟨x, rfl⟩)
        · obtain ⟨y, hy⟩ := (hw n).ge h
          exact .inl ⟨y, hinj (by rw [ha', hy])⟩
        · exact .inr ⟨y, hinj (by rw [hb', hy])⟩
    have : IsClosedImmersion (a ≫ w (n + 1)) := ha ▸ inferInstance
    have : IsClosedImmersion a := .of_comp a (w (n + 1))
    have : IsImmersion (b ≫ w (n + 1)) := hb ▸ inferInstance
    have : IsImmersion b := .of_comp b (w (n + 1))
    have : IsOpenImmersion b := isOpenImmersion_of_isImmersion b (by
      rw [← hab.compl_eq]
      exact a.isClosedEmbedding.isClosed_range.isOpen_compl)
    obtain ⟨s, _, _⟩ := IsCompactifiable.exists_locallyOfFiniteType_source (k := k) ℓ f
    have := isNoetherian_of_finiteType s
    have : NoetherianSpace (C j) := (c j).isEmbedding.isInducing.noetherianSpace
    have : QuasiCompact b := quasiCompact_of_noetherianSpace_source b
    obtain ⟨_, _, _, hT⟩ := exists_triangle_lowerShriek (k := k) hab (w (n + 1) ≫ f)
      (hK.pullback (w (n + 1)))
    obtain ⟨e₁⟩ := nonempty_lowerShriek_pullback_comp_iso (k := k) ha f K
    obtain ⟨e₂⟩ := nonempty_lowerShriek_pullback_comp_iso (k := k) hb f K
    exact P.ext_of_isTriangulatedClosed₂ _ hT (P.prop_of_iso e₂.symm (h j))
      (P.prop_of_iso e₁.symm (ih (Nat.le_of_succ_le hn)))

end ComparisonTheorems.GeometricCanonicalBasis.AdicComplex

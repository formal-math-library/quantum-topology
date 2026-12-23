import Canon.Lemmas.GeometricCanonicalBasis.FlagSchemeBasic
import Canon.Lemmas.GeometricCanonicalBasis.InductionSquare
import Canon.Lemmas.GeometricCanonicalBasis.Sink.ClosedStratum

/-!
# Flags at a sink

Let `i` be a sink of a quiver and let `V` be a family of representations whose image at `i` is a
subrepresentation `W` of constant rank. The flags of `V` whose first quotient is `V / W` are the
flags of `W`.

## Main results

* `exists_isPullback_of_sink`: the scheme of these flags.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ}
  {t w : I → ℕ} {ν : Fin 1 → I → ℕ} {ν' : Fin m → I → ℕ} {S : Scheme.{u}}

/-- Let `s` be a family of exact sequences `0 → W → V → T → 0` of representations. The flags of `V`
whose first step is `W` are the flags of `W`. -/
theorem exists_isPullback_subMap (hν : ν 0 = t)
    {ρ : flagScheme out inn k (t + w) (Fin.append ν ν') ⟶ flagScheme out inn k (t + w) ![t, w]}
    (hρ : ρ ≫ flagMap out inn k (t + w) ![t, w] = flagMap out inn k (t + w) (Fin.append ν ν'))
    (hρ' : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k (t + w) (Fin.append ν ν')) (i : I)
      (s : T), (flagPoint (f ≫ ρ) i).sub s 1 = (flagPoint f i).sub s ⟨1, by omega⟩)
    (s : S ⟶ sequenceScheme out inn k t w) :
    ∃ (Q : Scheme.{u}) (e : Q ⟶ flagScheme out inn k (t + w) (Fin.append ν ν'))
      (e' : Q ⟶ flagScheme out inn k w ν') (q : Q ⟶ S),
      IsPullback e q ρ (s ≫ imageMap out inn k t w) ∧
        IsPullback e' q (flagMap out inn k w ν') (s ≫ subMap out inn k t w) := by
  have := isIso_flagMap out inn k t ν hν
  have sq := IsPullback.of_hasPullback (flagMap out inn k w ν') (subMap out inn k t w)
  obtain ⟨e, -, he⟩ := exists_isPullback_coarsening (ν := ν) (ν' := ν') (β := pullback.fst _ _)
    (α := pullback.snd (flagMap out inn k w ν') (subMap out inn k t w) ≫
      quotMap out inn k t w ≫ inv (flagMap out inn k t ν)) (by simp) sq.w
    (fun T x y z hx hy => ⟨sq.lift y z hy, ⟨by simp [← reassoc_of% hx], by simp, by simp⟩,
      fun l hl => sq.hom_ext (by simp [hl]) (by simp [hl])⟩) hρ hρ'
  have sq' := IsPullback.of_hasPullback
    (pullback.snd (flagMap out inn k w ν') (subMap out inn k t w)) s
  exact ⟨_, _, _, _, sq'.paste_horiz he, sq'.paste_horiz sq⟩

/-- Let `i` be a sink, let `t` vanish at the other vertices, and let `s` be a family of exact
sequences `0 → W → V → T → 0` of representations such that the rank of `V` at `i` is maximal. The
flags of `V` of the type `(t, ν')` are the flags of `W` of the type `ν'`. -/
theorem exists_isPullback_of_sink {i : I} {ν'' : Fin 2 → I → ℕ} (hi : ∀ h, out h ≠ i)
    (ht : ∀ j ≠ i, t j = 0) (hν₀ : ν'' 0 i = t i + 1) (hν₁ : ν'' 1 i = w i - 1)
    (hν₂ : ∀ j ≠ i, ν'' 0 j = 0 ∧ ν'' 1 j = w j) (hν : ν 0 = t) (hν' : ∑ r, ν' r = w)
    {s : S ⟶ sequenceScheme out inn k t w} {x : S ⟶ repSpace out inn k (t + w)}
    (hs : (s ≫ imageMap out inn k t w) ≫ flagMap out inn k (t + w) ![t, w] = x)
    (hx : ∀ p, x p ∉ Set.range (flagMap out inn k (t + w) ν'')) :
    ∃ (Q : Scheme.{u}) (e : Q ⟶ flagScheme out inn k (t + w) (Fin.append ν ν'))
      (e' : Q ⟶ flagScheme out inn k w ν') (q : Q ⟶ S),
      IsPullback e q (flagMap out inn k (t + w) (Fin.append ν ν')) x ∧
        IsPullback e' q (flagMap out inn k w ν') (s ≫ subMap out inn k t w) := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_coarsening (out := out) (inn := inn) (k := k) (ν := ν) (ν' := ν')
    (by simpa using hν) hν'
  obtain ⟨Q, e, e', q, h, h'⟩ := exists_isPullback_subMap hν hρ hρ' s
  refine ⟨Q, e, e', q, ?_, h'⟩
  have h₁ : IsPullback (s ≫ imageMap out inn k t w) (𝟙 S) (flagMap out inn k (t + w) ![t, w]) x :=
    isPullback_of_existsUnique (by rw [hs, Category.id_comp]) fun T f g hfg =>
      ⟨g, ⟨eq_of_comp_flagMap_eq hi ht hν₀ hν₁ hν₂ (by rw [Category.assoc, hs, hfg]) fun p => by
        rw [Category.assoc, hs]; exact hx _, Category.comp_id g⟩, fun l hl => by
          rw [← hl.2, Category.comp_id]⟩
  simpa [hρ] using h.paste_vert h₁

end ComparisonTheorems.GeometricCanonicalBasis

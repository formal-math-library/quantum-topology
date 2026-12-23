import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Codimension
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse
import Mathlib.Topology.NoetherianSpace

/-!
# Chains of open substacks

The open substacks of a noetherian stack satisfy the ascending chain condition. So the complement of
an open substack has irreducible components: outside a smaller closed substack it agrees with an
irreducible closed substack.

## Main results

* `FurtherNotions.WebsterWilliamson.wellFounded_openPart`: the ascending chain condition.
* `FurtherNotions.WebsterWilliamson.exists_isIrreducibleComplement`: the irreducible components.
-/

open WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k}

variable (S) in
/-- There is a largest open substack. -/
theorem exists_openPart_eq_top : ∃ V : OpenPart S, V.1 = ⊤ :=
  ⟨⟨⊤, fun _ _ _ _ ↦ ⟨⊤, fun _ _ _ f ↦ iff_of_true trivial (Ideal.map_top f)⟩⟩, rfl⟩

/-- The open substacks satisfy the ascending chain condition, if there is a point with values in a
noetherian ring whose images are all points with values in fields. -/
theorem wellFounded_openPart {T : Type} [CommRing T] [Algebra k T] [IsNoetherianRing T]
    {x : S.Points T} (hx : ∀ (L : Type) [Field L] [Algebra k L] (y : S.Points L),
      ∃ f : T →ₐ[k] L, mapPoint f x = y) : WellFounded fun U V : OpenPart S ↦ V.1 < U.1 := by
  choose I hI using fun U : OpenPart S ↦ U.2 T x
  let θ (U : OpenPart S) : TopologicalSpace.Opens (PrimeSpectrum T) :=
    ⟨(PrimeSpectrum.zeroLocus (I U : Set T))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  have h (U : OpenPart S) {L : Type} [Field L] [Algebra k L] (g : T →ₐ[k] L) :
      mapPoint g x ∈ U.1 L ↔ (⟨RingHom.ker g.toRingHom, RingHom.ker_isPrime _⟩ :
        PrimeSpectrum T) ∈ θ U :=
    (hI U L g).trans (map_eq_top_iff_not_le_ker g.toRingHom (I U))
  have key {U V : OpenPart S} (hUV : θ U ≤ θ V) : U.1 ≤ V.1 := fun A _ _ y hy ↦
    OpenPart.mem_of_forall_field fun L _ _ f ↦ by
      obtain ⟨g, hg⟩ := hx L (mapPoint f y)
      rw [← hg, h]
      exact hUV ((h U g).1 (hg ▸ OpenPart.map f hy))
  have key' {U V : OpenPart S} (hUV : U.1 ≤ V.1) : θ U ≤ θ V := fun P hP ↦ by
    let q : T →ₐ[k] FractionRing (T ⧸ P.asIdeal) :=
      (IsScalarTower.toAlgHom k (T ⧸ P.asIdeal) _).comp (Ideal.Quotient.mkₐ k P.asIdeal)
    have hq : (⟨RingHom.ker q.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum T) = P :=
      PrimeSpectrum.ext (Ideal.ext fun a ↦ (map_eq_zero_iff _
        (IsFractionRing.injective (T ⧸ P.asIdeal) _)).trans Ideal.Quotient.eq_zero_iff_mem)
    rw [← hq] at hP ⊢
    exact (h V q).1 (hUV _ _ _ ((h U q).2 hP))
  exact Subrelation.wf (fun {U V} hUV ↦ (key' hUV.le).lt_of_not_ge fun h ↦ hUV.not_ge (key h))
    (InvImage.wf θ (wellFounded_gt (α := TopologicalSpace.Opens (PrimeSpectrum T))))

/-- Two open substacks that meet an irreducible closed substack have a common part that meets it. -/
theorem exists_le_of_isIrreducibleComplement {U V W : OpenPart S}
    (hU : Adic.IsIrreducibleComplement U) (hV : ¬ V.1 ≤ U.1) (hW : ¬ W.1 ≤ U.1) :
    ∃ V' : OpenPart S, V'.1 ≤ V.1 ∧ V'.1 ≤ W.1 ∧ ¬ V'.1 ≤ U.1 := by
  obtain ⟨V', h⟩ := OpenPart.exists_inter V W
  exact ⟨V', fun _ _ _ x hx ↦ ((h _ x).1 hx).1, fun _ _ _ x hx ↦ ((h _ x).1 hx).2,
    fun h' ↦ (hU.2 V W fun _ _ _ x hx ↦ h' _ _ _ ((h _ x).2 hx)).elim hV hW⟩

/-- Finitely many open substacks that meet an irreducible closed substack have a common part that
meets it. -/
theorem exists_forall_le_of_isIrreducibleComplement {U : OpenPart S}
    (hU : Adic.IsIrreducibleComplement U) {T : Set (OpenPart S)} (hT : T.Finite)
    (h : ∀ V ∈ T, ¬ V.1 ≤ U.1) : ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ W ∈ T, V.1 ≤ W.1 := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    obtain ⟨V, hV⟩ := exists_openPart_eq_top S
    exact ⟨V, fun h' ↦ hU.1 (top_le_iff.1 (hV ▸ h')), by simp⟩
  | @insert W T _ _ ih =>
    obtain ⟨V, hV, hVT⟩ := ih fun V hV ↦ h V (.inr hV)
    obtain ⟨V', h₁, h₂, h₃⟩ := exists_le_of_isIrreducibleComplement hU hV (h W (.inl rfl))
    exact ⟨V', h₃, Set.forall_mem_insert.2 ⟨h₂, fun W hW ↦ h₁.trans (hVT W hW)⟩⟩

/-- A sufficient condition for an inclusion, in terms of the points with values in fields. -/
theorem inter_le_of_forall_field {U V W : OpenPart S}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ V.1 L → x ∈ W.1 L → x ∈ U.1 L) :
    V.1 ⊓ W.1 ≤ U.1 := fun _ _ _ _ hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦
  h L _ (OpenPart.map f hx.1) (OpenPart.map f hx.2)

/-- The complement of an open substack `U` agrees with an irreducible closed substack on an open
part of every open substack that is not contained in `U`. -/
theorem exists_isIrreducibleComplement (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {U V : OpenPart S} (h : ¬ V.1 ≤ U.1) : ∃ U' V' : OpenPart S, Adic.IsIrreducibleComplement U' ∧
      U.1 ≤ U'.1 ∧ V'.1 ≤ V.1 ∧ ¬ V'.1 ≤ U'.1 ∧ V'.1 ⊓ U'.1 ≤ U.1 := by
  induction U using hS.induction generalizing V with | _ U ih
  by_cases hU : Adic.IsIrreducibleComplement U
  · exact ⟨U, V, hU, le_rfl, le_rfl, h, inf_le_right⟩
  obtain ⟨V₁, W₁, h₁, hV₁, hW₁⟩ : ∃ V₁ W₁ : OpenPart S,
      V₁.1 ⊓ W₁.1 ≤ U.1 ∧ ¬ V₁.1 ≤ U.1 ∧ ¬ W₁.1 ≤ U.1 := by
    by_contra! h'
    exact hU ⟨fun h₀ ↦ h (h₀ ▸ le_top), fun V W hVW ↦ or_iff_not_imp_left.2 (h' V W hVW)⟩
  obtain ⟨A, hA, hA'⟩ := OpenPart.exists_union {U, V₁}
  obtain ⟨B, hB, hB'⟩ := OpenPart.exists_union {U, W₁}
  have hUA : U.1 < A.1 := lt_of_le_not_ge (hA U (.inl rfl)) fun h ↦ hV₁ ((hA V₁ (.inr rfl)).trans h)
  have hUB : U.1 < B.1 := lt_of_le_not_ge (hB U (.inl rfl)) fun h ↦ hW₁ ((hB W₁ (.inr rfl)).trans h)
  obtain ⟨W, hW⟩ := OpenPart.exists_inter V W₁
  have hAW {L : Type} [Field L] [Algebra k L] {x : S.Points L} (hx : x ∈ A.1 L) (hx' : x ∈ W₁.1 L) :
      x ∈ U.1 L := by
    obtain ⟨Y, hY | hY, hy⟩ := hA' L x hx
    · exact hY ▸ hy
    · exact h₁ _ _ _ ⟨(show Y = V₁ from hY) ▸ hy, hx'⟩
  by_cases hWA : W.1 ≤ A.1
  · have hWU {L : Type} [Field L] [Algebra k L] {x : S.Points L} (hx : x ∈ V.1 L)
        (hx' : x ∈ W₁.1 L) : x ∈ U.1 L := hAW (hWA _ _ _ ((hW _ _).2 ⟨hx, hx'⟩)) hx'
    have hBU {L : Type} [Field L] [Algebra k L] {x : S.Points L} (hx : x ∈ V.1 L)
        (hx' : x ∈ B.1 L) : x ∈ U.1 L := by
      obtain ⟨Y, hY | hY, hy⟩ := hB' L x hx'
      · exact hY ▸ hy
      · exact hWU hx ((show Y = W₁ from hY) ▸ hy)
    obtain ⟨U', V', h₂, h₃, h₄, h₅, h₆⟩ := ih B hUB (V := V) fun h' ↦ h fun _ _ _ x hx ↦
      inter_le_of_forall_field (V := V) (W := B) (fun L _ _ y hy hy' ↦ hBU hy hy') _ _ _
        ⟨hx, h' _ _ _ hx⟩
    exact ⟨U', V', h₂, hUB.le.trans h₃, h₄, h₅, inter_le_of_forall_field fun L _ _ x hx hx' ↦
      hBU (h₄ _ _ _ hx) (h₆ _ _ _ ⟨hx, hx'⟩)⟩
  · obtain ⟨U', V', h₂, h₃, h₄, h₅, h₆⟩ := ih A hUA hWA
    exact ⟨U', V', h₂, hUA.le.trans h₃, fun _ _ _ x hx ↦ ((hW _ _).1 (h₄ _ _ _ hx)).1, h₅,
      inter_le_of_forall_field fun L _ _ x hx hx' ↦
        hAW (h₆ _ _ _ ⟨hx, hx'⟩) ((hW _ _).1 (h₄ _ _ _ hx)).2⟩

/-- The open substacks of the stack of a closed braid satisfy the ascending chain condition. -/
theorem wellFounded_openPart_braidStack {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Type)
    [Field k] : WellFounded fun U V : OpenPart (braidStack w k) ↦ V.1 < U.1 :=
  have := Algebra.FiniteType.isNoetherianRing k (braidStack.CoordinateRing w k)
  wellFounded_openPart fun _ _ _ y ↦ (braidStack.existsUnique_mapPoint y).exists

end FurtherNotions.WebsterWilliamson

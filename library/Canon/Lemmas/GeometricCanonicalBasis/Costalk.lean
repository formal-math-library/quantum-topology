import Canon.Lemmas.GeometricCanonicalBasis.Line.PointDegrees
import Canon.Lemmas.GeometricCanonicalBasis.Line.SingleTarget
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Support
import Canon.Lemmas.GeometricCanonicalBasis.SmoothPair.EtaleLocal

/-!
# Degrees of a complex with supports in the closure of a point

Let `x` be a point of a noetherian scheme and let `i` be the inclusion of its closure. A complex `K`
lies in large degrees with supports in the closure of `x` if `i^! K` lies in large degrees near `x`.
If this is so for every point, then `K` receives no nonzero morphisms from the constructible
complexes that lie in smaller degrees at every point.

## Main definitions

* `AdicComplex.IsCostalkGE`: the condition on `i^! K`.

## Main results

* `eq_zero_of_isCostalkGE`: there are no nonzero morphisms.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A nonempty closed subset of a noetherian sober space is irreducible near one of its points. -/
theorem exists_forall_specializes {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [NoetherianSpace X] {T : Set X} (hT : IsClosed T) (hT' : T.Nonempty) :
    ∃ x ∈ T, ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, y ∈ T → x ⤳ y := by
  obtain ⟨S, hS, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hT
  obtain ⟨y, t, ht, hy⟩ := hT'
  obtain ⟨s, hs⟩ := hS.exists_maximal ⟨t, ht⟩
  obtain ⟨x, hx⟩ := QuasiSober.sober (hi s hs.1) (hc s hs.1)
  refine ⟨x, ⟨s, hs.1, hx.mem⟩, ⟨(⋃₀ (S \ {s}))ᶜ, (Set.sUnion_eq_biUnion ▸
    hS.sdiff.isClosed_biUnion fun t ht ↦ hc t ht.1).isOpen_compl⟩, ?_, ?_⟩
  · rintro ⟨t, ht, hxt⟩
    have hst : s ≤ t := (hx.mem_closed_set_iff (hc t ht.1)).1 hxt
    exact ht.2 ((hs.2 ht.1 hst).antisymm hst)
  · rintro y hy ⟨t, ht, hyt⟩
    obtain rfl | h := eq_or_ne t s
    · exact hx.specializes hyt
    · exact absurd ⟨t, ⟨ht, h⟩, hyt⟩ hy

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {K L : AdicComplex ℓ X}

section IsLEAt

/-- The degrees of the fibres depend only on the isomorphism class of the complex. -/
theorem isLEAt_of_iso (e : K ≅ L) {x : X} {m : ℤ} (h : K.IsLEAt x m) : L.IsLEAt x m :=
  have : Plus.TStructure.t.IsLE _ m := h
  Plus.TStructure.t.isLE_of_iso ((AdicComplex.pullback ℓ (X.fromSpecResidueField x)).mapIso e) m

/-- A constructible complex is zero if it is zero at all points. -/
theorem isZero_of_forall_isLEAt [NoetherianSpace X] (hL : L.IsConstructible)
    (h : ∀ x m, L.IsLEAt x m) : IsZero L := by
  obtain ⟨a, ha⟩ := L.property
  have : L.IsGE a := ⟨ha.1⟩
  have : L.IsLE (a - 1) := (isLE_iff_forall_isLEAt hL).2 fun x ↦ h x _
  exact Plus.TStructure.t.isZero L (a - 1) a

/-- If a point lies outside the supports of finitely many cohomology sheaves, then these vanish near
the point. -/
theorem exists_forall_isZero_pullback {I : Set ℤ} (hI : I.Finite) {x : X}
    (h : ∀ n ∈ I, x ∉ AdicSheaf.support ((Plus.homologyFunctor _ n).obj L)) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ n ∈ I, IsZero ((Plus.homologyFunctor _ n).obj
      ((AdicComplex.pullback ℓ U.ι).obj L)) := by
  let U : X.Opens := ⟨(⋃ n ∈ I, AdicSheaf.support ((Plus.homologyFunctor _ n).obj L))ᶜ,
    (hI.isClosed_biUnion fun n _ ↦ isClosed_support).isOpen_compl⟩
  refine ⟨U, fun hx ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.1 hx
    exact h n hn hx
  · exact (support_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem fun (y : U) hy ↦ y.2
      (Set.mem_iUnion₂.2 ⟨n, hn, support_pullback_subset _ hy⟩))).of_iso
        ((AdicComplex.pullbackHomologyIso ℓ _ n).app L)

/-- A constructible complex lies in degrees at most `m` near a point if it does so at the point and
at its generisations. -/
theorem exists_isLE_pullback [NoetherianSpace X] (hL : L.IsConstructible) {x : X} {m : ℤ}
    (h : ∀ y, y ⤳ x → L.IsLEAt y m) :
    ∃ U : X.Opens, x ∈ U ∧ ((AdicComplex.pullback ℓ U.ι).obj L).IsLE m := by
  obtain ⟨b, hb⟩ := hL.1
  obtain ⟨U, hx, hU⟩ := exists_forall_isZero_pullback (L := L) (Set.finite_Ioc m b) fun n hn hx ↦ by
    obtain ⟨y, hy, h'⟩ := (mem_support_iff (hL.2 n)).1 hx
    exact h' ((isLE_pullback_iff _).1 (h y hy) n hn.1)
  refine ⟨U, hx, (plus_isLE_iff _ m).2 fun n hn ↦ ?_⟩
  by_cases hn' : n ≤ b
  · exact hU n ⟨hn, hn'⟩
  · exact (plus_isLE_iff _ b).1 (isLE_pullback U.ι hb) n (by lia)

/-- The degrees of the part of a complex on a closed subscheme. -/
theorem isLEAt_pushforward_pullback {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian X] {x : X} {m : ℤ} (h : x ∈ Set.range i → L.IsLEAt x m) :
    AdicComplex.IsLEAt ((AdicComplex.pushforward ℓ i).obj ((AdicComplex.pullback ℓ i).obj L)) x
      m := by
  obtain ⟨U, hU⟩ := exists_isCompl_range_ι i
  obtain ⟨z, rfl⟩ | ⟨y, rfl⟩ := hU.codisjoint.top_le (Set.mem_univ x)
  · exact (isLEAt_pullback_iff i z).1 (isLEAt_of_iso ((asIso
      (AdicComplex.pullbackPushforwardAdjunction ℓ i).counit).symm.app _)
        ((isLEAt_pullback_iff i z).2 (h ⟨z, rfl⟩)))
  · exact isLEAt_of_isLE_pullback U.ι y ((plus_isLE_iff _ m).2 fun n _ ↦
      Functor.map_isZero _ ((isRecollement hU).isZero_obj _))

end IsLEAt

section IsCostalkGE

variable [IsLocallyNoetherian X]

/-- Let `i` be the inclusion of the closure of a point `x`. The complex `K` satisfies this condition
if `i^! K` lies in degrees at least `m` on a neighbourhood of `x`. -/
def AdicComplex.IsCostalkGE (K : AdicComplex ℓ X) (x : X) (m : ℤ) : Prop :=
  ∃ (U : X.Opens) (Z : Scheme.{u}) (i : Z ⟶ U) (_ : IsClosedImmersion i), x ∈ U ∧
    (∀ y : U, y ∈ Set.range i ↔ x ⤳ y.1) ∧
      ((AdicComplex.upperShriek ℓ i).obj ((AdicComplex.pullback ℓ U.ι).obj K)).IsGE m

/-- The condition becomes weaker as the bound on the degrees decreases. -/
theorem AdicComplex.IsCostalkGE.mono {x : X} {m n : ℤ} (h : K.IsCostalkGE x m) (hn : n ≤ m) :
    K.IsCostalkGE x n := by
  obtain ⟨U, Z, i, hi, hx, hr, h⟩ := h
  exact ⟨U, Z, i, hi, hx, hr, Plus.TStructure.t.isGE_of_ge _ n m hn⟩

/-- A shift of the complex moves the bound on the degrees. -/
theorem AdicComplex.IsCostalkGE.shift {x : X} {m : ℤ} (h : K.IsCostalkGE x m) (n : ℤ) :
    (K⟦n⟧).IsCostalkGE x (m - n) := by
  obtain ⟨U, Z, i, hi, hx, hr, h⟩ := h
  let M := (AdicComplex.upperShriek ℓ i).obj ((AdicComplex.pullback ℓ U.ι).obj K)
  have := Plus.TStructure.t.isGE_shift M m n (m - n)
  exact ⟨U, Z, i, hi, hx, hr, Plus.TStructure.t.isGE_of_iso (X := M⟦n⟧)
    ((AdicComplex.upperShriek ℓ i).mapIso (((AdicComplex.pullback ℓ U.ι).commShiftIso n).app K) ≪≫
      ((AdicComplex.upperShriek ℓ i).commShiftIso n).app _).symm (m - n)⟩

/-- The neighbourhood in the definition may be any scheme with an open immersion. -/
theorem AdicComplex.IsCostalkGE.of_isOpenImmersion {U Z : Scheme.{u}} (u : U ⟶ X)
    [IsOpenImmersion u] [IsLocallyNoetherian U] (i : Z ⟶ U) [IsClosedImmersion i] {y : U}
    (hi : ∀ z : U, z ∈ Set.range i ↔ y ⤳ z) {m : ℤ}
    (h : ((AdicComplex.upperShriek ℓ i).obj ((AdicComplex.pullback ℓ u).obj K)).IsGE m) :
    K.IsCostalkGE (u y) m := by
  let e := u.isoOpensRange
  have sq : IsPullback (𝟙 Z) i (i ≫ e.hom) e.hom := .of_horiz_isIso ⟨by simp⟩
  obtain ⟨a⟩ := nonempty_pullback_upperShriek_iso sq ((AdicComplex.pullback ℓ u.opensRange.ι).obj K)
  have := Plus.TStructure.t.isGE_of_iso ((AdicComplex.upperShriek ℓ i).mapIso
    ((AdicComplex.pullbackComp' u.isoOpensRange_hom_ι).app K) ≪≫ a.symm ≪≫
      (AdicComplex.pullbackId ℓ).app _) m
  refine ⟨u.opensRange, Z, i ≫ e.hom, inferInstance, ⟨y, rfl⟩, fun z ↦ ?_, this⟩
  obtain ⟨z, rfl⟩ := e.hom.surjective z
  have hz : (e.hom z).1 = u z := congrArg (fun f : U ⟶ X ↦ f z) u.isoOpensRange_hom_ι
  rw [hz, u.isEmbedding.isInducing.specializes_iff, ← hi]
  exact exists_congr fun w ↦ e.hom.isOpenEmbedding.injective.eq_iff

/-- There are no nonzero morphisms from a complex on a closed subscheme that lies in degrees less
than `m` to a complex `K` such that `i^! K` lies in degrees at least `m`. -/
theorem eq_zero_of_isGE_upperShriek {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsIso ((AdicComplex.pullbackPushforwardAdjunction ℓ i).unit.app L)] {m : ℤ}
    (hL : L.IsLE (m - 1)) (hK : ((AdicComplex.upperShriek ℓ i).obj K).IsGE m) (f : L ⟶ K) :
    f = 0 := by
  have := isLE_pullback i hL
  let u := asIso ((AdicComplex.pullbackPushforwardAdjunction ℓ i).unit.app L)
  rw [← cancel_epi u.inv, comp_zero]
  refine ((AdicComplex.upperShriekAdjunction ℓ i).homEquiv _ _).injective ?_
  rw [Plus.TStructure.t.zero ((AdicComplex.upperShriekAdjunction ℓ i).homEquiv _ _ (u.inv ≫ f))
    (m - 1) m, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

end IsCostalkGE

/-- Let `c` be a function on the points of a noetherian scheme. Let `L` be a constructible complex
that lies in degrees less than `c x` at every point `x`, and let `K` be a complex that lies in
degrees at least `c x` with supports in the closure of `x`. Then there are no nonzero morphisms from
`L` to `K`. -/
theorem eq_zero_of_isCostalkGE [IsNoetherian X] (c : X → ℤ) (hK : ∀ x, K.IsCostalkGE x (c x))
    (hL : L.IsConstructible) (hL' : ∀ x, L.IsLEAt x (c x - 1)) (f : L ⟶ K) : f = 0 := by
  suffices H : ∀ (T : Closeds X) {L : AdicComplex ℓ X}, L.IsConstructible →
      (∀ x, L.IsLEAt x (c x - 1)) → (∀ x ∉ T, ∀ m, L.IsLEAt x m) → ∀ f : L ⟶ K, f = 0 from
    H ⊤ hL hL' (fun x hx ↦ absurd trivial hx) f
  intro T
  induction T using WellFoundedLT.induction with | ind T ih => ?_
  intro L hL hL' hT f
  obtain hT' | hT' := (T : Set X).eq_empty_or_nonempty
  · exact (isZero_of_forall_isLEAt hL fun x ↦
      hT x fun hx ↦ Set.notMem_empty x (hT' ▸ hx)).eq_of_src f 0
  obtain ⟨x, hx, O, hxO, hO⟩ := exists_forall_specializes T.isClosed hT'
  obtain ⟨U, Z, i, _, hxU, hi, hU⟩ := hK x
  obtain ⟨W, hxW, hW⟩ := exists_isLE_pullback (x := x) (m := c x - 1) hL fun y hy ↦ by
    by_cases h : y ∈ T
    · rw [(hy.antisymm (hO y (hy.mem_open O.2 hxO) h)).eq]
      exact hL' x
    · exact hT y h _
  let V : X.Opens := O ⊓ U ⊓ W
  have hVU : V ≤ U := inf_le_left.trans inf_le_right
  have hVW : V ≤ W := inf_le_right
  have : NoetherianSpace V := V.ι.isEmbedding.isInducing.noetherianSpace
  let M := (AdicComplex.pullback ℓ V.ι).obj L
  have hM (f : M ⟶ (AdicComplex.pullback ℓ V.ι).obj K) : f = 0 := by
    have sq := IsPullback.of_hasPullback i (X.homOfLE hVU)
    let i' := pullback.snd i (X.homOfLE hVU)
    obtain ⟨e⟩ := AdicComplex.nonempty_pullback_upperShriek_iso sq
      ((AdicComplex.pullback ℓ U.ι).obj K)
    have h₁ : ((AdicComplex.upperShriek ℓ i').obj ((AdicComplex.pullback ℓ V.ι).obj K)).IsGE
        (c x) := by
      have := isGE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ
        (pullback.fst i (X.homOfLE hVU))) ((AdicComplex.upperShriek ℓ i).obj
          ((AdicComplex.pullback ℓ U.ι).obj K)) (c x)
      exact Plus.TStructure.t.isGE_of_iso (e ≪≫ (AdicComplex.upperShriek ℓ i').mapIso
        ((AdicComplex.pullbackComp' (X.homOfLE_ι hVU)).symm.app K)) (c x)
    have h₂ : M.IsLE (c x - 1) := by
      have := isLE_pullback (X.homOfLE hVW) hW
      exact Plus.TStructure.t.isLE_of_iso (X := (AdicComplex.pullback ℓ (X.homOfLE hVW)).obj
        ((AdicComplex.pullback ℓ W.ι).obj L))
          ((AdicComplex.pullbackComp' (X.homOfLE_ι hVW)).symm.app L) (c x - 1)
    have : IsIso ((AdicComplex.pullbackPushforwardAdjunction ℓ i').unit.app M) := by
      obtain ⟨V', hV'⟩ := exists_isCompl_range_ι i'
      have : NoetherianSpace V' := V'.ι.isEmbedding.isInducing.noetherianSpace
      refine (isRecollement hV').isIso_unit_app (isZero_of_forall_isLEAt
        ((hL.pullback _).pullback _) fun y m ↦ (isLEAt_pullback_iff _ _).2
          ((isLEAt_pullback_iff _ _).2 (hT _ (fun hy ↦ ?_) m)))
      have h : V'.ι y ∈ Set.range i' := by
        rw [range_eq_preimage_of_isPullback sq]
        exact (hi _).2 ((X.homOfLE_apply hVU (V'.ι y)).symm ▸ hO _ (V'.ι y).2.1.1 hy)
      exact hV'.disjoint.ne_of_mem h ⟨y, rfl⟩ rfl
    exact eq_zero_of_isGE_upperShriek i' h₂ h₁ f
  obtain ⟨D, d, _, hd⟩ := exists_isCompl_range V.ι
  obtain ⟨δ, hδ⟩ := AdicComplex.exists_triangle_extendByZero hd L
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hδ f
    (((AdicComplex.extendByZeroAdjunction ℓ V.ι).homEquiv _ _).injective ((hM _).trans (hM _).symm))
  rw [ih ⟨T ∩ Set.range d, T.isClosed.inter d.isClosedEmbedding.isClosed_range⟩ ?_ ?_ ?_ ?_ g]
  · exact comp_zero
  · refine lt_of_le_of_ne (fun y hy ↦ hy.1) fun h ↦ ?_
    exact hd.disjoint.ne_of_mem (h.ge hx).2 ⟨⟨x, ⟨hxO, hxU⟩, hxW⟩, rfl⟩ rfl
  · exact isConstructible_pushforward_of_isClosedImmersion d (hL.pullback d)
  · exact fun y ↦ isLEAt_pushforward_pullback d fun _ ↦ hL' y
  · exact fun y hy m ↦ isLEAt_pushforward_pullback d fun hy' ↦ hT y (fun h ↦ hy ⟨h, hy'⟩) m

end ComparisonTheorems.GeometricCanonicalBasis

import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitIso

/-!
# Composite algebras along an isomorphism over the base

An isomorphism `e : C ≅ D` of simplicial sets that commutes with maps `p` and `q` to the base
`N((Δⁿ)ᵒᵖ)` carries the structure of `p` to that of `q`: coCartesian edges, the property of
being an infinity-category with `n` compatible tensor products, algebras, active pushforwards
and composite algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ} {C D : SSet.{u}} {p : C ⟶ NDelta.{u} n} {q : D ⟶ NDelta.{u} n}

/-- An isomorphism over the base is a pullback square over the identity of the base. -/
theorem isPullback_iso_over (e : C ≅ D) (h : e.hom ≫ q = p) :
    IsPullback e.hom p q (𝟙 (NDelta.{u} n)) :=
  IsPullback.of_horiz_isIso ⟨by rw [h, Category.comp_id]⟩

/-- The inverse of an isomorphism over the base is a pullback square over the identity of the
base. -/
theorem isPullback_iso_inv_over (e : C ≅ D) (h : e.hom ≫ q = p) :
    IsPullback e.inv q p (𝟙 (NDelta.{u} n)) :=
  IsPullback.of_horiz_isIso ⟨by rw [← h, e.inv_hom_id_assoc, Category.comp_id]⟩

/-- An isomorphism over the base sends coCartesian edges to coCartesian edges. -/
theorem IsCoCartesianEdge.map_iso_over (e : C ≅ D) (h : e.hom ≫ q = p) {x : C _⦋1⦌}
    (hx : IsCoCartesianEdge p x) : IsCoCartesianEdge q (e.hom.app _ x) := by
  refine IsCoCartesianEdge.of_isPullback (isPullback_iso_inv_over e h) ?_
  have hxe : e.inv.app _ (e.hom.app _ x) = x := by
    rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, e.hom_inv_id]
    rfl
  rwa [hxe]

/-- A map to the base isomorphic, over the base, to an infinity-category with `n` compatible
tensor products is one. -/
theorem IsDeltaMonoidal.of_iso_over (e : C ≅ D) (h : e.hom ≫ q = p)
    (hp : IsDeltaMonoidal n p) : IsDeltaMonoidal n q := by
  have sq := isPullback_iso_inv_over e h
  refine ⟨IsCoCartesianFibration.of_isPullback sq hp.isCoCartesianFibration, fun I => ?_⟩
  obtain ⟨F, hF, hE⟩ := hp.segal I
  exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (NDelta.cellEdge I)
    (NDelta.cellEdge I) (fun _ => rfl) rfl (fun _ => rfl) F hF hE

/-- An underlying monoidal infinity-category of `q` is one of `p`, for `p` isomorphic to `q`
over the base. -/
theorem IsUnderlyingMonoidal.of_iso_over (e : C ≅ D) (h : e.hom ≫ q = p) {k : Fin n}
    {E : SSet.{u}} {r : E ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal q k r) :
    IsUnderlyingMonoidal p k r := by
  obtain ⟨hq, t, sq⟩ := hr
  refine ⟨IsDeltaMonoidal.of_iso_over e.symm (by rw [Iso.symm_hom, ← h, e.inv_hom_id_assoc]) hq,
    t ≫ e.inv, ?_⟩
  have := sq.paste_horiz (isPullback_iso_inv_over e h)
  rwa [Category.comp_id] at this

/-- An isomorphism over the base carries algebras to algebras. -/
theorem IsDeltaAlg.comp_iso_over (e : C ≅ D) (h : e.hom ≫ q = p) {O : SSet.{u}}
    {π : O ⟶ NDelta.{u} n} {A : O ⟶ C} (hA : IsDeltaAlg π p A) :
    IsDeltaAlg π q (A ≫ e.hom) :=
  ⟨by rw [Category.assoc, h]; exact hA.1,
    fun x hx hin => IsCoCartesianEdge.map_iso_over e h (hA.2 x hx hin)⟩

/-- An isomorphism over the base carries active pushforwards to active pushforwards. -/
theorem IsActivePushforward.comp_iso_over (e : C ≅ D) (h : e.hom ≫ q = p) {K : SSet.{u}}
    {G : K ⊗ Δ[1] ⟶ C} (hG : IsActivePushforward p G) :
    IsActivePushforward q (G ≫ e.hom) := by
  intro k
  have hy : SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G ≫ e.hom) =
      e.hom.app _ (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G)) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rw [hy]
  refine ⟨IsCoCartesianEdge.map_iso_over e h (hG k).1, ?_⟩
  have hq : q.app _ (e.hom.app _ (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G))) =
      p.app _ (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G)) := by
    rw [← h]
    rfl
  rw [hq]
  exact (hG k).2

/-- An isomorphism over the base carries composite algebras to composite algebras. -/
theorem DeltaAlg.IsComposite.comp_iso_over (e : C ≅ D) (h : e.hom ≫ q = p)
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C}
    (hM : DeltaAlg.IsComposite p I M) : DeltaAlg.IsComposite q I (M ≫ e.hom) := by
  obtain ⟨hp, hgood, halg, hcomp⟩ := hM
  refine ⟨IsDeltaMonoidal.of_iso_over e h hp,
    fun k E r hr => hgood k E r (IsUnderlyingMonoidal.of_iso_over e h hr),
    IsDeltaAlg.comp_iso_over e h halg, fun ξ => ?_⟩
  obtain ⟨G, c, x, h1, h2, h3, h4⟩ := hcomp ξ
  obtain ⟨ε, hε⟩ := exists_fibre_iso_of_isPullback (isPullback_iso_over e h)
    (s := NDelta.corolla n) (v := NDelta.corolla n) rfl
  refine ⟨G ≫ e.hom, c ≫ ε.hom, ε.hom.app _ x, ?_, ?_, ?_, h4.comp_iso ε⟩
  · rw [← Category.assoc, h1, Category.assoc]
  · have := IsActivePushforward.comp_iso_over e h h2
    rwa [Category.assoc] at this
  · rw [← Category.assoc, h3, Category.assoc, Category.assoc, hε]

end InfinityCat

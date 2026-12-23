import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoCommas
import Canon.Lemmas.InfinityCat.Proofs.SectionsFromPart
import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongSquares
import Canon.Lemmas.InfinityCat.Proofs.UniversalAtEdges

/-!
# Sections with prescribed values at one point

Let `Z ⊆ K` be closed under leaving arrows, `x` strongly initial in `K`, and `T → Z` have a
strongly initial vertex, joined to `x` by an edge `β` of `K`.  Suppose that every section at the
end of `β` has a universal arrow to the end of sections over `β` starting in `P`, that every
vertex of `K` is the foot of the right side of a stable square with `β` on the left whose right
side is initial in its comma, and that transport to `T` is conservative on `P`, and on all objects
over `Z`.  Then sections over `Z` are those over `K` with values in `P`.

## Main results

* `InfinityCat.MarkedPair.exists_universalArrows_of_squares`: the universal arrows.
* `InfinityCat.MarkedPair.extend_and_fullyFaithfulOut_at_point`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S B K Z T : SSet.{u}} {q : E ⟶ S} {v : K ⟶ S}

/-- Universality along restrictions depends only on the maps, whatever the base over `T`. -/
theorem isUniversalAlong_congr_base {z : T ⟶ K} {w₀ : T ⟶ S} (hz : z ≫ v = w₀)
    {W : (sectionsOver q w₀) _⦋0⦌} {d : (sectionsOver q v) _⦋0⦌}
    {e : Edge W ((restriction q z hz).app _ d)} {r r' : (Δ[1] : SSet.{u}) ⟶ K}
    {p p' : (Δ[0] : SSet.{u}) ⟶ T} (hr : r = r') (hp : p = p') {u₁ u₂ : (Δ[1] : SSet.{u}) ⟶ S}
    (h₁ : r ≫ v = u₁) (g₁ : p ≫ w₀ = edgeEnd ≫ u₁) (h₂ : r' ≫ v = u₂)
    (g₂ : p' ≫ w₀ = edgeEnd ≫ u₂) :
    IsUniversalAlong (restriction q r h₁) (restriction q p g₁) (restriction q edgeEnd rfl) e ↔
      IsUniversalAlong (restriction q r' h₂) (restriction q p' g₂) (restriction q edgeEnd rfl) e := by
  subst hr hp h₁ h₂
  rfl

/-- Universality depends only on the edge and on the functor. -/
theorem isUniversalArrow_of_eq {C D : SSet.{u}} {G G' : D ⟶ C} (h : G = G') {c : C _⦋0⦌}
    {d : D _⦋0⦌} {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) (e' : Edge c (G'.app _ d))
    (he' : e'.edge = e.edge) : IsUniversalArrow G' e' := by
  subst h
  rwa [Edge.ext he']

variable [Quasicategory S] [Quasicategory K]

/-- **Universal arrows to both restrictions**, with values in `P`. -/
theorem exists_universalArrows_of_squares (hq : IsCoCartesianFibration q) {z : Z ⟶ K} [Mono z]
    [Quasicategory Z] (hz : SSet.leftFibrations z) (z₀ : T ⟶ Z) {P : K _⦋0⦌ → Set (E _⦋0⦌)}
    (hP : ∀ (h : K _⦋1⦌) (e : E _⦋1⦌), IsCoCartesianEdge q e → q.app _ e = v.app _ h →
      E.δ 1 e ∈ P (K.δ 1 h) → E.δ 0 e ∈ P (K.δ 0 h))
    {x : K _⦋0⦌} (hx : IsStronglyInitial x) {t : T _⦋0⦌} (ht : IsStronglyInitial t)
    {β : (Δ[1] : SSet.{u}) ⟶ K}
    (hβ₀ : edgeStart ≫ β = SSet.const x) (hβ₁ : edgeEnd ≫ β = SSet.const t ≫ z₀ ≫ z)
    (hex : ∀ m : (sectionsOver q (edgeEnd ≫ β ≫ v)) _⦋0⦌,
      ∃ a : (sectionsOver q (β ≫ v)) _⦋0⦌,
        (∀ b : (sectionsOver q (β ≫ v)) _⦋0⦌, Nonempty (hoObj b ≅ hoObj a) →
          (InfinityCat.sectionsAt.value q _ _ b).app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P x) ∧
        ∃ e : Edge m ((restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)).app _ a),
          IsUniversalArrow (restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)) e)
    (hsq : ∀ y : K _⦋0⦌, ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) (τ : (Δ[1] : SSet.{u}) ⟶ T),
      endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z₀ ≫ z ∧ ι₀ ≫ σ = β ∧
      edgeStart ≫ τ = SSet.const t ∧ IsStableSquare q (σ ≫ v) ∧
      ∃ (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (hg : SSet.const y = g ≫ source K)
        (hw : g ≫ target K = (edgeEnd ≫ τ) ≫ z₀ ≫ z),
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ toHomotopy g = ι₁ ≫ σ ∧
        SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg))
          (edgeEnd ≫ τ) ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
            Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom (z₀ ≫ z)))
    (W : (sectionsOver q (z₀ ≫ z ≫ v)) _⦋0⦌) :
    ∃ d ∈ valuesIn q P (𝟙 K) v,
      ∃ e : Edge W ((restriction q z (rfl : z ≫ v = _) ≫
          restriction q z₀ (rfl : z₀ ≫ z ≫ v = _)).app _ d),
        IsUniversalArrow (restriction q z rfl ≫ restriction q z₀ rfl) e ∧
          IsUniversalArrow (restriction q z₀ rfl) (d := (restriction q z rfl).app _ d) e := by
  have key : ∀ {w₀ : T ⟶ S} (h : (z₀ ≫ z) ≫ v = w₀) (W : (sectionsOver q w₀) _⦋0⦌),
      ∃ d ∈ valuesIn q P (𝟙 K) v, ∃ e : Edge W ((restriction q (z₀ ≫ z) h).app _ d),
        IsUniversalArrow (restriction q (z₀ ≫ z) h) e ∧
        ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) (τ : (Δ[1] : SSet.{u}) ⟶ T)
          (hτ : endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z₀ ≫ z),
          ι₀ ≫ σ = β → edgeStart ≫ τ = SSet.const t → IsStableSquare q (σ ≫ v) →
          IsUniversalAlong (restriction q (ι₁ ≫ σ) (rfl : (ι₁ ≫ σ) ≫ v = _))
            (restriction q (edgeEnd ≫ τ) (h ▸ topEnd_base (z := z₀ ≫ z) hτ))
            (restriction q edgeEnd (rfl : edgeEnd ≫ (ι₁ ≫ σ) ≫ v = _)) e := by
    rintro w₀ rfl W
    obtain ⟨d, hd, e, he⟩ := exists_edge_universalAlong_squares hq hP hx ht hβ₀ hβ₁ hex W
    refine ⟨d, hd, e, isUniversalArrow_restriction_of_arrows hq (z₀ ≫ z) e fun y => ?_,
      fun σ τ hτ => he σ τ hτ⟩
    obtain ⟨σ, τ, hτ, hσ, hτ₀, hst, g, hg, hw, hα, hl⟩ := hsq y
    have hw' : (edgeEnd ≫ τ) ≫ z₀ ≫ z = edgeEnd ≫ ι₁ ≫ σ := by
      rw [Category.assoc, ← hτ, reassoc_of% edgeEnd_endIncl_one]
    exact ⟨g, edgeEnd ≫ τ, hg, hw, ι₁ ≫ σ, hα.symm, hw', hl, he σ τ hτ hσ hτ₀ hst⟩
  obtain ⟨d, hd, e, heu, he⟩ := key (Category.assoc z₀ z v) W
  have hcomp : restriction q (z₀ ≫ z) (Category.assoc z₀ z v) =
      restriction q z (rfl : z ≫ v = _) ≫ restriction q z₀ (rfl : z₀ ≫ z ≫ v = _) :=
    (restriction_comp _ _).symm
  let e' : Edge W ((restriction q z (rfl : z ≫ v = _) ≫
      restriction q z₀ (rfl : z₀ ≫ z ≫ v = _)).app _ d) :=
    e.ofEq rfl (congrArg (fun G => G.app _ d) hcomp)
  refine ⟨d, hd, e', isUniversalArrow_of_eq hcomp heu e' rfl,
    isUniversalArrow_restriction_of_arrows hq z₀ (d := (restriction q z rfl).app _ d) e'
      fun y => ?_⟩
  obtain ⟨σ, τ, hτ, hσ, hτ₀, hst, g, hg, hw, hα, hl⟩ := hsq (z.app _ y)
  obtain ⟨g', hg', hw', hgg, hl'⟩ :=
    exists_arrow_leftAnodyne_of_mono hz z₀ y g (edgeEnd ≫ τ) hg hw hl
  let α : (Δ[1] : SSet.{u}) ⟶ Z := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ toHomotopy g'
  have hαz : α ≫ z = ι₁ ≫ σ := by
    rw [← hα, ← hgg, toHomotopy_comp_ihom_map, Category.assoc]
  have hwα : (edgeEnd ≫ τ) ≫ z₀ = edgeEnd ≫ α := by
    refine (cancel_mono z).1 (Eq.trans ?_ ((congrArg (edgeEnd ≫ ·) hαz).symm.trans
      (Category.assoc _ _ _).symm))
    rw [Category.assoc, Category.assoc, ← hτ, reassoc_of% edgeEnd_endIncl_one]
  refine ⟨g', edgeEnd ≫ τ, hg', hw', α, rfl, hwα, hl', ?_⟩
  refine (isUniversalAlong_comp_iff (R := restriction q (z₀ ≫ z) (Category.assoc z₀ z v))
    (restriction q z (rfl : z ≫ v = _)) (𝟙 _) (e := e) (e' := e') rfl).1 ?_
  rw [restriction_comp, Category.id_comp]
  exact (isUniversalAlong_congr_base (Category.assoc z₀ z v) hαz.symm rfl _ _ _ _).1
    (he σ τ hτ hσ hτ₀ hst)

/-- **Sections over `Z` are those over `K` with values in `P`.** -/
theorem extend_and_fullyFaithfulOut_at_point (hq : IsCoCartesianFibration q) (u : K ⟶ B)
    {z : Z ⟶ K} [Mono z] [Quasicategory Z] (hz : SSet.leftFibrations z) (z₀ : T ⟶ Z)
    {P : B _⦋0⦌ → Set (E _⦋0⦌)}
    (hP : ∀ (h : K _⦋1⦌) (e : E _⦋1⦌), IsCoCartesianEdge q e → q.app _ e = v.app _ h →
      E.δ 1 e ∈ P (u.app _ (K.δ 1 h)) → E.δ 0 e ∈ P (u.app _ (K.δ 0 h)))
    (hcol : ∀ s, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (fibre q s : SSet.{u}) ∧
      HasColimitsOfShape natNerve.{u} (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧ PreservesColimitsOfShape natNerve.{u} F)
    (hPpush : ∀ (c : K _⦋0⦌) (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q (v.app _ c) : SSet.{u}))
      (x : (fibre q (v.app _ c) : SSet.{u}) _⦋0⦌), IsColimitCocone h x →
      (∀ l, ((ι₀ ≫ h).app _ l).1 ∈ P (u.app _ c)) → x.1 ∈ P (u.app _ c))
    (hPseq : ∀ (c : K _⦋0⦌) (h : natNerve.{u} ⊗ Δ[1] ⟶ (fibre q (v.app _ c) : SSet.{u}))
      (x : (fibre q (v.app _ c) : SSet.{u}) _⦋0⦌), IsColimitCocone h x →
      (∀ l, ((ι₀ ≫ h).app _ l).1 ∈ P (u.app _ c)) → x.1 ∈ P (u.app _ c))
    {x : K _⦋0⦌} (hx : IsStronglyInitial x) {t : T _⦋0⦌} (ht : IsStronglyInitial t)
    {β : (Δ[1] : SSet.{u}) ⟶ K}
    (hβ₀ : edgeStart ≫ β = SSet.const x) (hβ₁ : edgeEnd ≫ β = SSet.const t ≫ z₀ ≫ z)
    (hex : ∀ m : (sectionsOver q (edgeEnd ≫ β ≫ v)) _⦋0⦌,
      ∃ a : (sectionsOver q (β ≫ v)) _⦋0⦌,
        (∀ b : (sectionsOver q (β ≫ v)) _⦋0⦌, Nonempty (hoObj b ≅ hoObj a) →
          (InfinityCat.sectionsAt.value q _ _ b).app _ (stdSimplex.obj₀Equiv.symm 0) ∈
            P (u.app _ x)) ∧
        ∃ e : Edge m ((restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)).app _ a),
          IsUniversalArrow (restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)) e)
    (hsq : ∀ y : K _⦋0⦌, ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) (τ : (Δ[1] : SSet.{u}) ⟶ T),
      endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z₀ ≫ z ∧ ι₀ ≫ σ = β ∧
      edgeStart ≫ τ = SSet.const t ∧ IsStableSquare q (σ ≫ v) ∧
      ∃ (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (hg : SSet.const y = g ≫ source K)
        (hw : g ≫ target K = (edgeEnd ≫ τ) ≫ z₀ ≫ z),
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ toHomotopy g = ι₁ ≫ σ ∧
        SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg))
          (edgeEnd ≫ τ) ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
            Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom (z₀ ≫ z)))
    (hconsK : ∀ y : K _⦋0⦌, ∃ (w : T _⦋0⦌) (α : Edge y ((z₀ ≫ z).app _ w)),
      ∀ F, IsAssociatedFunctor q (α.map v) F →
        ∀ {p p' : (fibre q (v.app _ y) : SSet.{u}) _⦋0⦌} (l : Edge p p'),
          p.1 ∈ P (u.app _ y) → p'.1 ∈ P (u.app _ y) → IsInvertibleEdge (l.map F) →
            IsInvertibleEdge l)
    (hconsZ : ∀ y : Z _⦋0⦌, ∃ (w : T _⦋0⦌) (α : Edge y (z₀.app _ w)),
      ∀ F, IsAssociatedFunctor q (α.map (z ≫ v)) F →
        ∀ {p p' : (fibre q ((z ≫ v).app _ y) : SSet.{u}) _⦋0⦌} (l : Edge p p'),
          IsInvertibleEdge (l.map F) → IsInvertibleEdge l) :
    (∀ s : (sectionsOver q (z ≫ v)) _⦋0⦌, ∃ t ∈ valuesIn q P u v,
      ∃ e : Edge ((restriction q z rfl).app _ t) s, IsInvertibleEdge e) ∧
      ∀ t ∈ valuesIn q P u v, ∀ M, InfinityFoundations.IsHomotopyEquivalence
        (mapSpaceMap (restriction q z (rfl : z ≫ v = _)) t M) :=
  extend_and_fullyFaithfulOut_of_part hq u z z₀ hcol hF hPpush hPseq hconsK hconsZ fun W =>
    exists_universalArrows_of_squares hq hz z₀ (P := fun c => P (u.app _ c)) hP hx ht hβ₀ hβ₁
      hex hsq W

end InfinityCat.MarkedPair

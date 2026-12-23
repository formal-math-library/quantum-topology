import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowEnds
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.GlobalFinal

/-!
# The right adjoint of restriction of sections is computed pointwise

Let `q : X ⟶ S` be a coCartesian fibration, `v : K ⟶ S`, `z : Z ⟶ K` and `d` a section over
`z ≫ v`.  The sections over `v` with an arrow of their restriction to `d` map to the comma
category over the identity of `K` by restriction to the arrows of `K`, and back by constant
arrows.  An object whose image is final at every point of `K` is strongly final, and one exists if
final objects exist at points and propagate along edges: the value of the right adjoint of
restriction is then the pointwise right Kan extension (Lurie, *Higher topos theory*,
Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.LocalComma.toComma`, `InfinityCat.LocalComma.ofComma`.
* `InfinityCat.LocalComma.isStronglyFinal_of_toComma`.
* `InfinityCat.LocalComma.exists_isPointwiseFinal_toComma`.
* `InfinityCat.LocalComma.isPointwiseFinal_toComma`: strongly final objects are pointwise final.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- The image of a strongly final vertex under a trivial fibration is strongly final. -/
theorem IsStronglyFinal.app_of_trivialFibration {C D : SSet.{u}} {φ : C ⟶ D}
    (hφ : SSet.trivialFibrations φ) {x : C _⦋0⦌} (hx : IsStronglyFinal x) :
    IsStronglyFinal (φ.app _ x) := by
  have : Mono (SSet.yonedaEquiv.symm (φ.app _ x)) :=
    (NatTrans.mono_iff_mono_app _).2 fun k => (mono_iff_injective _).2 fun a b _ =>
      SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have := hφ (SSet.yonedaEquiv.symm (φ.app _ x))
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm (φ.app _ x)) φ (𝟙 D) :=
    ⟨by rw [Category.comp_id, SSet.yonedaEquiv_symm_comp]⟩
  intro n b hb
  obtain ⟨F, hF⟩ := hx n (b ≫ sq.lift) (by
    rw [NatTrans.comp_app_apply, hb]
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h)
  exact ⟨F ≫ φ, by rw [reassoc_of% hF, sq.fac_right, Category.comp_id]⟩

/-- A vertex with strongly final image under a trivial fibration is strongly final. -/
theorem IsStronglyFinal.of_trivialFibration {C D : SSet.{u}} {φ : C ⟶ D}
    (hφ : SSet.trivialFibrations φ) {x : C _⦋0⦌} (hx : IsStronglyFinal (φ.app _ x)) :
    IsStronglyFinal x := by
  intro n b hb
  obtain ⟨F, hF⟩ := hx n (b ≫ φ) (by rw [NatTrans.comp_app_apply, hb])
  obtain ⟨l, hl, -⟩ := isFinalOver_of_hasLiftingProperty (π := φ)
    (fun n => hφ _ (MorphismProperty.monomorphisms.infer_property _)) x n b F hF.symm hb
  exact ⟨l, hl⟩

namespace MarkedPair

variable {X S B C B' C' B'' C'' : SSet.{u}} {q : X ⟶ S} {f : C ⟶ B} {f' : C' ⟶ B'}
  {f'' : C'' ⟶ B''} {w : B ⟶ S} {w' : B' ⟶ S} {w'' : B'' ⟶ S} {x : C ⟶ S} {x' : C' ⟶ S}
  {x'' : C'' ⟶ S} {hf : f ≫ w = x} {hf' : f' ≫ w' = x'} {hf'' : f'' ≫ w'' = x''}
  {c : (sectionsOver q x) _⦋0⦌} {c' : (sectionsOver q x') _⦋0⦌}
  {c'' : (sectionsOver q x'') _⦋0⦌}

/-- The map of comma categories of restrictions given by a square of the bases. -/
def restrictionSquare (k : B' ⟶ B) (l : C' ⟶ C) (hk : k ≫ w = w') (hl : l ≫ x = x')
    (h : l ≫ f = f' ≫ k) (hc : (restriction q l hl).app _ c = c') :
    overObjects (restriction q f hf) c ⟶ overObjects (restriction q f' hf') c' :=
  overObjects.mapSquare (restriction q k hk) (restriction q l hl)
    ((restriction_comp _ _).trans ((restriction_congr _ _ h).trans (restriction_comp _ _).symm))
    hc

/-- Squares of restrictions compose. -/
theorem restrictionSquare_comp {k : B' ⟶ B} {l : C' ⟶ C} {hk : k ≫ w = w'} {hl : l ≫ x = x'}
    {h : l ≫ f = f' ≫ k} {hc : (restriction q l hl).app _ c = c'} {k' : B'' ⟶ B'} {l' : C'' ⟶ C'}
    {hk' : k' ≫ w' = w''} {hl' : l' ≫ x' = x''} {h' : l' ≫ f' = f'' ≫ k'}
    {hc' : (restriction q l' hl').app _ c' = c''} (k'' : B'' ⟶ B) (l'' : C'' ⟶ C)
    (ek : k' ≫ k = k'') (el : l' ≫ l = l'') :
    restrictionSquare (hf := hf) (hf' := hf') k l hk hl h hc ≫
        restrictionSquare (hf := hf') (hf' := hf'') k' l' hk' hl' h' hc' =
      restrictionSquare k'' l''
        (by rw [← ek, Category.assoc, hk, hk']) (by rw [← el, Category.assoc, hl, hl'])
        (by rw [← ek, ← el, Category.assoc, h, reassoc_of% h'])
        (by
          subst el
          rw [← restriction_app_app hl hl' _ rfl, hc, hc']) :=
  overObjects.mapSquare_comp _ _ _ _ (restriction_comp_eq _ _ _ ek) (restriction_comp_eq _ _ _ el)

/-- The square of identities gives the identity. -/
theorem restrictionSquare_eq_id {k : B ⟶ B} {l : C ⟶ C} {hk : k ≫ w = w} {hl : l ≫ x = x}
    {h : l ≫ f = f ≫ k} {hc : (restriction q l hl).app _ c = c} (ek : k = 𝟙 B) (el : l = 𝟙 C) :
    restrictionSquare (hf := hf) (hf' := hf) k l hk hl h hc = 𝟙 _ :=
  overObjects.mapSquare_eq_id _ _
    ((restriction_congr _ (Category.id_comp _) ek).trans (restriction_id q _))
    ((restriction_congr _ (Category.id_comp _) el).trans (restriction_id q _))

/-- A square of restrictions that are trivial fibrations is a trivial fibration. -/
theorem trivialFibrations_restrictionSquare {k : B' ⟶ B} {l : C' ⟶ C} {hk : k ≫ w = w'}
    {hl : l ≫ x = x'} {h : l ≫ f = f' ≫ k} {hc : (restriction q l hl).app _ c = c'}
    (hK : SSet.trivialFibrations (restriction q k hk))
    (hL : SSet.trivialFibrations (restriction q l hl)) :
    SSet.trivialFibrations (restrictionSquare (hf := hf) (hf' := hf') k l hk hl h hc) :=
  overObjects.trivialFibrations_mapSquare hK hL

end MarkedPair

open MarkedPair

namespace LocalComma

variable {X S K Z : SSet.{u}} (q : X ⟶ S) (v : K ⟶ S) (z : Z ⟶ K)
  (d : (sectionsOver q (z ≫ v)) _⦋0⦌)

/-- The sections with an arrow of their restriction to `d`. -/
abbrev restrictionComma : SSet.{u} :=
  overObjects (restriction q z (rfl : z ≫ v = z ≫ v)) d

/-- Restriction to the arrows of the base. -/
def toComma : restrictionComma q v z d ⟶ comma q v z d (𝟙 K) :=
  restrictionSquare (tripleEnd (𝟙 K) (𝟙 K)) (tripleEnd (𝟙 K) z) rfl rfl (toSlice_end (𝟙 K) z).symm
    rfl

/-- Restriction to the constant arrows. -/
def ofComma : comma q v z d (𝟙 K) ⟶ restrictionComma q v z d :=
  restrictionSquare (constEnds (𝟙 K)) (constEnds z) (constEnds_end_assoc (𝟙 K) v)
    (constEnds_end_assoc z (z ≫ v)) (constEnds_toSlice z)
    (by
      rw [restriction_app_app rfl (constEnds_end_assoc z (z ≫ v)) (Category.id_comp _)
        (constEnds_end z), restriction_id]
      rfl)

/-- Constant arrows restrict back. -/
theorem toComma_ofComma : toComma q v z d ≫ ofComma q v z d = 𝟙 _ :=
  (restrictionSquare_comp (𝟙 K) (𝟙 Z) (constEnds_end _) (constEnds_end _)).trans
    (restrictionSquare_eq_id rfl rfl)

variable {q v z d} [Quasicategory S] [Quasicategory K]

/-- **An object that is final at every point is strongly final.** -/
theorem isStronglyFinal_of_toComma (hq : IsCoCartesianFibration q)
    {u : (restrictionComma q v z d) _⦋0⦌} (hu : IsPointwiseFinal ((toComma q v z d).app _ u)) :
    IsStronglyFinal u := by
  intro n b hb
  obtain ⟨F, hF⟩ := hu.isStronglyFinal hq n (b ≫ toComma q v z d)
    (by rw [NatTrans.comp_app_apply, hb])
  exact ⟨F ≫ ofComma q v z d, by rw [reassoc_of% hF, toComma_ofComma, Category.comp_id]⟩

omit [Quasicategory S] [Quasicategory K] in
/-- Pointwise finality passes along invertible edges. -/
theorem IsPointwiseFinal.of_invertible (hq : InnerFibration q) [Quasicategory S] {L : SSet.{u}}
    {σ : L ⟶ K} {w w' : (comma q v z d σ) _⦋0⦌} (hw : IsPointwiseFinal w) {e : Edge w w'}
    (he : IsInvertibleEdge e) : IsPointwiseFinal w' := by
  intro x σx h
  have := quasicategory_comma (v := v) (z := z) (d := d) hq σx
  exact (hw x σx h).of_edge_from (IsInvertibleEdge.map he _)

/-- The image of the constant arrows of a pointwise final object is pointwise final. -/
theorem IsPointwiseFinal.restrict_constEnds (hq : IsCoCartesianFibration q)
    {w : (comma q v z d (𝟙 K)) _⦋0⦌} (hw : IsPointwiseFinal w) :
    IsPointwiseFinal ((toComma q v z d).app _ ((ofComma q v z d).app _ w)) := by
  let A := arrowTriples (𝟙 K) (𝟙 K)
  let Az := arrowTriples (𝟙 K) z
  let vA : A ⟶ S := tripleEnd (𝟙 K) (𝟙 K) ≫ v
  let vz : Az ⟶ S := tripleEnd (𝟙 K) z ≫ z ≫ v
  have hT : toSlice (𝟙 K) z ▷ Δ[1] ≫ fst _ _ ≫ vA = fst _ _ ≫ vz := by
    rw [whiskerRight_fst_assoc, ← Category.assoc (toSlice (𝟙 K) z), toSlice_end, Category.assoc]
  let dM := (restriction q (fst Az Δ[1] ≫ tripleEnd (𝟙 K) z) (Category.assoc _ _ _)).app _ d
  let M := overObjects (restriction q (toSlice (𝟙 K) z ▷ Δ[1]) hT) dM
  let e₀ : M ⟶ comma q v z d (𝟙 K) := restrictionSquare ι₀ ι₀ (ι₀_fst_assoc A vA)
    (ι₀_fst_assoc Az vz) (ι₀_comp _).symm (restriction_app_app _ _ rfl (ι₀_fst_assoc Az _) d)
  let e₁ : M ⟶ comma q v z d (𝟙 K) := restrictionSquare ι₁ ι₁ (ι₁_fst_assoc A vA)
    (ι₁_fst_assoc Az vz) (ι₁_comp _).symm (restriction_app_app _ _ rfl (ι₁_fst_assoc Az _) d)
  let D : comma q v z d (𝟙 K) ⟶ M := restrictionSquare (shrinkEnds (𝟙 K)) (shrinkEnds z)
    (shrinkEnds_end_assoc (𝟙 K) v) (shrinkEnds_end_assoc z (z ≫ v)) (shrinkEnds_toSlice z)
    (restriction_app_app _ _ (Category.assoc _ _ _) (shrinkEnds_end z) d)
  have hD₀ : D ≫ e₀ = 𝟙 _ :=
    (restrictionSquare_comp (𝟙 _) (𝟙 _) (ι₀_shrinkEnds _) (ι₀_shrinkEnds _)).trans
      (restrictionSquare_eq_id rfl rfl)
  have hD₁ : D ≫ e₁ = ofComma q v z d ≫ toComma q v z d :=
    (restrictionSquare_comp _ _ (ι₁_shrinkEnds _) (ι₁_shrinkEnds _)).trans
      (restrictionSquare_comp _ _ rfl rfl).symm
  have he₀ : trivialFibrations e₀ := trivialFibrations_restrictionSquare
    (trivialFibrations_restriction_ι₀ hq vA) (trivialFibrations_restriction_ι₀ hq vz)
  have he₁ : trivialFibrations e₁ := trivialFibrations_restrictionSquare
    (trivialFibrations_restriction_ι₁ hq vA) (trivialFibrations_restriction_ι₁ hq vz)
  have h₀ : e₀.app _ (D.app _ w) = w := by
    rw [← NatTrans.comp_app_apply, hD₀]
    rfl
  have hw' : IsStronglyFinal (e₁.app _ (D.app _ w)) :=
    (IsStronglyFinal.of_trivialFibration he₀ (h₀.symm ▸ hw.isStronglyFinal hq)).app_of_trivialFibration
      he₁
  rw [← NatTrans.comp_app_apply, hD₁, NatTrans.comp_app_apply] at hw'
  obtain ⟨e⟩ := hw'.nonempty_edge w
  exact hw.of_invertible hq.1 ((hw.isStronglyFinal hq).isInvertibleEdge hw' e)

/-- **Pointwise right Kan extensions exist** when final objects exist at points and propagate
along edges, and they are strongly final. -/
theorem exists_isPointwiseFinal_toComma (hq : IsCoCartesianFibration q)
    (hpoint : ∀ y : Δ[0] ⟶ K, ∃ w : (comma q v z d y) _⦋0⦌, IsStronglyFinal w)
    (hedge : ∀ (σ : Δ[1] ⟶ K) (w : (comma q v z d σ) _⦋0⦌),
      IsStronglyFinal ((map q v z d (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])
        (σ' := SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ σ) rfl).app _ w) →
      IsPointwiseFinal w) :
    ∃ u : (restrictionComma q v z d) _⦋0⦌,
      IsStronglyFinal u ∧ IsPointwiseFinal ((toComma q v z d).app _ u) := by
  obtain ⟨w, hw⟩ := exists_isPointwiseFinal hq (𝟙 K) hpoint hedge
  exact ⟨_, isStronglyFinal_of_toComma hq (hw.restrict_constEnds hq), hw.restrict_constEnds hq⟩

/-- Strongly final objects are pointwise final, once these exist. -/
theorem isPointwiseFinal_toComma (hq : IsCoCartesianFibration q)
    (hpoint : ∀ y : Δ[0] ⟶ K, ∃ w : (comma q v z d y) _⦋0⦌, IsStronglyFinal w)
    (hedge : ∀ (σ : Δ[1] ⟶ K) (w : (comma q v z d σ) _⦋0⦌),
      IsStronglyFinal ((map q v z d (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])
        (σ' := SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ σ) rfl).app _ w) →
      IsPointwiseFinal w)
    {u : (restrictionComma q v z d) _⦋0⦌} (hu : IsStronglyFinal u) :
    IsPointwiseFinal ((toComma q v z d).app _ u) := by
  obtain ⟨u', hu', hpw⟩ := exists_isPointwiseFinal_toComma hq hpoint hedge
  obtain ⟨e⟩ := hu.nonempty_edge u'
  exact hpw.of_invertible hq.1 (IsInvertibleEdge.map (hu'.isInvertibleEdge hu e) _)

end LocalComma

end InfinityCat

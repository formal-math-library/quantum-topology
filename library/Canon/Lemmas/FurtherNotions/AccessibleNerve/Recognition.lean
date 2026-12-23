import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.SatakeTheory.CardinalFilteredColimits

/-!
# Recognition of the filtered cocompletion of a small infinity-category

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.11 and 5.4.2.2.

## Main results

* `FurtherNotions.AccessibleNerve.exists_isEquivalence_indCategory`: an infinity-category that embeds
  in presheaves, with small `κ`-filtered colimits of the representable ones for objects, is `Ind_κ`.
-/

universe w u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat SatakeTheory

namespace FurtherNotions.AccessibleNerve

variable {κ : Cardinal.{w}} {A X : SSet.{u}} [Quasicategory X]

/-- A class of objects that is closed under small `κ`-filtered colimits is closed under
isomorphisms. -/
theorem of_vertexIso_of_closed {P : X _⦋0⦌ → Prop}
    (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
      SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c → (∀ k : K _⦋0⦌, P (p.app _ k)) →
        P (coconeApex c)) {a b : X _⦋0⦌} (h : X.VertexIso a b) (ha : P a) : P b := by
  obtain ⟨m⟩ := h
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso m
  obtain ⟨h, h₀, hh⟩ := (isColimitCocone_const_stdSimplex_zero a).exists_of_invertible_edge e he
  obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq (p := SSet.const a) h b
    (h₀.trans (comp_const _ _)) hh.1
  rw [← hc] at hh
  have (n : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj n) :=
    ⟨fun x y ↦ SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exact hP _ (fun n ↦ inferInstance) _ c (isCardinalFiltered_point _) hh.sset fun k ↦ by
    rwa [SSet.const_app_vertex]

/-- The essential image of a full embedding that preserves small `κ`-filtered colimits is closed
under them, if its source has them. -/
theorem coconeApex_mem_imageClosure {f : A ⟶ X} (hf : IsFullEmbedding f)
    (hA : HasCardinalFilteredColimits κ A) (hc : IsCardinalContinuous κ f) {K : SSet.{u}}
    (hKs : ∀ n, Small.{w} (K.obj n)) {p : K ⟶ X} {c : (coconeSpace p) _⦋0⦌}
    (hK : SSet.IsCardinalFiltered κ K) (hcol : SSet.IsColimitCocone c)
    (hp : ∀ k : K _⦋0⦌, p.app _ k ∈ imageClosure f) : coconeApex c ∈ imageClosure f := by
  have : Quasicategory A := hf.1
  obtain ⟨q, hq⟩ := hf.exists_lift hp
  obtain ⟨d, hd⟩ := hA K hKs hK q
  obtain ⟨h, h₀, hh⟩ := IsColimitCocone.exists_of_areNaturallyEquivalent_of_apex
    ((mapsToColimit_iff_isColimitCocone f d).1 (hc K hKs q d hK hd)) (p' := p) (by
      rw [← Category.assoc, ι₀_coconeCylinder]
      exact areNaturallyEquivalent_iff_natEquiv.2 hq)
  obtain ⟨e, he⟩ := hh.exists_isInvertibleEdge (isColimitCocone_of_sset hcol)
    (by rw [h₀, ι₀_coconeCylinder])
  exact ⟨coconeApex d, nonempty_hoIso_of_edge e he⟩

/-- **Recognition of the completion under small `κ`-filtered colimits.**  Let `Φ` be a full
embedding of `N` into the presheaves on `D` that preserves small `κ`-filtered colimits, such that
`N` is generated under them by objects with representable image and every representable presheaf
is in the essential image.  Then `Φ` is an equivalence onto `Ind_κ(D)`. -/
theorem exists_isEquivalence_indCategory {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {N D : SSet.{w + 1}} [Quasicategory (presheaves.{w} D)] {Φ : N ⟶ presheaves.{w} D}
    (hΦ : IsFullEmbedding Φ) (hN : HasCardinalFilteredColimits κ N)
    (hc : IsCardinalContinuous κ Φ) {S : Set (N _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits κ S)
    (hSr : ∀ s ∈ S, presheaves.IsRepresentable (Φ.app _ s))
    (hr : ∀ F, presheaves.IsRepresentable F → F ∈ imageClosure Φ) :
    ∃ F : N ⟶ (indCategory D κ hκ : SSet.{w + 1}), IsEquivalence F := by
  suffices h : indCategory D κ hκ =
      InfinityCat.fullSubcomplex (presheaves.{w} D) (imageClosure Φ) by
    rw [h]
    exact ⟨_, hΦ⟩
  refine le_antisymm (fun n y hy v ↦ hy v _ hr fun K hKs p c hK hcol hp ↦
    coconeApex_mem_imageClosure hΦ hN hc hKs hK hcol hp) fun n y hy v P hP hcl ↦ ?_
  obtain ⟨x, hx⟩ := hy v
  refine of_vertexIso_of_closed hcl hx (hS (fun x ↦ P (Φ.app _ x)) (fun s hs ↦ hP _ (hSr s hs))
    (fun K hKs p c hK hcol hp ↦ ?_) x)
  have h := hcl K hKs (p ≫ Φ) _ hK ((mapsToColimit_iff Φ c).1 (hc K hKs p c hK hcol)) hp
  rwa [coconeApex_coconeSpaceMap] at h

end FurtherNotions.AccessibleNerve

import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationGlue

/-!
# Restriction of relative sections to a part of the family

For a pullback `p'` of `p : W ⟶ Z` along `j : Z' ⟶ Z` over `K`, sections of `p` restrict to
sections of `p'`.  When `j` is a monomorphism and `p` a left fibration the restriction is a left
fibration, so the sections over a union of two parts are the strict fibre product of the sections
over the parts, and affineness is decided on one part and on the overlap.

## Main definitions and results

* `LanglandsSpectral.restrictEnds`: the restriction, with `adjunctMap_restrictEnds`.
* `LanglandsSpectral.leftFibrations_restrictEnds`: it is a left fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {K Z Z' W W' : SSet.{u}} {z : Z ⟶ K} {z' : Z' ⟶ K} {p : W ⟶ Z} {p' : W' ⟶ Z'}
  {j : Z' ⟶ Z} {i : W' ⟶ W}

/-- Restriction of sections along a map of the ends. -/
def restrictEnds (hz : j ≫ z = z') (sq : IsPullback i p' p j) :
    endsPushforward z p ⟶ endsPushforward z' p' :=
  endsPushforward.lift _
    (sq.lift (endMap _ j hz ≫ endsPushforward.adjunctMap (𝟙 _)) (tripleEnd _ z')
      (by rw [Category.assoc, endsPushforward.adjunctMap_comp, endMap_end]))
    (sq.lift_snd _ _ _)

/-- A restricted family of sections has the restricted values. -/
theorem adjunctMap_restrictEnds (hz : j ≫ z = z') (sq : IsPullback i p' p j) {T : Over K}
    (f : T ⟶ endsPushforward z p) :
    endsPushforward.adjunctMap (f ≫ restrictEnds hz sq) ≫ i =
      endMap T.hom j hz ≫ endsPushforward.adjunctMap f := by
  rw [endsPushforward.adjunctMap_naturality, restrictEnds, endsPushforward.adjunctMap_lift,
    Category.assoc, sq.lift_fst, ← Category.assoc, arrowTriplesMap_endMap, Category.assoc,
    ← endsPushforward.adjunctMap_naturality, Category.comp_id]

/-- Compatible maps over the ends glue on the union of their triples. -/
theorem exists_desc_over_ends {T : SSet.{u}} (σ : T ⟶ K) (C : T.Subcomplex) [Mono j]
    (hz : j ≫ z = z') {u₁ : arrowTriples (C.ι ≫ σ) z ⟶ W} {u₂ : arrowTriples σ z' ⟶ W}
    (h₁ : u₁ ≫ p = tripleEnd _ z) (h₂ : u₂ ≫ p = tripleEnd σ z' ≫ j)
    (h : endMap (C.ι ≫ σ) j hz ≫ u₁ = arrowTriplesMap C.ι (q := σ) rfl z' ≫ u₂) :
    ∃ t : (triplesUnion σ z C (SSet.Subcomplex.range j) : SSet.{u}) ⟶ W,
      t ≫ p = (triplesUnion σ z C (SSet.Subcomplex.range j)).ι ≫ tripleEnd σ z ∧
      ∀ w : arrowTriples σ z ⟶ W, (triplesUnion σ z C (SSet.Subcomplex.range j)).ι ≫ w = t →
        arrowTriplesMap C.ι (q := σ) rfl z ≫ w = u₁ ∧ endMap σ j hz ≫ w = u₂ := by
  let F := arrowTriplesMap C.ι (q := σ) rfl z
  let G := endMap σ j hz
  let M := triplesUnion σ z C (SSet.Subcomplex.range j)
  have : Mono F := mono_arrowTriplesMap _ _ _
  have : Mono G := mono_endMap _ _ _
  have hM : M ≤ SSet.Subcomplex.range F ⊔ SSet.Subcomplex.range G := by
    rintro d y (hy | hy)
    · exact Or.inl (mem_range_arrowTriplesMap σ C hy)
    · exact Or.inr (mem_range_endMap σ j hz hy)
  obtain ⟨t, ht₁, ht₂⟩ := exists_glue F G M hM u₁ u₂
    fun d a b e ↦ app_eq_of_compatible σ C j hz u₁ u₂ h e
  have hpt : F ≫ triplePoint σ z = triplePoint _ z ≫ C.ι := arrowTriplesMap_point _ _ _
  have hend : G ≫ tripleEnd σ z = tripleEnd σ z' ≫ j := endMap_end _ _ _
  have memF : ∀ d a, F.app d a ∈ M.obj d := fun d a ↦ Or.inl
    ((congrArg (· ∈ C.obj d) (ConcreteCategory.congr_hom (NatTrans.congr_app hpt d) a)).mpr
      ((triplePoint (C.ι ≫ σ) z).app d a).2)
  have memG : ∀ d a, G.app d a ∈ M.obj d := fun d a ↦ Or.inr
    ((congrArg (· ∈ (SSet.Subcomplex.range j).obj d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hend d) a)).mpr ⟨_, rfl⟩)
  refine ⟨t, NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_),
    fun w hw ↦ ⟨?_, ?_⟩⟩
  · change p.app d (t.app d x) = (tripleEnd σ z).app d x.1
    obtain ⟨a, ha⟩ | ⟨b, hb⟩ := hM d x.2
    · rw [ht₁ d x a ha, ← ha, ← NatTrans.comp_app_apply F, arrowTriplesMap_end]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) a
    · rw [ht₂ d x b hb, ← hb, ← NatTrans.comp_app_apply G, hend]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) b
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw d) ⟨_, memF d a⟩).trans
        (ht₁ d ⟨_, memF d a⟩ a rfl))
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun b ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw d) ⟨_, memG d b⟩).trans
        (ht₂ d ⟨_, memG d b⟩ b rfl))

/-- **Restriction of sections along a monomorphism is a left fibration.** -/
theorem leftFibrations_restrictEnds [SSet.Quasicategory K] [Mono j] (hz : j ≫ z = z')
    (sq : IsPullback i p' p j) (hp : SSet.leftFibrations p) :
    SSet.leftFibrations (restrictEnds hz sq).left := by
  rintro _ _ _ ⟨k, hk⟩
  refine ⟨fun {f b} csq ↦ ?_⟩
  rename_i n
  let C : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  let σ : (Δ[n + 1] : SSet.{u}) ⟶ K := b ≫ (endsPushforward z' p').hom
  let c : Over.mk (C.ι ≫ σ) ⟶ Over.mk σ := Over.homMk C.ι rfl
  let bΔ : Over.mk σ ⟶ endsPushforward z' p' := Over.homMk b rfl
  let fΛ : Over.mk (C.ι ≫ σ) ⟶ endsPushforward z p := Over.homMk f (by
    refine (congrArg (f ≫ ·) (Over.w (restrictEnds hz sq)).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) csq.w).trans (Category.assoc _ _ _)))
  have hc : fΛ ≫ restrictEnds hz sq = c ≫ bΔ := Over.OverMorphism.ext csq.w
  let uΛ := endsPushforward.adjunctMap (T := Over.mk (C.ι ≫ σ)) fΛ
  let vΔ := endsPushforward.adjunctMap (T := Over.mk σ) bΔ
  have huv : endMap (C.ι ≫ σ) j hz ≫ uΛ = arrowTriplesMap C.ι (q := σ) rfl z' ≫ vΔ ≫ i := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine (adjunctMap_restrictEnds (T := Over.mk (C.ι ≫ σ)) hz sq fΛ).symm.trans ?_
    rw [hc, endsPushforward.adjunctMap_naturality]
    rfl
  have hu : uΛ ≫ p = tripleEnd (C.ι ≫ σ) z :=
    endsPushforward.adjunctMap_comp (T := Over.mk (C.ι ≫ σ)) fΛ
  have hv : (vΔ ≫ i) ≫ p = tripleEnd σ z' ≫ j :=
    (Category.assoc _ _ _).trans ((congrArg (vΔ ≫ ·) sq.w).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ j) (endsPushforward.adjunctMap_comp (T := Over.mk σ) bΔ))))
  obtain ⟨t, ht, htw⟩ := exists_desc_over_ends σ C hz (u₁ := uΛ) (u₂ := vΔ ≫ i) hu hv huv
  obtain ⟨w, hw, hwt⟩ := exists_extension_triplesUnion_over_ends_of_horn hp k hk σ z _ t ht
  obtain ⟨hwF, hwG⟩ := htw w hwt
  let g := endsPushforward.lift (Over.mk σ) w hw
  refine ⟨⟨⟨g.left, ?_, ?_⟩⟩⟩
  · refine congrArg CommaMorphism.left (endsPushforward.hom_ext (f := c ≫ g) (f' := fΛ) ?_)
    rw [endsPushforward.adjunctMap_naturality, endsPushforward.adjunctMap_lift]
    exact hwF
  · refine congrArg CommaMorphism.left
      (endsPushforward.hom_ext (f := g ≫ restrictEnds hz sq) (f' := bΔ) (sq.hom_ext ?_ ?_))
    · rw [adjunctMap_restrictEnds, endsPushforward.adjunctMap_lift]
      exact hwG
    · rw [endsPushforward.adjunctMap_comp, endsPushforward.adjunctMap_comp]

end LanglandsSpectral

end

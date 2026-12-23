import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.BarCorolla
import Canon.Lemmas.InfinityCat.ProductColimits
import Canon.Lemmas.InfinityCat.Proofs.TransportedColimit
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.FurtherNotions.ModuleUnit.Underlying

/-!
# Colimits of families in a symmetric monoidal infinity-category

A diagram `δ` of families of objects whose maps forget no member has a diagram `d` of tensor
products.  If its shape is sifted, as for simplicial objects, the colimits of `d` are the apices of
the colimit cones on `δ` whose legs tensor the members of the families.  No compatibility of the
tensor product with colimits is needed: transport from one object to a family gives the object
itself and units as members.

## Main results

* `InfinityCat.IsSymmetricMonoidal.preservesColimitsOfShape_of_one`
* `InfinityCat.IsSymmetricMonoidal.exists_isColimitCocone_iff_exists_isColimitOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.NerveCone

noncomputable section

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **Transport from one object to a family preserves sifted colimits**, in every symmetric
monoidal infinity-category: every member of the family is the object itself or the unit. -/
theorem IsSymmetricMonoidal.preservesColimitsOfShape_of_one (hq : IsSymmetricMonoidal q)
    {K : SSet.{u}} (hK : IsSifted K) {m : ℕ} {φ : FinPtd.of 1 ⟶ FinPtd.of.{u} m}
    {G : (fibre q (NFin.pt 1) : SSet.{u}) ⟶ fibre q (NFin.pt m)}
    (hG : IsAssociatedFunctor q (s := NFin.pt 1) (t := NFin.pt m) (nerve.edgeMk φ) G) :
    PreservesColimitsOfShape K G := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre q v : SSet.{u}) := fun v ↦ quasicategory_fibre q v
  intro h x hh
  obtain ⟨F, hF, hFe⟩ := hq.segal m
  refine (hFe.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const G hh.1)).1
    (isColimitCocone_pi fun i ↦ ?_)
  have ex : (Pi.π (fun _ ↦ (fibre q (NFin.pt 1) : SSet.{u})) i).app _
      ((Pi.lift F).app _ (G.app _ x)) = (G ≫ F i).app _ x :=
    congrArg (fun ψ : (fibre q (NFin.pt m) : SSet.{u}) ⟶ _ ↦ ψ.app _ (G.app _ x))
      (Pi.lift_π F i)
  rw [Category.assoc, Pi.lift_π, Category.assoc, ex]
  have hex {k l : ℕ} (ψ : FinPtd.of.{u} k ⟶ FinPtd.of l) :
      ∃ M : (fibre q (NFin.pt k) : SSet.{u}) ⟶ fibre q (NFin.pt l),
        IsAssociatedFunctor q (s := NFin.pt k) (t := NFin.pt l) (nerve.edgeMk ψ) M :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hc _
  obtain ⟨M, hM⟩ := hex (φ ≫ FinPtd.rho m i)
  have hGM : AreNaturallyEquivalent (G ≫ F i) M :=
    hG.areNaturallyEquivalent_comp hc rfl (hF i) hM
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hGM hh.1).2 ?_
  rcases hφ : (φ ≫ FinPtd.rho m i : FinPtd.of 1 ⟶ FinPtd.of 1) 0 with _ | j
  · let z : FinPtd.of.{u} 1 ⟶ FinPtd.of 0 := fun _ ↦ none
    let w : FinPtd.of.{u} 0 ⟶ FinPtd.of 1 := fun k ↦ k.elim0
    obtain ⟨A, hA⟩ := hex z
    obtain ⟨B, hB⟩ := hex w
    have hzw : z ≫ w = φ ≫ FinPtd.rho m i := funext fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hφ.symm
    have hAB : AreNaturallyEquivalent (A ≫ B) M := hA.areNaturallyEquivalent_comp hc hzw hB hM
    refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent (hAB.symm.trans
      ((hq.areNaturallyEquivalent_fibre_zero A (SSet.const (A.app _ x))).comp_right B)) hh.1).2 ?_
    rw [const_comp, comp_const, SSet.const_app_vertex]
    exact FoundationalLemmas.isColimitCocone_const_of_isSifted hK _
  · have hφ' : φ ≫ FinPtd.rho m i = 𝟙 _ := funext fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hφ.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    rw [hφ'] at hM
    have hM' : AreNaturallyEquivalent M (𝟙 _) :=
      IsAssociatedFunctor.areNaturallyEquivalent_edgeMk_id hc hM
    refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hM' hh.1).2 ?_
    simpa using hh

/-- The component of a homotopy over a natural transformation lies over the component. -/
theorem app_component_eq_mk₁ {K D : Type u} [Category.{0} K] [Category.{0} D] {X : SSet.{u}}
    {p : X ⟶ nerve D} {F F' : K ⥤ D} {α : F ⟶ F'} {T : nerve K ⊗ Δ[1] ⟶ X}
    (hT : T ≫ p = nerveHomotopy α) (a : K) :
    p.app _ (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ T)) =
      ComposableArrows.mk₁ (α.app a) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hT]
  exact component_nerveHomotopy α a

/-- A cone of families with apex `⟨1⟩` whose legs forget no member is the cone of its fold maps. -/
theorem eq_coneOfCocone_of_ne_none {K : Type u} [Category.{0} K] {F : K ⥤ FinPtd.{u}}
    {α : F ⟶ (Functor.const K).obj (FinPtd.of 1)} (hα : ∀ a i, α.app a i ≠ none)
    {γ : Join K (Fin 1) ⥤ FinPtd.{u}} (hF : Join.inclLeft K (Fin 1) ⋙ γ = F)
    (h1 : γ.obj (.right 0) = FinPtd.of 1) (hγ : ∀ a i, γ.map (Join.edge a 0) i ≠ none) :
    γ = coneOfCocone α := by
  subst hF
  refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' f ↦ ?_
  · rcases z with a | j
    · rfl
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h1
  · cases f with
    | left a b g => rfl
    | right i j g =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      have key : ∀ {b c : FinPtd.{u}}, b = c → HEq (𝟙 b) (𝟙 c) := by rintro b _ rfl; rfl
      exact (heq_of_eq (γ.map_id (.right 0))).trans (key h1)
    | edge a j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_ne_none _ _ rfl h1 (congrArg FinPtd.card h1) (hγ a) (hα a)

/-- **The colimits of the tensor products of a diagram of families are the apices of its colimit
cones** with legs that forget no member, for sifted shapes. -/
theorem IsSymmetricMonoidal.exists_isColimitCocone_iff_exists_isColimitOver
    (hq : IsSymmetricMonoidal q) {K : Type u} [Category.{0} K] (hK : IsSifted (nerve K))
    {δ : nerve K ⟶ V} {d : nerve K ⟶ (underlying q : SSet.{u})} {G : nerve K ⊗ Δ[1] ⟶ V}
    (h₀ : ι₀ ≫ G = δ) (h₁ : ι₁ ≫ G = d ≫ (underlying q).ι)
    (hG : ∀ k, let e := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)
      IsCoCartesianEdge q e ∧ ∃ n, q.app _ e = (NFin.fold n).edge)
    {x : (underlying q : SSet.{u}) _⦋0⦌} :
    (∃ h, ι₀ ≫ h = d ∧ IsColimitCocone h x) ↔
      ∃ c : nerve (Join K (Fin 1)) ⟶ V, nerveMap (Join.inclLeft K (Fin 1)) ≫ c = δ ∧
        c.app _ (rightVertex K 0 0) = x.1 ∧
          (∃ γ, c ≫ q = nerveMap γ ∧ (γ.obj (.right 0)).card = 1 ∧
            ∀ a i, γ.map (Join.edge a 0) i ≠ none) ∧ IsColimitOver q c := by
  obtain ⟨F, hδ⟩ : ∃ F : K ⥤ FinPtd.{u}, δ ≫ q = nerveMap F :=
    ⟨functorOfNerveMap (δ ≫ q), (nerveMap_functorOfNerveMap _).symm⟩
  have hG₀ : ι₀ ≫ G ≫ q = nerveMap F := by rw [← Category.assoc, h₀, hδ]
  have hG₁ : ι₁ ≫ G ≫ q = nerveMap ((Functor.const K).obj (FinPtd.of 1)) := by
    rw [← Category.assoc, h₁, Category.assoc, fibre_ι_comp, comp_const, nerveMap_const]
    rfl
  obtain ⟨α, hGα⟩ : ∃ α : F ⟶ (Functor.const K).obj (FinPtd.of 1), G ≫ q = nerveHomotopy α :=
    ⟨_, eq_nerveHomotopy (G ≫ q) hG₀ hG₁⟩
  have hd : IsCoCartesianTransport q α δ d := ⟨G, hGα, h₀, h₁, fun k ↦ (hG k).1⟩
  have hα : ∀ a i, α.app a i ≠ none := fun a ↦ by
    obtain ⟨-, n, hn⟩ := hG (nerveEquiv.symm a)
    have e : ComposableArrows.mk₁ (α.app a) = ComposableArrows.mk₁ (FinPtd.fold.{u} n) :=
      (app_component_eq_mk₁ hGα a).symm.trans hn
    exact (congrArg (fun z : ComposableArrows FinPtd.{u} 1 ↦ ∀ i, z.hom i ≠ none) e).mpr
      fun _ ↦ Option.some_ne_none _
  have hpres {t : FinPtd.{u}} (φ : FinPtd.of 1 ⟶ t)
      {M : (fibre q (nerveEquiv.symm (FinPtd.of 1)) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm t)}
      (hM : IsAssociatedFunctor q (nerve.edgeMk φ) M) : PreservesColimitsOfShape (nerve K) M :=
    hq.preservesColimitsOfShape_of_one (m := t.card) hK hM
  refine (exists_isColimitOver_iff_exists_isColimitCocone hq.isCoCartesianFibration hd
    hpres).symm.trans ⟨?_, ?_⟩
  · rintro ⟨c, hcd, hcq, hcx, hc⟩
    exact ⟨c, hcd, hcx, ⟨_, hcq, rfl, hα⟩, hc⟩
  · rintro ⟨c, hcd, hcx, ⟨γ, hcq, h1, hγ⟩, hc⟩
    refine ⟨c, hcd, hcq.trans (congrArg nerveMap (eq_coneOfCocone_of_ne_none hα
      (nerveMap_injective ?_) (ULift.ext _ _ h1) hγ)), hcx, hc⟩
    refine (congrArg (nerveMap (Join.inclLeft K (Fin 1)) ≫ ·) hcq).symm.trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hcd).trans hδ)

end InfinityCat

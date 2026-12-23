import Canon.Lemmas.Kirby.Handlebody.KnottedArc
import Canon.Lemmas.FurtherNotions.KirbyComponent.PullMirror

/-!
# Cancelling pairs and slides at any place of a component

A closed component is cut at one place and its two ends are pulled to the right edge. When the
parallels of the arc obtained are an arc family, a dotted unknot around the component at that
place cancels with it, and a strand beside it slides over it.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyComponent

open Kirby Kirby.KirbyTangleCat

attribute [local instance] strandPairing

/-- A family followed by curls of the bundle. -/
theorem isArcFamily_comp_bundleTwist {L M : KirbyTangleCat}
    {Φ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ M ⊗ A} (hΦ : IsArcFamily Φ) (b : Bool) :
    IsArcFamily fun A => Φ A ≫ M ◁ bundleTwist b A :=
  (hΦ.comp ((isArcFamily_whiskerRight (ρ_ M).inv).comp
    (((isArcFamily_bundleTwist b).whiskerLeft M).comp
      (isArcFamily_whiskerRight (ρ_ M).hom)))).congr fun A => by monoidal

/-- A closed component with a dotted unknot around one of its strands cancels with it, when the
component cut there and pulled to the right edge is an arc family. -/
theorem ringAt_cancel {L M : KirbyTangleCat} {P Q : KirbyTangleCat → KirbyTangleCat}
    (f : ∀ A, L ⟶ (P A ⊗ A) ⊗ Q A) (g : ∀ A, (P A ⊗ A) ⊗ Q A ⟶ M)
    (h : IsArcFamily fun A => f A ▷ A ≫ exchange (P A) A (Q A) ≫ g A ▷ A) :
    f strand ≫ (P strand ◁ ringAt strand) ▷ Q strand ≫ g strand =
      f (𝟙_ KirbyTangleCat) ≫ g (𝟙_ KirbyTangleCat) := by
  obtain ⟨T, hT⟩ := (isArcFamily_comp_bundleTwist h false).exists_markedStrand
  have e₁ : arcOne T = _ := eq_of_heq (hT strand)
  have e₀ : (homMk (T.realize 0) : L ⊗ 𝟙_ KirbyTangleCat ⟶ M ⊗ 𝟙_ KirbyTangleCat) =
      _ := eq_of_heq (hT (𝟙_ KirbyTangleCat))
  have hT' := ringedClosure_eq T
  rw [e₁, e₀, bundleTwist_unit, MonoidalCategory.whiskerLeft_id, Category.comp_id, pull_unit] at hT'
  have hr : η_ strand strand ≫ ringAt strand ▷ strand =
      η_ strand strand ≫ strand ◁ ringAt strand := by
    have h1 := ringAt_turn_cup strand
    rwa [show cupAt strand = η_ strand strand from nestedCup_strand] at h1
  rw [← hT', pull_closed_tensorHom (f strand) (g strand) _ _ _ _ _ hr,
    show Curl.curl (η_ strand strand) (ε_ strand strand) = bundleTwist true strand from
      (bundleTwist_strand true).symm, ← Category.assoc (bundleTwist false strand),
    show bundleTwist false strand ≫ bundleTwist true strand = 𝟙 _ from bundleTwist_comp false _,
    Category.id_comp]

/-- Curls through nested minima and maxima are curls of bundles. -/
theorem curl_nest {A A' B B' : KirbyTangleCat} (ηA : 𝟙_ KirbyTangleCat ⟶ A ⊗ A')
    (eA : A ⊗ A' ⟶ 𝟙_ KirbyTangleCat) (ηB : 𝟙_ KirbyTangleCat ⟶ B ⊗ B')
    (eB : B ⊗ B' ⟶ 𝟙_ KirbyTangleCat) (hA : Curl.curl ηA eA = bundleTwist true A)
    (hB : Curl.curl ηB eB = bundleTwist true B) :
    Curl.curl (cupNest ηA ηB) (capNest eA eB) = bundleTwist true (A ⊗ B) := by
  refine (Curl.curl_tensor ηA eA ηB eB).trans ?_
  rw [bundleTwist_tensor, ← signedBraiding_omega true, hA, hB, tensorHom_def']
  change _ = (A ◁ bundleTwist true B ≫ bundleTwist true A ▷ B) ≫ (β_ A B).hom ≫ (β_ B A).hom
  rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc]

/-- A strand beside a closed component slides over it, when the component cut there together with
the strand and pulled to the right edge is an arc family. -/
theorem slide_band {L M : KirbyTangleCat} {P Q : KirbyTangleCat → KirbyTangleCat}
    (f : ∀ A, L ⟶ (P A ⊗ (strand ⊗ A)) ⊗ Q A) (g : ∀ A, (P A ⊗ (strand ⊗ A)) ⊗ Q A ⟶ M)
    (h : IsArcFamily fun A => (α_ L strand A).hom ≫ (f A ▷ (strand ⊗ A) ≫
      exchange (P A) (strand ⊗ A) (Q A) ≫ g A ▷ (strand ⊗ A)) ≫ (α_ M strand A).inv) :
    f strand ≫ g strand = f (strand ⊗ strand) ≫
      (P (strand ⊗ strand) ◁ band strand) ▷ Q (strand ⊗ strand) ≫ g (strand ⊗ strand) := by
  have ht : IsArcFamily fun A => M ◁ bundleTwist false A :=
    (isArcFamily_comp_bundleTwist (isArcFamily_whiskerRight (𝟙 M)) false).congr fun A => by simp
  obtain ⟨T, hT⟩ := ((h.comp (ht.shift strand)).congr (Ψ := fun A => (α_ L strand A).hom ≫
    ((f A ▷ (strand ⊗ A) ≫ exchange (P A) (strand ⊗ A) (Q A) ≫ g A ▷ (strand ⊗ A)) ≫
      M ◁ bundleTwist false (strand ⊗ A)) ≫ (α_ M strand A).inv)
        fun A => by simp).exists_markedStrand
  have e₁ : arcOne T = _ := eq_of_heq (hT strand)
  have e₂ : arcTwo T = _ := eq_of_heq (hT (strand ⊗ strand))
  have hs := closing_whiskerRight_eq_slidForm T
  rw [e₁, e₂] at hs
  have c₁ : Curl.curl (η_ strand strand) (ε_ strand strand) = bundleTwist true strand :=
    (bundleTwist_strand true).symm
  have c₂ := curl_nest _ _ _ _ c₁ c₁
  refine slide_of_pull (f strand) (g strand) (f (strand ⊗ strand)) (g (strand ⊗ strand)) _ _
    ?_ ?_ hs
  · rw [c₂]
    exact bundleTwist_comp false _
  · rw [curl_nest _ _ _ _ c₁ c₂]
    exact bundleTwist_comp false _

/-- Morphisms passing dotted unknots slide along the bundles of an arc family. -/
theorem whiskerLeft_comp_arcFamily {L M : KirbyTangleCat}
    {Φ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ M ⊗ A} (hΦ : IsArcFamily Φ)
    {A B : KirbyTangleCat} {j : A ⟶ B} (hj : IsRingNatural j) :
    L ◁ j ≫ Φ B = Φ A ≫ M ◁ j := by
  have h : ∀ A : KirbyTangleCat, Φ A = LoopTurn.bendAt (Φ strand) ▷ A ≫
      (α_ M (strand ⊗ strand) A).hom ≫ M ◁ action A := fun A => (hΦ.familyLoop_eq A.ends).symm
  rw [h B, h A, ← Category.assoc, whisker_exchange]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hj.action_naturality]
  simp

/-- A strand on the right of a closed component slides over it. -/
theorem slide_bandDual {L M : KirbyTangleCat}
    {P Q : KirbyTangleCat → KirbyTangleCat}
    (f : ∀ A, L ⟶ (P A ⊗ (A ⊗ strand)) ⊗ Q A) (g : ∀ A, (P A ⊗ (A ⊗ strand)) ⊗ Q A ⟶ M)
    (h : IsArcFamily fun A => (α_ L strand A).hom ≫
      ((f A ≫ (P A ◁ (β_ A strand).hom) ▷ Q A) ▷ (strand ⊗ A) ≫
        exchange (P A) (strand ⊗ A) (Q A) ≫
          ((P A ◁ (β_ A strand).inv) ▷ Q A ≫ g A) ▷ (strand ⊗ A)) ≫ (α_ M strand A).inv) :
    f strand ≫ g strand = f (strand ⊗ strand) ≫
      (P (strand ⊗ strand) ◁ bandDual strand) ▷ Q (strand ⊗ strand) ≫ g (strand ⊗ strand) := by
  have h₁ := slide_band _ _ h
  have c₁ : Curl.curl (η_ strand strand) (ε_ strand strand) = bundleTwist true strand :=
    (bundleTwist_strand true).symm
  have hK : Curl.curlRight strand ≫ bundleTwist false strand = 𝟙 strand :=
    (congrArg (· ≫ bundleTwist false strand) c₁).trans (bundleTwist_comp true strand)
  have hK' : η_ strand strand ≫ bundleTwist false strand ▷ strand =
      η_ strand strand ≫ strand ◁ bundleTwist false strand :=
    turn_inverse _ (ExactPairing.coevaluation_turn _ _ (Curl.curl_turn curlRight_eq_curlLeft)) hK hK
  let j : strand ⊗ strand ⟶ strand ⊗ strand :=
    (β_ strand strand).inv ≫ strand ◁ bundleTwist false strand
  have hr : IsRingNatural j :=
    (isRingNatural_signedBraiding false strand strand).comp
      ((isRingNatural_bundleTwist false strand).whiskerLeft strand)
  let i : strand ⊗ strand ⟶ strand ⊗ strand :=
    strand ◁ Curl.curlRight strand ≫ (β_ strand strand).hom
  have hb : (β_ (strand ⊗ strand) strand).inv ≫ bandDual strand ≫
      (β_ (strand ⊗ strand) strand).hom = (strand ◁ i ≫ band strand) ≫ strand ◁ j :=
    (bandDual_conj curlRight_eq_curlLeft hK hK').trans (Category.assoc _ _ _).symm
  have hi : strand ◁ j ≫ strand ◁ i ≫ band strand = band strand := by
    have e : j ≫ i = 𝟙 _ := by
      simp only [i, j, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        show bundleTwist false strand ≫ Curl.curlRight strand = 𝟙 strand from
          (congrArg (bundleTwist false strand ≫ ·) c₁).trans (bundleTwist_comp false strand)]
      simp
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, e]
    simp
  have h₂ := pull_cyclic (f (strand ⊗ strand) ≫ (P (strand ⊗ strand) ◁
      (β_ (strand ⊗ strand) strand).hom) ▷ Q (strand ⊗ strand))
    ((P (strand ⊗ strand) ◁ (β_ (strand ⊗ strand) strand).inv) ▷ Q (strand ⊗ strand) ≫
      g (strand ⊗ strand)) _ _ _
    ((congrArg (bundleTwist false _ ≫ ·) (curl_nest _ _ _ _ c₁ (curl_nest _ _ _ _ c₁ c₁))).trans
      (bundleTwist_comp false _))
    (strand ◁ i ≫ band strand) (strand ◁ j) _
    (cupNest_comp_whiskerLeft _ _ j _ (cupNest_comp_braiding_inv hK')) ?_
  · rw [← hb, hi] at h₂
    exact (comp_iso_comp _ _ _).symm.trans ((h₁.trans h₂.symm).trans (comp_conj_comp _ _ _ _))
  · exact whiskerLeft_comm_of_assoc _ j (whiskerLeft_comp_arcFamily h hr)

end FurtherNotions.KirbyComponent

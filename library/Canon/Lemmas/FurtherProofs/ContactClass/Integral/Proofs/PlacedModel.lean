/-
Lemmas only: a placed stretched stabilisation is the model of a short neck.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StretchedSigns

/-!
# Placed stabilisations as models

A stretched stabilisation in the manifold is the model of a neck by a biholomorphism that carries
circles, basepoint and path.  Outside the disc of the stabilisation the old surface is where it was,
and the tuples there with the crossing added are carried to each other.

## Main results

* `FurtherProofs.ContactClass.exists_placedModel`: the biholomorphism.
-/

open Set Metric Topology HeegaardFloer FloerAnalysis FloerTheory.NaturalityStabilisation
open FurtherTheory.FloerNaturality.Placement FloerAnalysis.StabilisationExample
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.Stab (oldMap newMap)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} (hd : 0 < D.genus + 1 - 1)
  {z : OpenPartialHomeomorph D.Surface ℂ}
  {hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface} {hz : closedBall (0 : ℂ) 1 ⊆ z.target}
  {hdisj : Disjoint (z.symm '' closedBall 0 1)
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint})}
  {hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
    (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal}
  {hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J}
  {ε : Ioo (0 : ℝ) (1 / 4)} (hε : ε.1 ∈ Ioc (0 : ℝ) (1 / 16))
  {h : (steepDatum hzm hz hdisj hnear hJ).ConnectedSum ε ≃ₜ D'.Surface}

/-- The tuples off the disc with the crossing added are carried to the tuples `x × {c}`. -/
theorem carries_neckCrossing {K : StabilisationDatum D J} {S' : Type*} [TopologicalSpace S']
    {g : K.ConnectedSum ε → S'} {H : (neckModel hd hzm hz hdisj hε).Surface → S'}
    (hold : ∀ q ∈ (K.oldPart ε).source, H (oldMap (neckCoordinates hzm hz hε) q) =
      g (K.oldPart ε q))
    (hnew : H (newMap (neckCoordinates hzm hz hε) (AngleTorus.mk 1 1)) =
      g (K.newPart ε K.crossing)) {x : D.SymProduct}
    (hx : ∀ q ∈ SymmetricProductSpace.points x, q ∈ (K.oldPart ε).source) {n' : ℕ}
    {x' : SymmetricProductSpace S' n'} (h : K.AppendsCrossing ε g x x') :
    Carries H (neckCrossing hd hzm hz hdisj hε x) x' := by
  obtain ⟨p, σ, rfl, rfl⟩ := h
  let c := neckCoordinates hzm hz hε
  refine ⟨(Fin.cons (newMap c (AngleTorus.mk 1 1)) (oldMap c ∘ p) :
      Fin (D.genus + 1 - 1 + 1) → FloerAnalysis.Stab.ModelSurface c),
    σ.trans (finSuccEquiv _).symm, (FloerAnalysis.Stab.gluePoint_mk (e := oldMap c) p _).symm,
    congrArg SymmetricProductSpace.mk (funext fun i => ?_)⟩
  show H (Fin.cons (α := fun _ => FloerAnalysis.Stab.ModelSurface c) (newMap c (AngleTorus.mk 1 1))
    (oldMap c ∘ p) ((finSuccEquiv _).symm (σ i))) = g ((σ i).elim _ _)
  rcases σ i with _ | k
  exacts [hnew, hold _ (hx _ (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩))]

/-- **A placed stabilisation is the model of a neck.** -/
theorem exists_placedModel (e : D'.genus = D.genus + 1)
    (hp : (steepDatum hzm hz hdisj hnear hJ).IsPlacedBy ε D' J' h) :
    ∃ H : (neckModel hd hzm hz hdisj hε).Surface ≃ₜ D'.Surface,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.symm ∧
      IntertwinesPaths H (neckPath J hd hzm hz hdisj hε) J' ∧
      range (fun i => range (H ∘ (neckModel hd hzm hz hdisj hε).lower i)) =
        range (range ∘ D'.lower) ∧
      range (fun i => range (H ∘ (neckModel hd hzm hz hdisj hε).upper i)) =
        range (range ∘ D'.upper) ∧
      H '' range (neckModel hd hzm hz hdisj hε).w = {D'.basepoint} ∧
      (∀ q ∉ z.symm '' closedBall 0 1,
        D'.inclusion (H (oldMap (neckCoordinates hzm hz hε) q)) = D.inclusion q) ∧
      ∀ (x : D.SymProduct) (x' : D'.SymProduct),
        (∀ q ∈ SymmetricProductSpace.points x, q ∉ z.symm '' closedBall 0 1) →
        (steepDatum hzm hz hdisj hnear hJ).AppendsCrossing ε h x x' →
          Carries H (neckCrossing hd hzm hz hdisj hε x) x' := by
  obtain ⟨F, hF, hF', hFo, hFn, hFJ⟩ := exists_model_steepDatum hzm hz hdisj hnear hJ ε hε
  obtain ⟨hh, hh', hJ', hl, hu, hb, c, -, -, -, hout, -⟩ := hp
  have hcross : torusShift (AngleTorus.mk (Circle.exp π) (Circle.exp π)) = AngleTorus.mk 1 1 := by
    rw [torusShift_mk, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hsrc := Stab.torusCircles_subset_source (neckCoordinates hzm hz hε)
    (neckCoordinates_target hzm hz hε)
  have hopt : ∀ {S : Type} {n : ℕ} (γ : Fin (n + 1) → Set S) (N : Set S) (O : Fin n → Set S),
      (∀ o : Option (Fin n), γ (finSuccEquivLast.symm o) = o.elim N O) →
      range γ = insert N (range O) := fun γ N O hγ => by
    rw [← finSuccEquivLast.symm.surjective.range_comp γ]
    ext s
    constructor
    · rintro ⟨o, rfl⟩
      rcases o with _ | k
      exacts [Or.inl (hγ none), Or.inr ⟨k, (hγ (some k)).symm⟩]
    · rintro (rfl | ⟨k, rfl⟩)
      exacts [⟨none, hγ none⟩, ⟨some k, hγ (some k)⟩]
  have hmem : ∀ q ∉ z.symm '' closedBall 0 1,
      q ∈ ((steepDatum hzm hz hdisj hnear hJ).oldPart ε).source := fun q hq => by
    rw [((steepDatum hzm hz hdisj hnear hJ).isPlumbing ε).1]
    exact fun h => hq (image_mono (closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))) h)
  have hold : ∀ q ∈ ((steepDatum hzm hz hdisj hnear hJ).oldPart ε).source,
      (F.trans h) (oldMap (neckCoordinates hzm hz hε) q) =
        h ((steepDatum hzm hz hdisj hnear hJ).oldPart ε q) := fun q hq => congrArg h (hFo q hq)
  refine ⟨F.trans h, hh.comp hF, hF'.comp hh',
    hFJ.comp hJ' (exists_diffeomorph_carries_of_mdifferentiable hF hF' rfl)
      (exists_diffeomorph_carries_of_mdifferentiable hh hh'
        (show D'.genus + 1 - 1 = D.genus + 1 by omega)), ?_, ?_, ?_, fun q hq => ?_,
    fun x x' hx => carries_neckCrossing (g := h) hd hε hold
      (congrArg h (hcross ▸ hFn _ (hcross.symm ▸ hsrc (Or.inl ⟨1, rfl⟩)))) fun q hq =>
        hmem q (hx q hq)⟩
  · rw [hl]
    refine hopt _ _ _ fun o => (range_comp _ _).trans ?_
    exact image_range_modelCircles (D := pointed D hd) (F := F.trans h)
      image_torusShift_newLower (fun k q hq => hold q (mem_oldPart_source
        (Or.inl (mem_iUnion.2 ⟨k, hq⟩)))) (fun y hy => congrArg h (hFn y (hsrc (Or.inl
          (image_torusShift_newLower ▸ mem_image_of_mem _ hy))))) o
  · rw [hu]
    refine hopt _ _ _ fun o => (range_comp _ _).trans ?_
    exact image_range_modelCircles (D := pointed D hd) (F := F.trans h)
      image_torusShift_newUpper (fun k q hq => hold q (mem_oldPart_source
        (Or.inr (mem_iUnion.2 ⟨k, hq⟩)))) (fun y hy => congrArg h (hFn y (hsrc (Or.inr
          (image_torusShift_newUpper ▸ mem_image_of_mem _ hy))))) o
  · rw [hb, ← hold _ (hmem _ fun hq => disjoint_left.1 hdisj hq (Or.inr rfl))]
    exact (congrArg _ (range_const (ι := Fin 1)
      (c := oldMap (neckCoordinates hzm hz hε) D.basepoint))).trans image_singleton
  · exact (congrArg D'.inclusion (hold q (hmem q hq))).trans (hout q hq)

end FurtherProofs.ContactClass

end

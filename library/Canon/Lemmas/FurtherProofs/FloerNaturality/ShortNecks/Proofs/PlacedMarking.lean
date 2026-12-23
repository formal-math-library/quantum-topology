/-
Stabilised diagrams read on the surface of the model of a short neck.
-/
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.KeepsClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.VertexReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialPositive

/-!
# Placed connected sums over the surface of the model

The diagram of a placed connected sum is read on the surface of the model of a short neck, when the
connected sum is a marked surface of the model.  Its generators are the tuples with the crossing of
the torus added.

## Main results

* `FurtherProofs.FloerNaturality.exists_isDiagramMarking_of_isPlacedBy`: the diffeomorphism.
* `FurtherProofs.FloerNaturality.carries_modelGenerator_of_appendsCrossing`: the generators.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FloerTheory.NaturalityStabilisation FloerAnalysis.SymFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Composites preserve the orientation. -/
theorem isOrientationPreservingOn_trans {P Q R : Type*} [TopologicalSpace P] [ChartedSpace ℂ P]
    [TopologicalSpace Q] [ChartedSpace ℂ Q] [TopologicalSpace R] [ChartedSpace ℂ R]
    {φ : P ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q} {ψ : Q ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R}
    (hφ : IsOrientationPreservingOn φ univ) (hψ : IsOrientationPreservingOn ψ univ) :
    IsOrientationPreservingOn (φ.trans ψ) univ := fun x _ => by
  have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ.trans ψ) x =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (φ x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x) :=
    mfderiv_comp x (ψ.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) x)
  rw [hcomp]
  exact lt_of_lt_of_eq (mul_pos (hψ (φ x) trivial) (hφ x trivial))
    (LinearMap.det_comp (M := ℂ) (A := ℝ) _ _).symm

variable {X : BasedThreeManifold} {n n' : AnalyticDiagram X.orientation}
  {hd : 0 < n.genus + 1 - 1} {s : X.SpinClass} {J : n.StructurePath} {K : StabilisationDatum n J}
  {ε : Ioo (0 : ℝ) (1 / 4)} {J' : n'.StructurePath} {h : K.ConnectedSum ε ≃ₜ n'.Surface}
  (hp : K.IsPlacedBy ε n' J' h) {N : NeckPlace (AnalyticBridge.pointed n hd)} {l : ℝ}
  {c : BoundaryCoordinates n.Surface 1} (hc : IsShrunkCoordinate c N.coord l)
  {φ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ K.ConnectedSum ε}
  (ho : IsOrientationPreservingOn φ univ)
  (hold : ∀ x ∉ (N.coord.coord 0).source, φ (oldMap c x) = K.oldPart ε x)
  (hlower : (φ ∘ newMap c) '' range torusLower = K.newPart ε '' range K.lowerCircle)
  (hupper : (φ ∘ newMap c) '' range torusUpper = K.newPart ε '' range K.upperCircle)

include hp hc ho hold hlower hupper in
/-- **The diagram of a placed connected sum** is read on the surface of the model. -/
theorem exists_isDiagramMarking_of_isPlacedBy :
    ∃ κ : (N.model hc).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.Surface, (∀ y, κ y = h (φ y)) ∧
      IsDiagramMarking (N.model hc) n' κ := by
  obtain ⟨hh, hh', -, hl, hu, hw, -⟩ := hp
  let e : K.ConnectedSum ε ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ n'.Surface :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩
  let e' : K.ConnectedSum ε ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.Surface :=
    ⟨h.toEquiv, BP.contMDiff_biholomorphism e, BP.contMDiff_biholomorphism e.symm⟩
  have key : ∀ {γ : Fin (n.genus + 1 - 1) → Circle → n.Surface} {δ : Circle → AngleTorus}
      {A : Set (K.ConnectedSum ε)}, (∀ k, ∀ q ∈ range (γ k), q ∉ (N.coord.coord 0).source) →
      (φ ∘ newMap c) '' range δ = A →
      (range fun i => range ((h ∘ φ) ∘ modelCircles (AnalyticBridge.pointed n hd) c γ δ i)) =
        insert (h '' A) (range fun i => h ∘ K.oldPart ε '' range (γ i)) := by
    intro γ δ A hγ hδ
    have h1 : ∀ i, range ((h ∘ φ) ∘ modelCircles (AnalyticBridge.pointed n hd) c γ δ i) =
        (finSuccEquivLast i).elim (h '' A) fun k => h ∘ K.oldPart ε '' range (γ k) :=
      range_comp_modelCircles (D := AnalyticBridge.pointed n hd)
        (fun k q hq => congrArg h (hold q (hγ k q hq))) (by rw [← hδ, ← image_comp]; rfl)
    rw [funext h1]
    ext B
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only
      rcases finSuccEquivLast i with _ | k
      exacts [Or.inl rfl, Or.inr ⟨k, rfl⟩]
    · rintro (rfl | ⟨k, rfl⟩)
      exacts [⟨finSuccEquivLast.symm none, by simp⟩, ⟨finSuccEquivLast.symm (some k), by simp⟩]
  refine ⟨φ.trans e', fun _ => rfl, isOrientationPreservingOn_trans ho
    (BP.isOrientationPreservingOn_biholomorphism e), fun m => ?_, ?_, ?_⟩
  · exact (congrArg h (hold _ fun hk => disjoint_left.1 N.disjoint hk (Or.inr ⟨m, rfl⟩))).trans
      hw.symm
  · refine (key (fun k q hq hk => disjoint_left.1 N.disjoint hk
      (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hq⟩)))) hlower).trans ?_
    rw [hl, image_comp]
  · refine (key (fun k q hq hk => disjoint_left.1 N.disjoint hk
      (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hq⟩)))) hupper).trans ?_
    rw [hu, image_comp]

include hold hlower hupper in
/-- **The tuples `x × {c}`** of a placed connected sum are those of the model. -/
theorem carries_modelGenerator_of_appendsCrossing {x : (AnalyticBridge.pointed n hd).Generator}
    {R : Type*} [TopologicalSpace R] {g : K.ConnectedSum ε → R} {m : ℕ}
    {x' : SymmetricProductSpace R m} (hx : K.AppendsCrossing ε g x.1 x') :
    Carries (g ∘ φ)
      (modelGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) x).1 x' := by
  obtain ⟨p, σ, hpx, rfl⟩ := hx
  have hcross := apply_newMap_crossing hlower hupper
  have hps : ∀ k, φ (oldMap c (p k)) = K.oldPart ε (p k) := fun k => hold _ fun hk => by
    obtain ⟨t, ht, he⟩ := x.2.1
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1
      (he.symm ▸ hpx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩ :
        p k ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk t))
    exact disjoint_left.1 N.disjoint hk (Or.inl (Or.inl (mem_iUnion.2 ⟨j, hj ▸ ht j⟩)))
  let P : Fin (n.genus + 1 - 1 + 1) → ModelSurface c :=
    Fin.cons (newMap c (AngleTorus.mk 1 1)) (oldMap c ∘ p)
  refine ⟨P, σ.trans (finSuccEquiv _).symm,
    (FloerAnalysis.Stab.gluePoint_mk (e := oldMap c) p (newMap c (AngleTorus.mk 1 1))).symm.trans
      (congrArg (fun q => FloerAnalysis.Stab.gluePoint (oldMap c) (q, _)) hpx),
    congrArg SymmetricProductSpace.mk (funext fun i => ?_)⟩
  show g (φ (P ((finSuccEquiv _).symm (σ i)))) = g ((σ i).elim _ _)
  rcases σ i with _ | k
  · exact congrArg g hcross
  · exact congrArg g (hps k)

variable {S : Set (AnalyticBridge.pointed n hd).Generator}
  (hS : ∀ x, x ∈ S ↔ ∃ y : n.spinGenerators s, y.1.1 = x.1)

/-- The diagram is read on its own surface. -/
theorem isDiagramMarking_refl : IsDiagramMarking (AnalyticBridge.pointed n hd) n
    (Diffeomorph.refl 𝓘(ℝ, ℂ) n.Surface ∞) where
  orientation := MOV.isOrientationPreservingOn_refl (AnalyticBridge.pointed n hd)
  basepoint _ := rfl
  lower := rfl
  upper := rfl

include hS in
/-- The diagram reads its own generators. -/
theorem readsGenerators_refl : ReadsGenerators (Q := AnalyticBridge.pointed n hd) n s id S :=
  fun x => (hS x).trans (exists_congr fun y => by rw [carries_id_iff])

include hp hold hlower hupper hS in
/-- The generators of the placed connected sum are read as those of the model. -/
theorem readsGenerators_of_isPlacedBy
    {κ : (N.model hc).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.Surface} (hκ : ∀ y, κ y = h (φ y))
    (H : IsDiagramMarking (N.model hc) n' κ) : ReadsGenerators n' s κ (N.generators hc S) := by
  obtain ⟨e, he⟩ := exists_generatorEquiv hp
  obtain ⟨e', he'⟩ := H.exists_generatorEquiv
  have hmem : ∀ x, x ∈ n.spinGenerators s ↔ e x ∈ n'.spinGenerators s := fun x =>
    CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he x _).2 rfl)
  have hcar : ∀ x : n.Generator, Carries κ (modelGenerator (D := AnalyticBridge.pointed n hd)
      hc.target (disjoint_source_of_shrunk hc N.disjoint) x).1 (e x).1 := fun x =>
    (show ⇑κ = h ∘ φ from funext hκ) ▸ carries_modelGenerator_of_appendsCrossing (hd := hd) hc hold
      hlower hupper ((he x _).2 rfl)
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x', hx'⟩ := (hS x).1 hx
    obtain rfl : x'.1 = x := Subtype.ext hx'
    exact ⟨⟨e x', (hmem _).1 x'.2⟩, hcar x'.1⟩
  · rintro ⟨y', hy'⟩
    obtain ⟨x, hx⟩ := e.surjective y'.1
    exact ⟨x, (hS x).2 ⟨⟨x, (hmem x).2 (hx ▸ y'.2)⟩, rfl⟩,
      ((he' _ _).1 (hx ▸ hcar x)).trans ((he' _ _).1 hy').symm⟩

end FurtherProofs.FloerNaturality

end

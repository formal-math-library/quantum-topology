/-
Diffeomorphisms isotopic to the identity carry systems of orientations with their signed counts.
-/
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.PlacedTransport
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedMoves

/-!
# Images of diagrams over the integers

A diffeomorphism isotopic to the identity changes every map to the circle by a square.  So it
carries the systems of orientations of a diagram to those of the image with their differences, and
the signed counts of a path to those of its transport.

## Main results

* `FurtherProofs.ContactClass.HaveSameSigns.exists_orientations`: systems of two diagrams that
  have the same signs.
* `FurtherProofs.ContactClass.haveSameSigns_of_isTransport`: images have the same signs.
-/

open scoped Manifold ContDiff Polynomial
open Set Function FloerAnalysis HeegaardFloer
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.Degeneration (Cls)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.ContactClass

/-- The end of a homotopy of the identity changes every map to the circle by a square. -/
theorem exists_mul_square {M : Type*} [TopologicalSpace M] {Φ : ℝ × M → M} (hΦ : Continuous Φ)
    (h0 : ∀ x, Φ (0, x) = x) (θ : C(M, Circle)) :
    ∃ u : C(M, Circle), ∀ y, θ (Φ (1, y)) = θ y * (u y * u y) := by
  let K : C(unitInterval × M, Circle) := ⟨fun p => θ (Φ (p.1, p.2)) / θ p.2, by fun_prop⟩
  have hK : ∀ x, K (0, x) = Circle.exp 0 := fun x => by simp [K, h0]
  let L := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const M 0) hK
  have hL : ∀ p, Circle.exp (L p) = K p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K _ hK)
  refine ⟨⟨fun y => Circle.exp (L (1, y) / 2), by fun_prop⟩, fun y => ?_⟩
  show _ = θ y * (Circle.exp (L (1, y) / 2) * Circle.exp (L (1, y) / 2))
  rw [← Circle.exp_add, add_halves, hL]
  exact (mul_div_cancel (θ y) (θ (Φ (1, y)))).symm

section Systems

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D D' : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
  {hd' : 0 < D'.genus + 1 - 1}

omit [CompactSpace Y] in
/-- The coefficients of the differential are the counts of a tamed system with the same signs. -/
theorem orientedCount_eq_pointedCount {S : Set D.Generator} (or : D.Orientations)
    (õ : TamedOrientations (pointed D hd))
    (h : ∀ ⦃x y : D.Generator⦄ (φ : Cls D.lower D.upper x y) J r b, (data D hd).IsPath J →
      r.IsOver φ → b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
        õ.sign φ J r b = CoherentOrientation.sign or φ J r b)
    {J : D.StructurePath} (hJ : (data D hd).IsPath J) (x y : S) (m : Fin 1) (n : ℤ) :
    orientedCount or J x y n = pointedCount õ m J x.1 y.1 n := by
  classical
  unfold orientedCount pointedCount AnalyticDiagram.integralHomology.count
  split_ifs with hn
  · rfl
  refine finsum_congr fun φ => if_congr Iff.rfl (finsum_mem_congr rfl fun O _ => ?_) rfl
  exact (FarFloer.Signs.diskSign_eq_of_sign_eq (o := õ) (o' := or)
    (FarFloer.Signs.isTamedPath_of_isPath (A := data D hd) hJ) hJ
    (fun r b hr hb => (h _ _ r b hJ hr hb).symm) _)

omit [CompactSpace Y] in
/-- **Diagrams that have the same signs** have systems of orientations that correspond, with their
differences and coefficients. -/
theorem HaveSameSigns.exists_orientations {S : Set D.Generator} {S' : Set D'.Generator}
    {J : D.StructurePath} {J' : D'.StructurePath} {G : Type*} {a : G → S} {b : G → S'}
    (H : HaveSameSigns (placedSet D hd S) (placedSet D' hd' S') J J' (fun g => (a g).1)
      fun g => (b g).1)
    (hJ : (data D hd).IsPath J) (hJ' : (data D' hd').IsPath J') :
    ∃ μ : D.Orientations → D'.Orientations,
      (∀ or or' δ, AnalyticDiagram.HasOrientationDifference or or' S δ →
        AnalyticDiagram.HasOrientationDifference (μ or) (μ or') S' δ) ∧
      ∀ or g g' n, orientedCount (μ or) J' (b g) (b g') n = orientedCount or J (a g) (a g') n := by
  obtain ⟨ν, hν, hc⟩ := H
  choose ext hext using fun or : D.Orientations => exists_tamedExtension (A := data D hd) or
  have hT : {J | (data D' hd').IsPath J} ⊆
      {J | IsTamedPath (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) J} :=
    fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := data D' hd') hJ
  refine ⟨fun or => FarFloer.Signs.restrictPaths (ν (ext or)) hT, fun or or' δ hδ =>
    hasOrientationDifference_restrictPaths hT (hν _ _ δ
      (hasTamedDifference_of_hasOrientationDifference (hext or) (hext or') hδ)),
    fun or g g' n => ?_⟩
  rw [orientedCount_eq_pointedCount or (ext or) (hext or) hJ _ _ 0 n,
    orientedCount_eq_pointedCount (FarFloer.Signs.restrictPaths (ν (ext or)) hT) (ν (ext or))
      (fun _ _ _ _ _ _ _ _ _ => rfl) hJ' _ _ 0 n]
  exact hc (ext or) g g' 0 0 n

end Systems

variable {X : BasedThreeManifold} {s : X.SpinClass} {D D' : AnalyticDiagram X.orientation}
  {hd : 0 < D.genus + 1 - 1} {hd' : 0 < D'.genus + 1 - 1} {d : BasedDiffeomorphism X X}
  {h : D.Surface ≃ₜ D'.Surface}

/-- A diffeomorphism isotopic to the identity moves a diagram to its image. -/
theorem isMovedBy_of_isImageDiagram (hid : d.IsIsotopicToId) (hs : d.PushesForward s s)
    (hI : IsImageDiagram d.toDiffeomorph D D' h) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) :
    IsMovedBy (P := placedSet D hd (D.spinGenerators s))
      (Q := placedSet D' hd' (D'.spinGenerators s)) d.toDiffeomorph.toHomeomorph h := by
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators hs hI hh
  obtain ⟨i, hi, Ψ, hΨ, h0, h1⟩ := hid
  have hemb := D.isDiagram.complexStructure.isEmbedding
  have hinj := D'.isDiagram.complexStructure.isEmbedding.injective
  have hcirc : ∀ {n n' : ℕ} {c : Fin n → Circle → D.Surface} {c' : Fin n' → Circle → D'.Surface},
      (range fun i => d.toDiffeomorph '' range (D.inclusion ∘ c i)) =
        (range fun i => range (D'.inclusion ∘ c' i)) →
      range (fun i => range (h ∘ c i)) = range (range ∘ c') := fun {n n' c c'} hc => by
    refine image_injective.2 (image_injective.2 hinj) ?_
    rw [← range_comp, ← range_comp]
    refine (congrArg range (funext fun i => ?_)).trans
      (hc.trans (congrArg range (funext fun i => range_comp _ _)))
    show D'.inclusion '' range (h ∘ c i) = _
    rw [← range_comp, ← range_comp, ← comp_assoc, hI.2.2.2.1, comp_assoc]
  refine ⟨fun θ => ?_, hI.2.1.symm, hI.2.2.1.symm, hI.2.2.2.1, hemb, hh, hh', hcirc hI.2.2.2.2.1,
    hcirc hI.2.2.2.2.2.1, fun _ _ => hI.2.2.2.2.2.2.symm, fun x x' hx => ⟨fun hxs => ?_,
    fun hxs => ?_⟩⟩
  · obtain ⟨u, hu⟩ := exists_mul_square hΨ.continuous (fun x => (h0 x).trans (hi x)) θ
    exact ⟨u, fun y => (congrArg θ (h1 y)).symm.trans (hu y)⟩
  · exact Subtype.ext (Carries.unique hx (he ⟨x, hxs⟩)) ▸ (e ⟨x, hxs⟩).2
  · have hy := he (e.symm ⟨x', hxs⟩)
    rw [e.apply_symm_apply] at hy
    exact Subtype.ext (Carries.unique hx.symm hy.symm) ▸ (e.symm ⟨x', hxs⟩).2

/-- **Images have the same signs.**  A diffeomorphism isotopic to the identity carries the systems
of orientations forwards and backwards, with the signed counts of a path and its transport. -/
theorem haveSameSigns_of_isTransport {J : D.StructurePath} {J' : D'.StructurePath}
    (hid : d.IsIsotopicToId) (hs : d.PushesForward s s)
    (ht : IsTransport d.toDiffeomorph D J D' J' h) (hJ : (data D hd).IsPath J)
    (hJ' : (data D' hd').IsPath J') {G : Type*} {a : G → D.Generator} {b : G → D'.Generator}
    (hab : ∀ g, Carries h (a g).1 (b g).1) :
    HaveSameSigns (placedSet D hd (D.spinGenerators s)) (placedSet D' hd' (D'.spinGenerators s))
        J J' a b ∧
      HaveSameSigns (placedSet D' hd' (D'.spinGenerators s))
        (placedSet D hd (D.spinGenerators s)) J' J b a := by
  have H := isMovedBy_of_isImageDiagram (hd := hd) (hd' := hd') hid hs ht.1 ht.2.1 ht.2.2.1
  have h1 := FarFloer.Signs.isTamedPath_of_isPath (A := data D hd) hJ
  have h2 := FarFloer.Signs.isTamedPath_of_isPath (A := data D' hd') hJ'
  refine ⟨H.symm.haveSameSigns rfl rfl h2 h1 (ht.2.2.2.symm ?_) fun g => (hab g).symm,
    H.haveSameSigns rfl rfl h1 h2 ht.2.2.2 hab⟩
  exact exists_diffeomorph_carries_of_mdifferentiable ht.2.1 ht.2.2.1 (by rw [ht.1.1])

end FurtherProofs.ContactClass

end

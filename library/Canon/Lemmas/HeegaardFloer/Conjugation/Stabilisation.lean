/-
Stabilisation moves under conjugation.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.CanonicalVertex
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Conjugation.GeneralPosition
import Canon.Lemmas.HeegaardFloer.Conjugation.Tautological

/-!
# Conjugation carries stabilisations to stabilisations

If a diagram with a path is a stretched stabilisation by a datum, every conjugate of it is the
stretched stabilisation, with the same neck parameter and the same ball, by the conjugate datum.
As the common point of the new circles is the same, the map `x ↦ x × {c}` commutes with `η`.

## Main results

* `FloerAnalysis.StabilisationDatum.IsPlacedBy.conjugate`: conjugate placed connected sums.
* `FloerAnalysis.exists_homotopic_appendsCrossing`: `x ↦ x × {c}` is equivariant.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.IsConjugateDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}

/-- As sets of unparametrised circles, those of each family of a conjugate are the images of those
of the other family. -/
theorem range_lower_upper (hh : IsConjugateDiagram D D' h) :
    range (range ∘ D'.lower) = image h '' range (range ∘ D.upper) ∧
      range (range ∘ D'.upper) = image h '' range (range ∘ D.lower) := by
  have key : ∀ {m m' : ℕ} (c : Fin m → Circle → D.Surface) (c' : Fin m' → Circle → D'.Surface),
      (range fun i => range (D'.inclusion ∘ c' i)) = (range fun i => range (D.inclusion ∘ c i)) →
        range (range ∘ c') = image h '' range (range ∘ c) := fun c c' e => by
    refine image_injective.2
      (image_injective.2 D'.isDiagram.complexStructure.isEmbedding.injective) ?_
    rw [← range_comp, ← image_comp, ← range_comp]
    refine Eq.trans ?_ (e.trans ?_)
    · exact congrArg range (funext fun i => (range_comp _ _).symm)
    · refine congrArg range (funext fun i => ?_)
      simp only [Function.comp_apply, ← range_comp]
      rw [← Function.comp_assoc, hh.2.2.2.1]
  exact ⟨key _ _ hh.2.2.2.2.2.1, key _ _ hh.2.2.2.2.2.2.1⟩

end HeegaardFloer.IsConjugateDiagram

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.Conjugation

variable {X : BasedThreeManifold} {D E E₁ : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {JE : E.StructurePath} {J₁ : E₁.StructurePath} {K : StabilisationDatum D J}
  {ε : Set.Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ E.Surface}
  {b : E.Surface ≃ₜ E₁.Surface}

namespace StabilisationDatum

/-- **Conjugates of a placed connected sum** are placed connected sums of the conjugate datum. -/
theorem IsPlacedBy.conjugate (hK : K.IsPlacedBy ε E JE h) (hg : E.genus = D.genus + 1)
    (hb : IsConjugateDiagram E E₁ b)
    (hJ : IntertwinesPaths b JE fun r x => -J₁ (1 - r) x) :
    K.conjugate.IsPlacedBy ε E₁ J₁ (conjugateSurfaceMap h (toConj (K.ConnectedSum ε)) b) := by
  obtain ⟨hh, hh', hp, hl, hu, hz, c, hc, hball, hsurf, hout, hin, hlb, hub⟩ := hK
  obtain ⟨el, eu⟩ := hb.range_lower_upper
  have hincl : ∀ q, E₁.inclusion (b q) = E.inclusion q := congrFun hb.2.2.2.1
  have hdisc : K.conjugate.chart.symm '' Metric.closedBall 0 1 =
      toConj D.Surface '' (K.chart.symm '' Metric.closedBall 0 1) :=
    antiChart_symm_image_closedBall (toConj D.Surface).symm K.chart 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, c, hc, hball, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hb.2.2.2.2.1.comp_mdifferentiable hh).mdifferentiable_comp
      (isAntiBiholomorphic_toConj (S := K.ConnectedSum ε)).symm.apply
  · exact ((isAntiBiholomorphic_toConj (S := K.ConnectedSum ε)).apply.comp_mdifferentiable
      hh').mdifferentiable_comp hb.isAntiBiholomorphic.symm.apply
  · have hanti := isAntiBiholomorphic_toConj (S := K.ConnectedSum ε)
    have h₀ := intertwinesPaths_conjPath hanti.symm (conjPath hanti (K.path ε))
    rw [conjPath_symm_conjPath] at h₀
    obtain ⟨A, hA⟩ := exists_diffeomorph_carries hanti.symm
      (rfl : D.genus + 1 = D.genus + 1)
    obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable (n := D.genus + 1)
      (n' := E.genus + 1 - 1) hh hh' (by omega)
    obtain ⟨B, hB⟩ := exists_diffeomorph_carries hb.isAntiBiholomorphic
      (show E₁.genus + 1 - 1 = E.genus + 1 - 1 by rw [hb.1])
    have h₁ := h₀.comp hp.reverse ⟨A, hA⟩ ⟨F, hF⟩
    have h₂ := h₁.comp hJ.reverse ⟨A.trans F, fun x => (hA x).comp (hF _)⟩ ⟨B, hB⟩
    simp only [neg_neg, sub_sub_cancel] at h₂
    exact h₂
  · rw [el, hu, image_insert_eq]
    refine congrArg₂ insert ?_ ?_
    · rw [← range_comp, ← range_comp, ← range_comp]
      rfl
    · refine (range_comp _ _).symm.trans (congrArg range (funext fun i => ?_))
      simp only [Function.comp_apply, ← range_comp]
      rfl
  · rw [eu, hl, image_insert_eq]
    refine congrArg₂ insert ?_ ?_
    · rw [← range_comp, ← range_comp, ← range_comp]
      rfl
    · refine (range_comp _ _).symm.trans (congrArg range (funext fun i => ?_))
      simp only [Function.comp_apply, ← range_comp]
      rfl
  · exact hb.2.2.2.2.2.2.2.symm.trans (congrArg b hz)
  · rw [hdisc, ← image_comp]
    refine Eq.trans ?_ hsurf
    exact congrArg (c.symm '' Metric.closedBall 0 1 ∩ ·)
      ((toConj D.Surface).symm.surjective.range_comp D.inclusion)
  · intro x hx
    rw [hdisc] at hx
    exact (hincl _).trans (hout ((toConj D.Surface).symm x) fun h' => hx ⟨_, h', rfl⟩)
  · intro q hq
    show E₁.inclusion (b (h ((toConj (K.ConnectedSum ε)).symm q))) ∈ _
    rw [hincl]
    refine hin _ fun ⟨x, hx, hxq⟩ => hq ⟨toConj D.Surface x, ?_, ?_⟩
    · rw [hdisc]
      exact fun h' => hx ((toConj D.Surface).injective.mem_set_image.1 h')
    · exact (congrArg (toConj (K.ConnectedSum ε)) hxq).trans
        ((toConj (K.ConnectedSum ε)).apply_symm_apply q)
  · rw [hb.2.1]
    exact hub
  · rw [hb.2.2.1]
    exact hlb

/-- The conjugate datum appends the crossing to the image of a tuple exactly when the datum
appends it to the tuple. -/
theorem appendsCrossing_conjugate_iff {d d₁ : ℕ} {T T₁ : Type*} [TopologicalSpace T]
    [TopologicalSpace T₁] {h : K.ConnectedSum ε ≃ₜ T} {b : T ≃ₜ T₁} {x : D.SymProduct}
    {y : SymmetricProductSpace T d} {x' : (conjugateDiagram D).SymProduct}
    {y' : SymmetricProductSpace T₁ d₁} (hx : Carries (conjugateHomeomorph D) x x')
    (hy : Carries b y y') :
    K.conjugate.AppendsCrossing ε (conjugateSurfaceMap h (toConj (K.ConnectedSum ε)) b) x' y' ↔
      K.AppendsCrossing ε h x y := by
  obtain rfl := (carries_iff_eq (conjugateHomeomorph D) x x').1 hx
  have hj : ∀ {k : ℕ} (σ : Fin k ≃ Option (Fin (D.genus + 1 - 1)))
      (p : Fin (D.genus + 1 - 1) → D.Surface),
      (conjugateSurfaceMap h (toConj (K.ConnectedSum ε)) b) ∘
        joinTuple (K.conjugate.oldPart ε) (K.conjugate.newPart ε) σ
          (conjugateHomeomorph D ∘ p, K.conjugate.crossing) =
      b ∘ h ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing) := fun σ p => by
    funext i
    show b (h ((toConj (K.ConnectedSum ε)).symm ((σ i).elim _ _))) = b (h ((σ i).elim _ _))
    cases σ i <;> rfl
  obtain ⟨-, e, -, -⟩ := id hy
  constructor
  · rintro ⟨p', σ, hp', hy'⟩
    obtain ⟨p, rfl⟩ : ∃ p : Fin (D.genus + 1 - 1) → D.Surface,
        conjugateHomeomorph D ∘ p = p' := ⟨(conjugateHomeomorph D).symm ∘ p', rfl⟩
    refine ⟨p, e.symm.trans σ, (symHomeomorph (conjugateHomeomorph D) _).injective
      ((symHomeomorph_mk _ p).trans hp'), Carries.unique ?_ hy.symm⟩
    replace hy' := (congrArg SymmetricProductSpace.mk (hj σ p)).symm.trans hy'
    refine ⟨b ∘ h ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing), e.symm, hy',
      congrArg SymmetricProductSpace.mk (funext fun i => ?_)⟩
    exact b.symm_apply_apply _
  · rintro ⟨p, σ, hp, hy'⟩
    refine ⟨conjugateHomeomorph D ∘ p, e.trans σ, ?_, Carries.unique ?_ hy⟩
    · rw [← hp]
      exact (symHomeomorph_mk _ p).symm
    · exact ⟨h ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing), e, hy',
        (congrArg SymmetricProductSpace.mk (hj (e.trans σ) p)).symm⟩

end StabilisationDatum

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **Conjugation carries `x ↦ x × {c}` to `x ↦ x × {c}`**: if the connected sum of a datum is
placed as the surface of `m`, that of the conjugate datum is placed as the surface of any conjugate
of `m`, and a map homotopic to `x ↦ x × {c}` corresponds under `η` to one homotopic to the same
map of the conjugates. -/
theorem exists_homotopic_appendsCrossing (hs : SmoothEulerStructure.conj s = s)
    {n m m' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path}
    {ε : Set.Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ m.diagram.Surface}
    (hh : K.IsPlacedBy ε m.diagram m.path h) (hg : m.diagram.genus = n.diagram.genus + 1)
    {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hφ : n.AreHomotopic m φ (levelMap (pointCoefficient
      fun (x : n.diagram.spinGenerators s) (y : m.diagram.spinGenerators s) =>
        K.AppendsCrossing ε h x.1.1 y.1.1) f.levels))
    (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s)
    (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
      GenericPaths (conjugateDiagram n.diagram))
    {b : m.diagram.Surface ≃ₜ m'.diagram.Surface} (hb : m.IsConjugate m' b) :
    ∃ (h' : K.conjugate.ConnectedSum ε ≃ₜ m'.diagram.Surface)
      (ψ : (n.conjugate hadm hP).Chains →ₗ[ZMod 2] m'.Chains),
      K.conjugate.IsPlacedBy ε m'.diagram m'.path h' ∧
      (n.conjugate hadm hP).AreHomotopic m' ψ (levelMap (pointCoefficient
        fun (x' : (n.conjugate hadm hP).diagram.spinGenerators s)
          (y' : m'.diagram.spinGenerators s) =>
            K.conjugate.AppendsCrossing ε h' x'.1.1 y'.1.1) f.levels) ∧
      n.AreHomotopic m'
        (ψ ∘ₗ n.conjugationIso (n.conjugate hadm hP) (conjugateHomeomorph n.diagram))
        (m.conjugationIso m' b ∘ₗ φ) := by
  have hh' := hh.conjugate hg hb.1 hb.2
  have key := (n.isConjugate_conjugate hadm hP).homotopic_levelMap
    (c' := pointCoefficient fun (x' : (n.conjugate hadm hP).diagram.spinGenerators s)
      (y' : m'.diagram.spinGenerators s) =>
        K.conjugate.AppendsCrossing ε
          (conjugateSurfaceMap h (toConj (K.ConnectedSum ε)) b) x'.1.1 y'.1.1)
    hb hs hs hs hs
    (fun x y x' y' hx hy i => by
      classical
      exact if_congr (and_congr_right' (StabilisationDatum.appendsCrossing_conjugate_iff hx hy))
        rfl rfl) hφ
  exact ⟨_, _, hh', key.1, key.2⟩

end FloerAnalysis

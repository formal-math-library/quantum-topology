import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Transport
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Gap
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Spread

/-!
# The gap of stabilisations is zero

Suppose that a degree has one gap at each generator with torsion, that interchanging the two
systems changes the sign of the gap, and that torsion and gap are kept when the upper system moves
to a dual one that has non-singular intersection numbers with the lower one.  Any diagram moves so
to a pair with non-singular intersection numbers, and such a pair is joined by dual moves of
either system to the interchanged pair.  So the gap is its own negative.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.hasStabilisationGap_zero`: the gap is zero.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.FlavourLevels
  FloerAnalysis.Isotopy

open FurtherProofs.DInvariant.FloerTheory.GradingAgreement (IsAdmissiblePair)
open FloerTheory.GradingAgreement (IsDualPair)

open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- A diagram whose matrix of intersection numbers is non-singular has a generator. -/
theorem nonempty_generator_of_det_ne_zero (D : PointedDiagram)
    (h : (intersectionMatrix D.lower D.upper).det ≠ 0) : Nonempty D.Generator := by
  classical
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hmeet : ∀ i, ∃ p, p ∈ range (D.lower (σ i)) ∧ p ∈ range (D.upper i) := fun i => by
    by_contra hno
    simp only [not_exists, not_and] at hno
    exact hσ (by
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (GradingAgreement.algebraicIntersection_of_disjoint (disjoint_left.2 hno)), smul_zero])
  choose p hl hu using hmeet
  refine ⟨⟨SymmetricProductSpace.mk p, ?_, ⟨p, hu, rfl⟩⟩⟩
  rw [← torus_comp_perm (range ∘ D.lower) σ]
  exact ⟨p, hl, rfl⟩

variable {δ : PointedDegree} {D : PointedDiagram} {a c : Fin D.d → Circle → D.Surface}

/-- **Renumbering the upper circles keeps torsion and the gap.** -/
theorem isTorsionAt_and_gap_of_renumber
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hk : D.k = 1) {ha : IsDiagramFamily D a} {hc : IsDiagramFamily D c}
    {hx : CurveFamily.Crosses a c} (σ : Equiv.Perm (Fin D.d))
    {hc' : IsDiagramFamily D fun i => c (σ i)} {hx' : CurveFamily.Crosses a fun i => c (σ i)}
    (y : (withCircles ha hc hx).Generator) (y' : (withCircles ha hc' hx').Generator)
    (hy : y.1 = y'.1) {g : ℚ} (ht : IsTorsionAt (withCircles ha hc' hx') y')
    (hg : HasStabilisationGap δ (withCircles ha hc' hx') y' g) :
    IsTorsionAt (withCircles ha hc hx) y ∧ HasStabilisationGap δ (withCircles ha hc hx) y g := by
  have hid : (withCircles ha hc hx).IsPointedDiffeomorphism (withCircles ha hc' hx')
      (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) :=
    ⟨FloerAnalysis.MOV.isOrientationPreservingOn_refl D, rfl,
      (σ.surjective.range_comp fun i => range (c i)).symm, image_id _⟩
  obtain ⟨q, -, hq⟩ := y.2.1
  have ht' : IsTorsionAt (withCircles ha hc hx) y :=
    isTorsionAt_of_isPointedDiffeomorphism hid rfl hq.symm (hy.symm.trans hq.symm) ht
  refine ⟨ht', fun E' p f hf hw hp z hz => ?_⟩
  have hδ : δ (withCircles ha hc' hx') y' = δ (withCircles ha hc hx) y :=
    hdiffeo (withCircles ha hc hx) (withCircles ha hc' hx')
      (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hk hid rfl y y' q hq.symm (hy.symm.trans hq.symm) ht'
  rw [← hδ]
  refine hg E' p f ?_ hw ?_ z fun b hb => hz b (hy ▸ hb)
  · obtain ⟨i, j, o, hp', ho, hs, htg, hf₁, hf₂, hor, hl, hu⟩ := hf
    refine ⟨i, j, o, ?_, ho, hs, htg, hf₁, hf₂, hor, hl, ?_⟩
    · show p ∉ (⋃ k, range (a k)) ∪ (⋃ k, range (c (σ k))) ∪ range D.w
      rw [σ.surjective.iUnion_comp fun k => range (c k)]
      exact hp'
    · exact hu.trans (congrArg (insert _) (σ.surjective.range_comp fun k => range (f ∘ c k)).symm)
  · obtain ⟨m, hm⟩ := hp
    refine ⟨m, ?_⟩
    show p ∈ connectedComponentIn (⋃ k, range (a k) ∪ range (c (σ k)))ᶜ (D.w m)
    rw [iUnion_union_distrib, σ.surjective.iUnion_comp fun k => range (c k),
      ← iUnion_union_distrib]
    exact hm

/-- **The gap of stabilisations is zero** at generators with torsion. -/
theorem hasStabilisationGap_zero
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hex : ∀ (E : PointedDiagram) (x : E.Generator), E.k = 1 → IsTorsionAt E x →
      ∃ g, HasStabilisationGap δ E x g)
    (huniq : ∀ (E : PointedDiagram) (x : E.Generator) (g g' : ℚ), E.k = 1 →
      HasStabilisationGap δ E x g → HasStabilisationGap δ E x g' → g = g')
    (hdual : ∀ (E : PointedDiagram) (x : (Duality.dual E).Generator) (g : ℚ), E.k = 1 →
      IsTorsionAt E (Duality.dualGenerator E x) →
      HasStabilisationGap δ E (Duality.dualGenerator E x) g →
      HasStabilisationGap δ (Duality.dual E) x (-g))
    (hstep : ∀ (E : PointedDiagram) {c : Fin E.d → Circle → E.Surface} (hc : IsDiagramFamily E c)
      (hx : CurveFamily.Crosses E.lower c) (m : Fin E.k) (x : E.Generator)
      (y : (withCircles (isDiagramFamily_lower E) hc hx).Generator),
      E.k = 1 → IsTorsionAt E x → IsPointedTriple E.lower E.upper c (E.w m) →
      IsDualPair E.upper c → (intersectionMatrix E.lower c).det ≠ 0 →
      IsTorsionAt (withCircles (isDiagramFamily_lower E) hc hx) y ∧
        ∀ g, HasStabilisationGap δ E x g →
          HasStabilisationGap δ (withCircles (isDiagramFamily_lower E) hc hx) y g) :
    ∀ (E : PointedDiagram) (x : E.Generator), E.k = 1 → IsTorsionAt E x →
      HasStabilisationGap δ E x 0 := by
  intro E x hk ht
  have hgenus : E.genus = E.d := by have := E.d_add_one; omega
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 := hgenus ▸ E.isOfType
  have : CompactSpace E.Surface := hS.compactSpace
  let m : Fin E.k := ⟨0, by omega⟩
  have hfam : ∀ {b : Fin E.d → Circle → E.Surface}, IsAttachingFamily b (E.w m) →
      IsDiagramFamily E b := fun hb => isDiagramFamily_of_isAttachingFamily hk hb
  have hatt := fun {b : Fin E.d → Circle → E.Surface} (hb : IsDiagramFamily E b) =>
    isAttachingFamily_of_isDiagramFamily hk hb m
  let V : ℚ → (Fin E.d → Circle → E.Surface) → (Fin E.d → Circle → E.Surface) → Prop :=
    fun g a b => ∀ (ha : IsDiagramFamily E a) (hb : IsDiagramFamily E b)
      (hx : CurveFamily.Crosses a b) (y : (withCircles ha hb hx).Generator),
      IsTorsionAt (withCircles ha hb hx) y ∧ HasStabilisationGap δ (withCircles ha hb hx) y g
  -- a dual move of the second system carries torsion and gap to the moved pair
  have hmove : ∀ {a b c : Fin E.d → Circle → E.Surface} (ha : IsDiagramFamily E a)
      (hb : IsDiagramFamily E b) (hab : CurveFamily.Crosses a b),
      IsAdmissiblePair a c (E.w m) →
      (∃ σ : Equiv.Perm (Fin E.d), IsDualPair b fun i => c (σ i)) →
      Manifold3.circleSet a ∩ Manifold3.circleSet b ∩ Manifold3.circleSet c = ∅ →
      ∀ (y : (withCircles ha hb hab).Generator) (g : ℚ), IsTorsionAt (withCircles ha hb hab) y →
      HasStabilisationGap δ (withCircles ha hb hab) y g → V g a c := by
    rintro a b c ha hb hab hadm ⟨σ, hσ⟩ hT y g hy hg ha₁ hc hac y₁
    have hset : Manifold3.circleSet (fun i => c (σ i)) = Manifold3.circleSet c :=
      σ.surjective.iUnion_comp fun k => range (c k)
    have hc' : IsAttachingFamily (fun i => c (σ i)) (E.w m) :=
      ⟨fun i => hc.isSmoothEmbedding _, fun i j hij => hc.disjoint (σ.injective.ne hij), by
        rw [hset]; exact hadm.upper.2.2.1, by rw [hset]; exact hadm.upper.2.2.2⟩
    have htr : IsTransversePair a fun i => c (σ i) := fun i j => hadm.transverse i (σ j)
    have hx' : CurveFamily.Crosses a fun i => c (σ i) := fun i j => hac i (σ j)
    have hdet : (intersectionMatrix a fun i => c (σ i)).det ≠ 0 := by
      rw [show intersectionMatrix a (fun i => c (σ i)) =
        (intersectionMatrix a c).submatrix id σ from rfl, Matrix.det_permute']
      exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hadm.det_ne_zero
    have htri : IsPointedTriple a b (fun i => c (σ i)) (E.w m) :=
      ⟨hS, hatt ha, hatt hb, hc', (fun i j s t e => crossingSign_ne_zero_iff.2 (hab i j s t e)), htr,
        hσ.transverse, by rw [hset]; exact hT⟩
    let y' : (withCircles ha (hfam hc') hx').Generator :=
      ⟨y₁.1, y₁.2.1, by
        show y₁.1 ∈ torus ((range ∘ c) ∘ σ)
        rw [torus_comp_perm]; exact y₁.2.2⟩
    obtain ⟨hy', hg'⟩ := hstep (withCircles ha hb hab) (c := fun i => c (σ i))
      (isDiagramFamily_of_isAttachingFamily (D := withCircles ha hb hab) (m := m) hk hc') hx' m y
      y' hk hy htri hσ hdet
    exact isTorsionAt_and_gap_of_renumber hdiffeo hk σ y₁ y' rfl hy' (hg' g hg)
  -- interchanging the systems changes the sign
  have hswap : ∀ {g : ℚ} {a b : Fin E.d → Circle → E.Surface}, V g a b → V (-g) b a := by
    intro g a b h hb ha hx y
    have hx' : CurveFamily.Crosses a b := crosses_swap hx
    obtain ⟨h₁, h₂⟩ := h ha hb hx' (Duality.dualGenerator (withCircles ha hb hx') y)
    exact ⟨fun n hn => h₁ n ((Duality.hasDegreeDifference_dual_iff (withCircles ha hb hx') y y n).1
      hn), hdual (withCircles ha hb hx') y g hk h₁ h₂⟩
  have stepRight : ∀ (g : ℚ) (a b c : Fin E.d → Circle → E.Surface),
      IsAdmissiblePair a b (E.w m) → IsAdmissiblePair a c (E.w m) →
      (∃ σ : Equiv.Perm (Fin E.d), IsDualPair b fun i => c (σ i)) →
      Manifold3.circleSet a ∩ Manifold3.circleSet b ∩ Manifold3.circleSet c = ∅ →
      V g a b → V g a c := by
    intro g a b c hab hac hd hT h
    have hab' := hab.transverse.crosses
    obtain ⟨y⟩ := nonempty_generator_of_det_ne_zero
      (withCircles (hfam hab.lower) (hfam hab.upper) hab') hab.det_ne_zero
    obtain ⟨hy, hg⟩ := h (hfam hab.lower) (hfam hab.upper) hab' y
    exact hmove (hfam hab.lower) (hfam hab.upper) hab' hac hd hT y g hy hg
  have stepLeft : ∀ (g : ℚ) (a a' b : Fin E.d → Circle → E.Surface),
      IsAdmissiblePair a b (E.w m) → IsAdmissiblePair a' b (E.w m) →
      (∃ σ : Equiv.Perm (Fin E.d), IsDualPair a fun i => a' (σ i)) →
      Manifold3.circleSet a ∩ Manifold3.circleSet a' ∩ Manifold3.circleSet b = ∅ →
      V g a b → V g a' b := fun g a a' b hab hab' hd hT h => by
    simpa using hswap (stepRight (-g) b a a' hab.symm hab'.symm hd
      (by rwa [inter_assoc, inter_comm]) (hswap h))
  obtain ⟨g, hg⟩ := hex E x hk ht
  -- the first move
  have hl := hatt (isDiagramFamily_lower E)
  have hu := hatt (isDiagramFamily_upper E)
  have hlu : IsTransversePair E.lower E.upper := fun i j s t e =>
    crossingSign_ne_zero_iff.2 (E.transverse i j s t e)
  obtain ⟨c, -, hdc, hPc, hadm⟩ := GradingAgreement.exists_dual_partner hS hu
    (F := fun _ : Unit => E.lower) (fun _ => hl)
    (fun _ => GradingAgreement.isTransversePair_comm hlu)
    (GradingAgreement.finite_circleSet_inter hl hu hlu)
  have hac : IsAdmissiblePair E.lower c (E.w m) := (hadm ()).symm
  have hV : V g E.lower c := hmove (isDiagramFamily_lower E) (isDiagramFamily_upper E) E.transverse
    hac ⟨1, by simpa using hdc⟩ (disjoint_iff_inter_eq_empty.1 hPc) x g ht hg
  -- the interchanged pair
  have hV₁ : V g c E.lower :=
    (GradingAgreement.iff_of_steps hS (stepRight g) (stepLeft g) hac hac.symm).1 hV
  obtain ⟨y⟩ := nonempty_generator_of_det_ne_zero
    (withCircles (hfam hac.upper) (hfam hac.lower) hac.symm.transverse.crosses)
    hac.symm.det_ne_zero
  have h₁ := (hV₁ (hfam hac.upper) (hfam hac.lower) hac.symm.transverse.crosses y).2
  have h₂ := (hswap hV (hfam hac.upper) (hfam hac.lower) hac.symm.transverse.crosses y).2
  obtain rfl : g = 0 := by linarith [huniq _ y g (-g) hk h₁ h₂]
  exact hg

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end

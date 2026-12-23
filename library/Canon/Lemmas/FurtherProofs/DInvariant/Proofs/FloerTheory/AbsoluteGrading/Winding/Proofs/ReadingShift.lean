import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Model
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.TurnFunction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.IsotopicCircles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.FiniteOrderSimple.CoverHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.HomotopicallyAperiodic.Basic

/-!
# The shift and the reading

A closed surface has a quartic section whose zeros lie in a closed set `W`, and a marking of the
loops off `W` by the free group in which embedded circles that do not separate represent the
generators, with turns `0` and `m`.  One of them has an image in the span of the first
generators with the value `2` of `θ` and turns `m`.  If every element of the
stabiliser of the surface word is, up to a power of the conjugation by the word, read from a
diffeomorphism fixing `W`, then the shift of each such diffeomorphism along the circles of the
generators is `m` times the crossed homomorphism `k'` of its reading.

Route: the turns of the embedded circles in a class depend only on the class, since homotopic
circles are isotopic.  So the shift depends only on the reading, is a crossed homomorphism of the
reading, and changes the turns as a winding function does.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.loopTurns_shiftRatio_eq`: the theorem.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.loopTurns_shiftRatio_eq_one`: genus one,
  where no moved circle is needed. -/

noncomputable section

open Set Function Topology FloerAnalysis FloerAnalysis.IND HeegaardFloer HeegaardFloer.CurveFamily
  FundamentalGroup FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

open FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel (joinWord)

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (relatorConj)

open Matrix

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {W : Set S}
  {x₀ : ↥(Wᶜ : Set S)} {g : ℕ}

/-- The closed curve `γ` is embedded, does not separate and represents the word `w`. -/
structure IsCircleOfWord (E : FundamentalGroup ↥(Wᶜ : Set S) x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (w : FreeGroup (Fin g ⊕ Fin g)) (γ : C(Circle, ↥(Wᶜ : Set S))) : Prop where
  /-- It is embedded. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (γ t : S)
  /-- It does not separate. -/
  isPreconnected_compl : IsPreconnected (range fun t => (γ t : S))ᶜ
  /-- It represents the word. -/
  representsLoop : RepresentsLoop (E.symm w) γ

variable {E : FundamentalGroup ↥(Wᶜ : Set S) x₀ ≃* FreeGroup (Fin g ⊕ Fin g)} {σ : S → ℂ}

omit [RiemannSurface S] in
/-- Conjugate words have the same circles. -/
theorem isCircleOfWord_conj (u w : FreeGroup (Fin g ⊕ Fin g)) {γ : C(Circle, ↥(Wᶜ : Set S))} :
    IsCircleOfWord E (u * w * u⁻¹) γ ↔ IsCircleOfWord E w γ := by
  refine ⟨fun h => ⟨h.1, h.2, ?_⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  · have := h.3.conj (E.symm u)⁻¹
    rwa [map_mul, map_mul, map_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      inv_mul_cancel_right] at this
  · rw [map_mul, map_mul, map_inv]
    exact h.3.conj _

variable (E σ) in
open scoped Classical in
/-- The turns of an embedded circle that represents a word. -/
def wordTurning (w : FreeGroup (Fin g ⊕ Fin g)) : ℤ :=
  if h : ∃ γ, IsCircleOfWord E w γ then circleTurning σ fun t => (h.choose t : S) else 0

omit [RiemannSurface S] in
/-- It is a class function. -/
theorem wordTurning_conj (u w : FreeGroup (Fin g ⊕ Fin g)) :
    wordTurning E σ (u * w * u⁻¹) = wordTurning E σ w := by
  classical
  have e : IsCircleOfWord E (u * w * u⁻¹) = IsCircleOfWord E w :=
    funext fun γ => propext (isCircleOfWord_conj u w)
  exact congrArg (fun P : C(Circle, ↥(Wᶜ : Set S)) → Prop =>
    if h : ∃ γ, P γ then circleTurning σ fun t => (h.choose t : S) else 0) e

/-- The inversion of the circle. -/
def circleReversal : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
  ⟨Equiv.inv Circle, contMDiff_inv (𝓡 1) ∞, contMDiff_inv (𝓡 1) ∞⟩

omit [RiemannSurface S] in
/-- A circle run backwards represents the inverse word. -/
theorem IsCircleOfWord.reversed {w : FreeGroup (Fin g ⊕ Fin g)} {γ : C(Circle, ↥(Wᶜ : Set S))}
    (h : IsCircleOfWord E w γ) :
    IsCircleOfWord E w⁻¹
      (γ.comp ⟨circleReversal, circleReversal.continuous⟩) where
  isSmoothEmbedding := h.1.comp_diffeomorph circleReversal
  isPreconnected_compl := by
    have : range (fun t => (γ.comp ⟨circleReversal, circleReversal.continuous⟩ t : S)) =
        range fun t => (γ t : S) :=
      circleReversal.surjective.range_comp fun t => (γ t : S)
    rw [this]
    exact h.2
  representsLoop := by
    rw [map_inv]
    exact h.3.inv fun t => rfl

variable [CompactSpace S]
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
  (hW : IsClosed W) (hzero : ∀ p, σ p = 0 → W ∈ 𝓝 p) (hWne : W.Nonempty)

include hzero in
omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- A point off the set is no zero. -/
theorem sect_ne_zero_of_compl (x : ↥(Wᶜ : Set S)) : σ (x : S) ≠ 0 :=
  fun e => x.2 (mem_of_mem_nhds (hzero _ e))

include hσ hW hzero hWne in
/-- **The turns of a circle depend only on its word**, when the word has a class. -/
theorem IsCircleOfWord.wordTurning_eq {w : FreeGroup (Fin g ⊕ Fin g)}
    {γ : C(Circle, ↥(Wᶜ : Set S))} (hγ : IsCircleOfWord E w γ) (hw : cl w ≠ 0) :
    wordTurning E σ w = circleTurning σ fun t => (γ t : S) := by
  have h : ∃ γ, IsCircleOfWord E w γ := ⟨γ, hγ⟩
  rw [wordTurning, dif_pos h]
  obtain ⟨δ, hδi, hδ, e⟩ := exists_circleTurning_eq_degree_mul hσ hW hWne
    (fun p hp => mem_of_mem_nhds (hzero p hp)) hγ.1 h.choose_spec.1 hγ.2
    (hγ.3.homotopic_of_representsLoop h.choose_spec.3)
  obtain ⟨y, hy, he⟩ := Surface.FiniteOrderSimple.exists_eq_zpow_of_representsLoop_comp γ δ
    (hγ.3.of_homotopic hδ.symm)
  obtain ⟨a, ha⟩ := isConj_iff.1 (hγ.3.isConj hy)
  rcases Circle.degree_eq_one_or_neg_one_of_injective δ hδi with h1 | h1
  · rw [e, h1, one_mul]
  · refine absurd (funext fun b => ?_) hw
    have h' := congrArg (fun z => cl (E z) b) he
    simp only [h1, _root_.zpow_neg, zpow_one, ← ha, map_mul, map_inv, E.apply_symm_apply, cl_mul,
      cl_inv, Pi.add_apply, Pi.neg_apply] at h'
    show cl w b = 0
    omega

variable {circ : Fin g ⊕ Fin g → C(Circle, ↥(Wᶜ : Set S))}
  (hcirc : ∀ a, IsCircleOfWord E (FreeGroup.of a) (circ a))
  {ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer g}

omit [CompactSpace S] in
/-- A fixing diffeomorphism has positive Jacobian. -/
theorem det_pos_of_mem {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : s ∈ fixedSubgroup S W) (p : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s p : ℂ →L[ℝ] ℂ).det :=
  hs.1 p (mem_univ p)

/-- A diffeomorphism that fixes the set, on its complement. -/
def restrictCompl {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : EqOn s id W) :
    C(↥(Wᶜ : Set S), ↥(Wᶜ : Set S)) :=
  ⟨fun x => ⟨s x, fun h => x.2 (s.injective (hs h) ▸ h)⟩,
    (s.continuous.comp continuous_subtype_val).subtype_mk _⟩

include hzero in
omit [CompactSpace S] [RiemannSurface S] in
/-- It is the identity near the zeros. -/
theorem isFixedNearZeros_of_eqOn {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : EqOn s id W) :
    IsFixedNearZeros s σ := fun p hp => Filter.eventually_of_mem (hzero p hp) hs

omit [CompactSpace S] in
/-- Moved circles are circles of the moved words. -/
theorem IsCircleOfWord.moved
    (hρ : ∀ s (hs : s ∈ fixedSubgroup S W), ∀ w γ, RepresentsLoop (E.symm w) γ →
      RepresentsLoop (E.symm ((ρ s : Aut g) w)) ((restrictCompl hs.2).comp γ))
    {w : FreeGroup (Fin g ⊕ Fin g)} {γ : C(Circle, ↥(Wᶜ : Set S))} (h : IsCircleOfWord E w γ)
    {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : s ∈ fixedSubgroup S W) :
    IsCircleOfWord E ((ρ s : Aut g) w) ((restrictCompl hs.2).comp γ) where
  isSmoothEmbedding := h.1.diffeomorph_comp s
  isPreconnected_compl := by
    have : (range fun t => ((restrictCompl hs.2).comp γ t : S))ᶜ =
        s '' (range fun t => (γ t : S))ᶜ := by
      exact ((image_compl_eq (f := ⇑s) s.bijective).trans (by rw [← range_comp]; rfl)).symm
    rw [this]
    exact h.2.image s s.continuous.continuousOn
  representsLoop := hρ s hs w γ h.3

variable (σ circ) in
/-- The vector of the shifts along the circles of the generators. -/
def shiftVector (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) : Vec g :=
  dualVec fun a => loopTurns (shiftRatio s σ ∘ fun t => (circ a t : S))

include hσ hzero hcirc in
omit [CompactSpace S] in
/-- **The shift along every loop** is read by the vector. -/
theorem omega_shiftVector {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : s ∈ fixedSubgroup S W)
    {w : FreeGroup (Fin g ⊕ Fin g)} {γ : C(Circle, ↥(Wᶜ : Set S))}
    (hw : RepresentsLoop (E.symm w) γ) :
    omega (shiftVector σ circ s) (cl w) = loopTurns (shiftRatio s σ ∘ fun t => (γ t : S)) := by
  have hn := isFixedNearZeros_of_eqOn hzero hs.2
  set F : C(↥(Wᶜ : Set S), Circle) :=
    (shiftDirection s σ (det_pos_of_mem hs) hσ hn).comp ⟨Subtype.val, continuous_subtype_val⟩
  set ψ : FreeGroup (Fin g ⊕ Fin g) → ℤ := fun z =>
    Multiplicative.toAdd (Circle.fundamentalGroupEquiv (F x₀) (map F x₀ (E.symm z)))
  have hψ : ∀ z γ', RepresentsLoop (E.symm z) γ' →
      ψ z = loopTurns (shiftRatio s σ ∘ fun t => ((γ' : C(Circle, ↥(Wᶜ : Set S))) t : S)) :=
    fun z γ' h => by
    show Multiplicative.toAdd _ = _
    rw [(Circle.representsLoop_iff _ _).1 (h.map F), toAdd_ofAdd]
    exact degree_shiftDirection (det_pos_of_mem hs) hσ hn
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Wᶜ : Set S), S)).comp γ')
  have hadd : ∀ y z, ψ (y * z) = ψ y + ψ z := fun y z => by
    show Multiplicative.toAdd _ = Multiplicative.toAdd _ + Multiplicative.toAdd _
    rw [← toAdd_mul, map_mul E.symm, map_mul (map F x₀), map_mul]
  rw [← hψ w γ hw, eq_sum_of_additive ψ hadd w,
    eq_sum_of_additive (fun z => omega (shiftVector σ circ s) (cl z)) (fun y z => by simp) w]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cl_of, shiftVector, omega_dualVec, hψ _ _ (hcirc a).3]

/-- Vectors with equal values on the moved generators are equal. -/
theorem eq_of_omega_apply (x : wordStabilizer g) {u v : Vec g}
    (h : ∀ a, omega u (cl ((x : Aut g) (FreeGroup.of a))) =
      omega v (cl ((x : Aut g) (FreeGroup.of a)))) : u = v := by
  refine eq_of_omega_eq fun a => ?_
  have e := eq_sum_of_additive (fun z => omega (u - v) (cl ((x : Aut g) z)))
    (fun y z => by simp; ring) ((x : Aut g)⁻¹ (FreeGroup.of a))
  rw [Finset.sum_eq_zero fun b _ => by simp [h b], MulAut.apply_inv_self, cl_of] at e
  exact sub_eq_zero.1 (by simpa using e)

omit [CompactSpace S] in
/-- A composite of diffeomorphisms that fix the set fixes it. -/
theorem trans_mem_fixedSubgroup {s t : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : s ∈ fixedSubgroup S W)
    (ht : t ∈ fixedSubgroup S W) : t.trans s ∈ fixedSubgroup S W :=
  ⟨fun p _ => det_mfderiv_trans_pos (det_pos_of_mem hs) (det_pos_of_mem ht) p, fun p hp => by
    show s (t p) = p
    rw [ht.2 hp]
    exact hs.2 hp⟩

/-- A power of the conjugation by the surface word is a conjugation. -/
theorem coe_relatorConj_zpow_apply (k : ℤ) (y : FreeGroup (Fin g ⊕ Fin g)) :
    ((relatorConj g ^ k : wordStabilizer g) : Aut g) y =
      Surface.surfaceRelator g ^ k * y * (Surface.surfaceRelator g ^ k)⁻¹ := by
  rw [SubgroupClass.coe_zpow, relatorConj, ← map_zpow, MulAut.conj_apply]

/-- The conjugation by the surface word is central in the stabiliser. -/
theorem commute_relatorConj_zpow (k : ℤ) (x : wordStabilizer g) :
    Commute (relatorConj g ^ k) x := by
  refine (Commute.zpow_left ?_ k)
  refine Subtype.ext (MulEquiv.ext fun y => ?_)
  show Surface.surfaceRelator g * (x : Aut g) y * (Surface.surfaceRelator g)⁻¹ =
    (x : Aut g) (Surface.surfaceRelator g * y * (Surface.surfaceRelator g)⁻¹)
  rw [map_mul, map_mul, map_inv,
    show (x : Aut g) (Surface.surfaceRelator g) = Surface.surfaceRelator g from x.2]

variable {m : ℤ}

/-- The class of the image of a word of nonzero class is not zero. -/
theorem cl_apply_ne_zero (x : wordStabilizer g) {y : FreeGroup (Fin g ⊕ Fin g)} (hy : cl y ≠ 0) :
    cl ((x : Aut g) y) ≠ 0 :=
  fun h => hy (by rw [← MulAut.inv_apply_self _ (x : Aut g) y, cl_apply, h, mulVec_zero])

/-- The hypotheses on the circles and the reading give the shift as a crossed homomorphism `f` of
the reading, by which the turns of the circles change. -/
private theorem exists_crossed_shift (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hW : IsClosed W) (hzero : ∀ p, σ p = 0 → W ∈ 𝓝 p) (hWne : W.Nonempty)
    (hcirc : ∀ a, IsCircleOfWord E (FreeGroup.of a) (circ a))
    (hρ : ∀ s (hs : s ∈ fixedSubgroup S W), ∀ w γ, RepresentsLoop (E.symm w) γ →
      RepresentsLoop (E.symm ((ρ s : Aut g) w)) ((restrictCompl hs.2).comp γ))
    (hmul : ∀ s ∈ fixedSubgroup S W, ∀ t ∈ fixedSubgroup S W, ρ (t.trans s) = ρ s * ρ t)
    (hsymm : ∀ s ∈ fixedSubgroup S W, s.symm ∈ fixedSubgroup S W)
    (hsurj : ∀ x, ∃ s ∈ fixedSubgroup S W, ∃ k : ℤ, ρ s = x * relatorConj g ^ k) :
    ∃ f : wordStabilizer g → Vec g,
      (∀ x y, f (x * y) = f x + classMatrix (x : Aut g) *ᵥ f y) ∧
      (∀ (x : wordStabilizer g) y, cl y ≠ 0 → (∃ γ, IsCircleOfWord E y γ) →
        wordTurning E σ ((x : Aut g) y) - wordTurning E σ y =
          omega (f x) (cl ((x : Aut g) y))) ∧
      (∀ (x : wordStabilizer g) y, (∃ γ, IsCircleOfWord E y γ) →
        ∃ γ, IsCircleOfWord E ((x : Aut g) y) γ) ∧
      ∀ s ∈ fixedSubgroup S W, ∀ a,
        loopTurns (shiftRatio s σ ∘ fun t => (circ a t : S)) = omega (f (ρ s)) (Pi.single a 1) := by
  -- the classes of the basic words
  have hgen0 : ∀ a : Fin g ⊕ Fin g, cl (FreeGroup.of a) ≠ 0 := fun a h => by
    simpa using congrFun h a
  -- the change of the turns of a circle by a diffeomorphism
  have hmove : ∀ {t}, t ∈ fixedSubgroup S W → ∀ {y γ}, IsCircleOfWord E y γ → cl y ≠ 0 →
      wordTurning E σ ((ρ t : Aut g) y) - wordTurning E σ y =
        omega (shiftVector σ circ t) (cl ((ρ t : Aut g) y)) := fun {t} ht {y γ} hγ hy => by
    have hm := hγ.moved hρ ht
    rw [hm.wordTurning_eq hσ hW hzero hWne (cl_apply_ne_zero _ hy), hγ.wordTurning_eq hσ hW hzero hWne hy,
      omega_shiftVector hσ hzero hcirc ht (hρ t ht y γ hγ.3)]
    have e := circleTurning_comp_eq (det_pos_of_mem ht) hσ (isFixedNearZeros_of_eqOn hzero ht.2)
      hγ.1.contMDiff (velocity_ne_zero_of_isSmoothEmbedding hγ.1)
      (fun u => sect_ne_zero_of_compl hzero (γ u))
    show circleTurning σ (⇑t ∘ fun u => (γ u : S)) - _ =
      loopTurns (shiftRatio t σ ∘ ⇑t ∘ fun u => (γ u : S))
    rw [e, add_sub_cancel_left]
  -- the shift depends only on the reading up to the conjugations by the word
  have hcls : ∀ (x : wordStabilizer g) (k : ℤ) (y), ∃ u,
      ((x * relatorConj g ^ k : wordStabilizer g) : Aut g) y =
        u * (x : Aut g) y * u⁻¹ := fun x k y =>
    ⟨(x : Aut g) (Surface.surfaceRelator g ^ k), by
      rw [Subgroup.coe_mul, MulAut.mul_apply, coe_relatorConj_zpow_apply, map_mul, map_mul,
        map_inv]⟩
  have hclconj : ∀ u y : FreeGroup (Fin g ⊕ Fin g), cl (u * y * u⁻¹) = cl y :=
    fun u y => by rw [cl_mul, cl_mul, cl_inv, add_neg_cancel_comm]
  have hdep : ∀ {s t} {k : ℤ}, s ∈ fixedSubgroup S W → t ∈ fixedSubgroup S W →
      ρ s = ρ t * relatorConj g ^ k →
      shiftVector σ circ s = shiftVector σ circ t := fun {s t k} hs ht e =>
    eq_of_omega_apply (ρ s) fun b => by
      obtain ⟨u, hu⟩ := hcls (ρ t) k (FreeGroup.of b)
      rw [← hmove hs (hcirc b) (hgen0 b), e, hu, wordTurning_conj, hclconj,
        ← hmove ht (hcirc b) (hgen0 b)]
  choose sec hsec kap hρsec using hsurj
  have hρone : ∀ {s}, s ∈ fixedSubgroup S W → ρ s.symm = (ρ s)⁻¹ := fun {s} hs => by
    have hr : (s.trans s.symm) ∈ fixedSubgroup S W := trans_mem_fixedSubgroup (hsymm s hs) hs
    have h2 := hmul _ hr _ hr
    rw [show (s.trans s.symm).trans (s.trans s.symm) = s.trans s.symm from
      Diffeomorph.ext fun p => by simp] at h2
    have h1 := hmul _ (hsymm s hs) _ hs
    rw [left_eq_mul.1 h2] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  -- it is a crossed homomorphism
  have hcross : ∀ x y : wordStabilizer g, shiftVector σ circ (sec (x * y)) =
      shiftVector σ circ (sec x) + classMatrix (x : Aut g) *ᵥ shiftVector σ circ (sec y) :=
    fun x y => by
    have hm := trans_mem_fixedSubgroup (hsec x) (hsec y)
    rw [hdep (k := kap (x * y) - kap x - kap y) (hsec _) hm (by
      rw [hρsec, hmul _ (hsec x) _ (hsec y), hρsec, hρsec,
        ((commute_relatorConj_zpow (kap x) y).mul_mul_mul_comm x (relatorConj g ^ kap y)),
        ← _root_.zpow_add, mul_assoc (x * y), ← _root_.zpow_add]
      congr 2
      ring)]
    refine eq_of_omega_eq fun b => ?_
    have hback : RepresentsLoop (E.symm ((x : Aut g)⁻¹ (FreeGroup.of b)))
        ((restrictCompl (hsymm _ (hsec x)).2).comp (circ b)) := by
      have := hρ _ (hsymm _ (hsec x)) (FreeGroup.of b) (circ b) (hcirc b).3
      rw [hρone (hsec x), hρsec, _root_.mul_inv_rev, ← _root_.zpow_neg, Subgroup.coe_mul, MulAut.mul_apply,
        coe_relatorConj_zpow_apply, Subgroup.coe_inv, map_mul E.symm, map_mul E.symm,
        map_inv E.symm] at this
      have h' := this.conj (E.symm (Surface.surfaceRelator g ^ (-kap x)))⁻¹
      rwa [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at h'
    have hb : cl ((x : Aut g)⁻¹ (FreeGroup.of b)) =
        classMatrix ((x⁻¹ : wordStabilizer g) : Aut g) *ᵥ Pi.single b 1 := by
      rw [cl_apply, cl_of, Subgroup.coe_inv]
    rw [← cl_of, omega_shiftVector hσ hzero hcirc hm (hcirc b).3, map_add, LinearMap.add_apply,
      omega_shiftVector hσ hzero hcirc (hsec x) (hcirc b).3, cl_of,
      ← classMatrix_mulVec_inv x (Pi.single b 1), omega_mulVec, ← hb,
      omega_shiftVector hσ hzero hcirc (hsec y) hback]
    exact loopTurns_shiftRatio_comp (det_pos_of_mem (hsec x)) (det_pos_of_mem (hsec y)) hσ
      (isFixedNearZeros_of_eqOn hzero (hsec x).2) (isFixedNearZeros_of_eqOn hzero (hsec y).2)
      (continuous_subtype_val.comp (circ b).continuous)
  refine ⟨fun x => shiftVector σ circ (sec x), hcross, fun x y hy ⟨γ, hγ⟩ => ?_,
    fun x y ⟨γ, hγ⟩ => ?_, fun s hs a => ?_⟩
  · have := hmove (hsec x) hγ hy
    obtain ⟨u, hu⟩ := hcls x (kap x) y
    rwa [hρsec, hu, wordTurning_conj, hclconj] at this
  · have h := hγ.moved hρ (hsec x)
    obtain ⟨u, hu⟩ := hcls x (kap x) y
    rw [hρsec, hu, isCircleOfWord_conj] at h
    exact ⟨_, h⟩
  · rw [← omega_shiftVector hσ hzero hcirc hs (hcirc a).3, ← hdep (hsec _) hs (hρsec (ρ s)), cl_of]

/-- The turns of the reversed circle of a second generator. -/
private theorem wordTurning_inv_genB (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hW : IsClosed W) (hzero : ∀ p, σ p = 0 → W ∈ 𝓝 p) (hWne : W.Nonempty)
    (hcirc : ∀ a, IsCircleOfWord E (FreeGroup.of a) (circ a)) (i : Fin g)
    (hB : circleTurning σ (fun t => (circ (.inr i) t : S)) = m) :
    wordTurning E σ (genB i)⁻¹ = -m := by
  rw [(hcirc (.inr i)).reversed.wordTurning_eq hσ hW hzero hWne (by simp)]
  have hδ : Circle.degree
      (⟨circleReversal, circleReversal.continuous⟩ : C(Circle, Circle)) = -1 :=
    Circle.degree_eq_of_lift (F := fun t => -t) continuous_neg
      (fun t => Circle.exp_neg t) (t := 0) (by simp)
  rw [circleTurning_comp_eq_degree_mul hσ
    (((hcirc (.inr i)).1.contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (hcirc (.inr i)).1.isEmbedding.injective
    (velocity_ne_zero_of_isSmoothEmbedding (hcirc (.inr i)).1)
    (fun u => sect_ne_zero_of_compl hzero _)
    ((((hcirc (.inr i)).reversed).1.contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (velocity_ne_zero_of_isSmoothEmbedding (hcirc (.inr i)).reversed.1)
    (δ := ⟨circleReversal, circleReversal.continuous⟩) (fun t => rfl), hδ, hB, neg_one_mul]

/-- **The shift is the crossed homomorphism of the reading**, in genus one. -/
theorem loopTurns_shiftRatio_eq_one
    {E : FundamentalGroup ↥(Wᶜ : Set S) x₀ ≃* FreeGroup (Fin 1 ⊕ Fin 1)}
    {circ : Fin 1 ⊕ Fin 1 → C(Circle, ↥(Wᶜ : Set S))}
    {ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer 1}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hW : IsClosed W) (hzero : ∀ p, σ p = 0 → W ∈ 𝓝 p) (hWne : W.Nonempty)
    (hcirc : ∀ a, IsCircleOfWord E (FreeGroup.of a) (circ a))
    (hA : ∀ i, circleTurning σ (fun t => (circ (.inl i) t : S)) = 0)
    (hB : ∀ i, circleTurning σ (fun t => (circ (.inr i) t : S)) = m)
    (hρ : ∀ s (hs : s ∈ fixedSubgroup S W), ∀ w γ, RepresentsLoop (E.symm w) γ →
      RepresentsLoop (E.symm ((ρ s : Aut 1) w)) ((restrictCompl hs.2).comp γ))
    (hmul : ∀ s ∈ fixedSubgroup S W, ∀ t ∈ fixedSubgroup S W, ρ (t.trans s) = ρ s * ρ t)
    (hsymm : ∀ s ∈ fixedSubgroup S W, s.symm ∈ fixedSubgroup S W)
    (hsurj : ∀ x, ∃ s ∈ fixedSubgroup S W, ∃ k : ℤ, ρ s = x * relatorConj 1 ^ k)
    {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : s ∈ fixedSubgroup S W) (a : Fin 1 ⊕ Fin 1) :
    loopTurns (shiftRatio s σ ∘ fun t => (circ a t : S)) =
      m * omega (windingCrossed (ρ s)) (Pi.single a 1) := by
  obtain ⟨f, hf, hchange, -, hshift⟩ :=
    exists_crossed_shift hσ hW hzero hWne hcirc hρ hmul hsymm hsurj
  have hgen0 : ∀ a : Fin 1 ⊕ Fin 1, cl (FreeGroup.of a) ≠ 0 := fun a h => by
    simpa using congrFun h a
  rw [hshift s hs a, eq_windingCrossed_of_turns_one (W := wordTurning E σ) (m := m) hf
    wordTurning_conj
    (fun i => ((hcirc (.inl i)).wordTurning_eq hσ hW hzero hWne (hgen0 _)).trans (hA i))
    (fun i => ((hcirc (.inr i)).wordTurning_eq hσ hW hzero hWne (hgen0 _)).trans (hB i))
    (fun i => wordTurning_inv_genB hσ hW hzero hWne hcirc i (hB i))
    (fun x b => hchange x _ (hgen0 b) ⟨_, hcirc b⟩) (ρ s), map_smul, LinearMap.smul_apply,
    smul_eq_mul]

variable {n : ℕ}

/-- **The shift is the crossed homomorphism of the reading.** -/
theorem loopTurns_shiftRatio_eq
    {E : FundamentalGroup ↥(Wᶜ : Set S) x₀ ≃* FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))}
    {circ : Fin (n + 2) ⊕ Fin (n + 2) → C(Circle, ↥(Wᶜ : Set S))}
    {ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer (n + 2)}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hW : IsClosed W) (hzero : ∀ p, σ p = 0 → W ∈ 𝓝 p) (hWne : W.Nonempty)
    (hcirc : ∀ a, IsCircleOfWord E (FreeGroup.of a) (circ a))
    (hA : ∀ i, circleTurning σ (fun t => (circ (.inl i) t : S)) = 0)
    (hB : ∀ i, circleTurning σ (fun t => (circ (.inr i) t : S)) = m)
    (hρ : ∀ s (hs : s ∈ fixedSubgroup S W), ∀ w γ, RepresentsLoop (E.symm w) γ →
      RepresentsLoop (E.symm ((ρ s : Aut (n + 2)) w)) ((restrictCompl hs.2).comp γ))
    (hmul : ∀ s ∈ fixedSubgroup S W, ∀ t ∈ fixedSubgroup S W, ρ (t.trans s) = ρ s * ρ t)
    (hsymm : ∀ s ∈ fixedSubgroup S W, s.symm ∈ fixedSubgroup S W)
    (hsurj : ∀ x, ∃ s ∈ fixedSubgroup S W, ∃ k : ℤ, ρ s = x * relatorConj (n + 2) ^ k)
    {s₁ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs₁ : s₁ ∈ fixedSubgroup S W) {i₁ : Fin (n + 2)}
    (hL : ∀ i, cl ((ρ s₁ : Aut (n + 2)) (genA i₁)) (.inr i) = 0)
    (hθ : turnForm ((ρ s₁ : Aut (n + 2)) (genA i₁)) = 2)
    (hside : circleTurning σ (fun t => s₁ (circ (.inl i₁) t : S)) = m)
    {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : s ∈ fixedSubgroup S W) (a : Fin (n + 2) ⊕ Fin (n + 2)) :
    loopTurns (shiftRatio s σ ∘ fun t => (circ a t : S)) =
      m * omega (windingCrossed (ρ s)) (Pi.single a 1) := by
  obtain ⟨f, hf, hchange, hcircle, hshift⟩ :=
    exists_crossed_shift hσ hW hzero hWne hcirc hρ hmul hsymm hsurj
  have hgen0 : ∀ a : Fin (n + 2) ⊕ Fin (n + 2), cl (FreeGroup.of a) ≠ 0 := fun a h => by
    simpa using congrFun h a
  have hjoin0 : ∀ k : Fin (n + 1), cl (joinWord k) ≠ 0 := fun k h => by
    have := congrFun h (Sum.inl k.succ)
    simp [joinWord, genA, genB, (Fin.castSucc_lt_succ (i := k)).ne'] at this
  -- the joins are moved circles of second generators run backwards
  have hjoin : ∀ k : Fin (n + 1), ∃ γ, IsCircleOfWord E (joinWord k) γ := fun k => by
    set R : wordStabilizer (n + 2) := FiniteTypeFoundations.JohnsonKernel.gamma k *
      (FiniteTypeFoundations.JohnsonKernel.beta k.castSucc *
        FiniteTypeFoundations.JohnsonKernel.gamma k)
    rw [show joinWord k = ((R⁻¹ : wordStabilizer (n + 2)) : Aut (n + 2)) (genB k.castSucc)⁻¹ by
      rw [← gamma_beta_gamma_joinWord k, Subgroup.coe_inv, MulAut.inv_apply_self]]
    exact hcircle R⁻¹ _ ⟨_, (hcirc (.inr k.castSucc)).reversed⟩
  rw [hshift s hs a, eq_windingCrossed_of_turns_of_side (W := wordTurning E σ) (m := m) hf
    wordTurning_conj
    (fun i => ((hcirc (.inl i)).wordTurning_eq hσ hW hzero hWne (hgen0 _)).trans (hA i))
    (fun i => ((hcirc (.inr i)).wordTurning_eq hσ hW hzero hWne (hgen0 _)).trans (hB i))
    (fun i => wordTurning_inv_genB hσ hW hzero hWne hcirc i (hB i))
    (fun x b => hchange x _ (hgen0 b) ⟨_, hcirc b⟩)
    (fun x k => hchange x _ (hjoin0 k) (hjoin k)) hL hθ
    ((((hcirc (.inl i₁)).moved hρ hs₁).wordTurning_eq hσ hW hzero hWne
      (cl_apply_ne_zero (ρ s₁) (hgen0 (.inl i₁)))).trans hside)
    (ρ s), map_smul, LinearMap.smul_apply, smul_eq_mul]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

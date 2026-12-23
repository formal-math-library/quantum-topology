/-
The lasagna algebra of phases.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Insertion
import Canon.Lemmas.FurtherNotions.Lasagna.RelationTheory
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lasagna algebra of phases

A phase along a surface is a complex function that is `0` on some components of the surface, `1`
on the others, nowhere else zero, and continuous off its zeros: a map of the complement of the
first components to the punctured plane that is constant on the others.  Two phases along a link
in the 3-sphere are equivalent if their quotient is the exponential of a function that vanishes on
the link.

The classes of phases are the states of links of a lasagna algebra of relations: states fit a
diagram if one phase along its surface induces them.  Unlike in the algebra of colourings, the
classes see how strands wind about each other.

## Main definitions

* `FurtherNotions.IsPhase W S Φ`: `Φ` is a phase on `W` along `S`.
* `FurtherNotions.PhaseTheory.relations`: the states and relations.
* `FurtherNotions.PhaseTheory.phaseTheory R`: the lasagna algebra.
-/

open scoped Manifold ContDiff Topology
open Metric Set Lasagna Lasagna.GlTwo

noncomputable section

namespace FurtherNotions

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Set E4 := sphere 0 1

/-- The function `Φ` is a **phase** on `W` along `S`: it is `0` or `1` on `S`, locally constant
there, has no other zeros in `W`, and is continuous off its zeros. -/
structure IsPhase {M : Type*} [TopologicalSpace M] (W S : Set M) (Φ : M → ℂ) : Prop where
  /-- The zeros lie on `S`. -/
  mem_of_eq_zero : ∀ x ∈ W, Φ x = 0 → x ∈ S
  /-- There are two values on `S`. -/
  eq_zero_or_eq_one : ∀ x ∈ S, Φ x = 0 ∨ Φ x = 1
  /-- The values on `S` are locally constant. -/
  continuousOn : ContinuousOn Φ S
  /-- Off the zeros the function is continuous. -/
  continuousOn_ne : ContinuousOn Φ {x | x ∈ W ∧ Φ x ≠ 0}

/-- Phases are pulled back along continuous maps. -/
theorem IsPhase.comp {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {W S : Set M}
    {W' S' : Set M'} {Φ : M → ℂ} {j : M' → M} (h : IsPhase W S Φ) (hj : ContinuousOn j W')
    (hW : ∀ x ∈ W', j x ∈ W) (hS : ∀ x ∈ W', j x ∈ S ↔ x ∈ S') (hS' : S' ⊆ W') :
    IsPhase W' S' (fun x => Φ (j x)) where
  mem_of_eq_zero x hx h0 := (hS x hx).1 (h.mem_of_eq_zero _ (hW x hx) h0)
  eq_zero_or_eq_one x hx := h.eq_zero_or_eq_one _ ((hS x (hS' hx)).2 hx)
  continuousOn := h.continuousOn.comp (hj.mono hS') fun x hx => (hS x (hS' hx)).2 hx
  continuousOn_ne := h.continuousOn_ne.comp (hj.mono fun _ hx => hx.1)
    fun x hx => ⟨hW x hx.1, hx.2⟩

namespace PhaseTheory

/-- The phases along a link of the 3-sphere. -/
abbrev Phase (K : SphereLink) : Type := {φ : S3 → ℂ // IsPhase univ K.carrier φ}

/-- Phases along a link are equivalent if they differ by the exponential of a function that is
continuous off the zeros and vanishes on the link. -/
instance phaseSetoid (K : SphereLink) : Setoid (Phase K) where
  r φ ψ := ∃ h : S3 → ℂ, ContinuousOn h {p | φ.1 p ≠ 0} ∧ (∀ p ∈ K.carrier, h p = 0) ∧
    ∀ p, ψ.1 p = φ.1 p * Complex.exp (h p)
  iseqv := by
    have hne : ∀ {φ ψ : S3 → ℂ} {h : S3 → ℂ}, (∀ p, ψ p = φ p * Complex.exp (h p)) →
        {p | ψ p ≠ 0} = {p | φ p ≠ 0} := fun e => by
      ext p
      simp [e p, Complex.exp_ne_zero]
    refine ⟨fun φ => ⟨fun _ => 0, continuousOn_const, fun _ _ => rfl, fun p => by simp⟩, ?_, ?_⟩
    · rintro φ ψ ⟨h, hc, h0, e⟩
      refine ⟨fun p => -h p, (hne e).symm ▸ hc.neg, fun p hp => by simp [h0 p hp], fun p => ?_⟩
      rw [e, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    · rintro φ ψ χ ⟨h, hc, h0, e⟩ ⟨k, kc, k0, e'⟩
      refine ⟨fun p => h p + k p, hc.add (hne e ▸ kc), fun p hp => by simp [h0 p hp, k0 p hp],
        fun p => ?_⟩
      rw [e', e, mul_assoc, ← Complex.exp_add]

/-- The states of a link: classes of phases. -/
abbrev State (K : SphereLink) : Type := Quotient (phaseSetoid K)

/-! ### Diffeomorphisms of the sphere -/

/-- If a diffeomorphism carries one link to another, its inverse takes exactly the points of the
second link to points of the first. -/
theorem symm_mem_iff {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' : SphereLink}
    (h : g '' K.carrier = K'.carrier) (p : S3) : g.symm p ∈ K.carrier ↔ p ∈ K'.carrier := by
  rw [← h]
  exact ⟨fun hp => ⟨_, hp, g.apply_symm_apply p⟩, fun ⟨_, hq, e⟩ => by
    rwa [← e, g.symm_apply_apply]⟩

/-- Phases are pulled back along a diffeomorphism that carries one link to another. -/
def pullPhase (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {K K' : SphereLink} (h : g '' K.carrier = K'.carrier) :
    Phase K' ≃ Phase K where
  toFun φ := ⟨fun p => φ.1 (g p), φ.2.comp g.continuous.continuousOn (fun _ _ => mem_univ _)
    (fun _ _ => h ▸ g.injective.mem_set_image) (subset_univ _)⟩
  invFun φ := ⟨fun p => φ.1 (g.symm p), φ.2.comp g.symm.continuous.continuousOn
    (fun _ _ => mem_univ _) (fun _ _ => symm_mem_iff h _) (subset_univ _)⟩
  left_inv φ := Subtype.ext (funext fun p => congrArg φ.1 (g.apply_symm_apply p))
  right_inv φ := Subtype.ext (funext fun p => congrArg φ.1 (g.symm_apply_apply p))

/-- The states are pulled back as well. -/
def pull (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {K K' : SphereLink} (h : g '' K.carrier = K'.carrier) :
    State K' ≃ State K :=
  Quotient.congr (pullPhase g h) fun φ ψ => by
    constructor
    · rintro ⟨k, kc, k0, e⟩
      exact ⟨fun p => k (g p), kc.comp g.continuous.continuousOn fun _ hp => hp,
        fun p hp => k0 _ (h ▸ mem_image_of_mem g hp), fun p => e (g p)⟩
    · rintro ⟨k, kc, k0, e⟩
      refine ⟨fun p => k (g.symm p), kc.comp g.symm.continuous.continuousOn fun p hp => ?_,
        fun p hp => k0 _ ((symm_mem_iff h p).2 hp), fun p => ?_⟩
      · show φ.1 (g (g.symm p)) ≠ 0
        rwa [g.apply_symm_apply]
      · have := e (g.symm p)
        show ψ.1 p = φ.1 p * _
        simpa only [pullPhase, Equiv.coe_fn_mk, g.apply_symm_apply] using this

/-- The identity pulls every state back to itself. -/
theorem pull_refl {K : SphereLink} (h) (x : State K) :
    pull (Diffeomorph.refl (𝓡 3) S3 ∞) (K := K) (K' := K) h x = x := by
  obtain ⟨φ, rfl⟩ := Quotient.exists_rep x
  rfl

/-! ### Diagrams -/

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} (D : Lasagna.Diagram L T)

/-- The phases along the surface of a diagram. -/
abbrev DiagramPhase : Type := {Φ : E4 → ℂ // IsPhase (diagramRegion D) D.surface.carrier Φ}

/-- The unit sphere lies in the region. -/
theorem sphere_subset_region (p : S3) : (p : E4) ∈ diagramRegion D := by
  refine ⟨sphere_subset_closedBall p.2, fun h => ?_⟩
  obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
  have := D.image_subset' i ⟨q, ball_subset_closedBall hq, e⟩
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 p.2] at this
  exact lt_irrefl _ this

/-- The inner spheres lie in the region. -/
theorem sphereMap_mem_region (i : ι) (p : S3) : (D.ball i).sphereMap p ∈ diagramRegion D := by
  have hp : (D.ball i).sphereMap p ∈ (D.ball i).image := ⟨p, sphere_subset_closedBall p.2, rfl⟩
  refine ⟨ball_subset_closedBall (D.image_subset' i hp), fun h => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  rcases eq_or_ne j i with rfl | hji
  · rw [image_ball_eq_diff] at hj
    exact hj.2 (mem_range_self p)
  · exact disjoint_left.1 (D.disjoint' hji) (image_mono ball_subset_closedBall hj) hp

/-- The surface meets the unit sphere in the outer link. -/
theorem mem_carrier_iff (p : S3) : (p : E4) ∈ D.surface.carrier ↔ p ∈ T.carrier := by
  constructor
  · intro h
    obtain ⟨q, hq, e⟩ := D.crosses_standard'.1.subset ⟨h, p, rfl⟩
    rwa [← Subtype.ext (show (q : E4) = p from e)]
  · exact fun h => (D.crosses_standard'.1.symm.subset ⟨p, h, rfl⟩).1

/-- The surface meets an inner sphere in its link. -/
theorem sphereMap_mem_carrier_iff (i : ι) (p : S3) :
    (D.ball i).sphereMap p ∈ D.surface.carrier ↔ p ∈ (L i).carrier := by
  constructor
  · intro h
    obtain ⟨q, hq, e⟩ := (D.inter_image' i).subset ⟨h, p, sphere_subset_closedBall p.2, rfl⟩
    rwa [← Subtype.ext (eq_of_ball_eq _ (sphere_subset_closedBall q.2)
      (sphere_subset_closedBall p.2) e)]
  · exact fun h => ((D.inter_image' i).symm.subset ⟨p, h, rfl⟩).1

variable {D}

/-- The phase on the unit sphere. -/
def outer (Φ : DiagramPhase D) : Phase T :=
  ⟨fun p => Φ.1 p, Φ.2.comp continuous_subtype_val.continuousOn
    (fun p _ => sphere_subset_region D p) (fun p _ => mem_carrier_iff D p) (subset_univ _)⟩

/-- The phase on an inner sphere. -/
def inner (i : ι) (Φ : DiagramPhase D) : Phase (L i) :=
  ⟨fun p => Φ.1 ((D.ball i).sphereMap p),
    Φ.2.comp (FloerLinks.ColouringTheory.continuous_sphereMap _).continuousOn
    (fun p _ => sphereMap_mem_region D i p) (fun p _ => sphereMap_mem_carrier_iff D i p)
    (subset_univ _)⟩

variable (D) in
/-- States fit a diagram if a phase along its surface induces them. -/
def Fits (x : ∀ i, State (L i)) (c : State T) : Prop :=
  ∃ Φ : DiagramPhase D, (∀ i, ⟦inner i Φ⟧ = x i) ∧ ⟦outer Φ⟧ = c

/-- **Diffeomorphisms of diagrams keep the relation.** -/
theorem fits_iff_of_carries {ι' : Type} [Finite ι'] {L' : ι' → SphereLink} {T' : SphereLink}
    {D' : Lasagna.Diagram L' T'} {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'}
    {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (h : Carries f e g g₀ D D')
    (x : ∀ i, State (L' i)) (c : State T') :
    Fits D' x c ↔
      Fits D (fun i => pull (g i) (h.mapped i) (x (e i))) (pull g₀ h.outer_mapped c) := by
  have hf : ∀ y, f y ∈ D'.surface.carrier ↔ y ∈ D.surface.carrier := fun y => by
    rw [← h.image_carrier]
    exact f.injective.mem_set_image
  have hi : ∀ (Φ : DiagramPhase D) (Φ' : DiagramPhase D'), (∀ y, Φ.1 y = Φ'.1 (f y)) → ∀ i,
      (⟦inner i Φ⟧ : State (L i)) = pull (g i) (h.mapped i) ⟦inner (e i) Φ'⟧ :=
    fun Φ Φ' hΦ i => congrArg (Quotient.mk _) (Subtype.ext (funext fun p =>
      (hΦ _).trans (congrArg Φ'.1 (h.sphereMap i p))))
  have ho : ∀ (Φ : DiagramPhase D) (Φ' : DiagramPhase D'), (∀ y, Φ.1 y = Φ'.1 (f y)) →
      (⟦outer Φ⟧ : State T) = pull g₀ h.outer_mapped ⟦outer Φ'⟧ :=
    fun Φ Φ' hΦ => congrArg (Quotient.mk _) (Subtype.ext (funext fun p =>
      (hΦ _).trans (congrArg Φ'.1 (h.outer p))))
  constructor
  · rintro ⟨Φ', hx, hc⟩
    let Φ : DiagramPhase D := ⟨fun y => Φ'.1 (f y), Φ'.2.comp f.continuous.continuousOn
      (fun y hy => h.image_region ▸ mem_image_of_mem f hy) (fun y _ => hf y)
      (carrier_subset_diagramRegion D)⟩
    exact ⟨Φ, fun i => by rw [hi Φ Φ' fun _ => rfl, hx], by rw [ho Φ Φ' fun _ => rfl, hc]⟩
  · rintro ⟨Φ, hx, hc⟩
    let Φ' : DiagramPhase D' := ⟨fun y => Φ.1 (f.symm y), Φ.2.comp f.symm.continuous.continuousOn
      (fun y hy => h.symm_mem_region hy) (fun y _ => h.symm_mem_carrier_iff y)
      (carrier_subset_diagramRegion D')⟩
    have hΦ : ∀ y, Φ.1 y = Φ'.1 (f y) := fun y => congrArg Φ.1 (f.symm_apply_apply y).symm
    refine ⟨Φ', fun i => ?_, (pull g₀ h.outer_mapped).injective ((ho Φ Φ' hΦ).symm.trans hc)⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    exact (pull (g i) (h.mapped i)).injective ((hi Φ Φ' hΦ i).symm.trans (hx i))

/-! ### Radial diagrams -/

/-- The direction of a vector, on the unit sphere. -/
def direction (y : E4) : S3 :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩ else
    ⟨‖y‖⁻¹ • y, by simp [norm_smul, norm_ne_zero_iff.2 h]⟩

/-- A positive multiple of a point of the unit sphere has this point as its direction. -/
theorem direction_smul {t : ℝ} (ht : 0 < t) (p : S3) : direction (t • (p : E4)) = p := by
  have hp : (p : E4) ≠ 0 := norm_ne_zero_iff.1 (by simp)
  rw [direction, dif_neg (smul_ne_zero ht.ne' hp)]
  refine Subtype.ext ?_
  simp [norm_smul, abs_of_pos ht, smul_smul, ht.ne']

/-- A non-zero vector is its norm times its direction. -/
theorem norm_smul_direction {y : E4} (hy : y ≠ 0) : ‖y‖ • (direction y : E4) = y := by
  rw [direction, dif_neg hy, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

/-- The direction is continuous off the origin. -/
theorem continuousOn_direction : ContinuousOn direction {y | y ≠ 0} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine (((continuous_norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 hy).smul
    continuousOn_id).congr fun y hy => ?_)
  rw [Function.comp_apply, direction, dif_neg hy]
  rfl

/-- **A phase on a product of the sphere and an interval has equivalent ends.** -/
theorem exists_exp_of_homotopy {K : SphereLink} {F : ℝ → S3 → ℂ} {r : ℝ} (hr : r ≤ 1)
    (hK : ∀ p ∈ K.carrier, ∀ t ∈ Icc r 1, F t p = F r p)
    (hne : ∀ p ∉ K.carrier, ∀ t ∈ Icc r 1, F t p ≠ 0)
    (hF : ContinuousOn (fun q : ℝ × S3 => F q.1 q.2) {q | q.1 ∈ Icc r 1 ∧ F r q.2 ≠ 0}) :
    ∃ h : S3 → ℂ, ContinuousOn h {p | F r p ≠ 0} ∧ (∀ p ∈ K.carrier, h p = 0) ∧
      ∀ p, F 1 p = F r p * Complex.exp (h p) := by
  classical
  let A : Set S3 := {p | F r p ≠ 0}
  let τ : unitInterval → ℝ := fun s => r + s * (1 - r)
  have hτ : ∀ s, τ s ∈ Icc r 1 := fun s =>
    ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have hτc : Continuous τ := by fun_prop
  have hA : Continuous fun q : unitInterval × A => (q.2 : S3) :=
    continuous_subtype_val.comp continuous_snd
  have h0 : ∀ (s : unitInterval) (a : A), F (τ s) a ≠ 0 := fun s a => by
    by_cases ha : (a : S3) ∈ K.carrier
    · rw [hK _ ha _ (hτ s)]
      exact a.2
    · exact hne _ ha _ (hτ s)
  let H : C(unitInterval × A, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨F (τ q.1) q.2 / F r q.2, div_ne_zero (h0 q.1 q.2) q.2.2⟩, by
      refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun q => q.2.2) _
      · exact hF.comp_continuous (f := fun q : unitInterval × A => (τ q.1, (q.2 : S3)))
          ((hτc.comp continuous_fst).prodMk hA) fun q => ⟨hτ q.1, q.2.2⟩
      · exact hF.comp_continuous (f := fun q : unitInterval × A => (r, (q.2 : S3)))
          (continuous_const.prodMk hA) fun q => ⟨⟨le_rfl, hr⟩, q.2.2⟩⟩
  have H0 : ∀ a, H (0, a) = ⟨Complex.exp ((0 : C(A, ℂ)) a), Complex.exp_ne_zero _⟩ := fun a =>
    Subtype.ext (by simp [H, τ, div_self a.2])
  let G := Complex.isCoveringMap_exp.liftHomotopy H 0 H0
  have hG : ∀ q, Complex.exp (G q) = F (τ q.1) q.2 / F r q.2 := fun q =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H 0 H0) q)
  have hG0 : ∀ a, G (0, a) = 0 := Complex.isCoveringMap_exp.liftHomotopy_zero H 0 H0
  let h : S3 → ℂ := fun p => if hp : p ∈ A then G (1, ⟨p, hp⟩) else 0
  have hh : ∀ a : A, h a = G (1, a) := fun a => dif_pos a.2
  refine ⟨h, ?_, fun p hp => ?_, fun p => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (G.continuous.comp (continuous_const.prodMk continuous_id)).congr fun a => (hh a).symm
  · by_cases ha : p ∈ A
    · rw [hh ⟨p, ha⟩, ← hG0 ⟨p, ha⟩]
      refine Complex.isCoveringMap_exp.const_of_comp (g := fun s => G (s, ⟨p, ha⟩))
        (G.continuous.comp (continuous_id.prodMk continuous_const)) (fun s s' => Subtype.ext ?_) 1 0
      show Complex.exp (G _) = Complex.exp (G _)
      rw [hG, hG, hK p hp _ (hτ s), hK p hp _ (hτ s')]
    · exact dif_neg ha
  · by_cases ha : p ∈ A
    · rw [hh ⟨p, ha⟩, hG, mul_div_cancel₀ _ ha]
      simp [τ]
    · have h0 : F r p = 0 := not_not.1 ha
      have hp : p ∈ K.carrier := by_contra fun hp => hne p hp r ⟨le_rfl, hr⟩ h0
      rw [hK p hp 1 ⟨hr, le_rfl⟩, h0, zero_mul]

/-- A positive multiple `t p` of a point `p` of the unit sphere has norm `t`. -/
theorem norm_smul_sphere (p : S3) {t : ℝ} (ht : 0 < t) : ‖t • (p : E4)‖ = t := by
  simp [norm_smul, abs_of_pos ht]

/-- The region of a diagram whose only ball is that of radius `r` about the origin is a shell. -/
theorem mem_region_iff {K : SphereLink} {D : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ}
    (hr : 0 < r) (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = r • p) (y : E4) :
    y ∈ diagramRegion D ↔ ‖y‖ ∈ Icc r 1 := by
  have hin : (D.ball ()).toFun '' Metric.ball 0 1 = Metric.ball 0 r := by
    rw [image_congr fun p hp => hb p (ball_subset_closedBall hp), image_smul,
      smul_unitBall hr.ne', Real.norm_of_nonneg hr.le]
  rw [diagramRegion, mem_sdiff, mem_closedBall_zero_iff, mem_iUnion, not_exists, mem_Icc]
  exact ⟨fun h => ⟨by simpa [hin] using h.2 (), h.1⟩, fun h => ⟨h.2, fun _ => by
    simpa [hin] using h.1⟩⟩

/-- **A radial diagram has the relation of equality.** -/
theorem fits_radial {K : SphereLink} {D : Lasagna.Diagram (fun _ : Unit => K) K}
    (hD : D.IsRadial) (x : Unit → State K) (c : State K) : Fits D x c ↔ x () = c := by
  obtain ⟨r, hr0, hr1, hb, hc, -⟩ := hD
  have hR := mem_region_iff hr0 hb
  have hS : ∀ (p : S3), ∀ t ∈ Icc r 1, t • (p : E4) ∈ D.surface.carrier ↔ p ∈ K.carrier :=
    fun p t ht => by
      have ht0 := hr0.trans_le ht.1
      refine ⟨fun h => ?_, fun h => hc.symm.subset ⟨p, h, t, ht, rfl⟩⟩
      obtain ⟨q, hq, s, hs, e⟩ := hc.subset h
      have := congrArg direction e
      rw [direction_smul ht0, direction_smul (hr0.trans_le hs.1)] at this
      rwa [this]
  constructor
  · rintro ⟨Φ, hx, rfl⟩
    rw [← hx ()]
    refine Quotient.sound ?_
    have hcon : ∀ p ∈ K.carrier, ∀ t ∈ Icc r 1, Φ.1 (t • (p : E4)) = Φ.1 (r • (p : E4)) :=
      fun p hp t ht => isPreconnected_Icc.constant_of_mapsTo
        (f := fun t : ℝ => Φ.1 (t • (p : E4))) (T := {0, 1}) (Set.toFinite _).isDiscrete
        (Φ.2.continuousOn.comp (by fun_prop) fun t ht => (hS p t ht).2 hp)
        (fun t ht => Φ.2.eq_zero_or_eq_one _ ((hS p t ht).2 hp)) ht ⟨le_rfl, hr1.le⟩
    have hmem : ∀ (p : S3), ∀ t ∈ Icc r 1, t • (p : E4) ∈ diagramRegion D := fun p t ht =>
      (hR _).2 (by rwa [norm_smul_sphere p (hr0.trans_le ht.1)])
    have hne : ∀ p ∉ K.carrier, ∀ t ∈ Icc r 1, Φ.1 (t • (p : E4)) ≠ 0 := fun p hp t ht h0 =>
      hp ((hS p t ht).1 (Φ.2.mem_of_eq_zero _ (hmem p t ht) h0))
    obtain ⟨h, hh, h0, e⟩ := exists_exp_of_homotopy (F := fun t p => Φ.1 (t • (p : E4))) hr1.le
      hcon hne (Φ.2.continuousOn_ne.comp (f := fun q : ℝ × S3 => q.1 • (q.2 : E4)) (by fun_prop)
        fun q hq => ⟨hmem _ _ hq.1, fun h0 => by
          by_cases hp : q.2 ∈ K.carrier
          · exact hq.2 ((hcon _ hp _ hq.1).symm.trans h0)
          · exact hne _ hp _ hq.1 h0⟩)
    have hi : ∀ p, (inner () Φ).1 p = Φ.1 (r • (p : E4)) := fun p =>
      congrArg Φ.1 (hb _ (sphere_subset_closedBall p.2))
    refine ⟨h, ?_, h0, fun p => ?_⟩
    · simpa only [hi] using hh
    · rw [hi, ← e, one_smul]
      rfl
  · intro h
    obtain ⟨φ, rfl⟩ := Quotient.exists_rep c
    have hne : ∀ y ∈ diagramRegion D, y ≠ 0 := fun y hy =>
      norm_ne_zero_iff.1 (hr0.trans_le ((hR y).1 hy).1).ne'
    let Φ : DiagramPhase D := ⟨fun y => φ.1 (direction y), φ.2.comp
      (continuousOn_direction.mono hne) (fun _ _ => mem_univ _) (fun y hy => by
        rw [← hS _ _ ((hR y).1 hy), norm_smul_direction (hne y hy)])
      (carrier_subset_diagramRegion D)⟩
    refine ⟨Φ, fun _ => h ▸ congrArg (Quotient.mk _) (Subtype.ext (funext fun p => ?_)),
      congrArg (Quotient.mk _) (Subtype.ext (funext fun p => ?_))⟩
    · exact congrArg φ.1 ((congrArg direction (hb _ (sphere_subset_closedBall p.2))).trans
        (direction_smul hr0 p))
    · exact congrArg φ.1 ((congrArg direction (one_smul ℝ (p : E4)).symm).trans
        (direction_smul one_pos p))

/-! ### Insertions -/

/-- A function that is continuous on the parts of a set in two closed sets that cover it is
continuous on the set. -/
theorem continuousOn_of_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {Z A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hZ : Z ⊆ A ∪ B)
    (fA : ContinuousOn f (Z ∩ A)) (fB : ContinuousOn f (Z ∩ B)) : ContinuousOn f Z := by
  have h : ∀ {C : Set X}, IsClosed C → ContinuousOn f (Z ∩ C) → ∀ x ∈ Z,
      ContinuousWithinAt f (Z ∩ C) x := fun {C} hC fC x hx => by
    by_cases hxC : x ∈ C
    · exact fC x ⟨hx, hxC⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        hxC (closure_minimal inter_subset_right hC hc)
  intro x hx
  have := (h hA fA x hx).union (h hB fB x hx)
  rwa [← inter_union_distrib_left, inter_eq_left.2 hZ] at this

/-- **Tietze extension** in a subset of a metric space. -/
theorem exists_continuousOn_eqOn {M : Type*} [MetricSpace M] {U C : Set M} (hC : IsClosed C)
    {q : M → ℂ} (hq : ContinuousOn q (U ∩ C)) :
    ∃ k : M → ℂ, ContinuousOn k U ∧ EqOn k q (U ∩ C) ∧ ∀ y ∉ U, k y = 0 := by
  classical
  let s : Set U := Subtype.val ⁻¹' C
  let j : s → M := fun x => x.1.1
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hC.preimage continuous_subtype_val)
    (⟨fun x => q (j x), hq.comp_continuous hj fun x => ⟨x.1.2, x.2⟩⟩ : C(s, ℂ))
  let k : M → ℂ := fun y => if h : y ∈ U then g ⟨y, h⟩ else 0
  have hk : ∀ a : U, k a = g a := fun a => dif_pos a.2
  refine ⟨k, ?_, fun y hy => (hk ⟨y, hy.1⟩).trans (DFunLike.congr_fun hg ⟨⟨y, hy.1⟩, hy.2⟩),
    fun y hy => dif_neg hy⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun a => (hk a).symm

/-- **A phase can be changed to any equivalent one on the unit sphere**, by one that is equivalent
on the inner spheres. -/
theorem exists_outer_eq {D : Lasagna.Diagram L T} (Φ : DiagramPhase D) {φ : Phase T}
    (h : outer Φ ≈ φ) : ∃ Ψ : DiagramPhase D, outer Ψ = φ ∧ ∀ i, inner i Φ ≈ inner i Ψ := by
  obtain ⟨k, hk, hk0, e⟩ := h
  set S := D.surface.carrier with hS
  have hSc : IsClosed S := (isCompact_iff_compactSpace.2
    (FloerLinks.ColouringTheory.compactSpace_carrier D.surface).1).isClosed
  have hdir : ∀ p : S3, direction p = p := fun p => by
    simpa using direction_smul one_pos p
  let U : Set E4 := {y | y ∈ diagramRegion D ∧ Φ.1 y ≠ 0}
  let q : E4 → ℂ := fun y => if ‖y‖ = 1 then k (direction y) else 0
  have hqS : ∀ y ∈ S, q y = 0 := fun y hy => by
    by_cases h1 : ‖y‖ = 1
    · refine (if_pos h1).trans (hk0 _ ?_)
      rw [← mem_carrier_iff D, show y = ((⟨y, mem_sphere_zero_iff_norm.2 h1⟩ : S3) : E4) from rfl,
        hdir]
      exact hy
    · exact if_neg h1
  have hq1 : ∀ p : S3, q p = k p := fun p => by
    rw [show q p = k (direction p) from if_pos (mem_sphere_zero_iff_norm.1 p.2), hdir]
  have hqc : ContinuousOn q (U ∩ (sphere 0 1 ∪ S)) := by
    refine continuousOn_of_cover isClosed_sphere hSc inter_subset_right
      ((hk.comp (continuousOn_direction.mono fun y hy => ?_) fun y hy => ?_).congr
        fun y hy => if_pos (mem_sphere_zero_iff_norm.1 hy.2))
      (continuousOn_const.congr fun y hy => hqS y hy.2)
    · exact norm_ne_zero_iff.1 (mem_sphere_zero_iff_norm.1 hy.2 ▸ one_ne_zero)
    · lift y to S3 using hy.2
      show Φ.1 (direction y) ≠ 0
      rw [hdir]
      exact hy.1.1.2
  obtain ⟨K, hK, hKq, hK0⟩ := exists_continuousOn_eqOn (isClosed_sphere.union hSc) hqc
  have hKS : ∀ y ∈ S, K y = 0 := fun y hy => by
    by_cases hU : y ∈ U
    · exact (hKq ⟨hU, Or.inr hy⟩).trans (hqS y hy)
    · exact hK0 y hU
  have hK1 : ∀ p : S3, Φ.1 p ≠ 0 → K p = k p := fun p hp =>
    (hKq ⟨⟨sphere_subset_region D p, hp⟩, Or.inl p.2⟩).trans (hq1 p)
  let Ψ : E4 → ℂ := fun y => Φ.1 y * Complex.exp (K y)
  have hΨ : ∀ y, Ψ y = 0 ↔ Φ.1 y = 0 := fun y => by simp [Ψ, Complex.exp_ne_zero]
  have hΨS : EqOn Ψ Φ.1 S := fun y hy => by simp [Ψ, hKS y hy]
  refine ⟨⟨Ψ, fun y hy h0 => Φ.2.mem_of_eq_zero y hy ((hΨ y).1 h0), fun y hy => by
    rw [hΨS hy]
    exact Φ.2.eq_zero_or_eq_one y hy, Φ.2.continuousOn.congr hΨS, ?_⟩,
    Subtype.ext (funext fun p => ?_), fun i => ⟨fun p => K ((D.ball i).sphereMap p), ?_,
      fun p hp => hKS _ ((sphereMap_mem_carrier_iff D i p).2 hp), fun p => rfl⟩⟩
  · refine (Φ.2.continuousOn_ne.mul (Complex.continuous_exp.comp_continuousOn hK)).mono
      fun y hy => ⟨hy.1, fun h0 => hy.2 ((hΨ y).2 h0)⟩
  · show Φ.1 p * Complex.exp (K p) = φ.1 p
    rw [e]
    by_cases hp : Φ.1 p = 0
    · show _ = Φ.1 p * _
      rw [hp, zero_mul, zero_mul]
    · rw [hK1 p hp]
      rfl
  · exact hK.comp (FloerLinks.ColouringTheory.continuous_sphereMap _).continuousOn
      fun p hp => ⟨sphereMap_mem_region D i p, hp⟩

/-- The region of a diagram is compact. -/
theorem isCompact_region (D : Lasagna.Diagram L T) : IsCompact (diagramRegion D) :=
  (isCompact_closedBall 0 1).diff (isOpen_iUnion fun i => (D.ball i).isOpen_image_ball)

section

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

/-- The region of an insertion is covered by those of the two diagrams. -/
theorem region_subset (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) :
    diagramRegion D ⊆ (D₂.ball none).toFun '' diagramRegion D₁ ∪ diagramRegion D₂ := by
  intro y hy
  by_cases h2 : y ∈ diagramRegion D₂
  · exact Or.inr h2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun hn => h2 ⟨hy.1, hn⟩)
    rcases i with _ | j
    · obtain ⟨z, hz, rfl⟩ := hi
      refine Or.inl ⟨z, ⟨ball_subset_closedBall hz, fun hn => ?_⟩, rfl⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hn
      exact hy.2 (mem_iUnion.2 ⟨.inl i, p, hp, h.1 i p (ball_subset_closedBall hp)⟩)
    · obtain ⟨p, hp, rfl⟩ := hi
      exact (hy.2 (mem_iUnion.2 ⟨.inr j, p, hp, h.2.1 j p (ball_subset_closedBall hp)⟩)).elim

/-- **Phases that agree on the common sphere are glued.** -/
theorem exists_glued (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (Φ₁ : DiagramPhase D₁) (Φ₂ : DiagramPhase D₂)
    (he : ∀ p : S3, Φ₁.1 p = Φ₂.1 ((D₂.ball none).sphereMap p)) :
    ∃ Φ : DiagramPhase D, (∀ y ∈ diagramRegion D₁, Φ.1 ((D₂.ball none).toFun y) = Φ₁.1 y) ∧
      ∀ y ∈ diagramRegion D₂, Φ.1 y = Φ₂.1 y := by
  classical
  obtain ⟨U, V, f, -, hUc, -, hVU, hφ, hf, hfφ, -⟩ := exists_ballInverse (D₂.ball none)
  set φ := (D₂.ball none).toFun
  have hcl : ∀ y ∈ diagramRegion D₁, y ∈ U := fun y hy => hUc hy.1
  let A : Set E4 := φ '' diagramRegion D₁
  have hA : IsClosed A := ((isCompact_region D₁).image_of_continuousOn
    (hφ.continuousOn.mono hcl)).isClosed
  have hfA : ContinuousOn f A := hf.continuousOn.mono (by
    rw [hVU]
    exact image_mono hcl)
  let Φ : E4 → ℂ := fun y => if y ∈ A then Φ₁.1 (f y) else Φ₂.1 y
  have hΦ₁ : ∀ y ∈ diagramRegion D₁, Φ (φ y) = Φ₁.1 y := fun y hy => by
    rw [show Φ (φ y) = Φ₁.1 (f (φ y)) from if_pos ⟨y, hy, rfl⟩, hfφ y (hcl y hy)]
  have hΦ₂ : ∀ y ∈ diagramRegion D₂, Φ y = Φ₂.1 y := fun y hy => by
    by_cases hyA : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hyA
      have h1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz.1) (not_lt.1 fun hlt =>
        hy.2 (mem_iUnion.2 ⟨none, z, mem_ball_zero_iff.2 hlt, rfl⟩))
      exact (hΦ₁ z hz).trans (he ⟨z, mem_sphere_zero_iff_norm.2 h1⟩)
    · exact if_neg hyA
  have hcont : ∀ Z ⊆ diagramRegion D, ContinuousOn Φ₁.1 {y | y ∈ diagramRegion D₁ ∧ φ y ∈ Z} →
      ContinuousOn Φ₂.1 (Z ∩ diagramRegion D₂) → ContinuousOn Φ Z := fun Z hZ h1 h2 => by
    refine continuousOn_of_cover hA (isCompact_region D₂).isClosed (hZ.trans (region_subset h))
      ((h1.comp (hfA.mono inter_subset_right) ?_).congr fun y hy => if_pos hy.2)
      (h2.congr fun y hy => hΦ₂ y hy.2)
    rintro _ ⟨hy, z, hz, rfl⟩
    rw [mem_ofPred_eq, hfφ z (hcl z hz)]
    exact ⟨hz, hy⟩
  refine ⟨⟨Φ, fun y hy h0 => ?_, fun y hy => ?_, ?_, ?_⟩, hΦ₁, hΦ₂⟩
  · obtain ⟨z, hz, rfl⟩ | hy2 := region_subset h hy
    · exact (mem_insertion_iff h hz.1).2 (Φ₁.2.mem_of_eq_zero z hz ((hΦ₁ z hz).symm.trans h0))
    · exact (mem_insertion_iff_of_mem_region h hy2).2
        (Φ₂.2.mem_of_eq_zero y hy2 ((hΦ₂ y hy2).symm.trans h0))
  · obtain ⟨z, hz, rfl⟩ | hy2 := region_subset h (carrier_subset_diagramRegion D hy)
    · rw [hΦ₁ z hz]
      exact Φ₁.2.eq_zero_or_eq_one z ((mem_insertion_iff h hz.1).1 hy)
    · rw [hΦ₂ y hy2]
      exact Φ₂.2.eq_zero_or_eq_one y ((mem_insertion_iff_of_mem_region h hy2).1 hy)
  · exact hcont _ (carrier_subset_diagramRegion D)
      (Φ₁.2.continuousOn.mono fun y hy => (mem_insertion_iff h hy.1.1).1 hy.2)
      (Φ₂.2.continuousOn.mono fun y hy => (mem_insertion_iff_of_mem_region h hy.2).1 hy.1)
  · exact hcont _ (fun y hy => hy.1)
      (Φ₁.2.continuousOn_ne.mono fun y hy => ⟨hy.1, fun h0 => hy.2.2 ((hΦ₁ y hy.1).trans h0)⟩)
      (Φ₂.2.continuousOn_ne.mono fun y hy => ⟨hy.2, fun h0 => hy.1.2 ((hΦ₂ y hy.2).trans h0)⟩)

/-- **An insertion has the composite relation.** -/
theorem fits_insertion_iff (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (x : ∀ i, State (Sum.elim L₁ L₂ i)) (c : State T) :
    Fits D x c ↔ ∃ z, Fits D₁ (fun i => x (.inl i)) z ∧
      Fits D₂ (fun i : Option ι₂ => match i with
        | none => z
        | some j => x (.inr j)) c := by
  have hl : ∀ (Φ : DiagramPhase D) (Φ₁ : DiagramPhase D₁),
      (∀ y ∈ diagramRegion D₁, Φ.1 ((D₂.ball none).toFun y) = Φ₁.1 y) → ∀ i,
      inner (.inl i) Φ = inner i Φ₁ := fun Φ Φ₁ h₁ i => Subtype.ext (funext fun p =>
    (congrArg Φ.1 (h.1 i p (sphere_subset_closedBall p.2))).trans
      (h₁ _ (sphereMap_mem_region D₁ i p)))
  have hr : ∀ (Φ : DiagramPhase D) (Φ₂ : DiagramPhase D₂),
      (∀ y ∈ diagramRegion D₂, Φ.1 y = Φ₂.1 y) →
      (∀ i, inner (.inr i) Φ = inner (some i) Φ₂) ∧ outer Φ = outer Φ₂ := fun Φ Φ₂ h₂ =>
    ⟨fun i => Subtype.ext (funext fun p =>
      (congrArg Φ.1 (h.2.1 i p (sphere_subset_closedBall p.2))).trans
        (h₂ _ (sphereMap_mem_region D₂ (some i) p))),
      Subtype.ext (funext fun p => h₂ _ (sphere_subset_region D₂ p))⟩
  constructor
  · rintro ⟨Φ, hx, rfl⟩
    let Φ₁ : DiagramPhase D₁ := ⟨fun y => Φ.1 ((D₂.ball none).toFun y), Φ.2.comp (by
      obtain ⟨U, -, hUc, hb, -⟩ := (D₂.ball none).exists_open'
      exact hb.continuousOn.mono fun y hy => hUc hy.1) (fun y hy => mem_region_inner h hy)
      (fun y hy => mem_insertion_iff h hy.1) (carrier_subset_diagramRegion D₁)⟩
    let Φ₂ : DiagramPhase D₂ := ⟨Φ.1, Φ.2.comp (j := id) continuousOn_id
      (fun y hy => region_subset_insertion h hy)
      (fun y hy => mem_insertion_iff_of_mem_region h hy) (carrier_subset_diagramRegion D₂)⟩
    obtain ⟨hr₁, hr₂⟩ := hr Φ Φ₂ fun _ _ => rfl
    refine ⟨⟦outer Φ₁⟧, ⟨Φ₁, fun i => ?_, rfl⟩, Φ₂, fun i => ?_, congrArg _ hr₂.symm⟩
    · rw [← hl Φ Φ₁ fun _ _ => rfl]
      exact hx (.inl i)
    · rcases i with _ | i
      · rfl
      · exact (congrArg (Quotient.mk _) (hr₁ i).symm).trans (hx (.inr i))
  · rintro ⟨z, ⟨Φ₁, hx₁, h₁⟩, Φ₂, hx₂, rfl⟩
    obtain ⟨Ψ₁, ho, hi⟩ := exists_outer_eq Φ₁ (φ := inner none Φ₂)
      (Quotient.exact (h₁.trans (hx₂ none).symm))
    obtain ⟨Φ, hΦ₁, hΦ₂⟩ := exists_glued h Ψ₁ Φ₂ fun p => congrFun (congrArg Subtype.val ho) p
    obtain ⟨hr₁, hr₂⟩ := hr Φ Φ₂ hΦ₂
    refine ⟨Φ, fun i => ?_, congrArg _ hr₂⟩
    rcases i with i | i
    · exact (congrArg (Quotient.mk _) (hl Φ Ψ₁ hΦ₁ i)).trans
        ((Quotient.sound (hi i)).symm.trans (hx₁ i))
    · exact (congrArg (Quotient.mk _) (hr₁ i)).trans (hx₂ (some i))

end

/-- **The lasagna algebra of phases, as states and relations.** -/
def relations : StateRelations where
  State := State
  move g _ _ h := (pull g (image_carrier_of_isMappedTo h)).symm
  move_refl' h x := by
    obtain ⟨φ, rfl⟩ := Quotient.exists_rep x
    rfl
  move_trans' h h' h'' x := by
    obtain ⟨φ, rfl⟩ := Quotient.exists_rep x
    rfl
  Fits := Fits
  fits_isotopic' h x c := by
    obtain ⟨f, hf⟩ := exists_carries_of_isIsotopicRel h
    rw [fits_iff_of_carries hf, pull_refl]
    exact iff_of_eq (congrArg (Fits _ · c) (funext fun i => pull_refl _ (x i)))
  fits_natural' hG hf hB h₀ hg₀ hT x c := by
    rw [fits_iff_of_carries (Carries.of_isCarriedTo hG hf hB h₀ hg₀ hT), Equiv.apply_symm_apply]
    rfl
  fits_radial' hD x c := fits_radial hD x c
  fits_comp' h x c := fits_insertion_iff h x c

/-- **The lasagna algebra of phases**, for `N = 1`. -/
def phaseTheory (R : Type) [CommRing R] : Theory.{0} R 1 := relations.theory R

end PhaseTheory

end FurtherNotions

end

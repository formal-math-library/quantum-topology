import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Tubes
import Canon.Published2.SolidTori.OpenFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Families of open solid tori in space

The proofs use finite families of disjoint smoothly embedded solid tori `S¹ × D` in a space of
dimension three, where `D` is the open unit disc.  They are the finite families of open solid tori
in the official sense that are smooth immersions.  The official solid tori are parametrised by
`S¹ × ℂ`, and the disc is identified with the plane by the usual radial map.

## Main result

* `Published2.Links.OpenTubes.isOpenTubes_iff`
-/

open Metric Set Function Topology SkeinStructure.NullType
open scoped ContDiff

noncomputable section

namespace Published2.Links.OpenTubes

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ι → ℝ × ℂ → E}

/-- The angle and the point of the unit disc for an angle and a point of the plane. -/
def toDisc (p : ℝ × ℂ) : ℝ × ℂ := (p.1, (Homeomorph.unitBall p.2 : ℂ))

theorem isOpenEmbedding_toDisc : IsOpenEmbedding toDisc :=
  IsOpenEmbedding.id.prodMap (isOpen_ball.isOpenEmbedding_subtypeVal.comp
    (Homeomorph.unitBall (E := ℂ)).isOpenEmbedding)

theorem toDisc_mem (p : ℝ × ℂ) : toDisc p ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
  ⟨mem_univ _, (Homeomorph.unitBall p.2).2⟩

/-- A smooth immersion of the solid torus into a space of dimension three is open. -/
theorem isOpenMap_comp_toDisc (hE : Module.finrank ℝ E = 3) (h : IsOpenTubes μ) (x : ι) :
    IsOpenMap (μ x ∘ toDisc) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine isOpenMap_iff_nhds_le.2 fun p => ?_
  have hs : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ∈ 𝓝 (toDisc p) :=
    (isOpen_univ.prod isOpen_ball).mem_nhds (toDisc_mem p)
  have hd : HasStrictFDerivAt (μ x) (fderiv ℝ (μ x) (toDisc p)) (toDisc p) :=
    ((h.contDiffOn x).contDiffAt hs).hasStrictFDerivAt (by simp)
  have hr : Surjective (fderiv ℝ (μ x) (toDisc p)) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (μ x) (toDisc p)).toLinearMap) ?_).1 (h.fderiv_injective x _ (toDisc_mem p))
    rw [hE, Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  rw [← Filter.map_map, isOpenEmbedding_toDisc.map_nhds_eq]
  exact (hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hr)).ge

/-- Two angles are the same point of the circle exactly when their exponentials agree. -/
theorem circleExp_eq_iff (s t : ℝ) :
    Circle.exp s = Circle.exp t ↔
      Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Circle.ext_iff, Circle.coe_exp, Circle.coe_exp]

/-- The covering of `S¹ × ℂ` by the angles and the points of the plane. -/
theorem isOpenQuotientMap_exp :
    IsOpenQuotientMap (Prod.map Circle.exp id : ℝ × ℂ → Circle × ℂ) :=
  IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
    isLocalHomeomorph_circleExp.isOpenMap⟩ .id

/-- **Families of open solid tori in space.**  In a space of dimension three, maps `μ x` of an angle
and a point of the open unit disc form a family of open solid tori of the proofs exactly when there
are finitely many, they are smooth immersions, and they come from an official family of open solid
tori, which is parametrised by `S¹ × ℂ`, when the disc is identified with the plane by the radial
map. -/
theorem isOpenTubes_iff (hE : Module.finrank ℝ E = 3) :
    IsOpenTubes μ ↔ Finite ι ∧ (∀ x, ContDiffOn ℝ ∞ (μ x) (univ ×ˢ ball (0 : ℂ) 1)) ∧
      (∀ x, ∀ p ∈ univ ×ˢ ball (0 : ℂ) 1, Injective (fderiv ℝ (μ x) p)) ∧
      ∃ T : ι → Circle × ℂ → E, SolidTori.IsOpenFamily T ∧
        ∀ x (θ : ℝ) w, μ x (θ, Homeomorph.unitBall w) = T x (Circle.exp θ, w) := by
  refine ⟨fun h => ⟨h.finite, h.contDiffOn, h.fderiv_injective, ?_⟩,
    fun ⟨h₁, h₂, h₃, T, hT, hμ⟩ => ⟨h₁, h₂, h₃, ?_⟩⟩
  · have key (x x' : ι) (p p' : ℝ × ℂ) : μ x (toDisc p) = μ x' (toDisc p') ↔
        x = x' ∧ p.2 = p'.2 ∧ Circle.exp p.1 = Circle.exp p'.1 := by
      rw [h.eq_iff x x' _ (toDisc_mem p) _ (toDisc_mem p'), circleExp_eq_iff]
      simp only [toDisc, Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]
    let T (x : ι) (q : Circle × ℂ) : E := μ x (toDisc (Complex.arg q.1, q.2))
    have hT (x : ι) : T x ∘ Prod.map Circle.exp id = μ x ∘ toDisc :=
      funext fun p => (key x x _ _).2 ⟨rfl, rfl, Circle.exp_arg _⟩
    have hi (x x' : ι) (q q' : Circle × ℂ) (hq : T x q = T x' q') : x = x' ∧ q = q' := by
      obtain ⟨h₁, h₂, h₃⟩ := (key x x' _ _).1 hq
      rw [Circle.exp_arg, Circle.exp_arg] at h₃
      exact ⟨h₁, Prod.ext h₃ h₂⟩
    refine ⟨T, ⟨fun x => .of_continuous_injective_isOpenMap ?_ (fun q q' hq => (hi x x q q' hq).2)
      ?_, fun x x' hx => Set.disjoint_left.2 ?_⟩, fun x θ w => (congrFun (hT x) (θ, w)).symm⟩
    · rw [isOpenQuotientMap_exp.isQuotientMap.continuous_iff, hT]
      exact (h.contDiffOn x).continuousOn.comp_continuous isOpenEmbedding_toDisc.continuous
        toDisc_mem
    · rw [isOpenQuotientMap_exp.isOpenMap_iff, hT]
      exact isOpenMap_comp_toDisc hE h x
    · rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
      exact hx (hi x' x q' q hq).1.symm
  · rintro x x' ⟨s, z⟩ ⟨-, hz⟩ ⟨s', z'⟩ ⟨-, hz'⟩
    obtain ⟨w, hw⟩ := (Homeomorph.unitBall (E := ℂ)).surjective ⟨z, hz⟩
    obtain ⟨w', hw'⟩ := (Homeomorph.unitBall (E := ℂ)).surjective ⟨z', hz'⟩
    obtain rfl : (Homeomorph.unitBall w : ℂ) = z := congrArg Subtype.val hw
    obtain rfl : (Homeomorph.unitBall w' : ℂ) = z' := congrArg Subtype.val hw'
    rw [hμ, hμ, ← circleExp_eq_iff, Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro he
      obtain rfl : x = x' := by
        by_contra hx
        exact Set.disjoint_left.1 (hT.disjoint hx) ⟨_, rfl⟩ ⟨_, he.symm⟩
      have := (hT.isOpenEmbedding x).injective he
      exact ⟨rfl, congrArg Prod.snd this, congrArg Prod.fst this⟩
    · rintro ⟨rfl, rfl, h⟩
      rw [h]

end Published2.Links.OpenTubes

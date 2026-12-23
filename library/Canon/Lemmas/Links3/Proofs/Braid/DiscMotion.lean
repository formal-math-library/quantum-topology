import Canon.Lemmas.Braid.DiscMotion.BraidHom
import Canon.Published3.Braid.DiscMotion

/-!
# Motions of the punctures of the disc

The configurations `Braid.DiscConf n` of `n` points of the open unit disc are those of the official
configuration space. The rotation paths are the official half turns, and the mapping class of a path
of configurations is the official mapping class of the motion.

## Main results

* `rotPath_eq`: rotation paths.
* `isMotionClass_iff`: mapping classes of paths.
* `stdMotionClass_eq`: mapping classes of homotopy classes of paths.
-/

open Metric

namespace Published3.Links.DiscMotion

variable {n : ℕ}

/-- The two spaces of configurations of `n` points of the open unit disc. -/
def confHomeo (n : ℕ) :
    TopCat.configurationSpace (Fin n) (ball (0 : ℂ) 1) ≃ₜ Braid.DiscConf n where
  toFun x :=
    ⟨fun k => x.1 k, Subtype.val_injective.comp x.2, fun k => mem_ball_zero_iff.1 (x.1 k).2⟩
  invFun c := ⟨fun k => ⟨c.1 k, mem_ball_zero_iff.2 (c.2.2 k)⟩,
    fun _ _ h => c.2.1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k => continuous_subtype_val.comp
    ((continuous_apply k).comp continuous_induced_dom)) _
  continuous_invFun := continuous_induced_rng.2 (continuous_pi fun k =>
    Continuous.subtype_mk ((continuous_apply k).comp continuous_subtype_val) _)

/-- The angle of a half turn belongs to the twist of the disc about the midpoint. -/
theorem turned_eq_rotate (i : Fin (n - 1)) (θ : ℝ) (j : Fin n) :
    turned i θ j = DiscTwist.rotate (Braid.standardMid n i) (2 / (n + 1)) θ
      (Braid.standardCoord n j) := by
  have hn : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  by_cases h : j.val = i ∨ j.val = i + 1
  · rw [turned, if_pos h, DiscTwist.rotate_of_le_half hn, mul_comm]
    have h1 : |2 * ((j : ℝ) - i) - 1| = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    rw [Braid.norm_standardCoord_sub_standardMid, h1, div_div, mul_comm, ← div_div]
    norm_num
  · rw [turned, if_neg h, Braid.rotate_standardCoord_of_ne n (fun e => h (.inl e))
      (fun e => h (.inr e)) hn (Braid.two_div_le_three_div n)]

/-- **Half turns.** A rotation path passes through the same configurations as the official half
turn. -/
theorem rotPath_eq (i : Fin (n - 1)) (b : Bool) (σ : Equiv.Perm (Fin n)) (t : unitInterval) :
    Braid.rotPath n i b σ t = confHomeo n (halfTurn i b σ t) := by
  refine Subtype.ext (funext fun k => ?_)
  refine Eq.trans ?_ (turned_eq_rotate i _ (σ k)).symm
  rw [Braid.rotPath_apply, Braid.rotPoint]
  cases b <;> simp

variable {P : Finset (ball (0 : ℂ) 1)}
  {x y : TopCat.configurationSpace (Fin n) (ball (0 : ℂ) 1)}

/-- A configuration of the punctures, in the plane. -/
theorem range_confHomeo (h : Set.range x.1 = P) :
    Set.range (confHomeo n x).1 = Braid.punctures P := by
  rw [Braid.punctures, ← h, ← Set.range_comp]
  rfl

/-- **Mapping classes of motions.** The mapping class of a path of configurations of the punctures
is the only official mapping class of the motion. -/
theorem isMotionClass_iff (hx : Set.range x.1 = P) (hy : Set.range y.1 = P) (γ : Path x y)
    (φ : Braid.DiscBraidGroup P) :
    IsMotionClass γ φ ↔ Braid.motionClass (range_confHomeo hx) (range_confHomeo hy)
      (γ.map (confHomeo n).continuous) = φ := by
  constructor
  · rintro ⟨-, F, h, hF, hF0, hFγ, hF1, rfl⟩
    have hf : Braid.Follows (fun t => (F t).1) (γ.map (confHomeo n).continuous) := by
      refine ⟨⟨hF, fun z => by rw [hF0]; rfl, fun t => (F t).2.1⟩, fun t k z hz => ?_⟩
      obtain rfl : Set.inclusion ball_subset_closedBall (x.1 k) = z := Subtype.ext hz.symm
      exact hFγ t k
    exact (Braid.motionClass_eq_of_follows _ _ hf).trans (congrArg _ (Subtype.ext hF1))
  · rintro rfl
    obtain ⟨φ, hφ⟩ := Braid.exists_follows (γ.map (confHomeo n).continuous)
    exact ⟨hx, fun t => ⟨φ t, hφ.1.boundary t, fun z => by simp [Braid.punctures]⟩,
      ⟨φ 1, hφ.mem_discHomeoGroup (range_confHomeo hx) (range_confHomeo hy)⟩, hφ.1.continuous,
      Subtype.ext (Homeomorph.ext hφ.1.zero), fun t k => hφ.2 t k _ rfl, rfl,
      (Braid.motionClass_eq_of_follows _ _ hφ).symm⟩

/-- The points of a standard configuration are the standard punctures. -/
theorem range_standardConfig (σ : Equiv.Perm (Fin n)) :
    Set.range (standardConfig σ).1 = Braid.standardPunctures n := by
  refine Set.image_injective.2 Subtype.val_injective ?_
  rw [← Set.range_comp]
  exact Braid.range_stdConf n σ

/-- **Mapping classes of homotopy classes** of paths between standard configurations. -/
theorem stdMotionClass_eq {σ τ : Equiv.Perm (Fin n)}
    (q : Path.Homotopic.Quotient (standardConfig σ) (standardConfig τ)) :
    Braid.stdMotionClass n σ τ (q.map ⟨confHomeo n, (confHomeo n).continuous⟩) = motionClass q := by
  induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
  have key : ∀ γ' : Path (standardConfig σ) (standardConfig τ),
      Path.Homotopic.Quotient.mk γ' = Path.Homotopic.Quotient.mk γ → ∀ φ, IsMotionClass γ' φ ↔
        Braid.stdMotionClass n σ τ ((Path.Homotopic.Quotient.mk γ).map
          ⟨confHomeo n, (confHomeo n).continuous⟩) = φ := fun γ' h φ => by
    rw [← h, isMotionClass_iff (range_standardConfig σ) (range_standardConfig τ)]
    rfl
  obtain ⟨γ', h, hγ'⟩ := Classical.epsilon_spec (p := fun φ => ∃ γ', Path.Homotopic.Quotient.mk γ' =
    Path.Homotopic.Quotient.mk γ ∧ IsMotionClass γ' φ) ⟨_, γ, rfl, (key γ rfl _).2 rfl⟩
  exact (key γ' h _).1 hγ'

end Published3.Links.DiscMotion

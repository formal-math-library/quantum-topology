/-
Maps of the circle and closed curves.
-/
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Maps of the circle and closed curves

A map of the circle is read on the line as a closed curve of period `1`.  Homotopies of maps give
free homotopies of curves, and a curve that is freely homotopic to a point comes from a
null-homotopic map.

## Main results

* `InstantonKnot.loopHomotopic_of_homotopic`, `InstantonKnot.loopHomotopic_circle`: homotopic maps.
* `InstantonKnot.nullhomotopic_of_loopHomotopic`: maps of the circle that are null-homotopic.
* `InstantonKnot.exists_sign_loopHomotopic_circle`: homeomorphisms of the circle.
-/

open Set Function Topology
open scoped unitInterval
open Surface (LoopHomotopic)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The images of a closed curve under homotopic maps are freely homotopic. -/
theorem loopHomotopic_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) {γ : ℝ → X}
    (hγ : Continuous γ) (hp : Periodic γ 1) : LoopHomotopic (f ∘ γ) (g ∘ γ) := by
  obtain ⟨H⟩ := h
  refine ⟨fun q => H (projIcc 0 1 zero_le_one q.1, γ q.2), H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (hγ.comp continuous_snd)), fun t => ?_,
    fun t => ?_, fun s t => congrArg (fun x => H (_, x)) (hp t)⟩
  · simp [projIcc_left]
  · simp [projIcc_right]

/-- Homotopic maps of the circle, read on the line, are freely homotopic. -/
theorem loopHomotopic_circle {c c' : C(Circle, X)} (h : c.Homotopic c') :
    LoopHomotopic (fun t => c (Circle.exp (2 * Real.pi * t)))
      fun t => c' (Circle.exp (2 * Real.pi * t)) :=
  loopHomotopic_of_homotopic h (by fun_prop) fun t => by
    simp [mul_add, Circle.exp_add, Circle.exp_two_pi]

/-- A map of the circle that, read on the line, is freely homotopic to a point is null-homotopic. -/
theorem nullhomotopic_of_loopHomotopic {c : C(Circle, X)} {x : X}
    (h : LoopHomotopic (fun t => c (Circle.exp (2 * Real.pi * t))) fun _ => x) :
    c.Nullhomotopic := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  have hq : IsQuotientMap (Prod.map id Circle.exp : I × ℝ → I × Circle) :=
    (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isOpenMap⟩).isQuotientMap
  have hπ := Real.two_pi_pos.ne'
  refine ⟨x, ⟨⟨fun q => H (q.1, Complex.arg q.2 / (2 * Real.pi)), hq.continuous_iff.2 ?_⟩,
    fun z => (h0 _).trans (congrArg c ((congrArg Circle.exp (mul_div_cancel₀ _ hπ)).trans
      (Circle.exp_arg z))), fun z => h1 _⟩⟩
  refine Continuous.congr (f := fun q => H (q.1, q.2 / (2 * Real.pi))) (by fun_prop) fun q => ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp q.2))
  have h2 : Periodic (fun t => H (q.1, t)) 1 := hp _
  refine (h2.int_mul m (q.2 / (2 * Real.pi))).symm.trans (congrArg (fun t => H (q.1, t)) ?_)
  rw [mul_one, eq_div_iff hπ, add_mul, div_mul_cancel₀ _ hπ]
  exact hm.symm

/-- A simple closed curve has a parameter in which it is any given embedding of the circle onto its
image. -/
theorem exists_homeomorph_circle [T2Space X] {γ : ℝ → X} (hγ : Continuous γ) (hp : Periodic γ 1)
    (hi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) {c : C(Circle, X)} (hc : Injective c)
    (hcγ : range c = range γ) :
    ∃ r : Circle ≃ₜ Circle, ∀ t, c (r (Circle.exp (2 * Real.pi * t))) = γ t := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let A := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have hA (t : ℝ) : A t = Circle.exp (2 * Real.pi * t) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  have hq : Continuous (hp.lift : AddCircle (1 : ℝ) → X) := continuous_quot_lift _ hγ
  have hqi : Injective (hp.lift : AddCircle (1 : ℝ) → X) := by
    rintro ⟨s⟩ ⟨t⟩ h
    obtain ⟨n, rfl⟩ := hi s t h
    exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨-n, by simp⟩
  have hr : range (hp.lift : AddCircle (1 : ℝ) → X) = range c := by
    rw [hcγ]
    exact (QuotientAddGroup.mk_surjective.range_comp _).symm
  let e := (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  refine ⟨A.symm.trans ((hq.isClosedEmbedding hqi).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hr).trans e.symm)), fun t => ?_⟩
  rw [← hA]
  refine (congrArg Subtype.val (e.apply_symm_apply _)).trans ?_
  exact congrArg hp.lift (A.symm_apply_apply _)

/-- A homeomorphism of the circle turns it once, in one of the two directions. -/
theorem exists_sign_loopHomotopic_circle (ρ : Circle ≃ₜ Circle) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (fun t => ρ (Circle.exp (2 * Real.pi * t)))
      fun t => Circle.exp (2 * Real.pi * (ε * t)) := by
  have h {k : ℤ} (hk : Circle.degree (ρ : C(Circle, Circle)) = k) :
      LoopHomotopic (fun t => ρ (Circle.exp (2 * Real.pi * t)))
        fun t => Circle.exp (2 * Real.pi * (k * t)) := by
    have h1 := loopHomotopic_circle
      (Circle.homotopic_of_degree_eq (hk.trans (Circle.degree_zpow k).symm))
    have h2 (t : ℝ) : Circle.exp (2 * Real.pi * t) ^ k = Circle.exp (2 * Real.pi * (k * t)) := by
      rw [mul_left_comm, Circle.exp_intCast_mul]
    simp only [← h2]
    exact h1
  rcases Circle.degree_homeomorph ρ with h1 | h1
  exacts [⟨1, .inl rfl, by simpa using h h1⟩, ⟨-1, .inr rfl, by simpa using h h1⟩]

end FurtherProofs.InstantonKnot

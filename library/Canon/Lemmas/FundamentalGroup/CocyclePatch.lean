/-
Cocycles from finitely many locally defined functions with locally constant quotients, and the
homomorphisms of the fundamental group which they give.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Patching cocycles from local functions

Let finitely many open sets `U i` of a space `X` be given, each with a function `φ i` with
values in a group, such that the quotient `φ j * (φ i)⁻¹` is locally constant on `U i ∩ U j`.
Then there is a cocycle on the paths inside the union of the sets whose value on a path inside
`U i` from `a` to `b` is `(φ i a)⁻¹ * φ i b`.  This is the usual description of a homomorphism of
the fundamental group of the complement of a diagram by the letters of the walls that are
crossed: the functions need not be continuous, only their quotients matter.

## Main results

* `VanKampen.IsCocycleOn.segOn_eq_of_locally`: a function which has the increments of a cocycle
  along a curve near every parameter has them on every segment.
* `VanKampen.exists_isCocycleOn_iUnion`: the patched cocycle.
* `VanKampen.IsCocycleOn.exists_monoidHom_killsLoop`: the homomorphism of the fundamental group
  of the domain of a cocycle; it kills a closed curve on whose period the cocycle is trivial.
-/

open Set unitInterval Filter Topology

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {U : Set X}
  {Ψ : ∀ a b : X, Path a b → H}

/-- If a function `s` of the parameter has, near every parameter `t`, the increments of a cocycle
along a curve on the segments that start at `t`, then the value of the cocycle on the segment
from `a` to `b` is `(s a)⁻¹ * s b`. -/
theorem IsCocycleOn.segOn_eq_of_locally (hΨ : IsCocycleOn U Ψ) {F : ℝ → X} (hF : Continuous F)
    (hFU : ∀ t, F t ∈ U) (s : ℝ → H)
    (hs : ∀ t, ∀ᶠ u in 𝓝 t, segOn Ψ F t u = (s t)⁻¹ * s u) (a b : ℝ) :
    segOn Ψ F a b = (s a)⁻¹ * s b := by
  have hchasles : ∀ x y z, segOn Ψ F x y * segOn Ψ F y z = segOn Ψ F x z := fun x y z =>
    hΨ.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun t _ => hFU t) trivial trivial
      trivial
  have hc : IsLocallyConstant fun u => segOn Ψ F a u * (s u)⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    filter_upwards [hs t] with u hu
    rw [← hchasles a t u, hu]
    group
  have h1 := hc.apply_eq_of_preconnectedSpace b a
  rw [hΨ.segOn_self (hFU a), one_mul, mul_inv_eq_iff_eq_mul] at h1
  exact h1

/-- Two cocycles on the paths inside a union of open sets which agree on the paths inside each
of the sets agree on the paths inside the union. -/
theorem IsCocycleOn.eq_of_forall_mem {ι : Type*} {W : ι → Set X} (hW : ∀ i, IsOpen (W i))
    {Φ : ∀ a b : X, Path a b → H} (hΨ : IsCocycleOn U Ψ) (hΦ : IsCocycleOn U Φ)
    (hUW : U ⊆ ⋃ i, W i)
    (h : ∀ i {a b : X} (p : Path a b), (∀ t, p t ∈ U) → (∀ t, p t ∈ W i) →
      Ψ _ _ p = Φ _ _ p)
    {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U) : Ψ _ _ p = Φ _ _ p := by
  have hF : Continuous p.extend := p.continuous_extend
  have hFU : ∀ t, p.extend t ∈ U := fun t => hp _
  have key : ∀ t, ∀ᶠ u in 𝓝 t,
      segOn Ψ p.extend t u = (segOn Φ p.extend 0 t)⁻¹ * segOn Φ p.extend 0 u := by
    intro t
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUW (hFU t))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (((hW i).preimage hF).mem_nhds hi)
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    rw [segOn_eq_of_forall_eq
      (fun q hq => h i q (fun x => (hq x).1) fun x => (hq x).2) (V := U ∩ W i) fun x hx =>
        ⟨hFU x, hball ((convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hu hx)⟩,
      ← hΦ.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun x _ => hFU x) (a := 0) (b := t)
        (c := u) trivial trivial trivial, inv_mul_cancel_left]
  have h1 := hΨ.segOn_eq_of_locally hF hFU _ key 0 1
  rwa [hΦ.segOn_self (hFU 0), inv_one, one_mul, segOn_zero_one_eq Ψ p, segOn_zero_one_eq Φ p]
    at h1
  all_goals exact fun t => (p.extend_apply t.2).symm

/-- The increments of a function are a cocycle. -/
theorem isCocycleOn_increment (s : Set X) (φ : X → H) :
    IsCocycleOn s fun a b (_ : Path a b) => (φ a)⁻¹ * φ b :=
  ⟨fun {a b c} _ _ _ _ => by group, fun _ _ _ _ _ => rfl⟩

/-- **Patching.**  For finitely many open sets `U i` with functions `φ i` whose quotients are
locally constant on the overlaps, some cocycle on the paths inside the union takes the value
`(φ i a)⁻¹ * φ i b` on every path from `a` to `b` inside `U i`. -/
theorem exists_isCocycleOn_iUnion {ι : Type*} [Finite ι] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (φ : ι → X → H)
    (h : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, φ j y * (φ i y)⁻¹ = φ j x * (φ i x)⁻¹) :
    ∃ Ψ : ∀ a b : X, Path a b → H, IsCocycleOn (⋃ i, U i) Ψ ∧
      ∀ i {a b : X} (p : Path a b), (∀ t, p t ∈ U i) → Ψ _ _ p = (φ i a)⁻¹ * φ i b := by
  classical
  cases nonempty_fintype ι
  -- two increments agree on the paths inside both sets
  have hpair : ∀ i j {a b : X} (p : Path a b), (∀ t, p t ∈ U i) → (∀ t, p t ∈ U j) →
      (φ i a)⁻¹ * φ i b = (φ j a)⁻¹ * φ j b := by
    intro i j a b p hi hj
    have hc : IsLocallyConstant fun t => φ j (p t) * (φ i (p t))⁻¹ :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
        p.continuous.continuousAt.eventually (h i j (p t) ⟨hi t, hj t⟩)
    have h1 := hc.apply_eq_of_preconnectedSpace 1 0
    simp only [p.source, p.target] at h1
    rw [mul_inv_eq_iff_eq_mul] at h1
    rw [h1]
    group
  suffices hS : ∀ S : Finset ι, ∃ Ψ : ∀ a b : X, Path a b → H,
      IsCocycleOn (⋃ i ∈ S, U i) Ψ ∧
        ∀ i ∈ S, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U i) →
          Ψ _ _ p = (φ i a)⁻¹ * φ i b by
    obtain ⟨Ψ, hΨ, hΨi⟩ := hS Finset.univ
    exact ⟨Ψ, hΨ.mono (by simp), fun i a b p hp => hΨi i (Finset.mem_univ i) p hp⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ => 1, ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩,
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert j S hjS ih =>
    obtain ⟨Ψ, hΨ, hΨi⟩ := ih
    obtain ⟨Θ, hΘ, hΘS, hΘj⟩ := exists_isCocycleOn_union_of_eq
      (isOpen_biUnion fun i _ => hU i) (hU j) hΨ (isCocycleOn_increment (U j) (φ j))
      fun {a b} p hpS hpj => by
        refine IsCocycleOn.eq_of_forall_mem (U := (⋃ i ∈ S, U i) ∩ U j) (fun i : S => hU i)
          (hΨ.mono inter_subset_left)
          (isCocycleOn_increment _ (φ j)) (fun x hx => ?_) (fun i a b q hq hqi => ?_) p
          fun t => ⟨hpS t, hpj t⟩
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.1
          exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
        · rw [hΨi i i.2 q hqi]
          exact hpair i j q hqi fun t => (hq t).2
    refine ⟨Θ, hΘ.mono ?_, fun i hi a b p hp => ?_⟩
    · rw [Finset.set_biUnion_insert, union_comm]
      simp
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hΘj p hp
      · rw [hΘS p fun t => mem_iUnion₂.2 ⟨i, hi, hp t⟩]
        exact hΨi i hi p hp

/-- The value on a segment of a curve inside one of the sets of a patched cocycle. -/
theorem segOn_eq_increment {φ : X → H} {V : Set X}
    (hφ : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ V) → Ψ _ _ p = (φ a)⁻¹ * φ b) {F : ℝ → X}
    {a b : ℝ} (hF : ContinuousOn F (uIcc a b)) (hV : MapsTo F (uIcc a b) V) :
    segOn Ψ F a b = (φ (F a))⁻¹ * φ (F b) := by
  rw [segOn_eq Ψ hF]
  exact hφ _ fun t => hV (FundamentalGroup.add_mul_sub_mem_uIcc a b t)

/-- **The homomorphism of a cocycle.**  A cocycle on the paths inside `U` gives a homomorphism of
the fundamental group of `U` at every point: the class of a loop is sent to the inverse of the
value on it.  It kills every closed curve on a period of which the cocycle is trivial. -/
theorem IsCocycleOn.exists_monoidHom_killsLoop (hΨ : IsCocycleOn U Ψ) (x₀ : U) :
    ∃ φ : FundamentalGroup U x₀ →* H,
      (∀ l : Path x₀ x₀, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        (Ψ _ _ (l.map continuous_subtype_val))⁻¹) ∧
      ∀ (γ : C(Circle, U)) (a : ℝ),
        segOn Ψ (fun s => (γ (Circle.exp s) : X)) a (a + 2 * Real.pi) = 1 →
          FundamentalGroup.KillsLoop φ γ := by
  have hinv : ∀ {a b : U} (p q : Path a b), p.Homotopic q →
      Ψ _ _ (p.map continuous_subtype_val) = Ψ _ _ (q.map continuous_subtype_val) :=
    fun p q hpq => hΨ.2 _ _ (fun t => (p t).2) (fun t => (q t).2)
      (Path.Homotopic.of_forall_eq (p' := p) (q' := q) (fun t => rfl) (fun t => rfl) hpq)
  have hmap : ∀ {a b c : U} (p : Path a b) (q : Path b c),
      Ψ _ _ ((p.trans q).map continuous_subtype_val) =
        Ψ _ _ (p.map continuous_subtype_val) * Ψ _ _ (q.map continuous_subtype_val) := by
    intro a b c p q
    rw [Path.map_trans]
    exact hΨ.1 _ _ (fun t => (p t).2) fun t => (q t).2
  let hfun : FundamentalGroup U x₀ → H := fun g =>
    Quotient.liftOn g (fun l : Path x₀ x₀ => (Ψ _ _ (l.map continuous_subtype_val))⁻¹)
      fun l l' hl => congrArg Inv.inv (hinv l l' hl)
  have hmul : ∀ g g', hfun (g * g') = hfun g * hfun g' := by
    intro g g'
    induction g using Quotient.inductionOn with | _ l =>
    induction g' using Quotient.inductionOn with | _ l' =>
    change (Ψ _ _ ((l'.trans l).map continuous_subtype_val))⁻¹ =
      (Ψ _ _ (l.map continuous_subtype_val))⁻¹ * (Ψ _ _ (l'.map continuous_subtype_val))⁻¹
    rw [hmap, mul_inv_rev]
  refine ⟨MonoidHom.mk' hfun hmul, fun l => rfl, fun γ a hγ g hg => ?_⟩
  -- the value on the loop of the closed curve is conjugate to the value on a period
  set F : ℝ → X := fun s => (γ (Circle.exp s) : X) with hFdef
  have hF : Continuous F :=
    continuous_subtype_val.comp (γ.continuous.comp Circle.exp.continuous)
  have hFU : ∀ t, F t ∈ U := fun t => (γ _).2
  have hch : ∀ x y z, segOn Ψ F x y * segOn Ψ F y z = segOn Ψ F x z := fun x y z =>
    hΨ.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun t _ => hFU t) trivial trivial
      trivial
  have hshift : segOn Ψ F (2 * Real.pi) (a + 2 * Real.pi) = segOn Ψ F 0 a := by
    rw [segOn_eq Ψ hF.continuousOn, segOn_eq Ψ hF.continuousOn]
    refine congr_of_forall_eq Ψ _ _ fun t => ?_
    change F (2 * Real.pi + (t : ℝ) * (a + 2 * Real.pi - 2 * Real.pi)) =
      F (0 + (t : ℝ) * (a - 0))
    simp only [hFdef]
    rw [← Circle.exp_add_two_pi (0 + (t : ℝ) * (a - 0))]
    congr 3
    ring
  have hcircle : Ψ _ _ ((FundamentalGroup.circleLoop γ).map continuous_subtype_val) = 1 := by
    have e1 : Ψ _ _ ((FundamentalGroup.circleLoop γ).map continuous_subtype_val) =
        segOn Ψ F 0 (2 * Real.pi) := by
      rw [segOn_eq Ψ hF.continuousOn]
      refine congr_of_forall_eq Ψ _ _ fun t => ?_
      change ((γ (Circle.exp (2 * Real.pi * t)) : U) : X) =
        F (0 + (t : ℝ) * (2 * Real.pi - 0))
      rw [hFdef, zero_add, sub_zero, mul_comm]
    have e2 : segOn Ψ F 0 (2 * Real.pi) * segOn Ψ F 0 a = segOn Ψ F 0 a := by
      rw [← hshift, hch, ← hch 0 a (a + 2 * Real.pi), hγ, mul_one, hshift]
    rw [e1]
    exact mul_eq_right.1 e2
  obtain ⟨q, hq⟩ := hg
  induction g using Quotient.inductionOn with | _ l =>
  have h1 : (q.symm.trans (l.trans q)).Homotopic (FundamentalGroup.circleLoop γ) :=
    Quotient.exact hq
  have h2 := hinv _ _ h1
  rw [hcircle, hmap, hmap] at h2
  have h3 : Ψ _ _ (q.symm.map continuous_subtype_val) * Ψ _ _ (q.map continuous_subtype_val) =
      1 := by
    rw [← hmap, hinv _ (Path.refl _) ⟨(Path.Homotopy.reflSymmTrans q).symm⟩]
    exact hΨ.of_forall_eq_const (γ 1).2 _ fun t => rfl
  rw [eq_inv_of_mul_eq_one_left h3, inv_mul_eq_one, eq_comm, mul_eq_right] at h2
  change (Ψ _ _ (l.map continuous_subtype_val))⁻¹ = 1
  rw [h2, inv_one]

end VanKampen

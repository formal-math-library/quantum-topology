/-
The maps of homotopy classes of braids.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDegree
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidStack
import Mathlib.Topology.Homotopy.Path

/-!
# The maps of braid classes

A homotopy class of paths of configurations of the strands of a cable, from the given places to
places exchanged by a permutation, has smooth representatives, and in every bidegree it gives one
linear map: that of any diagram of any of them.  Composite classes give composite maps and the
constant class gives the identity.

## Main definitions and results

* `Lasagna.CablePerm.conf`, `Lasagna.confRelabel`: the configurations and their relabelling.
* `Lasagna.Theory.classMap`: the linear map of a class.
* `Lasagna.Theory.classMap_trans`, `Lasagna.Theory.classMap_refl`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter Function

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {σ σ₁ σ₂ : CablePerm k} {γ : Strand k → ℝ → ℂ}

theorem CablePerm.onStrands_one (a : Strand k) : (1 : CablePerm k).onStrands a = a := by
  obtain ⟨i, j | j⟩ := a <;> rfl

theorem norm_point_lt_one (a : Strand k) : ‖a.point‖ < 1 := by
  have h : ∀ j : ℕ, |copyRadius j| < 1 := fun j => by
    rw [abs_of_pos (Strand.copyRadius_pos j), copyRadius, div_lt_one (by positivity)]
    linarith
  obtain ⟨i, x | x⟩ := a <;>
    simp only [Strand.point, Sum.elim_inl, Sum.elim_inr, norm_neg, Complex.norm_real,
      Real.norm_eq_abs] <;> exact h x

/-- The configuration in which every strand is at the place of its image. -/
def CablePerm.conf (σ : CablePerm k) : strandConfigurations k :=
  ⟨fun a => (σ.onStrands a).point, fun _ => norm_point_lt_one _, fun _ _ hi h =>
    σ.onStrands.injective (Strand.point_injective hi h)⟩

/-- The relabelling of configurations by a permutation. -/
def confRelabel (σ : CablePerm k) : C(strandConfigurations k, strandConfigurations k) where
  toFun Q := ⟨fun a => Q.1 (σ.onStrands a), fun _ => Q.2.1 _, fun _ _ hi h =>
    σ.onStrands.injective (Q.2.2 _ _ hi h)⟩
  continuous_toFun := Continuous.subtype_mk
    (f := fun Q : strandConfigurations k => fun a => Q.1 (σ.onStrands a))
    (continuous_pi fun a => (continuous_apply (σ.onStrands a)).comp continuous_subtype_val) _

theorem confRelabel_conf (σ τ : CablePerm k) : confRelabel σ τ.conf = (τ * σ).conf :=
  Subtype.ext (funext fun a => by
    show (τ.onStrands (σ.onStrands a)).point = ((τ * σ).onStrands a).point
    rw [CablePerm.onStrands_mul])

theorem confRelabel_one_conf (σ : CablePerm k) : σ.conf = confRelabel σ (1 : CablePerm k).conf := by
  rw [confRelabel_conf, one_mul]

/-- A braid path as a path of configurations. -/
def IsBraidPath.toPath (h : IsBraidPath σ γ) : Path (1 : CablePerm k).conf σ.conf where
  toFun u := ⟨fun a => γ a ((1 + u) / 2),
    h.mem_strandConfigurations ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun a => (h.1 a).continuous.comp
    ((continuous_const.add continuous_subtype_val).div_const 2)) _
  source' := Subtype.ext (funext fun a => by
    show γ a ((1 + (0 : ℝ)) / 2) = ((1 : CablePerm k).onStrands a).point
    rw [add_zero, (h.2.1 a).1, CablePerm.onStrands_one])
  target' := Subtype.ext (funext fun a => by
    show γ a ((1 + (1 : ℝ)) / 2) = (σ.onStrands a).point
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, (h.2.1 a).2])

/-- A braid path is homotopic to a path when the segments between them are configurations. -/
theorem IsBraidPath.mk_eq_of_segments (h : IsBraidPath σ γ)
    {p : Path (1 : CablePerm k).conf σ.conf}
    (hseg : ∀ u s : unitInterval, (fun a => γ a ((1 + u) / 2) +
      (s : ℝ) • ((p u).1 a - γ a ((1 + u) / 2))) ∈ strandConfigurations k) :
    Path.Homotopic.Quotient.mk h.toPath = Path.Homotopic.Quotient.mk p := by
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun z => ⟨_, hseg z.2 z.1⟩
    continuous_toFun := Continuous.subtype_mk (continuous_pi fun a => ?_) _
    map_zero_left := fun u => Subtype.ext (funext fun a => by simp [IsBraidPath.toPath])
    map_one_left := fun u => Subtype.ext (funext fun a => by simp)
    prop' := fun s u hmem => Subtype.ext (funext fun a => ?_) }⟩
  · have hc : Continuous fun z : unitInterval × unitInterval => ((1 : ℝ) + z.2) / 2 :=
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)).div_const 2
    have hp : Continuous fun z : unitInterval × unitInterval => (p z.2).1 a :=
      (continuous_apply a).comp (continuous_subtype_val.comp (p.continuous.comp continuous_snd))
    exact ((h.1 a).continuous.comp hc).add
      ((continuous_subtype_val.comp continuous_fst).smul (hp.sub ((h.1 a).continuous.comp hc)))
  · show γ a ((1 + u) / 2) + (s : ℝ) • ((p u).1 a - γ a ((1 + u) / 2)) = γ a ((1 + u) / 2)
    have e : (p u).1 a = γ a ((1 + u) / 2) := by
      rcases hmem with rfl | hu1
      · rw [p.source, Icc.coe_zero, add_zero, (h.2.1 a).1]
        exact congrArg Strand.point (CablePerm.onStrands_one a)
      · rw [mem_singleton_iff] at hu1
        subst hu1
        rw [p.target, Icc.coe_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, (h.2.1 a).2]
        rfl
    rw [e, sub_self, smul_zero, add_zero]

/-- A path has smooth approximations in every open set that contains it. -/
theorem exists_isBraidPath_segments_mem (p : Path (1 : CablePerm k).conf σ.conf)
    {U : Set (Strand k → ℂ)} (hU : IsOpen U) (hp : ∀ u, (p u).1 ∈ U) :
    ∃ γ : Strand k → ℝ → ℂ, IsBraidPath σ γ ∧ ∀ u s : unitInterval,
      (fun a => γ a ((1 + u) / 2) + (s : ℝ) • ((p u).1 a - γ a ((1 + u) / 2))) ∈
        U ∩ strandConfigurations k := by
  have hP' : ∀ {r : ℝ}, (p.extend r).1 ∈ U := fun {r} => hp _
  let P : ℝ → Strand k → ℂ := fun r => (p.extend (2 * r - 1)).1
  have hP : Continuous P :=
    continuous_subtype_val.comp (p.continuous_extend.comp ((continuous_const.mul continuous_id).sub
      continuous_const))
  have hP0 : ∀ a, P (1 / 2) a = a.point := fun a => by
    show (p.extend (2 * (1 / 2) - 1)).1 a = _
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, p.extend_zero]
    exact congrArg Strand.point (CablePerm.onStrands_one a)
  have hP1 : ∀ a, P 1 a = (σ.onStrands a).point := fun a => by
    show (p.extend (2 * 1 - 1)).1 a = _
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, p.extend_one]
    rfl
  obtain ⟨ε, hε, hsub⟩ := ((isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).image
    hP).exists_thickening_subset_open (hU.inter (isOpen_strandConfigurations k))
    (image_subset_iff.2 fun r _ => ⟨hP', (p.extend _).2⟩)
  obtain ⟨g, hg, hga, -⟩ := hP.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε / 4)
    continuous_const fun _ => by positivity
  let c₀ := P (1 / 2) - g (1 / 2)
  let c₁ := P 1 - g 1
  let γ : Strand k → ℝ → ℂ := fun a r =>
    g r a + (2 * (1 - r)) • c₀ a + (2 * (r - 1 / 2)) • c₁ a
  have hnear : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (fun a => γ a r + s • (P r a - γ a r)) ∈ U ∩ strandConfigurations k := fun r hr s hs => by
    refine hsub (mem_thickening_iff.2 ⟨P r, mem_image_of_mem _ hr, ?_⟩)
    rw [show (fun a => γ a r + s • (P r a - γ a r)) = (g r + (2 * (1 - r)) • c₀ +
      (2 * (r - 1 / 2)) • c₁) + s • (P r - (g r + (2 * (1 - r)) • c₀ +
      (2 * (r - 1 / 2)) • c₁)) from rfl, dist_eq_norm]
    set Q := g r + (2 * (1 - r)) • c₀ + (2 * (r - 1 / 2)) • c₁
    rw [show Q + s • (P r - Q) - P r = (1 - s) • (Q - P r) by module, norm_smul,
      Real.norm_of_nonneg (by linarith [hs.2])]
    have e1 : ‖g r - P r‖ < ε / 4 := by simpa [dist_eq_norm] using hga r
    have e2 : ‖c₀‖ < ε / 4 := by simpa [c₀, dist_eq_norm, norm_sub_rev] using hga (1 / 2)
    have e3 : ‖c₁‖ < ε / 4 := by simpa [c₁, dist_eq_norm, norm_sub_rev] using hga 1
    have e4 : ‖(2 * (1 - r)) • c₀‖ ≤ ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.2])]
      nlinarith [hr.1, norm_nonneg c₀]
    have e5 : ‖(2 * (r - 1 / 2)) • c₁‖ ≤ ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1])]
      nlinarith [hr.2, norm_nonneg c₁]
    have e6 : ‖Q - P r‖ < ε := by
      rw [show Q - P r = (g r - P r) + ((2 * (1 - r)) • c₀ + (2 * (r - 1 / 2)) • c₁) by
        simp only [Q]; abel]
      calc _ ≤ ‖g r - P r‖ + (‖(2 * (1 - r)) • c₀‖ + ‖(2 * (r - 1 / 2)) • c₁‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ < ε := by linarith
    nlinarith [hs.1, norm_nonneg (Q - P r)]
  have hγ : IsBraidPath σ γ := by
    refine isBraidPath_of_mem (fun a => ?_) (fun a => ⟨?_, ?_⟩) fun r hr => ?_
    · exact (((contDiff_apply ℝ ℂ a).comp (hg.of_le (by simp))).add
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).smul contDiff_const)).add
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).smul contDiff_const)
    · norm_num [γ, c₀]
      simpa using hP0 a
    · norm_num [γ, c₁]
      exact hP1 a
    · simpa using (hnear r hr 0 ⟨le_rfl, zero_le_one⟩).2
  refine ⟨γ, hγ, fun u s => ?_⟩
  have h := hnear ((1 + (u : ℝ)) / 2) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩ s s.2
  convert h using 5 with a
  show (p u).1 a = (p.extend (2 * ((1 + (u : ℝ)) / 2) - 1)).1 a
  rw [show (2 : ℝ) * ((1 + u) / 2) - 1 = u by ring]
  simp

/-- Every class has a smooth representative. -/
theorem exists_isBraidPath_mk_eq (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) :
    ∃ (γ : Strand k → ℝ → ℂ) (h : IsBraidPath σ γ), Path.Homotopic.Quotient.mk h.toPath = q := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨γ, hγ, hseg⟩ := exists_isBraidPath_segments_mem p isOpen_univ fun _ => mem_univ _
    exact ⟨γ, hγ, hγ.mk_eq_of_segments fun u s => (hseg u s).2⟩

namespace Theory

variable (A : Theory.{v} R N) (T : Knot.Tube L)

/-- The component in the same bidegree of the map of a diagram. -/
def diagramMap (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (d : ℤ × ℤ) :
    A.space (cable T k) d →ₗ[R] A.space (cable T k) d :=
  (DirectSum.component R (ℤ × ℤ) (fun p => A.space (cable T k) p) d).comp
    ((DirectSum.lof R (ℤ × ℤ) (fun p => A.space (cable T k) p) _).comp
      ((A.evaluate E fun _ => d).toLinearMap (fun _ => 0) ()))

variable {A T}

/-- Diagrams of homotopic paths have equal values. -/
theorem sameBraidValue_of_mk_eq {γ' : Strand k → ℝ → ℂ} (h : IsBraidPath σ γ)
    (h' : IsBraidPath σ γ')
    (e : Path.Homotopic.Quotient.mk h.toPath = Path.Homotopic.Quotient.mk h'.toPath) :
    A.SameBraidValue T γ γ' := by
  obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 e
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hr : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ((pr (2 * r - 1) : unitInterval) : ℝ) = 2 * r - 1 :=
    fun r hr => by
      simp only [pr]
      rw [projIcc_of_mem _ ⟨by linarith [hr.1], by linarith [hr.2]⟩]
  refine sameBraidValue_of_homotopy h h' (fun s r => (F (pr s, pr (2 * r - 1))).1) ?_
    (fun s _ r _ => (F _).2) (fun s hs a => ?_) (fun r hr' a => ?_) (fun r hr' a => ?_)
  · exact continuous_subtype_val.comp (F.continuous.comp ((continuous_projIcc.comp
      continuous_fst).prodMk (continuous_projIcc.comp
        ((continuous_const.mul continuous_snd).sub continuous_const))))
  · have h0 : pr (2 * (1 / 2) - 1) = 0 := by simp [pr]
    have h1 : pr (2 * 1 - 1) = 1 := by norm_num [pr, projIcc]
    simp only [h0, h1]
    refine ⟨?_, ?_⟩
    · rw [F.source]
      exact congrArg Strand.point (CablePerm.onStrands_one a)
    · rw [F.target]
      rfl
  · rw [show pr 0 = 0 from projIcc_left (h := zero_le_one), F.apply_zero]
    show γ a ((1 + (pr (2 * r - 1) : ℝ)) / 2) = γ a r
    rw [hr r hr']
    ring_nf
  · rw [show pr 1 = 1 from projIcc_right (h := zero_le_one), F.apply_one]
    show γ' a ((1 + (pr (2 * r - 1) : ℝ)) / 2) = γ' a r
    rw [hr r hr']
    ring_nf

/-- The value of the diagram of a braid is its component in the same bidegree. -/
theorem diagramValue_eq_of_diagramMap {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (h : IsBraidPath σ γ) (hE : IsBraidDiagram T γ E) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    A.diagramValue T E d v =
      DirectSum.of (fun p => A.space (cable T k) p) d (A.diagramMap T E d v) := by
  have hd := hE.degree_eq h N d
  have hu : Function.update (fun _ : Unit => (0 : A.space (cable T k) d)) () v = fun _ => v :=
    funext fun u => by simp
  show DirectSum.of (fun p => A.space (cable T k) p) _ _ = _
  simp only [diagramMap, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, hu]
  generalize (A.evaluate E (fun _ => d) fun _ => v) = x
  revert x
  rw [hd]
  intro x
  rw [DirectSum.component.lof_self, ← DirectSum.lof_eq_of R]

variable (A T)

/-- **The linear map of a class of braids.** -/
def classMap (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) (d : ℤ × ℤ) :
    A.space (cable T k) d →ₗ[R] A.space (cable T k) d :=
  A.diagramMap T ((exists_isBraidPath_mk_eq q).choose_spec.choose.exists_isBraidDiagram T).choose d

variable {A T}

/-- The value of any diagram of a representative of the class. -/
theorem diagramValue_eq_classMap {q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf}
    (h : IsBraidPath σ γ) (hq : Path.Homotopic.Quotient.mk h.toPath = q)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : IsBraidDiagram T γ E)
    (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    A.diagramValue T E d v =
      DirectSum.of (fun p => A.space (cable T k) p) d (A.classMap T q d v) := by
  have h' := (exists_isBraidPath_mk_eq q).choose_spec.choose
  have hq' := (exists_isBraidPath_mk_eq q).choose_spec.choose_spec
  have hE' := (h'.exists_isBraidDiagram T).choose_spec
  rw [sameBraidValue_of_mk_eq h h' (hq.trans hq'.symm) E _ hE hE',
    diagramValue_eq_of_diagramMap h' hE']
  rfl

/-- The constant class gives the identity. -/
theorem classMap_refl (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.refl (1 : CablePerm k).conf) d = LinearMap.id := by
  let γ₀ : Strand k → ℝ → ℂ := fun a _ => a.point
  have h : IsBraidPath (1 : CablePerm k) γ₀ := isBraidPath_of_mem (fun _ => contDiff_const)
    (fun a => ⟨rfl, by rw [CablePerm.onStrands_one]⟩)
    fun r _ => ⟨norm_point_lt_one, fun _ _ hi e => Strand.point_injective hi e⟩
  have hq : Path.Homotopic.Quotient.mk h.toPath = Path.Homotopic.Quotient.refl _ := by
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => Subtype.ext
      (funext fun a => ?_)))
    exact congrArg Strand.point (CablePerm.onStrands_one a).symm
  obtain ⟨E, hE⟩ := h.exists_isBraidDiagram T
  refine LinearMap.ext fun v => DirectSum.of_injective (β := fun p => A.space (cable T k) p) d ?_
  rw [← diagramValue_eq_classMap h hq hE, LinearMap.id_apply]
  refine A.evaluate_radial' E ⟨1 / 2, by norm_num, by norm_num, hE.1, ?_, ?_⟩ d v
  · rw [hE.2.1]
    ext x
    constructor
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      refine ⟨T a.1 (t, a.point), (mem_cable_carrier_iff T k).2 ⟨a, a.direction * t, ?_⟩, ρ, hρ,
        rfl⟩
      rcases a.direction_eq with e | e <;> simp [strandCurve, e]
    · rintro ⟨p, hp, ρ, hρ, rfl⟩
      obtain ⟨a, t, rfl⟩ := (mem_cable_carrier_iff T k).1 hp
      exact ⟨a, a.direction * t, ρ, hρ, rfl⟩
  · rw [hE.2.2.2]
    ext x
    constructor
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨a, t, ρ, hρ, rfl⟩

/-- **Composite classes give composite maps.** -/
theorem classMap_trans (q₁ : Path.Homotopic.Quotient (1 : CablePerm k).conf σ₁.conf)
    (q₂ : Path.Homotopic.Quotient (1 : CablePerm k).conf σ₂.conf) (d : ℤ × ℤ) :
    A.classMap T (q₁.trans ((q₂.map (confRelabel σ₁)).cast (confRelabel_one_conf σ₁)
        (confRelabel_conf σ₁ σ₂).symm)) d = (A.classMap T q₂ d).comp (A.classMap T q₁ d) := by
  obtain ⟨γ₁', h₁', rfl⟩ := exists_isBraidPath_mk_eq q₁
  obtain ⟨γ₂', h₂', rfl⟩ := exists_isBraidPath_mk_eq q₂
  obtain ⟨E₁', hE₁'⟩ := h₁'.exists_isBraidDiagram T
  obtain ⟨E₂', hE₂'⟩ := h₂'.exists_isBraidDiagram T
  set γ₁ := flattenPath γ₁'
  set γ₂ := flattenPath γ₂'
  have h₁ := h₁'.isFlatBraid_flattenPath
  have h₂ := h₂'.isFlatBraid_flattenPath
  have e₁ := sameBraidValue_flattenPath (A := A) (T := T) h₁'
  have e₂ := sameBraidValue_flattenPath (A := A) (T := T) h₂'
  obtain ⟨E₁, hE₁⟩ := h₁.1.exists_isBraidDiagram T
  obtain ⟨E₂, hE₂⟩ := h₂.1.exists_isBraidDiagram T
  have h := isBraidPath_braidStack h₁ h₂
  obtain ⟨E, hE⟩ := h.exists_isBraidDiagram T
  -- the stack represents the composite
  have hflat : ∀ {σ : CablePerm k} {γ : Strand k → ℝ → ℂ} (h : IsBraidPath σ γ),
      Path.Homotopic.Quotient.mk h.isFlatBraid_flattenPath.1.toPath =
        Path.Homotopic.Quotient.mk h.toPath := fun {σ γ} h => by
    have hf0 : flatTime (1 / 2) = 1 / 2 := shrinkFactor_of_le le_rfl
    have hf1 : flatTime 1 = 1 := shrinkFactor_of_ge le_rfl
    let g : unitInterval → unitInterval := fun u => ⟨2 * flatTime ((1 + u) / 2) - 1,
      by linarith [(flatTime_mem (((1 : ℝ) + u) / 2)).1],
      by linarith [(flatTime_mem (((1 : ℝ) + u) / 2)).2]⟩
    have hg : Continuous g := Continuous.subtype_mk
      ((continuous_const.mul (contDiff_flatTime.continuous.comp
        ((continuous_const.add continuous_subtype_val).div_const 2))).sub continuous_const) _
    have g0 : g 0 = 0 := Subtype.ext (by
      show 2 * flatTime ((1 + (0 : ℝ)) / 2) - 1 = 0
      rw [add_zero, hf0]; norm_num)
    have g1 : g 1 = 1 := Subtype.ext (by
      show 2 * flatTime ((1 + (1 : ℝ)) / 2) - 1 = 1
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, hf1]; norm_num)
    rw [show h.isFlatBraid_flattenPath.1.toPath = h.toPath.reparam g hg g0 g1 from
      Path.ext (funext fun u => Subtype.ext (funext fun a => by
        show γ a (flatTime ((1 + u) / 2)) = γ a ((1 + (2 * flatTime ((1 + u) / 2) - 1)) / 2)
        ring_nf))]
    exact (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ _ hg g0 g1⟩).symm
  let lam : unitInterval → unitInterval := fun u =>
    ⟨min (2 * shrinkRadius ((1 + u) / 2) - 1 / 2) (shrinkRadius ((1 + u) / 2)), by
      have := shrinkRadius_mem (r := ((1 : ℝ) + u) / 2)
        ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      exact ⟨le_min (by linarith [this.1]) (by linarith [this.1]),
        (min_le_right _ _).trans this.2⟩⟩
  have hlam : Continuous lam := by
    have hc : Continuous fun u : unitInterval => shrinkRadius (((1 : ℝ) + u) / 2) :=
      contDiff_shrinkRadius.continuous.comp
        ((continuous_const.add continuous_subtype_val).div_const 2)
    exact Continuous.subtype_mk (((continuous_const.mul hc).sub continuous_const).min hc) _
  have l0 : lam 0 = 0 := Subtype.ext (by
    show min (2 * shrinkRadius ((1 + (0 : ℝ)) / 2) - 1 / 2)
      (shrinkRadius ((1 + (0 : ℝ)) / 2)) = 0
    rw [add_zero, shrinkRadius_half]; norm_num)
  have l1 : lam 1 = 1 := Subtype.ext (by
    show min (2 * shrinkRadius ((1 + (1 : ℝ)) / 2) - 1 / 2)
      (shrinkRadius ((1 + (1 : ℝ)) / 2)) = 1
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, shrinkRadius_one]; norm_num)
  let q := h₁.1.toPath.trans ((h₂.1.toPath.map (confRelabel σ₁).continuous).cast
    (confRelabel_one_conf σ₁) (confRelabel_conf σ₁ σ₂).symm)
  have hstack : h.toPath = q.reparam lam hlam l0 l1 := Path.ext (funext fun u => by
    refine Subtype.ext (funext fun a => ?_)
    show stackedPath σ₁ γ₁ γ₂ a (shrinkRadius ((1 + u) / 2)) = ((q (lam u)).1 a)
    set ρ := shrinkRadius (((1 : ℝ) + u) / 2) with hρ
    have hρ' := shrinkRadius_mem (r := ((1 : ℝ) + u) / 2)
      ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    simp only [q, Path.trans_apply]
    split_ifs with hc
    · have hle : ρ ≤ 1 / 2 := by
        have : min (2 * ρ - 1 / 2) ρ ≤ 1 / 2 := hc
        rcases min_le_iff.1 this with e | e <;> linarith
      rw [stackedPath_of_le h₂ a hle]
      show γ₁ a (2 * ρ) = γ₁ a ((1 + 2 * min (2 * ρ - 1 / 2) ρ) / 2)
      rw [min_eq_left (by linarith)]
      ring_nf
    · have hle : 1 / 2 ≤ ρ := by
        by_contra hh
        exact hc ((min_le_left _ _).trans (by linarith))
      rw [stackedPath_of_ge h₁ a hle]
      show γ₂ (σ₁.onStrands a) ρ = γ₂ (σ₁.onStrands a) ((1 + (2 * min (2 * ρ - 1 / 2) ρ - 1)) / 2)
      rw [min_eq_right (by linarith)]
      ring_nf)
  have hq : Path.Homotopic.Quotient.mk h.toPath =
      (Path.Homotopic.Quotient.mk h₁'.toPath).trans
        (((Path.Homotopic.Quotient.mk h₂'.toPath).map (confRelabel σ₁)).cast
          (confRelabel_one_conf σ₁) (confRelabel_conf σ₁ σ₂).symm) := by
    rw [hstack, ← hflat h₁', ← hflat h₂']
    exact (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ _ hlam l0 l1⟩).symm
  refine LinearMap.ext fun v => DirectSum.of_injective (β := fun p => A.space (cable T k) p) d ?_
  rw [← diagramValue_eq_classMap h hq hE, diagramValue_braidStack h₁ h₂ hE₁ hE₂ hE,
    LinearMap.comp_apply, ← diagramValue_eq_classMap h₂' rfl hE₂', e₂ E₂' E₂ hE₂' hE₂]
  have hv : DirectSum.of (fun p => A.space (cable T k) p) (E₁.surface.degree N fun _ => d)
      (A.evaluate E₁ (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => A.space (cable T k) p) d
        (A.classMap T (Path.Homotopic.Quotient.mk h₁'.toPath) d v) :=
    (congrFun (congrFun (e₁ E₁' E₁ hE₁' hE₁) d) v).symm.trans
      (diagramValue_eq_classMap h₁' rfl hE₁' d v)
  have hd₁ := hE₁.degree_eq h₁.1 N d
  generalize (A.evaluate E₁ (fun _ => d) fun _ => v) = x at hv ⊢
  revert x
  rw [hd₁]
  intro x hv
  rw [DirectSum.of_injective (β := fun p => A.space (cable T k) p) d hv]

end Theory

end Lasagna

end

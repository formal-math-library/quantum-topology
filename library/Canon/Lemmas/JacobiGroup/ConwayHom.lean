/-
The homomorphism on the group of Jacobi diagrams given by the Conway weight.
-/
import Canon.Lemmas.JacobiGroup.Class
import Canon.Lemmas.JacobiGroup.ConwayWeight

/-!
# The Conway weight on the group of Jacobi diagrams

On a union of circles and intervals the Conway weight of a graph is an isotopy invariant that
vanishes on a graph with an isolated chord and satisfies the STU relation. So it defines a
homomorphism on `A_k`.

## Main definitions

* `LinkPattern.angle`: the component of a point and its angle there.

## Main results

* `UniTrivalentGraph.exists_conwayHom`: the homomorphism.
-/

open Circle Function Set unitInterval

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M}

namespace LinkPattern

/-- The component of a point of a union of circles and intervals, and the angle of the point there.
An interval is seen as an arc of length one. -/
noncomputable def angle : P.Source → (P.circles ⊕ P.arcs) × Circle :=
  Sum.elim (fun x => (.inl x.1, x.2)) fun x => (.inr x.1, exp x.2)

theorem angle_injective : Injective (angle (P := P)) := by
  rintro (⟨c, x⟩ | ⟨a, s⟩) (⟨d, y⟩ | ⟨b, t⟩) h <;> simp [angle] at h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨rfl, h⟩ := h
    have h1 := exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨s.2.1, by linarith [s.2.2, Real.two_le_pi]⟩ ⟨t.2.1, by linarith [t.2.2, Real.two_le_pi]⟩ h
    rw [Subtype.ext h1]

theorem continuous_angle_snd : Continuous fun x : P.Source => (angle x).2 := by
  refine (continuous_sum_dom.2 ⟨continuous_sigma fun c => ?_, continuous_sigma fun a => ?_⟩)
  · exact continuous_id
  · exact exp.continuous.comp continuous_subtype_val

theorem isLocallyConstant_angle_fst : IsLocallyConstant fun x : P.Source => (angle x).1 := by
  let _ : TopologicalSpace (P.circles ⊕ P.arcs) := ⊥
  have : DiscreteTopology (P.circles ⊕ P.arcs) := ⟨rfl⟩
  refine (IsLocallyConstant.iff_continuous _).2 (continuous_sum_dom.2
    ⟨continuous_sigma fun c => ?_, continuous_sigma fun a => ?_⟩)
  · exact continuous_const (y := Sum.inl c)
  · exact continuous_const (y := Sum.inr a)

/-- An oriented arc in terms of angles. -/
theorem Link.IsOrientedArc.exists_angle_eq {f : I → P.Source} (hf : Link.IsOrientedArc f) :
    ∃ (c : P.circles ⊕ P.arcs) (θ : I → ℝ), Continuous θ ∧ θ 0 < θ 1 ∧ θ 1 < θ 0 + 2 * Real.pi ∧
      ∀ t, angle (f t) = (c, exp (θ t)) := by
  obtain ⟨θ, hθ, hθ', ⟨hlt, c, hc⟩ | ⟨a, ha⟩⟩ := hf
  · exact ⟨.inl c, θ, hθ, hθ' zero_lt_one, hlt, fun t => by rw [hc]; rfl⟩
  · obtain ⟨h0, -⟩ := ha 0
    obtain ⟨h1, -⟩ := ha 1
    refine ⟨.inr a, θ, hθ, hθ' zero_lt_one, by linarith [h0.1, h1.2, Real.two_le_pi], fun t => ?_⟩
    obtain ⟨_, ht⟩ := ha t
    rw [ht]
    rfl

theorem Link.IsOrientedArc.angle_one_fst {f : I → P.Source} (hf : Link.IsOrientedArc f) :
    (angle (f 1)).1 = (angle (f 0)).1 := by
  obtain ⟨c, θ, -, -, -, h⟩ := hf.exists_angle_eq
  rw [h, h]

/-- The end of an oriented arc is the first point after its start, compared with the points that are
not on the arc. -/
theorem Link.IsOrientedArc.angleDiff_le {f : I → P.Source} (hf : Link.IsOrientedArc f)
    {x : P.Source} (hx : x ∉ range f) (hx' : (angle x).1 = (angle (f 0)).1) :
    angleDiff (angle x).2 (angle (f 0)).2 ≤ angleDiff (angle (f 1)).2 (angle (f 0)).2 := by
  obtain ⟨c, θ, hθ, h01, h10, h⟩ := hf.exists_angle_eq
  obtain ⟨ψ, hψ⟩ := exp_surjective (angle x).2
  obtain ⟨φ, ⟨h1, h2⟩, h3⟩ := periodic_exp.exists_mem_Ioc Real.two_pi_pos ψ (θ 1 - 2 * Real.pi)
  rw [sub_add_cancel] at h2
  rw [hψ] at h3
  have h4 : φ < θ 0 := by
    by_contra! h4
    obtain ⟨t, -, rfl⟩ := intermediate_value_Icc (zero_le_one (α := I)) hθ.continuousOn ⟨h4, h2⟩
    exact hx ⟨t, angle_injective (Prod.ext (by rw [hx', h, h]) (by rw [h, h3]))⟩
  rw [h, h, h3, angleDiff_exp h4.le (by linarith), angleDiff_exp_of_lt h01 h10.le]
  linarith

end LinkPattern

namespace UniTrivalentGraph

open LinkPattern

variable {k : ℕ} {D D' S T U : UniTrivalentGraph P.Source}

/-- The weight is an isotopy invariant. -/
theorem IsIsotopic.conwayWeight_eq (h : IsIsotopic D D') :
    D'.conwayWeight angle = D.conwayWeight angle := by
  obtain ⟨e, φ, ⟨F⟩, he⟩ := h
  refine conwayWeight_eq_of_equiv e (fun x => (he x).1) (fun x => (he x).2.1) fun x y => ?_
  have h1 : D'.IsNext angle (e x) (e y) ↔ D.IsNext (angle ∘ φ) x y := by
    constructor
    · rintro ⟨a, b, ha, hb, hab, hmax⟩
      rw [(he _).2.2] at ha hb
      obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      exact ⟨a, b, ha', hb', hab, fun k c hk => hmax (e k) (φ c) (by rw [(he _).2.2, hk]; rfl)⟩
    · rintro ⟨a, b, ha, hb, hab, hmax⟩
      refine ⟨φ a, φ b, by rw [(he _).2.2, ha]; rfl, by rw [(he _).2.2, hb]; rfl, hab,
        fun k c hk => ?_⟩
      obtain ⟨k, rfl⟩ := e.surjective k
      rw [(he k).2.2] at hk
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hk
      exact hmax k c hc
  have h2 (s t : I) : D.IsNext (fun x => angle (F (s, x))) x y →
      D.IsNext (fun x => angle (F (t, x))) x y :=
    isNext_of_continuous (G := fun t x => angle (F (t, x)))
      (fun a => continuous_angle_snd.comp (by fun_prop))
      (fun s t a => (isLocallyConstant_angle_fst.comp_continuous (f := fun t : I => F (t, a))
        (by fun_prop)).apply_eq_of_preconnectedSpace s t)
      fun t => angle_injective.comp (by
        obtain ⟨⟨g, hg⟩, -⟩ := F.prop t
        exact fun x y hxy => g.injective (by rw [hg]; exact hxy))
  rw [h1]
  have h3 := h2 0 1
  have h4 := h2 1 0
  simp only [F.apply_zero, F.apply_one] at h3 h4
  exact ⟨h4, h3⟩

/-- The weight vanishes on a graph with an isolated chord. -/
theorem HasFramingChord.conwayWeight_eq (h : D.HasFramingChord) : D.conwayWeight angle = 0 := by
  obtain ⟨x, f, -, hf, h0, h1, hfree⟩ := h
  refine conwayWeight_eq_zero angle_injective (k := x) ⟨f 0, f 1, h0, h1, hf.angle_one_fst,
    fun y c hy hc => ?_⟩
  by_cases hyx : y = x
  · rw [hyx, h0, Option.some_inj] at hy
    rw [← hy, angleDiff_self]
    exact angleDiff_nonneg _ _
  by_cases hyx' : y = D.pair x
  · rw [hyx', h1, Option.some_inj] at hy
    rw [hy]
  · exact hf.angleDiff_le (fun h => (hfree y c hy h).elim hyx hyx') hc

/-- The weight satisfies the STU relation. -/
theorem IsSTU.conwayWeight_eq (h : IsSTU S T U) :
    S.conwayWeight angle = T.conwayWeight angle - U.conwayWeight angle := by
  obtain ⟨h₀, f, -, hf, h0, hr, hfree, hT, hU⟩ := h
  exact conwayWeight_eq_sub angle_injective ⟨S.rot_eq_of_foot _ _ h0, hr⟩ ⟨h0, hf.angle_one_fst,
    fun y hy c hc hc' => hf.angleDiff_le (fun h => hy (hfree y c hc h)) hc'⟩ hT hU

/-- The weight is a homomorphism on `A_k`. -/
theorem exists_conwayHom : ∃ φ : JacobiGroup P k →+ ℤ, ∀ D, IsGenerator P k D →
    φ (jacobiClass k D) = D.conwayWeight angle := by
  let g : GeneratorClass P k → ℤ := Quot.lift (fun D => D.1.conwayWeight angle)
    fun D D' h => h.conwayWeight_eq.symm
  have hg (D) : FreeAbelianGroup.lift g (.of (Quot.mk _ D)) = D.1.conwayWeight angle :=
    FreeAbelianGroup.lift_apply_of g _
  refine ⟨QuotientAddGroup.lift _ (FreeAbelianGroup.lift g) ((AddSubgroup.closure_le _).2 ?_),
    fun D hD => ?_⟩
  · rintro x (⟨D, h, rfl⟩ | ⟨S, T, U, h, rfl⟩)
    · exact (hg D).trans h.conwayWeight_eq
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_sub, hg, hg, hg, h.conwayWeight_eq]
      omega
  · rw [jacobiClass_of_isGenerator hD]
    exact hg ⟨D, hD⟩

end UniTrivalentGraph

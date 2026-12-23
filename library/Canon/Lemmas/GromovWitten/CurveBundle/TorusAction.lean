/-
Actions of the multiplicative group on the fibres of a curve bundle.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.VectorLimit
import Canon.Lemmas.GromovWitten.Orbibundle.ActionNatural
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.SideBundle

/-!
# Torus actions on curve bundles

The multiplicative group acts on the fibres of a curve bundle by linear maps that respect the
isomorphisms of curves, with a weight on every coordinate.  This gives a linear action on the
orbibundle over the moduli space of stable curves.

## Main definitions

* `GromovWitten.CurveBundle.TorusAction`: the actions.
* `GromovWitten.CurveBundle.TorusAction.toLinearAction`: the action on the orbibundle.
-/

open Filter Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι : Type} {w : ι → ℕ}

/-- An **action of the multiplicative group** on a curve bundle: linear maps of the fibres that
respect the isomorphisms of curves.  The scalar `t` multiplies the coordinate `i` of a frame by
`t ^ k i`. -/
structure TorusAction (V : CurveBundle g n w) (k : ι → ℤ) where
  /-- The linear maps of the fibres. -/
  act : ∀ C, ℂˣ → V.fibre C →ₗ[ℂ] V.fibre C
  map_act : ∀ {C C' : StableNodalCurve g n}
    (e : RiemannSurface.Biholomorph C.carrier C'.carrier) (he : IsNodalIso C C' e) (t : ℂˣ)
    (v : V.fibre C), V.map e he (act C t v) = act C' t (V.map e he v)
  frame_act : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN) (a : Fin F.paramDim → ℂ)
    (t : ℂˣ) (v) (i : ι), V.frame F hN a (act _ t v) i =
      ((t ^ k i : ℂˣ) : ℂ) * V.frame F hN a v i

namespace TorusAction

variable {V : CurveBundle g n w} {k : ι → ℤ} (A : V.TorusAction k)

/-- The linear maps are determined by the coordinates. -/
theorem act_eq {C : StableNodalCurve g n} {t : ℂˣ} {v v' : V.fibre C}
    (h : ∀ {C' : StableNodalCurve g n} (F : CoverDiscs C') (hN) (a : Fin F.paramDim → ℂ)
      (e : RiemannSurface.Biholomorph C.carrier (F.curveFamily hN a).carrier)
      (he : IsNodalIso C (F.curveFamily hN a) e) (i : ι),
      ((t ^ k i : ℂˣ) : ℂ) * V.frame F hN a (V.map e he v) i = V.frame F hN a (V.map e he v') i) :
    A.act C t v = v' := by
  obtain ⟨F, f, P, r, hN, -⟩ := exists_coverDiscs C 0
  obtain ⟨e, he, -⟩ := F.exists_iso_curveFamily_zero ⟨f, P, r, hN⟩
  refine (V.map e he).injective ((V.frame F ⟨f, P, r, hN⟩ 0).injective (funext fun i => ?_))
  rw [A.map_act, A.frame_act]
  exact h F _ 0 e he i

@[simp]
theorem one_act (C : StableNodalCurve g n) (v : V.fibre C) : A.act C 1 v = v :=
  A.act_eq fun _ _ _ _ _ _ => by rw [one_zpow, Units.val_one, one_mul]

theorem mul_act (C : StableNodalCurve g n) (s t : ℂˣ) (v : V.fibre C) :
    A.act C (s * t) v = A.act C s (A.act C t v) :=
  A.act_eq fun _ _ _ _ _ _ => by
    rw [A.map_act, A.frame_act, A.map_act, A.frame_act, ← mul_assoc, mul_zpow, Units.val_mul]

/-- The action on the total space. -/
def total (t : ℂˣ) : V.Total → V.Total :=
  Total.map (fun C => A.act C t) fun _ _ e he v => (A.map_act e he t v).symm

@[simp]
theorem total_mk (t : ℂˣ) {C : StableNodalCurve g n} (v : V.fibre C) :
    A.total t (.mk v) = .mk (A.act C t v) :=
  rfl

/-- The action keeps converging vectors converging. -/
theorem tendsToVector [Fintype ι] {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C}
    (hx : V.TendsToVector h x x₀) {t : ℕ → ℂˣ} {t₀ : ℂˣ} (ht : Tendsto t atTop (𝓝 t₀)) :
    V.TendsToVector h (fun j => A.act _ (t j) (x j)) (A.act C t₀ x₀) := by
  intro E F hN a ha p h' H φ hφ e he γ hγ hl
  refine tendsto_pi_nhds.2 fun i => ?_
  simp only [A.map_act, A.frame_act]
  have h1 : Continuous fun t : ℂˣ => ((t ^ k i : ℂˣ) : ℂ) :=
    Units.continuous_val.comp (continuous_zpow _)
  exact ((h1.tendsto t₀).comp (ht.comp hφ.tendsto_atTop)).mul
    (tendsto_pi_nhds.1 (hx E F hN a ha p h' H φ hφ e he γ hγ hl) i)

/-- The action is continuous. -/
theorem continuous_total [Fintype ι] : Continuous fun p : ℂˣ × V.Total => A.total p.1 p.2 := by
  have : FirstCountableTopology ℂˣ := Units.isEmbedding_val₀.firstCountableTopology
  refine continuous_iff_seqContinuous.2 fun X X₀ hX => ?_
  obtain ⟨C, D, h, x, x₀, H, hx, hk, hx₀⟩ := exists_tendsToVector hX.snd_nhds
  refine (((A.tendsToVector hx hX.fst_nhds).tendsto_mk H).congr' (hk.mono fun j hj => ?_)).trans_eq
    ?_
  · rw [comp_apply, ← hj]
    rfl
  · rw [← hx₀]
    rfl

/-- **Only the zero vectors** are fixed by the unit circle when no weight is zero. -/
theorem mem_range_zeroSection (hk : ∀ i, k i ≠ 0) (hg : 2 < 2 * g + n) {x : V.Total}
    (h : ∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → A.total t x = x) : x ∈ range V.zeroSection := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  have := finite_automorphisms hg C
  obtain ⟨F, q, P, r, hN, -⟩ := exists_coverDiscs C 0
  obtain ⟨e, he, -⟩ := F.exists_iso_curveFamily_zero ⟨q, P, r, hN⟩
  let φ : V.fibre C ≃ₗ[ℂ] (ι → ℂ) := (V.map e he).trans (V.frame F ⟨q, P, r, hN⟩ 0)
  refine Total.mk_mem_range_zeroSection.2 (φ.map_eq_zero_iff.1 (funext fun i =>
    by_contra fun hi => ?_))
  -- the multiples of the coordinate by the points of the circle are finitely many
  let f (θ : ℝ) : ℂ := Circle.exp (k i * θ) * φ v i
  have hfin : (range f).Finite := by
    refine (finite_range fun γ : automorphisms C =>
      φ (V.map γ.2.choose γ.2.choose_spec.1 v) i).subset ?_
    rintro _ ⟨θ, rfl⟩
    obtain ⟨γ, hγ, h1⟩ := Total.mk_eq_mk_iff.1 (h (Circle.toUnits (Circle.exp θ))
      (Circle.norm_coe _)).symm
    let σ : automorphisms C := ⟨γ.toEquiv, γ, hγ, rfl⟩
    refine ⟨σ, ?_⟩
    have h2 (γ' : RiemannSurface.Biholomorph C.carrier C.carrier) (hγ' : IsNodalIso C C γ')
        (h : γ'.toEquiv = γ.toEquiv) : φ (V.map γ' hγ' v) i = f θ := by
      obtain rfl := biholomorph_toEquiv_injective h
      rw [h1]
      change V.frame F _ 0 (V.map e he (A.act C _ v)) i = _
      rw [A.map_act, A.frame_act]
      refine congrArg (· * φ v i) ?_
      rw [Units.val_zpow_eq_zpow_val, Circle.coe_exp]
      change (Circle.exp θ : ℂ) ^ k i = _
      rw [Circle.coe_exp, ← Complex.exp_int_mul]
      push_cast
      ring_nf
    exact h2 _ σ.2.choose_spec.1 σ.2.choose_spec.2
  have h1 := hfin.countable.isTotallyDisconnected _ Subset.rfl
    (isPreconnected_range (by fun_prop : Continuous f)) (mem_range_self 0)
    (mem_range_self (Real.pi / k i))
  have h3 : f 0 = φ v i := by simp [f]
  have h4 : f (Real.pi / k i) = -φ v i := by
    change (Circle.exp ((k i : ℝ) * (Real.pi / k i)) : ℂ) * φ v i = _
    rw [mul_div_cancel₀ _ (Int.cast_ne_zero.2 (hk i)), Circle.coe_exp, Complex.exp_pi_mul_I,
      neg_one_mul]
  rw [h3, h4] at h1
  exact hi (self_eq_neg.1 h1)

variable (V) in
/-- The scalars act by the grading, with a power. -/
def dilation (m : ℤ) : V.TorusAction fun i => m * w i where
  act C t := V.dilate C ((t ^ m : ℂˣ) : ℂ)
  map_act e he t v := V.map_dilate e he _ v
  frame_act F hN a t v i := by
    rw [V.frame_dilate, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

variable (V) in
/-- The scalars act by multiplication with a power. -/
def character (m : ℤ) : V.TorusAction fun _ => m where
  act _ t := ((t ^ m : ℂˣ) : ℂ) • LinearMap.id
  map_act e he _ v := map_smul (V.map e he) _ v
  frame_act F hN a t v i := congrFun (map_smul (V.frame F hN a) ((t ^ m : ℂˣ) : ℂ) v) i

/-- Two actions together on the direct sum. -/
def sum {ι' : Type} {w' : ι' → ℕ} {V' : CurveBundle g n w'} {k' : ι' → ℤ}
    (A' : V'.TorusAction k') : (V.sum V').TorusAction (Sum.elim k k') where
  act C t := (A.act C t).prodMap (A'.act C t)
  map_act e he t v := Prod.ext (A.map_act e he t v.1) (A'.map_act e he t v.2)
  frame_act F hN a t v i := by
    rcases i with i | i
    · exact A.frame_act F hN a t v.1 i
    · exact A'.frame_act F hN a t v.2 i

/-- Actions on the summands of a finite direct sum. -/
def pi {κ : Type} [Finite κ] {ι : κ → Type} {w : ∀ j, ι j → ℕ} {V : ∀ j, CurveBundle g n (w j)}
    {k : ∀ j, ι j → ℤ} (A : ∀ j, (V j).TorusAction (k j)) :
    (CurveBundle.pi V).TorusAction fun i : Σ j, ι j => k i.1 i.2 where
  act C t := LinearMap.pi fun j => (A j).act C t ∘ₗ LinearMap.proj j
  map_act e he t v := funext fun j => (A j).map_act e he t (v j)
  frame_act F hN a t v i := (A i.1).frame_act F hN a t (v i.1) i.2

end TorusAction

/-! ### The orbibundle over the small copy of the moduli space -/

private theorem exists_chart_eq_mk {r d : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w)
    {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} (X : CurveChart c)
    {u : Fin d → ℂ} (hu : u ∈ (V.exists_orbibundleChart X).choose.source) :
    ∃ (C : StableNodalCurve g n) (ℓ : (Fin r → ℂ) ≃ₗ[ℂ] V.fibre C), ∀ y,
      (V.exists_orbibundleChart X).choose.toFun (u, y) = Total.mk (ℓ y) := by
  obtain ⟨-, A, -, hA⟩ := (V.exists_orbibundleChart X).choose_spec u hu
  exact ⟨_, A.symm.toLinearEquiv.trans (V.frame X.discs X.normalises (X.param u)).symm, hA⟩

private theorem exists_chart_eq_smallHomeomorph {r : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w)
    (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) {b : SmallModuli g n}
    {u : Fin (3 * g + n - 3) → ℂ} (hu : u ∈ ((V.smallOrbibundle hw hg).chartAt b).source) :
    ∃ (C : StableNodalCurve g n) (ℓ : (Fin r → ℂ) ≃ₗ[ℂ] V.fibre C), ∀ y,
      ((V.smallOrbibundle hw hg).chartAt b).toFun (u, y) = V.smallHomeomorph hw hg (.mk (ℓ y)) := by
  obtain ⟨C, ℓ, h⟩ := V.exists_chart_eq_mk (curveChart hg ((toSmallModuli g n).symm b)) hu
  exact ⟨C, ℓ, fun y => congrArg (V.smallHomeomorph hw hg) (h y)⟩

variable [Fintype ι] (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n)

/-- The vectors over a point of a chart are those of the fibre of a curve. -/
theorem exists_chart_eq_smallTotal {b : SmallModuli g n} {u : Fin (3 * g + n - 3) → ℂ}
    (hu : u ∈ ((V.small hw hg).chartAt b).source) :
    ∃ (C : StableNodalCurve g n) (ℓ : (Fin (Fintype.card ι) → ℂ) ≃ₗ[ℂ] V.fibre C), ∀ y,
      ((V.small hw hg).chartAt b).toFun (u, y) = V.smallTotal hw hg (.mk (ℓ y)) :=
  (V.reindex (Fintype.equivFin ι).symm).exists_chart_eq_smallHomeomorph (fun _ => hw _) hg hu

/-- The vectors of the fibre of a curve are those over a point of a chart. -/
theorem exists_smallTotal_eq_chart (C : StableNodalCurve g n) :
    ∃ b, ∃ u ∈ ((V.small hw hg).chartAt b).source,
      ∃ ℓ : V.fibre C ≃ₗ[ℂ] (Fin (Fintype.card ι) → ℂ), ∀ v,
        V.smallTotal hw hg (.mk v) = ((V.small hw hg).chartAt b).toFun (u, ℓ v) := by
  let b := toSmallModuli g n (.mk C)
  have h0 := ((V.small hw hg).chartAt b).zero_mem
  obtain ⟨C', ℓ, hℓ⟩ := V.exists_chart_eq_smallTotal hw hg h0
  have h1 := ((V.small hw hg).chartAt b).proj_apply 0 h0 0
  rw [hℓ, V.proj_smallTotal, (V.small hw hg).apply_zero] at h1
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 ((toSmallModuli g n).injective h1)
  refine ⟨b, 0, h0, (V.map e he).symm.trans ℓ.symm, fun v => ?_⟩
  rw [hℓ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine congrArg _ (Total.mk_eq_mk_iff.2 ⟨e, he, (V.map e he).apply_symm_apply v⟩).symm

variable {V} {hw} {ι' : Type} [Fintype ι'] {w' : ι' → ℕ} {V' : CurveBundle g n w'}
  {hw' : ∀ i, 0 < w' i}

/-- A map of the orbibundles that comes from linear maps of the fibres is linear on the fibres. -/
theorem isFibreLinear_small {φ : (V.small hw hg).Total → (V'.small hw' hg).Total}
    {f : ∀ C, V.fibre C →ₗ[ℂ] V'.fibre C} (h : ∀ {C} (v : V.fibre C),
      φ (V.smallTotal hw hg (.mk v)) = V'.smallTotal hw' hg (.mk (f C v))) :
    Orbibundle.IsFibreLinear (V.small hw hg) (V'.small hw' hg) φ := by
  intro b u hu
  obtain ⟨C, ℓ, hℓ⟩ := V.exists_chart_eq_smallTotal hw hg hu
  obtain ⟨b', u', hu', ℓ', hℓ'⟩ := V'.exists_smallTotal_eq_chart hw' hg C
  exact ⟨b', u', hu', ℓ'.toLinearMap ∘ₗ f C ∘ₗ ℓ.toLinearMap, fun y =>
    (congrArg φ (hℓ y)).trans ((h _).trans (hℓ' _))⟩

namespace TorusAction

variable {k : ι → ℤ} (A : V.TorusAction k)

/-- The scalar as a linear automorphism of a fibre. -/
def equiv (C : StableNodalCurve g n) (t : ℂˣ) : V.fibre C ≃ₗ[ℂ] V.fibre C :=
  .ofLinearMap (A.act C t) (A.act C t⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← A.mul_act, mul_inv_cancel, A.one_act, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← A.mul_act, inv_mul_cancel, A.one_act, LinearMap.id_apply])

omit [Fintype ι] in
theorem one_total (x : V.Total) : A.total 1 x = x := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  rw [total_mk, one_act]

omit [Fintype ι] in
theorem mul_total (s t : ℂˣ) (x : V.Total) : A.total (s * t) x = A.total s (A.total t x) := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  rw [total_mk, total_mk, total_mk, mul_act]

variable (hw)

/-- **The linear action on the orbibundle** over the moduli space of stable curves. -/
def toLinearAction : (V.small hw hg).LinearAction where
  act t x := V.smallTotal hw hg (A.total t ((V.smallTotal hw hg).symm x))
  continuous_act := (V.smallTotal hw hg).continuous.comp (A.continuous_total.comp
    (continuous_fst.prodMk ((V.smallTotal hw hg).symm.continuous.comp continuous_snd)))
  one_act x := by rw [one_total, Homeomorph.apply_symm_apply]
  mul_act s t x := by rw [mul_total, Homeomorph.symm_apply_apply]
  exists_linear b u hu t := by
    obtain ⟨C, ℓ, hℓ⟩ := V.exists_chart_eq_smallTotal hw hg hu
    refine ⟨((ℓ.trans (A.equiv C t)).trans ℓ.symm).toContinuousLinearEquiv, fun y => ?_⟩
    rw [hℓ, hℓ, Homeomorph.symm_apply_apply, total_mk]
    exact congrArg (fun v => V.smallTotal hw hg (.mk v)) (ℓ.apply_symm_apply _).symm

end TorusAction

end GromovWitten.CurveBundle

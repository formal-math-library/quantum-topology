/-
The Hodge bundle under the non-separating gluing.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerSum
import Canon.Lemmas.GromovWitten.CurveBundle.Section
import Canon.Lemmas.GromovWitten.Hodge.ClassLaws
import Canon.Lemmas.GromovWitten.Hodge.JoinBundle
import Canon.Lemmas.GromovWitten.Hodge.Total

/-!
# The Hodge bundle under the non-separating gluing

Choose for all stable curves continuously a differential with the residues `1` and `-1` at the last
two marks.  Adding multiples of it to the regular differentials gives those of the curve in which
the two marks are joined.  So the Hodge bundle pulled back along the non-separating gluing is the
sum of the Hodge bundle and a trivial line, and its Chern classes are pulled back to those of the
Hodge bundle.

## Main results

* `GromovWitten.exists_joinSection`: the choice of the differentials.
* `GromovWitten.exists_continuous_joinTotal`: the map of the total spaces.
* `GromovWitten.evenPullback_glueNonsepMap_hodgeClass`: the Chern classes.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten

variable (g n : ℕ)

/-- **Differentials with residue `1` at the new node** can be chosen continuously for all curves. -/
theorem exists_joinSection : ∃ s : ∀ C : StableNodalCurve g (n + 2),
    regularOneForms (joinMarks C).node, (joinBundle g n).IsSectionOn univ s ∧
      ∀ C, joinResidue C (s C) = 1 := by
  refine (joinBundle g n).exists_section (A := fun C => {θ | joinResidue C θ = 1})
    (fun C => ?_) (fun e he θ hθ => (joinResidue_joinMap he θ).trans hθ) fun F hN =>
      ⟨frameDomain F hN, isOpen_frameDomain.mem_nhds zero_mem_frameDomain,
        fun a => (joinFrame F hN a).symm (Sum.elim 0 1), ?_, fun a ha => ?_⟩
  · exact (convex_singleton (1 : ℂ)).linear_preimage ((joinResidue C).restrictScalars ℝ)
  · exact continuousOn_const.congr fun a _ => (joinFrame F hN a).apply_symm_apply _
  · exact congrFun ((joinFrame_apply ha _).symm.trans ((joinFrame F hN a).apply_symm_apply _))
      (.inr ())

variable {g n}

/-- The differentials of a curve and the multiples of one with residue `1` at the new node make up
the differentials of the glued curve. -/
theorem joinForm_coprod_bijective {C : StableNodalCurve g (n + 2)}
    {σ : regularOneForms (joinMarks C).node} (hσ : joinResidue C σ = 1) :
    Function.Bijective ((joinForm C).coprod
      ((LinearMap.toSpanSingleton ℂ _ σ).comp (LinearMap.proj () : (Unit → ℂ) →ₗ[ℂ] ℂ))) := by
  have hr : ∀ θ, joinResidue C (joinForm C θ) = 0 := fun θ =>
    LinearMap.mem_ker.1 (ker_joinResidue.ge (LinearMap.mem_range_self _ θ))
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun η => ?_⟩
  · replace hv : joinForm C v.1 + v.2 () • σ = 0 := hv
    have h1 := congrArg (joinResidue C) hv
    rw [map_add, hr, map_smul, hσ, zero_add, smul_eq_mul, mul_one, map_zero] at h1
    rw [h1, zero_smul, add_zero] at hv
    exact Prod.ext ((injective_iff_map_eq_zero _).1 joinForm_injective _ hv) (funext fun _ => h1)
  · obtain ⟨θ, hθ⟩ := ker_joinResidue.le (LinearMap.mem_ker.2
      (show joinResidue C (η - joinResidue C η • σ) = 0 by
        rw [map_sub, map_smul, hσ, smul_eq_mul, mul_one, sub_self]))
    exact ⟨(θ, fun _ => joinResidue C η), eq_sub_iff_add_eq.1 hθ⟩

/-- Converging coordinates give converging differentials on the glued curves. -/
private theorem tendsto_joinTotal {s : ∀ C : StableNodalCurve g (n + 2),
      regularOneForms (joinMarks C).node} (hs : (joinBundle g n).IsSectionOn univ s)
    {C : StableNodalCurve g (n + 2)} {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r}
    {a : Fin F.paramDim → ℂ} (ha : a ∈ frameDomain F hN) {p : ℕ → Fin F.paramDim → ℂ}
    (hp : Tendsto p atTop (𝓝 a)) {y : ℕ → Fin g → ℂ} {y₀ : Fin g → ℂ} (hy : Tendsto y atTop (𝓝 y₀))
    {t : ℕ → ℂ} {t₀ : ℂ} (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun k => CurveBundle.Total.mk (V := hodgeBundle (g + 1) n)
      (C := joinMarks (F.curveFamily hN (p k)))
        (joinForm _ ((hodgeFrame F hN (p k)).symm (y k)) + t k • s _)) atTop
      (𝓝 (CurveBundle.Total.mk (C := joinMarks (F.curveFamily hN a))
        (joinForm _ ((hodgeFrame F hN a).symm y₀) + t₀ • s _))) := by
  obtain ⟨h, H⟩ := exists_isModelLimit hN ha.1 hp
  have h1 := tendsToForm_hodgeFrame H ha hy
  have h2 : Tendsto (fun k => joinFrame F hN (p k) (s (F.curveFamily hN (p k)))) atTop
      (𝓝 (joinFrame F hN a (s (F.curveFamily hN a)))) :=
    (hs.continuousAt F hN a ⟨ha, ha.1⟩ (mem_univ _)).tendsto.comp hp
  have h3 := tendsToForm_joinFrame H ha h2
  simp only [LinearEquiv.symm_apply_apply] at h3
  exact H.isNearLimit.joinMarks.tendsto_total_mk ((tendsToForm_joinForm H.isNearLimit h1).add
    (h3.smul ht))

variable (g n)

/-- **The Hodge bundle under the non-separating gluing**: a continuous map to its total space from
that of the sum of the Hodge bundle and a trivial line, given by linear isomorphisms of the fibres
over the gluing of curves. -/
theorem exists_continuous_joinTotal :
    ∃ (f : ((hodgeBundle g (n + 2)).sum (.trivial g (n + 2) fun _ : Unit => 1)).Total →
        (hodgeBundle (g + 1) n).Total)
      (E : ∀ C : StableNodalCurve g (n + 2), (regularOneForms C.node × (Unit → ℂ)) ≃ₗ[ℂ]
        regularOneForms (joinMarks C).node), Continuous f ∧ ∀ C v,
          f (.mk (C := C) v) = .mk (C := joinMarks C) (E C v) := by
  obtain ⟨s, hs, hs1⟩ := exists_joinSection g n
  let E : ∀ C : StableNodalCurve g (n + 2), (regularOneForms C.node × (Unit → ℂ)) ≃ₗ[ℂ]
      regularOneForms (joinMarks C).node := fun C =>
    .ofBijective _ (joinForm_coprod_bijective (hs1 C))
  refine ⟨Quotient.lift (fun x => .mk (C := joinMarks x.1) (E x.1 x.2)) ?_, E, ?_, fun C v => rfl⟩
  · rintro ⟨C, v⟩ ⟨C', v'⟩ ⟨e, he, h⟩
    refine CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, he.joinMarks, ?_⟩
    rw [← h]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (joinMap_joinForm he v.1)
      ((map_smul _ _ _).trans (congrArg _ (hs.map_eq e he (mem_univ _)))))
  · refine CurveBundle.Total.continuous_iff.2 fun C F hN q hq => ContinuousAt.continuousWithinAt ?_
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have hy := tendsto_pi_nhds.1 hu.snd_nhds
    exact tendsto_joinTotal hs hq.1.1.1 hu.fst_nhds (tendsto_pi_nhds.2 fun i => hy (.inl i))
      (hy (.inr ()))

variable {g n}

/-- **The Chern classes of the Hodge bundle at a non-separating node** are those of the Hodge bundle
of the curves before gluing. -/
theorem evenPullback_glueNonsepMap_hodgeClass {g' : ℕ} (h : g' + 1 = g) (hg : 2 < 2 * g' + (n + 2))
    (j : ℕ) : evenPullback (glueNonsepMap h) (hodgeClass g n j) = hodgeClass g' (n + 2) j := by
  subst h
  obtain ⟨f, E, hf, hE⟩ := exists_continuous_joinTotal g' n
  have hg₁ : 2 < 2 * (g' + 1) + n := by omega
  have h1 : ∀ _ : Unit, 0 < 1 := fun _ => one_pos
  refine evenPullback_hodgeClass (hg := hg₁) (hg₁ := hg) (k := 1) rfl ?_ j
  rw [CurveBundle.map_eulerPolynomial (Sum.rec (fun _ => one_pos) h1) _ hg hg₁ ⟨f, hf⟩,
    CurveBundle.eulerPolynomial_sum _ _ (fun _ => one_pos) h1,
    CurveBundle.eulerPolynomial_trivial h1]
  · simp
  · intro x
    obtain ⟨C, v, rfl⟩ := CurveBundle.Total.exists_mk x
    exact (congrArg CurveBundle.Total.proj (hE C v)).trans (glueNonsepMap_mk C).symm
  · intro t x
    obtain ⟨C, v, rfl⟩ := CurveBundle.Total.exists_mk x
    have hv : ((hodgeBundle g' (n + 2)).sum (.trivial g' (n + 2) fun _ : Unit => 1)).dilate C t v =
        t • v := Prod.ext rfl (funext fun i => congrArg (· * v.2 i) (pow_one t))
    rw [CurveBundle.Total.smul_mk, hv, ContinuousMap.coe_mk, hE, hE]
    exact congrArg CurveBundle.Total.mk ((E C).map_smul t v)
  · intro x hx
    obtain ⟨C, v, rfl⟩ := CurveBundle.Total.exists_mk x
    rw [ContinuousMap.coe_mk, hE] at hx
    exact CurveBundle.Total.mk_mem_range_zeroSection.2 ((E C).map_eq_zero_iff.1
      (CurveBundle.Total.mk_mem_range_zeroSection.1 hx))
  · simp
  · simp

end GromovWitten

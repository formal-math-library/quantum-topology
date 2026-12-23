/-
The limit of tori with two marks as the modulus tends to infinity.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.CuspLimit
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Collision

/-!
# Tori with two marks and large modulus

The tori with the marks `ζ` and `0`, continued to `ζ = 0` by the section, converge as the imaginary
part of the modulus tends to infinity and `ζ` to a real number of absolute value less than `1`.

## Main results

* `GromovWitten.exists_tendsto_collision₂`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- A limit over punctured neighbourhoods is one over neighbourhoods when the map is continuous
in the second variable. -/
theorem tendsto_prod_nhds_of_punctured {A X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace Y] {F : Filter A} {x : X} [NeBot (𝓝[≠] x)] {f : A × X → Y} {y : Y}
    (h : Tendsto f (F ×ˢ 𝓝[≠] x) (𝓝 y))
    (hf : ∀ᶠ a in F, ContinuousAt (fun b => f (a, b)) x) : Tendsto f (F ×ˢ 𝓝 x) (𝓝 y) := by
  refine (closed_nhds_basis y).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ => ?_
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (h hV)
  refine mem_prod_iff.2 ⟨_, inter_mem hs hf, insert x t, insert_mem_nhds_iff.2 ht, ?_⟩
  rintro ⟨a, b⟩ ⟨⟨ha, hc⟩, rfl | hb⟩
  · replace hc : ContinuousAt (fun b => f (a, b)) b := hc
    refine hVc.mem_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {b}ᶜ))) ?_
    filter_upwards [ht] with u hu using hst (mk_mem_prod ha hu)
  · exact hst (mk_mem_prod ha hb)

variable {B : StableNodalCurve 0 3}

/-- Forgetting the first of three marks. -/
theorem forgetClass_rotate_torusClass {τ x z : ℂ} (h : IsAdmissibleTorus τ ![0, x, z]) :
    forgetClass (by norm_num) (relabelMap 1 (finRotate 3)⁻¹ (torusClass τ ![0, x, z])) =
      torusClass τ ![z - x, 0] := by
  have hrot : IsAdmissibleTorus τ fun j => ![0, x, z] (((finRotate 3)⁻¹).symm j) :=
    ⟨h.1, fun i j hij => ((finRotate 3)⁻¹).symm.injective (h.2 _ _ hij)⟩
  rw [relabelMap_torusClass h, forgetClass_torusClass _ hrot]
  refine torusClass_eq_of_affine (isAdmissibleTorus_two h.1 fun hp =>
    absurd (h.2 1 2 (by simpa using hp)) (by decide)) (mapsPeriods_neg_one τ) z fun j => ?_
  fin_cases j <;> simp [isPeriod_zero, Equiv.Perm.inv_def, sub_eq_add_neg, add_comm]

/-- Forgetting the second of three marks. -/
theorem forgetClass_rotate_torusClass' {τ x z : ℂ} (h : IsAdmissibleTorus τ ![0, x, z]) :
    forgetClass (by norm_num) (relabelMap 1 (finRotate 3) (torusClass τ ![0, x, z])) =
      torusClass τ ![z, 0] := by
  have hrot : IsAdmissibleTorus τ fun j => ![0, x, z] ((finRotate 3).symm j) :=
    ⟨h.1, fun i j hij => (finRotate 3).symm.injective (h.2 _ _ hij)⟩
  rw [relabelMap_torusClass h, forgetClass_torusClass _ hrot]
  congr 1
  funext j
  fin_cases j <;> simp

/-- A period of small imaginary part is an integer. -/
theorem exists_eq_intCast_of_isPeriod {τ z : ℂ} (hτ : 1 < τ.im) (hz : |z.im| < 1)
    (h : IsPeriod τ z) : ∃ m : ℤ, z = m := by
  obtain ⟨m, k, rfl⟩ := h
  have hk : k = 0 := by
    by_contra hk
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
      add_zero, zero_add, abs_mul, abs_of_pos (one_pos.trans hτ)] at hz
    nlinarith
  exact ⟨m, by simp [hk]⟩

/-- **Convergence of tori with three marks**, two of which collide. -/
theorem exists_tendsto_torusClass_three {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    (∀ᶠ p : ℂ × ℂ in comap Complex.im atTop ×ˢ 𝓝[≠] (x : ℂ),
      IsAdmissibleTorus p.1 ![0, (x : ℂ), p.2]) ∧
    ∃ L : StableNodalCurve.Moduli 1 3,
      (∀ p : StableNodalCurve.Moduli 1 1 × StableNodalCurve.Moduli 0 3,
        glueSepMap (Nat.add_zero 1) rfl p ≠
          forgetClass (show 2 < 2 * 1 + 2 by norm_num) L) ∧
      Tendsto (fun p : ℂ × ℂ => torusClass p.1 ![0, (x : ℂ), p.2])
        (comap Complex.im atTop ×ˢ 𝓝[≠] (x : ℂ)) (𝓝 L) := by
  have hadm : ∀ᶠ p : ℂ × ℂ in comap Complex.im atTop ×ˢ 𝓝[≠] (x : ℂ),
      IsAdmissibleTorus p.1 ![0, (x : ℂ), p.2] := by
    have h1 : ∀ᶠ τ : ℂ in comap Complex.im atTop, 1 < τ.im :=
      tendsto_comap.eventually (eventually_gt_atTop 1)
    have h2 : ∀ᶠ z : ℂ in 𝓝[≠] (x : ℂ), |z.im| < 1 ∧ ‖z - x‖ < 1 ∧ cexp z ≠ 1 ∧ z ≠ x := by
      refine Filter.Eventually.and (nhdsWithin_le_nhds ?_) (Filter.Eventually.and
        (nhdsWithin_le_nhds ?_) (Filter.Eventually.and (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin))
      · exact (Complex.continuous_im.abs.tendsto (x : ℂ)).eventually_lt_const (by simp)
      · exact ((continuous_id.sub continuous_const).norm.tendsto (x : ℂ)).eventually_lt_const
          (by simp)
      · refine (continuous_cexp.tendsto (x : ℂ)).eventually_ne fun h => ?_
        obtain ⟨m, hm⟩ := cexp_eq_iff.1 (h.trans cexp_zero.symm)
        exact hx m (by simpa using congrArg Complex.re hm)
    filter_upwards [h1.prod_mk h2] with ⟨τ, z⟩ ⟨hτ, hz, hzx, hz1, hne⟩
    have k1 : ¬IsPeriod τ (x : ℂ) := fun h => by
      obtain ⟨m, hm⟩ := exists_eq_intCast_of_isPeriod hτ (by simp) h
      exact hx m (by exact_mod_cast hm)
    have k2 : ¬IsPeriod τ z := fun h => by
      obtain ⟨m, hm⟩ := exists_eq_intCast_of_isPeriod hτ hz h
      exact hz1 ((cexp_eq_iff.2 ⟨m, by rw [hm, zero_add]⟩).trans cexp_zero)
    have k3 : ¬IsPeriod τ (z - x) := fun h => by
      obtain ⟨m, hm⟩ := exists_eq_intCast_of_isPeriod hτ (by simpa using hz) h
      rw [hm, Complex.norm_intCast] at hzx
      have h4 : |m| < 1 := by exact_mod_cast hzx
      exact hne (sub_eq_zero.1 (by simp [hm, Int.abs_lt_one_iff.1 h4]))
    have k4 : ¬IsPeriod τ (x - z) := fun h => k3 (by simpa using h.neg)
    refine ⟨one_pos.trans hτ, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd (by simpa [isPeriod_neg_iff] using hij) k1
        | exact absurd (by simpa [isPeriod_neg_iff] using hij) k2
        | exact absurd (by simpa using hij) k3
        | exact absurd (by simpa using hij) k4
  refine ⟨hadm, ?_⟩
  obtain ⟨L, hLn, hL⟩ := exists_tendsto_mk_isPointedTorus hx
  have : Nonempty (StableNodalCurve 1 3) := ⟨(exists_mk_eq (nonempty_moduli_one 2).some).choose⟩
  choose! D hD using fun (p : ℂ × ℂ) (h : IsAdmissibleTorus p.1 ![0, (x : ℂ), p.2]) =>
    h.exists_isPointedTorus
  refine ⟨L, hLn, (hL (tendsto_comap.comp tendsto_fst) tendsto_snd (hadm.mono hD)).congr' ?_⟩
  filter_upwards [hadm] with p hp using (torusClass_eq (hD p hp)).symm

/-- **Convergence of tori with two marks**, off the section when the marks stay apart. -/
theorem exists_tendsto_collision₂ {x : ℝ} (hx : |x| < 1) :
    ∃ L : StableNodalCurve.Moduli 1 2, (x ≠ 0 → L ∉ range (sectionFst B)) ∧
      Tendsto (fun p : ℂ × ℂ => collision₂ B ![p.2, p.1])
        (comap Complex.im atTop ×ˢ 𝓝 (x : ℂ)) (𝓝 L) := by
  have := t2Space 1 2
  have := compactSpace_moduli 1 2
  have h12 : 2 < 2 * 1 + 2 := by norm_num
  have hP : ∀ σ : Equiv.Perm (Fin 3), Continuous fun y : StableNodalCurve.Moduli 1 3 =>
      forgetClass h12 (relabelMap 1 σ y) := fun σ =>
    (continuous_forgetClass_moduli h12).comp (map_continuous _)
  rcases eq_or_ne x 0 with rfl | hx0
  · -- the collision
    obtain ⟨hadm, L, -, hL⟩ := exists_tendsto_torusClass_three (x := 1 / 2) fun m h => by
      have : (1 : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast this
      omega
    refine ⟨forgetClass h12 (relabelMap 1 (finRotate 3)⁻¹ L), fun h => absurd rfl h,
      tendsto_prod_nhds_of_punctured
      (f := fun p : ℂ × ℂ => collision₂ B ![p.2, p.1]) ?_ ?_⟩
    · have hs : Tendsto (fun p : ℂ × ℂ => (p.1, ((1 / 2 : ℝ) : ℂ) + p.2))
          (comap Complex.im atTop ×ˢ 𝓝[≠] ((0 : ℝ) : ℂ))
          (comap Complex.im atTop ×ˢ 𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
        refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact ((by fun_prop : Continuous fun z : ℂ => ((1 / 2 : ℝ) : ℂ) + z).tendsto' _ _
            (by simp)).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
        · filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
          simpa using hp
      refine (((hP _).tendsto L).comp (hL.comp hs)).congr' ?_
      filter_upwards [hs.eventually hadm, tendsto_snd.eventually self_mem_nhdsWithin]
        with p hp hp0
      refine (forgetClass_rotate_torusClass hp).trans ?_
      rw [add_sub_cancel_left]
      exact (if_neg (by simpa using hp0)).symm
    · filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with τ hτ
      exact (continuousAt_collision₂ (B := B) hτ).comp_of_eq
        (f := fun z : ℂ => (![z, τ] : Fin 2 → ℂ)) (Continuous.continuousAt (by fun_prop)) (by simp)
  · obtain ⟨hadm, L, hLn, hL⟩ := exists_tendsto_torusClass_three (x := x) fun m h => by
      have h1 : |(m : ℝ)| < 1 := h ▸ hx
      have h2 : |m| < 1 := by exact_mod_cast h1
      exact hx0 (by simp [h, Int.abs_lt_one_iff.1 h2])
    have hne : ∀ᶠ z in 𝓝 (x : ℂ), z ≠ 0 := continuousAt_id.eventually_ne (by simpa using hx0)
    have hper : ∀ τ : ℂ, 1 < τ.im → ¬IsPeriod τ (x : ℂ) := fun τ hτ h => by
      obtain ⟨m, hm⟩ := exists_eq_intCast_of_isPeriod hτ (by simp) h
      have hm' : x = m := by exact_mod_cast hm
      have h1 : |(m : ℝ)| < 1 := hm' ▸ hx
      have h2 : |m| < 1 := by exact_mod_cast h1
      exact hx0 (by simp [hm', Int.abs_lt_one_iff.1 h2])
    have him : ∀ᶠ τ : ℂ in comap Complex.im atTop, 1 < τ.im :=
      tendsto_comap.eventually (eventually_gt_atTop 1)
    have hlim : Tendsto (fun p : ℂ × ℂ => collision₂ B ![p.2, p.1])
        (comap Complex.im atTop ×ˢ 𝓝 (x : ℂ))
        (𝓝 (forgetClass h12 (relabelMap 1 (finRotate 3) L))) := by
      refine tendsto_prod_nhds_of_punctured (f := fun p : ℂ × ℂ => collision₂ B ![p.2, p.1]) ?_ ?_
      · refine (((hP _).tendsto L).comp hL).congr' ?_
        filter_upwards [hadm, tendsto_snd.eventually (nhdsWithin_le_nhds hne)] with p hp hp0
        exact (forgetClass_rotate_torusClass' hp).trans (if_neg hp0).symm
      · filter_upwards [him] with τ hτ
        refine ((continuousAt_torusClass_two (one_pos.trans hτ) (hper τ hτ)).comp_of_eq
          (f := fun z : ℂ => (τ, z)) (Continuous.continuousAt (by fun_prop)) rfl).congr ?_
        filter_upwards [hne] with z hz using (if_neg hz).symm
    refine ⟨_, fun _ ⟨y, hy⟩ => hLn (y, .mk B) (Eq.trans hy ?_), hlim⟩
    -- the two limits of the tori with the second mark at `x`
    have : NeBot (comap Complex.im atTop) :=
      atTop_neBot.comap_of_surj fun r => ⟨r * Complex.I, by simp⟩
    refine tendsto_nhds_unique (f := fun p : ℂ × ℂ => collision₂ B ![(x : ℂ), p.1])
      (l := comap Complex.im atTop ×ˢ 𝓝[≠] (x : ℂ))
      (hlim.comp (tendsto_fst.prodMk tendsto_const_nhds))
      ((((continuous_forgetClass_moduli h12).tendsto L).comp hL).congr' ?_)
    filter_upwards [hadm, tendsto_fst.eventually him] with p hp hp1
    refine (forgetClass_torusClass h12 hp).trans (Eq.trans ?_ (if_neg (by simpa using hx0)).symm)
    refine torusClass_eq_of_affine (isAdmissibleTorus_two hp.1 (hper _ hp1))
      (mapsPeriods_neg_one p.1) x fun j => ?_
    fin_cases j <;> simp [isPeriod_zero]

end GromovWitten

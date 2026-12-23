/-
A map of a compact manifold to a cusped orbit space, standard on the collars of the tori.
-/
import Canon.Lemmas.Hyperbolic.CuspHoroball
import Canon.Lemmas.Hyperbolic.Endgame.CollarLift
import Canon.Lemmas.Hyperbolic.Endgame.CuspSystem
import Canon.Lemmas.Hyperbolic.Endgame.DeepCusps
import Canon.Lemmas.Hyperbolic.Endgame.EquivariantMap
import Mathlib.Topology.UrysohnsLemma

/-!
# Maps that push the collars into the cusps

A representation of the deck group of a covering of a compact space that sends the groups of
some tori to translations is realised by a map to the orbit space which, on half of the collar of
each torus, is linear in the coordinates of its cusp, with heights from two at the middle of the
collar to an arbitrary `h + 2` at the torus, while the rest of the space stays below height `h`.

## Main results

* `Hyperbolic.exists_collarMap`: this map.
-/

noncomputable section

open Set Topology Function Filter
open scoped MatrixGroups unitInterval
open SmoothEulerStructure (torusExp torusExp_surjective)

namespace Hyperbolic

open UpperHalfSpace

/-- The point of a cusp over the lattice coordinates `v`, of height two for `1 / 2 ≤ s` and
increasing linearly to `h + 2` at `s = 0`. -/
def cuspPoint (u w : ℂ) (h : ℝ) (v : ℝ × ℝ) (s : ℝ) : UpperHalfSpace :=
  raisedPoint (v.1 * u + v.2 * w, 2 + h * max 0 (1 - 2 * s))

theorem cuspPoint_z (u w : ℂ) (h : ℝ) (v : ℝ × ℝ) (s : ℝ) :
    (cuspPoint u w h v s).z = v.1 * u + v.2 * w := rfl

theorem cuspPoint_t (u w : ℂ) {h : ℝ} (hh : 0 ≤ h) (v : ℝ × ℝ) (s : ℝ) :
    (cuspPoint u w h v s).t = 2 + h * max 0 (1 - 2 * s) :=
  max_eq_left (by nlinarith [le_max_left 0 (1 - 2 * s)])

theorem one_lt_cuspPoint_t (u w : ℂ) {h : ℝ} (hh : 0 ≤ h) (v : ℝ × ℝ) (s : ℝ) :
    1 < (cuspPoint u w h v s).t := by
  rw [cuspPoint_t u w hh]
  nlinarith [le_max_left 0 (1 - 2 * s)]

theorem continuous_cuspPoint (u w : ℂ) (h : ℝ) :
    Continuous fun y : (ℝ × ℝ) × I => cuspPoint u w h y.1 y.2 :=
  continuous_raisedPoint.comp (by fun_prop)

theorem cuspPoint_add_intVec (u w : ℂ) (h : ℝ) (v : ℝ × ℝ) (m : ℤ × ℤ) (s : ℝ) :
    cuspPoint u w h (v + intVec m) s = translation (m.1 * u + m.2 * w) (cuspPoint u w h v s) := by
  refine UpperHalfSpace.ext ?_ ?_
  · rw [translation_apply_z, cuspPoint_z, cuspPoint_z]
    simp only [intVec, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  · rw [translation_apply_t]
    rfl

variable {M : Type*} [TopologicalSpace M] {E : Type*} [TopologicalSpace E] {G : Type*} [Group G]
  [MulAction G E] {p : E → M} {A : Set M} {n : ℕ}

/-- Near a point inside the collar, the parametrisation by the plane covers a neighbourhood. -/
theorem map_nhds_collar (T : Fin n × (Circle × Circle) ≃ₜ A) (k : C(A × I, M))
    (hk : IsEmbedding k) (hko : IsOpen (k '' {y | (y.2 : ℝ) < 1})) (j : Fin n) (v : ℝ × ℝ) {s : I}
    (hs : (s : ℝ) < 1) :
    map (fun y : (ℝ × ℝ) × I => k (T (j, torusExp y.1), y.2)) (𝓝 (v, s)) =
      𝓝 (k (T (j, torusExp v), s)) := by
  have hτ : Continuous torusExp ∧ IsOpenMap torusExp := by
    constructor
    · exact (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk
        (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))
    · have hm := (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isOpenMap
      have he := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
      exact (he.comp hm).prodMap (he.comp hm)
  let g : (ℝ × ℝ) × I → A × I := fun y => (T (j, torusExp y.1), y.2)
  have hj : IsOpenMap fun z : Circle × Circle => (j, z) := fun O hO => by
    rw [← singleton_prod]
    exact (isOpen_discrete {j}).prod hO
  have hg : IsOpenMap g := ((T.isOpenMap.comp hj).comp hτ.2).prodMap IsOpenMap.id
  have hgn : map g (𝓝 (v, s)) = 𝓝 (g (v, s)) :=
    le_antisymm (((T.continuous.comp (continuous_const.prodMk (hτ.1.comp continuous_fst))).prodMk
      continuous_snd).tendsto _) (hg.nhds_le _)
  show map (k ∘ g) (𝓝 (v, s)) = 𝓝 (k (g (v, s)))
  rw [← Filter.map_map, hgn]
  exact hk.map_nhds_of_mem _ (mem_of_superset (hko.mem_nhds ⟨g (v, s), hs, rfl⟩)
    (image_subset_range _ _))

variable [CompactSpace M] [T2Space M]

/-- **A map standard on the collars.** -/
theorem exists_collarMap (hp : IsQuotientCoveringMap p G) (T : Fin n × (Circle × Circle) ≃ₜ A)
    (k : C(A × I, M)) (hk : IsClosedEmbedding k) (hko : IsOpen (k '' {y | (y.2 : ℝ) < 1}))
    (κ : Fin n → C((ℝ × ℝ) × I, E)) (α : Fin n → (Multiplicative (ℤ × ℤ) →* G))
    (hκ : ∀ j v s, p (κ j (v, s)) = k (T (j, torusExp v), s))
    (hκsep : ∀ g i j v v' s t, g • κ i (v, s) = κ j (v', t) →
      i = j ∧ s = t ∧ ∃ m, v' = v + intVec m ∧ g = α i (Multiplicative.ofAdd m))
    (ρ : G →* UpperHalfSpace ≃ᵢ UpperHalfSpace) (P : Fin n → SL(2, ℂ)) (u w : Fin n → ℂ)
    (hli : ∀ i, LinearIndependent ℝ ![u i, w i])
    (htr : ∀ i (m : ℤ × ℤ) x, ρ (α i (Multiplicative.ofAdd m)) (P i • x) =
      P i • translation (m.1 * u i + m.2 * w i) x)
    {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) (hS : S.Γ = ρ.range) :
    ∃ (h : ℝ) (f : C(M, X)), 2 ≤ h ∧
      (∀ j v (s : I), (s : ℝ) ≤ 1 / 2 →
        f (k (T (j, torusExp v), s)) = S.proj (P j • cuspPoint (u j) (w j) h v s)) ∧
      ∀ y, (∀ (a : A) (s : I), (s : ℝ) ≤ 1 / 2 → k (a, s) ≠ y) →
        ∀ j (x : UpperHalfSpace), h < x.t → f y ≠ S.proj (P j • x) := by
  classical
  have := hp.toContinuousConstSMul
  -- the standard equivariant map over the collar
  let Φ : ℝ → E → UpperHalfSpace := fun h e =>
    if H : ∃ y : G × Fin n × (ℝ × ℝ) × I, y.1 • κ y.2.1 y.2.2 = e then
      ρ H.choose.1 (P H.choose.2.1 •
        cuspPoint (u H.choose.2.1) (w H.choose.2.1) h H.choose.2.2.1 H.choose.2.2.2)
    else basePoint
  have hΦ : ∀ h g j v s, Φ h (g • κ j (v, s)) = ρ g (P j • cuspPoint (u j) (w j) h v s) := by
    intro h g j v s
    have H : ∃ y : G × Fin n × (ℝ × ℝ) × I, y.1 • κ y.2.1 y.2.2 = g • κ j (v, s) :=
      ⟨(g, j, v, s), rfl⟩
    simp only [Φ, dif_pos H]
    have hch := H.choose_spec
    revert hch
    generalize H.choose = y₀
    obtain ⟨g', i, v', s'⟩ := y₀
    intro hch
    obtain ⟨rfl, rfl, m, rfl, hgg⟩ := hκsep (g⁻¹ * g') i j v' v s' s
      (by rw [mul_smul, hch, inv_smul_smul])
    rw [inv_mul_eq_iff_eq_mul.1 hgg, map_mul, cuspPoint_add_intVec, ← htr i m]
    rfl
  -- the open collar
  set U : ℝ → Set M := fun r => k '' {y | (y.2 : ℝ) < r} with hU
  set C : ℝ → Set M := fun r => k '' {y | (y.2 : ℝ) ≤ r} with hC
  have hUo : ∀ r ≤ 1, IsOpen (U r) := fun r hr => by
    obtain ⟨O, hO, hOeq⟩ := hk.isInducing.isOpen_iff.1
      (show IsOpen {y : A × I | (y.2 : ℝ) < r} from
        isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    suffices U r = O ∩ k '' {y | (y.2 : ℝ) < 1} by rw [this]; exact hO.inter hko
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨hOeq.symm.subset ha, a, lt_of_lt_of_le ha hr, rfl⟩
    · rintro ⟨hy, a, -, rfl⟩
      exact ⟨a, hOeq.subset hy, rfl⟩
  have hUC : ∀ r r', r ≤ r' → U r ⊆ C r' := fun r r' hr => image_mono fun z hz =>
    (show (z.2 : ℝ) < r from hz).le.trans hr
  have hCU : ∀ r r', r < r' → C r ⊆ U r' := fun r r' hr => image_mono fun z hz =>
    (show (z.2 : ℝ) ≤ r from hz).trans_lt hr
  have hCc : ∀ r, IsClosed (C r) := fun r => hk.isClosedMap _
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hrep : ∀ e r, p e ∈ U r →
      ∃ (g : G) (j : Fin n) (v : ℝ × ℝ), ∃ s : I, (s : ℝ) < r ∧ g • κ j (v, s) = e := by
    rintro e r ⟨⟨a, s⟩, hs, hae⟩
    obtain ⟨v, hv⟩ := torusExp_surjective (T.symm a).2
    have h1 : p (κ (T.symm a).1 (v, s)) = p e := by rw [hκ, hv, T.apply_symm_apply, hae]
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h1.symm
    exact ⟨g, _, v, s, hs, hg⟩
  have hΦG : ∀ h g e, p e ∈ U 1 → Φ h (g • e) = ρ g (Φ h e) := by
    intro h g e he
    obtain ⟨g', j, v, s, -, rfl⟩ := hrep e 1 he
    rw [← mul_smul, hΦ, hΦ, map_mul]
    rfl
  have hΦc : ∀ h e, p e ∈ U 1 → ContinuousAt (Φ h) e := by
    intro h e he
    obtain ⟨g, j, v, s, hs, rfl⟩ := hrep e 1 he
    -- the collar lift is open at this point
    obtain ⟨φ, hφ, hφp⟩ := hp.isCoveringMap.isLocalHomeomorph (g • κ j (v, s))
    have hev : (fun y : (ℝ × ℝ) × I => g • κ j y) =ᶠ[𝓝 (v, s)]
        fun y => φ.symm (k (T (j, torusExp y.1), y.2)) := by
      filter_upwards [((κ j).continuous.const_smul g).continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hφ)] with y hy
      show g • κ j y = _
      rw [← hκ, ← hp.map_smul g, hφp]
      exact (φ.left_inv hy).symm
    have hpt : φ (g • κ j (v, s)) = k (T (j, torusExp v), s) := by
      rw [← hφp, hp.map_smul, hκ]
    have hmap : map (fun y : (ℝ × ℝ) × I => g • κ j y) (𝓝 (v, s)) = 𝓝 (g • κ j (v, s)) := by
      rw [Filter.map_congr hev, show (fun y : (ℝ × ℝ) × I => φ.symm (k (T (j, torusExp y.1), y.2))) =
        φ.symm ∘ fun y => k (T (j, torusExp y.1), y.2) from rfl, ← Filter.map_map,
        map_nhds_collar T k hk.isEmbedding hko j v hs, ← hpt, φ.symm.map_nhds_eq (φ.map_source hφ),
        φ.left_inv hφ]
    show Tendsto (Φ h) _ _
    rw [← hmap, tendsto_map'_iff]
    refine Tendsto.congr (fun y => (hΦ h g j y.1 y.2).symm) ?_
    rw [hΦ]
    exact ((ρ g).continuous.comp ((moebius (P j)).continuous.comp
      (continuous_cuspPoint (u j) (w j) h))).tendsto _
  -- the equivariant map
  have hdisj : Disjoint (C (3 / 4)) (U (7 / 8))ᶜ := by
    rw [disjoint_compl_right_iff_subset]
    exact hCU _ _ (by norm_num)
  obtain ⟨θ₀, hθ0, hθ1, hθI⟩ := exists_continuous_zero_one_of_isClosed
    (hUo (7 / 8) (by norm_num)).isClosed_compl (hCc (3 / 4)) hdisj.symm
  have hsupp : tsupport θ₀ ⊆ U 1 := by
    refine (closure_minimal (fun y hy => ?_) (hCc (7 / 8))).trans
      (hCU _ _ (by norm_num))
    by_contra hn
    exact hy (hθ0 fun hy' => hn (hUC _ _ le_rfl hy'))
  obtain ⟨F₀, hF₀⟩ := exists_equivariantMap ρ hp
  obtain ⟨F₁, hF₁, hF₁Φ, -⟩ := exists_equivariant_interpolation ρ hp θ₀.continuous hθI
    ((hUo 1 le_rfl).preimage hp.continuous) (preimage_mono hsupp) F₀ hF₀ (Φ := Φ 0)
    (fun e he => (hΦc 0 e he).continuousWithinAt) fun g e he => hΦG 0 g e (hsupp he)
  have hq : IsQuotientMap (⟨p, hp.continuous⟩ : C(E, M)) := hp.toIsQuotientMap
  -- heights that avoid the compact part
  let f₀' : C(E, X) := ⟨fun e => S.proj (F₁ e),
    S.proj_isQuotientCoveringMap.continuous.comp F₁.continuous⟩
  have hf₀' : FactorsThrough f₀' p := fun a b hab => by
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hab
    show S.proj (F₁ (g • b)) = S.proj (F₁ b)
    rw [hF₁, S.proj_apply_of_mem (hS ▸ ⟨g, rfl⟩)]
  let f₀ : C(M, X) := hq.lift f₀' hf₀'
  have hf₀p : ∀ e, f₀ (p e) = S.proj (F₁ e) :=
    DFunLike.congr_fun (hq.lift_comp f₀' hf₀')
  obtain ⟨K, hK, hKf⟩ := S.exists_isCompact_subset_proj_image (isCompact_range f₀.continuous)
  have hPu : ∀ i, moebius (P i * translationMatrix (u i) * (P i)⁻¹) ∈ S.Γ := fun i => by
    rw [hS]
    refine ⟨α i (Multiplicative.ofAdd (1, 0)), IsometryEquiv.ext fun x => ?_⟩
    have h1 := htr i (1, 0) ((P i)⁻¹ • x)
    rw [smul_inv_smul] at h1
    rw [h1]
    simp only [map_mul, map_inv, moebius_translationMatrix, Int.cast_one, one_mul, Int.cast_zero,
      zero_mul, add_zero]
    rfl
  choose r hr havoid using fun i => exists_horoball_avoids S hK (P i) (translationMatrix (u i))
    (hPu i) rfl rfl (by simpa [translationMatrix] using (hli i).ne_zero 0)
  set h : ℝ := 2 + ∑ i, 1 / (2 * r i) with hh
  have hh2 : 2 ≤ h := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by
    have := hr i
    positivity)
  have hfar : ∀ i (x : UpperHalfSpace), h < x.t → ∀ y, f₀ y ≠ S.proj (P i • x) := by
    intro i x hx y hy
    refine havoid i (P i • x) ?_ (hy ▸ hKf ⟨y, rfl⟩)
    rw [← moebiusLinear_sheetVector, minkowskiPairing_moebiusLinear, pairing_sheetVector_infty]
    have := hr i
    have h1 : 1 / (2 * r i) < x.t := by
      have h2 := Finset.single_le_sum (f := fun i => 1 / (2 * r i))
        (fun i _ => by have := hr i; positivity) (Finset.mem_univ i)
      linarith
    have := x.t_pos
    rw [div_lt_iff₀ (by positivity)] at h1 ⊢
    linarith
  -- change the heights on half of the collar
  let F₂ : E → UpperHalfSpace := fun e => if p e ∈ U (3 / 4) then Φ h e else F₁ e
  have hsame : ∀ e, p e ∈ U (3 / 4) → p e ∉ C (1 / 2) → Φ h e = F₁ e := by
    intro e he hne
    rw [hF₁Φ e (hθ1 (hUC _ _ le_rfl he))]
    obtain ⟨g, j, v, s, hs, rfl⟩ := hrep e _ he
    have hs2 : 1 / 2 < (s : ℝ) := lt_of_not_ge fun hle => hne
      ⟨(T (j, torusExp v), s), hle, by rw [hp.map_smul, hκ]⟩
    rw [hΦ, hΦ, cuspPoint, cuspPoint, max_eq_left (show 1 - 2 * (s : ℝ) ≤ 0 by linarith)]
    simp
  have hUU : U (3 / 4) ⊆ U 1 := (hUC _ _ le_rfl).trans (hCU _ _ (by norm_num))
  have hF₂c : Continuous F₂ := continuous_iff_continuousAt.2 fun e => by
    by_cases he : p e ∈ U (3 / 4)
    · refine (hΦc h e (hUU he)).congr ?_
      filter_upwards [((hUo (3 / 4) (by norm_num)).preimage hp.continuous).mem_nhds he] with x hx
      exact (if_pos hx).symm
    · refine F₁.continuous.continuousAt.congr ?_
      have hne : p e ∉ C (1 / 2) := fun h' => he (hCU _ _ (by norm_num) h')
      filter_upwards [((hCc _).isOpen_compl.preimage hp.continuous).mem_nhds hne] with x hx
      show F₁ x = if p x ∈ U (3 / 4) then Φ h x else F₁ x
      split_ifs with hxU
      · exact (hsame x hxU hx).symm
      · rfl
  have hF₂G : ∀ g e, F₂ (g • e) = ρ g (F₂ e) := by
    intro g e
    simp only [F₂, hp.map_smul]
    split_ifs with he
    · exact hΦG h g e (hUU he)
    · exact hF₁ g e
  let f' : C(E, X) := ⟨fun e => S.proj (F₂ e),
    S.proj_isQuotientCoveringMap.continuous.comp hF₂c⟩
  have hf' : FactorsThrough f' p := fun a b hab => by
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hab
    show S.proj (F₂ (g • b)) = S.proj (F₂ b)
    rw [hF₂G, S.proj_apply_of_mem (hS ▸ ⟨g, rfl⟩)]
  let f : C(M, X) := hq.lift f' hf'
  have hfp : ∀ e, f (p e) = S.proj (F₂ e) :=
    DFunLike.congr_fun (hq.lift_comp f' hf')
  refine ⟨h, f, hh2, fun j v s hs => ?_, fun y hy j x hx => ?_⟩
  · rw [← hκ, hfp, show F₂ (κ j (v, s)) = Φ h (κ j (v, s)) from if_pos
      ⟨(T (j, torusExp v), s), show (s : ℝ) < 3 / 4 by linarith, (hκ j v s).symm⟩]
    have h1 := hΦ h 1 j v s
    rw [one_smul, map_one] at h1
    rw [h1]
    rfl
  · obtain ⟨e, rfl⟩ := hp.surjective y
    have hne : p e ∉ C (1 / 2) := fun ⟨⟨a, s⟩, hs, has⟩ => hy a s hs has
    have h1 : F₂ e = F₁ e := by
      show (if p e ∈ U (3 / 4) then Φ h e else F₁ e) = F₁ e
      split_ifs with he
      · exact hsame e he hne
      · rfl
    rw [hfp, h1, ← hf₀p]
    exact hfar j x hx _

end Hyperbolic

end

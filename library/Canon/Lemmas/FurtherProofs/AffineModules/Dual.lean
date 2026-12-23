/-
The graded dual of an integrable module of an affine Lie algebra is integrable.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Unique
import Canon.Lemmas.ConformalBlock.Sewing.Irreducible
import Canon.Lemmas.ConformalBlock.Sewing.LevelModule
import Canon.Lemmas.FurtherProofs.AffineModules.Existence
import Canon.Lemmas.FurtherProofs.AffineModules.Highest
import Canon.Lemmas.FurtherProofs.AffineModules.Labels
import Canon.Lemmas.FurtherProofs.AffineModules.RootLoops

/-!
# The graded dual of an integrable module

An integrable module of an affine Lie algebra is graded by the energy, with finite-dimensional
levels, and its lowest level is the irreducible space of singular vectors.  The forms which vanish
on all but finitely many levels make up a module of the same level, the contragredient module.  It
is integrable again: a highest weight vector among the forms on the lowest level generates it, since
it is irreducible, and its value at the last coroot is natural, since the loop `t⁻¹ F` acts locally
nilpotently on the given module.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.exists_grading`: the grading by the energy.
* `LieAlgebra.AffineDatum.IsIntegrable.exists_dual`: the contragredient module is integrable.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An eigenvalue of the transpose of an operator is an eigenvalue of the operator. -/
theorem Module.End.exists_apply_eq_smul_of_dual {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (T : Module.End k V) {f : Module.Dual k V} (hf : f ≠ 0)
    {c : k} (h : ∀ u, f (T u) = c • f u) : ∃ u, u ≠ 0 ∧ T u = c • u := by
  by_contra! hT
  have hsurj : Function.Surjective (T - c • (1 : Module.End k V)) :=
    LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun u hu =>
      by_contra fun hu0 => hT u hu0 (sub_eq_zero.1 hu))
  refine hf (LinearMap.ext fun u => ?_)
  obtain ⟨u, rfl⟩ := hsurj u
  simp [h]

namespace LieAlgebra

section Grading

variable {k g M : Type*} [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]
  {κ : LinearMap.BilinForm k g} {ℓ : k} {J : Currents κ ℓ M} (G : J.Grading)

/-- A form supported on a level is determined by its values there. -/
theorem Currents.Grading.eq_zero_of_mem_dualLevel {d : ℤ} {φ : Module.Dual k M}
    (hφ : φ ∈ G.dualLevel d) (h : ∀ u ∈ G.level d, φ u = 0) : φ = 0 :=
  G.ext_level fun e u hu => by
    rcases eq_or_ne e d with rfl | he
    · exact h u hu
    · exact hφ e he u hu

/-- The forms supported on a finite-dimensional level make up a finite-dimensional space. -/
theorem Currents.Grading.fg_dualLevel {d : ℤ} (h : (G.level d).FG) : (G.dualLevel d).FG := by
  have : Module.Finite k (G.level d) := Module.Finite.iff_fg.2 h
  exact Module.Finite.iff_fg.1 (Module.Finite.of_injective
    ((G.level d).subtype.dualMap ∘ₗ (G.dualLevel d).subtype) ((injective_iff_map_eq_zero _).2
      fun φ hφ => Subtype.ext (G.eq_zero_of_mem_dualLevel φ.2 fun u hu =>
        LinearMap.congr_fun hφ ⟨u, hu⟩)))

end Grading

namespace AffineDatum

open AffineLaurent LaurentSeries Module

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}
  [DecidableEq ι] [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g] {K : ℕ} {M : Type*}
  [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule (K : ℂ) M} {w : ι → ℂ} {v : M}

/-- **The energy grading of an integrable module.** -/
theorem IsIntegrable.exists_grading (h : D.IsIntegrable ρ w v) :
    ∃ (hρ : IsSmoothModule ρ) (G : (currents ρ hρ).Grading), (∀ d, (G.level d).FG) ∧
      G.level 0 = (currents ρ hρ).singularVectors ∧
      (∀ U ≤ G.level 0, (∀ x, ∀ u ∈ U, modeMap ρ 0 x u ∈ U) → U = ⊥ ∨ U = G.level 0) ∧
      ∀ d, 0 < d → G.level d ≤
        ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ (-k)) ⊤ (G.level (d - k)) := by
  classical
  have hirr : ∀ S : Submodule ℂ M, (∀ x, ∀ u ∈ S, ρ.toLieHom x u ∈ S) → S = ⊥ ∨ S = ⊤ :=
    fun S hS => h.eq_bot_or_top hS
  have hρ := isSmoothModule_of_irreducible ρ h.ne_zero h.pos hirr
  set J := currents ρ hρ
  let b := Module.finBasis ℂ g
  -- a finite-dimensional space of singular vectors with `v`
  obtain ⟨S, hS, -, -, -, hnil⟩ := exists_span_nilpotent D
  obtain ⟨t, htS, ht⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset S).1 (hS ▸ Module.Finite.fg_top)
  obtain ⟨V₁, hfg, hvV, hV⟩ := exists_fg_stable ρ h.pos (b := ⊥)
    (fun x hx => ⟨0, by rw [(Submodule.mem_bot ℂ).1 hx]; simp⟩) (fun x : t => x.1)
    (by rw [bot_sup_eq]; exact (congrArg _ Subtype.range_coe).trans (ht.symm.trans hS))
    fun x u => hnil h x.1 (htS x.2) 0 u
  have hV0 : ∀ x, ∀ u ∈ V₁, J.mode 0 x u ∈ V₁ := fun x u hu =>
    hV _ (fun k hk => HahnSeries.coeff_single_of_ne hk.ne) x u hu
  let V := V₁ ⊓ J.singularVectors
  have hVst : ∀ x, ∀ u ∈ V, J.mode 0 x u ∈ V := fun x u hu =>
    ⟨hV0 x u hu.1, Currents.mode_zero_mem_singularVectors x hu.2⟩
  have hVfg : V.FG := by
    have : Module.Finite ℂ V₁ := Module.Finite.iff_fg.2 hfg
    exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le inf_le_left)
  have hvs : v ∈ V := ⟨hvV, Currents.mem_singularVectors.2 fun m hm x =>
    h.pos _ x fun k hk => HahnSeries.coeff_single_of_ne (by omega)⟩
  -- an eigenvector of the energy among them
  let L := J.sugawara D.form_nondegenerate b D.form_symm (D.coxeter : ℂ) 0
  obtain ⟨c, hc⟩ := exists_inf_eigenspace_ne_bot L hVfg
    (fun h0 => h.ne_zero ((Submodule.mem_bot ℂ).1 (h0 ▸ hvs))) fun u hu => by
      rw [J.sugawara_zero_apply D.form_nondegenerate b D.form_symm
        (Currents.mem_singularVectors.1 hu.2)]
      exact V.smul_mem _ (sum_mem fun i _ => hVst _ _ (hVst _ _ hu))
  obtain ⟨u, ⟨hu, huL⟩, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  obtain ⟨G, -, hGfg, -, hG0, hsimple, hspan⟩ := J.exists_irreducible_grading (L := L) hu0
    (fun m x => by
      simpa using J.sugawara_commutator D.form_nondegenerate b D.form_symm D.form_inv
        (D.sum_lie_lie_dualBasis b) (D.add_coxeter_ne_zero K) 0 m x)
    (Module.End.mem_eigenspace_iff.1 huL) (Currents.mem_singularVectors.1 hu.2)
    ⟨V, hVfg, hu, hVst⟩ fun S hS => hirr S fun x u hu => apply_mem_of_e_f hρ
      (fun o u hu => by cases o <;> exact hS _ _ u hu)
      (fun o u hu => by cases o <;> exact hS _ _ u hu) x hu
  exact ⟨hρ, G, hGfg, hG0, hsimple, hspan⟩

/-- The value at the last coroot of a highest weight vector among the forms on the lowest level of
an integrable module is natural. -/
theorem IsIntegrable.exists_value_dual (h : D.IsIntegrable ρ w v) {hρ : IsSmoothModule ρ}
    {G : (currents ρ hρ).Grading} (hfg : (G.level 0).FG)
    (h0 : G.level 0 = (currents ρ hρ).singularVectors) {σ : D.LevelModule (K : ℂ) G.boundedDual}
    (hσ : ∀ m x, modeMap σ m x = G.dualMode m x) {w' : ι → ℂ} {φ : G.boundedDual}
    (hφ : D.IsHighest σ w' φ) (hφ0 : φ ≠ 0) (hlev : (φ : Module.Dual ℂ M) ∈ G.dualLevel 0) :
    ∃ N : ℕ, D.value (K : ℂ) w' none = N := by
  have : FiniteDimensional ℂ (G.level 0) := Module.Finite.iff_fg.2 hfg
  have hst : ∀ u ∈ G.level 0, modeMap ρ 0 ⁅D.E, D.F⁆ u ∈ G.level 0 := fun u hu => by
    have h1 := G.mode_mem 0 ⁅D.E, D.F⁆ 0 u hu
    rwa [sub_zero] at h1
  have hφE : ∀ u, (φ : Module.Dual ℂ M) (modeMap ρ 0 ⁅D.E, D.F⁆ u) =
      (D.value (K : ℂ) w' none - K) * (φ : Module.Dual ℂ M) u := fun u => by
    have h1 : (K : ℂ) * (φ : Module.Dual ℂ M) u -
        -(φ : Module.Dual ℂ M) (modeMap ρ 0 ⁅D.E, D.F⁆ u) =
        D.value (K : ℂ) w' none * (φ : Module.Dual ℂ M) u := by
      have h2 := hφ.h_apply none
      rw [AffineDatum.h, map_sub, σ.map_center,
        show σ.toLieHom (D.mono 0 ⁅D.E, D.F⁆) = G.dualMode 0 ⁅D.E, D.F⁆ from hσ 0 _] at h2
      exact LinearMap.congr_fun (congrArg Subtype.val h2) u
    rw [sub_neg_eq_add] at h1
    exact (eq_sub_of_add_eq' h1).trans (sub_mul ..).symm
  obtain ⟨u, hu0, hu⟩ := Module.End.exists_apply_eq_smul_of_dual
    ((modeMap ρ 0 ⁅D.E, D.F⁆).restrict hst) (f := φ.1 ∘ₗ (G.level 0).subtype)
    (c := D.value (K : ℂ) w' none - K) (fun h1 => hφ0 (Subtype.ext
      (G.eq_zero_of_mem_dualLevel hlev fun u hu => LinearMap.congr_fun h1 ⟨u, hu⟩)))
    fun u => hφE u
  have hef : ⁅D.mono 1 D.E, D.mono (-1) D.F⁆ =
      D.mono 0 ⁅D.E, D.F⁆ + AffineLaurent.center D.form_inv D.form_symm := by
    rw [mono_lie_mono, D.form_E_F]
    simp
  refine exists_natCast_of_pow_apply_eq_zero ρ.toLieHom (e := D.mono 1 D.E) (f := D.mono (-1) D.F)
    ?_ (v := u) (fun h1 => hu0 (Subtype.ext h1))
    (Currents.mem_singularVectors.1 (h0.le u.2) 1 one_pos D.E) ?_ ?_
  · rw [hef, add_lie, center_lie, add_zero, mono_zero_lie_mono, theta_lie_F, mono_neg, mono_zsmul,
      ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat]
  · have h1 : ρ.toLieHom (D.mono 0 ⁅D.E, D.F⁆) u = (D.value (K : ℂ) w' none - K) • (u : M) :=
      congrArg Subtype.val hu
    rw [hef, map_add, ρ.map_center, LinearMap.add_apply, h1, LinearMap.smul_apply,
      Module.End.one_apply, ← add_smul, sub_add_cancel]
  · obtain ⟨S, -, -, hF, -, hnil⟩ := exists_span_nilpotent D
    exact hnil h _ hF (-1) u

/-- **The graded dual of an integrable module** is an integrable module. -/
theorem IsIntegrable.exists_dual (h : D.IsIntegrable ρ w v) :
    ∃ (hρ : IsSmoothModule ρ) (G : (currents ρ hρ).Grading)
      (σ : D.LevelModule (K : ℂ) G.boundedDual) (w' : D.Label K) (φ : G.boundedDual),
      v ∈ G.level 0 ∧ (∀ d, (G.level d).FG) ∧ G.level 0 = (currents ρ hρ).singularVectors ∧
      (∀ d, 0 < d → G.level d ≤
        ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ (-k)) ⊤ (G.level (d - k))) ∧
      (∀ m x (ψ : G.boundedDual) u, (modeMap σ m x ψ : Module.Dual ℂ M) u =
        -(ψ : Module.Dual ℂ M) (modeMap ρ (-m) x u)) ∧
      D.IsIntegrable σ (fun i => w'.1 i) φ := by
  classical
  obtain ⟨hρ, G, hfg, h0, hsimple, hspan⟩ := h.exists_grading
  have hv0 : v ∈ G.level 0 := h0 ▸ Currents.mem_singularVectors.2 fun m hm x =>
    h.pos _ x fun k hk => HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨σ, hsm, -, hσ⟩ := G.contragredient.exists_levelModule D.form_inv D.form_symm
  have hmode : ∀ m x, σ.toLieHom (D.mono m x) = G.dualMode m x := fun m x =>
    LinearMap.congr_fun (hσ m) x
  -- a highest weight vector among the forms on the level `0`
  let W : Submodule ℂ G.boundedDual := (G.dualLevel 0).comap G.boundedDual.subtype
  have hWfg : W.FG := Submodule.fg_of_fg_map_injective _ G.boundedDual.injective_subtype (by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 (G.dualLevel_le 0)]
    exact G.fg_dualLevel (hfg 0))
  have hWne : W ≠ ⊥ := fun hbot => by
    obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ
      (⟨v, hv0⟩ : G.level 0)).1 fun h' => h.ne_zero (congrArg Subtype.val h'))
    obtain ⟨ψ, hψ, hψf⟩ := G.exists_extend 0 f
    have hψW : (⟨ψ, G.dualLevel_le 0 hψ⟩ : G.boundedDual) ∈ W := hψ
    rw [hbot, Submodule.mem_bot] at hψW
    exact hf ((hψf _).symm.trans (by rw [show ψ = 0 from congrArg Subtype.val hψW]; rfl))
  let R : g →ₗ⁅ℂ⁆ Module.End ℂ G.boundedDual := σ.toLieHom.comp
    { toFun := D.mono 0
      map_add' := mono_add 0
      map_smul' := mono_smul 0
      map_lie' := fun {x y} => (mono_zero_lie_mono 0 x y).symm }
  obtain ⟨φ, hφ, hφ0, he, hw, hf⟩ := D.gen.exists_highest R hWfg hWne fun x ψ hψ => by
    have h1 := G.dualMode_mem_dualLevel 0 x hψ
    rw [sub_zero, ← hmode] at h1
    exact h1
  choose w' hw' using hw
  have hhigh : D.IsHighest σ w' φ := isHighest_of_e hsm (fun o => by
    cases o with
    | none =>
      rw [AffineDatum.e, hmode]
      refine Subtype.ext (G.ext_level fun d u hu => ?_)
      rw [G.dualMode_apply, Submodule.coe_zero, LinearMap.zero_apply, neg_eq_zero]
      rcases eq_or_ne d (-1) with rfl | hd
      · rw [G.level_neg _ (by norm_num), Submodule.mem_bot] at hu
        rw [hu, map_zero, map_zero]
      · exact hφ (d - -1) (by omega) _ (G.mode_mem (-1) D.F d u hu)
    | some i => exact he i) hw'
  -- it generates, and the lowering generators act nilpotently on it
  have hgen : ∀ S : Submodule ℂ G.boundedDual, φ ∈ S →
      (∀ x, ∀ ψ ∈ S, σ.toLieHom x ψ ∈ S) → S = ⊤ := fun S hS hst =>
    (G.contragredient_irreducible hfg h0 hsimple hspan fun m x ψ hψ =>
      hmode m x ▸ hst _ ψ hψ).resolve_left fun hbot => hφ0 ((Submodule.mem_bot ℂ).1 (hbot ▸ hS))
  have hnil : ∀ o, ∃ k, (σ.toLieHom (D.f o) ^ k) φ = 0 := fun o => by
    cases o with
    | some i => exact hf i
    | none =>
      obtain ⟨N, hN⟩ := h.exists_value_dual (hfg 0) h0 hmode hhigh hφ0 hφ
      have hlev : ∀ n : ℕ,
          ((σ.toLieHom (D.f none) ^ n) φ : Module.Dual ℂ M) ∈ G.dualLevel n := fun n => by
        induction n with
        | zero => exact hφ
        | succ n ih =>
          have h1 := G.dualMode_mem_dualLevel (-1) D.E ih
          rw [pow_succ', Module.End.mul_apply]
          rwa [← hmode, sub_neg_eq_add, ← Nat.cast_succ] at h1
      refine ⟨N + 1, Subtype.ext (G.eq_zero_of_mem_dualLevel
        (G.contragredient_killed hspan fun m hm x => ?_) (hlev (N + 1) 0 (by omega)))⟩
      rw [← hmode]
      exact (isHighest_of_e hsm (hhigh.e_apply_pow hN) fun i =>
        hhigh.h_apply_pow none (some i) (N + 1)).pos _ x fun k hk =>
          HahnSeries.coeff_single_of_ne (by omega)
  have hint : D.IsIntegrable σ w' φ := ⟨hhigh, hφ0, hgen, hnil⟩
  obtain ⟨a, rfl⟩ := hint.exists_label
  exact ⟨hρ, G, σ, a, φ, hv0, hfg, h0, hspan, fun m x ψ u => by rw [hσ]; rfl, hint⟩

end AffineDatum

end LieAlgebra

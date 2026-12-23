/-
Tubes and maps with embedded cores in a three-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Radial
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Cylinder
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tubes and maps with embedded cores in a three-manifold

A family of maps which embed the cores with bijective differentials gives, cut down to a small
radius, a family of tubes, uniformly over compact sets of parameters.  So what matters of a tube
is its germ at the core.

## Main definitions

* `HandleCalculus.Cerf.IsTubes`, `IsCores`, `shrink`.

## Main results

* `HandleCalculus.Cerf.exists_radius`, `exists_isCores`, `exists_radius_off`: what holds for the
  cores of the members of a compact set of parameters holds nearby, with a radius to spare.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {m k : ℕ}

/-- Disjoint tubes about circles of a three-manifold. -/
structure IsTubes (T : Fin m → ℝ × ℂ → N) : Prop where
  /-- The tubes are smooth. -/
  contMDiff : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i)
  /-- The period is `2π`. -/
  periodic : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)
  /-- The differentials are bijective. -/
  mfderiv_bijective : ∀ i p, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p)
  /-- Only a period separates points with one image. -/
  injective : ∀ i j s t w w', T i (s, w) = T j (t, w') →
    i = j ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π)

/-- Maps which restrict to disjoint tubes near their embedded cores. -/
structure IsCores (T : Fin m → ℝ × ℂ → N) : Prop where
  /-- The maps are smooth. -/
  contMDiff : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i)
  /-- The period is `2π`. -/
  periodic : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)
  /-- The differentials along the cores are bijective. -/
  mfderiv_bijective : ∀ i s, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (s, 0))
  /-- The cores are embedded and disjoint. -/
  injective : ∀ i j s t, T i (s, 0) = T j (t, 0) → i = j ∧ ∃ n : ℤ, s - t = n * (2 * π)

omit [IsManifold (𝓡 3) ∞ N] in
/-- Tubes have embedded cores. -/
theorem IsTubes.isCores {T : Fin m → ℝ × ℂ → N} (h : IsTubes T) : IsCores T :=
  ⟨h.contMDiff, h.periodic, fun i s => h.mfderiv_bijective i (s, 0),
    fun i j s t e => ⟨(h.injective i j s t 0 0 e).1, (h.injective i j s t 0 0 e).2.2⟩⟩

/-- The tubes shrunk to the radius `r`, linearly on the closed unit discs. -/
def shrink {X : Type*} (r : ℝ) (T : Fin m → ℝ × ℂ → X) (i : Fin m) (p : ℝ × ℂ) : X :=
  T i (p.1, squeezeMix 0 r p.2)

omit [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace N] in
/-- On the unit disc shrinking is multiplication by the radius. -/
theorem shrink_apply_of_norm_le {X : Type*} (r : ℝ) (T : Fin m → ℝ × ℂ → X) (i : Fin m) (s : ℝ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : shrink r T i (s, w) = T i (s, r • w) := by
  have h : squeezeMix 0 r w = r • squeeze w := by
    simp [squeeze, squeezeMix, mul_assoc]
  rw [shrink, h, squeeze_of_norm_le hw]

/-- A positive multiple of the squeeze stays in a disc. -/
theorem norm_squeezeMix_zero_lt {r : ℝ} (hr : 0 < r) (w : ℂ) : ‖squeezeMix 0 r w‖ < 2 * r := by
  have h : squeezeMix 0 r w = r • squeeze w := by
    simp [squeeze, squeezeMix, mul_assoc]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm 2 r]
  exact mul_lt_mul_of_pos_left (norm_squeeze_lt w) hr

/-- The scalar and the squeeze may be exchanged. -/
theorem squeezeMix_zero (r : ℝ) (w : ℂ) : squeezeMix 0 r w = r • squeeze w := by
  simp [squeeze, squeezeMix, mul_assoc]

/-- Shrinking twice is shrinking by the product. -/
theorem shrink_shrink {X : Type*} {r r' : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (T : Fin m → ℝ × ℂ → X) :
    shrink r (shrink r' T) = shrink (r' * r) T := by
  funext i p
  have h : ‖squeezeMix 0 r p.2‖ ≤ 1 := (norm_squeezeMix_zero_lt hr _).le.trans (by linarith)
  show T i (p.1, squeezeMix 0 r' (squeezeMix 0 r p.2)) = T i (p.1, squeezeMix 0 (r' * r) p.2)
  rw [squeezeMix_zero r' (squeezeMix 0 r p.2), squeeze_of_norm_le h, squeezeMix_zero,
    squeezeMix_zero, smul_smul]

section Compose

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a composite with a map of the product of the line and the plane. -/
theorem bijective_mfderiv_comp_prod {T : ℝ × ℂ → N} {Ψ : ℝ × ℂ → ℝ × ℂ}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T) (hΨ : ContDiff ℝ ∞ Ψ) {p : ℝ × ℂ}
    (h : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) T (Ψ p)))
    (h' : Bijective (fderiv ℝ Ψ p)) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T ∘ Ψ) p) := by
  rw [mfderiv_comp p (hT.mdifferentiable (by simp) _)
    ((contMDiff_prod_of_contDiff hΨ).mdifferentiable (by simp) _)]
  refine h.comp ?_
  rw [← mfderiv_prod_eq_fderiv] at h'
  exact h'

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a periodic map is periodic. -/
theorem bijective_mfderiv_add_int {T : ℝ × ℂ → N}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T)
    (hper : ∀ t w, T (t + 2 * π, w) = T (t, w)) {n : ℤ} {s : ℝ} {w : ℂ}
    (h : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) T (s + n * (2 * π), w))) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) T (s, w)) := by
  have hfun : T ∘ (fun p : ℝ × ℂ => p + ((n * (2 * π) : ℝ), (0 : ℂ))) = T := funext fun p => by
    show T (p.1 + n * (2 * π), p.2 + 0) = T p
    rw [add_zero, apply_add_int hper]
  rw [← hfun]
  refine bijective_mfderiv_comp_prod hT (by fun_prop) ?_ ?_
  · show Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) T (s + n * (2 * π), w + 0))
    rw [add_zero w]
    exact h
  · rw [fderiv_add_const, fderiv_fun_id]
    exact bijective_id

variable {T : Fin m → ℝ × ℂ → N} {Ψ : Fin m → ℝ × ℂ → ℝ × ℂ}

omit [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace N] in
/-- A map which commutes with the period commutes with its multiples. -/
theorem shift_add_int {Φ : ℝ × ℂ → ℝ × ℂ}
    (h : ∀ t w, Φ (t + 2 * π, w) = Φ (t, w) + (2 * π, 0)) (n : ℤ) (t : ℝ) (w : ℂ) :
    Φ (t + n * (2 * π), w) = Φ (t, w) + (n * (2 * π), 0) := by
  have hp : ∀ t w, (fun q : ℝ × ℂ => Φ q - (q.1, 0)) (t + 2 * π, w) =
      (fun q : ℝ × ℂ => Φ q - (q.1, 0)) (t, w) := fun t w => by
    simp only [h, Prod.ext_iff, Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add]
    constructor <;> abel
  have he := apply_add_int (T := fun q : ℝ × ℂ => Φ q - (q.1, 0)) hp n t w
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  ext <;> simp; ring

omit [IsManifold (𝓡 3) ∞ N] in
/-- Maps which embed a periodic region, composed with embeddings of the line times the plane into
that region which commute with the period, are tubes. -/
theorem isTubes_comp (hT : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i))
    (hper : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)) {S : Set ℂ}
    (hbij : ∀ i s, ∀ w ∈ S, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (s, w)))
    (hinj : ∀ i j s t, ∀ w ∈ S, ∀ w' ∈ S, T i (s, w) = T j (t, w') →
      i = j ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π))
    (hΨ : ∀ i, ContDiff ℝ ∞ (Ψ i))
    (hΨp : ∀ i t w, Ψ i (t + 2 * π, w) = Ψ i (t, w) + (2 * π, 0))
    (hΨi : ∀ i, Injective (Ψ i)) (hΨd : ∀ i p, Bijective (fderiv ℝ (Ψ i) p))
    (hΨS : ∀ i p, (Ψ i p).2 ∈ S) : IsTubes fun i => T i ∘ Ψ i where
  contMDiff i := (hT i).comp (contMDiff_prod_of_contDiff (hΨ i))
  periodic i t w := by
    rw [comp_apply, hΨp, comp_apply, Prod.mk_add_mk, hper, add_zero]
  mfderiv_bijective i p :=
    bijective_mfderiv_comp_prod (hT i) (hΨ i) (hbij i _ _ (hΨS i p)) (hΨd i p)
  injective i j s t w w' e := by
    obtain ⟨rfl, hw, n, hn⟩ := hinj i j _ _ _ (hΨS i (s, w)) _ (hΨS j (t, w')) e
    have h : Ψ i (s, w) = Ψ i (t + n * (2 * π), w') := by
      rw [shift_add_int (hΨp i)]
      exact Prod.ext (by simp only [Prod.fst_add]; linarith)
        (by simp only [Prod.snd_add, add_zero]; exact hw)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hΨi i h)
    exact ⟨rfl, h2, n, by linarith⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- Maps which embed a periodic region, composed with maps which take the cores injectively into
it, have embedded cores. -/
theorem isCores_comp (hT : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i))
    (hper : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)) {S : Set ℂ}
    (hbij : ∀ i s, ∀ w ∈ S, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (s, w)))
    (hinj : ∀ i j s t, ∀ w ∈ S, ∀ w' ∈ S, T i (s, w) = T j (t, w') →
      i = j ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π))
    (hΨ : ∀ i, ContDiff ℝ ∞ (Ψ i))
    (hΨp : ∀ i t w, Ψ i (t + 2 * π, w) = Ψ i (t, w) + (2 * π, 0))
    (hΨi : ∀ i, Injective fun s => Ψ i (s, 0)) (hΨd : ∀ i s, Bijective (fderiv ℝ (Ψ i) (s, 0)))
    (hΨS : ∀ i s, (Ψ i (s, 0)).2 ∈ S) : IsCores fun i => T i ∘ Ψ i where
  contMDiff i := (hT i).comp (contMDiff_prod_of_contDiff (hΨ i))
  periodic i t w := by
    rw [comp_apply, hΨp, comp_apply, Prod.mk_add_mk, hper, add_zero]
  mfderiv_bijective i s :=
    bijective_mfderiv_comp_prod (hT i) (hΨ i) (hbij i _ _ (hΨS i s)) (hΨd i s)
  injective i j s t e := by
    obtain ⟨rfl, hw, n, hn⟩ := hinj i j _ _ _ (hΨS i s) _ (hΨS j t) e
    have h : Ψ i (s, 0) = Ψ i (t + n * (2 * π), 0) := by
      rw [shift_add_int (hΨp i)]
      exact Prod.ext (by simp only [Prod.fst_add]; linarith)
        (by simp only [Prod.snd_add, add_zero]; exact hw)
    exact ⟨rfl, n, by linarith [hΨi i h]⟩

/-- A change of the normal coordinate alone has bijective derivative when its own is injective. -/
theorem bijective_fderiv_normal {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφd : ∀ w, Injective (fderiv ℝ φ w)) (p : ℝ × ℂ) :
    Bijective (fderiv ℝ (fun q : ℝ × ℂ => (q.1, φ q.2)) p) := by
  have hd : HasFDerivAt (fun q : ℝ × ℂ => (q.1, φ q.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ φ p.2)) p :=
    HasFDerivAt.prodMk hasFDerivAt_fst
      (((hφ.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [hd.fderiv]
  exact Bijective.prodMap bijective_id
    ⟨hφd p.2, (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ p.2).toLinearMap)).1 (hφd p.2)⟩

end Compose

/-- Every number is moved into one period by a multiple of it. -/
theorem exists_add_int_mem_Icc (u : ℝ) : ∃ n : ℤ, u + n * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
  refine ⟨-toIcoDiv two_pi_pos 0 u, Ico_subset_Icc_self ?_⟩
  have := toIcoMod_mem_Ico two_pi_pos 0 u
  rw [← self_sub_toIcoDiv_zsmul, zero_add, zsmul_eq_mul] at this
  simpa [sub_eq_add_neg] using this

section Radius

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {K : P → Fin m → ℝ × ℂ → N}

omit [IsManifold (𝓡 3) ∞ N] [FiniteDimensional ℝ P] in
/-- The differential of a family with the parameter kept is bijective exactly when that of the
member is. -/
theorem bijective_mfderiv_withParam {G : P × ℝ × ℂ → N} {p : P} {x : ℝ × ℂ}
    (hG : MDifferentiableAt (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) G (p, x)) :
    Bijective (mfderiv (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, P).prod (𝓡 3))
        (fun q => (q.1, G q)) (p, x)) ↔
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun y => G (p, y)) x) := by
  rw [mfderiv_prodMk mdifferentiableAt_fst hG, mfderiv_fst]
  set D : P × ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) G (p, x) with hD
  have he : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun y => G (p, y)) x :
      ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D.comp (ContinuousLinearMap.inr ℝ P (ℝ × ℂ)) := by
    have h := mfderiv_comp x hG (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)))
        (fun y : ℝ × ℂ => (p, y)) x)
    rw [mfderiv_prod_right] at h
    exact h
  rw [he]
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun v v' h => ?_, fun b => ?_⟩
    · exact congrArg Prod.snd (@hi ((0 : P), v) ((0 : P), v') (Prod.ext rfl h))
    · obtain ⟨⟨a, v⟩, hv⟩ := hs ((0 : P), b)
      have ha : a = 0 := congrArg Prod.fst hv
      have hb := congrArg Prod.snd hv
      subst ha
      exact ⟨v, hb⟩
  · rintro ⟨hi, hs⟩
    have hlin : ∀ a v, D (a, v) = D (a, 0) + D (0, v) := fun a v => by
      rw [← map_add]; simp
    refine ⟨fun v v' h => ?_, fun b => ?_⟩
    · obtain ⟨a, v⟩ := v
      obtain ⟨a', v'⟩ := v'
      have h1 : a = a' := congrArg Prod.fst h
      have h2 : D (a, v) = D (a', v') := congrArg Prod.snd h
      subst h1
      rw [hlin, hlin a v', add_right_inj] at h2
      exact Prod.ext rfl (hi h2)
    · obtain ⟨a, c⟩ := b
      obtain ⟨v, hv⟩ := hs (c - D (a, 0))
      refine ⟨(a, v), Prod.ext rfl ?_⟩
      refine (hlin a (v : ℝ × ℂ)).trans ?_
      have hv' : D (0, (v : ℝ × ℂ)) = c - D (a, 0) := hv
      rw [hv', add_sub_cancel]

variable [T2Space N]

/-- Near the cores of a member of a family with embedded cores, the members are embeddings: there
is one radius for all parameters near a compact set. -/
theorem exists_radius
    (hK : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : P × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ p i t w, K p i (t + 2 * π, w) = K p i (t, w)) {S : Set P} (hS : IsCompact S)
    (hcores : ∀ p ∈ S, IsCores (K p)) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ∃ r > (0 : ℝ), ∀ p ∈ U,
      (∀ i s, ∀ w ∈ ball (0 : ℂ) r,
        Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K p i) (s, w))) ∧
      ∀ i j s t, ∀ w ∈ ball (0 : ℂ) r, ∀ w' ∈ ball (0 : ℂ) r, K p i (s, w) = K p j (t, w') →
        i = j ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π) := by
  set J := 𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
  set G : Fin m → P × ℝ × ℂ → P × N := fun i q => (q.1, K q.1 i q.2) with hGdef
  have hG : ∀ i, ContMDiff J (𝓘(ℝ, P).prod (𝓡 3)) ∞ (G i) := fun i =>
    contMDiff_fst.prodMk (hK i)
  have hKd : ∀ i q, MDifferentiableAt J (𝓡 3) (fun q : P × ℝ × ℂ => K q.1 i q.2) q :=
    fun i q => (hK i).mdifferentiable (by simp) q
  have hbad : ∀ p ∈ S, ∀ᶠ x : P × ℂ × ℂ in 𝓝 (p, 0, 0),
      ∀ y ∈ (univ : Set (Fin m × Fin m)) ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)),
        Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K x.1 y.1.1) (y.2.1, x.2.1)) ∧
        (K x.1 y.1.1 (y.2.1, x.2.1) = K x.1 y.1.2 (y.2.2, x.2.2) →
          y.1.1 = y.1.2 ∧ x.2.1 = x.2.2 ∧ ∃ n : ℤ, y.2.1 - y.2.2 = n * (2 * π)) := by
    intro p hp
    refine (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun y _ => ?_
    obtain ⟨⟨i, j⟩, s, t⟩ := y
    have hij : ∀ᶠ z : (P × ℂ × ℂ) × (Fin m × Fin m) × ℝ × ℝ in
        𝓝 ((p, 0, 0), (i, j), s, t), z.2.1 = (i, j) :=
      ((continuous_fst.comp continuous_snd).tendsto _).eventually (p := fun v => v = (i, j))
        (by rw [nhds_discrete]; exact rfl)
    have hbijG : ∀ i' u, Bijective (mfderiv J (𝓘(ℝ, P).prod (𝓡 3)) (G i') (p, u, 0)) :=
      fun i' u => (bijective_mfderiv_withParam (hKd i' _)).2 ((hcores p hp).mfderiv_bijective i' u)
    -- bijective differentials nearby
    have h1 : ∀ᶠ z : (P × ℂ × ℂ) × (Fin m × Fin m) × ℝ × ℝ in 𝓝 ((p, 0, 0), (i, j), s, t),
        Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K z.1.1 z.2.1.1) (z.2.2.1, z.1.2.1)) := by
      have hev := Manifold.eventually_bijective_mfderiv ((hG i).of_le (by simp) (p, s, 0))
        (hbijG i s)
      have hc : Continuous fun z : (P × ℂ × ℂ) × (Fin m × Fin m) × ℝ × ℝ =>
          (z.1.1, z.2.2.1, z.1.2.1) := by fun_prop
      filter_upwards [hij, (hc.tendsto ((p, 0, 0), (i, j), s, t)).eventually hev] with z hz hb
      rw [hz]
      exact (bijective_mfderiv_withParam (hKd i _)).1 hb
    refine h1.and ?_
    -- separation
    by_cases he : K p i (s, 0) = K p j (t, 0)
    · obtain ⟨rfl, n, hn⟩ := (hcores p hp).injective i j s t he
      obtain ⟨V, hV, hVi⟩ : ∃ V ∈ 𝓝 (p, s, (0 : ℂ)), InjOn (G i) V := by
        have hloc : IsLocalDiffeomorphAt J (𝓘(ℝ, P).prod (𝓡 3)) ∞ (G i) (p, s, 0) :=
          Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
            BoundarylessManifold.isInteriorPoint (Eventually.of_forall (hG i)) (hbijG i s)
        obtain ⟨Φ, hx, heq⟩ := hloc
        exact ⟨Φ.source, Φ.open_source.mem_nhds hx, Φ.toPartialEquiv.injOn.congr heq.symm⟩
      have hc1 : Continuous fun z : (P × ℂ × ℂ) × (Fin m × Fin m) × ℝ × ℝ =>
          (z.1.1, z.2.2.1, z.1.2.1) := by fun_prop
      have hc2 : Continuous fun z : (P × ℂ × ℂ) × (Fin m × Fin m) × ℝ × ℝ =>
          (z.1.1, z.2.2.2 + n * (2 * π), z.1.2.2) := by fun_prop
      filter_upwards [hij, (hc1.tendsto ((p, 0, 0), (i, i), s, t)).eventually hV,
        (hc2.tendsto ((p, 0, 0), (i, i), s, t)).eventually
          (show V ∈ 𝓝 (p, t + n * (2 * π), (0 : ℂ)) by
            rw [show t + n * (2 * π) = s by linarith]; exact hV)] with z hz hz1 hz2 hK'
      rw [hz] at hK' ⊢
      have := hVi hz1 hz2 (Prod.ext rfl (hK'.trans
        (apply_add_int (T := K z.1.1 i) (fun t w => hper _ i t w) n _ _).symm))
      simp only [Prod.mk.injEq] at this
      exact ⟨rfl, this.2.2, n, by linarith [this.2.1]⟩
    · have hc : ∀ i', Continuous fun q : P × ℝ × ℂ => K q.1 i' q.2 := fun i' => (hK i').continuous
      have hne : ∀ᶠ z : (P × ℂ × ℂ) × (Fin m × Fin m) × ℝ × ℝ in 𝓝 ((p, 0, 0), (i, j), s, t),
          K z.1.1 i (z.2.2.1, z.1.2.1) ≠ K z.1.1 j (z.2.2.2, z.1.2.2) :=
        (isOpen_ne_fun ((hc i).comp (by fun_prop : Continuous fun z : (P × ℂ × ℂ) ×
            (Fin m × Fin m) × ℝ × ℝ => (z.1.1, z.2.2.1, z.1.2.1)))
          ((hc j).comp (by fun_prop : Continuous fun z : (P × ℂ × ℂ) × (Fin m × Fin m) × ℝ × ℝ =>
            (z.1.1, z.2.2.2, z.1.2.2)))).mem_nhds he
      filter_upwards [hij, hne] with z hz hz' hK'
      rw [hz] at hK'
      exact absurd hK' hz'
  -- one neighbourhood and one radius
  have hloc : ∀ p ∈ S, ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ U, ∀ w ∈ ball (0 : ℂ) r,
      ∀ w' ∈ ball (0 : ℂ) r, ∀ i j, ∀ s ∈ Icc (0 : ℝ) (2 * π), ∀ t ∈ Icc (0 : ℝ) (2 * π),
        Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K q i) (s, w)) ∧
        (K q i (s, w) = K q j (t, w') → i = j ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π)) := by
    intro p hp
    obtain ⟨U, V, hU, hpU, hV, h0V, hUV⟩ := mem_nhds_prod_iff'.1 (hbad p hp)
    obtain ⟨A, B, hA, hA0, hB, hB0, hAB⟩ := mem_nhds_prod_iff'.1 (hV.mem_nhds h0V)
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hA.mem_nhds hA0) (hB.mem_nhds hB0))
    refine ⟨U, hU, hpU, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr' q hq w hw w' hw' i j s hs t ht
    exact hUV (mk_mem_prod hq (hAB (mk_mem_prod
        (hrA (ball_subset_ball hr'.2.le hw)).1 (hrA (ball_subset_ball hr'.2.le hw')).2)))
      ((i, j), s, t) ⟨mem_univ _, hs, ht⟩
  choose! U hUo hpU hUr using hloc
  obtain ⟨F, hFS, hFc⟩ := hS.elim_nhds_subcover U fun p hp => (hUo p hp).mem_nhds (hpU p hp)
  obtain ⟨r, hr, hr0⟩ :=
    (((F.eventually_all).2 fun p hp => hUr p (hFS p hp)).and eventually_mem_nhdsWithin).exists
  refine ⟨⋃ p ∈ F, U p, isOpen_biUnion fun p hp => hUo p (hFS p hp), hFc, r, hr0, fun q hq => ?_⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
  have hred := exists_add_int_mem_Icc
  refine ⟨fun i s w hw => ?_, fun i j s t w hw w' hw' e => ?_⟩
  · obtain ⟨n, hn⟩ := hred s
    exact bijective_mfderiv_add_int
      (((hK i).comp (contMDiff_const.prodMk contMDiff_id)) :
        ContMDiff _ (𝓡 3) ∞ (K q i)) (fun t w => hper q i t w)
      (hr p hp q hqp w hw w hw i i _ hn _ hn).1
  · obtain ⟨n, hn⟩ := hred s
    obtain ⟨n', hn'⟩ := hred t
    obtain ⟨hij, hww, l, hl⟩ := (hr p hp q hqp w hw w' hw' i j _ hn _ hn').2
      ((apply_add_int (fun t w => hper q i t w) n s w).trans
        (e.trans (apply_add_int (fun t w => hper q j t w) n' t w').symm))
    exact ⟨hij, hww, l - n + n', by push_cast; linarith⟩

/-- The members near a compact set of parameters with embedded cores have embedded cores. -/
theorem exists_isCores
    (hK : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : P × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ p i t w, K p i (t + 2 * π, w) = K p i (t, w)) {S : Set P} (hS : IsCompact S)
    (hcores : ∀ p ∈ S, IsCores (K p)) : ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ p ∈ U, IsCores (K p) := by
  obtain ⟨U, hU, hSU, r, hr, h⟩ := exists_radius hK hper hS hcores
  refine ⟨U, hU, hSU, fun p hp => ⟨fun i => (hK i).comp (contMDiff_const.prodMk contMDiff_id),
    hper p, fun i s => (h p hp).1 i s 0 (mem_ball_self hr), fun i j s t e => ?_⟩⟩
  obtain ⟨hij, -, hn⟩ := (h p hp).2 i j s t 0 (mem_ball_self hr) 0 (mem_ball_self hr) e
  exact ⟨hij, hn⟩

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] [IsManifold (𝓡 3) ∞ N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Cores off given circles stay off them for nearby parameters, with a radius to spare. -/
theorem exists_radius_off {k : ℕ} {τ : Fin k → ℝ × ℂ → N}
    (hτc : ∀ a, Continuous fun t : ℝ => τ a (t, 0))
    (hτp : ∀ a t, τ a (t + 2 * π, 0) = τ a (t, 0))
    (hK : ∀ i, Continuous fun q : P × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ p i t w, K p i (t + 2 * π, w) = K p i (t, w)) {S : Set P} (hS : IsCompact S)
    (hoff : ∀ p ∈ S, ∀ i a s t, K p i (s, 0) ≠ τ a (t, 0)) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ∃ r > (0 : ℝ), ∀ p ∈ U, ∀ i a s t, ∀ w ∈ ball (0 : ℂ) r,
      K p i (s, w) ≠ τ a (t, 0) := by
  have h1 : ∀ p ∈ S, ∀ᶠ x : P × ℂ in 𝓝 (p, 0), ∀ y ∈ (univ : Set (Fin m × Fin k)) ×ˢ
      (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)),
      K x.1 y.1.1 (y.2.1, x.2) ≠ τ y.1.2 (y.2.2, 0) := by
    intro p hp
    refine (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun y _ => ?_
    obtain ⟨⟨i, a⟩, s, t⟩ := y
    have hij : ∀ᶠ z : (P × ℂ) × (Fin m × Fin k) × ℝ × ℝ in 𝓝 ((p, 0), (i, a), s, t),
        z.2.1 = (i, a) :=
      ((continuous_fst.comp continuous_snd).tendsto _).eventually (p := fun v => v = (i, a))
        (by rw [nhds_discrete]; exact rfl)
    have hne := (isOpen_ne_fun ((hK i).comp (by fun_prop : Continuous
        fun z : (P × ℂ) × (Fin m × Fin k) × ℝ × ℝ => (z.1.1, z.2.2.1, z.1.2)))
      ((hτc a).comp (by fun_prop : Continuous
        fun z : (P × ℂ) × (Fin m × Fin k) × ℝ × ℝ => z.2.2.2))).mem_nhds
      (x := ((p, 0), (i, a), s, t)) (hoff p hp i a s t)
    filter_upwards [hij, hne] with z hz hz'
    rw [hz]
    exact hz'
  set Z : Set (Fin m × Fin k) := univ
  obtain ⟨U, V, hU, hV, hSU, h0V, hUV⟩ := generalized_tube_lemma hS (isCompact_singleton (x := (0 : ℂ)))
    (n := interior {x : P × ℂ | ∀ y ∈ Z ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)),
      K x.1 y.1.1 (y.2.1, x.2) ≠ τ y.1.2 (y.2.2, 0)}) isOpen_interior
    (by rintro ⟨p, w⟩ ⟨hp, rfl : w = 0⟩; exact mem_interior_iff_mem_nhds.2 (h1 p hp))
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (h0V rfl))
  refine ⟨U, hU, hSU, r, hr, fun p hp i a s t w hw e => ?_⟩
  obtain ⟨n, hn⟩ := exists_add_int_mem_Icc s
  obtain ⟨l, hl⟩ := exists_add_int_mem_Icc t
  refine interior_subset (hUV (mk_mem_prod hp (hrV hw))) ((i, a), _, _) ⟨mem_univ _, hn, hl⟩ ?_
  show K p i (_, w) = τ a (_, 0)
  rw [apply_add_int (fun t w => hper p i t w), e]
  have hperiodic : Periodic (fun t => τ a (t, 0)) (2 * π) := fun t => hτp a t
  exact ((hperiodic.int_mul l) t).symm

end Radius

end HandleCalculus.Cerf

end

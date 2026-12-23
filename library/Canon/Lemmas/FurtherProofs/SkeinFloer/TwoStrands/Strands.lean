/-
Core systems with two strands across a thickened torus, and their moves.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Defs
import Canon.Lemmas.Skein.Fibred.CoreFamily
import Canon.Lemmas.Skein.Homotopy.Splice

/-!
# Two strands across a thickened torus

Let `π : ℝ³ → M` cover a thickened torus in a three-manifold `M`, with deck group the lattice
`ℤ² × 0`.  A core system *runs through the slab in two strands* if its points over the heights
from `-1` to `1` are the points of two graphs `z ↦ (f z, z)` and `z ↦ (g z, z)` over the height.
One of the strands may be replaced by another graph with the same ends which does not meet the
other strand, and a smooth family of such graphs moves the core system.

## Main definitions and results

* `FurtherProofs.SkeinFloer.IsStrandPair`: the core system runs through the slab in two strands.
* `FurtherProofs.SkeinFloer.IsStrandPair.symm`: the two strands may be exchanged.
* `FurtherProofs.SkeinFloer.IsStrandPair.exists_family`: one strand is moved.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein Skein.Homotopy Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The point of `ℝ³` at the height `z` over the point `x` of the plane. -/
def aloft (x : ℝ × ℝ) (z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x.1, x.2, z]

/-- The points over a smooth plane curve at smooth heights form a smooth curve. -/
theorem contDiff_aloft {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ × ℝ}
    {z : V → ℝ} (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun s => aloft (f s) (z s) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact hf.fst
  · exact hf.snd
  · exact hz

/-- Two points of the plane differ by an integer vector. -/
def IntegerApart (x y : ℝ × ℝ) : Prop := ∃ a b : ℤ, x = y + ((a : ℝ), (b : ℝ))

/-- Two points over the plane have the same image in the thickened torus if and only if they have
the same height and the points of the plane differ by an integer vector. -/
theorem apply_aloft_eq_iff {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π gridLattice)
    {x y : ℝ × ℝ} {z w : ℝ} : π (aloft x z) = π (aloft y w) ↔ IntegerApart x y ∧ z = w := by
  rw [hπ.2.2.2, mem_gridLattice, IntegerApart]
  simp only [aloft, PiLp.sub_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
    refine ⟨⟨a, b, ?_, ?_⟩, ?_⟩
    · simp at ha; linarith
    · simp at hb; linarith
    · simp at h; linarith
  · rintro ⟨⟨a, b, ha, hb⟩, h⟩
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ?_⟩
    · simp; linarith
    · simp; linarith
    · simp; linarith

/-- The core system `c` runs through the slab of the heights from `-1` to `1` of the thickened
torus `π` in the two strands over the plane curves `f` and `g`, at the parameters `t₁ + v₁ z` of
the curve `i₁` and `t₂ + v₂ z` of the curve `i₂`; outside the slab its points are those of `S`. -/
structure IsStrandPair (I : ModelWithCorners ℝ E H) (π : EuclideanSpace ℝ (Fin 3) → M) (S : Set M)
    {n : ℕ} (c : Fin n → ℝ → M) (i₁ i₂ : Fin n) (t₁ v₁ t₂ v₂ : ℝ) (f g : ℝ → ℝ × ℝ) : Prop where
  /-- The curves form a core system. -/
  core : IsCoreSystem I c
  /-- The speed on the first strand is not zero. -/
  speed₁ : v₁ ≠ 0
  /-- The speed on the second strand is not zero. -/
  speed₂ : v₂ ≠ 0
  /-- The first strand. -/
  strand₁ : ∀ z ∈ Icc (-1 : ℝ) 1, c i₁ (t₁ + v₁ * z) = π (aloft (f z) z)
  /-- The second strand. -/
  strand₂ : ∀ z ∈ Icc (-1 : ℝ) 1, c i₂ (t₂ + v₂ * z) = π (aloft (g z) z)
  /-- The strands do not meet. -/
  apart : ∀ z ∈ Icc (-1 : ℝ) 1, ¬ IntegerApart (f z) (g z)
  /-- There are no other points in the slab. -/
  box : ∀ j s x z, z ∈ Icc (-1 : ℝ) 1 → c j s = π (aloft x z) →
    (j = i₁ ∧ ∃ k : ℤ, s = t₁ + v₁ * z + k) ∨ (j = i₂ ∧ ∃ k : ℤ, s = t₂ + v₂ * z + k)
  /-- The points outside the slab. -/
  outside : ∀ y, (∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, π (aloft x z) ≠ y) → ((∃ j s, c j s = y) ↔ y ∈ S)

namespace IsStrandPair

variable {π : EuclideanSpace ℝ (Fin 3) → M} {S : Set M} {n : ℕ} {c : Fin n → ℝ → M} {i₁ i₂ : Fin n}
  {t₁ v₁ t₂ v₂ : ℝ} {f g : ℝ → ℝ × ℝ}

/-- The two strands may be exchanged. -/
theorem symm (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g) :
    IsStrandPair I π S c i₂ i₁ t₂ v₂ t₁ v₁ g f where
  core := h.core
  speed₁ := h.speed₂
  speed₂ := h.speed₁
  strand₁ := h.strand₂
  strand₂ := h.strand₁
  apart z hz := by
    rintro ⟨a, b, hab⟩
    refine h.apart z hz ⟨-a, -b, ?_⟩
    rw [hab]
    ext <;> simp
  box j s x z hz hx := (h.box j s x z hz hx).symm
  outside := h.outside

/-- The window of the first strand is shorter than a period. -/
theorem abs_speed_lt (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g)
    (hπ : IsLatticeCover I π gridLattice) : |v₁| < 1 / 2 := by
  by_contra hv
  rw [not_lt] at hv
  have hv0 : 0 < |v₁| := abs_pos.2 h.speed₁
  have hz : -1 + 1 / |v₁| ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨by linarith [one_div_pos.2 hv0], ?_⟩
    have : 1 / |v₁| ≤ 2 := by
      rw [div_le_iff₀ hv0]
      linarith
    linarith
  have h1 := h.strand₁ _ hz
  have h2 := h.strand₁ (-1) (by norm_num)
  have h3 : c i₁ (t₁ + v₁ * (-1 + 1 / |v₁|)) = c i₁ (t₁ + v₁ * -1) := by
    rcases abs_cases v₁ with ⟨ha, -⟩ | ⟨ha, -⟩
    · have : t₁ + v₁ * (-1 + 1 / |v₁|) = t₁ + v₁ * -1 + 1 := by
        rw [ha]
        field_simp [h.speed₁]
        ring
      rw [this, h.core.2.1]
    · have : t₁ + v₁ * -1 = t₁ + v₁ * (-1 + 1 / |v₁|) + 1 := by
        rw [ha]
        field_simp [h.speed₁]
        ring
      rw [this, h.core.2.1]
  rw [h1, h2, apply_aloft_eq_iff hπ] at h3
  linarith [h3.2, one_div_pos.2 hv0]

/-- A curve of the thickened torus which is a graph over the height is immersed. -/
theorem injective_mfderiv_graph (hπ : IsLatticeCover I π gridLattice) (hv : v₁ ≠ 0)
    (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (fun s => π (aloft (f ((s - t₁) / v₁)) ((s - t₁) / v₁))) s) := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => aloft (f ((s - t₁) / v₁)) ((s - t₁) / v₁)
    with hγ
  have hz : ContDiff ℝ ∞ fun s : ℝ => (s - t₁) / v₁ := by fun_prop
  have hg : ContDiff ℝ ∞ γ := contDiff_aloft (hf.comp hz) hz
  have hd : deriv γ s 2 = 1 / v₁ := by
    have h1 := (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      (x := γ s) |>.comp_hasDerivAt s (hg.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s - t₁) / v₁) (1 / v₁) s :=
      ((hasDerivAt_id s).sub_const t₁).div_const v₁
    exact h1.unique h2
  have h0 : deriv γ s ≠ 0 := fun h => by
    rw [h] at hd
    exact one_div_ne_zero hv hd.symm
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun s => π (γ s)) s =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I π (γ s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s) :=
    mfderiv_comp s (hπ.1.mdifferentiableAt (by simp)) (hg.contMDiff.mdifferentiableAt (by simp))
  have h4 : Injective (fderiv ℝ γ s) := by
    intro a b hab
    rw [← sub_eq_zero, ← map_sub] at hab
    have h5 : (a - b) • deriv γ s = 0 := by
      rw [← fderiv_eq_smul_deriv]
      exact hab
    exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right h0)
  rw [h3, mfderiv_eq_fderiv]
  exact (hπ.2.1 _).comp h4

/-- **Moving one strand.**  Let a core system run through the slab in two strands.  A smooth family
of graphs `F u`, which near the two ends of the slab are the first strand up to integer vectors
and which for `0 ≤ u ≤ 1` do not meet the second strand, gives a smooth family of core systems
with the first strand replaced by `F u`; if `F 0` is the first strand, it starts with the given
core system. -/
theorem exists_family (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g)
    (hπ : IsLatticeCover I π gridLattice) {F : ℝ → ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2)
    (hends : ∀ u z, 3 / 4 ≤ |z| → |z| ≤ 1 → IntegerApart (F u z) (f z))
    (hmiss : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ¬ IntegerApart (F u z) (g z)) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsStrandPair I π S (C u) i₁ i₂ t₁ v₁ t₂ v₂ (F u) g) ∧
      ((∀ z ∈ Icc (-1 : ℝ) 1, F 0 z = f z) → C 0 = c) := by
  have hv : |v₁| < 1 / 2 := h.abs_speed_lt hπ
  have hv0 : 0 < |v₁| := abs_pos.2 h.speed₁
  -- the height at a parameter of the window
  have habs : ∀ s, |(s - t₁) / v₁| = |s - t₁| / |v₁| := fun s => abs_div _ _
  have hmem : ∀ s, |s - t₁| ≤ |v₁| → (s - t₁) / v₁ ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    abs_le.1 (by rwa [habs, div_le_one hv0])
  have hback : ∀ s, t₁ + v₁ * ((s - t₁) / v₁) = s := fun s => by
    field_simp [h.speed₁]
    ring
  have hcs : ∀ s, |s - t₁| ≤ |v₁| →
      c i₁ s = π (aloft (f ((s - t₁) / v₁)) ((s - t₁) / v₁)) := fun s hs => by
    rw [← h.strand₁ _ (hmem s hs), hback]
  set γ : ℝ → ℝ → M := fun u s => π (aloft (F u ((s - t₁) / v₁)) ((s - t₁) / v₁)) with hγ
  have hγe : ∀ u s, 3 / 4 * |v₁| ≤ |s - t₁| → |s - t₁| < |v₁| → γ u s = c i₁ s := by
    intro u s h1 h2
    rw [hcs s h2.le, hγ, apply_aloft_eq_iff hπ]
    refine ⟨hends u _ ?_ (abs_le.2 (hmem s h2.le)), rfl⟩
    rw [habs, le_div_iff₀ hv0]
    exact h1
  have hFu : ∀ u, ContDiff ℝ ∞ (F u) := fun u => hF.comp (contDiff_const.prodMk contDiff_id)
  have hγs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry γ) := by
    have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 - t₁) / v₁ := by fun_prop
    exact hπ.1.comp (contDiff_aloft (hF.comp (contDiff_fst.prodMk hz)) hz).contMDiff
  have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s - t₁| < |v₁| → ∀ j s', γ u s = c j s' →
      j = i₁ ∧ ∃ k : ℤ, |s' + k - t₁| < |v₁| := by
    intro u hu s hs j s' heq
    rcases h.box j s' _ _ (hmem s hs.le) heq.symm with ⟨hj, k, hk⟩ | ⟨hj, k, hk⟩
    · refine ⟨hj, -k, ?_⟩
      rw [hk, hback]
      push_cast
      simpa using hs
    · exfalso
      have h1 : c j s' = π (aloft (g ((s - t₁) / v₁)) ((s - t₁) / v₁)) := by
        rw [hj, hk, h.core.apply_add_intCast, h.strand₂ _ (hmem s hs.le)]
      rw [h1, hγ, apply_aloft_eq_iff hπ] at heq
      exact hmiss u hu _ (hmem s hs.le) heq.1
  have hfam : IsCoreFamily I fun u => splice c i₁ t₁ |v₁| (γ u) :=
    isCoreFamily_splice h.core i₁ (ρ' := 3 / 4 * |v₁|) (by linarith) hv hγs.contMDiffOn hγe
      (fun u _ s _ => injective_mfderiv_graph hπ h.speed₁ (hFu u) s)
      (fun u _ s _ s' _ heq => by
        have h1 := ((apply_aloft_eq_iff hπ).1 heq).2
        rw [← hback s, ← hback s', h1])
      (fun u _ s _ => hπ.2.2.1 _) hoff
  refine ⟨fun u => splice c i₁ t₁ |v₁| (γ u), hfam, fun u hu => ?_, fun h0 => ?_⟩
  · -- the points of the window
    have hin : ∀ s (k : ℤ), |s + k - t₁| < |v₁| → ∃ z ∈ Icc (-1 : ℝ) 1, s = t₁ + v₁ * z + (-k : ℤ) ∧
        splice c i₁ t₁ |v₁| (γ u) i₁ s = π (aloft (F u z) z) ∧ c i₁ s = π (aloft (f z) z) := by
      intro s k hk
      refine ⟨(s + k - t₁) / v₁, hmem _ hk.le, ?_, splice_of_abs_add_lt hv.le hk, ?_⟩
      · rw [hback]
        push_cast
        ring
      · rw [← h.core.apply_add_intCast i₁ s k, hcs _ hk.le]
    refine ⟨hfam.2 u hu, h.speed₁, h.speed₂, fun z hz => ?_, fun z hz => ?_, hmiss u hu,
      fun j s x z hz hx => ?_, fun y hy => ?_⟩
    · -- the first strand
      have h1 : (t₁ + v₁ * z - t₁) / v₁ = z := by
        field_simp [h.speed₁]
        ring
      have h2 : |v₁ * z| = |v₁| * |z| := abs_mul _ _
      rcases (abs_le.2 hz).lt_or_eq with hlt | heq
      · have h3 : |t₁ + v₁ * z - t₁| < |v₁| := by
          rw [add_sub_cancel_left, h2]
          exact mul_lt_of_lt_one_right hv0 hlt
        refine (splice_of_abs_lt hv.le h3).trans ?_
        simp only [hγ, h1]
      · have h3 : splice c i₁ t₁ |v₁| (γ u) i₁ (t₁ + v₁ * z) = c i₁ (t₁ + v₁ * z) := by
          refine splice_of_forall_le h.core.apply_add_intCast hv.le (hγe u) i₁ fun _ k => ?_
          have h4 : |v₁ * z| = |v₁| := by rw [h2, heq, mul_one]
          by_cases hk : k = 0
          · rw [hk, Int.cast_zero, add_zero, add_sub_cancel_left, h4]
            linarith
          · have h5 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
            have h6 : (k : ℝ) = (t₁ + v₁ * z + k - t₁) - v₁ * z := by ring
            rw [h6] at h5
            have h7 := abs_sub (t₁ + v₁ * z + k - t₁) (v₁ * z)
            linarith
        refine h3.trans ?_
        rw [h.strand₁ z hz, apply_aloft_eq_iff hπ]
        obtain ⟨a, b, hab⟩ := hends u z (by rw [heq]; norm_num) heq.le
        exact ⟨⟨-a, -b, by rw [hab]; ext <;> simp⟩, rfl⟩
    · -- the second strand
      refine (splice_of_not ?_).trans (h.strand₂ z hz)
      rintro ⟨hi, k, hk⟩
      obtain ⟨w, hw, -, -, h1⟩ := hin _ k hk
      rw [← hi, h.strand₂ z hz, apply_aloft_eq_iff hπ] at h1
      obtain ⟨⟨a, b, hab⟩, rfl⟩ := h1
      exact h.apart z hz ⟨-a, -b, by rw [hab]; ext <;> simp⟩
    · -- the points of the slab
      by_cases hwin : j = i₁ ∧ ∃ k : ℤ, |s + k - t₁| < |v₁|
      · obtain ⟨rfl, k, hk⟩ := hwin
        obtain ⟨w, hw, hs, h1, -⟩ := hin s k hk
        have h2 := ((apply_aloft_eq_iff hπ).1 (h1.symm.trans hx)).2
        exact Or.inl ⟨rfl, -k, h2 ▸ hs⟩
      · exact h.box j s x z hz ((splice_of_not hwin).symm.trans hx)
    · -- the points outside the slab
      rw [← h.outside y hy]
      constructor
      · rintro ⟨j, s, hs⟩
        by_cases hwin : j = i₁ ∧ ∃ k : ℤ, |s + k - t₁| < |v₁|
        · obtain ⟨rfl, k, hk⟩ := hwin
          obtain ⟨w, hw, -, h1, -⟩ := hin s k hk
          exact absurd (h1.symm.trans hs) (hy _ w hw)
        · exact ⟨j, s, (splice_of_not hwin).symm.trans hs⟩
      · rintro ⟨j, s, hs⟩
        refine ⟨j, s, (splice_of_not ?_).trans hs⟩
        rintro ⟨rfl, k, hk⟩
        obtain ⟨w, hw, -, -, h1⟩ := hin s k hk
        exact hy _ w hw (h1.symm.trans hs)
  · refine splice_eq_self h.core.apply_add_intCast hv.le fun s hs => ?_
    rw [hcs s hs.le]
    simp only [hγ, h0 _ (hmem s hs.le)]

end IsStrandPair

end FurtherProofs.SkeinFloer

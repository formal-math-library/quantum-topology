/-
Isotopy extension in a tube of a link, through diffeomorphisms that keep the link.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeFamily
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse

/-!
# Isotopies of a tube that keep the link

A smooth family of embeddings of the open solid torus into itself that keep its core as a set is
carried into a 3-manifold by a tube of a link, and extended there by diffeomorphisms that keep the
link at all times.

## Main results

* `FurtherProofs.HaydenSundberg.IsKeepingFamily`: the families of embeddings.
* `FurtherProofs.HaydenSundberg.IsPairIsotopy`: the isotopies of a pair.
* `FurtherProofs.HaydenSundberg.exists_isotopy_keeping`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- A smooth family `Γ u` of maps of `ℝ × ℂ` to itself that descend to embeddings of the open
solid torus `S¹ × ℂ` keeping the core as a set. -/
structure IsKeepingFamily (Γ : ℝ → ℝ × ℂ → ℝ × ℂ) : Prop where
  /-- The family is jointly smooth. -/
  contDiff : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => Γ x.1 x.2
  /-- Each member commutes with the shift of the circle coordinate by one period. -/
  map_add : ∀ u t w, Γ u (t + 2 * Real.pi, w) = ((Γ u (t, w)).1 + 2 * Real.pi, (Γ u (t, w)).2)
  /-- Each member keeps the core. -/
  core : ∀ u t, (Γ u (t, 0)).2 = 0
  /-- Each member is injective on the solid torus. -/
  inj : ∀ u p q, (Γ u p).2 = (Γ u q).2 → (∃ k : ℤ, (Γ u p).1 - (Γ u q).1 = k * (2 * Real.pi)) →
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)
  /-- The differential of each member is injective. -/
  fderiv_inj : ∀ u p, Function.Injective (fderiv ℝ (Γ u) p)

/-- A core family keeps the core. -/
theorem isKeepingFamily_of_isCoreFamily {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (h : Knot.IsCoreFamily Γ) :
    IsKeepingFamily Γ :=
  ⟨h.contDiff, h.map_add, fun u t => by rw [h.core], h.inj, h.fderiv_inj⟩

/-- Each member of a keeping family commutes with the shifts of the circle coordinate by whole
periods. -/
theorem IsKeepingFamily.map_add_int {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsKeepingFamily Γ) (u t : ℝ)
    (k : ℤ) (w : ℂ) : Γ u (t + k * (2 * Real.pi), w) =
      ((Γ u (t, w)).1 + k * (2 * Real.pi), (Γ u (t, w)).2) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have h : t + ((k : ℝ) + 1) * (2 * Real.pi) = t + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      ring
    rw [h, hΓ.map_add, ih]
    refine Prod.ext ?_ rfl
    simp only
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h : t + (-(k : ℝ)) * (2 * Real.pi) = t + (-(k : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi := by
      ring
    rw [h, hΓ.map_add] at ih
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only at h1 h2
    refine Prod.ext ?_ h2
    simp only
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The image of the core under a member of a keeping family is the whole core. -/
theorem IsKeepingFamily.exists_core_eq {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsKeepingFamily Γ) (u t : ℝ) :
    ∃ s, Γ u (s, 0) = (t, 0) := by
  set φ : ℝ → ℝ := fun s => (Γ u (s, 0)).1 with hφ
  have hc : Continuous φ := continuous_fst.comp (hΓ.contDiff.continuous.comp
    (f := fun s : ℝ => ((u, s, 0) : ℝ × ℝ × ℂ)) (by fun_prop))
  have hs : ∀ k : ℤ, φ (k * (2 * Real.pi)) = φ 0 + k * (2 * Real.pi) := fun k => by
    have h := hΓ.map_add_int u 0 k 0
    rw [zero_add] at h
    simp only [hφ, h]
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨a, ha⟩ := exists_int_lt ((t - φ 0) / (2 * Real.pi))
  obtain ⟨b, hb⟩ := exists_int_gt ((t - φ 0) / (2 * Real.pi))
  rw [lt_div_iff₀ hpi] at ha
  rw [div_lt_iff₀ hpi] at hb
  obtain ⟨s, hs'⟩ := mem_range_of_exists_le_of_exists_ge (c := t) hc
    ⟨a * (2 * Real.pi), by rw [hs]; linarith⟩ ⟨b * (2 * Real.pi), by rw [hs]; linarith⟩
  exact ⟨s, Prod.ext hs' (hΓ.core u s)⟩

/-- The family `Φ` of diffeomorphisms of a 3-manifold is a smooth isotopy, starting at the identity,
through diffeomorphisms that carry the set `S` onto itself. -/
structure IsPairIsotopy (S : Set M) (Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  /-- The family is smooth in the time and the point together. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ p.1 p.2
  /-- So are the inverses. -/
  contMDiff_symm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => (Φ p.1).symm p.2
  /-- The family starts at the identity. -/
  zero : ∀ y, Φ 0 y = y
  /-- Each member carries the set onto itself. -/
  image_eq : ∀ t, Φ t '' S = S

/-- Isotopies of a pair are composed time by time. -/
theorem IsPairIsotopy.trans {S : Set M} {Φ Ψ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M} (hΦ : IsPairIsotopy S Φ)
    (hΨ : IsPairIsotopy S Ψ) : IsPairIsotopy S fun t => (Φ t).trans (Ψ t) where
  contMDiff := hΨ.contMDiff.comp (contMDiff_fst.prodMk hΦ.contMDiff)
  contMDiff_symm := hΦ.contMDiff_symm.comp (contMDiff_fst.prodMk hΨ.contMDiff_symm)
  zero y := by rw [Diffeomorph.coe_trans, Function.comp_apply, hΦ.zero, hΨ.zero]
  image_eq t := by rw [Diffeomorph.coe_trans, image_comp, hΦ.image_eq, hΨ.image_eq]

/-- The inverses of an isotopy of a pair form an isotopy of the pair. -/
theorem IsPairIsotopy.symm {S : Set M} {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M} (hΦ : IsPairIsotopy S Φ) :
    IsPairIsotopy S fun t => (Φ t).symm where
  contMDiff := hΦ.contMDiff_symm
  contMDiff_symm := hΦ.contMDiff
  zero y := by simpa only [hΦ.zero] using (Φ 0).symm_apply_apply y
  image_eq t := by
    conv_lhs => rw [← hΦ.image_eq t]
    rw [← image_comp, ← Diffeomorph.coe_trans, Diffeomorph.self_trans_symm, Diffeomorph.coe_refl,
      image_id]

/-- **Isotopy extension in a tube, keeping the link.**  A family that keeps the core, for each
component of a tube, is followed by a smooth isotopy of the manifold that keeps the link at all
times. -/
theorem exists_isotopy_keeping [T2Space M] [IsManifold (𝓡 3) ∞ M] [SigmaCompactSpace M]
    (T : Knot.Tube L) {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ i, IsKeepingFamily (Γ i)) :
    ∃ Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, IsPairIsotopy L.carrier Φ ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Φ 1 (T i (Γ i 0 p)) = T i (Γ i 1 p) := by
  classical
  -- the family read in the manifold
  have hcongr : ∀ (u : ℝ) (i j : Fin n) (p q : ℝ × ℂ), T j q = T i p →
      T j (Γ j u q) = T i (Γ i u p) := by
    rintro u i j ⟨s, w⟩ ⟨s', w'⟩ h
    obtain ⟨rfl, rfl, k, hk⟩ := T.injective h
    have hs : s' = s + k * (2 * Real.pi) := by linarith
    rw [hs, (hΓ j).map_add_int, T.apply_add_int_mul]
  let F : ℝ × M → M := fun q => if h : ∃ a : Fin n × (ℝ × ℂ), T a.1 a.2 = q.2 then
    T h.choose.1 (Γ h.choose.1 q.1 h.choose.2) else q.2
  have hF : ∀ u i p, F (u, T i p) = T i (Γ i u p) := fun u i p => by
    have h : ∃ a : Fin n × (ℝ × ℂ), T a.1 a.2 = T i p := ⟨(i, p), rfl⟩
    exact (dif_pos h).trans (hcongr u i _ p _ h.choose_spec)
  have hFs : ∀ u i p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F (u, T i p) := fun u i p => by
    obtain ⟨g, hg0, hg, hfg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      ((T.contMDiff_self i) p) (T.mfderiv_self_bijective i p)
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun q : ℝ × M => g q.2) (u, T i p) :=
      ContMDiffAt.comp (u, T i p) (g := g) (f := Prod.snd) hg contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × M => T i (Γ i q.1 (g q.2))) (u, T i p) :=
      (T.contMDiff_self i _).comp (u, T i p)
        (((hΓ i).contDiff.contMDiff _).comp (u, T i p) (contMDiffAt_fst.prodMk_space h1))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (u, T i p)).eventually hfg] with q hq
    rw [← hF, hq]
  have hFt : ∀ u i p, MDifferentiableAt (𝓡 3) (𝓡 3) (fun x => F (u, x)) (T i p) := fun u i p =>
    ((hFs u i p).comp (T i p) (f := fun x : M => (u, x))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hN : IsOpen (⋃ i, range (T i)) := isOpen_iUnion fun i => (T.isOpenMap i).isOpen_range
  have hKN : T.closedTube ⊆ ⋃ i, range (T i) := iUnion_mono fun i => image_subset_range _ _
  obtain ⟨Φ, σ, h₁, h₂, h₃, -, -, -, hσ1, -, hΦ⟩ := HandleCalculus.Isotopy.exists_isotopy_of_family
    (F := F) (I' := 𝓡 3) hN (K := T.closedTube) (W := univ)
    (fun q hq => by
      obtain ⟨i, p, hp⟩ := mem_iUnion.1 hq.2
      have := (hFs q.1 i p).contMDiffWithinAt (s := Icc (0 : ℝ) 1 ×ˢ ⋃ i, range (T i))
      rwa [hp] at this) T.isCompact_closedTube hKN
    (fun u _ x hx y hy hxy => by
      obtain ⟨i, p, rfl⟩ := mem_iUnion.1 (hKN hx)
      obtain ⟨j, q, rfl⟩ := mem_iUnion.1 (hKN hy)
      have hxy' : F (u, T i p) = F (u, T j q) := hxy
      rw [hF, hF] at hxy'
      obtain ⟨rfl, h2, h1⟩ := T.injective hxy'
      obtain ⟨h2', k, hk⟩ := (hΓ i).inj u p q h2 h1
      have hp : p = (q.1 + k * (2 * Real.pi), q.2) := Prod.ext (by simp only; linarith) h2'
      rw [hp, T.apply_add_int_mul])
    (fun u _ x hx => by
      obtain ⟨i, p, rfl⟩ := mem_iUnion.1 (hKN hx)
      have e1 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => F (u, T i q)) p =
          (mfderiv (𝓡 3) (𝓡 3) (fun x => F (u, x)) (T i p)).comp
            (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) :=
        mfderiv_comp p (hFt u i p) ((T.contMDiff_self i p).mdifferentiableAt (by simp))
      have hΓd : DifferentiableAt ℝ (Γ i u) p :=
        ((hΓ i).contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
      have e2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => T i (Γ i u q)) p =
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Γ i u p)).comp
            (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (Γ i u) p) :=
        mfderiv_comp p ((T.contMDiff_self i _).mdifferentiableAt (by simp)) hΓd.mdifferentiableAt
      rw [mfderiv_eq_fderiv] at e2
      have hinj : Function.Injective ((mfderiv (𝓡 3) (𝓡 3) (fun x => F (u, x)) (T i p)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p)) := by
        rw [← e1, show (fun q => F (u, T i q)) = fun q => T i (Γ i u q) from funext (hF u i), e2]
        exact (T.mfderiv_self_injective i _).comp ((hΓ i).fderiv_inj u p)
      intro v w hvw
      obtain ⟨v', rfl⟩ := (T.mfderiv_self_bijective i p).2 v
      obtain ⟨w', rfl⟩ := (T.mfderiv_self_bijective i p).2 w
      exact congrArg _ (hinj hvw)) isOpen_univ fun _ _ _ _ => mem_univ _
  have key : ∀ t i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Φ t (T i (Γ i 0 p)) = T i (Γ i (σ t) p) :=
    fun t i p hp => by
      have h := hΦ t (T i p) (T.apply_mem_closedTube_iff.2 hp)
      rwa [hF, hF] at h
  refine ⟨Φ, ⟨h₁, h₂, h₃, fun t => Subset.antisymm ?_ ?_⟩, fun i p hp => by rw [key 1 i p hp, hσ1]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, t₀, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨s, hs⟩ := (hΓ i).exists_core_eq 0 t₀
    rw [← T.core, ← hs, key t i (s, 0) (by simp),
      show Γ i (σ t) (s, 0) = ((Γ i (σ t) (s, 0)).1, 0) from Prod.ext rfl ((hΓ i).core _ _), T.core]
    exact mem_iUnion.2 ⟨i, _, rfl⟩
  · rintro _ hx
    obtain ⟨i, t₀, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨s, hs⟩ := (hΓ i).exists_core_eq (σ t) t₀
    rw [← T.core, ← hs, ← key t i (s, 0) (by simp),
      show Γ i 0 (s, 0) = ((Γ i 0 (s, 0)).1, 0) from Prod.ext rfl ((hΓ i).core _ _), T.core]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨i, _, rfl⟩)

end FurtherProofs.HaydenSundberg

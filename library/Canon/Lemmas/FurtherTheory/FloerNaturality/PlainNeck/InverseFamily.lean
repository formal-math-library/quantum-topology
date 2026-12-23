/-
The inverses of a smooth family of maps near the identity.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# Inverses of a family of maps near the identity

Let maps `Γ l` of a manifold depend smoothly on a real parameter `l` and let `Γ 0` be the identity
near a compact set.  For small `l` they have inverses near this set, which depend smoothly on `l`
and on the point together.

## Main results

* `FurtherTheory.FloerNaturality.exists_inverse_family`: the statement.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The map `(l, p) ↦ (l, Γ l p)` of a family that is the identity at `l = 0` has there a bijective
derivative. -/
theorem bijective_mfderiv_family {Γ : ℝ → M → M} {V : Set M} (hV : IsOpen V) {q : M} (hq : q ∈ V)
    (h0 : ∀ p ∈ V, Γ 0 p = p)
    (hΓ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I (fun a : ℝ × M => Γ a.1 a.2) (0, q)) :
    Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (fun a : ℝ × M => (a.1, Γ a.1 a.2)) (0, q)) := by
  set G : ℝ × M → ℝ × M := fun a => (a.1, Γ a.1 a.2) with hG
  have hGd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) G (0, q) :=
    mdifferentiableAt_fst.prodMk hΓ
  have hG0 : G (0, q) = (0, q) := Prod.ext rfl (h0 q hq)
  let D : ℝ × E →L[ℝ] ℝ × E := mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) G (0, q)
  have h1 : ∀ v, (D v).1 = v.1 := fun v => by
    have h := mfderiv_comp (0, q) (g := (Prod.fst : ℝ × M → ℝ)) (I' := 𝓘(ℝ, ℝ).prod I)
      (I'' := 𝓘(ℝ, ℝ)) mdifferentiableAt_fst hGd
    have h' : (Prod.fst : ℝ × M → ℝ) ∘ G = Prod.fst := rfl
    rw [h', mfderiv_fst, mfderiv_fst] at h
    exact (ContinuousLinearMap.ext_iff.1 h v).symm
  have h2 : ∀ v : E, D (0, v) = (0, v) := fun v => by
    have hi : MDifferentiableAt I (𝓘(ℝ, ℝ).prod I) (fun p : M => ((0 : ℝ), p)) q :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h := mfderiv_comp q (g := G) (f := fun p : M => ((0 : ℝ), p)) (I' := 𝓘(ℝ, ℝ).prod I) hGd hi
    have h' : G ∘ (fun p : M => ((0 : ℝ), p)) =ᶠ[𝓝 q] fun p : M => ((0 : ℝ), p) := by
      filter_upwards [hV.mem_nhds hq] with p hp
      exact Prod.ext rfl (h0 p hp)
    rw [h'.mfderiv_eq, mfderiv_prod_right] at h
    exact (ContinuousLinearMap.ext_iff.1 h v).symm
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    have e1 : v.1 = 0 := by rw [← h1 v, hv]; rfl
    have e2 : v = (0, v.2) := Prod.ext e1 rfl
    rw [e2, h2] at hv
    rw [e2, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- **The inverses of a family near the identity** depend smoothly on the parameter and the point
together. -/
theorem exists_inverse_family [T2Space M] [Nonempty M] {Γ : ℝ → M → M} {K V : Set M}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {a : ℝ} (ha : 0 < a)
    (hΓ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Γ p.1 p.2) (Ioo (-a) a ×ˢ V))
    (h0 : ∀ p ∈ V, Γ 0 p = p) :
    ∃ l₀ > 0, ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ ∃ Q : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Q p.1 p.2) (Ioo (-l₀) l₀ ×ˢ W) ∧
      (∀ q ∈ W, Q 0 q = q) ∧
      ∀ l ∈ Ioo (-l₀) l₀, ∀ q ∈ W, Q l q ∈ V ∧ Γ l (Q l q) = q ∧ Q l (Γ l q) = q := by
  set G : ℝ × M → ℝ × M := fun p => (p.1, Γ p.1 p.2) with hG
  set N : Set (ℝ × M) := Ioo (-a) a ×ˢ V with hN
  have hNo : IsOpen N := isOpen_Ioo.prod hV
  have hGc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ G N :=
    contMDiffOn_fst.prodMk hΓ
  have h00 : ∀ q ∈ V, ((0 : ℝ), q) ∈ N := fun q hq => ⟨⟨by linarith, ha⟩, hq⟩
  have hG0 : ∀ q ∈ V, G (0, q) = (0, q) := fun q hq => Prod.ext rfl (h0 q hq)
  -- the points at which the map is a local diffeomorphism
  set U₁ : Set (ℝ × M) := {x | IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ G x}
  have hU₁ : IsOpen U₁ := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hloc : ∀ x ∈ ({0} : Set ℝ) ×ˢ K, x ∈ U₁ := by
    rintro ⟨_, q⟩ ⟨rfl, hq⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (bijective_mfderiv_family hV (hKV hq) h0 ?_)
    · filter_upwards [hNo.mem_nhds (h00 q (hKV hq))] with y hy
      exact hGc.contMDiffAt (hNo.mem_nhds hy)
    · exact (hΓ.contMDiffAt (hNo.mem_nhds (h00 q (hKV hq)))).mdifferentiableAt (by simp)
  obtain ⟨U₂, hU₂, hKU₂, hinj⟩ := Set.InjOn.exists_isOpen_superset (f := G)
    (s := ({0} : Set ℝ) ×ˢ K) (by
      rintro ⟨_, q⟩ ⟨rfl, hq⟩ ⟨_, q'⟩ ⟨rfl, hq'⟩ h
      rwa [hG0 q (hKV hq), hG0 q' (hKV hq')] at h)
    (isCompact_singleton.prod hK)
    (fun x hx => (hloc x hx).contMDiffAt.continuousAt)
    (fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hloc x hx
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, hΦ.injOn_iff.2 Φ.injOn⟩)
  set U := U₁ ∩ U₂ ∩ N with hU
  have hUo : IsOpen U := (hU₁.inter hU₂).inter hNo
  have hKU : ({0} : Set ℝ) ×ˢ K ⊆ U := fun x hx =>
    ⟨⟨hloc x hx, hKU₂ hx⟩, by
      obtain ⟨r, q⟩ := x
      obtain rfl : r = 0 := hx.1
      exact h00 q (hKV hx.2)⟩
  obtain ⟨e, hes, het, hef, -, hsm⟩ := Manifold.exists_openPartialHomeomorph_of_injOn hUo
    (hinj.mono fun x hx => hx.1.2) fun x hx => hx.1.1
  obtain ⟨u, W, hu, hW, h0u, hKW, huW⟩ := generalized_tube_lemma isCompact_singleton hK
    (hUo.inter e.open_target) (fun x hx => ⟨hKU hx, by
      obtain ⟨r, q⟩ := x
      obtain rfl : r = 0 := hx.1
      rw [het, ← hG0 q (hKV hx.2)]
      exact mem_image_of_mem _ (hKU hx)⟩ : ({0} : Set ℝ) ×ˢ K ⊆ U ∩ e.target)
  obtain ⟨l₀, hl₀, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  have hIoo : Ioo (-l₀) l₀ ⊆ u := by
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hWV : W ⊆ V := fun q hq => (huW (mk_mem_prod (h0u rfl) hq)).1.2.2
  have hleft : ∀ x ∈ U, e.symm (G x) = x := fun x hx => by
    rw [← hef]
    exact e.left_inv (hes ▸ hx)
  refine ⟨l₀, hl₀, W, hW, hKW, hWV, fun l q => (e.symm (l, q)).2, ?_, fun q hq => ?_,
    fun l hl q hq => ?_⟩
  · exact contMDiff_snd.comp_contMDiffOn (hsm.mono fun x hx => (huW ⟨hIoo hx.1, hx.2⟩).2)
  · have h := hleft (0, q) (huW (mk_mem_prod (h0u rfl) hq)).1
    rw [hG0 q (hWV hq)] at h
    exact congrArg Prod.snd h
  · obtain ⟨hlU, hlt⟩ := huW (mk_mem_prod (hIoo hl) hq)
    have hs : e.symm (l, q) ∈ U := hes ▸ e.map_target hlt
    have hr : G (e.symm (l, q)) = (l, q) := by
      rw [← hef]
      exact e.right_inv hlt
    have h1 : (e.symm (l, q)).1 = l := congrArg Prod.fst hr
    refine ⟨hs.2.2, ?_, congrArg Prod.snd (hleft (l, q) hlU)⟩
    have h2 : Γ (e.symm (l, q)).1 (e.symm (l, q)).2 = q := congrArg Prod.snd hr
    rwa [h1] at h2

end FurtherTheory.FloerNaturality

end

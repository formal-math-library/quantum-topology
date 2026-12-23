/-
Two isotopies of a surface with the same images carry its positive bases alike.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Virtual.ThickenedBoundary
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Isotopies with the same images

Let two smooth families of diffeomorphisms of a compact manifold agree at time `0` and carry a
surface in the interior to the same sets at all times.  Then at every time they carry its positive
bases to the same bases: they differ by diffeomorphisms of the surface that start at the identity.

## Main results

* `Lasagna.Surface.image_frames_eq_of_isotopies`.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

noncomputable section

namespace Lasagna

/-- Two linear automorphisms whose determinants have the same sign in suitable coordinates carry an
orientation alike. -/
private theorem map_orientation_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A A₀ B : E ≃ₗ[ℝ] E) {T T₀ : E →L[ℝ] E}
    {x y y₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    (hB : _root_.Orientation.map (Fin (finrank ℝ E)) B y = y₀)
    (hT : ∀ v, T v = B (A v)) (hT₀ : ∀ v, T₀ v = A₀ v) (hdet : 0 < T.det * T₀.det) :
    _root_.Orientation.map (Fin (finrank ℝ E)) A x = y ↔
      _root_.Orientation.map (Fin (finrank ℝ E)) A₀ x = y₀ := by
  have htr : ∀ (F G : E ≃ₗ[ℝ] E) (z : _root_.Orientation ℝ E (Fin (finrank ℝ E))),
      _root_.Orientation.map (Fin (finrank ℝ E)) (F.trans G) z =
        _root_.Orientation.map (Fin (finrank ℝ E)) G
          (_root_.Orientation.map (Fin (finrank ℝ E)) F z) := by
    intro F G z
    induction z using Module.Ray.ind with | h v hv =>
    rfl
  obtain ⟨C, hC⟩ : ∃ C : E ≃ₗ[ℝ] E, ∀ w, C w = B (A (A₀.symm w)) :=
    ⟨A₀.symm.trans (A.trans B), fun _ => rfl⟩
  have hfac : A₀.trans C = A.trans B := LinearEquiv.ext fun v => by
    change C (A₀ v) = B (A v)
    rw [hC, LinearEquiv.symm_apply_apply]
  have h1 : (T : E →ₗ[ℝ] E) = (C : E →ₗ[ℝ] E) ∘ₗ (T₀ : E →ₗ[ℝ] E) := LinearMap.ext fun v => by
    change T v = C (T₀ v)
    rw [hT, hC, hT₀, LinearEquiv.symm_apply_apply]
  have hpos : 0 < LinearMap.det (C : E →ₗ[ℝ] E) := by
    change 0 < LinearMap.det (T : E →ₗ[ℝ] E) * LinearMap.det (T₀ : E →ₗ[ℝ] E) at hdet
    rw [h1, LinearMap.det_comp] at hdet
    by_contra hc
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc))
      (mul_self_nonneg (LinearMap.det (T₀ : E →ₗ[ℝ] E)))]
  have hfix := (_root_.Orientation.map_eq_iff_det_pos
    (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ x) C (Fintype.card_fin _)).2 hpos
  have e : _root_.Orientation.map (Fin (finrank ℝ E)) B
      (_root_.Orientation.map (Fin (finrank ℝ E)) A x) =
        _root_.Orientation.map (Fin (finrank ℝ E)) A₀ x := by
    rw [← htr, ← hfac, htr, hfix]
  rw [← e, ← hB]
  exact (_root_.Orientation.map (Fin (finrank ℝ E)) B).injective.eq_iff.symm

/-- A jointly `C¹` family of maps that starts at the identity and whose differentials at a point are
bijective preserves the orientation at this point. -/
private theorem exists_map_orientation_of_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) (h0 : f 0 = id) (t : ℝ) :
    ∃ A : E ≃ₗ[ℝ] E, (∀ v : E, A v = mfderiv I I (f t) x₀ v) ∧
      _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x₀) = o.toFun (f t x₀) := by
  have hex : ∀ s, ∃ A : E ≃ₗ[ℝ] E, ∀ v : E, A v = mfderiv I I (f s) x₀ v := fun s => by
    let L : E →L[ℝ] E := mfderiv I I (f s) x₀
    exact ⟨LinearEquiv.ofBijective (L : E →ₗ[ℝ] E) (hbij s), fun _ => rfl⟩
  choose A hA using hex
  let P : ℝ → Prop := fun s =>
    _root_.Orientation.map (Fin (finrank ℝ E)) (A s) (o.toFun x₀) = o.toFun (f s x₀)
  have hloc : ∀ s₀, ∀ᶠ s in 𝓝 s₀, (P s ↔ P s₀) := by
    intro s₀
    have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
    have hfx₀ : f s₀ x₀ ∈ (chartAt H (f s₀ x₀)).source := mem_chart_source H (f s₀ x₀)
    have hD : ContinuousAt (inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) s₀) s₀ :=
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf s₀) contMDiffAt_const
        le_rfl).continuousAt
    have hc : ContinuousAt (fun t : ℝ => f t x₀) s₀ := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) s₀ := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf s₀).continuousAt h1
    obtain ⟨T, hTc, hT⟩ : ∃ T : ℝ → E →L[ℝ] E, ContinuousAt T s₀ ∧
        ∀ s, f s x₀ ∈ (chartAt H (f s₀ x₀)).source → ∀ v : E, T s v =
          tangentCoordChange I (f s x₀) (f s₀ x₀) (f s x₀) (mfderiv I I (f s) x₀ v) := by
      refine ⟨inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) s₀, hD, fun s hs v => ?_⟩
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) (x₀ := s₀) (x := s) hx₀ hs
      have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h9 : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I (f t) x₀) s₀ s v =
          tangentCoordChange I (f s x₀) (f s₀ x₀) (f s x₀)
            (mfderiv I I (f s) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
        congrArg (fun L : E →L[ℝ] E => L v) key
      rw [h9]
      exact congrArg (fun u => tangentCoordChange I (f s x₀) (f s₀ x₀) (f s x₀)
        (mfderiv I I (f s) x₀ u)) h8
    have hT₀ : ∀ v, T s₀ v = A s₀ v := fun v => by
      have h1 : ∀ u, tangentCoordChange I (f s₀ x₀) (f s₀ x₀) (f s₀ x₀) u = u := fun u =>
        tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
      exact (hT s₀ hfx₀ v).trans ((h1 _).trans (hA s₀ v).symm)
    have hne : (T s₀).det ≠ 0 := by
      have e : (T s₀ : E →ₗ[ℝ] E) = (A s₀ : E →ₗ[ℝ] E) := LinearMap.ext hT₀
      change LinearMap.det (T s₀ : E →ₗ[ℝ] E) ≠ 0
      rw [e]
      exact (A s₀).isUnit_det'.ne_zero
    have hev : ∀ᶠ L : E →L[ℝ] E in 𝓝 (T s₀), 0 < L.det * (T s₀).det :=
      (isOpen_lt continuous_const
        (ContinuousLinearMap.continuous_det.mul continuous_const)).mem_nhds (mul_self_pos.2 hne)
    have h5 : ∀ᶠ s in 𝓝 s₀, f s x₀ ∈ (chartAt H (f s₀ x₀)).source :=
      hc.eventually ((chartAt H (f s₀ x₀)).open_source.mem_nhds hfx₀)
    have h7 := hc.eventually (o.locally_const (f s₀ x₀))
    filter_upwards [hTc.eventually hev, h5, h7] with s hs1 hs2 hs3
    obtain ⟨B, hB, hBo⟩ := hs3
    have hTB : ∀ v, T s v = B (A s v) := fun v => by
      rw [hT s hs2 v, hA s v]
      exact (hB _).symm
    exact map_orientation_eq_iff (A s) (A s₀) B hBo hTB hT₀ hs1
  have hP0 : P 0 := by
    have hid : ∀ g : M → M, id = g → ∀ v : E, (mfderiv I I g x₀ v : E) = v := by
      intro g hg v
      subst hg
      have h : mfderiv I I (id : M → M) x₀ = ContinuousLinearMap.id ℝ (TangentSpace I x₀) :=
        mfderiv_id
      have h' := congrArg (fun L : E →L[ℝ] E => L v) h
      exact h'
    have hA0 : A 0 = LinearEquiv.refl ℝ E :=
      LinearEquiv.ext fun v => (hA 0 v).trans (hid _ h0.symm v)
    have h2 : ∀ y, x₀ = y →
        (o.toFun x₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun y := by
      intro y hy
      subst hy
      rfl
    change _root_.Orientation.map (Fin (finrank ℝ E)) (A 0) (o.toFun x₀) = o.toFun (f 0 x₀)
    rw [hA0, _root_.Orientation.map_refl]
    exact h2 _ (congrFun h0 x₀).symm
  have hclopen : IsClopen {s | P s} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun s hs => ?_⟩, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    · filter_upwards [hloc s] with r hr
      exact fun h => hs (hr.1 h)
    · filter_upwards [hloc s] with r hr
      exact hr.2 hs
  have ht : t ∈ {s | P s} := by
    rw [hclopen.eq_univ ⟨0, hP0⟩]
    exact mem_univ t
  exact ⟨A t, hA t, ht⟩

/-- A linear automorphism that carries one orientation to another carries positive bases to positive
bases. -/
private theorem exists_basis_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {h : n = m} (b : Basis (Fin m) ℝ E) (A : E ≃ₗ[ℝ] E) {x y : _root_.Orientation ℝ E (Fin n)}
    (hb : b.orientation = _root_.Orientation.reindex ℝ E (finCongr h) x)
    (hA : _root_.Orientation.map (Fin n) A x = y) :
    ∃ b' : Basis (Fin m) ℝ E,
      b'.orientation = _root_.Orientation.reindex ℝ E (finCongr h) y ∧ ∀ j, b' j = A (b j) := by
  refine ⟨b.map A, ?_, fun j => b.map_apply A j⟩
  subst hA
  rw [Basis.orientation_map, hb]
  clear hb
  induction x using Module.Ray.ind with | h v hv =>
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] [CompactSpace W]

/-- **Isotopies with the same images carry the positive bases alike.** -/
theorem Surface.image_frames_eq_of_isotopies (S : Surface I W) {α β : ℝ → W ≃ₘ^∞⟮I, I⟯ W}
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => α q.1 q.2)
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => β q.1 q.2)
    (hS : ∀ x ∈ S.carrier, I.IsInteriorPoint x) (h0 : ∀ x, α 0 x = β 0 x)
    (hc : ∀ t, α t '' S.carrier = β t '' S.carrier) (t : ℝ) :
    Prod.map (tangentMap I I (α t)) (tangentMap I I (α t)) '' S.frames =
      Prod.map (tangentMap I I (β t)) (tangentMap I I (β t)) '' S.frames := by
  suffices key : ∀ {α β : ℝ → W ≃ₘ^∞⟮I, I⟯ W},
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => α q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => β q.1 q.2) → (∀ x, α 0 x = β 0 x) →
      (∀ t, α t '' S.carrier = β t '' S.carrier) →
      Prod.map (tangentMap I I (α t)) (tangentMap I I (α t)) '' S.frames ⊆
        Prod.map (tangentMap I I (β t)) (tangentMap I I (β t)) '' S.frames from
    (key hα hβ h0 hc).antisymm (key hβ hα (fun x => (h0 x).symm) fun t => (hc t).symm)
  intro α β hα hβ h0 hc
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hinj, hd, -, -, -, hcar, -, hfr, -⟩ :=
    S.exists_parametrization'
  have : IsManifold (𝓡∂ 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hmem : ∀ q : ℝ × X, ∃ σ, β q.1 (i σ) = α q.1 (i q.2) := fun q => by
    obtain ⟨x, hx, hxe⟩ := (hc q.1).subset (mem_image_of_mem _
      (hcar ▸ mem_range_self q.2 : i q.2 ∈ S.carrier))
    rw [hcar] at hx
    obtain ⟨σ, rfl⟩ := hx
    exact ⟨σ, hxe⟩
  choose Φ hΦ using hmem
  obtain ⟨n, e, he, hec, hed⟩ := exists_embedding_euclidean_of_compact (I := I) (M := W)
  have hΦs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Φ := by
    refine Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (j' := e ∘ i) (he.comp hi)
      (hec.injective.comp hinj) (fun σ => ?_)
      (g := fun q : ℝ × X => e ((β q.1).symm (α q.1 (i q.2)))) (he.comp ?_)
      fun q => congrArg e (by rw [← hΦ q, Diffeomorph.symm_apply_apply])
    · rw [mfderiv_comp σ (he.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))]
      exact (hed _).comp (hd σ)
    · intro q
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod I) ∞
          fun q : ℝ × X => (q.1, α q.1 (i q.2)) :=
        contMDiff_fst.prodMk (hα.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd)))
      refine (Manifold.contMDiffAt_symm_family hβ ?_).comp q (h1 q)
      rw [← hΦ q, Diffeomorph.symm_apply_apply]
      exact hS _ (hcar ▸ mem_range_self _)
  have hslice : ∀ s, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun σ => Φ (s, σ) := fun s =>
    hΦs.comp (contMDiff_const.prodMk contMDiff_id)
  have hchain : ∀ s σ v, (mfderiv I I (β s) (i (Φ (s, σ)))
      (mfderiv (𝓡∂ 2) I i (Φ (s, σ)) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun σ => Φ (s, σ)) σ v)) : E) =
        mfderiv I I (α s) (i σ) (mfderiv (𝓡∂ 2) I i σ v) := fun s σ v => by
    have h1 := mfderiv_comp_apply σ (g := β s ∘ i) (f := fun σ => Φ (s, σ))
      (((β s).mdifferentiable (by simp) _).comp _ (hi.mdifferentiableAt (by simp)))
      ((hslice s).mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply σ (g := α s) (f := i) ((α s).mdifferentiable (by simp) _)
      (hi.mdifferentiableAt (by simp)) v
    have h3 := mfderiv_comp_apply (Φ (s, σ)) (g := β s) (f := i) ((β s).mdifferentiable (by simp) _)
      (hi.mdifferentiableAt (by simp)) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun σ => Φ (s, σ)) σ v)
    have h4 : (β s ∘ i) ∘ (fun σ => Φ (s, σ)) = α s ∘ i := funext fun σ' => hΦ (s, σ')
    rw [h4] at h1
    exact h3.symm.trans (h1.symm.trans h2)
  have hbij : ∀ s σ, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun σ => Φ (s, σ)) σ) := fun s σ =>
    Manifold.bijective_mfderiv_of_injective fun v w hvw =>
      (((α s).isLocalDiffeomorph (i σ)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (hd σ) (show (mfderiv I I (α s) (i σ) (mfderiv (𝓡∂ 2) I i σ v) : E) =
          mfderiv I I (α s) (i σ) (mfderiv (𝓡∂ 2) I i σ w) by rw [← hchain, ← hchain, hvw])
  rintro _ ⟨q, hq, rfl⟩
  rw [hfr] at hq
  obtain ⟨σ, b, hb, rfl⟩ := hq
  have hid : (fun σ => Φ (0, σ)) = id := funext fun σ' => hinj ((β 0).injective
    ((hΦ (0, σ')).trans (h0 _)))
  obtain ⟨A, hA, hAo⟩ := exists_map_orientation_of_family oX
    (f := fun s σ => Φ (s, σ)) (x₀ := σ) (fun s => (hΦs (s, σ)).of_le (by simp))
    (fun s => hbij s σ) hid t
  obtain ⟨b', hb', hbA⟩ := exists_basis_map (E := EuclideanSpace ℝ (Fin 2)) b A hb hAo
  have hv : ∀ j, (mfderiv I I (β t) (i (Φ (t, σ))) (mfderiv (𝓡∂ 2) I i (Φ (t, σ)) (b' j)) : E) =
      mfderiv I I (α t) (i σ) (mfderiv (𝓡∂ 2) I i σ (b j)) := fun j =>
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
      (mfderiv I I (β t) (i (Φ (t, σ))) (mfderiv (𝓡∂ 2) I i (Φ (t, σ)) v) : E))
      ((hbA j).trans (hA (b j)))).trans (hchain t σ (b j))
  refine ⟨_, hfr.ge ⟨Φ (t, σ), b', hb', rfl⟩, ?_⟩
  simp only [Prod.map_apply]
  refine Prod.ext ?_ ?_
  · refine Bundle.TotalSpace.ext (hΦ (t, σ)) (heq_of_eq ?_)
    exact hv 0
  · refine Bundle.TotalSpace.ext (hΦ (t, σ)) (heq_of_eq ?_)
    exact hv 1

end Lasagna

end

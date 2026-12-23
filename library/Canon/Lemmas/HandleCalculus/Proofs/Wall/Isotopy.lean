/-
Ambient isotopies of closed four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Manifold.ModelChangeEuclidean
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Lemmas.Bordism.BoundarylessEnds

/-!
# Ambient isotopies of closed four-manifolds

A closed four-manifold is charted over the half-space and has no boundary point, so isotopy
extension applies to it through its charts in four-space.  The maps of an isotopy preserve the
orientation and are homotopic to the identity.

## Main definitions

* `HandleCalculus.Wall.IsAmbientIsotopy`: a smooth isotopy of the identity with support in a set.

## Main results

* `HandleCalculus.Wall.exists_ambientIsotopy_of_family`: isotopy extension.
* `HandleCalculus.Wall.IsAmbientIsotopy.preserves`: its maps preserve the orientation.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have hr {ι : Type} (y : _root_.Orientation ℝ E ι) :
      _root_.Orientation.map ι (LinearEquiv.refl ℝ E) y = y := by
    simp only [_root_.Orientation.map_refl, Equiv.refl_apply]
  have hsymm {ι : Type} (B : E' ≃ₗ[ℝ] E') {y z : _root_.Orientation ℝ E' ι}
      (h : _root_.Orientation.map ι B y = z) : _root_.Orientation.map ι B.symm z = y := by
    rw [← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
    exact h.symm
  obtain ⟨D, hDe⟩ : ∃ D : ℝ → E →L[ℝ] E', D = fun t => mfderiv I I' (f t) x₀ := ⟨_, rfl⟩
  have hP : ∀ t, o.PreservesAt o' (f t) x₀ ↔
      CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t x₀)) (D t) := by
    subst hDe
    exact fun t => Iff.rfl
  have hDb : ∀ t, Function.Bijective (D t) := by
    subst hDe
    exact hbij
  have he : ∀ t, ∃ e : E ≃ₗ[ℝ] E', ∀ v, e v = D t v := fun t =>
    ⟨LinearEquiv.ofBijective (D t : E →ₗ[ℝ] E') (hDb t), fun _ => rfl⟩
  choose e he using he
  have hl : IsLocallyConstant fun t => o.PreservesAt o' (f t) x₀ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    obtain ⟨L, hL⟩ : ∃ L : ℝ → E →L[ℝ] E', L = inTangentCoordinates I I' (fun _ : ℝ => x₀)
      (fun t => f t x₀) (fun t => mfderiv I I' (f t) x₀) s := ⟨_, rfl⟩
    have hLc : ContinuousAt L s := by
      subst hL
      exact (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf s) contMDiffAt_const
        le_rfl).continuousAt
    have hc : ContinuousAt (fun t : ℝ => f t x₀) s := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) s := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf s).continuousAt h1
    have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
    have hfx₀ : f s x₀ ∈ (chartAt H' (f s x₀)).source := mem_chart_source H' (f s x₀)
    have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) s s = mfderiv I I' (f s) x₀ := by
      have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) (x₀ := s) (x := s) hx₀ hfx₀
      refine key.trans ?_
      ext v
      have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h2 : ∀ u, tangentCoordChange I' (f s x₀) (f s x₀) (f s x₀) u = u := fun u =>
        tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
      exact (h2 _).trans (congrArg (mfderiv I I' (f s) x₀) h1)
    have hLs : L s = D s := by
      subst hL hDe
      exact hD₀
    obtain ⟨S, hS⟩ : ∃ S : E' →L[ℝ] E, ∀ v, S v = (e s).symm v :=
      ⟨LinearMap.toContinuousLinearMap ((e s).symm : E' →ₗ[ℝ] E), fun _ => rfl⟩
    have hid : (L s).comp S = ContinuousLinearMap.id ℝ E' := by
      refine ContinuousLinearMap.ext fun v => ?_
      show L s (S v) = v
      rw [hS, hLs, ← he, LinearEquiv.apply_symm_apply]
    have hone : ((L s).comp S).det = 1 := by
      rw [hid]
      exact LinearMap.det_id
    have hcomp : Continuous fun T : E →L[ℝ] E' => T.comp S :=
      continuous_id.clm_comp continuous_const
    have hcont : Continuous fun T : E →L[ℝ] E' => (T.comp S).det :=
      ContinuousLinearMap.continuous_det.comp hcomp
    have hdet : ∀ᶠ t in 𝓝 s, 0 < ((L t).comp S).det :=
      hLc.preimage_mem_nhds ((isOpen_lt continuous_const hcont).mem_nhds
        ((zero_lt_one' ℝ).trans_eq hone.symm))
    have h5 : ∀ᶠ t in 𝓝 s, f t x₀ ∈ (chartAt H' (f s x₀)).source :=
      hc.eventually ((chartAt H' (f s x₀)).open_source.mem_nhds hfx₀)
    have h7 := hc.eventually (o'.locally_const (f s x₀))
    filter_upwards [hdet, h5, h7] with t ht3 ht5 ht7
    obtain ⟨B', hB', hB'o⟩ := ht7
    have hDx : ∀ v, L t v = B' (D t v) := by
      subst hL hDe
      intro v
      have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) (x₀ := s) (x := t) hx₀ ht5
      have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I' (f t) x₀) s t v =
          tangentCoordChange I' (f t x₀) (f s x₀) (f t x₀)
            (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
        congrArg (fun L : E →L[ℝ] E' => L v) key
      have h10 : tangentCoordChange I' (f t x₀) (f s x₀) (f t x₀)
            (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) =
          tangentCoordChange I' (f t x₀) (f s x₀) (f t x₀) (mfderiv I I' (f t) x₀ v) :=
        congrArg (fun u : E => tangentCoordChange I' (f t x₀) (f s x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ u)) h8
      exact (h9.trans h10).trans (hB' (mfderiv I I' (f t) x₀ v)).symm
    obtain ⟨C, hC⟩ : ∃ C : E' ≃ₗ[ℝ] E', ∀ w, C w = L t (S w) :=
      ⟨((e s).symm.trans (e t)).trans B', fun w =>
        (congrArg B' (he t ((e s).symm w))).trans
          ((hDx ((e s).symm w)).symm.trans (congrArg (L t) (hS w).symm))⟩
    have hCD : ∀ v, C (D s v) = L t v := fun v => by
      rw [hC, hS, ← he, LinearEquiv.symm_apply_apply]
    have hCdet : 0 < LinearMap.det (C : E' →ₗ[ℝ] E') := by
      have h : (C : E' →ₗ[ℝ] E') = (((L t).comp S : E' →L[ℝ] E') : E' →ₗ[ℝ] E') :=
        LinearMap.ext hC
      rw [h]
      exact ht3
    have hmap : _root_.Orientation.map _ C (o'.toFun (f s x₀)) = o'.toFun (f s x₀) :=
      (_root_.Orientation.map_eq_iff_det_pos _ C (by simp)).2 hCdet
    refine propext ((hP t).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hP s).symm))
    · have h1 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f s x₀)) (L t) :=
        CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'.symm (hr _)
          (hsymm B' hB'o) h fun v => (B'.symm_apply_eq.2 (hDx v)).symm
      exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C (hr _)
        hmap h1 fun v => (hCD v).symm
    · have h1 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f s x₀)) (L t) :=
        CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C.symm (hr _)
          (hsymm C hmap) h fun v => (C.symm_apply_eq.2 (hCD v).symm).symm
      exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B' (hr _)
        hB'o h1 hDx
  exact (iff_of_eq (hl.apply_eq_of_preconnectedSpace t t₀)).2 h₀

end Manifold

namespace HandleCalculus.Wall

variable {Z : ClosedFour}

/-- A smooth isotopy of the identity of a closed four-manifold which fixes the points outside some
compact subset of `U`. -/
structure IsAmbientIsotopy (Z : ClosedFour) (U : Set Z.carrier)
    (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun p : ℝ × Z.carrier => Φ p.1 p.2
  zero : ∀ x, Φ 0 x = x
  support : ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ t, ∀ x ∉ C, Φ t x = x

namespace IsAmbientIsotopy

variable {U : Set Z.carrier} {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier}

/-- An ambient isotopy fixes the points outside its set. -/
theorem apply_of_notMem (h : IsAmbientIsotopy Z U Φ) (t : ℝ) {x : Z.carrier} (hx : x ∉ U) :
    Φ t x = x :=
  let ⟨_, _, hCU, hC⟩ := h.support
  hC t x fun hxC => hx (hCU hxC)

/-- An ambient isotopy in a set is one in any larger set. -/
theorem mono (h : IsAmbientIsotopy Z U Φ) {V : Set Z.carrier} (hUV : U ⊆ V) :
    IsAmbientIsotopy Z V Φ where
  contMDiff := h.contMDiff
  zero := h.zero
  support := let ⟨C, hC, hCU, hfix⟩ := h.support; ⟨C, hC, hCU.trans hUV, hfix⟩

/-- The maps of an ambient isotopy preserve the orientation. -/
theorem preserves (h : IsAmbientIsotopy Z U Φ) (t : ℝ) :
    Z.orientation.Preserves Z.orientation (Φ t) := by
  intro x
  refine Manifold.Orientation.PreservesAt.of_family (f := fun s => ⇑(Φ s)) (t₀ := 0)
    (fun s => (h.contMDiff.of_le (by simp)).contMDiffAt)
    (fun s => (((Φ s).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective)
    ?_ t
  exact (Z.orientation.preservesAt_id x).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (h.zero y).symm)

/-- The maps of an ambient isotopy are homotopic to the identity. -/
theorem homotopic_id (h : IsAmbientIsotopy Z U Φ) (t : ℝ) :
    ContinuousMap.Homotopic (⟨Φ t, (Φ t).continuous⟩ : C(Z.carrier, Z.carrier))
      (ContinuousMap.id Z.carrier) := by
  refine ⟨⟨⟨fun p => Φ ((1 - (p.1 : ℝ)) * t) p.2, h.contMDiff.continuous.comp
    (f := fun p : unitInterval × Z.carrier => ((1 - (p.1 : ℝ)) * t, p.2)) (by fun_prop)⟩,
    fun x => ?_, fun x => ?_⟩⟩
  · simp
  · simp [h.zero]

end IsAmbientIsotopy

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]

/-- **Isotopy extension in a closed four-manifold.**  A smooth family of maps which embed a
compact set is followed, in some reparametrisation of the time, by an ambient isotopy with
support in any open set which holds the track. -/
theorem exists_ambientIsotopy_of_family {F : ℝ × X → Z.carrier} {N : Set X} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ).prod I') (𝓡∂ 4) ∞ F (Icc (0 : ℝ) 1 ×ˢ N))
    {K : Set X} (hK : IsCompact K) (hKN : K ⊆ N)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv I' (𝓡∂ 4) (fun x => F (t, x)) x))
    {U : Set Z.carrier} (hU : IsOpen U) (hFU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (t, x) ∈ U) :
    ∃ (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (σ : ℝ → ℝ),
      IsAmbientIsotopy Z U Φ ∧ ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧ ∀ t, ∀ x ∈ K, Φ t (F (0, x)) = F (σ t, x) := by
  let e := Manifold.OverEuclidean.diffeomorph 4 Z.carrier ∞
  let G : ℝ × X → Manifold.OverEuclidean 4 Z.carrier := fun p => e (F p)
  have hG : ContMDiffOn (𝓘(ℝ).prod I') 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ G
      (Icc (0 : ℝ) 1 ×ˢ N) := e.contMDiff.comp_contMDiffOn hF
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, MDifferentiableAt I' (𝓡∂ 4) (fun x => F (t, x)) x := by
    intro t ht x hx
    have h1 : ContMDiffOn I' (𝓡∂ 4) ∞ (fun x => F (t, x)) N :=
      hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy => ⟨ht, hy⟩
    exact (h1.contMDiffAt (hN.mem_nhds (hKN hx))).mdifferentiableAt (by simp)
  obtain ⟨Φ, σ, h₁, -, h₃, ⟨C, hC, hCW, hfix⟩, hσ, hσ0, hσ1, hσI, hΦ⟩ :=
    Isotopy.exists_isotopy_of_family (M := Manifold.OverEuclidean 4 Z.carrier) hN hG hK hKN
      (fun t ht x hx y hy hxy => hinj t ht hx hy (e.injective hxy))
      (fun t ht x hx => by
        rw [show (fun y => e (F (t, y))) = e ∘ fun y => F (t, y) from rfl,
          mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp)) (hd t ht x hx)]
        exact ((e.mfderivToContinuousLinearEquiv (by simp) _).injective).comp (himm t ht x hx))
      (W := e '' U) (e.toHomeomorph.isOpenMap _ hU) fun t ht x hx => ⟨_, hFU t ht x hx, rfl⟩
  refine ⟨fun t => (e.trans (Φ t)).trans e.symm, σ, ⟨?_, fun x => ?_, e.symm '' C,
    hC.image e.symm.continuous, ?_, fun t x hx => ?_⟩, hσ, hσ0, hσ1, hσI, fun t x hx => ?_⟩
  · have h := contMDiff_fst.prodMk (I := 𝓘(ℝ).prod (𝓡∂ 4)) (M := ℝ × Z.carrier)
      (f := fun p : ℝ × Z.carrier => p.1) (g := fun p : ℝ × Z.carrier =>
        (e p.2 : Manifold.OverEuclidean 4 Z.carrier)) (e.contMDiff.comp contMDiff_snd)
    exact e.symm.contMDiff.comp (h₁.comp h)
  · show e.symm (Φ 0 (e x)) = x
    rw [h₃, e.symm_apply_apply]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hCW hy
    rwa [e.symm_apply_apply]
  · show e.symm (Φ t (e x)) = x
    rw [hfix t (e x) fun h => hx ⟨e x, h, e.symm_apply_apply x⟩, e.symm_apply_apply]
  · show e.symm (Φ t (e (F (0, x)))) = F (σ t, x)
    rw [hΦ t x hx, e.symm_apply_apply]

end HandleCalculus.Wall

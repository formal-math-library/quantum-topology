/-
Fields across the pages of an open book.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold.TangentSection

/-!
# Fields across the pages of an open book

A field across the pages crosses the pages of an open book in the direction of the increasing angle
and runs with the binding.  Such fields exist, and form a convex set.

## Main definitions

* `FurtherProofs.ContactClass.IsBookField L θ u`: the field `u` runs across the pages.

## Main results

* `FurtherProofs.ContactClass.exists_isBookField`: a smooth field across the pages.
-/

open Set Function Filter ComplexConjugate
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The speed of the angle `θ` along tangent vectors at `q`. -/
def angularSpeed (θ : M → ℂ) (q : M) : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ :=
  Complex.imLm.comp ((LinearMap.mulLeft ℝ (conj (θ q))).comp
    (show TangentSpace (𝓡 3) q →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ q).toLinearMap)

/-- The field `u` runs *across the pages* of the open book with binding `L` and angle `θ`: off the
binding the angle grows along it, and on the binding it is a positive multiple of the velocity. -/
structure IsBookField (L : Knot.Link (𝓡 3) M n) (θ : M → ℂ) (u : ∀ q : M, TangentSpace (𝓡 3) q) :
    Prop where
  /-- The angle grows along the field. -/
  pos : ∀ q ∉ ⋃ i, range (L i), 0 < angularSpeed θ q (u q)
  /-- The field runs with the binding. -/
  core : ∀ i t, ∃ a : ℝ, 0 < a ∧ u (L i t) = a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)

variable [IsManifold (𝓡 3) ∞ M] {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a parallel of the core. -/
theorem mfderiv_parallel (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r : ℝ => T i (p.1 + r, p.2)) 0 (1 : ℝ) =
      (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))) := by
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun r : ℝ => (p.1 + r, p.2)) 0
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) :=
    ((hasFDerivAt_id (0 : ℝ)).const_add p.1).hasMFDerivAt.prodMk (hasMFDerivAt_const p.2 (0 : ℝ))
  have h4 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (p.1 + 0, p.2)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p) := by
    rw [add_zero]
    exact ((T.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (· (1 : ℝ)) (h4.comp 0 h2).mfderiv

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of the parallels depends on the point of the tube alone. -/
theorem mfderiv_core_congr (T : Knot.Tube L) {i j : Fin n} {p q : ℝ × ℂ} (h : T i p = T j q) :
    (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) q ((1 : ℝ), (0 : ℂ)) := by
  obtain ⟨rfl, hw, k, hk⟩ := T.injective h
  have hc : (fun r : ℝ => T i (p.1 + r, p.2)) = fun r => T i (q.1 + r, q.2) := funext fun r =>
    T.apply_eq_iff.2 ⟨rfl, hw, k, by rw [← hk]; ring⟩
  exact (mfderiv_parallel T i p).symm.trans ((congrArg (fun c : ℝ → M =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) hc).trans
      (mfderiv_parallel T i q))

/-- Near each point of a solid torus the direction of the core is a smooth field. -/
theorem exists_local_core (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    ∃ U ∈ 𝓝 (T i p), ∃ g : M → ℝ × ℂ, ContinuousOn g U ∧ g (T i p) = p ∧ (∀ y ∈ U, T i (g y) = y) ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (g y) ((1 : ℝ), (0 : ℂ)))⟩ :
          TangentBundle (𝓡 3) M)) U := by
  set h := FarFloer.Contact.isLocalDiffeomorphAt_tube T i p
  refine ⟨h.localInverse.source, h.localInverse.open_source.mem_nhds h.localInverse_mem_source,
    h.localInverse, h.localInverse_contMDiffOn.continuousOn,
    h.localInverse_left_inv h.localInverse_mem_target,
    fun y hy => h.localInverse_right_inv hy, ?_⟩
  have hsec : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)).tangent ∞
      fun q : ℝ × ℂ => (⟨q, ((1 : ℝ), (0 : ℂ))⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ)) := by
    have e := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℂ))
      (M' := ℂ) (n := ∞))
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
        fun q : ℝ × ℂ => (⟨q.2, (0 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)).comp contMDiff_snd
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ).tangent ∞
        fun q : ℝ × ℂ => (⟨q.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
      have hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
          fun w : ℝ => (⟨w, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      exact hv.comp contMDiff_fst
    exact e.comp (h1.prodMk h2)
  have hT := (T.contMDiff i).contMDiff_tangentMap (m := ∞) (by simp)
  refine ((hT.comp hsec).comp_contMDiffOn h.localInverse_contMDiffOn).congr fun y hy => ?_
  refine Bundle.TotalSpace.ext (h.localInverse_right_inv hy).symm ?_
  exact heq_of_eq rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The direction of the core at a point of the core is the velocity of the link. -/
theorem mfderiv_core (T : Knot.Tube L) (i : Fin n) (t : ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, 0) ((1 : ℝ), (0 : ℂ))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) := by
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun r : ℝ => (r, (0 : ℂ))) t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) :=
    (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const (0 : ℂ) t)
  have h3 := (((T.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt (x := (t, 0))).comp t h2
  have hc : T i ∘ (fun r : ℝ => (r, (0 : ℂ))) = L i := funext fun r => T.core i r
  rw [hc] at h3
  exact (congrArg (· (1 : ℝ)) h3.mfderiv).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The angle does not change along the parallels of the core. -/
theorem mfderiv_angle_core {T : Knot.Tube L} (hθd : ∀ x ∉ ⋃ i, range (L i),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ x)
    (hθ : ∀ i t (w : ℂ), w ≠ 0 → θ (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (T i (t, w)) (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ)))) = 0 := by
  have e0 : T i (t + 0, w) = T i (t, w) := by rw [add_zero]
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r : ℝ => T i (t + r, w)) 0 :=
    MDifferentiableAt.comp (g := T i) (0 : ℝ) ((T.contMDiff i).mdifferentiableAt (by simp))
      ((differentiableAt_id.const_add t).mdifferentiableAt.prodMk mdifferentiableAt_const)
  have h1 := mfderiv_comp_apply (g := θ) (f := fun r : ℝ => T i (t + r, w)) (0 : ℝ)
    (hθd _ (FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i _ hw)) hcd (1 : ℝ)
  rw [show (θ ∘ fun r : ℝ => T i (t + r, w)) = fun _ => w / (‖w‖ : ℂ) from
    funext fun r => hθ i _ w hw, mfderiv_const] at h1
  have key : ∀ z, z = T i (t, w) → ∀ v : EuclideanSpace ℝ (Fin 3),
      (0 : ℂ) = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ z v →
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (T i (t, w)) v) = 0 := by
    rintro z rfl v h
    exact h.symm
  exact key _ e0 _ (h1.trans (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (T i (t + 0, w)))
    (mfderiv_parallel T i (t, w))))

variable [T2Space M]

/-- **A field across the pages.** -/
theorem exists_isBookField [CompactSpace M] {T : Knot.Tube L}
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
    (hθ : ∀ i t (w : ℂ), w ≠ 0 → θ (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ u : ∀ q : M, TangentSpace (𝓡 3) q,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) ∧
      IsBookField L θ u := by
  obtain ⟨τ, hτ, hτT, hτθ⟩ := FarFloer.Contact.exists_turningField hsm hθ
  set B := ⋃ i, range (L i) with hB
  have hBc : IsClosed B := L.isClosed_carrier
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {v | (x ∉ B → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x v) = Complex.I * θ x) ∧
      ∀ i t, L i t = x → (show EuclideanSpace ℝ (Fin 3) from v) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)})
    (fun x => ?_) (fun x₀ => ?_)).elim fun u hu => ⟨u, u.contMDiff, fun q hq => ?_,
      fun i t => ⟨1, one_pos, ((hu _).2 i t rfl).trans (one_smul ℝ _).symm⟩⟩
  · rintro u ⟨hu₁, hu₂⟩ u' ⟨hu₁', hu₂'⟩ a b - - hab
    refine ⟨fun hx => ?_, fun i t h => ?_⟩
    · show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x (a • u + b • u') = _
      rw [map_add, map_smul, map_smul]
      show a • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x u) +
        b • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x u') = _
      rw [hu₁ hx, hu₁' hx, ← add_smul, hab, one_smul]
    · show a • (show EuclideanSpace ℝ (Fin 3) from u) +
        b • (show EuclideanSpace ℝ (Fin 3) from u') = _
      rw [hu₂ i t h, hu₂' i t h]
      exact Convex.combo_self hab _
  · by_cases hx₀ : x₀ ∈ B
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx₀
      obtain ⟨U, hU, g, hgc, hg, hgT, hgs⟩ := exists_local_core T i (t, 0)
      rw [T.core] at hU hg
      have hV : ∀ᶠ y in 𝓝 (L i t), y ∈ U ∧ ‖(g y).2‖ < 1 := by
        refine (eventually_mem_set.2 hU).and ?_
        have := (hgc.continuousAt hU).snd.norm.eventually_lt_const (u := 1) (by simp [hg])
        exact this
      set k : M → EuclideanSpace ℝ (Fin 3) := fun y =>
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (g y) ((1 : ℝ), (0 : ℂ)) with hk
      refine ⟨{y | y ∈ U ∧ ‖(g y).2‖ < 1}, hV, fun y => τ y + (show TangentSpace (𝓡 3) y from k y),
        hτ.contMDiffOn.add_section (hgs.mono fun y hy => hy.1),
        fun y hy => ⟨fun hyB => ?_, fun j r hr => ?_⟩⟩
      · have hne : (g y).2 ≠ 0 := fun h0 => hyB <| by
          rw [← hgT y hy.1, show g y = ((g y).1, 0) from Prod.ext rfl h0, T.core]
          exact mem_iUnion.2 ⟨i, _, rfl⟩
        have key : ∀ z, z = y → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ z (k y)) = 0 →
            (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y (k y)) = 0 := by
          rintro z rfl h
          exact h
        have h1 := key _ (hgT y hy.1) (mfderiv_angle_core
          (fun x hx => (hsm x hx).1.mdifferentiableAt (by simp)) hθ i (g y).1 hne)
        exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (hτθ y hyB) h1).trans (add_zero _))
      · have h1 : T i (g y) = T j (r, 0) := by rw [hgT y hy.1, T.core, hr]
        have h2 : k y = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L j) r (1 : ℝ) :=
          (mfderiv_core_congr T h1).trans (mfderiv_core T j r)
        have key : ∀ z, z = y → (show EuclideanSpace ℝ (Fin 3) from τ z) = 0 →
            (show EuclideanSpace ℝ (Fin 3) from τ y) = 0 := by
          rintro z rfl h
          exact h
        have h3 := key _ ((T.core j r).trans hr) ((hτT j (r, 0) (by simp)).trans
          ((FarFloer.Contact.turningVelocity_eq T j (r, 0)).trans (by
            simp only [mul_zero]
            exact map_zero _)))
        exact (congrArg₂ (· + ·) h3 h2).trans (zero_add _)
    · refine ⟨Bᶜ, hBc.isOpen_compl.mem_nhds hx₀, τ, hτ.contMDiffOn, fun y hy => ⟨fun _ => hτθ y hy,
        fun i t h => (hy (mem_iUnion.2 ⟨i, t, h⟩)).elim⟩⟩
  · show 0 < (conj (θ q) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ q (u q))).im
    rw [show (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ q (u q)) = _ from (hu q).1 hq, mul_left_comm,
      mul_comm (conj (θ q)), Complex.mul_conj, Complex.normSq_eq_norm_sq, (hsm q hq).2.1]
    simp

omit [T2Space M] in
/-- The angular speed of a smooth field is continuous off the binding. -/
theorem continuousOn_angularSpeed (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) (hB : IsClosed (⋃ i, range (L i))) :
    ContinuousOn (fun q => angularSpeed θ q (w q)) (⋃ i, range (L i))ᶜ := fun q hq => by
  have hre : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => (θ z).re) q :=
    Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp q (hsm q hq)
  have him : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => (θ z).im) q :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp q (hsm q hq)
  refine (((hre.mul (Manifold.contMDiffAt_mfderiv_apply him (hw q))).sub
    (him.mul (Manifold.contMDiffAt_mfderiv_apply hre (hw q)))).continuousAt.congr
      ?_).continuousWithinAt
  filter_upwards [hB.isOpen_compl.mem_nhds hq] with z hz
  have hd := (hsm z hz).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply (g := Complex.imCLM) (f := θ) z
    Complex.imCLM.mdifferentiableAt hd (w z)
  have h2 := mfderiv_comp_apply (g := Complex.reCLM) (f := θ) z
    Complex.reCLM.mdifferentiableAt hd (w z)
  rw [Complex.imCLM.mfderiv_eq] at h1
  rw [Complex.reCLM.mfderiv_eq] at h2
  set d : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ z (w z)
  have h1' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (θ z).im) z (w z) = d.im := h1
  have h2' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (θ z).re) z (w z) = d.re := h2
  show (θ z).re * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (θ z).im) z (w z)) -
    (θ z).im * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (θ z).re) z (w z)) = (conj (θ z) * d).im
  rw [h1', h2']
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **A field across the pages with given values** on a compact set off the binding where these
cross the pages in the right direction. -/
theorem exists_isBookField_eqOn [CompactSpace M] {T : Knot.Tube L}
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
    (hθ : ∀ i t (w : ℂ), w ≠ 0 → θ (T i (t, w)) = w / (‖w‖ : ℂ))
    {w : ∀ q : M, TangentSpace (𝓡 3) q} (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) {K : Set M} (hK : IsCompact K)
    (hKB : Disjoint K (⋃ i, range (L i)))
    (hKw : ∀ q ∈ K, 0 < angularSpeed θ q (w q)) :
    ∃ u : ∀ q : M, TangentSpace (𝓡 3) q,
      Continuous (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) ∧ IsBookField L θ u ∧
      ∀ q ∈ K, u q = w q := by
  obtain ⟨b, hb, hbook⟩ := exists_isBookField hsm hθ
  have hBc : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have hVo := (continuousOn_angularSpeed (fun x hx => (hsm x hx).1) hw hBc).isOpen_inter_preimage
    hBc.isOpen_compl (isOpen_Ioi (a := (0 : ℝ)))
  set V := (⋃ i, range (L i))ᶜ ∩ (fun q => angularSpeed θ q (w q)) ⁻¹' Ioi 0
  have hKV : K ⊆ V := fun q hq => ⟨disjoint_left.1 hKB hq, hKw q hq⟩
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl
    hK.isClosed (disjoint_compl_left_iff_subset.2 hKV)
  refine ⟨fun q => (1 - ψ q) • b q + ψ q • w q, Manifold.continuous_tangent_smul_add_smul
    (p := id) hb.continuous hw.continuous (continuous_const.sub ψ.continuous) ψ.continuous,
    ⟨fun q hq => ?_, fun i t => ?_⟩, fun q hq => ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hbook.pos q hq
    have h2 := hψ q
    by_cases hV : q ∈ V
    · have h3 : 0 < angularSpeed θ q (w q) := hV.2
      nlinarith [h2.1, h2.2, mul_nonneg (sub_nonneg.2 h2.2) h1.le, mul_nonneg h2.1 h3.le]
    · simpa [show ψ q = 0 from hψ0 hV] using h1
  · have h : ψ (L i t) = 0 := hψ0 fun h => h.1 (mem_iUnion.2 ⟨i, t, rfl⟩)
    simpa [h] using hbook.core i t
  · simp [show ψ q = 1 from hψ1 hq]

end FurtherProofs.ContactClass

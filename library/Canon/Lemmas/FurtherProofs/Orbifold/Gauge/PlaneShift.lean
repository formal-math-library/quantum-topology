/-
Maps of the product of the plane with an orbifold which move the plane alone.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath

/-!
# Maps which move the plane alone

A bundle with connection over an orbifold is pulled back to the product of the plane with it.  Let a
map of this product keep the points of the orbifold, with the identity on the fibres.  Then it keeps
the connection, and the one-forms which come from the orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.matrix_eq_one`: the frames of the orbifold
  are kept up to the directions of the plane.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.shift_eq_zero_of_plane`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.formMap_eq_of_plane`: the connection and
  the one-forms which come from the orbifold are kept.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {G : QuaternionBundle T}

/-- The directions of the orbifold in a combination of the frame. -/
private theorem sum_smul_frame (c : Fin (n + 2) → ℝ) (q : ℝ × ℝ × Cover I X) :
    ((∑ i, c i • (T.cylinder.cylinder.cover.frame i q : ℝ × ℝ × E) : ℝ × ℝ × E)).2.2 =
      ∑ i : Fin n, c i.succ.succ • (T.cover.frame i q.2.2 : E) := by
  have h1 := InstantonKnot.sum_smul_cylinderFrame (e := T.cylinder.cover.frame) c q
  have h2 := InstantonKnot.sum_smul_cylinderFrame (e := T.cover.frame) (fun i => c i.succ) q.2
  exact (congrArg (fun v : ℝ × ℝ × E => v.2.2) h1).trans (congrArg (fun v : ℝ × E => v.2) h2)

/-- A lift of a map which keeps the points of the orbifold keeps those of the manifold over it near
a regular point. -/
private theorem eventually_eq {e : OpenPartialHomeomorph (ℝ × ℝ × X) (ℝ × ℝ × X)}
    (he : ∀ p ∈ e.source, (e p).2.2 = p.2.2) {p : ℝ × ℝ × X}
    (hr : lift p.2.2 ∈ (regular : Set (Cover I X)))
    {d : OpenPartialHomeomorph (ℝ × ℝ × Cover I X) (ℝ × ℝ × Cover I X)}
    (hd : OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))
      (I' := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) e p d) :
    ∀ᶠ z in 𝓝 (lift p : Cover (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (ℝ × ℝ × X)),
      (d z).2.2 = z.2.2 := by
  obtain ⟨W, hW, hpW, -, hinj⟩ := exists_injOn_proj hr
  set q : ℝ × ℝ × Cover I X := (p.1, p.2.1, lift p.2.2)
  have hq : q ∈ d.source := hd.lift_mem_source
  have h1 : (d q).2.2 = lift p.2.2 :=
    (congrArg (fun q : ℝ × ℝ × Cover I X => q.2.2) hd.apply_lift).trans
      (congrArg lift (he p hd.mem_source))
  have h3 : Continuous fun z : ℝ × ℝ × Cover I X => z.2.2 := continuous_snd.comp continuous_snd
  have h2 : ContinuousAt (fun z : ℝ × ℝ × Cover I X => (d z).2.2) q :=
    h3.continuousAt.comp (d.continuousAt hq)
  filter_upwards [d.open_source.mem_nhds hq, h2.preimage_mem_nhds (hW.mem_nhds (h1 ▸ hpW)),
    h3.continuousAt.preimage_mem_nhds (hW.mem_nhds hpW)] with z hz hz2 hz3
  exact hinj hz2 hz3 ((congrArg (fun q : ℝ × ℝ × X => q.2.2) (hd.proj_apply hz)).trans
    (he _ (hd.proj_mem_source hz)))

variable
  {e : OpenPartialHomeomorph (ℝ × ℝ × X) (ℝ × ℝ × X)}
  {B : ℝ × ℝ × X → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
  {b : ℝ × ℝ × X → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]}
  (h : G.cylinder.cylinder.IsBundleMap G.cylinder.cylinder e (fun _ => .refl ℝ ℍ[ℝ]) B b)
  (he : ∀ p ∈ e.source, (e p).2.2 = p.2.2) {p : ℝ × ℝ × X} (hp : p ∈ e.source)
include h he hp

/-- At the regular points the frame of the orbifold is kept up to the directions of the plane. -/
theorem matrix_eq_one (hr : lift p.2.2 ∈ (regular : Set (Cover I X))) (i : Fin (n + 2))
    (l : Fin n) : B p i l.succ.succ = (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i l.succ.succ := by
  obtain ⟨d, W, C, c, hd⟩ := h.exists_lift hp
  have h1 := eventually_eq he hr hd.toIsLift
  have h2 := hd.isBundleMap.mfderiv_frame i hd.lift_mem_source
  set q : ℝ × ℝ × Cover I X := (p.1, p.2.1, lift p.2.2)
  have h3 (z : ℝ × ℝ × Cover I X) : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I
      (fun z : ℝ × ℝ × Cover I X => z.2.2) z
        ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))) :=
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) z.2).comp z
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod I) z)
  have h4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) d q :=
    (hd.contMDiffOn.contMDiffAt (d.open_source.mem_nhds hd.lift_mem_source)).mdifferentiableAt
      (by simp)
  have h5 := ((h3 (d q)).comp q h4.hasMFDerivAt).congr_of_eventuallyEq
    (h1.mono fun z hz => hz.symm)
  have h6 := congrArg (fun L : ℝ × ℝ × E →L[ℝ] E => L (T.cylinder.cylinder.cover.frame i q))
    (hasMFDerivAt_unique h5 (h3 q))
  have h7 : C q = B p := by
    have h8 := (hd.apply_eq hd.lift_mem_source (mem_insert _ _)).2.1
    rwa [proj_lift] at h8
  have h8 := (congrArg (fun v : ℝ × ℝ × E => v.2.2) h2).symm.trans h6
  have h9 : (T.cylinder.cylinder.cover.frame i q : ℝ × ℝ × E) =
      ∑ l, (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i l •
        (T.cylinder.cylinder.cover.frame l q : ℝ × ℝ × E) := by
    simp [Matrix.one_apply]
  have h10 := (sum_smul_frame (T := T) (C q i) (d q)).symm.trans
    (h8.trans ((congrArg (fun v : ℝ × ℝ × E => v.2.2) h9).trans (sum_smul_frame (T := T) _ q)))
  have h11 : (d q).2.2 = q.2.2 := h1.self_of_nhds
  have h12 := (congrArg (fun y : Cover I X => ∑ l : Fin n, C q i l.succ.succ •
    (T.cover.frame l y : E)) h11).symm.trans h10
  rw [← h7]
  exact congrFun (congrFun (T.cover.eq_of_sum_smul_frame_eq
    (A := Matrix.of fun _ l => C q i l.succ.succ)
    (B := Matrix.of fun _ l => (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i l.succ.succ)
    fun _ => h12) l) l

variable [I.Boundaryless] [T2Space X]

/-- A map which moves the plane alone keeps the connection over the regular points. -/
private theorem shift_eq_zero_of_regular (hr : lift p.2.2 ∈ (regular : Set (Cover I X))) :
    b p = 0 := by
  refine PiLp.ext fun i => InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie (h.re_eq_zero p i)
    fun v => ?_
  obtain ⟨u, hu, h1⟩ := G.exists_read_eventuallyEq hr (T.cover.mem_source_index _)
    (G.cover.turn (T.cover.index (lift p.2.2)) (lift p.2.2) v)
  have h2 : u p.2.2 = v := by
    have h3 := (G.cover.turn _ _).injective h1.self_of_nhds
    rwa [Function.comp_apply, proj_lift] at h3
  have h3 : G.cylinder.cylinder.IsSmooth fun q => u q.2.2 := hu.comp_snd.comp_snd
  have h4 := h.deriv_comp i hp (h3.isSmoothAt _).isDiffAt
  have h5 (q : ℝ × ℝ × X) (l : Fin (n + 2)) : G.cylinder.cylinder.deriv l (fun q => u q.2.2) q =
      (Fin.cons 0 (Fin.cons 0 fun l => G.deriv l u q.2.2) : Fin (n + 2) → ℍ[ℝ]) l := by
    refine Fin.cases ?_ (fun l => ?_) l
    · exact (MetricBundle.cylinder_deriv_zero (h3.isSmoothAt q).isDiffAt).trans
        (deriv_const q.1 (u q.2.2))
    · refine (MetricBundle.cylinder_deriv_succ (h3.isSmoothAt q).isDiffAt l).trans ?_
      refine Fin.cases ?_ (fun l => ?_) l
      · exact (MetricBundle.cylinder_deriv_zero (hu.comp_snd.isSmoothAt q.2).isDiffAt).trans
          (deriv_const q.2.1 (u q.2.2))
      · exact MetricBundle.cylinder_deriv_succ (hu.comp_snd.isSmoothAt q.2).isDiffAt l
  have h6 : (fun y => (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm (u (e y).2.2)) =ᶠ[𝓝 p]
      fun y => u y.2.2 := by
    filter_upwards [e.open_source.mem_nhds hp] with y hy
    exact congrArg u (he y hy)
  rw [MetricBundle.deriv_congr_of_eventuallyEq h6] at h4
  simp only [h5, he p hp, h2] at h4
  have h7 (w : Fin (n + 2) → ℍ[ℝ]) (h0 : w 0 = 0) (h1 : w (Fin.succ 0) = 0) :
      ∑ l, B p i l • w l = w i := by
    have h8 : ∑ l, B p i l • w l = ∑ l, (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i l • w l := by
      simp only [Fin.sum_univ_succ, h0, h1, smul_zero, h.matrix_eq_one he hp hr]
    simpa [Matrix.one_apply] using h8
  rw [h7 _ rfl rfl] at h4
  exact sub_eq_self.1 h4.symm

omit hp in
/-- **A map which moves the plane alone keeps the connection** of a bundle pulled back from the
orbifold. -/
theorem shift_eq_zero_of_plane {p : ℝ × ℝ × X} (hp : p ∈ e.source) : b p = 0 := by
  refine h.shift_eq_zero hp ?_
  filter_upwards [e.open_source.mem_nhds hp] with q hq hr
  exact h.shift_eq_zero_of_regular he hq hr.2.2

omit [T2Space X] hp in
/-- **A map which moves the plane alone keeps the one-forms** which come from the orbifold. -/
theorem formMap_eq_of_plane {A : ℝ × ℝ × X → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]}
    (hA : G.cylinder.cylinder.forms.IsSmooth A) (h0 : ∀ q, A q 0 = 0) (h1 : ∀ q, A q 1 = 0)
    (heA : ∀ q ∈ e.source, A (e q) = A q) {p : ℝ × ℝ × X} (hp : p ∈ e.source) :
    InstantonKnot.formMap (B p) (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm (A (e p)) = A p := by
  have h2 {q : ℝ × ℝ × X} (hq : q ∈ e.source) (hr : lift q.2.2 ∈ (regular : Set (Cover I X))) :
      InstantonKnot.formMap (B q) (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm (A (e q)) = A q := by
    refine PiLp.ext fun i => ?_
    rw [InstantonKnot.formMap_apply_eq, heA q hq]
    have h3 : ∑ l, B q i l • A q l =
        ∑ l, (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i l • A q l := by
      have h4 : A q (Fin.succ 0) = 0 := h1 q
      simp only [Fin.sum_univ_succ, h0, h4, smul_zero, h.matrix_eq_one he hq hr]
    exact h3.trans (by simp [Matrix.one_apply])
  have h3 := OrbifoldSpace.eq_of_eventually_regular
    (h.isSmoothAt_form hp (hA.isSmoothAt _)).continuousAt (hA.isSmoothAt p).continuousAt ?_
  · rw [InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read, Function.comp_apply,
      Function.comp_apply, proj_lift] at h3
    exact (LinearIsometryEquiv.injective _) h3
  · filter_upwards [(e.open_source.preimage continuous_proj).mem_nhds
      (by rwa [mem_preimage, proj_lift])] with y hy hr
    simp only [InstantonKnot.MetricBundle.read, Function.comp_apply,
      h2 hy (lift_mem_regular_iff.2 hr.2.2)]

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

/-
Framed links carried onto the framed link of a graph clasper: that of the proofs and the official
notion.
-/
import Canon.Lemmas.Links2.Proofs.GraphClasper.Surgery
import Canon.Published2.GraphClasper.AssociatedLink

/-!
# Framed links carried onto the framed link of a graph clasper

The proofs say with `Canon.GraphClasper.IsCarriedLink` that a map carries the tubes of a framed link
onto the framed link of a clasper of theirs: the cores onto its curves, the framings into its
framing planes near them.  The official `Published2.GraphClasper.CarriesToLink` is about links
framed by vector fields and official claspers: the map carries the components onto the curves, and
its differential carries the vectors of the field into the planes of the framing.

## Main results

* `Published2.Links.GraphClasper.carriesToLink_iff`: for the diffeomorphisms of an oriented
  3-manifold that preserve the orientation, the two notions agree once the curves of the official
  clasper have been moved to those of the clasper of the proofs.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

/-- If a linear function `π` of a map vanishes on a line near a point, it vanishes on the derivative
of the map along the line. -/
theorem map_apply_eq_zero {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → F}
    {m : V →L[ℝ] F} {p : V} (hf : HasFDerivAt f m p) (π : F →L[ℝ] G) {v : V}
    (h : ∀ᶠ r : ℝ in 𝓝 0, π (f (p + r • v)) = 0) : π (m v) = 0 :=
  ((π.hasFDerivAt.comp p hf).hasLineDerivAt v).unique
    ((hasDerivAt_const (0 : ℝ) (0 : G)).congr_of_eventuallyEq h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- If the core of a tube `A` lies in that of a tube `K`, and its real annulus starts in that of
`K`, then at each point of the core the real plane of `A` is that of `K`. -/
theorem exists_transition {A K : Circle × ℂ → M}
    (hA : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ A)
    (hK : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ K) (hinj : Injective K)
    (hcore : Canon.coreCircle A ⊆ Canon.coreCircle K)
    (hplane : ∀ z, ∀ᶠ t : ℝ in 𝓝 0, A (z, (t : ℂ)) ∈ K '' {q | q.2.im = 0}) {s u : ℝ}
    (h : Canon.solidTorusCover A (s, 0) = Canon.solidTorusCover K (u, 0)) :
    ∃ m : ℝ × ℂ →L[ℝ] ℝ × ℂ, Injective m ∧ (m (1, 0)).2 = 0 ∧ (m (0, 1)).2.im = 0 ∧
      ∀ v : ℝ × ℂ, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Canon.solidTorusCover A) ⟨(s, 0), v⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Canon.solidTorusCover K) ⟨(u, 0), m v⟩ := by
  have hA' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Canon.solidTorusCover A) (s, 0) :=
    FramedSurgery.isLocalDiffeomorphAt_solidTorusCover_iff.2 (hA _)
  have hK' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Canon.solidTorusCover K) (u, 0) :=
    FramedSurgery.isLocalDiffeomorphAt_solidTorusCover_iff.2 (hK _)
  let f : ℝ × ℂ → ℝ × ℂ := hK'.localInverse ∘ Canon.solidTorusCover A
  have hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f (s, 0) :=
    hA'.comp _ _ (by rw [h]; exact hK'.localInverse_isLocalDiffeomorphAt)
  have hfs : f (s, 0) = (u, 0) := by
    show hK'.localInverse (Canon.solidTorusCover A (s, 0)) = _
    rw [h]
    exact hK'.localInverse_left_inv hK'.localInverse_mem_target
  have hev : Canon.solidTorusCover A =ᶠ[𝓝 (s, 0)] Canon.solidTorusCover K ∘ f := by
    have h1 := hK'.localInverse_eventuallyEq_right
    rw [← h] at h1
    exact (hA'.contMDiffAt.continuousAt.eventually h1).mono fun y hy => hy.symm
  have hd : DifferentiableAt ℝ f (s, 0) :=
    mdifferentiableAt_iff_differentiableAt.1 (hf.mdifferentiableAt (by simp))
  refine ⟨fderiv ℝ f (s, 0), ?_, ?_, ?_, fun v => ?_⟩
  · have h1 := (hf.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [← mfderiv_eq_fderiv]
    exact h1
  · refine map_apply_eq_zero hd.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℂ) ?_
    have hl : Tendsto (fun r : ℝ => ((s, 0) : ℝ × ℂ) + r • ((1, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 (s, 0)) :=
      (by fun_prop : Continuous fun r : ℝ => ((s, 0) : ℝ × ℂ) + r • ((1, 0) : ℝ × ℂ)).tendsto' _ _
        (by simp)
    filter_upwards [hl.eventually hev] with r hr
    obtain ⟨z, hz⟩ := hcore ⟨Circle.exp (s + r), rfl⟩
    have h1 : K (z, 0) =
        K (Circle.exp (f ((s, 0) + r • (1, 0))).1, (f ((s, 0) + r • (1, 0))).2) := by
      refine hz.trans (Eq.trans ?_ hr)
      simp [Canon.solidTorusCover]
    exact (congrArg Prod.snd (hinj h1)).symm
  · refine map_apply_eq_zero hd.hasFDerivAt (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) ?_
    have hl : Tendsto (fun r : ℝ => ((s, 0) : ℝ × ℂ) + r • ((0, 1) : ℝ × ℂ)) (𝓝 0) (𝓝 (s, 0)) :=
      (by fun_prop : Continuous fun r : ℝ => ((s, 0) : ℝ × ℂ) + r • ((0, 1) : ℝ × ℂ)).tendsto' _ _
        (by simp)
    filter_upwards [hl.eventually hev, hplane (Circle.exp s)] with r hr ⟨q, hq, hqr⟩
    have h1 : K q = K (Circle.exp (f ((s, 0) + r • (0, 1))).1, (f ((s, 0) + r • (0, 1))).2) := by
      refine hqr.trans (Eq.trans ?_ hr)
      simp [Canon.solidTorusCover]
    have h2 : q.2.im = _ := congrArg (fun x : Circle × ℂ => x.2.im) (hinj h1)
    exact h2.symm.trans hq
  · have h1 : tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Canon.solidTorusCover A) ⟨(s, 0), v⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Canon.solidTorusCover K ∘ f) ⟨(s, 0), v⟩ :=
      Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq v))
    have h2 : tangentMap 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) f ⟨(s, 0), v⟩ = ⟨(u, 0), fderiv ℝ f (s, 0) v⟩ :=
      Bundle.TotalSpace.ext hfs (heq_of_eq (by rw [← mfderiv_eq_fderiv]; rfl))
    rw [h1, tangentMap_comp_at ⟨(s, 0), v⟩ (by rw [hfs]; exact hK'.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)), h2]

/-- An injective linear map that keeps the real line, and the real plane modulo it, is given on the
real plane by a triangular matrix. -/
theorem exists_triangular {m : ℝ × ℂ →L[ℝ] ℝ × ℂ} (hm : Injective m) (h1 : (m (1, 0)).2 = 0)
    (h2 : (m (0, 1)).2.im = 0) : ∃ p q r : ℝ, p ≠ 0 ∧ r ≠ 0 ∧
      ∀ a b : ℝ, m (a, (b : ℂ)) = (a * p + b * q, ((b * r : ℝ) : ℂ)) := by
  have e1 : m (1, 0) = ((m (1, 0)).1, 0) := Prod.ext rfl h1
  have e2 : m (0, 1) = ((m (0, 1)).1, ((m (0, 1)).2.re : ℂ)) :=
    Prod.ext rfl (Complex.ext (by simp) (by simpa using h2))
  have hab : ∀ a b : ℝ, m (a, (b : ℂ)) = (a * (m (1, 0)).1 + b * (m (0, 1)).1,
      ((b * (m (0, 1)).2.re : ℝ) : ℂ)) := fun a b => by
    have h3 : ((a, (b : ℂ)) : ℝ × ℂ) = a • (1, 0) + b • (0, 1) := by simp
    rw [h3, map_add, map_smul, map_smul]
    conv_lhs => rw [e1, e2]
    simp
  have hp : (m (1, 0)).1 ≠ 0 := fun h => by
    have h3 := hm (((hab 1 0).trans (by simp [h])).trans (map_zero m).symm)
    exact one_ne_zero (congrArg Prod.fst h3)
  refine ⟨_, _, _, hp, fun h => ?_, hab⟩
  have h3 := hm (((hab (-(m (0, 1)).1 / (m (1, 0)).1) 1).trans
    (by simp [h, div_mul_cancel₀ _ hp])).trans (map_zero m).symm)
  exact one_ne_zero (α := ℂ) (by simpa using congrArg Prod.snd h3)

/-- If the real annuli of two tubes about one circle start in the same annulus, a vector that is
normal to the core in the real plane of one of them is one for the other. -/
theorem exists_tangentMap_eq {A B K : Circle × ℂ → M}
    (hA : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ A)
    (hB : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ B)
    (hK : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ K) (hinj : Injective K)
    (hAK : Canon.coreCircle A ⊆ Canon.coreCircle K) (hBK : Canon.coreCircle B ⊆ Canon.coreCircle K)
    (hAp : ∀ z, ∀ᶠ t : ℝ in 𝓝 0, A (z, (t : ℂ)) ∈ K '' {q | q.2.im = 0})
    (hBp : ∀ z, ∀ᶠ t : ℝ in 𝓝 0, B (z, (t : ℂ)) ∈ K '' {q | q.2.im = 0}) {s t : ℝ}
    (h : Canon.solidTorusCover A (s, 0) = Canon.solidTorusCover B (t, 0)) {a b : ℝ} (hb : b ≠ 0) :
    ∃ a' b' : ℝ, b' ≠ 0 ∧
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Canon.solidTorusCover A) ⟨(s, 0), (a, (b : ℂ))⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Canon.solidTorusCover B) ⟨(t, 0), (a', (b' : ℂ))⟩ := by
  obtain ⟨z, hz⟩ := hAK ⟨Circle.exp s, rfl⟩
  have hu : Canon.solidTorusCover A (s, 0) = Canon.solidTorusCover K (Complex.arg (z : ℂ), 0) := by
    simpa [Canon.solidTorusCover, Circle.exp_arg] using hz.symm
  obtain ⟨m, hm, h1, h2, hmA⟩ := exists_transition hA hK hinj hAK hAp hu
  obtain ⟨n, hn, h3, h4, hnB⟩ := exists_transition hB hK hinj hBK hBp (h.symm.trans hu)
  obtain ⟨p, q, r, -, hr, e⟩ := exists_triangular hm h1 h2
  obtain ⟨p', q', r', hp', hr', e'⟩ := exists_triangular hn h3 h4
  refine ⟨(a * p + b * q - b * r / r' * q') / p', b * r / r', by positivity, ?_⟩
  rw [hmA, hnB, e, e', div_mul_cancel₀ _ hp', div_mul_cancel₀ _ hr', sub_add_cancel]

/-- A graph clasper of the proofs has annuli in which the framings of all framed links start that
orientation-preserving diffeomorphisms carry onto its framed link. -/
theorem exists_annuli [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Canon.ManifoldOrientation (𝓡 3) M}
    (P : Canon.GraphClasper o) : ∃ K, P.IsSurgeryLink K ∧ ∀ {ι : Type} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
      {e : ι ≃ Fin P.numEdges × Bool} {τ : ι → Circle × ℂ → M},
      Canon.IsOrientationPreserving o o Φ → P.IsCarriedLink Φ e τ →
        ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, Φ (τ i (z, (t : ℂ))) ∈ K (e i) '' {q | q.2.im = 0} := by
  obtain ⟨K, hK, hτ⟩ := P.exists_canonicalLink
  refine ⟨K, hK, fun {ι Φ e τ} hΦ h i z => ?_⟩
  have h1 := hτ (τ := fun j => Φ ∘ τ (e.symm j))
    (fun j => (h.link.tube _).comp_of_subset (subset_univ _) Φ.injective.injOn
      (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p)
    (fun j => by simpa only [e.apply_symm_apply] using h.core (e.symm j))
    (fun j z => by simpa only [comp_apply, e.apply_symm_apply] using h.plane (e.symm j) z) (e i) z
  simpa only [comp_apply, e.symm_apply_apply] using h1

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {n : ℕ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] in
/-- The core of a tube, run through by the angle. -/
theorem range_solidTorusCover (τ : Circle × ℂ → M) :
    range (fun s : ℝ => Canon.solidTorusCover τ (s, 0)) = Canon.coreCircle τ := by
  refine subset_antisymm (range_subset_iff.2 fun s => ⟨Circle.exp s, rfl⟩)
    (range_subset_iff.2 fun z => ⟨Complex.arg (z : ℂ), ?_⟩)
  simp [Canon.solidTorusCover, Circle.exp_arg]

/-- The tubes `τ` are tubes of the framed link `(L, ν)`: their cores are the components, and the
fields lie in the planes that the cores span with the longitudes, and are not tangent to the cores.
-/
def AreTubesOf (L : Knot.Link (𝓡 3) M n) (ν : Fin n → ℝ → TangentBundle (𝓡 3) M)
    (τ : Fin n → Circle × ℂ → M) : Prop :=
  ∀ i, range (L i) = Canon.coreCircle (τ i) ∧
    ∀ t s, L i t = Canon.solidTorusCover (τ i) (s, 0) → ∃ a b : ℝ, b ≠ 0 ∧ ν i t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Canon.solidTorusCover (τ i)) ⟨(s, 0), (a, (b : ℂ))⟩

/-- **Framed links carried onto the link of a clasper.**  Let `G` be an official graph clasper and
`(L, ν)` a framed link in an oriented 3-manifold `M`, and `f` an orientation-preserving
diffeomorphism of `M`.  Then `f` carries `(L, ν)` onto the framed link of `G` exactly when there is
an atlas `h` of star charts of `G`, which gives a clasper `P` of the proofs, and a diffeomorphism
`Φ` that carries the standard solid tori of `h` onto the framed link of `P`, such that `Φ ∘ f`
carries tubes of `(L, ν)` onto the framed link of `P`, in the sense of the proofs. -/
theorem carriesToLink_iff {G : Clasper.GraphClasper o γ} {L : Knot.Link (𝓡 3) M n}
    {ν : Fin n → ℝ → TangentBundle (𝓡 3) M} (hν : FramedLinks.IsNormalFraming L ν)
    {e : Fin n ≃ Fin G.numEdges × Bool} {f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hf : Canon.IsOrientationPreserving o.toOther o.toOther f) :
    Published2.GraphClasper.CarriesToLink G L ν e f ↔
      ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
          Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
        (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M)
        (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
        (τ₀ : Fin G.numEdges × Bool → Circle × ℂ → M) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
        (τ : Fin n → Circle × ℂ → M),
        (∀ x t w, ‖w‖ ≤ 1 → τ₀ (ends x) (Circle.exp t, w) = χ (Clasper.endConstituent x)
          (Clasper.slotRot (Clasper.endSlot x) (Clasper.stdTube (t, w)))) ∧
        Canon.IsOrientationPreserving o.toOther o.toOther Φ ∧
        (h.toOtherClasper Clasper.ModelBridge.forthModel).IsCarriedLink Φ (Equiv.refl _) τ₀ ∧
        AreTubesOf L ν τ ∧
        (h.toOtherClasper Clasper.ModelBridge.forthModel).IsCarriedLink (Φ ∘ f) e τ := by
  constructor
  · rintro ⟨-, -, N, κ, ⟨ends, twist, χ, h, -, hκ⟩, hL⟩
    obtain ⟨τ₀, hl, hτ₀⟩ := exists_isFramedLinkTubes h
    obtain ⟨Φ, hΦ, -, -, -, hc⟩ :=
      h.exists_isCarriedLink_toOtherClasper Clasper.ModelBridge.forthModel hl hτ₀
    have hκ' : ∀ i s w, ‖w‖ ≤ 1 → κ i (s, w) = Canon.solidTorusCover (τ₀ i) (s, w) :=
      fun i s w hw => by
        obtain ⟨x, rfl⟩ := ends.surjective i
        exact (hκ x s w hw).trans (hτ₀ x s w hw).symm
    have hfs : ∀ i p, (Φ ∘ f) ((f.symm ∘ τ₀ (e i)) p) = Φ (τ₀ (e i) p) := fun i p =>
      congrArg Φ (f.apply_symm_apply _)
    refine ⟨ends, twist, χ, h, τ₀, Φ, fun i => f.symm ∘ τ₀ (e i), hτ₀, hΦ, hc, fun i =>
      ⟨?_, fun t s hts => ?_⟩, ⟨fun i => ?_, fun i j hij => ?_, inferInstance⟩, fun i =>
        (congrArg Canon.coreCircle (funext (hfs i))).trans (hc.core (e i)), fun i z =>
          (hc.plane (e i) z).mono fun t ht => (hfs i _).symm ▸ ht⟩
    · have h1 := (hL i).1
      rw [funext fun s => hκ' (e i) s 0 (by simp), range_solidTorusCover] at h1
      rw [show Canon.coreCircle (f.symm ∘ τ₀ (e i)) = f.symm '' Canon.coreCircle (τ₀ (e i)) from
        range_comp f.symm _, ← h1, ← image_comp]
      simp
    · have hfL : f (L i t) = κ (e i) (s, 0) := by
        rw [hts, hκ' _ _ _ (by simp)]
        exact f.apply_symm_apply _
      obtain ⟨a, b, hb, hab⟩ := (hL i).2 t s hfL
      refine ⟨a, b, hb, ?_⟩
      have hev : κ (e i) =ᶠ[𝓝 (s, 0)] Canon.solidTorusCover (τ₀ (e i)) := by
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
          (show ‖((s, 0) : ℝ × ℂ).2‖ < 1 by simp)] with q hq using hκ' _ _ _ hq.le
      have h1 : tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ (e i)) ⟨(s, 0), (a, (b : ℂ))⟩ =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Canon.solidTorusCover (τ₀ (e i))) ⟨(s, 0), (a, (b : ℂ))⟩ :=
        Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq _))
      rw [h1] at hab
      have h2 := congrArg (tangentMap (𝓡 3) (𝓡 3) f.symm) hab
      rw [← tangentMap_comp_at _ (f.symm.mdifferentiable (by simp) _)
          (f.mdifferentiable (by simp) _),
        ← tangentMap_comp_at _ (f.symm.mdifferentiable (by simp) _)
          ((FramedSurgery.isLocalDiffeomorphAt_solidTorusCover_iff.2
            ((hl.tube _).isLocalDiffeomorph _)).mdifferentiableAt (by simp)),
        show f.symm ∘ f = id from funext f.symm_apply_apply, tangentMap_id] at h2
      exact h2
    · exact (hl.tube _).comp_of_subset (subset_univ _) f.symm.injective.injOn
        (fun p _ => f.symm.isLocalDiffeomorph p) fun p _ => hf.symm_diffeomorph p
    · simp only [range_comp]
      exact (disjoint_image_iff f.symm.injective).2 (hl.disjoint (e.injective.ne hij))
  · rintro ⟨ends, twist, χ, h, τ₀, Φ, τ, hτ₀, hΦ, hc₀, hτ, hc⟩
    obtain ⟨K, hK, hKc⟩ := exists_annuli (h.toOtherClasper Clasper.ModelBridge.forthModel)
    have hcore : ∀ i, f '' Canon.coreCircle (τ i) = Canon.coreCircle (τ₀ (e i)) := fun i => by
      have h1 := (hc.core i).trans (hc₀.core (e i)).symm
      rw [show Canon.coreCircle ((Φ ∘ f) ∘ τ i) = Φ '' (f '' Canon.coreCircle (τ i)) by
        rw [← image_comp]; exact range_comp (Φ ∘ f) _,
        show Canon.coreCircle (Φ ∘ τ₀ (e i)) = Φ '' Canon.coreCircle (τ₀ (e i)) from
          range_comp Φ _] at h1
      exact Φ.injective.image_injective h1
    refine ⟨hν, f.injective.injOn, _, fun i => Canon.solidTorusCover (τ₀ i),
      ⟨ends, twist, χ, h, rfl, hτ₀⟩, fun i => ⟨?_, fun t s hts => ?_⟩⟩
    · rw [(hτ i).1, hcore, range_solidTorusCover]
    · obtain ⟨s', hs'⟩ : ∃ s', Canon.solidTorusCover (τ i) (s', 0) = L i t := by
        have h1 := (hτ i).1.subset (mem_range_self t)
        rwa [← range_solidTorusCover] at h1
      obtain ⟨a, b, hb, hab⟩ := (hτ i).2 t s' hs'.symm
      have hpull : ∀ {x : M} {S : Set (Circle × ℂ)}, Φ x ∈ K (e i) '' S →
          x ∈ (Φ.symm ∘ K (e i)) '' S := fun {x S} ⟨q, hq, hx⟩ =>
        ⟨q, hq, (congrArg Φ.symm hx).trans (Φ.symm_apply_apply x)⟩
      have hBK : Canon.coreCircle (τ₀ (e i)) ⊆ Canon.coreCircle (Φ.symm ∘ K (e i)) := by
        rintro _ ⟨z, rfl⟩
        obtain ⟨z', hz'⟩ := ((hc₀.core (e i)).trans (hK.2 (e i)).2.1.symm).subset ⟨z, rfl⟩
        exact ⟨z', (congrArg Φ.symm hz').trans (Φ.symm_apply_apply _)⟩
      have hAK : Canon.coreCircle (f ∘ τ i) = Canon.coreCircle (τ₀ (e i)) :=
        (range_comp f _).trans (hcore i)
      obtain ⟨a', b', hb', h1⟩ := exists_tangentMap_eq (A := f ∘ τ i) (B := τ₀ (e i))
        (K := Φ.symm ∘ K (e i)) (s := s') (t := s)
        (fun q => ((hc.link.tube i).isLocalDiffeomorph q).comp _ _ (f.isLocalDiffeomorph _))
        (hc₀.link.tube _).isLocalDiffeomorph
        (fun q => ((hK.1.tube (e i)).isLocalDiffeomorph q).comp _ _ (Φ.symm.isLocalDiffeomorph _))
        (Φ.symm.injective.comp (hK.1.tube (e i)).isOpenEmbedding.injective)
        (hAK.trans_subset hBK) hBK
        (fun z => (hKc (Φ := f.trans Φ) (hΦ.comp hf (Φ.mdifferentiable (by simp))
          (f.mdifferentiable (by simp))) hc i z).mono fun t ht => hpull ht)
        (fun z => (hKc hΦ hc₀ (e i) z).mono fun t ht => hpull ht)
        ((congrArg f hs').trans hts) hb
      refine ⟨a', b', hb', ?_⟩
      rw [hab, ← tangentMap_comp_at _ (f.mdifferentiable (by simp) _)
        ((FramedSurgery.isLocalDiffeomorphAt_solidTorusCover_iff.2
          ((hc.link.tube i).isLocalDiffeomorph _)).mdifferentiableAt (by simp))]
      exact h1

end Published2.Links.GraphClasper

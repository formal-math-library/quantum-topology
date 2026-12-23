import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceSum
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Maps to the fibre product of a quasi-Hamiltonian space and the connections

A smooth map to the loop group space over a quasi-Hamiltonian space `M` is a pair of smooth maps, to
`M` and to the connections, with the same value in `G`.

## Main results

* `FurtherNotions.LoopGroup.existsUnique_lift`: the universal property.
* `FurtherNotions.LoopGroup.existsUnique_diffeomorph`: two such spaces are the same manifold over `M`
  and the connections.
* `FurtherNotions.LoopGroup.isFibreProduct_iff_existsUnique_lift`: the universal property characterises
  the fibre product.
-/

open Set Function LieGroup
open scoped Manifold ContDiff

universe v

noncomputable section

namespace FurtherNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}
  {d : ℕ} {N : HamiltonianLoopSpace.{v} m s} {M : QuasiHamiltonianSpace.{v} m d}
  {q : N.carrier → M.carrier}
  {F H P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [TopologicalSpace P] [ChartedSpace H P]

/-- **The universal property.** Smooth maps to `M` and to the connections with the same value in `G`
come from exactly one smooth map to the fibre product. -/
theorem existsUnique_lift (h : N.IsFibreProduct M q) {a : P → M.carrier}
    (ha : ContMDiff J (𝓡 d) ∞ a) {b : P → LoopConnection E s}
    (hb : ContMDiff J 𝓘(ℝ, LoopConnection E s) ∞ b)
    (hab : ∀ p, M.momentMap (a p) = loopHolonomy (b p) 1) :
    ∃! f : P → N.carrier, ContMDiff J 𝓘(ℝ, N.Model) ∞ f ∧ (∀ p, q (f p) = a p) ∧
      ∀ p, N.momentMap (f p) = b p := by
  refine existsUnique_of_exists_of_unique ?_ fun f f' hf hf' => funext fun p => h.2.1
    (Prod.ext ((hf.2.1 p).trans (hf'.2.1 p).symm) ((hf.2.2 p).trans (hf'.2.2 p).symm))
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, sec, g, hcov⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  let hol : LoopConnection E s → G := fun A => loopHolonomy A 1
  let S : Set (M.carrier × LoopConnection E s) := Manifold.fibreProduct M.momentMap hol
  rcases isEmpty_or_nonempty S with hS | ⟨⟨p₀⟩⟩
  · have : IsEmpty P := ⟨fun p => hS.false ⟨(a p, b p), hab p⟩⟩
    exact ⟨isEmptyElim, fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  have hΦ := M.isQuasiHamiltonian.contMDiff_momentMap
  have hΨ := N.isHamiltonian.contMDiff_momentMap
  obtain ⟨dd⟩ := hcov.nonempty_slices_fibreProduct SobolevLoop.contMDiff_uncurry_gaugeAction hΦ p₀
  let K := LinearMap.ker (Manifold.fibreConstraint (𝓡 d) 𝓘(ℝ, E) M.momentMap hol p₀).toLinearMap
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
  let _ := Manifold.sliceChartedSpace dd
  have := Manifold.isManifold_slice dd
  have hval := Manifold.contMDiff_slice_val dd
  -- the comparison with the fibre product as a submanifold
  let e : N.carrier → S := fun x => ⟨(q x, N.momentMap x), (h.2.2.1 _).1 ⟨x, rfl⟩⟩
  have he : ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, K) ∞ e :=
    Manifold.contMDiff_slice_of_comp_val dd (h.1.prodMk hΨ)
  have hbij : Bijective e := ⟨fun x y hxy => h.2.1 (congrArg Subtype.val hxy), fun p =>
    let ⟨x, hx⟩ := (h.2.2.1 p.1).2 p.2
    ⟨x, Subtype.ext hx⟩⟩
  have hq : ∀ x, MDifferentiableAt 𝓘(ℝ, N.Model) (𝓡 d) q x := h.1.mdifferentiable (by simp)
  have hΨd : ∀ x, MDifferentiableAt 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x :=
    hΨ.mdifferentiable (by simp)
  have hchain : ∀ (x : N.carrier) (u : TangentSpace 𝓘(ℝ, N.Model) x),
      mfderiv 𝓘(ℝ, K) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) (Subtype.val : S → _) (e x)
        (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, K) e x u) =
      (mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x u,
        mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x u) := fun x u => by
    have h1 := mfderiv_comp_apply x (hval.mdifferentiable (by simp) (e x))
      (he.mdifferentiable (by simp) x) u
    rw [← h1, show (Subtype.val : S → _) ∘ e = fun x => (q x, N.momentMap x) from rfl,
      mfderiv_prodMk (hq x) (hΨd x)]
    rfl
  have hd : ∀ x, Bijective (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, K) e x) := fun x => by
    have key := h.2.2.2 x
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun w => ?_⟩
    · have h1 := hchain x u
      rw [hu, map_zero] at h1
      obtain ⟨u₀, -, huniq⟩ := (key 0 0).2 ((map_zero _).trans (map_zero _).symm)
      exact (huniq u ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩).trans
        (huniq 0 ⟨map_zero _, map_zero _⟩).symm
    · have hv := hval.mdifferentiable (by simp) (e x)
      have h1 := mfderiv_comp_apply (e x) (f := fun y : S => y.1.1) (g := M.momentMap)
        (hΦ.mdifferentiable (by simp) _) (mdifferentiableAt_fst.comp (e x) hv) w
      have h2 := mfderiv_comp_apply (e x) (f := fun y : S => y.1.2) (g := hol)
        (hcov.contMDiff_hol.mdifferentiable (by simp) _) (mdifferentiableAt_snd.comp (e x) hv) w
      have h3 := mfderiv_comp_apply (e x) (f := (Subtype.val : S → _)) (g := Prod.fst)
        mdifferentiableAt_fst hv w
      have h4 := mfderiv_comp_apply (e x) (f := (Subtype.val : S → _)) (g := Prod.snd)
        mdifferentiableAt_snd hv w
      rw [mfderiv_fst] at h3
      rw [mfderiv_snd] at h4
      rw [show M.momentMap ∘ (fun y : S => y.1.1) = hol ∘ fun y : S => y.1.2 from
        funext fun y => y.2, h2] at h1
      obtain ⟨u, hu, -⟩ := (key _ _).2
        ((congrArg _ h3).symm.trans (h1.symm.trans (congrArg _ h4)))
      exact ⟨u, Manifold.injective_mfderiv_slice_val dd (e x)
        ((hchain x u).trans (Prod.ext hu.1 hu.2))⟩
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) he hbij hd
  let f : P → N.carrier := fun p => φ.symm ⟨(a p, b p), hab p⟩
  have hf : ∀ p, (q (f p), N.momentMap (f p)) = (a p, b p) := fun p =>
    congrArg Subtype.val ((congrFun hφ (f p)).symm.trans (φ.apply_symm_apply _))
  exact ⟨f, φ.symm.contMDiff.comp (Manifold.contMDiff_slice_of_comp_val dd (ha.prodMk hb)),
    fun p => congrArg Prod.fst (hf p), fun p => congrArg Prod.snd (hf p)⟩

/-- **Uniqueness.** Two fibre products of `M` with the connections are diffeomorphic in exactly one
way over `M` and the connections. -/
theorem existsUnique_diffeomorph {N' : HamiltonianLoopSpace.{v} m s} {q' : N'.carrier → M.carrier}
    (h : N.IsFibreProduct M q) (h' : N'.IsFibreProduct M q') :
    ∃! e : N.carrier ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N'.Model)⟯ N'.carrier,
      (∀ x, q' (e x) = q x) ∧ ∀ x, N'.momentMap (e x) = N.momentMap x := by
  obtain ⟨f, ⟨hf, hq, hΨ⟩, -⟩ := existsUnique_lift h' h.1 N.isHamiltonian.contMDiff_momentMap
    fun x => (h.2.2.1 _).1 ⟨x, rfl⟩
  obtain ⟨f', ⟨hf', hq', hΨ'⟩, -⟩ := existsUnique_lift h h'.1 N'.isHamiltonian.contMDiff_momentMap
    fun x => (h'.2.2.1 _).1 ⟨x, rfl⟩
  refine ⟨⟨⟨f, f', fun x => h.2.1 (Prod.ext ((hq' _).trans (hq x)) ((hΨ' _).trans (hΨ x))),
    fun x => h'.2.1 (Prod.ext ((hq _).trans (hq' x)) ((hΨ _).trans (hΨ' x)))⟩, hf, hf'⟩, ⟨hq, hΨ⟩,
    fun e he => Diffeomorph.ext fun x => h'.2.1 (Prod.ext ((he.1 x).trans (hq x).symm)
      ((he.2 x).trans (hΨ x).symm))⟩

/-- **The fibre product is the pull-back.** A loop group space with a map to `M` is the fibre
product exactly if it is the pull-back of the moment map and the holonomy among Banach manifolds: a
smooth map to it is a pair of smooth maps, to `M` and to the connections, with the same value in
`G`. -/
theorem isFibreProduct_iff_existsUnique_lift : N.IsFibreProduct M q ↔
    ContMDiff 𝓘(ℝ, N.Model) (𝓡 d) ∞ q ∧
      (∀ x, M.momentMap (q x) = loopHolonomy (N.momentMap x) 1) ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (P : Type v)
        [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] (a : P → M.carrier)
        (b : P → LoopConnection E s), ContMDiff 𝓘(ℝ, F) (𝓡 d) ∞ a →
          ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) ∞ b →
            (∀ p, M.momentMap (a p) = loopHolonomy (b p) 1) →
              ∃! f : P → N.carrier, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, N.Model) ∞ f ∧ (∀ p, q (f p) = a p) ∧
                ∀ p, N.momentMap (f p) = b p := by
  refine ⟨fun h => ⟨h.1, fun x => (h.2.2.1 _).1 ⟨x, rfl⟩, fun F _ _ _ P _ _ _ a b ha hb hab =>
    existsUnique_lift h ha hb hab⟩, fun ⟨hq, hc, hl⟩ => ?_⟩
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, sec, g, hcov⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  let hol : LoopConnection E s → G := fun A => loopHolonomy A 1
  let S : Set (M.carrier × LoopConnection E s) := Manifold.fibreProduct M.momentMap hol
  let e : N.carrier → S := fun x => ⟨(q x, N.momentMap x), hc x⟩
  have hΦ := M.isQuasiHamiltonian.contMDiff_momentMap
  have hΨ := N.isHamiltonian.contMDiff_momentMap
  rcases isEmpty_or_nonempty S with hS | ⟨⟨p₀⟩⟩
  · have : IsEmpty N.carrier := ⟨fun x => hS.false (e x)⟩
    exact ⟨hq, injective_of_subsingleton _, fun p => ⟨fun ⟨x, _⟩ => isEmptyElim x, fun hp =>
      (hS.false ⟨p, hp⟩).elim⟩, isEmptyElim⟩
  let K := LinearMap.ker (Manifold.fibreConstraint (𝓡 d) 𝓘(ℝ, E) M.momentMap hol p₀).toLinearMap
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
  have hV := SobolevLoop.contMDiff_uncurry_gaugeAction (E := E) (G := G) (s := s)
  have key (p : S) : ∃ D : Manifold.SliceAt ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) K S p,
      LinearMap.ker (Manifold.fibreConstraint (𝓡 d) 𝓘(ℝ, E) M.momentMap hol p).toLinearMap ≤
        LinearMap.range (mfderiv 𝓘(ℝ, K) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) D.param (D.proj p) :
          K →L[ℝ] EuclideanSpace ℝ (Fin d) × LoopConnection E s).toLinearMap := by
    obtain ⟨i⟩ := hcov.nonempty_ker_fibreConstraint_equiv (IX := 𝓡 d) hV M.momentMap p₀.1 p.1
    obtain ⟨D, hD⟩ := hcov.exists_sliceAt_fibreProduct hV hΦ p.2 i
    exact ⟨D, (hD p ⟨p.2, D.mem_U⟩).1.ge⟩
  choose dd hdd using key
  let _ := Manifold.sliceChartedSpace dd
  have := Manifold.isManifold_slice dd
  have hval := Manifold.contMDiff_slice_val dd
  have he : ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, K) ∞ e :=
    Manifold.contMDiff_slice_of_comp_val dd (hq.prodMk hΨ)
  obtain ⟨f, ⟨hf, hf₁, hf₂⟩, -⟩ := hl K S (fun p => p.1.1) (fun p => p.1.2)
    (contMDiff_fst.comp hval) (contMDiff_snd.comp hval) fun p => p.2
  have hfe : f ∘ e = id := by
    have := N.isHamiltonian.completeSpace
    exact (hl N.Model N.carrier q N.momentMap hq hΨ hc).unique
      ⟨hf.comp he, fun x => hf₁ (e x), fun x => hf₂ (e x)⟩
        ⟨contMDiff_id, fun _ => rfl, fun _ => rfl⟩
  have hef (p : S) : (q (f p), N.momentMap (f p)) = p.1 := Prod.ext (hf₁ p) (hf₂ p)
  refine ⟨hq, fun x y hxy => ?_, fun p => ⟨?_, fun hp => ⟨f ⟨p, hp⟩, hef ⟨p, hp⟩⟩⟩, fun x v α => ?_⟩
  · exact (congrFun hfe x).symm.trans ((congrArg f (Subtype.ext hxy : e x = e y)).trans
      (congrFun hfe y))
  · rintro ⟨x, rfl⟩
    exact hc x
  have hqd := hq.mdifferentiable (by simp)
  have hΨd := hΨ.mdifferentiable (by simp)
  have hed := he.mdifferentiable (by simp)
  have hfd := hf.mdifferentiable (by simp)
  have hvd := hval.mdifferentiable (by simp)
  have hpair (x : N.carrier) (u : TangentSpace 𝓘(ℝ, N.Model) x) :
      mfderiv 𝓘(ℝ, N.Model) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s))
        (fun x : N.carrier => (q x, N.momentMap x)) x u = (mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x u,
          mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x u) := by
    rw [mfderiv_prodMk (hqd x) (hΨd x)]
    rfl
  refine ⟨fun ⟨u, ⟨hu, hu'⟩, _⟩ => ?_, fun h => ?_⟩
  · have h1 := mfderiv_comp_apply x ((hΦ.mdifferentiable (by simp)) (q x)) (hqd x) u
    have h2 := mfderiv_comp_apply (g := hol) x ((hcov.contMDiff_hol.mdifferentiable (by simp)) _)
      (hΨd x) u
    rw [show M.momentMap ∘ q = hol ∘ N.momentMap from funext hc, h2, hu, hu'] at h1
    exact h1.symm
  have hmem : ((v, α) : EuclideanSpace ℝ (Fin d) × LoopConnection E s) ∈ LinearMap.ker
      (Manifold.fibreConstraint (𝓡 d) 𝓘(ℝ, E) M.momentMap hol (e x)).toLinearMap :=
    sub_eq_zero.2 h
  obtain ⟨w, hw⟩ := hdd (e x) hmem
  let D := dd (e x)
  have hD : D.V ∈ nhds (D.proj (e x).1) :=
    D.isOpen_V.mem_nhds (D.param_proj _ ⟨(e x).2, D.mem_U⟩).1
  have hs : ContMDiffAt 𝓘(ℝ, K) 𝓘(ℝ, K) ∞ D.chart.symm (D.proj (e x).1) :=
    Manifold.contMDiffAt_slice_of_comp_val dd (D.contMDiffOn_val_chart_symm.contMDiffAt hD)
  have hx : f (D.chart.symm (D.proj (e x).1)) = x :=
    (congrArg f (D.chart.left_inv D.mem_U)).trans (congrFun hfe x)
  have h1 := mfderiv_comp_apply_of_eq (g := fun x : N.carrier => (q x, N.momentMap x))
    (f := fun y => f (D.chart.symm y)) _ ((hqd x).prodMk (hΨd x))
      ((hf.contMDiffAt.comp _ hs).mdifferentiableAt (by simp)) hx w
  have h2 : (fun x : N.carrier => (q x, N.momentMap x)) ∘ (fun y => f (D.chart.symm y)) =ᶠ[
      nhds (D.proj (e x).1)] D.param := by
    filter_upwards [hD] with y hy
    exact (hef _).trans (D.val_chart_symm hy)
  have h3 := (hpair x _).symm.trans (h1.symm.trans ((DFunLike.congr_fun h2.mfderiv_eq w).trans hw))
  refine ⟨_, ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩, fun u hu => ?_⟩
  have h4 (u) := (mfderiv_comp_apply x (hvd (e x)) (hed x) u).symm.trans (hpair x u)
  have h5 (u : TangentSpace 𝓘(ℝ, N.Model) x) :
      mfderiv 𝓘(ℝ, K) 𝓘(ℝ, N.Model) f (e x) (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, K) e x u) = u := by
    have h := mfderiv_comp_apply x (hfd (e x)) (hed x) u
    rw [hfe, mfderiv_id] at h
    exact h.symm
  have h6 := Manifold.injective_mfderiv_slice_val dd (e x)
    ((h4 u).trans ((Prod.ext hu.1 hu.2).trans (h3.symm.trans (h4 _).symm)))
  exact (h5 u).symm.trans ((congrArg _ h6).trans (h5 _))

end FurtherNotions.LoopGroup

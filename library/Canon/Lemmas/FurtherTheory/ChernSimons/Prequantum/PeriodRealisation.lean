/-
Every cocycle on the loops at base points is the period of a closed variation.
-/
import Canon.Lemmas.Covering.SimplyConnectedSubset
import Canon.Lemmas.Covering.TransportOfLoops
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.PeriodExact
import Canon.Lemmas.Gauge.ExactClosed
import Canon.Lemmas.Gauge.FlatDeformation.Connection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Realisation of periods

Functions on the sets of a cover by horizontal sections, related on the overlaps by the adjoint
of the transition elements up to locally constant vectors, are primitives of exactly one variation,
and a variation with such primitives is closed at a flat connection.  With one base point in each
component a cocycle on the loops there extends to all paths, and a partition of unity makes its
potentials smooth without changing the values on the loops.

## Main results

* `ChernSimons.SurfaceBundle.exists_variation_of_primitives`: the variation of given primitives.
* `ChernSimons.SurfaceBundle.mem_flatTangentSpace_of_primitives`: it is closed.
* `ChernSimons.SurfaceBundle.exists_variation_periods`: every cocycle is the period of a closed
  variation.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G} {A : P.Connection}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Functions on the sets of a cover by horizontal sections, with transition by the adjoint up to
locally constant vectors, are primitives of one variation. -/
theorem exists_variation_of_primitives {ι : Type} {U : ι → Set P.surface.carrier}
    {s : ι → P.surface.carrier → P.bundle.E} {f : ι → P.surface.carrier → E}
    (hs : ∀ i, P.IsHorizontalSection A (U i) (s i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hf : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, E) ∞ (f i) (U i))
    (hff : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ c : G, (∀ᶠ y in 𝓝 x, s j y = op c • s i y) →
      ∀ᶠ y in 𝓝 x, f j y - adE I c⁻¹ (f i y) = f j x - adE I c⁻¹ (f i x)) :
    ∃ a : P.Variation, ∀ i, P.IsPrimitiveAlong a (U i) (s i) (f i) := by
  choose idx hidx using hcov
  choose k hks hk hkg using fun i =>
    P.isSmooth.exists_localCoordinate (hs i).1 (hs i).2.1 (hs i).2.2.1
  have hπ : ContMDiff P.IQ (𝓡 2) ∞ P.bundle.proj := P.isSmooth.contMDiff_proj
  have hpre : ∀ i, IsOpen (P.bundle.proj ⁻¹' U i) := fun i =>
    (hs i).1.preimage P.bundle.continuous_proj
  let F : ι → P.bundle.E → E := fun i p => f i (P.bundle.proj p)
  have hF : ∀ i, ContMDiffOn P.IQ 𝓘(ℝ, E) ∞ (F i) (P.bundle.proj ⁻¹' U i) := fun i =>
    (hf i).comp hπ.contMDiffOn fun _ hp => hp
  have hFd : ∀ i p, P.bundle.proj p ∈ U i → MDifferentiableAt P.IQ 𝓘(ℝ, E) (F i) p :=
    fun i p hp => ((hF i).contMDiffAt ((hpre i).mem_nhds hp)).mdifferentiableAt (by simp)
  let α : ι → ∀ p : P.bundle.E, P.EQ →L[ℝ] E := fun i p =>
    (adE I (k i p)⁻¹).comp (mfderiv P.IQ 𝓘(ℝ, E) (F i) p : P.EQ →L[ℝ] E)
  -- the value does not depend on the member of the cover
  have hind : ∀ i j p, P.bundle.proj p ∈ U i → P.bundle.proj p ∈ U j → α i p = α j p := by
    intro i j p hi hj
    set x := P.bundle.proj p with hx
    have hc : ∀ y ∈ U i ∩ U j, op (k i (s j y)) • s i y = s j y := fun y hy => by
      have h := hk i (s j y) (by rw [(hs j).2.2.1 y hy.2]; exact hy.1)
      rwa [(hs j).2.2.1 y hy.2] at h
    set c := k i (s j x)
    have hcs : ∀ᶠ y in 𝓝 x, s j y = op c • s i y := by
      filter_upwards [(hs i).eventually_eq (hs j) hc ⟨hi, hj⟩,
        ((hs i).1.inter (hs j).1).mem_nhds ⟨hi, hj⟩] with y hy hyU
      rw [← hc y hyU, hy]
    have hkc : k i p = c * k j p := by
      refine P.bundle.smul_left_injective (s i x) ?_
      show op (k i p) • s i x = op (c * k j p) • s i x
      rw [op_mul, mul_smul, ← hcs.self_of_nhds, hk i p hi, hk j p hj]
    let L : E →L[ℝ] E := adE I c⁻¹
    have hev : F j =ᶠ[𝓝 p] fun p' => L (F i p') + (f j x - L (f i x)) := by
      filter_upwards [(P.bundle.continuous_proj.tendsto p).eventually
        (hff i j x ⟨hi, hj⟩ c hcs)] with p' hp'
      show f j (P.bundle.proj p') = adE I c⁻¹ (f i (P.bundle.proj p')) + _
      rw [← hp', add_sub_cancel]
    have hd : (mfderiv P.IQ 𝓘(ℝ, E) (F j) p : P.EQ →L[ℝ] E) =
        L.comp (mfderiv P.IQ 𝓘(ℝ, E) (F i) p : P.EQ →L[ℝ] E) := by
      have h1 : HasMFDerivAt P.IQ 𝓘(ℝ, E) (fun p' => L (F i p')) p
          (L.comp (mfderiv P.IQ 𝓘(ℝ, E) (F i) p : P.EQ →L[ℝ] E)) :=
        L.hasFDerivAt.hasMFDerivAt.comp p (hFd i p hi).hasMFDerivAt
      rw [hev.mfderiv_eq]
      exact ((h1.add (hasMFDerivAt_const (f j x - L (f i x)) p)).mfderiv).trans (add_zero _)
    refine ContinuousLinearMap.ext fun w => ?_
    show adE I (k i p)⁻¹ _ = adE I (k j p)⁻¹ _
    rw [hd, hkc]
    exact adjoint_inv_mul_apply c (k j p) _
  let η : ∀ p : P.bundle.E, TangentSpace P.IQ p →L[ℝ] GroupLieAlgebra I G := fun p =>
    α (idx (P.bundle.proj p)) p
  have hη : η ∈ (P.bundle.connections I P.IQ P.isSmooth).direction := by
    refine mem_direction_of_contMDiff A (fun v₀ => ?_) (fun g p u => ?_) fun p ζ => ?_
    · set i := idx (P.bundle.proj v₀.1)
      have hO : IsOpen (TotalSpace.proj ⁻¹' (P.bundle.proj ⁻¹' U i) :
          Set (TangentBundle P.IQ P.bundle.E)) :=
        (hpre i).preimage (FiberBundle.continuous_proj P.EQ (TangentSpace P.IQ))
      have ht := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn
        ((hF i).contMDiffOn_tangentMapWithin (m := ∞) (by simp) (hpre i).uniqueMDiffOn)
      have hsm : ContMDiffOn P.IQ.tangent 𝓘(ℝ, E) ∞
          (fun v : TangentBundle P.IQ P.bundle.E => α i v.1 v.2)
          (TotalSpace.proj ⁻¹' (P.bundle.proj ⁻¹' U i)) := by
        refine ((LieGroup.contMDiff_adjoint_apply I).comp_contMDiffOn
          (((hks i).comp (contMDiff_proj (TangentSpace P.IQ)).contMDiffOn fun _ hv => hv).inv.prodMk
            ht)).congr fun v hv => ?_
        show adE I (k i v.1)⁻¹ (mfderiv P.IQ 𝓘(ℝ, E) (F i) v.1 v.2) =
          adE I (k i v.1)⁻¹
            (mfderivWithin P.IQ 𝓘(ℝ, E) (F i) (P.bundle.proj ⁻¹' U i) v.1 v.2)
        rw [mfderivWithin_of_isOpen (hpre i) hv]
      refine ((hsm.congr fun v hv => ?_).contMDiffAt (hO.mem_nhds (hidx _)))
      exact congrArg (fun T : P.EQ →L[ℝ] E => T v.2) (hind _ i v.1 (hidx _) hv)
    · have hR : MDifferentiableAt P.IQ P.IQ (fun r : P.bundle.E => op g • r) p :=
        (P.isSmooth.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
          (by simp)
      set i := idx (P.bundle.proj p)
      have hi : P.bundle.proj (op g • p) ∈ U i := by rw [P.bundle.proj_smul]; exact hidx _
      show α (idx (P.bundle.proj (op g • p))) (op g • p) _ = adE I g⁻¹ (α i p u)
      rw [hind _ i _ (hidx _) hi]
      show adE I (k i (op g • p))⁻¹ _ = adE I g⁻¹ (adE I (k i p)⁻¹ _)
      rw [hkg i g p (hidx _), adjoint_inv_mul_apply]
      refine congrArg (fun e : E => adE I g⁻¹ (adE I (k i p)⁻¹ e)) ?_
      have e := mfderiv_comp_apply p (g := F i) (hFd i _ hi) hR u
      rw [show F i ∘ (fun r : P.bundle.E => op g • r) = F i from
        funext fun r => congrArg (f i) (P.bundle.proj_smul _ r)] at e
      exact e.symm
    · set i := idx (P.bundle.proj p)
      have e := mfderiv_comp_apply_of_eq (g := F i) (f := fun g : G => op g • p) 1
        (hFd i p (hidx _))
        ((P.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp)) (by simp) ζ
      rw [show F i ∘ (fun g : G => op g • p) = fun _ => F i p from
        funext fun g => congrArg (f i) (P.bundle.proj_smul _ p), mfderiv_const] at e
      exact (congrArg (adE I (k i p)⁻¹) e.symm).trans (map_zero _)
  refine ⟨⟨η, hη⟩, fun i => ⟨hf i, fun y hy v => ?_⟩⟩
  have hsy : P.bundle.proj (s i y) = y := (hs i).2.2.1 y hy
  have hk1 : k i (s i y) = 1 := by
    refine P.bundle.smul_left_injective (s i y) ?_
    show op (k i (s i y)) • s i y = op (1 : G) • s i y
    rw [op_one, one_smul]
    have h := hk i (s i y) (by rw [hsy]; exact hy)
    rwa [hsy] at h
  show _ = α (idx (P.bundle.proj (s i y))) (s i y) _
  rw [hind _ i _ (hidx _) (by rw [hsy]; exact hy)]
  show _ = adE I (k i (s i y))⁻¹ _
  rw [hk1, inv_one, adjoint_one_apply]
  have e := mfderiv_comp_apply y (g := F i) (hFd i (s i y) (by rw [hsy]; exact hy))
    (((hs i).2.1.contMDiffAt ((hs i).1.mem_nhds hy)).mdifferentiableAt (by simp)) v
  rw [(eventuallyEq_of_mem ((hs i).1.mem_nhds hy) fun y' hy' =>
    congrArg (f i) ((hs i).2.2.1 y' hy') : F i ∘ s i =ᶠ[𝓝 y] f i).mfderiv_eq] at e
  exact e

omit [IsTopologicalGroup G] in
/-- A variation with primitives along horizontal sections near every point is closed at a flat
connection. -/
theorem mem_flatTangentSpace_of_primitives {a : P.Variation}
    (hA : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    (hloc : ∀ x, ∃ U s f, x ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a U s f) :
    a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 := by
  refine ⟨a.2, fun p v w => ?_⟩
  obtain ⟨U, s, f, hpU, hs, hf⟩ := hloc (P.bundle.proj p)
  obtain ⟨k, hks, hk, hkg⟩ := P.isSmooth.exists_localCoordinate hs.1 hs.2.1 hs.2.2.1
  let ξ : P.bundle.E → GroupLieAlgebra I G := fun p => adE I (k p)⁻¹ (f (P.bundle.proj p))
  have hξ : ContMDiffOn P.IQ 𝓘(ℝ, E) ∞ (fun p => @id E (ξ p)) (P.bundle.proj ⁻¹' U) :=
    (LieGroup.contMDiff_adjoint_apply I).comp_contMDiffOn (hks.inv.prodMk
      (hf.1.comp P.isSmooth.contMDiff_proj.contMDiffOn fun _ hp => hp))
  have hξs : ∀ y ∈ U, f y = @id E (ξ (s y)) := fun y hy => by
    have hsy := hs.2.2.1 y hy
    have hk1 : k (s y) = 1 := by
      refine P.bundle.smul_left_injective (s y) ?_
      show op (k (s y)) • s y = op (1 : G) • s y
      rw [op_one, one_smul]
      have h := hk (s y) (by rw [hsy]; exact hy)
      rwa [hsy] at h
    show f y = adE I (k (s y))⁻¹ (f (P.bundle.proj (s y)))
    rw [hk1, inv_one, adjoint_one_apply, hsy]
  have heq : ∀ (g : G) p, P.bundle.proj p ∈ U →
      ξ (op g • p) = LieGroup.adjoint I G g⁻¹ (ξ p) := fun g p hp => by
    show adE I (k (op g • p))⁻¹ (f (P.bundle.proj (op g • p))) = adE I g⁻¹ _
    rw [hkg g p hp, P.bundle.proj_smul, adjoint_inv_mul_apply]
  have hprim : P.IsPrimitiveAlong a U s fun y => @id E (ξ (s y)) :=
    ⟨hf.1.congr fun y hy => (hξs y hy).symm, fun y hy u =>
      (congrArg (fun T : _ →L[ℝ] E => T u) (EventuallyEq.mfderiv_eq
        (f := f) (f₁ := fun y' => @id E (ξ (s y')))
        (eventuallyEq_of_mem (hs.1.mem_nhds hy) fun y' hy' => (hξs y' hy').symm))).trans
          (hf.2 y hy u)⟩
  exact PrincipalBundle.covariantExtDerivOneForm_eq_zero_of_exact
    (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections A.2 p)
    (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_direction a.2 p)
    (fun u u' => hA.2 p u u') (hs.1.preimage P.bundle.continuous_proj) hpU hξ
    (fun p' hp' u => hs.apply_eq_exact hξ heq hprim hp' u) v w

omit [IsTopologicalGroup G] in
/-- **Every cocycle is a period.** With one base point in each component, a cocycle on the loops
at the base points for the adjoint of the transport of a flat connection is the period of a
closed variation. -/
theorem exists_variation_periods (hA : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    {q : P.surface.carrier → P.bundle.E} (hq : ∀ y, P.bundle.proj (q y) = y)
    (hsec : ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A U s)
    {τ : PathTransport P.surface.carrier G} (hτ : P.IsFlatTransport A q τ)
    {C : Type} {x : C → P.surface.carrier} (hx : ∀ y, ∃! c, Joined (x c) y)
    (u : ∀ c, Path (x c) (x c) → E)
    (hu : ∀ c (p p' : Path (x c) (x c)), p.Homotopic p' → u c p = u c p')
    (huT : ∀ c (p p' : Path (x c) (x c)),
      u c (p.trans p') = u c p + adE I (τ.toFun p) (u c p')) :
    ∃ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 ∧
      (∀ y, ∃ U s f, y ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a U s f) ∧
      ∀ z, P.IsPeriods A a q τ z → ∀ c (p : Path (x c) (x c)), z p = u c p := by
  classical
  -- the cocycle extends to all paths
  let S := Multiplicative E ⋊[adjointAut I G] G
  let lift : Bool → ∀ c, Path (x c) (x c) → S := fun v c p =>
    ⟨Multiplicative.ofAdd (if v then u c p else 0), τ.toFun p⟩
  have hlift : ∀ v c (p p' : Path (x c) (x c)), p.Homotopic p' → lift v c p = lift v c p' :=
    fun v c p p' h => by simp only [lift, hu c p p' h, τ.map_homotopic h]
  have hliftT : ∀ v c (p p' : Path (x c) (x c)),
      lift v c (p.trans p') = lift v c p * lift v c p' := fun v c p p' => by
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) (τ.map_trans p p')
    cases v
    · show (0 : E) = 0 + adE I (τ.toFun p) 0
      rw [map_zero, add_zero]
    · exact huT c p p'
  let val : Bool → ∀ c, (FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ → S := fun v c g =>
    Quotient.lift (lift v c) (hlift v c) (FundamentalGroup.toPath g.unop)
  have hval : ∀ v c g g', val v c (g * g') = val v c g * val v c g' := fun v c g g' => by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g.unop)
    obtain ⟨p', hp'⟩ := Quotient.exists_rep (FundamentalGroup.toPath g'.unop)
    have h : FundamentalGroup.toPath (g * g').unop = ⟦p.trans p'⟧ := by
      rw [unop_mul, FundamentalGroup.mul_def]
      show (FundamentalGroup.toPath g.unop).trans (FundamentalGroup.toPath g'.unop) = _
      rw [← hp, ← hp']
      rfl
    simp only [val, h, ← hp, ← hp']
    exact hliftT v c p p'
  let ρ : Bool → ∀ c, (FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ →* S := fun v c =>
    MonoidHom.mk' (val v c) (hval v c)
  obtain ⟨θ, hθ₀, hθloop, hθform⟩ := PathTransport.exists_family_of_loops
    (τ.map (SemidirectProduct.inr : G →* S)) hx ρ false (fun c p => rfl)
  have hθr : ∀ {a b} (p : Path a b), ((θ true).toFun p).right = τ.toFun p := fun {a b} p => by
    obtain ⟨c, g, l, r, hlr⟩ := hθform a b p
    have h0 : ((θ false).toFun p).right = τ.toFun p := by rw [hθ₀]; rfl
    rw [← h0, hlr true, hlr false]
    simp only [SemidirectProduct.mul_right]
    refine congrArg (fun m => l.right * m * r.right) ?_
    obtain ⟨e, he⟩ := Quotient.exists_rep (FundamentalGroup.toPath g.unop)
    show (val true c g).right = (val false c g).right
    simp only [val, ← he]
    rfl
  let ζ : ∀ ⦃a b : P.surface.carrier⦄, Path a b → E := fun a b p =>
    ((θ true).toFun p).left.toAdd
  have hζh : ∀ ⦃a b : P.surface.carrier⦄ ⦃p p' : Path a b⦄, p.Homotopic p' → ζ p = ζ p' :=
    fun a b p p' h => by simp only [ζ, (θ true).map_homotopic h]
  have hζT : ∀ {a b d} (p : Path a b) (p' : Path b d),
      ζ (p.trans p') = ζ p + adE I (τ.toFun p) (ζ p') := fun {a b d} p p' => by
    simp only [ζ, (θ true).map_trans]
    rw [← hθr p]
    rfl
  have hζloop : ∀ c (p : Path (x c) (x c)), ζ p = u c p := fun c p => by
    show ((θ true).toFun p).left.toAdd = _
    rw [hθloop true c p]
    rfl
  -- the cover
  choose Us s hyU hs using hsec
  choose g hg using fun i => exists_coord hq (hs i).2.2.1
  have : LocallyPathConnectedSpace P.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hone : ∀ {c c'}, Joined (x c) (x c') → c = c' := fun {c c'} h =>
    (hx (x c')).unique h (Joined.refl _)
  have hclosed : ∀ y, ∃ N, IsOpen N ∧ y ∈ N ∧ ∀ c, x c ∈ N → x c = y := fun y => by
    obtain ⟨c₀, hc₀, -⟩ := hx y
    by_cases hy : x c₀ = y
    · refine ⟨pathComponent y, IsOpen.pathComponent y, mem_pathComponent_self y, fun c hc => ?_⟩
      rw [hone (c := c) (c' := c₀) (Joined.trans (Joined.symm hc) hc₀.symm), hy]
    · refine ⟨pathComponent y \ {x c₀}, (IsOpen.pathComponent y).sdiff isClosed_singleton,
        ⟨mem_pathComponent_self y, fun h => hy h.symm⟩, fun c hc => absurd ?_ hc.2⟩
      rw [hone (c := c) (c' := c₀) (Joined.trans (Joined.symm hc.1) hc₀.symm)]
      exact mem_singleton _
  choose N hNo hyN hNx using hclosed
  choose W hWo hyW hWU hWsc using fun i => ChartedSpace.exists_simplyConnectedSpace_subset
    (EuclideanSpace ℝ (Fin 2)) ((hs i).1.inter (hNo i)) ⟨hyU i, hyN i⟩
  have hj : ∀ i, ∀ y ∈ W i, JoinedIn (W i) i y := fun i y hy =>
    have := hWsc i
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn i (hyW i) y hy
  -- the potentials of the extended cocycle, zero at the centres
  have hpot : ∀ i, ∃ h : P.surface.carrier → E, h i = 0 ∧ ∀ ⦃b c⦄ (δ : Path b c),
      (∀ t, δ t ∈ W i) → ζ δ = adE I (g i b) (h c - h b) := fun i => by
    have := hWsc i
    obtain ⟨κ, hκ⟩ := (θ true).exists_isPotentialOn (W i)
    let κ' : P.surface.carrier → S := fun y =>
      (SemidirectProduct.inr (g i i)⁻¹ : S) * ((κ i)⁻¹ * κ y)
    have hκ' : (θ true).IsPotentialOn (W i) κ' := (hκ.const_mul _).const_mul _
    have hright : ∀ y ∈ W i, (κ' y).right = (g i y)⁻¹ := fun y hy => by
      have hp := hκ (hj i y hy).somePath (hj i y hy).somePath_mem
      have hτp := hτ (hs i) (g i) (hg i) (hj i y hy).somePath
        fun t => (hWU i ((hj i y hy).somePath_mem t)).1
      show (g i i)⁻¹ * ((κ i)⁻¹ * κ y).right = _
      rw [← hp, hθr, hτp]
      group
    refine ⟨fun y => (κ' y).left.toAdd, ?_, fun b c δ hδ => ?_⟩
    · show (κ' i).left.toAdd = 0
      simp only [κ', inv_mul_cancel, mul_one]
      rfl
    · have hb : b ∈ W i := by simpa using hδ 0
      have hc : c ∈ W i := by simpa using hδ 1
      have e : ∀ y ∈ W i, κ' y = (⟨Multiplicative.ofAdd (κ' y).left.toAdd, (g i y)⁻¹⟩ : S) :=
        fun y hy => SemidirectProduct.ext rfl (hright y hy)
      show ((θ true).toFun δ).left.toAdd = _
      rw [hκ' δ hδ, e b hb, e c hc, potential_mul]
      rfl
  choose h hh0 hh using hpot
  have hconst : ∀ i j, ∀ y ∈ W i ∩ W j, ∀ᶠ y' in 𝓝 y,
      (g i y')⁻¹ * g j y' = (g i y)⁻¹ * g j y ∧
      h i y' - adE I ((g i y')⁻¹ * g j y') (h j y') =
        h i y - adE I ((g i y)⁻¹ * g j y) (h j y) := by
    intro i j y hy
    obtain ⟨M, hMo, hyM, hMW, hMsc⟩ := ChartedSpace.exists_simplyConnectedSpace_subset
      (EuclideanSpace ℝ (Fin 2)) ((hWo i).inter (hWo j)) hy
    filter_upwards [(hs i).eventually_coord (hs j) (hg i) (hg j)
      ⟨(hWU i hy.1).1, (hWU j hy.2).1⟩, hMo.mem_nhds hyM] with y' hc hy'
    refine ⟨hc, ?_⟩
    have hp := (isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn y hyM y' hy'
      (F := M)
    have e := (hh i hp.somePath fun t => (hMW (hp.somePath_mem t)).1).symm.trans
      (hh j hp.somePath fun t => (hMW (hp.somePath_mem t)).2)
    have e' := congrArg (adE I (g i y)⁻¹) e
    simp only [← adjoint_mul_apply, inv_mul_cancel, adjoint_one_apply, map_sub] at e'
    rw [hc]
    linear_combination (norm := abel) e'
  -- smoothing
  obtain ⟨ρ', hρ'⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 2)
    (s := (univ : Set P.surface.carrier)) isClosed_univ W hWo
    fun y _ => mem_iUnion.2 ⟨y, hyW y⟩
  let σ : P.surface.carrier → E := fun y => -∑ᶠ j, ρ' j y • adE I (g j y) (h j y)
  let f : P.surface.carrier → P.surface.carrier → E := fun i y =>
    h i y + adE I (g i y)⁻¹ (σ y)
  have hσx : ∀ c, σ (x c) = 0 := fun c => by
    show -∑ᶠ j, ρ' j (x c) • adE I (g j (x c)) (h j (x c)) = 0
    rw [finsum_eq_zero_of_forall_eq_zero fun j => ?_, neg_zero]
    by_cases hj' : ρ' j (x c) = 0
    · rw [hj', zero_smul]
    · have hxj : x c ∈ W j := hρ' j (subset_tsupport _ hj')
      rw [hNx j c (hWU j hxj).2, hh0 j, map_zero, smul_zero]
  have hfsum : ∀ i y, f i y =
      ∑ᶠ j, ρ' j y • (h i y - adE I ((g i y)⁻¹ * g j y) (h j y)) := fun i y => by
    have h1 : ∑ᶠ j, ρ' j y = 1 := ρ'.sum_eq_one (mem_univ y)
    have hfin : ∀ v : P.surface.carrier → E,
        (Function.support fun j => ρ' j y • v j).Finite := fun v =>
      (ρ'.locallyFinite.point_finite y).subset fun j hj' hj0 => hj' (by
        show ρ' j y • v j = 0
        rw [hj0, zero_smul])
    simp only [smul_sub]
    rw [finsum_sub_distrib (hfin _) (hfin _), ← finsum_smul, h1, one_smul, sub_eq_add_neg]
    show h i y + adE I (g i y)⁻¹ (-∑ᶠ j, _) = _
    rw [map_neg, map_finsum (adE I (g i y)⁻¹ : E →L[ℝ] E) (hfin _)]
    refine congrArg (fun e => h i y + -e) (finsum_congr fun j => ?_)
    show adE I (g i y)⁻¹ (ρ' j y • _) = _
    rw [map_smul, adjoint_mul_apply]
  have hfs : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, E) ∞ (f i) (W i) := fun i y hy => by
    refine ((ρ'.contMDiffAt_finsum
      (g := fun j y => h i y - adE I ((g i y)⁻¹ * g j y) (h j y)) fun j hj' => ?_)
      |>.congr_of_eventuallyEq (Eventually.of_forall (hfsum i))).contMDiffWithinAt
    exact (contMDiffAt_const (c := h i y - adE I ((g i y)⁻¹ * g j y) (h j y))).congr_of_eventuallyEq
      ((hconst i j y ⟨hy, hρ' j hj'⟩).mono fun y' hy' => hy'.2)
  have hsW : ∀ i, P.IsHorizontalSection A (W i) (s i) := fun i =>
    (hs i).mono (fun y hy => (hWU i hy).1) (hWo i)
  have hgW : ∀ i, ∀ y ∈ W i, op (g i y) • q y = s i y := fun i y hy => hg i y (hWU i hy).1
  obtain ⟨a, ha⟩ := exists_variation_of_primitives (f := f) hsW (fun y => ⟨y, hyW y⟩) hfs
    fun i j y hy d hd => by
      have hy' : ∀ᶠ y' in 𝓝 y, (g i y')⁻¹ * g j y' = d := by
        filter_upwards [hd, ((hWo i).inter (hWo j)).mem_nhds hy] with y' hy' hyW'
        rw [← hgW i y' hyW'.1, ← hgW j y' hyW'.2, smul_smul, ← op_mul] at hy'
        rw [P.bundle.smul_left_injective (q y') hy', inv_mul_cancel_left]
      have hd0 : (g i y)⁻¹ * g j y = d := hy'.self_of_nhds
      have hgj : ∀ y', (g i y')⁻¹ * g j y' = d →
          f j y' - adE I d⁻¹ (f i y') =
            -adE I d⁻¹ (h i y' - adE I d (h j y')) := fun y' hd' => by
        show h j y' + adE I (g j y')⁻¹ (σ y') -
          adE I d⁻¹ (h i y' + adE I (g i y')⁻¹ (σ y')) = _
        rw [map_add, map_sub, ← adjoint_mul_apply d⁻¹ d, inv_mul_cancel, adjoint_one_apply,
          ← adjoint_mul_apply d⁻¹, show d⁻¹ * (g i y')⁻¹ = (g j y')⁻¹ by rw [← hd']; group]
        abel
      filter_upwards [hy', hconst i j y hy] with y' h1 h2
      rw [hgj y' h1, hgj y hd0]
      have h3 := h2.2
      rw [h1, hd0] at h3
      rw [h3]
  have hloc : ∀ y, ∃ U s f, y ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a U s f :=
    fun y => ⟨W y, s y, f y, hyW y, hsW y, ha y⟩
  refine ⟨a, mem_flatTangentSpace_of_primitives hA hloc, hloc, fun z hz c p => ?_⟩
  have hzw : z p = ζ p + adE I (τ.toFun p) (σ (x c)) - σ (x c) :=
    hz.eq_of_forall_nhds (w := fun b d p => ζ p + adE I (τ.toFun p) (σ d) - σ b)
      (fun b d p p' hp => by simp only [hζh hp, τ.map_homotopic hp])
      (fun b d e p p' => by
        simp only [hζT, τ.map_trans, adjoint_mul_apply, map_sub, map_add]
        abel)
      (fun y => ⟨W y, (hWo y).mem_nhds (hyW y), fun b d δ hδ => by
        rw [hz.eq_sub (hsW y) (ha y) (g y) (hgW y) δ hδ, hh y δ hδ, hτ (hsW y) (g y) (hgW y) δ hδ,
          inv_inv]
        simp only [f, map_sub, map_add, ← adjoint_mul_apply, mul_inv_cancel, adjoint_one_apply]
        abel⟩) p
  rw [hzw, hζloop, hσx c, map_zero, add_zero, sub_zero]

end ChernSimons.SurfaceBundle

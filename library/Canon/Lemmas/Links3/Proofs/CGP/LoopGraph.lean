import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Lemmas.Checks.Proofs.RibbonInManifold.FramedLinks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereUnknot
import Canon.Published3.RibbonGraph.FramedLink

/-!
# Graphs with one closed strand are framed knots

The proofs on coloured triples form the ribbon graph with one closed strand, given by a band, and no
coupon.  An official ribbon graph is its picture exactly when it is a framed link
(`Published3.RibbonGraph.IsFramedLink`) of the same colour that runs along the core of the band, in
its direction, and is framed by a normal field of the band.

## Main definition

* `Published3.Links.IsCoreOf`: a framed link runs along a band and is framed by its normals.

## Main results

* `Published3.Links.exists_isFramedLink`: ribbon graphs without coupons are framed links.
* `Published3.Links.isPictureOf_loopGraph_iff`: graphs with one closed strand are framed knots.
-/

open CategoryTheory MonoidalCategory Set Function Canon Canon.RibbonGraphExamples
open RibbonGraphB (InManifold)
open RibbonSkein.OtherBridge (IsPictureOf exists_isPictureOf exists_isUprightIn frame3)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Published3.Links

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **Every ribbon graph without coupons is a framed link**, whose components are coloured. -/
theorem exists_isFramedLink [T2Space M] {T : InManifold C o} (hT : T.coupons = ∅) :
    ∃ K c, RibbonGraph.IsFramedLink T K c := by
  obtain ⟨n, b, col, hb, hs⟩ := Checks.RibbonInManifold.exists_isFramedLink hT
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd : ∀ i v, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (b i) v (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) v) :=
    fun i v => ((hb.contMDiff i).mdifferentiable (by simp) v).hasMFDerivAt
  have hL : ∀ i t, (mfderiv 𝓘(ℝ) I (fun t : ℝ => b i ((2 * Real.pi)⁻¹ * t, 0)) t (1 : ℝ) : E) =
      (2 * Real.pi)⁻¹ • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) ((2 * Real.pi)⁻¹ * t, 0) (1, 0) : E) :=
    fun i t => by
    have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi)⁻¹ * t, (0 : ℝ))) ((2 * Real.pi)⁻¹ • (1, 0))
        t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)⁻¹).prodMk (hasDerivAt_const t (0 : ℝ))
    have h2 := (HasMFDerivAt.comp (g := b i) t (hd i _) h1.hasFDerivAt.hasMFDerivAt).mfderiv
    have h3 : ∀ A : ℝ × ℝ →L[ℝ] E, A ((1 : ℝ) • (2 * Real.pi)⁻¹ • (1, 0)) =
        (2 * Real.pi)⁻¹ • A (1, 0) := fun A => by rw [one_smul, map_smul]
    exact (DFunLike.congr_fun h2 (1 : ℝ)).trans (h3 _)
  let L : Knot.Link I M n :=
    { toFun := fun i t => b i ((2 * Real.pi)⁻¹ * t, 0)
      contMDiff' := fun i => (hb.contMDiff i).comp
        (ContDiff.contMDiff ((contDiff_const.mul contDiff_id).prodMk contDiff_const))
      periodic' := fun i t => by
        show b i ((2 * Real.pi)⁻¹ * (t + 2 * Real.pi), 0) = _
        rw [mul_add, inv_mul_cancel₀ hπ.ne', hb.periodic]
      mfderiv_ne_zero' := fun i t h => by
        have h1 := (hL i t).symm.trans (DFunLike.congr_fun h (1 : ℝ))
        have h2 := (smul_eq_zero.1 h1).resolve_left (inv_pos.2 hπ).ne'
        exact one_ne_zero (congrArg Prod.fst
          (hb.injective_mfderiv i _ (h2.trans (map_zero _).symm)))
      injective' := fun i j s t h => by
        obtain ⟨hij, k, hk⟩ := hb.core _ _ _ _ h
        refine ⟨hij, -k, ?_⟩
        field_simp at hk
        push_cast
        linarith }
  let ν : Fin n → ℝ → TangentBundle I M := fun i t =>
    tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨((2 * Real.pi)⁻¹ * t, 0), (0, 1)⟩
  have hper : ∀ i s, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(s + 1, 0), (0, 1)⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(s, 0), (0, 1)⟩ := fun i s => by
    have h := HasMFDerivAt.comp (g := b i) (f := fun v : ℝ × ℝ => (v.1 + 1, v.2)) (s, 0)
      (hd i (s + 1, 0)) (((hasFDerivAt_fst.add_const (1 : ℝ)).prodMk hasFDerivAt_snd).hasMFDerivAt)
    rw [show b i ∘ (fun v : ℝ × ℝ => (v.1 + 1, v.2)) = b i from
      funext fun v => hb.periodic i v.1 v.2] at h
    exact Bundle.TotalSpace.ext (hb.periodic i s 0)
      (heq_of_eq (DFunLike.congr_fun h.mfderiv ((0 : ℝ), (1 : ℝ))).symm)
  obtain ⟨K, hK1, hK2⟩ : ∃ K : Lasagna.OrientedFramedLink I M,
      K.tangents = {v | ∃ i s, ∃ a : ℝ, 0 < a ∧
        v = ⟨b i (s, 0), a • mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (1, 0)⟩} ∧
        K.framing = {v | ∃ i s, v =
          ⟨b i (s, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (0, 1)⟩} := by
    refine ⟨⟨_, _, n, L, ν, fun i => ?_, fun i t => ?_, fun i t => rfl, fun i t a h => ?_, ?_, ?_⟩,
      rfl, rfl⟩
    · have h2 : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞
          fun t : ℝ => (((2 * Real.pi)⁻¹ * t, (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) :=
        (ContDiff.contMDiff ((contDiff_const.mul contDiff_id).prodMk contDiff_const)).prodMk
          contMDiff_const
      rw [chartedSpaceSelf_prod] at h2
      exact ((hb.contMDiff i).contMDiff_tangentMap (m := ∞) (by simp)).comp
        (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h2)
    · show tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨((2 * Real.pi)⁻¹ * (t + 2 * Real.pi), 0), (0, 1)⟩ = _
      rw [mul_add, inv_mul_cancel₀ hπ.ne', hper]
    · have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) ((2 * Real.pi)⁻¹ * t, 0) (0, 1) : E) =
          a • (2 * Real.pi)⁻¹ • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) ((2 * Real.pi)⁻¹ * t, 0) (1, 0) : E) :=
        (eq_of_heq (Bundle.TotalSpace.mk.inj h).2).trans (congrArg (a • ·) (hL i t))
      rw [smul_smul] at h1
      have h2 := hb.injective_mfderiv i _ (h1.trans (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i)
        ((2 * Real.pi)⁻¹ * t, 0)) (a * (2 * Real.pi)⁻¹) ((1 : ℝ), (0 : ℝ))).symm)
      have h3 : (1 : ℝ) = a * (2 * Real.pi)⁻¹ * 0 := congrArg Prod.snd h2
      simp at h3
    · ext v
      constructor
      · rintro ⟨i, s, a, ha, rfl⟩
        obtain ⟨t, rfl⟩ : ∃ t, s = (2 * Real.pi)⁻¹ * t := ⟨2 * Real.pi * s, by field_simp⟩
        have h3 : ∀ w : E, a • w = (a * (2 * Real.pi)) • (2 * Real.pi)⁻¹ • w := fun w => by
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ hπ.ne', mul_one]
        exact ⟨i, t, a * (2 * Real.pi), mul_pos ha hπ, Bundle.TotalSpace.ext rfl (heq_of_eq
          ((h3 _).trans (congrArg (fun w : E => (a * (2 * Real.pi)) • w) (hL i t)).symm))⟩
      · rintro ⟨i, t, a, ha, rfl⟩
        refine ⟨i, (2 * Real.pi)⁻¹ * t, a * (2 * Real.pi)⁻¹, by positivity,
          Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
        exact (congrArg (fun w : E => a • w) (hL i t)).trans (smul_smul _ _ _)
    · ext v
      constructor
      · rintro ⟨i, s, rfl⟩
        obtain ⟨t, rfl⟩ : ∃ t, s = (2 * Real.pi)⁻¹ * t := ⟨2 * Real.pi * s, by field_simp⟩
        exact ⟨i, t, rfl⟩
      · rintro ⟨i, t, rfl⟩
        exact ⟨i, _, rfl⟩
  classical
  refine ⟨K, fun x => if h : ∃ i s, b i (s, 0) = x then col h.choose else 𝟙_ C, hT, ?_⟩
  have hcol : ∀ i s, (if h : ∃ i' s', b i' (s', 0) = b i (s, 0) then col h.choose else 𝟙_ C) =
      col i := fun i s => by
    have h : ∃ i' s', b i' (s', 0) = b i (s, 0) := ⟨i, s, rfl⟩
    rw [dif_pos h]
    obtain ⟨s', hs'⟩ := h.choose_spec
    exact congrArg col (hb.core _ _ _ _ hs').1
  rw [hs, hK1, hK2]
  ext ⟨x, v, w, X⟩
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, s, a, ha, β, hβ, c, h⟩
    cases h
    have h3 : ∀ u w : E, β • u + c • w = β • u + (c / a) • a • w := fun u w => by
      rw [smul_smul, div_mul_cancel₀ _ ha.ne']
    exact ⟨⟨i, s, a, ha, rfl⟩, ⟨_, ⟨i, s, rfl⟩, β, hβ, c / a, h3 _ _⟩, (hcol i s).symm⟩
  · rintro ⟨⟨i, s, a, ha, h1⟩, ⟨w', ⟨j, s', h2⟩, β, hβ, c, h3⟩, h4⟩
    obtain ⟨rfl, h5⟩ := Bundle.TotalSpace.mk.inj h1
    obtain rfl := eq_of_heq h5
    obtain ⟨rfl, k, rfl⟩ := hb.core _ _ _ _ (congrArg Bundle.TotalSpace.proj h2)
    have hk : tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(s + k, 0), (0, 1)⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(s, 0), (0, 1)⟩ := by
      have h := Periodic.int_mul (f := fun s : ℝ => tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i)
        ⟨(s, 0), (0, 1)⟩) (hper i) k s
      rwa [mul_one] at h
    obtain rfl := eq_of_heq (Bundle.TotalSpace.mk.inj (h2.trans hk)).2
    have h6 : ∀ u u' : E, β • u + c • a • u' = β • u + (c * a) • u' := fun u u' => by
      rw [smul_smul]
    exact mem_iUnion.2 ⟨i, s, a, ha, β, hβ, c * a, congrArg (Sigma.mk _)
      (Prod.ext rfl (Prod.ext (h3.trans (h6 _ _)) (h4.trans (hcol i s))))⟩

end General

variable {r : ℕ} [r.AtLeastTwo] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The framed link `K` runs along the core of the band `b`, in its direction, and is framed by a
normal field of the band: the direction, the vector of the band and the vector of the field form a
positive frame. -/
def IsCoreOf (o : Manifold.Orientation (𝓡 3) M) (K : Lasagna.OrientedFramedLink (𝓡 3) M)
    (b : ℝ → TangentBundle (𝓡 3) M) : Prop :=
  K.tangents = {v | ∃ t, ∃ a : ℝ, 0 < a ∧
    v = ⟨(b t).proj, a • curveVelocity (𝓡 3) (fun t => (b t).proj) t⟩} ∧
  ∀ t, ∀ ν : TangentSpace (𝓡 3) (b t).proj, (⟨(b t).proj, ν⟩ : TangentBundle (𝓡 3) M) ∈ K.framing →
    IsPositiveFrame (o.toFun (b t).proj)
      (frame3 (curveVelocity (𝓡 3) (fun t => (b t).proj) t) (b t).2 ν)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A positive frame stays positive when its first and its last vector are multiplied by positive
numbers and the last one is changed by a multiple of the first. -/
private theorem isPositiveFrame_shear {x : M}
    {o : _root_.Orientation ℝ (TangentSpace (𝓡 3) x)
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))}
    {v w n : TangentSpace (𝓡 3) x} {r β : ℝ} (a : ℝ) (hr : 0 < r) (hβ : 0 < β)
    (h : IsPositiveFrame o (frame3 v w n)) :
    IsPositiveFrame o (frame3 (r • v) w (β • n + a • r • v)) := by
  obtain ⟨f, hf, rfl, hp⟩ := h
  refine ⟨f, hf, rfl, lt_of_lt_of_eq (mul_pos (mul_pos hr hβ) hp) ?_⟩
  set g := f.domDomCongr (finCongr finrank_euclideanSpace_fin)
  have hsw : ∀ a b c : TangentSpace (𝓡 3) x, g ![a, b, c] = -g ![c, b, a] := fun a b c => by
    rw [← g.map_swap ![c, b, a] (show (0 : Fin 3) ≠ 2 by decide)]
    congr 1
    ext i
    fin_cases i <;> rfl
  show r * β * g ![v, w, n] = g ![r • v, w, β • n + a • r • v]
  rw [hsw (r • v), g.map_vecCons_add, g.map_vecCons_smul, g.map_vecCons_smul,
    g.map_eq_zero_of_eq ![r • v, w, r • v] (i := 0) (j := 2) rfl (by decide), hsw n,
    g.map_vecCons_smul]
  simp
  ring

/-- **Graphs with one closed strand are framed knots.** -/
theorem isPictureOf_loopGraph_iff [T2Space M] {b : ℝ → TangentBundle (𝓡 3) M}
    (hb : IsFramedLinkBand fun _ : Fin 1 => b) (U : UnrolledWeightModule r)
    {T : InManifold (UnrolledWeightModule r) o} :
    IsPictureOf ⟨loopGraph b hb U, rfl⟩ T ↔
      ∃ K, IsCoreOf o K b ∧ RibbonGraph.IsFramedLink T K fun _ => U := by
  set vel : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => curveVelocity (𝓡 3) (fun t => (b t).proj) t
  have hvel : ∀ (e : (loopGraph b hb U).Strand) t, (loopGraph b hb U).velocity e t = vel t := by
    rintro (e | e) t
    · show (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun t => (b t).proj) univ t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) = _
      rw [mfderivWithin_univ]
      rfl
    · exact e.elim0
  have hfr : ∀ (K : Lasagna.OrientedFramedLink (𝓡 3) M), ∀ v ∈ K.tangents,
      ∃ ν : TangentSpace (𝓡 3) v.proj, (⟨v.proj, ν⟩ : TangentBundle (𝓡 3) M) ∈ K.framing :=
    fun K v hv => by
    obtain ⟨m, L, ν, -, -, hν, -, h1, h2⟩ := K.exists_parametrization'
    rw [h1] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    rw [h2, ← hν i t]
    exact ⟨(ν i t).2, i, t, rfl⟩
  constructor
  · intro h
    have hc : T.coupons = ∅ :=
      h.coupons_eq.trans (eq_empty_of_forall_notMem fun w ⟨c, _⟩ => c.elim0)
    obtain ⟨K, c, hK⟩ := exists_isFramedLink hc
    have hmem : ∀ v ∈ K.tangents, ∀ ν : TangentSpace (𝓡 3) v.proj,
        (⟨v.proj, ν⟩ : TangentBundle (𝓡 3) M) ∈ K.framing →
          ∃ t, ∃ a : ℝ, 0 < a ∧ v = ⟨(b t).proj, a • vel t⟩ ∧ c v.proj = U ∧
            IsPositiveFrame (o.toFun v.proj) (frame3 v.2 (b t).2 ν) := fun v hv ν hν => by
      have hz : (⟨v.proj, v.2, ν, c v.proj⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x ×
          UnrolledWeightModule r) ∈ T.strands := by
        rw [hK.2]
        exact ⟨hv, ⟨ν, hν, 1, one_pos, 0, by simp⟩, rfl⟩
      obtain ⟨e | e, t, -, a, ha, h1, h2, h3, h4⟩ := h.exists_strand _ hz
      · exact ⟨t, a, ha, Bundle.TotalSpace.ext h1
          (heq_of_eq (h2.trans (congrArg (a • ·) (hvel _ t)))), h3, h4⟩
      · exact e.elim0
    have hK1 : ∀ t, ∀ a : ℝ, 0 < a → (⟨(b t).proj, a • vel t⟩ : TangentBundle (𝓡 3) M) ∈
        K.tangents := fun t a ha => by
      obtain ⟨n, hn⟩ := h.strand_mem (.inl (0 : Fin 1)) t (mem_univ t) a ha
      rw [hvel, hK.2] at hn
      exact hn.1
    refine ⟨K, ⟨Subset.antisymm (fun v hv => ?_) ?_, fun t ν hν => ?_⟩, hc,
      hK.2.trans (Set.ext fun z => and_congr_right fun hz => and_congr_right fun ⟨ν, hν, _⟩ => ?_)⟩
    · obtain ⟨ν, hν⟩ := hfr K v hv
      obtain ⟨t, a, ha, e, -⟩ := hmem v hv ν hν
      exact ⟨t, a, ha, e⟩
    · rintro _ ⟨t, a, ha, rfl⟩
      exact hK1 t a ha
    · obtain ⟨t', a, ha, e, -, hp⟩ := hmem ⟨(b t).proj, vel t⟩
        (one_smul ℝ (vel t) ▸ hK1 t 1 one_pos) ν hν
      obtain ⟨-, k, rfl⟩ := hb.injective 0 0 t t' (Bundle.TotalSpace.mk.inj e).1
      have hk : b (t + k) = b t := by simpa using (hb.periodic 0).int_mul k t
      exact (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => IsPositiveFrame (o.toFun (b t).proj)
        (frame3 (x := (b t).proj) (vel t) w ν)) (congrArg (fun v : TangentBundle (𝓡 3) M =>
          (v.2 : EuclideanSpace ℝ (Fin 3))) hk)).mp hp
    · obtain ⟨t, a, ha, -, e, -⟩ := hmem _ hz ν hν
      rw [show c z.1 = U from e]
  · rintro ⟨K, ⟨hK1, hK2⟩, hT1, hT2⟩
    have hz : ∀ t, ∀ a : ℝ, 0 < a → ∃ ν : EuclideanSpace ℝ (Fin 3),
        (⟨(b t).proj, a • vel t, ν, U⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x ×
          UnrolledWeightModule r) ∈ T.strands := fun t a ha => by
      obtain ⟨ν, hν⟩ := hfr K ⟨(b t).proj, a • vel t⟩ (hK1 ▸ ⟨t, a, ha, rfl⟩)
      have h : ∀ u w : EuclideanSpace ℝ (Fin 3), u = (1 : ℝ) • u + (0 : ℝ) • w := by simp
      refine ⟨ν, ?_⟩
      rw [hT2, hK1]
      exact ⟨⟨t, a, ha, rfl⟩, ⟨ν, hν, 1, one_pos, 0, h _ _⟩, rfl⟩
    refine ⟨?_, hT1.trans (Eq.symm (eq_empty_of_forall_notMem fun w ⟨c, _⟩ => c.elim0)), ?_, ?_⟩
    · rw [← InManifold.support_eq_carrier, T.support_eq_figure, hT1]
      simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hT2, hK1] at hz
        obtain ⟨⟨t, a, -, e⟩, -⟩ := hz
        exact Or.inl (mem_iUnion.2 ⟨.inl (0 : Fin 1), t, mem_univ t,
          (Bundle.TotalSpace.mk.inj e).1.symm⟩)
      · rintro (hx | hx)
        · obtain ⟨e | e, t, -, rfl⟩ := mem_iUnion.1 hx
          · obtain ⟨ν, hν⟩ := hz t 1 one_pos
            exact ⟨_, hν, rfl⟩
          · exact e.elim0
        · obtain ⟨c, -⟩ := mem_iUnion.1 hx
          exact c.elim0
    · rintro ⟨x, v, n, X⟩ hz
      rw [hT2, hK1] at hz
      obtain ⟨⟨t, a, ha, e⟩, ⟨ν, hν, β, hβ, c, h3⟩, h4⟩ := hz
      obtain ⟨rfl, h5⟩ := Bundle.TotalSpace.mk.inj e
      obtain rfl := eq_of_heq h5
      exact ⟨.inl (0 : Fin 1), t, mem_univ t, a, ha, rfl, (congrArg (a • ·) (hvel _ t)).symm, h4,
        h3 ▸ isPositiveFrame_shear c ha hβ (hK2 t ν hν)⟩
    · rintro (e | e) t - a ha
      · rw [hvel]
        exact hz t a ha
      · exact e.elim0

/-- Every graph with one closed strand in a closed 3-manifold is a framed knot in this way. -/
theorem exists_isPictureOf_loopGraph [T2Space M] [CompactSpace M] {b : ℝ → TangentBundle (𝓡 3) M}
    (hb : IsFramedLinkBand fun _ : Fin 1 => b) (U : UnrolledWeightModule r) :
    ∃ (T : InManifold (UnrolledWeightModule r) o) (K : Lasagna.OrientedFramedLink (𝓡 3) M),
      IsPictureOf ⟨loopGraph b hb U, rfl⟩ T ∧ IsCoreOf o K b ∧
        RibbonGraph.IsFramedLink T K fun _ => U := by
  have : Nonempty M := ⟨(b 0).proj⟩
  obtain ⟨φ, hφ⟩ := exists_isUprightIn o ⟨loopGraph b hb U, rfl⟩
  obtain ⟨T, hT⟩ := exists_isPictureOf hφ
  obtain ⟨K, hK⟩ := (isPictureOf_loopGraph_iff hb U).1 hT
  exact ⟨T, K, hT, hK⟩

end Published3.Links

end

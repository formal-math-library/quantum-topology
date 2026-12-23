/-
The periods of a variation along the horizontal lifts of paths.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.ChernSimons.Variations
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatTransport
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Periods of a variation at a flat connection

For a variation `a` with primitives along horizontal sections near every point, the integrals of
`a` along the horizontal lifts of paths from the chosen points `q` are a cocycle for the adjoint
of the transport.  With the transport they form a path transport in the semidirect product of the
group with its Lie algebra.

## Main definitions and results

* `ChernSimons.SurfaceBundle.IsPeriods`: the periods of a variation.
* `ChernSimons.SurfaceBundle.exists_isPeriods`, `IsPeriods.unique`: existence and uniqueness.
* `ChernSimons.SurfaceBundle.IsPeriods.add`, `IsPeriods.smul`: linearity in the variation.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

variable (I) in
/-- The adjoint action on the vector space underlying the Lie algebra. -/
abbrev adE (g : G) : E →L[ℝ] E := LieGroup.adjoint I G g

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The adjoint of a product. -/
theorem adjoint_mul_apply (g g' : G) (v : E) :
    adE I (g * g') v = adE I g (adE I g' v) :=
  LinearMap.congr_fun (map_mul (LieGroup.adRepresentation I G) g g') v

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The adjoint of the identity. -/
theorem adjoint_one_apply (v : E) : adE I (1 : G) v = v :=
  LinearMap.congr_fun (map_one (LieGroup.adRepresentation I G)) v

variable (I G) in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The adjoint action on the additive group of the Lie algebra. -/
def adjointAut : G →* MulAut (Multiplicative E) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd (adE I g v.toAdd)
      invFun := fun v => Multiplicative.ofAdd (adE I g⁻¹ v.toAdd)
      left_inv := fun v => congrArg Multiplicative.ofAdd <|
        (adjoint_mul_apply g⁻¹ g v.toAdd).symm.trans <| by
          rw [inv_mul_cancel]
          exact adjoint_one_apply v.toAdd
      right_inv := fun v => congrArg Multiplicative.ofAdd <|
        (adjoint_mul_apply g g⁻¹ v.toAdd).symm.trans <| by
          rw [mul_inv_cancel]
          exact adjoint_one_apply v.toAdd
      map_mul' := fun v w => congrArg Multiplicative.ofAdd
        (map_add (adE I g) v.toAdd w.toAdd) }
  map_one' := MulEquiv.ext fun v => congrArg Multiplicative.ofAdd (adjoint_one_apply v.toAdd)
  map_mul' g g' := MulEquiv.ext fun v =>
    congrArg Multiplicative.ofAdd (adjoint_mul_apply g g' v.toAdd)

variable (P)

/-- The function `z` gives the periods of the variation `a`: it depends on a path up to homotopy,
it is a cocycle for the adjoint of the transport `τ`, and where `s = q · g` is horizontal and `f`
is a primitive of `a` along `s`, a path from `b` to `c` has the period `Ad (g b) (f c - f b)`,
the integral of `a` along its horizontal lift from `q b`. -/
structure IsPeriods (A : P.Connection) (a : P.Variation)
    (q : P.surface.carrier → P.bundle.E) (τ : PathTransport P.surface.carrier G)
    (z : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E) : Prop where
  /-- Homotopic paths have the same period. -/
  homotopic : ∀ ⦃x y : P.surface.carrier⦄ ⦃p p' : Path x y⦄, p.Homotopic p' → z p = z p'
  /-- The period of a concatenation. -/
  trans : ∀ ⦃x y w : P.surface.carrier⦄ (p : Path x y) (p' : Path y w),
    z (p.trans p') = z p + adE I (τ.toFun p) (z p')
  /-- The periods inside a chart. -/
  eq_sub : ∀ ⦃U : Set P.surface.carrier⦄ ⦃s : P.surface.carrier → P.bundle.E⦄
    ⦃f : P.surface.carrier → E⦄, P.IsHorizontalSection A U s → P.IsPrimitiveAlong a U s f →
    ∀ g : P.surface.carrier → G, (∀ y ∈ U, op (g y) • q y = s y) →
    ∀ ⦃b c : P.surface.carrier⦄ (p : Path b c), (∀ t, p t ∈ U) →
      z p = adE I (g b) (f c - f b)

variable {P} {A : P.Connection} {a : P.Variation} {U V : Set P.surface.carrier}
  {s s' : P.surface.carrier → P.bundle.E} {q : P.surface.carrier → P.bundle.E}
  {τ : PathTransport P.surface.carrier G}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Primitives along two horizontal sections that differ by `c` differ by `Ad c⁻¹` and a locally
constant vector. -/
theorem IsPrimitiveAlong.eventually_sub {f f' : P.surface.carrier → E}
    (hs : P.IsHorizontalSection A U s) (hs' : P.IsHorizontalSection A V s')
    (hf : P.IsPrimitiveAlong a U s f) (hf' : P.IsPrimitiveAlong a V s' f') {c : G}
    {x : P.surface.carrier} (hx : x ∈ U ∩ V) (hc : ∀ᶠ y in 𝓝 x, s' y = op c • s y) :
    ∀ᶠ y in 𝓝 x, f' y - adE I c⁻¹ (f y) =
      f' x - adE I c⁻¹ (f x) := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hc
  have hN : IsOpen (W ∩ (U ∩ V)) := hWo.inter (hs.1.inter hs'.1)
  let L : E →L[ℝ] E := adE I c⁻¹
  have hfd : ∀ y ∈ U, MDifferentiableAt (𝓡 2) 𝓘(ℝ, E) f y := fun y hy =>
    (hf.1.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp)
  have hfd' : ∀ y ∈ V, MDifferentiableAt (𝓡 2) 𝓘(ℝ, E) f' y := fun y hy =>
    (hf'.1.contMDiffAt (hs'.1.mem_nhds hy)).mdifferentiableAt (by simp)
  have hL : ∀ y ∈ U, MDifferentiableAt (𝓡 2) 𝓘(ℝ, E) (L ∘ f) y := fun y hy =>
    L.differentiableAt.mdifferentiableAt.comp y (hfd y hy)
  refine Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡 2) hN
    (s := fun y => f' y - L (f y)) (fun y hy => (hfd' y hy.2.2).sub (hL y hy.2.1)) (fun y hy => ?_)
    ⟨hxW, hx⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have hev : s' =ᶠ[𝓝 y] (fun p : P.bundle.E => op c • p) ∘ s := by
    filter_upwards [hWo.mem_nhds hy.1] with w hw using hW w hw
  have hds : (mfderiv (𝓡 2) P.IQ s' y v : P.EQ) =
      (mfderiv P.IQ P.IQ (fun p : P.bundle.E => op c • p) (s y)
        (mfderiv (𝓡 2) P.IQ s y v) : P.EQ) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp_apply y
      ((P.isSmooth.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp))
      ((hs.2.1.contMDiffAt (hs.1.mem_nhds hy.2.1)).mdifferentiableAt (by simp)) v
  have h1 : (mfderiv (𝓡 2) 𝓘(ℝ, E) f' y v : E) = L (mfderiv (𝓡 2) 𝓘(ℝ, E) f y v) := by
    rw [hf.2 y hy.2.1 v, hf'.2 y hy.2.2 v]
    exact ((congrArg (fun p => (a.1 p : P.EQ →L[ℝ] E) (mfderiv (𝓡 2) P.IQ s' y v))
      (hW y hy.1)).trans (congrArg (a.1 (op c • s y) : P.EQ →L[ℝ] E) hds)).trans
      (variation_equivariant a c (s y) _)
  have h2 := mfderiv_comp_apply y (g := L) L.differentiableAt.mdifferentiableAt (hfd y hy.2.1) v
  rw [mfderiv_eq_fderiv, L.fderiv] at h2
  refine (congrArg (fun φ : _ →L[ℝ] E => φ v)
    ((hfd' y hy.2.2).hasMFDerivAt.sub (hL y hy.2.1).hasMFDerivAt).mfderiv).trans ?_
  exact sub_eq_zero.2 (h1.trans h2.symm)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The periods are the first parts of a path transport in the semidirect product. -/
theorem IsPeriods.exists_transport {z : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}
    (hz : P.IsPeriods A a q τ z) :
    ∃ θ : PathTransport P.surface.carrier (Multiplicative E ⋊[adjointAut I G] G),
      ∀ ⦃x y⦄ (p : Path x y), θ.toFun p = ⟨Multiplicative.ofAdd (z p), τ.toFun p⟩ :=
  ⟨{ toFun := fun p => ⟨Multiplicative.ofAdd (z p), τ.toFun p⟩
     map_trans := fun p p' => SemidirectProduct.ext
       (congrArg Multiplicative.ofAdd (hz.trans p p')) (τ.map_trans p p')
     map_homotopic := fun hp => SemidirectProduct.ext
       (congrArg Multiplicative.ofAdd (hz.homotopic hp)) (τ.map_homotopic hp) }, fun _ _ _ => rfl⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The local potential of the periods and the transport. -/
theorem potential_mul (g g' : G) (f f' : E) :
    (⟨Multiplicative.ofAdd f, g⁻¹⟩ : Multiplicative E ⋊[adjointAut I G] G)⁻¹ *
        ⟨Multiplicative.ofAdd f', g'⁻¹⟩ =
      ⟨Multiplicative.ofAdd (adE I g (f' - f)), g * g'⁻¹⟩ := by
  refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) (by simp)
  change adE I (g⁻¹)⁻¹ (-f) + adE I (g⁻¹)⁻¹ f' = _
  rw [inv_inv, ← map_add, neg_add_eq_sub]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A variation with primitives along horizontal sections near every point has periods. -/
theorem exists_isPeriods (hq : ∀ x, P.bundle.proj (q x) = x) (hτ : P.IsFlatTransport A q τ)
    (hloc : ∀ x, ∃ U s f, x ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a U s f) :
    ∃ z, P.IsPeriods A a q τ z := by
  choose U s f hxU hs hf using hloc
  choose g hg using fun x => exists_coord hq (hs x).2.2.1
  have hquot : ∀ (i : P.surface.carrier) {V : Set P.surface.carrier}
      {s' : P.surface.carrier → P.bundle.E} {f' : P.surface.carrier → E}
      {g' : P.surface.carrier → G},
      P.IsHorizontalSection A V s' → P.IsPrimitiveAlong a V s' f' →
      (∀ y ∈ V, op (g' y) • q y = s' y) → ∀ x ∈ V ∩ U i,
      ∀ᶠ y in 𝓝 x,
        (⟨Multiplicative.ofAdd (f' y), (g' y)⁻¹⟩ : Multiplicative E ⋊[adjointAut I G] G) *
            ⟨Multiplicative.ofAdd (f i y), (g i y)⁻¹⟩⁻¹ =
          ⟨Multiplicative.ofAdd (f' x), (g' x)⁻¹⟩ *
            ⟨Multiplicative.ofAdd (f i x), (g i x)⁻¹⟩⁻¹ := by
    intro i V s' f' g' hs' hf' hg' x hx
    have hc := hs'.eventually_coord (hs i) hg' (hg i) hx
    have hcs : ∀ᶠ y in 𝓝 x, s' y = op ((g i x)⁻¹ * g' x) • s i y := by
      filter_upwards [hc, (hs'.1.inter (hs i).1).mem_nhds hx] with y hy hyV
      rw [← hg' y hyV.1, ← hg i y hyV.2, smul_smul, ← op_mul,
        show (g i x)⁻¹ * g' x = ((g' x)⁻¹ * g i x)⁻¹ by group, ← hy]
      group
    filter_upwards [hc, IsPrimitiveAlong.eventually_sub (hs i) hs' (hf i) hf' ⟨hx.2, hx.1⟩ hcs]
      with y hy hy'
    rw [show ((g i x)⁻¹ * g' x)⁻¹ = (g' x)⁻¹ * g i x by group] at hy'
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) (by simpa using hy)
    change f' y + adE I (g' y)⁻¹ (adE I ((g i y)⁻¹)⁻¹ (-f i y)) =
      f' x + adE I (g' x)⁻¹ (adE I ((g i x)⁻¹)⁻¹ (-f i x))
    rw [inv_inv, inv_inv, map_neg, map_neg, map_neg, map_neg, ← adjoint_mul_apply,
      ← adjoint_mul_apply, hy, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hy'
  obtain ⟨θ, hθ⟩ := PathTransport.exists_forall_isPotentialOn U (fun i => (hs i).1)
    (fun x => ⟨x, hxU x⟩)
    (fun i y => (⟨Multiplicative.ofAdd (f i y), (g i y)⁻¹⟩ : Multiplicative E ⋊[adjointAut I G] G))
    fun i j x hx => hquot i (hs j) (hf j) (hg j) x ⟨hx.2, hx.1⟩
  have hθτ : ∀ {x y} (p : Path x y), (θ.toFun p).right = τ.toFun p := by
    intro x y p
    exact congrArg (fun τ' => τ'.toFun p) (PathTransport.eq_of_forall_isPotentialOn
      (τ := θ.map SemidirectProduct.rightHom) (τ' := τ) (fun i => (hs i).1)
      (fun x => ⟨x, hxU x⟩) (u := fun i y => (g i y)⁻¹) (fun i b c δ hδ => by
        change (θ.toFun δ).right = _
        rw [hθ i δ hδ, potential_mul]
        simp) fun i => hτ (hs i) (g i) (hg i))
  refine ⟨fun x y p => (θ.toFun p).left.toAdd, fun x y p p' hp => by rw [θ.map_homotopic hp],
    fun x y w p p' => ?_, fun V s' f' hs' hf' g' hg' b c p hp => ?_⟩
  · rw [θ.map_trans, ← hθτ p]
    rfl
  · have h := PathTransport.isPotentialOn_of_cover (τ := θ) (fun i => (hs i).1)
      (fun x => ⟨x, hxU x⟩) hθ hs'.1
      (u' := fun y => (⟨Multiplicative.ofAdd (f' y), (g' y)⁻¹⟩ :
        Multiplicative E ⋊[adjointAut I G] G))
      (fun i x hx => (hquot i hs' hf' hg' x hx).filter_mono nhdsWithin_le_nhds) p hp
    rw [h, potential_mul]
    rfl

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A cocycle that has the periods on small paths has them on all paths. -/
theorem IsPeriods.eq_of_forall_nhds {z w : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}
    (hz : P.IsPeriods A a q τ z)
    (hwh : ∀ ⦃x y : P.surface.carrier⦄ ⦃p p' : Path x y⦄, p.Homotopic p' → w p = w p')
    (hwt : ∀ ⦃x y v : P.surface.carrier⦄ (p : Path x y) (p' : Path y v),
      w (p.trans p') = w p + adE I (τ.toFun p) (w p'))
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, ∀ ⦃b c⦄ (p : Path b c), (∀ t, p t ∈ U) → z p = w p)
    {x y : P.surface.carrier} (p : Path x y) : z p = w p := by
  obtain ⟨θ, hθ⟩ := hz.exists_transport
  let θ' : PathTransport P.surface.carrier (Multiplicative E ⋊[adjointAut I G] G) :=
    { toFun := fun p => ⟨Multiplicative.ofAdd (w p), τ.toFun p⟩
      map_trans := fun p p' => SemidirectProduct.ext
        (congrArg Multiplicative.ofAdd (hwt p p')) (τ.map_trans p p')
      map_homotopic := fun hp => SemidirectProduct.ext
        (congrArg Multiplicative.ofAdd (hwh hp)) (τ.map_homotopic hp) }
  have h : θ.toFun p = θ'.toFun p := PathTransport.eq_of_forall_nhds θ θ' (fun x => by
    obtain ⟨U, hU, hzw⟩ := hloc x
    exact ⟨U, hU, fun b c δ hδ => by rw [hθ δ, hzw δ hδ]⟩) p
  rw [hθ p] at h
  exact congrArg (fun k => k.left.toAdd) h

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The periods are unique. -/
theorem IsPeriods.unique {z z' : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}
    (hz : P.IsPeriods A a q τ z) (hz' : P.IsPeriods A a q τ z')
    (hq : ∀ x, P.bundle.proj (q x) = x)
    (hloc : ∀ x, ∃ U s f, x ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a U s f)
    {x y : P.surface.carrier} (p : Path x y) : z p = z' p :=
  hz.eq_of_forall_nhds hz'.homotopic hz'.trans (fun x => by
    obtain ⟨U, s, f, hxU, hs, hf⟩ := hloc x
    obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
    exact ⟨U, hs.1.mem_nhds hxU, fun b c δ hδ =>
      (hz.eq_sub hs hf g hg δ hδ).trans (hz'.eq_sub hs hf g hg δ hδ).symm⟩) p

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The periods of a sum are the sums of the periods. -/
theorem IsPeriods.add {a' : P.Variation} {z z' z'' : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}
    (hz : P.IsPeriods A a q τ z) (hz' : P.IsPeriods A a' q τ z')
    (hz'' : P.IsPeriods A (a + a') q τ z'') (hq : ∀ x, P.bundle.proj (q x) = x)
    (hloc : ∀ x, ∃ U s f f', x ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a U s f ∧
      P.IsPrimitiveAlong a' U s f') {x y : P.surface.carrier} (p : Path x y) :
    z'' p = z p + z' p :=
  hz''.eq_of_forall_nhds (w := fun _ _ p => z p + z' p)
    (fun _ _ _ _ hp => by rw [hz.homotopic hp, hz'.homotopic hp])
    (fun _ _ _ p p' => by rw [hz.trans, hz'.trans, map_add]; abel) (fun x => by
    obtain ⟨U, s, f, f', hxU, hs, hf, hf'⟩ := hloc x
    obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
    refine ⟨U, hs.1.mem_nhds hxU, fun b c δ hδ => ?_⟩
    have hff : P.IsPrimitiveAlong (a + a') U s (f + f') := ⟨hf.1.add hf'.1, fun y hy v => by
      rw [((hf.1.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt.add
        ((hf'.1.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
          |>.mfderiv]
      exact congrArg₂ (fun e e' : E => e + e') (hf.2 y hy v) (hf'.2 y hy v)⟩
    rw [hz''.eq_sub hs hff g hg δ hδ, hz.eq_sub hs hf g hg δ hδ, hz'.eq_sub hs hf' g hg δ hδ,
      ← map_add]
    exact congrArg _ (by simp only [Pi.add_apply]; abel)) p

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The periods of a multiple are the multiples of the periods. -/
theorem IsPeriods.smul {r : ℝ} {z z' : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}
    (hz : P.IsPeriods A a q τ z) (hz' : P.IsPeriods A (r • a) q τ z')
    (hq : ∀ x, P.bundle.proj (q x) = x)
    (hloc : ∀ x, ∃ U s f, x ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a U s f)
    {x y : P.surface.carrier} (p : Path x y) : z' p = r • z p :=
  hz'.eq_of_forall_nhds (w := fun _ _ p => r • z p)
    (fun _ _ _ _ hp => by rw [hz.homotopic hp])
    (fun _ _ _ p p' => by rw [hz.trans, map_smul, smul_add]) (fun x => by
    obtain ⟨U, s, f, hxU, hs, hf⟩ := hloc x
    obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
    refine ⟨U, hs.1.mem_nhds hxU, fun b c δ hδ => ?_⟩
    have hrf : P.IsPrimitiveAlong (r • a) U s (r • f) :=
      ⟨((contDiff_const_smul (F := E) r).contMDiff).comp_contMDiffOn hf.1, fun y hy v => by
        rw [((hf.1.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
          |>.const_smul r |>.mfderiv]
        exact congrArg (fun e : E => r • e) (hf.2 y hy v)⟩
    rw [hz'.eq_sub hs hrf g hg δ hδ, hz.eq_sub hs hf g hg δ hδ, ← map_smul]
    exact congrArg _ (by simp only [Pi.smul_apply, smul_sub])) p

end ChernSimons.SurfaceBundle

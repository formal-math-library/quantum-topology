/-
The space of the planes of a normed space, and the local triviality of the space of the planes
tangent to a manifold.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Planes of a normed space and planes tangent to a manifold

* `Manifold.PlaneSpace E d` is the set of the linear subspaces of dimension `d` of a real
  normed space `E`, with the quotient topology of the space `Manifold.FrameSpace E d` of the
  `d`-frames of `E`, by the map `Manifold.PlaneSpace.span` that sends a frame to its span.
  This map is open (`Manifold.PlaneSpace.isOpenQuotientMap_span`).
* `Manifold.TangentFrameSpace I M d` is the space of the `d`-frames tangent to a manifold `M`
  at one point.  The space `Manifold.TangentGrassmannian I M d` of the planes tangent to `M` is
  its quotient by `Manifold.TangentFrameSpace.span`.
* `Manifold.exists_homeomorph_prod_planeSpace`: over the base set of a trivialization of the
  tangent bundle, the space of the tangent planes is the product of the base set with
  `Manifold.PlaneSpace E d`.
* `Manifold.trivializationAt_tangent_self`: the trivialization of the tangent bundle at a point
  is the identity on the tangent space at that point.
-/

open Bundle Set Topology

namespace Manifold

section Planes

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ)

/-- The space of the `d`-frames of `E`: the `d`-tuples of linearly independent vectors, a
subspace of the `d`-fold product of `E`. -/
abbrev FrameSpace : Type _ :=
  {v : Fin d → E // LinearIndependent ℝ v}

/-- The set of the linear subspaces of dimension `d` of `E`. -/
def PlaneSpace : Type _ :=
  {W : Submodule ℝ E // Module.rank ℝ W = d}

variable {E d}

/-- The span of `d` linearly independent vectors has dimension `d`. -/
theorem rank_span_range {V : Type*} [AddCommGroup V] [Module ℝ V] {v : Fin d → V}
    (hv : LinearIndependent ℝ v) : Module.rank ℝ (Submodule.span ℝ (range v)) = d := by
  rw [rank_span hv]
  simpa using Cardinal.mk_range_eq_of_injective hv.injective

/-- The subspace spanned by a frame. -/
def PlaneSpace.span (v : FrameSpace E d) : PlaneSpace E d :=
  ⟨Submodule.span ℝ (range v.1), rank_span_range v.2⟩

/-- The set of the subspaces of dimension `d` has the quotient topology of the space of
frames. -/
instance PlaneSpace.topologicalSpace : TopologicalSpace (PlaneSpace E d) :=
  TopologicalSpace.coinduced PlaneSpace.span inferInstance

/-- Every subspace of dimension `d` is spanned by a frame. -/
theorem PlaneSpace.span_surjective : Function.Surjective (PlaneSpace.span (E := E) (d := d)) := by
  rintro ⟨W, hW⟩
  have h1 : Module.Finite ℝ W := Module.finite_of_rank_eq_nat hW
  have h2 : Module.finrank ℝ W = d := Module.finrank_eq_of_rank_eq hW
  let b : Module.Basis (Fin d) ℝ W := Module.finBasisOfFinrankEq ℝ W h2
  refine ⟨⟨fun i => (b i : E), b.linearIndependent.map' W.subtype W.ker_subtype⟩,
    Subtype.ext ?_⟩
  show Submodule.span ℝ (range fun i => (b i : E)) = W
  have h3 : (range fun i => (b i : E)) = W.subtype '' range b := by
    rw [← range_comp]
    rfl
  rw [h3, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

/-- A linear map that fixes every vector carries every subspace to itself. -/
theorem map_eq_self_of_forall_apply_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] V) (h : ∀ w, f w = w) (P : Submodule ℝ V) : P.map f = P := by
  have h1 : f = LinearMap.id := LinearMap.ext h
  rw [h1, Submodule.map_id]

/-- The tuple of the linear combinations of the vectors of a tuple `w` with the rows of the
coefficients `B`. -/
def combine (B : Fin d → Fin d → ℝ) (w : Fin d → E) : Fin d → E :=
  fun i => ∑ j, B i j • w j

theorem continuous_combine (B : Fin d → Fin d → ℝ) :
    Continuous (combine B : (Fin d → E) → Fin d → E) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ => (continuous_apply j).const_smul _

/-- Two frames span the same subspace exactly when the vectors of the first are linear
combinations of the vectors of the second. -/
theorem span_eq_span_iff_exists_combine {v w : Fin d → E} (hv : LinearIndependent ℝ v)
    (hw : LinearIndependent ℝ w) :
    Submodule.span ℝ (range v) = Submodule.span ℝ (range w) ↔ ∃ B, combine B w = v := by
  constructor
  · intro h
    have h1 : ∀ i, ∃ c : Fin d → ℝ, ∑ j, c j • w j = v i := fun i =>
      (Submodule.mem_span_range_iff_exists_fun ℝ).1
        (h ▸ Submodule.subset_span (mem_range_self i))
    choose B hB using h1
    exact ⟨B, funext hB⟩
  · rintro ⟨B, rfl⟩
    have h1 : Submodule.span ℝ (range (combine B w)) ≤ Submodule.span ℝ (range w) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
    have h2 : FiniteDimensional ℝ (Submodule.span ℝ (range w)) :=
      FiniteDimensional.span_of_finite ℝ (finite_range w)
    exact Submodule.eq_of_le_of_finrank_eq h1
      (by rw [finrank_span_eq_card hv, finrank_span_eq_card hw])

/-- The map that sends a frame to its span is open. -/
theorem PlaneSpace.isOpenMap_span : IsOpenMap (PlaneSpace.span (E := E) (d := d)) := by
  intro V hV
  have h1 : IsOpen (Subtype.val '' V : Set (Fin d → E)) :=
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).isOpenEmbedding_subtypeVal.isOpenMap V hV
  have h2 : PlaneSpace.span ⁻¹' (PlaneSpace.span '' V) =
      ⋃ B : Fin d → Fin d → ℝ, {w : FrameSpace E d | combine B w.1 ∈ Subtype.val '' V} := by
    ext w
    simp only [mem_preimage, mem_image, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨v, hvV, hvw⟩
      obtain ⟨B, hB⟩ := (span_eq_span_iff_exists_combine v.2 w.2).1 (congrArg Subtype.val hvw)
      exact ⟨B, v, hvV, hB.symm⟩
    · rintro ⟨B, v, hvV, hv⟩
      exact ⟨v, hvV, Subtype.ext ((span_eq_span_iff_exists_combine v.2 w.2).2 ⟨B, hv.symm⟩)⟩
  show IsOpen (PlaneSpace.span ⁻¹' (PlaneSpace.span '' V))
  rw [h2]
  exact isOpen_iUnion fun B => h1.preimage ((continuous_combine B).comp continuous_subtype_val)

/-- The map that sends a frame to its span is an open quotient map. -/
theorem PlaneSpace.isOpenQuotientMap_span :
    IsOpenQuotientMap (PlaneSpace.span (E := E) (d := d)) :=
  ⟨PlaneSpace.span_surjective, continuous_coinduced_rng, PlaneSpace.isOpenMap_span⟩

end Planes

section Tangent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (d : ℕ)

/-- The set of the `d`-frames tangent to `M` at one point: the pairs of a point `x` of `M` and
a `d`-tuple of linearly independent vectors of the tangent space at `x`. -/
def TangentFrameSpace : Type _ :=
  Σ x : M, {v : Fin d → TangentSpace I x // LinearIndependent ℝ v}

variable {I M d}

/-- The point of a tangent frame and the tuple of its vectors, as points of the tangent
bundle. -/
noncomputable def TangentFrameSpace.incl (f : TangentFrameSpace I M d) :
    M × (Fin d → TangentBundle I M) :=
  (f.1, fun i => ⟨f.1, f.2.1 i⟩)

/-- The plane spanned by a tangent frame. -/
noncomputable def TangentFrameSpace.span (f : TangentFrameSpace I M d) :
    TangentGrassmannian I M d :=
  ⟨⟨f.1, Submodule.span ℝ (range f.2.1)⟩, rank_span_range f.2.2⟩

theorem TangentFrameSpace.span_surjective :
    Function.Surjective (TangentFrameSpace.span (I := I) (M := M) (d := d)) := by
  rintro ⟨⟨x, W⟩, hW⟩
  obtain ⟨v, hv⟩ := PlaneSpace.span_surjective (E := E) (d := d) ⟨W, hW⟩
  exact ⟨⟨x, v⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq (congrArg Subtype.val hv)))⟩

variable [IsManifold I 1 M]

/-- The space of the tangent frames is a subspace of `M × (TM)^d`. -/
noncomputable instance TangentFrameSpace.topologicalSpace :
    TopologicalSpace (TangentFrameSpace I M d) :=
  TopologicalSpace.induced TangentFrameSpace.incl inferInstance

/-- The space of the planes tangent to `M` is the quotient of the space of the tangent frames
by the map that sends a frame to its span. -/
theorem TangentFrameSpace.isQuotientMap_span :
    IsQuotientMap (TangentFrameSpace.span (I := I) (M := M) (d := d)) :=
  ⟨⟨rfl⟩, TangentFrameSpace.span_surjective⟩

/-- The point of a tangent plane depends continuously on the plane. -/
theorem continuous_tangentGrassmannian_fst :
    Continuous fun P : TangentGrassmannian I M d => P.1.1 :=
  TangentFrameSpace.isQuotientMap_span.continuous_iff.2
    (continuous_fst.comp (continuous_induced_dom (f := TangentFrameSpace.incl)))

variable (d) in
/-- **Local triviality.** Over the base set `U` of a trivialization of the tangent bundle of
`M`, the space of the planes tangent to `M` is the product of `U` with the space of the planes
of the model space `E`: a homeomorphism is given by the point of a plane and its image under
the trivialization. -/
theorem exists_homeomorph_prod_planeSpace
    (t : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [t.IsLinear ℝ] :
    ∃ e : {P : TangentGrassmannian I M d // P.1.1 ∈ t.baseSet} ≃ₜ t.baseSet × PlaneSpace E d,
      ∀ P, ((e P).1 : M) = P.1.1.1 ∧
        (e P).2.1 = Submodule.map (t.linearMapAt ℝ P.1.1.1) P.1.1.2 := by
  have hSo : IsOpen {P : TangentGrassmannian I M d | P.1.1 ∈ t.baseSet} :=
    t.open_baseSet.preimage continuous_tangentGrassmannian_fst
  -- the trivialization on the fibres
  let L : ∀ x (_ : x ∈ t.baseSet), TangentSpace I x ≃ₗ[ℝ] E := fun x hx =>
    (t.continuousLinearEquivAt ℝ x hx).toLinearEquiv
  have hL : ∀ x hx, ((L x hx : TangentSpace I x ≃ₗ[ℝ] E) : TangentSpace I x →ₗ[ℝ] E) =
      t.linearMapAt ℝ x := fun x hx => LinearMap.ext fun y => by
    rw [t.coe_linearMapAt_of_mem hx]
    rfl
  -- the frames over the base set are the product of the base set with the frames of `E`
  let a : (TangentFrameSpace.span ⁻¹' {P : TangentGrassmannian I M d | P.1.1 ∈ t.baseSet}) →
      t.baseSet × FrameSpace E d := fun f =>
    (⟨f.1.1, f.2⟩, ⟨fun i => L f.1.1 f.2 (f.1.2.1 i),
      f.1.2.2.map' (L f.1.1 f.2 : TangentSpace I f.1.1 →ₗ[ℝ] E) (L f.1.1 f.2).ker⟩)
  let b : t.baseSet × FrameSpace E d →
      (TangentFrameSpace.span ⁻¹' {P : TangentGrassmannian I M d | P.1.1 ∈ t.baseSet}) :=
    fun z => ⟨⟨z.1.1, ⟨fun i => (L z.1.1 z.1.2).symm (z.2.1 i),
      z.2.2.map' ((L z.1.1 z.1.2).symm : E →ₗ[ℝ] TangentSpace I z.1.1)
        (L z.1.1 z.1.2).symm.ker⟩⟩, z.1.2⟩
  have hincl : Continuous fun f : (TangentFrameSpace.span ⁻¹'
      {P : TangentGrassmannian I M d | P.1.1 ∈ t.baseSet}) => TangentFrameSpace.incl f.1 :=
    (continuous_induced_dom (f := TangentFrameSpace.incl)).comp continuous_subtype_val
  have ha : Continuous a := by
    refine ((continuous_fst.comp hincl).subtype_mk _).prodMk
      ((continuous_pi fun i => ?_).subtype_mk _)
    exact (t.continuousOn.comp_continuous ((continuous_apply i).comp (continuous_snd.comp hincl))
      fun f => t.mem_source.2 f.2).snd
  have hb : Continuous b := by
    refine ((IsInducing.mk rfl : IsInducing (TangentFrameSpace.incl (I := I) (M := M)
      (d := d))).continuous_iff.2 ?_).subtype_mk _
    refine (continuous_subtype_val.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
    exact t.continuousOn_symm.comp_continuous
      (f := fun z : t.baseSet × FrameSpace E d => ((z.1 : M), z.2.1 i))
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
      fun z => ⟨z.1.2, mem_univ _⟩
  -- the two quotient maps
  have hq1 : IsQuotientMap
      ({P : TangentGrassmannian I M d | P.1.1 ∈ t.baseSet}.restrictPreimage
        TangentFrameSpace.span) :=
    TangentFrameSpace.isQuotientMap_span.restrictPreimage_isOpen hSo
  have hq2 : IsQuotientMap (Prod.map id PlaneSpace.span :
      t.baseSet × FrameSpace E d → t.baseSet × PlaneSpace E d) :=
    (IsOpenQuotientMap.id.prodMap PlaneSpace.isOpenQuotientMap_span).isQuotientMap
  -- the homeomorphism
  let Φ : {P : TangentGrassmannian I M d // P.1.1 ∈ t.baseSet} → t.baseSet × PlaneSpace E d :=
    fun P => (⟨P.1.1.1, P.2⟩,
      ⟨P.1.1.2.map (L P.1.1.1 P.2 : TangentSpace I P.1.1.1 →ₗ[ℝ] E),
        (LinearEquiv.rank_map_eq _ _).trans P.1.2⟩)
  let Ψ : t.baseSet × PlaneSpace E d → {P : TangentGrassmannian I M d // P.1.1 ∈ t.baseSet} :=
    fun z => ⟨⟨⟨z.1.1, z.2.1.map ((L z.1.1 z.1.2).symm : E →ₗ[ℝ] TangentSpace I z.1.1)⟩,
      (LinearEquiv.rank_map_eq _ _).trans z.2.2⟩, z.1.2⟩
  have hΦ : Continuous Φ := by
    refine hq1.continuous_iff.2 ?_
    have h1 : Φ ∘ {P : TangentGrassmannian I M d | P.1.1 ∈ t.baseSet}.restrictPreimage
        TangentFrameSpace.span = Prod.map id PlaneSpace.span ∘ a := by
      funext f
      exact Prod.ext rfl (Subtype.ext ((Submodule.map_span _ _).trans
        (congrArg (Submodule.span ℝ) (range_comp _ _).symm)))
    rw [h1]
    exact hq2.continuous.comp ha
  have hΨ : Continuous Ψ := by
    refine hq2.continuous_iff.2 ?_
    have h1 : Ψ ∘ Prod.map id PlaneSpace.span =
        {P : TangentGrassmannian I M d | P.1.1 ∈ t.baseSet}.restrictPreimage
          TangentFrameSpace.span ∘ b := by
      funext z
      exact Subtype.ext (Subtype.ext (Sigma.ext rfl (heq_of_eq ((Submodule.map_span _ _).trans
        (congrArg (Submodule.span ℝ) (range_comp _ _).symm)))))
    rw [h1]
    exact hq1.continuous.comp hb
  refine ⟨{ toFun := Φ
            invFun := Ψ
            left_inv := fun P => Subtype.ext (Subtype.ext (Sigma.ext rfl (heq_of_eq ?_)))
            right_inv := fun z => Prod.ext rfl (Subtype.ext ?_)
            continuous_toFun := hΦ
            continuous_invFun := hΨ }, fun P => ⟨rfl, ?_⟩⟩
  · show Submodule.map ((L P.1.1.1 P.2).symm : E →ₗ[ℝ] TangentSpace I P.1.1.1)
      (Submodule.map (L P.1.1.1 P.2 : TangentSpace I P.1.1.1 →ₗ[ℝ] E) P.1.1.2) = P.1.1.2
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simpa using hw
    · intro hy
      exact ⟨L P.1.1.1 P.2 y, ⟨y, hy, rfl⟩, (L P.1.1.1 P.2).symm_apply_apply y⟩
  · show Submodule.map (L z.1.1 z.1.2 : TangentSpace I z.1.1 →ₗ[ℝ] E)
      (Submodule.map ((L z.1.1 z.1.2).symm : E →ₗ[ℝ] TangentSpace I z.1.1) z.2.1) = z.2.1
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simpa using hw
    · intro hy
      exact ⟨(L z.1.1 z.1.2).symm y, ⟨y, hy, rfl⟩, (L z.1.1 z.1.2).apply_symm_apply y⟩
  · show Submodule.map (L P.1.1.1 P.2 : TangentSpace I P.1.1.1 →ₗ[ℝ] E) P.1.1.2 = _
    rw [hL]

variable (I) in
/-- The trivialization of the tangent bundle at a point `m` is the identity on the tangent
space at `m` itself. -/
theorem trivializationAt_tangent_self (m : M) (v : TangentSpace I m) :
    (trivializationAt E (TangentSpace I) m ⟨m, v⟩).2 = v := by
  rw [TangentBundle.trivializationAt_eq_localTriv]
  exact (tangentBundleCore I M).coordChange_self (achart H m) m (mem_chart_source H m) v

end Tangent

end Manifold

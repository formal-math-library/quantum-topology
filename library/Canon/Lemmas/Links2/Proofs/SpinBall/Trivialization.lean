/-
Spin structures of four-manifolds from trivialisations of the tangent bundle and from immersions.
-/
import Canon.Bridge.Proofs.Spin.Frames
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.FrameParity
import Canon.Published2.SpinStructure.Framing

/-!
# The spin structure of a trivialisation and of an immersion

In the proofs a continuous identification `L` of the tangent spaces of a four-manifold with the
quaternions gives a spin structure, and so does an immersion in the quaternions, by its
differential. Officially framings and immersions have spin structures.  The first of these is the
spin structure of the framings whose vectors have constant images under `L`, and the second is that
of the immersion.

## Main results

* `Published2.Links.SpinBall.exists_framing`: every positive frame belongs to a framing whose
  vectors have constant images under `L`.
* `Published2.Links.SpinBall.otherEquiv_ofFraming`: the spin structure of `L` is the official one of
  such a framing.
* `Published2.Links.SpinBall.exists_preserves`: an immersion preserves the orientation for one of
  the two orientations of the vector space.
* `Published2.Links.SpinBall.otherEquiv_ofImmersion`: the spin structure of an immersion in the
  quaternions is the official one.
-/

open scoped Manifold Quaternion Topology
open Module Manifold Published2.OrientedFrames Function

noncomputable section

namespace Published2.Links.SpinBall

section Coframe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vectors that a trivialisation `L` of the tangent bundle sends to one vector form a
continuous vector field. -/
theorem continuous_of_trivialization {L : M → E →L[ℝ] V}
    (hL : Continuous fun v : TangentBundle I M => L v.proj v.2) (hd : ∀ x, Bijective (L x))
    {u : (x : M) → TangentSpace I x} {b : V} (hu : ∀ x, L x (u x) = b) :
    Continuous fun x : M => (⟨x, u x⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine (FiberBundle.continuousAt_totalSpace (F := E) _).2 ⟨continuousAt_id, ?_⟩
  let e := trivializationAt E (TangentSpace I (M := M)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let A (x : M) : E →L[ℝ] V := (L x).comp (e.symmL ℝ x)
  let B (x : M) (hx : x ∈ e.baseSet) : E ≃L[ℝ] V :=
    (e.continuousLinearEquivAt ℝ x hx).symm.trans
      (LinearEquiv.ofBijective (L x).toLinearMap (hd x)).toContinuousLinearEquiv
  have hB (x : M) (hx : x ∈ e.baseSet) : (B x hx : E →L[ℝ] V) = A x :=
    ContinuousLinearMap.ext fun v =>
      congrArg (L x) (congrFun (e.symm_continuousLinearEquivAt_eq hx) v)
  have hA : ContinuousAt A x₀ := continuousAt_clm_apply.2 fun v => by
    have h := e.continuousOn_symm.comp (f := fun x : M => (x, v)) (s := e.baseSet)
      (by fun_prop) fun x hx => ⟨hx, Set.mem_univ _⟩
    refine ((hL.comp_continuousOn h).congr fun x hx => ?_).continuousAt
      (e.open_baseSet.mem_nhds hx₀)
    exact congrArg (L x) (e.symmL_apply hx v)
  have hinv : ContinuousAt (fun x => ContinuousLinearMap.inverse (A x) b) x₀ := by
    have h : ContinuousAt ContinuousLinearMap.inverse (A x₀) :=
      hB x₀ hx₀ ▸ (contDiffAt_map_inverse (n := 0) (B x₀ hx₀)).continuousAt
    exact (h.comp hA).clm_apply continuousAt_const
  refine hinv.congr ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  rw [← hB x hx, ContinuousLinearMap.inverse_equiv]
  exact (B x hx).symm_apply_eq.2 ((hu x).symm.trans
    (congrArg (L x) ((e.continuousLinearEquivAt ℝ x hx).symm_apply_apply (u x)).symm))

/-- On a connected oriented manifold the vectors with the same images under a trivialisation of the
tangent bundle as those of one positive frame form positive frames at all points. -/
theorem exists_bases [PreconnectedSpace M] {o : Manifold.Orientation I M} {L : M → E →L[ℝ] V}
    (hL : Continuous fun v : TangentBundle I M => L v.proj v.2) (hd : ∀ x, Bijective (L x))
    (p₀ : OrientedFrameBundle o) :
    ∃ b : (x : M) → Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      (∀ i, Continuous fun x => (⟨x, b x i⟩ : TangentBundle I M)) ∧
        (∀ x, (b x).orientation = o.toFun x) ∧ ∀ x i, L x (b x i) = L p₀.1.1 (p₀.vec i) := by
  obtain ⟨b₀, hb₀, hv⟩ := p₀.2
  let T (x : M) : TangentSpace I x ≃ₗ[ℝ] V := LinearEquiv.ofBijective (L x).toLinearMap (hd x)
  let b (x : M) : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    b₀.map ((T p₀.1.1).trans (T x).symm)
  have hb (x : M) (i : Fin (finrank ℝ E)) : L x (b x i) = L p₀.1.1 (b₀ i) :=
    (T x).apply_symm_apply _
  have hc (i : Fin (finrank ℝ E)) : Continuous fun x => (⟨x, b x i⟩ : TangentBundle I M) :=
    continuous_of_trivialization hL hd fun x => hb x i
  let o₁ : Manifold.Orientation I M :=
    { toFun := fun x => ((b x).reindex (finCongr rfl)).orientation
      locally_const := Orientation.eventually_map_frame_orientation rfl b hc }
  have h₁ (x : M) : (b x).orientation = o₁.toFun x := by
    show _ = ((b x).reindex (finCongr rfl)).orientation
    rw [finCongr_refl, Basis.reindex_refl]
  have ho : o = o₁ := by
    refine (Manifold.Orientation.eq_or_eq_neg o o₁).resolve_right fun h => ?_
    have h₀ : b p₀.1.1 = b₀ := Basis.eq_of_apply_eq fun i => (hd _).1 (hb _ i)
    refine Module.Ray.ne_neg_self (o₁.toFun p₀.1.1) (Eq.trans ?_
      (congrArg (fun q : Manifold.Orientation I M => q.toFun p₀.1.1) h))
    rw [← h₁, h₀, hb₀]
  refine ⟨b, hc, fun x => (h₁ x).trans (congrArg (fun q => q.toFun x) ho.symm), fun x i => ?_⟩
  exact (hb x i).trans
    (congrArg (L p₀.1.1) (congrArg (fun v : TangentBundle I M => (v.2 : E)) (hv i)).symm)

/-- Every positive frame of a connected oriented manifold belongs to a framing whose vectors have
constant images under a given trivialisation of the tangent bundle. -/
theorem exists_framing [PreconnectedSpace M] {o : Manifold.Orientation I M} {L : M → E →L[ℝ] V}
    (hL : Continuous fun v : TangentBundle I M => L v.proj v.2) (hd : ∀ x, Bijective (L x))
    (p₀ : OrientedFrameBundle o) :
    ∃ s : C(M, OrientedFrameBundle o), (∀ x, projection o (s x) = x) ∧
      ∀ x i, L x ((s x).vec i) = L p₀.1.1 (p₀.vec i) := by
  obtain ⟨b, hc, ho, hb⟩ := exists_bases hL hd p₀
  exact ⟨⟨fun x => ⟨(x, fun i => ⟨x, b x i⟩), b x, ho x, fun i => rfl⟩,
    Continuous.subtype_mk (continuous_id.prodMk (continuous_pi hc)) _⟩, fun x => rfl, hb⟩

omit [FiniteDimensional ℝ E] in
/-- The differential of a map to a vector space is a continuous map of the tangent bundle. -/
theorem continuous_mfderiv {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 1 f) :
    Continuous fun v : TangentBundle I M => (mfderiv I 𝓘(ℝ, V) f v.proj v.2 : V) :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).comp
    (hf.continuous_tangentMap le_rfl)

/-- A map of a connected oriented manifold to a vector space with bijective differentials preserves
the orientation for one of the orientations of the vector space. -/
theorem exists_preserves [PreconnectedSpace M] {o : Manifold.Orientation I M}
    (p₀ : OrientedFrameBundle o) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 1 f)
    (hd : ∀ x, Bijective (mfderiv I 𝓘(ℝ, V) f x)) :
    ∃ w : _root_.Orientation ℝ V (Fin (finrank ℝ V)),
      o.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) f := by
  obtain ⟨b, -, ho, hb⟩ := exists_bases (L := fun x => mfderiv I 𝓘(ℝ, V) f x)
    (continuous_mfderiv hf) hd p₀
  let T : TangentSpace I p₀.1.1 ≃ₗ[ℝ] V :=
    LinearEquiv.ofBijective (mfderiv I 𝓘(ℝ, V) f p₀.1.1).toLinearMap (hd _)
  let b' : Basis (Fin (finrank ℝ E)) ℝ V := (b p₀.1.1).map T
  have hn : finrank ℝ V = finrank ℝ E := T.finrank_eq.symm
  refine ⟨(b'.reindex (finCongr hn.symm)).orientation, fun x =>
    Orientation.preservesAt_of_basis_det_pos rfl hn (b x) b' ?_ rfl ?_⟩
  · rw [finCongr_refl, Basis.reindex_refl, ho]
  · have h : (fun i => (mfderiv I 𝓘(ℝ, V) f x (b x i) : V)) = b' :=
      funext fun i => (hb x i).trans (hb p₀.1.1 i).symm
    exact (congrArg b'.det h).trans b'.det_self ▸ zero_lt_one

end Coframe

section Quaternions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {L : M → E →L[ℝ] ℍ[ℝ]}

/-- The spin structure of a trivialisation of the tangent bundle vanishes on the closed curves of
frames whose vectors have constant images. -/
theorem monodromy_eq_zero (hL : Continuous fun v : TangentBundle I M => L v.proj v.2)
    (hd : ∀ x, Bijective (L x)) (hE : finrank ℝ E = 4)
    (γ : C(Circle, Canon.PositiveFrames o.toOther 4))
    (hγ : ∀ z i, Canon.SpinBall.frameImage L (γ z) i = Canon.SpinBall.frameImage L (γ 1) i) :
    (Canon.SpinBall.spinStructureOfTrivialization (o := o.toOther) hL hd hE).monodromy
      (Canon.closedCurveClass γ) = 0 := by
  refine (congrArg Canon.SpinBall.parity (Canon.singularHomologyMap_closedCurveClass _ γ)).trans ?_
  have h : (Canon.SpinBall.frameMapPair hL hd).comp γ =
      ContinuousMap.const Circle (Canon.SpinBall.frameMapPair hL hd (γ 1)) :=
    ContinuousMap.ext fun z => Subtype.ext (by
      show Canon.SpinBall.framePair _ _ _ = Canon.SpinBall.framePair _ _ _
      rw [hγ z 0, hγ z 1, hγ z 2])
  rw [h, Canon.closedCurveClass_const, map_zero]

/-- The images of the vectors of an official frame. -/
theorem frameImage_otherHomeomorph (L : M → E →L[ℝ] ℍ[ℝ]) (hE : finrank ℝ E = 4)
    (p : OrientedFrameBundle o) (i : Fin 4) :
    Canon.SpinBall.frameImage L (OrientedFrameBundle.otherHomeomorph hE p) i =
      L p.1.1 (p.vec (Fin.cast hE.symm i)) := by
  obtain ⟨b, -, hb⟩ := p.2
  exact congrArg (fun y => L y (p.vec (Fin.cast hE.symm i) : E))
    (congrArg Bundle.TotalSpace.proj (hb (Fin.cast hE.symm i)))

variable [ConnectedSpace M]

/-- **The spin structure of a trivialisation is the one of its framings.**  Let `L` identify the
tangent spaces of a connected oriented four-manifold with the quaternions, continuously, and let `s`
be a framing whose vectors have constant images under `L`.  Then the official spin structure of `s`
is the spin structure that the proofs give to `L`. -/
theorem otherEquiv_ofFraming (hL : Continuous fun v : TangentBundle I M => L v.proj v.2)
    (hd : ∀ x, Bijective (L x)) (hE : finrank ℝ E = 4) (p₀ : OrientedFrameBundle o)
    (s : C(M, OrientedFrameBundle o)) (hs : ∀ x, projection o (s x) = x)
    (hc : ∀ x y i, L x ((s x).vec i) = L y ((s y).vec i)) :
    SpinStructureB.otherEquiv p₀ hE (by norm_num) (SpinStructure.ofFraming s hs p₀) =
      Canon.SpinBall.spinStructureOfTrivialization hL hd hE := by
  refine (Equiv.eq_symm_apply _).1 ?_
  refine ((SpinStructure.existsUnique_framing s hs p₀).choose_spec.2 _ fun γ g hg => ?_).symm
  set σ := (SpinStructureB.otherEquiv p₀ hE (by norm_num)).symm
    (Canon.SpinBall.spinStructureOfTrivialization hL hd hE)
  have h := SpinStructureB.monodromy_otherEquiv p₀ hE (by norm_num) σ hg
  rw [Equiv.apply_symm_apply, monodromy_eq_zero hL hd hE _ fun z i => ?_] at h
  · exact Additive.ofMul.injective (Canon.signEquiv.injective (h.symm.trans (map_zero _).symm))
  · have hv (z : Circle) : Canon.SpinBall.frameImage L (OrientedFrameBundle.otherHomeomorph hE
        (s (γ z))) i = L (γ z) ((s (γ z)).vec (Fin.cast hE.symm i)) :=
      (frameImage_otherHomeomorph L hE _ i).trans
        (congrArg (fun y => L y ((s (γ z)).vec (Fin.cast hE.symm i) : E)) (hs (γ z)))
    exact (hv z).trans ((hc _ _ _).trans (hv 1).symm)

/-- **The spin structure of an immersion.**  For a continuously differentiable map `f` of a
connected oriented four-manifold to the quaternions, with bijective differentials, the spin
structure of `f` in the proofs is the official one, for the orientation of the quaternions that `f`
preserves. -/
theorem otherEquiv_ofImmersion {f : M → ℍ[ℝ]} {w : _root_.Orientation ℝ ℍ[ℝ] (Fin (finrank ℝ ℍ[ℝ]))}
    (hw : o.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℍ[ℝ]) w) f)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) 1 f) (hd : ∀ x, Bijective (Canon.differential I 𝓘(ℝ, ℍ[ℝ]) f x))
    (hE : finrank ℝ E = 4) (h : finrank ℝ E = finrank ℝ ℍ[ℝ]) (p₀ : OrientedFrameBundle o) :
    SpinStructureB.otherEquiv p₀ hE (by norm_num) (SpinStructure.ofImmersion hw hf h p₀) =
      Canon.SpinBall.spinStructure hf hd hE := by
  obtain ⟨s, hs, hc⟩ := exists_framing (L := fun x => Canon.differential I 𝓘(ℝ, ℍ[ℝ]) f x)
    (continuous_mfderiv hf) hd p₀
  refine Eq.trans (congrArg _ ?_) (otherEquiv_ofFraming (continuous_mfderiv hf) hd hE p₀ s hs
    fun x y i => (hc x i).trans (hc y i).symm)
  refine (SpinStructure.existsUnique_framing s hs p₀).choose_spec.2 _ fun γ g hg => ?_
  have h1 : (differential hw hf h).comp (s.comp γ) =
      (SpinStructure.constantFraming (differential hw hf h p₀)).comp
        (((projection _).comp (differential hw hf h)).comp (s.comp γ)) :=
    ContinuousMap.ext fun z => OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun i => ?_
  · exact SpinStructure.apply_constantFraming _ _ (h1 ▸ hg.map (differential hw hf h))
  · have hv (p : OrientedFrameBundle o) : ((differential hw hf h p).vec i : ℍ[ℝ]) =
        Canon.differential I 𝓘(ℝ, ℍ[ℝ]) f p.1.1 (p.vec (Fin.cast h.symm i)) := by
      obtain ⟨b, -, hb⟩ := p.2
      exact congrArg (fun y => Canon.differential I 𝓘(ℝ, ℍ[ℝ]) f y (p.vec (Fin.cast h.symm i) : E))
        (congrArg Bundle.TotalSpace.proj (hb (Fin.cast h.symm i)))
    refine (hv _).trans (Eq.trans ?_ (hv p₀).symm)
    refine Eq.trans ?_ (hc (γ z) (Fin.cast h.symm i))
    exact congrArg (fun y => Canon.differential I 𝓘(ℝ, ℍ[ℝ]) f y
      ((s (γ z)).vec (Fin.cast h.symm i) : E)) (hs (γ z))

end Quaternions

end Published2.Links.SpinBall

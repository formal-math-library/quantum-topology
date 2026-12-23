/-
Corner arcs generate the stated SLn skein algebra of disjoint ideal triangles.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.HeightParts
import Canon.Lemmas.FurtherTheory.CornerGeneration.Push
import Canon.Lemmas.FurtherTheory.CornerGeneration.Strip
import Canon.Lemmas.QuantumTrace.FaceCutBase
import Canon.Lemmas.SLnSkein.Stacking
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.Lemmas.Skein.SLnCut.Summand
import Canon.Lemmas.Surface.ModelTriangle

/-!
# From one ideal triangle to disjoint ones

Let a surface be cut by a smooth ideal triangulation into triangles none of whose sides are glued.
Every face is a summand, and pushing webs along its inclusion is an algebra homomorphism which
carries corner arcs to corner arcs.  A web of the surface is isotopic to one whose part over a
face is above and whose other parts are below height zero, and so its class is a product.  Hence
the corner arcs generate the stated `SLₙ` skein algebra of the surface if they generate the one
of a single triangle.

## Main results

* `FurtherTheory.CornerGeneration.exists_mk_eq_mul_of_isClopen`: the class of a web as a product.
* `FurtherTheory.CornerGeneration.adjoin_cornerArcs_of_triangle`: the reduction to one triangle.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein SLnTriangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

section Heights

variable {C : Set S} {g g' : ℝ → ℝ}

open Classical in
/-- The change of height by `g` over a part of the surface and by `g'` over the rest. -/
def splitHeight (C : Set S) (g g' : ℝ → ℝ) (p : S × ℝ) : S × ℝ :=
  (p.1, if p.1 ∈ C then g p.2 else g' p.2)

omit [ChartedSpace H S] in
/-- Near each point the change of height is one of the two. -/
theorem exists_splitHeight_eventuallyEq (hC : IsClopen C) (p : S × ℝ) (P : (ℝ → ℝ) → Prop)
    (h : P g) (h' : P g') : ∃ k, P k ∧ splitHeight C g g' =ᶠ[𝓝 p] Prod.map id k := by
  by_cases hp : p.1 ∈ C
  · exact ⟨g, h, Filter.eventually_of_mem
      ((hC.2.preimage continuous_fst).mem_nhds hp) fun q hq => Prod.ext rfl (if_pos hq)⟩
  · exact ⟨g', h', Filter.eventually_of_mem
      ((hC.compl.2.preimage continuous_fst).mem_nhds hp) fun q hq => Prod.ext rfl (if_neg hq)⟩

/-- Increasing changes of height over the parts of a surface carry webs to webs. -/
theorem isPushMap_splitHeight (hC : IsClopen C) (hg : ContDiff ℝ ∞ g) (hpos : ∀ x, 0 < deriv g x)
    (hg' : ContDiff ℝ ∞ g') (hpos' : ∀ x, 0 < deriv g' x) :
    IsPushMap I I (splitHeight C g g') := by
  have key : ∀ p : S × ℝ, ∃ k, (ContDiff ℝ ∞ k ∧ ∀ x, 0 < deriv k x) ∧
      splitHeight C g g' =ᶠ[𝓝 p] Prod.map id k := fun p =>
    exists_splitHeight_eventuallyEq hC p (fun k => ContDiff ℝ ∞ k ∧ ∀ x, 0 < deriv k x)
      ⟨hg, hpos⟩ ⟨hg', hpos'⟩
  have hsep : ∀ x y : S × ℝ, (x.1 ∈ C ↔ y.1 ∈ C) →
      (splitHeight C g g' x).2 = (splitHeight C g g' y).2 → x.2 = y.2 := fun x y hxy h => by
    by_cases hx : x.1 ∈ C
    · simp only [splitHeight, if_pos hx, if_pos (hxy.1 hx)] at h
      exact (strictMono_of_deriv_pos hpos).injective h
    · simp only [splitHeight, if_neg hx, if_neg (hxy.not.1 hx)] at h
      exact (strictMono_of_deriv_pos hpos').injective h
  have hd : ∀ p : S × ℝ, ∃ m : ℝ, 0 < m ∧ ∀ (v : E) (r : ℝ), @Eq (E × ℝ)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (splitHeight C g g') p ((v, r) : E × ℝ))
      (v, r * m) := fun p => by
    obtain ⟨k, ⟨hk, hk'⟩, he⟩ := key p
    exact ⟨deriv k p.2, hk' _, fun v r =>
      (congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L (v, r)) he.mfderiv_eq).trans
        (mfderiv_changeHeight hk p v r)⟩
  refine ⟨fun p => ?_, fun x y h => ?_, fun p => ?_, fun _ => Iff.rfl, fun p _ r hr => ?_,
    fun x y hx hy hc h => ⟨hc, hsep x y ?_ h⟩⟩
  · obtain ⟨k, ⟨hk, -⟩, he⟩ := key p
    exact (contMDiff_id.prodMap hk.contMDiff).contMDiffAt.congr_of_eventuallyEq he
  · have h1 : x.1 = y.1 := (congrArg Prod.fst h :)
    exact Prod.ext h1 (hsep x y (by rw [h1]) (congrArg Prod.snd h))
  · obtain ⟨m, hm, hd⟩ := hd p
    rintro ⟨v, r⟩ ⟨v', r'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hd v r).symm.trans (h.trans (hd v' r')))
    exact Prod.ext h1 (mul_right_cancel₀ hm.ne' h2)
  · obtain ⟨m, hm, hd⟩ := hd p
    exact ⟨r * m, mul_pos hr hm, hd 0 r⟩
  · have hsub := fun z : S => (isPreconnected_connectedComponentIn (F := I.boundary S)
      (x := z)).subset_isClopen hC
    exact ⟨fun h' => hsub x.1 ⟨x.1, mem_connectedComponentIn hx, h'⟩
        (hc ▸ mem_connectedComponentIn hy),
      fun h' => hsub y.1 ⟨y.1, mem_connectedComponentIn hy, h'⟩
        (hc ▸ mem_connectedComponentIn hx)⟩

variable [IsManifold I ∞ S]

/-- The identity carries a web to itself. -/
theorem pushWeb_eq_self {Γ : S × ℝ → S × ℝ} (h : IsPushMap I I Γ) (hΓ : Γ = id)
    (W : FramedWeb I S n) : h.pushWeb W = W := by
  subst hΓ
  have hid : tangentPairMap (J := I.prod 𝓘(ℝ, ℝ)) (J' := I.prod 𝓘(ℝ, ℝ)) (id : S × ℝ → S × ℝ) =
      id := funext fun x => tangentPair_ext rfl
    (congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L x.2.1) mfderiv_id)
    (congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L x.2.2) mfderiv_id)
  refine FramedWeb.ext ?_ (image_id _) (funext fun _ => image_id _)
  show tangentPairMap id '' W.frames = W.frames
  rw [hid, image_id]

/-- **Moving the parts of a web apart.**  A web is isotopic to one over the same points of the
surface which is above height zero over an open and closed part of the surface and below it over
the rest. -/
theorem exists_isotopic_apart (hC : IsClopen C) (W : FramedWeb I S n) :
    ∃ W' : FramedWeb I S n, W.Isotopic W' ∧ ∀ z ∈ W'.carrier, z.1 ∈ Prod.fst '' W.carrier ∧
      (z.1 ∈ C → 0 < z.2) ∧ (z.1 ∉ C → z.2 < 0) := by
  obtain ⟨hn, hn'⟩ := FramedWeb.contDiff_neg_exp_neg
  obtain ⟨hG, hG0, hG1, hGd, hGp⟩ := FramedWeb.heightPath_spec Real.contDiff_exp
    FramedWeb.deriv_exp_pos
  obtain ⟨hK, hK0, hK1, hKd, hKp⟩ := FramedWeb.heightPath_spec hn hn'
  have hpush := fun u (hu : u ∈ Icc (0 : ℝ) 1) =>
    isPushMap_splitHeight (I := I) hC (hGd u) (hGp u hu) (hKd u) (hKp u hu)
  have hfam : ∀ {K : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun p : ℝ × ℝ => K p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        fun q : ℝ × S × ℝ => (q.2.1, K q.1 q.2.2) := fun {K} h =>
    contMDiff_snd.fst.prodMk (h.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd.snd))
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => splitHeight C (FramedWeb.heightPath Real.exp q.1)
        (FramedWeb.heightPath (fun x => -Real.exp (-x)) q.1) q.2 := fun q => by
    have hcont : Continuous fun q : ℝ × S × ℝ => q.2.1 := continuous_fst.comp continuous_snd
    by_cases hq : q.2.1 ∈ C
    · exact (hfam hG).contMDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((hC.2.preimage hcont).mem_nhds hq) fun x hx => Prod.ext rfl (if_pos hx))
    · exact (hfam hK).contMDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((hC.compl.2.preimage hcont).mem_nhds hq) fun x hx => Prod.ext rfl (if_neg hx))
  have h0 := pushWeb_eq_self (hpush 0 (left_mem_Icc.2 zero_le_one))
    (funext fun p => Prod.ext rfl (by simp [splitHeight, hG0, hK0])) W
  have h1 : ((hpush 0 (left_mem_Icc.2 zero_le_one)).pushWeb W).Isotopic
      ((hpush 1 (right_mem_Icc.2 zero_le_one)).pushWeb W) :=
    isotopic_pushWeb_of_family hsmooth hpush W
  rw [h0] at h1
  refine ⟨_, h1, ?_⟩
  rw [IsPushMap.pushWeb_carrier]
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨⟨p, hp, rfl⟩, fun h => ?_, fun h => ?_⟩
  · simp only [splitHeight, hG1] at h ⊢
    rw [if_pos h]
    exact Real.exp_pos _
  · simp only [splitHeight, hK1] at h ⊢
    rw [if_neg h]
    exact neg_neg_of_pos (Real.exp_pos _)

end Heights

variable [IsManifold I ∞ S]

/-- **The class of a web as a product.**  The class of a web is the product of those of a web over
an open and closed part of the surface and one over the rest, both over points of the web. -/
theorem exists_mk_eq_mul_of_isClopen [FiniteDimensional ℝ E] (o : Manifold.Orientation I S)
    {R : Type*} [CommRing R] (v : Rˣ) {C : Set S} (hC : IsClopen C) (W : FramedWeb I S n) :
    ∃ W₁ W₂ : FramedWeb I S n,
      StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W₁ * StatedSLnSkein.mk o R v W₂ ∧
      (∀ z ∈ W₁.carrier, z.1 ∈ C) ∧ ∀ z ∈ W₂.carrier, z.1 ∉ C ∧ z.1 ∈ Prod.fst '' W.carrier := by
  obtain ⟨W', hW, hW'⟩ := exists_isotopic_apart hC W
  obtain ⟨W₁, W₂, hU, h₁, h₂⟩ := exists_isUnion_of_height_ne_zero W' fun z hz => by
    by_cases h : z.1 ∈ C
    exacts [((hW' z hz).2.1 h).ne', ((hW' z hz).2.2 h).ne]
  have hsub : W'.carrier = W₁.carrier ∪ W₂.carrier := by
    rw [FramedWeb.carrier, hU.1, image_union]
    rfl
  refine ⟨W₁, W₂, ?_, fun z hz => by_contra fun h => ?_, fun z hz => ⟨fun h => ?_, ?_⟩⟩
  · rw [StatedSLnSkein.mk_eq_of_isotopic hW]
    exact ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr
      ⟨W₁, W₂, W', hU.isStack (.refl _) (.refl _) h₁ h₂, rfl, rfl⟩))))).symm
  · exact lt_asymm (h₁ z hz) ((hW' z (hsub ▸ Or.inl hz)).2.2 h)
  · exact lt_asymm (h₂ z hz) ((hW' z (hsub ▸ Or.inr hz)).2.1 h)
  · exact (hW' z (hsub ▸ Or.inr hz)).1

section Summand

variable {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁}

/-- The inclusion of a summand carries webs, with their heights, to webs. -/
theorem isPushMap_of_isSummand (h : IsSummand o₁ o j r) :
    IsPushMap I I (Prod.map j (id : ℝ → ℝ)) where
  contMDiff := h.contMDiff.prodMap contMDiff_id
  injective := h.injective.prodMap injective_id
  injective_mfderiv x := by
    rw [mfderiv_prodMap (h.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact (injective_mfderiv_of_preserves h.preserves x.1).prodMap injective_id
  boundary_iff x := h.mem_boundary_iff
  vertical x _ r hr := ⟨r, hr, by
    rw [mfderiv_prodMap (h.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (map_zero (mfderiv I I j x.1)) rfl⟩
  separated x y hx hy hc ht := ⟨by
    have := (h.isMarkedEmbedding (I.boundary S)).component x.1 (h.boundary _ hx) y.1
      (h.boundary _ hy) hc
    rwa [h.preimage_boundary] at this, ht⟩

/-- A web over a summand is the image of its part. -/
theorem pushWeb_webPart (h : IsSummand o₁ o j r) (W : FramedWeb I S n)
    (hW : ∀ z ∈ W.carrier, z.1 ∈ range j) :
    (isPushMap_of_isSummand h).pushWeb (h.webPart W) = W := by
  have hr : ∀ z ∈ W.carrier, z ∈ range (Prod.map j (id : ℝ → ℝ)) := fun z hz => by
    obtain ⟨y, hy⟩ := hW z hz
    exact ⟨(y, z.2), Prod.ext hy rfl⟩
  refine FramedWeb.ext ?_ ?_ (funext fun k => ?_)
  · show tangentPairMap _ '' (h.webPart W).frames = W.frames
    rw [h.webPart_frames]
    refine (image_preimage_subset _ _).antisymm fun x hx => ⟨_, ?_, h.tangentPairMap_inclusion
      (hr _ ⟨x, hx, rfl⟩)⟩
    rwa [mem_preimage, h.tangentPairMap_inclusion (hr _ ⟨x, hx, rfl⟩)]
  · show _ '' (h.webPart W).vertices = W.vertices
    rw [h.webPart_vertices]
    exact image_preimage_eq_of_subset fun p hp => hr p (W.vertices_subset_carrier hp)
  · show _ '' (h.webPart W).states k = W.states k
    rw [h.webPart_states]
    exact image_preimage_eq_of_subset fun p hp => hr p (W.states_subset_carrier k hp)

/-- The image of a simple arc of a summand is a simple arc. -/
theorem isSimpleArc_pushWeb (h : IsSummand o₁ o j r) {W : FramedWeb I S₁ n} {A B : Set S₁}
    {s t : Fin n} (hW : W.IsSimpleArc A B s t) :
    ((isPushMap_of_isSummand h).pushWeb W).IsSimpleArc (j '' A) (j '' B) s t := by
  obtain ⟨γ, hp, hf, hv, hs, h0, h1, hinj, hup⟩ := hW
  have hΓ := isPushMap_of_isSummand h
  have hc : (fun i => IsPushMap.pushCurve (I' := I) (Prod.map j (id : ℝ → ℝ))
      ((Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S₁ × ℝ)) i)) = Fin.elim0 :=
    funext fun i => i.elim0
  refine ⟨IsPushMap.pushCurve (I' := I) (Prod.map j (id : ℝ → ℝ)) γ, hc ▸ hΓ.isWebParam hp, ?_, ?_,
    ?_, ⟨_, h0, rfl⟩, ⟨_, h1, rfl⟩, fun r hr r' hr' e => hinj hr hr' (h.injective e),
    fun r hr => ?_⟩
  · rw [← hc, hΓ.webFrames_push hp, ← hf]
    rfl
  · rw [hΓ.webVertices_push, ← hv]
    rfl
  · rw [hΓ.webStates_push, ← hs]
    rfl
  · obtain ⟨c, hc0, hc'⟩ := hup r hr
    refine ⟨c, hc0, ?_⟩
    show mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ)) (γ r).proj (γ r).2 = _
    rw [hc', mfderiv_prodMap (h.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    exact Prod.ext (map_zero (mfderiv I I j (γ r).proj.1)) rfl

end Summand

/-- **From one ideal triangle to disjoint ones.**  If the corner arcs generate the stated `SLₙ`
skein algebra of the model triangle, they generate the one of every surface which is cut into
triangles none of whose sides are glued. -/
theorem adjoin_cornerArcs_of_triangle {R : Type*} [CommRing R] (v : Rˣ)
    (hT : Algebra.adjoin R (cornerArcs n ModelTriangle.orientation.{0} v
      ModelTriangle.triangulation.{0}) = ⊤)
    {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Finite F]
    {τ : IdealTriangulation D F E} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) :
    Algebra.adjoin R (cornerArcs n o v τ) = ⊤ := by
  classical
  set A := Algebra.adjoin R (cornerArcs n o v τ)
  obtain ⟨χ, hχ⟩ := τ.exists_isFaceMapFamily ModelTriangle.triangulation.{0}
  obtain ⟨c, hc⟩ := τ.exists_forall_faceMap_eq_of_injective ModelTriangle.triangulation.{0} hinj
  have h := fun f => hχ.isSummand_of_injective hτ ModelTriangle.isSmooth_triangulation hinj hc f
  -- a web over one face
  have face : ∀ (f : F) (W : FramedWeb (𝓡∂ 2) D n), (∀ z ∈ W.carrier, z.1 ∈ range (χ f)) →
      StatedSLnSkein.mk o R v W ∈ A := by
    intro f W hW
    obtain ⟨φ, hφ⟩ := exists_algHom_pushWeb (n := n) (v := v) (isPushMap_of_isSummand (h f))
      (h f).contMDiff (h f).preserves
    have hle : (Algebra.adjoin R (cornerArcs n ModelTriangle.orientation.{0} v
        ModelTriangle.triangulation.{0})).map φ ≤ A := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨_, ⟨_, k, l, s, t, V, hkl, hV, rfl⟩, rfl⟩
      refine ⟨f, k, l, s, t, _, hkl, ?_, hφ V⟩
      rw [← hχ.image_edgeSet f k, ← hχ.image_edgeSet f l]
      exact isSimpleArc_pushWeb (h f) hV
    rw [← pushWeb_webPart (h f) W hW, ← hφ]
    exact hle ⟨_, hT ▸ Algebra.mem_top, rfl⟩
  -- a web over finitely many faces
  have key : ∀ (s : Finset F) (W : FramedWeb (𝓡∂ 2) D n),
      (∀ z ∈ W.carrier, ∃ f ∈ s, z.1 ∈ range (χ f)) → StatedSLnSkein.mk o R v W ∈ A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W hW
      have hc : W.carrier = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => by simpa using hW z hz
      have hf : W.frames = ∅ := image_eq_empty.1 hc
      have he : W = ∅ := FramedWeb.ext hf (subset_empty_iff.1 (hc ▸ W.vertices_subset_carrier))
        (funext (W.states_eq_empty_of_frames_eq_empty hf))
      rw [he, show StatedSLnSkein.mk o R v ∅ = 1 from
        (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)]
      exact A.one_mem
    | insert f s _ ih =>
      intro W hW
      obtain ⟨W₁, W₂, he, h₁, h₂⟩ := exists_mk_eq_mul_of_isClopen o v (h f).isClopen_range W
      rw [he]
      refine A.mul_mem (face f W₁ h₁) (ih W₂ fun z hz => ?_)
      obtain ⟨hz', y, hy, hyz⟩ := h₂ z hz
      obtain ⟨g, hg, hyg⟩ := hW y hy
      rw [hyz] at hyg
      exact ⟨g, (Finset.mem_insert.1 hg).resolve_left fun e => hz' (e ▸ hyg), hyg⟩
  have := Fintype.ofFinite F
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ Submodule.span R (range (StatedSLnSkein.mk (n := n) o R v)) :=
    StatedSLnSkein.span_range_mk (n := n) (o := o) v ▸ Submodule.mem_top
  refine (Submodule.span_le (p := Subalgebra.toSubmodule A)).2 ?_ hx
  rintro _ ⟨W, rfl⟩
  refine key Finset.univ W fun z _ => ?_
  obtain ⟨f, y, hy⟩ := τ.exists_faceMap_eq z.1
  exact ⟨f, Finset.mem_univ f, ModelTriangle.triangulation.{0}.faceMap () y, (hχ f y).trans hy⟩

end FurtherTheory.CornerGeneration

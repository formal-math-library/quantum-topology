/-
Disjoint unions of smooth principal bundles with connections.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.FurtherTheory.ChernSimons.ClopenImage
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Topology.FiberBundle.DisjointUnion

/-!
# Disjoint unions of principal bundles

The disjoint union of two principal bundles with the same group is a principal bundle over the
disjoint union of the bases. If the bases and the total spaces are smooth for different models, but
carry structures for a common one for which the identities are diffeomorphisms, then it is smooth,
and connections on the two bundles make up a connection on it. For the total spaces the product of
a common model of the bases with that of the group is such a common model.

## Main definitions and results

* `FurtherTheory.exists_chartedSpace_total`: charts of the total space in the product model.
* `FurtherTheory.exists_sumConnection`: the disjoint union of two connections.
-/

open Bundle MulOpposite Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

section Charts

variable {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]

/-- Charts that are smooth both ways make up a structure for which the identity is a
diffeomorphism. -/
theorem exists_chartedSpace (h : ∀ p : Y, ∃ c : OpenPartialHomeomorph Y H', p ∈ c.source ∧
    ContMDiffOn I J ∞ c c.source ∧ ContMDiffOn J I ∞ c.symm c.target) :
    ∃ cs : ChartedSpace H' Y,
      letI := cs
      IsManifold J ∞ Y ∧ ContMDiff I J ∞ (id : Y → Y) ∧ ContMDiff J I ∞ (id : Y → Y) := by
  choose c hpc hc hc' using h
  let cs : ChartedSpace H' Y :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hpc
      chart_mem_atlas := fun p => mem_range_self p }
  refine ⟨cs, ?_⟩
  let _ := cs
  have hman : IsManifold J ∞ Y := by
    refine isManifold_of_contDiffOn J ∞ Y ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ContMDiffOn.contDiffOn (J.contMDiff.comp_contMDiffOn ?_)
    exact ((hc b).comp ((hc' a).mono inter_subset_left) fun w hw => hw.2).comp
      (J.contMDiffOn_symm.mono inter_subset_right) fun z hz => hz.1
  refine ⟨hman, fun p => ?_, fun p => ?_⟩
  · exact (((contMDiffOn_chart_symm (I := J) (x := p)).contMDiffAt
      ((c p).open_target.mem_nhds ((c p).map_source (hpc p)))).comp p
      ((hc p).contMDiffAt ((c p).open_source.mem_nhds (hpc p)))).congr_of_eventuallyEq
      (((c p).eventually_left_inverse (hpc p)).mono fun q hq => hq.symm)
  · exact (((hc' p).contMDiffAt ((c p).open_target.mem_nhds ((c p).map_source (hpc p)))).comp p
      ((contMDiffOn_chart (I := J) (x := p)).contMDiffAt
        ((c p).open_source.mem_nhds (hpc p)))).congr_of_eventuallyEq
      (((c p).eventually_left_inverse (hpc p)).mono fun q hq => hq.symm)

end Charts

section Total

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EB HB EJ HJ EP HP : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [TopologicalSpace HJ]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IB : ModelWithCorners ℝ EB HB} {J : ModelWithCorners ℝ EJ HJ} {IP : ModelWithCorners ℝ EP HP}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [ChartedSpace HJ B]
  [IsManifold IB ∞ B] [IsManifold J ∞ B]
  {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]

/-- The total space of a smooth principal bundle has charts in the product of any model of the base
and the model of the group. -/
theorem exists_chartedSpace_total (hP : P.IsSmooth IB I IP) (h : ContMDiff IB J ∞ (id : B → B))
    (h' : ContMDiff J IB ∞ (id : B → B)) :
    ∃ cs : ChartedSpace (ModelProd HJ H) P.E,
      letI := cs
      IsManifold (J.prod I) ∞ P.E ∧ ContMDiff IP (J.prod I) ∞ (id : P.E → P.E) ∧
        ContMDiff (J.prod I) IP ∞ (id : P.E → P.E) := by
  have : IsManifold I ∞ G := inferInstance
  refine exists_chartedSpace fun p => ?_
  obtain ⟨e, hb, -, he, he'⟩ := hP.exists_trivialization (P.proj p)
  refine ⟨e.toOpenPartialHomeomorph.trans (chartAt (ModelProd HJ H) (e p)),
    ⟨e.mem_source.2 hb, mem_chart_source (ModelProd HJ H) (e p)⟩, ?_, ?_⟩
  · exact (contMDiffOn_chart (I := J.prod I) (x := e p)).comp
      (((h.prodMap contMDiff_id).comp_contMDiffOn he).mono inter_subset_left) fun q hq => hq.2
  · exact he'.comp ((h'.prodMap contMDiff_id).comp_contMDiffOn
      ((contMDiffOn_chart_symm (I := J.prod I) (x := e p)).mono inter_subset_left)) fun q hq => hq.2

end Total

section Piece

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EB HB EP HP EY HY EQ HQ : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IB : ModelWithCorners ℝ EB HB} {IP : ModelWithCorners ℝ EP HP}
  {IY : ModelWithCorners ℝ EY HY} {IQ : ModelWithCorners ℝ EQ HQ}
  {B Y : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
  {f : Q.E → P.E} (hf : IsLocalDiffeomorph IQ IP ∞ f) (hfg : ∀ (g : G) q, f (op g • q) = op g • f q)

include hf hfg

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] [LieGroup I ∞ G] in
/-- The action on a bundle is smooth over a part of the total space where it is that of a smooth
bundle. -/
theorem contMDiffAt_smul
    (h : ContMDiff (IQ.prod I) IQ ∞ fun x : Q.E × G => op x.2 • x.1) (q : Q.E) (g : G) :
    ContMDiffAt (IP.prod I) IP ∞ (fun x : P.E × G => op x.2 • x.1) (f q, g) := by
  have hfi : IsLocalDiffeomorph (IQ.prod I) (IP.prod I) ∞ (Prod.map f (id : G → G)) :=
    hf.prodMap (Diffeomorph.refl I G ∞).isLocalDiffeomorph
  exact (hfi (q, g)).contMDiffAt_comp_iff.1 ((hf.contMDiff.comp h).contMDiffAt.congr_of_eventuallyEq
    (.of_forall fun x => (hfg _ _).symm))

/-- A one-form on the total space of a bundle has the properties of a connection on a part where it
is one. -/
theorem isConnection_at (hQ : Q.IsSmooth IY I IQ)
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} (hA : Q.IsConnection I IQ hQ A)
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ∀ q, Θ (f q) ∘L mfderiv IQ IP f q = A q) {r : P.E → Q.E} (hr : ContMDiff IP IQ ∞ r)
    (hrf : ∀ q, r (f q) = q) (q : Q.E) :
    (∀ w, ContMDiffAt IP.tangent 𝓘(ℝ, E) ∞
        (fun v : TangentBundle IP P.E => @id E (Θ v.1 v.2)) ⟨f q, w⟩) ∧
      (∀ (g : G) (w : TangentSpace IP (f q)),
        Θ (op g • f q) (mfderiv IP IP (fun p : P.E => op g • p) (f q) w) =
          LieGroup.adjoint I G g⁻¹ (Θ (f q) w)) ∧
      ∀ ξ : GroupLieAlgebra I G, Θ (f q) (mfderiv I IP (fun a : G => op a • f q) 1 ξ) = ξ := by
  have hfd : MDifferentiable IQ IP f := hf.contMDiff.mdifferentiable (by simp)
  have hb : ∀ q', Bijective (mfderiv IQ IP f q') := fun q' =>
    (hf.mfderivToContinuousLinearEquiv (by simp) q').bijective
  have hval : ∀ q' (u : TangentSpace IQ q'), Θ (f q') (mfderiv IQ IP f q' u) = A q' u :=
    fun q' u => congrArg (fun L : EQ →L[ℝ] E => L u) (hΘ q')
  refine ⟨fun w => ?_, fun g w => ?_, fun ξ => ?_⟩
  · have h := hA.contMDiff.comp (hr.contMDiff_tangentMap (m := ∞) le_rfl)
    refine (h ⟨f q, w⟩).congr_of_eventuallyEq ?_
    have hopen : ∀ᶠ v : TangentBundle IP P.E in 𝓝 ⟨f q, w⟩, v.1 ∈ range f :=
      (FiberBundle.continuous_proj EP (TangentSpace IP : P.E → Type)).continuousAt.eventually
        (hf.isOpen_range.mem_nhds (mem_range_self q))
    filter_upwards [hopen]
    rintro ⟨_, v⟩ ⟨q', rfl⟩
    obtain ⟨u, rfl⟩ := (hb q').2 v
    have e := mfderiv_comp_apply q' (g := r) (f := f) (hr.mdifferentiableAt (by simp)) (hfd q') u
    rw [show r ∘ f = id from funext hrf, mfderiv_id] at e
    exact (hval q' u).trans ((congrArg (fun c : EQ => (A q' c : E)) e).trans
      (PrincipalBundle.form_apply_congr A (hrf q').symm _))
  · obtain ⟨v, rfl⟩ := (hb q).2 w
    have e1 := mfderiv_comp_apply q (g := f) (f := fun q : Q.E => op g • q) (hfd _)
      ((hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) v
    have e2 := mfderiv_comp_apply q (g := fun p : P.E => op g • p) (f := f)
      (((contMDiffAt_smul hf hfg hQ.contMDiff_smul q g).comp (f q)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)) (hfd q) v
    rw [show (f ∘ fun q : Q.E => op g • q) = (fun p : P.E => op g • p) ∘ f from
      funext fun q => hfg g q] at e1
    refine ((congrArg (fun c : EP => (Θ (op g • f q) c : E)) (e2.symm.trans e1)).trans
      (PrincipalBundle.form_apply_congr Θ (hfg g q).symm _)).trans ((hval _ _).trans
        ((hA.equivariant g q v).trans (congrArg _ (hval q v).symm)))
  · have e := mfderiv_comp_apply_of_eq (g := f) (f := fun a : G => op a • q) 1 (hfd q)
      ((hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)) (by simp) ξ
    rw [show (f ∘ fun a : G => op a • q) = fun a : G => op a • f q from
      funext fun a => hfg a q] at e
    exact (congrArg (fun c : EP => (Θ (f q) c : E)) e).trans ((hval q _).trans (hA.vertical q ξ))

variable {φ : Y → B} (hφ : IsLocalDiffeomorph IY IB ∞ φ)

include hφ

omit [LieGroup I ∞ G] [IsManifold IB ∞ B] [IsManifold IP ∞ P.E] in
/-- A bundle is smooth over a part of its base over which it is a smooth bundle. -/
theorem isSmooth_at (hQ : Q.IsSmooth IY I IQ) (hfi : Injective f) (hφi : Injective φ)
    (h : ∀ q, P.proj (f q) = φ (Q.proj q)) (hr : ∀ p y, P.proj p = φ y → p ∈ range f) (q : Q.E) :
    ContMDiffAt IP IB ∞ P.proj (f q) ∧
      ∃ e : Trivialization G P.proj, P.proj (f q) ∈ e.baseSet ∧
        (∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) ∧
        ContMDiffOn IP (IB.prod I) ∞ e e.source ∧
        ContMDiffOn (IB.prod I) IP ∞ e.toOpenPartialHomeomorph.symm e.target := by
  have : Nonempty Q.E := ⟨q⟩
  refine ⟨(hf q).contMDiffAt_comp_iff.1 ((hφ.contMDiff.comp hQ.contMDiff_proj).contMDiffAt
    |>.congr_of_eventuallyEq (.of_forall h)), ?_⟩
  obtain ⟨e, hq, he, hes, het⟩ := hQ.exists_trivialization (Q.proj q)
  have hι : IsLocalDiffeomorph (IY.prod I) (IB.prod I) ∞ (Prod.map φ (id : G → G)) :=
    hφ.prodMap (Diffeomorph.refl I G ∞).isLocalDiffeomorph
  obtain ⟨e', h1, h2, h3, h4, h5⟩ := exists_trivialization_extend
    (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hfi)
    (hφ.isLocalHomeomorph.isOpenEmbedding_of_injective hφi) h hr e
  refine ⟨e', ?_, ?_, ?_, ?_⟩
  · rw [h, h1]
    exact mem_image_of_mem _ hq
  · rw [h2]
    rintro _ ⟨p, hp, rfl⟩ g
    rw [← hfg, h4, h4]
    exact he p hp g
  · rw [h2]
    rintro _ ⟨p, hp, rfl⟩
    exact ((hf p).contMDiffAt_comp_iff.1 ((hι.contMDiff.contMDiffAt.comp p
      (hes.contMDiffAt (e.open_source.mem_nhds hp))).congr_of_eventuallyEq
        (.of_forall h4))).contMDiffWithinAt
  · rw [h3]
    rintro _ ⟨z, hz, rfl⟩
    exact ((hι z).contMDiffAt_comp_iff.1 ((hf.contMDiff.contMDiffAt.comp z
      (het.contMDiffAt (e.open_target.mem_nhds hz))).congr_of_eventuallyEq
        (.of_forall h5))).contMDiffWithinAt

end Piece

section SumConnection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- A space with two structures for which the identity is a diffeomorphism is an open part of its
disjoint unions. -/
theorem isLocalDiffeomorph_inl_inr_of_id {E₁ H₁ E₂ H₂ EJ HJ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [TopologicalSpace HJ]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂} {J : ModelWithCorners ℝ EJ HJ}
    {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace H₁ M]
    [ChartedSpace H₂ M'] [ChartedSpace HJ M] [ChartedSpace HJ M']
    (h : ContMDiff I₁ J ∞ (id : M → M)) (h' : ContMDiff J I₁ ∞ (id : M → M))
    (k : ContMDiff I₂ J ∞ (id : M' → M')) (k' : ContMDiff J I₂ ∞ (id : M' → M')) :
    IsLocalDiffeomorph I₁ J ∞ (Sum.inl : M → M ⊕ M') ∧
      IsLocalDiffeomorph I₂ J ∞ (Sum.inr : M' → M ⊕ M') := by
  let Φ : M ≃ₘ⟮I₁, J⟯ M := ⟨Equiv.refl M, h, h'⟩
  let Ψ : M' ≃ₘ⟮I₂, J⟯ M' := ⟨Equiv.refl M', k, k'⟩
  exact ⟨fun x => (Φ.isLocalDiffeomorph x).comp J (M ⊕ M') (isLocalDiffeomorph_inl_inr.1 x),
    fun x => (Ψ.isLocalDiffeomorph x).comp J (M ⊕ M') (isLocalDiffeomorph_inl_inr.2 x)⟩

variable {EB HB EB' HB' EJ HJ EP HP EP' HP' EK HK : Type}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [TopologicalSpace HJ]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IB : ModelWithCorners ℝ EB HB} {IB' : ModelWithCorners ℝ EB' HB'}
  {J : ModelWithCorners ℝ EJ HJ} {IP : ModelWithCorners ℝ EP HP} {IP' : ModelWithCorners ℝ EP' HP'}
  {K : ModelWithCorners ℝ EK HK}
  {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] [ChartedSpace HB B]
  [ChartedSpace HB' B'] [IsManifold IB ∞ B] [IsManifold IB' ∞ B']
  [ChartedSpace HJ B] [ChartedSpace HJ B'] [IsManifold J ∞ B] [IsManifold J ∞ B']
  {P : PrincipalBundle.{0} G B} {P' : PrincipalBundle.{0} G B'} [ChartedSpace HP P.E]
  [ChartedSpace HP' P'.E] [IsManifold IP ∞ P.E] [IsManifold IP' ∞ P'.E]
  [ChartedSpace HK P.E] [ChartedSpace HK P'.E] [IsManifold K ∞ P.E] [IsManifold K ∞ P'.E]

/-- The disjoint union of two smooth principal bundles with connections, over structures for which
the identities are diffeomorphisms, is one. -/
theorem exists_sumConnection (hP : P.IsSmooth IB I IP) (hP' : P'.IsSmooth IB' I IP')
    (h : ContMDiff IB J ∞ (id : B → B)) (h' : ContMDiff J IB ∞ (id : B → B))
    (k : ContMDiff IB' J ∞ (id : B' → B')) (k' : ContMDiff J IB' ∞ (id : B' → B'))
    (l : ContMDiff IP K ∞ (id : P.E → P.E)) (l' : ContMDiff K IP ∞ (id : P.E → P.E))
    (m : ContMDiff IP' K ∞ (id : P'.E → P'.E)) (m' : ContMDiff K IP' ∞ (id : P'.E → P'.E))
    {A : ∀ q : P.E, TangentSpace IP q →L[ℝ] GroupLieAlgebra I G} (hA : P.IsConnection I IP hP A)
    {A' : ∀ q : P'.E, TangentSpace IP' q →L[ℝ] GroupLieAlgebra I G}
    (hA' : P'.IsConnection I IP' hP' A') :
    ∃ (hS : (sumBundle P P').IsSmooth J I K)
      (Θ : ∀ q : (sumBundle P P').E, TangentSpace K q →L[ℝ] GroupLieAlgebra I G),
      (sumBundle P P').IsConnection I K hS Θ ∧
        Sum.inl ∈ PrincipalBundle.connectionMaps Θ A ∧
        Sum.inr ∈ PrincipalBundle.connectionMaps Θ A' := by
  obtain ⟨b, b'⟩ := isLocalDiffeomorph_inl_inr_of_id h h' k k'
  obtain ⟨t, t'⟩ := isLocalDiffeomorph_inl_inr_of_id l l' m m'
  have hl := fun q => isSmooth_at (P := sumBundle P P') t (fun _ _ => rfl) b hP Sum.inl_injective
    Sum.inl_injective (fun _ => rfl) (by rintro (p | p) y hp <;> simp at hp ⊢) q
  have hr := fun q => isSmooth_at (P := sumBundle P P') t' (fun _ _ => rfl) b' hP' Sum.inr_injective
    Sum.inr_injective (fun _ => rfl) (by rintro (p | p) y hp <;> simp at hp ⊢) q
  have hS : (sumBundle P P').IsSmooth J I K := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (q | q)
      exacts [(hl q).1, (hr q).1]
    · rintro (y | y)
      · obtain ⟨q, rfl⟩ := P.surjective_proj y
        exact (hl q).2
      · obtain ⟨q, rfl⟩ := P'.surjective_proj y
        exact (hr q).2
    · rintro ⟨q | q, g⟩
      · exact contMDiffAt_smul (P := sumBundle P P') t (fun _ _ => rfl) hP.contMDiff_smul q g
      · exact contMDiffAt_smul (P := sumBundle P P') t' (fun _ _ => rfl) hP'.contMDiff_smul q g
  have hc : ∀ q : P.E, ContMDiff K IP ∞ (Sum.elim id fun _ => q : P.E ⊕ P'.E → P.E) := fun q =>
    l'.sumElim contMDiff_const
  have hc' : ∀ q : P'.E, ContMDiff K IP' ∞ (Sum.elim (fun _ => q) id : P.E ⊕ P'.E → P'.E) :=
    fun q => contMDiff_const.sumElim m'
  let Θ : ∀ q : (sumBundle P P').E, TangentSpace K q →L[ℝ] GroupLieAlgebra I G
    | .inl q => A q ∘L mfderiv K IP (Sum.elim id fun _ => q : P.E ⊕ P'.E → P.E) (.inl q)
    | .inr q => A' q ∘L mfderiv K IP' (Sum.elim (fun _ => q) id : P.E ⊕ P'.E → P'.E) (.inr q)
  have hΘ : ∀ q, Θ (.inl q) ∘L mfderiv IP K (Sum.inl : P.E → P.E ⊕ P'.E) q = A q := fun q => by
    have e := mfderiv_comp q ((hc q).mdifferentiableAt (x := .inl q) (by simp))
      (t.contMDiff.mdifferentiableAt (by simp))
    rw [Sum.elim_comp_inl, mfderiv_id] at e
    exact (congrArg (fun L : EP →L[ℝ] EP => (A q : EP →L[ℝ] E) ∘L L) e.symm).trans
      (ContinuousLinearMap.comp_id _)
  have hΘ' : ∀ q, Θ (.inr q) ∘L mfderiv IP' K (Sum.inr : P'.E → P.E ⊕ P'.E) q = A' q := fun q => by
    have e := mfderiv_comp q ((hc' q).mdifferentiableAt (x := .inr q) (by simp))
      (t'.contMDiff.mdifferentiableAt (by simp))
    rw [Sum.elim_comp_inr, mfderiv_id] at e
    exact (congrArg (fun L : EP' →L[ℝ] EP' => (A' q : EP' →L[ℝ] E) ∘L L) e.symm).trans
      (ContinuousLinearMap.comp_id _)
  refine ⟨hS, Θ, ⟨?_, ?_, ?_⟩, ⟨t.contMDiff, fun _ _ => rfl, hΘ⟩,
    ⟨t'.contMDiff, fun _ _ => rfl, hΘ'⟩⟩
  · rintro ⟨q | q, v⟩
    · exact (isConnection_at (P := sumBundle P P') t (fun _ _ => rfl) hP hA hΘ (hc q)
        (fun _ => rfl) q).1 v
    · exact (isConnection_at (P := sumBundle P P') t' (fun _ _ => rfl) hP' hA' hΘ' (hc' q)
        (fun _ => rfl) q).1 v
  · rintro g (q | q) v
    · exact (isConnection_at (P := sumBundle P P') t (fun _ _ => rfl) hP hA hΘ (hc q)
        (fun _ => rfl) q).2.1 g v
    · exact (isConnection_at (P := sumBundle P P') t' (fun _ _ => rfl) hP' hA' hΘ' (hc' q)
        (fun _ => rfl) q).2.1 g v
  · rintro (q | q) ξ
    · exact (isConnection_at (P := sumBundle P P') t (fun _ _ => rfl) hP hA hΘ (hc q)
        (fun _ => rfl) q).2.2 ξ
    · exact (isConnection_at (P := sumBundle P P') t' (fun _ _ => rfl) hP' hA' hΘ' (hc' q)
        (fun _ => rfl) q).2.2 ξ

end SumConnection

end FurtherTheory

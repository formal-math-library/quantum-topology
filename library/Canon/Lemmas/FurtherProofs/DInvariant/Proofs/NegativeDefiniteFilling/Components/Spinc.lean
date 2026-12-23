import Canon.Lemmas.FactorizationHomology.FramingOpens
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Components.Form
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.Lemmas

/-!
# Restriction of `Spin^c` structures to a clopen piece

An almost complex pair restricts to an open and closed piece, homologous pairs to homologous ones,
as an arc or circle lies inside or outside the piece.  Chern classes, their rational images and
restrictions to boundary components lying in the piece restrict with them.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.piece`: the restriction of a pair.
* `FurtherProofs.DInvariant.FloerAnalysis.SpinCStructure.piece`: the restriction of a structure.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.IsChernSquare.exists_sum_pieces`: squares of Chern
  classes add up.
* `FurtherProofs.DInvariant.FloerAnalysis.RestrictsTo.piece`: restrictions to boundary components.
  -/

open scoped Manifold ContDiff Bundle Topology

open Set TopologicalSpace AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A field of vectors along a map into an open subset is continuous into the tangent bundle of
the subset when it is into that of the manifold. -/
theorem continuousWithinAt_tangentBundle_piece {T : Type*} [TopologicalSpace T] {U : Opens M}
    {p : T → U} {w : T → E} {s : Set T} {t₀ : T} (hp : ContinuousWithinAt p s t₀)
    (hw : ContinuousWithinAt (fun t => (⟨(p t : M), w t⟩ : TangentBundle I M)) s t₀) :
    ContinuousWithinAt (fun t => (⟨p t, w t⟩ : TangentBundle I U)) s t₀ := by
  refine (FiberBundle.continuousWithinAt_totalSpace E _).2 ⟨hp, ?_⟩
  have hco : ∀ t, tangentCoordChange I (p t : M) (p t₀ : M) (p t : M) (w t) =
      tangentCoordChange I (p t) (p t₀) (p t) (w t) := fun t =>
    (DFunLike.congr_fun (tangentCoordChange_opens U (p t) (p t₀)) (w t)).symm
  exact ((FiberBundle.continuousWithinAt_totalSpace E _).1 hw).2.congr (fun t _ => (hco t).symm)
    (hco t₀).symm

end FurtherProofs.DInvariant.Manifold

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- A family of almost complex structures restricts to an open subset. -/
theorem IsAlmostComplexFamilyOn.piece {W : Set X}
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (h : IsAlmostComplexFamilyOn oX W H) (U : Opens X) :
    IsAlmostComplexFamilyOn (oX.restrictOpens U) (Subtype.val ⁻¹' W)
      fun t x => H t (x : X) := by
  refine ⟨fun p hp => ?_, fun t ht x hx => h.2 t ht x hx⟩
  refine Manifold.continuousWithinAt_tangentBundle_piece
    (p := fun q : ℝ × TangentBundle (𝓡∂ 4) U => q.2.1)
    (w := fun q => H q.1 (q.2.1 : X) q.2.2) ?_ ?_
  · exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) (M := U))).comp continuous_snd).continuousWithinAt
  · exact ContinuousWithinAt.comp
      (f := fun q : ℝ × TangentBundle (𝓡∂ 4) U =>
        (q.1, (⟨(q.2.1 : X), q.2.2⟩ : TangentBundle (𝓡∂ 4) X)))
      (h.1 (p.1, ⟨(p.2.1 : X), p.2.2⟩) ⟨hp.1, hp.2⟩)
      (continuous_fst.prodMk ((FactorizationHomology.continuous_tangentBundle_opens_val U).comp
        continuous_snd)).continuousWithinAt
      (fun q hq => ⟨hq.1, hq.2⟩)

open Classical in
/-- The restriction of an almost complex pair to an open subset. -/
def AlmostComplexPair.piece (S : AlmostComplexPair oX) (U : Opens X) :
    AlmostComplexPair (oX.restrictOpens U) where
  punctures := S.punctures.subtype (· ∈ U)
  isInterior p hp := ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
    (S.isInterior _ (Finset.mem_subtype.1 hp))
  J x := S.J (x : X)
  eq_zero p hp := S.eq_zero _ (Finset.mem_subtype.1 hp)
  isAlmostComplex := by
    have h := S.isAlmostComplex.piece U
    have he : ((S.punctures.subtype (· ∈ U) : Finset U) : Set U)ᶜ =
        Subtype.val ⁻¹' (S.punctures : Set X)ᶜ := by
      ext x
      simp
    rw [he]
    exact h

/-- The punctures of the restriction. -/
theorem AlmostComplexPair.mem_punctures_piece (S : AlmostComplexPair oX) {U : Opens X} {x : U} :
    x ∈ (S.piece U).punctures ↔ (x : X) ∈ S.punctures := by
  classical
  exact Finset.mem_subtype

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- A compact one-manifold meets an open and closed subset in a compact one-manifold. -/
theorem IsEmbeddedOneManifold.piece {C : Set X} (hC : IsEmbeddedOneManifold C) {U : Opens X}
    (hU : IsClopen (U : Set X)) : IsEmbeddedOneManifold (Subtype.val ⁻¹' C : Set U) := by
  classical
  obtain ⟨m, n, a, c, ha, hc, hai, hci, hemb, rfl⟩ := hC
  have hA : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, a i s ∈ U → a i s' ∈ U :=
    fun i s hs s' hs' h => (isPreconnected_Icc.image _ (ha i).1.continuousOn).subset_isClopen hU
      ⟨a i s, mem_image_of_mem _ hs, h⟩ (mem_image_of_mem _ hs')
  have hCc : ∀ i z z', c i z ∈ U → c i z' ∈ U := fun i z z' h =>
    (isPreconnected_range (hc i).1.continuous).subset_isClopen hU
      ⟨c i z, mem_range_self z, h⟩ (mem_range_self z')
  let P := {i : Fin m // a i 0 ∈ U}
  let Q := {i : Fin n // c i 1 ∈ U}
  let eP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let eQ : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let a' : Fin (Fintype.card P) → ℝ → U := fun k s =>
    if h : a (eP k).1 s ∈ U then ⟨_, h⟩ else ⟨_, (eP k).2⟩
  let c' : Fin (Fintype.card Q) → Circle → U := fun k z =>
    ⟨c (eQ k).1 z, hCc _ 1 z (eQ k).2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha' : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, (a' k s : X) = a (eP k).1 s := fun k s hs => by
    simp only [a', dif_pos (hA _ 0 h0 s hs (eP k).2)]
  have hc' : ∀ k, (fun z => (c' k z : X)) = c (eQ k).1 := fun _ => rfl
  refine ⟨_, _, a', c', fun k => ⟨fun s hs => ?_, fun s hs => ?_⟩, fun k => ⟨?_, fun z => ?_⟩,
    fun k s hs => ?_, fun k z => ?_, ?_, ?_⟩
  · exact (ContMDiffWithinAt.subtypeVal_comp_iff U (a' k) _ s).1
      (((ha (eP k).1).1 s hs).congr (fun s' hs' => ha' k s' hs') (ha' k s hs))
  · have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) (a' k) (Icc 0 1) s :=
      ((ContMDiffWithinAt.subtypeVal_comp_iff U (a' k) _ s).1
        (((ha (eP k).1).1 s hs).congr (fun s' hs' => ha' k s' hs')
          (ha' k s hs))).mdifferentiableWithinAt (by simp)
    have hval : HasMFDerivAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → X) (a' k s)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) Subtype.val (a' k s)) :=
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) (a (eP k).1) (Icc 0 1) s
        ((mfderiv (𝓡∂ 4) (𝓡∂ 4) Subtype.val (a' k s)).comp
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (a' k) (Icc 0 1) s)) :=
      (HasMFDerivAt.comp_hasMFDerivWithinAt s hval hd.hasMFDerivWithinAt).congr_mono
        (fun q hq => (ha' k q hq).symm) (ha' k s hs).symm subset_rfl
    have hinj := (ha (eP k).1).2 s hs
    rw [h1.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn s hs)] at hinj
    intro v w hvw
    exact hinj (congrArg (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → X) (a' k s)) hvw)
  · exact fun z => (ContMDiffWithinAt.subtypeVal_comp_iff U (c' k) _ z).1 ((hc (eQ k).1).1 z)
  · have hd : MDifferentiableAt (𝓡 1) (𝓡∂ 4) (c' k) z :=
      ((ContMDiffWithinAt.subtypeVal_comp_iff U (c' k) _ z).1
        ((hc (eQ k).1).1 z)).mdifferentiableWithinAt (by simp)
    have hcomp := mfderiv_comp z
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (I := 𝓡∂ 4) one_ne_zero) hd
    have hinj := (hc (eQ k).1).2 z
    rw [show c (eQ k).1 = Subtype.val ∘ c' k from rfl, hcomp] at hinj
    intro v w hvw
    exact hinj (congrArg (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → X) (c' k z)) hvw)
  · refine ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 ?_
    rw [ha' k s (Ioo_subset_Icc_self hs)]
    exact hai _ s hs
  · exact ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hci _ z)
  · let kP : Fin (Fintype.card P) × Icc (0 : ℝ) 1 → Fin m × Icc (0 : ℝ) 1 :=
      Prod.map (fun k => (eP k).1) id
    let kQ : Fin (Fintype.card Q) × Circle → Fin n × Circle := Prod.map (fun k => (eQ k).1) id
    have hk : Topology.IsEmbedding (Sum.map kP kQ) :=
      (((continuous_of_discreteTopology.prodMap continuous_id).sumMap
        (continuous_of_discreteTopology.prodMap continuous_id)).isClosedEmbedding
        (((Subtype.val_injective.comp eP.injective).prodMap Function.injective_id).sumMap
          ((Subtype.val_injective.comp eQ.injective).prodMap
            Function.injective_id))).isEmbedding
    have hcomp := hemb.comp hk
    have he : (Subtype.val ∘ Sum.elim (fun p : Fin (Fintype.card P) × Icc (0 : ℝ) 1 => a' p.1 p.2)
        fun p : Fin (Fintype.card Q) × Circle => c' p.1 p.2) =
        Sum.elim (fun p : Fin m × Icc (0 : ℝ) 1 => a p.1 p.2)
          (fun p : Fin n × Circle => c p.1 p.2) ∘ Sum.map kP kQ := by
      funext p
      rcases p with ⟨k, s⟩ | ⟨k, z⟩
      · exact ha' k s.1 s.2
      · rfl
    exact (Topology.IsEmbedding.subtypeVal.of_comp_iff).1 (he ▸ hcomp)
  · ext x
    constructor
    · rintro ⟨⟨i, s⟩ | ⟨i, z⟩, hx⟩
      · have hmem : a i s ∈ U := by rw [show a i s = (x : X) from hx]; exact x.2
        refine ⟨Sum.inl (eP.symm ⟨i, hA i s s.2 0 h0 hmem⟩, s), Subtype.ext ?_⟩
        rw [Sum.elim_inl, ha' _ s.1 s.2, Equiv.apply_symm_apply]
        exact hx
      · have hmem : c i z ∈ U := by rw [show c i z = (x : X) from hx]; exact x.2
        refine ⟨Sum.inr (eQ.symm ⟨i, hCc i z 1 hmem⟩, z), Subtype.ext ?_⟩
        change c (eQ (eQ.symm _)).1 z = _
        rw [Equiv.apply_symm_apply]
        exact hx
    · rintro ⟨⟨k, s⟩ | ⟨k, z⟩, rfl⟩
      · exact ⟨Sum.inl ((eP k).1, s), (ha' k s.1 s.2).symm⟩
      · exact ⟨Sum.inr ((eQ k).1, z), rfl⟩

/-- Homologous pairs restrict to homologous pairs. -/
theorem AlmostComplexPair.Homologous.piece {S S' : AlmostComplexPair oX} (h : S.Homologous S')
    {U : Opens X} (hU : IsClopen (U : Set X)) : (S.piece U).Homologous (S'.piece U) := by
  obtain ⟨C, H, hC, hP, hH, hends⟩ := h
  refine ⟨Subtype.val ⁻¹' C, fun t x => H t (x : X), hC.piece hU, ?_, hH.piece U,
    fun x hx => hends x hx⟩
  rintro x (hx | hx)
  · exact hP (Or.inl (S.mem_punctures_piece.1 hx))
  · exact hP (Or.inr (S'.mem_punctures_piece.1 hx))

/-- The restriction of a `Spin^c` structure to an open and closed subset. -/
def SpinCStructure.piece (s : SpinCStructure oX) {U : Opens X} (hU : IsClopen (U : Set X)) :
    SpinCStructure (oX.restrictOpens U) :=
  Quot.lift (fun S => (S.piece U).spinC) (fun _ _ h => Quot.sound (h.piece hU)) s

/-- The pairs of vectors of an open subset, as pairs of vectors of the manifold. -/
def AlmostComplexPair.pairsPiece (S : AlmostComplexPair oX) (U : Opens X) :
    C((S.piece U).Pairs, S.Pairs) :=
  ⟨fun p => ⟨⟨(p.1.proj : X), p.1.2⟩, fun h => p.2 (S.mem_punctures_piece.2 h)⟩, by
    refine Continuous.subtype_mk ?_ _
    rw [(FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type)).continuous_iff]
    have hd := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : U → Type) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : U → Type)).continuous
    exact ((FactorizationHomology.continuous_tangentBundle_opens_val U).comp
        (continuous_fst.comp (hd.comp continuous_subtype_val))).prodMk
      ((FactorizationHomology.continuous_tangentBundle_opens_val U).comp
        (continuous_snd.comp (hd.comp continuous_subtype_val)))⟩

/-- Two successive pull-backs of relative classes are the pull-back along the composite. -/
theorem relativeCohomology_map_map {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    [Module R A] {T T' T'' : Type} [TopologicalSpace T] [TopologicalSpace T']
    [TopologicalSpace T''] {S₀ : Set T} {S₁ : Set T'} {S₂ : Set T''} (n : ℕ) (f : C(T, T'))
    (g : C(T', T'')) (hf : MapsTo f S₀ S₁) (hg : MapsTo g S₁ S₂)
    (c : relativeCohomology R T'' A S₂ n) :
    relativeCohomology.map R A n f hf (relativeCohomology.map R A n g hg c) =
      relativeCohomology.map R A n (g.comp f) (hg.comp hf) c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- A first Chern class restricts to one of the restricted pair. -/
theorem AlmostComplexPair.IsChernClass.piece {S : AlmostComplexPair oX}
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (h : S.IsChernClass c) (U : Opens X) :
    (S.piece U).IsChernClass
      (relativeCohomology.map ℤ ℤ 2 (opensInclusion U) (mapsTo_empty _ _) c) := by
  obtain ⟨τ, hτ, hc⟩ := h
  have hm : MapsTo (S.pairsPiece U) (S.piece U).independentPairs S.independentPairs :=
    fun _ hp => hp
  refine ⟨relativeCohomology.map ℤ ℤ 2 (S.pairsPiece U) hm τ, fun x hx φ hφ => ?_, ?_⟩
  · rw [relativeCohomology_map_map]
    exact hτ (x : X) (fun h' => hx (S.mem_punctures_piece.2 h')) φ hφ
  · let g : C(↥((S.piece U).punctures : Set U)ᶜ, ↥(S.punctures : Set X)ᶜ) :=
      ⟨fun x => ⟨(x.1 : X), fun h' => x.2 (S.mem_punctures_piece.2 h')⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have h2 := congrArg (relativeCohomology.map ℤ ℤ 2 g (mapsTo_empty _ (∅ : Set _))) hc
    rw [relativeCohomology_map_map, relativeCohomology_map_map] at h2
    rw [relativeCohomology_map_map, relativeCohomology_map_map]
    exact h2

omit [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- A rational image restricts to a rational image. -/
theorem IsRationalImage.piece {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2}
    {c' : relativeCohomology ℚ X ℚ (∅ : Set X) 2} (h : IsRationalImage c c') (U : Opens X) :
    IsRationalImage (relativeCohomology.map ℤ ℤ 2 (opensInclusion U) (mapsTo_empty _ _) c)
      (relativeCohomology.map ℚ ℚ 2 (opensInclusion U) (mapsTo_empty _ _) c') := by
  obtain ⟨φ, ψ, hcast, rfl, rfl⟩ := h
  exact ⟨relativeCocycleMap ℤ ℤ 2 (opensInclusion U) (mapsTo_empty _ _) φ,
    relativeCocycleMap ℚ ℚ 2 (opensInclusion U) (mapsTo_empty _ _) ψ,
    fun _ => hcast _, rfl, rfl⟩

/-- **Squares of Chern classes add up over the pieces.** -/
theorem IsChernSquare.exists_sum_pieces [T2Space X] [CompactSpace X] {ι : Type*} [Fintype ι]
    {U : ι → Opens X} (hd : Pairwise fun i j => Disjoint (U i : Set X) (U j))
    (hc : ∀ x, ∃ i, x ∈ U i) {s : SpinCStructure oX} {q : ℚ} (h : IsChernSquare oX s q) :
    ∃ qp : ι → ℚ, q = ∑ i, qp i ∧ ∀ i, IsChernSquare (oX.restrictOpens (U i))
      (s.piece (Manifold.isClopen_of_pairwise_disjoint U hd hc i)) (qp i) := by
  obtain ⟨S, c, c', rfl, hS, hcc, hq⟩ := h
  obtain ⟨qp, hsum, hqp⟩ := hq.exists_sum_pieces hd hc
  exact ⟨qp, hsum, fun i => ⟨S.piece (U i), _, _, rfl, hS.piece (U i), hcc.piece (U i), hqp i⟩⟩

section Restriction

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The differential of a smooth map into an open subset is that of the map into the manifold. -/
theorem mfderiv_codRestrict_opens [IsManifold (𝓡∂ 4) 1 X] {U : Opens X} {j : Y → X}
    (hU : ∀ y, j y ∈ U) (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (y : Y) :
    mfderiv (𝓡 3) (𝓡∂ 4) (fun y => (⟨j y, hU y⟩ : U)) y = mfderiv (𝓡 3) (𝓡∂ 4) j y := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡∂ 4) (fun y => (⟨j y, hU y⟩ : U)) y :=
    ((ContMDiffWithinAt.subtypeVal_comp_iff U (fun y => (⟨j y, hU y⟩ : U)) _ y).1
      (hj y)).mdifferentiableWithinAt (by simp)
  have hcomp := mfderiv_comp y
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (I := 𝓡∂ 4) one_ne_zero) hd
  rw [Manifold.mfderiv_opens_subtype_val] at hcomp
  exact hcomp.symm

/-- A restriction to a boundary component in the piece is one of the restricted structure. -/
theorem RestrictsTo.piece {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
    {s : SpinCStructure oX} {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (h : RestrictsTo oY j s t) {U : Opens X} (hU : IsClopen (U : Set X)) (hjU : ∀ y, j y ∈ U) :
    RestrictsTo oY (fun y => (⟨j y, hjU y⟩ : U)) (s.piece hU) t := by
  obtain ⟨⟨hsm, hcl, hinj, hbd⟩, S, rfl, v, hv, hpos, rfl⟩ := h
  have hder := mfderiv_codRestrict_opens hjU hsm
  refine ⟨⟨fun y => (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ y).1 (hsm y), ?_, fun y => ?_,
    fun y => ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 (hbd y)⟩,
    S.piece U, rfl, v, hv, fun y => ?_, rfl⟩
  · exact (Topology.IsClosedEmbedding.subtypeVal hU.1 :
      Topology.IsClosedEmbedding (Subtype.val : U → X)).of_comp_iff.1 hcl
  · rw [hder]
    exact hinj y
  · refine ⟨fun w => ?_, fun b hb hbJ => (hpos y).2 b hb ?_⟩
    · rw [hder]
      exact (hpos y).1 w
    · rw [hder] at hbJ
      exact hbJ

end Restriction

end FurtherProofs.DInvariant.FloerAnalysis

end

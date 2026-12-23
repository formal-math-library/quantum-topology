import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.Knot.LevelDomain
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.Links2.Proofs.BirmanCraggs.SeifertPairing
import Canon.Lemmas.Links3.Proofs.Knot.ConnectedSeifertSurface
import Canon.Lemmas.Manifold.CollarNeighbourhood
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.PathClass

/-!
# The linking pairing of a collar from Seifert pairings

The linking pairing of a surface with a collar in space is made of Seifert pairings: any two loops
that can be joined lie in a Seifert surface in the level zero, on the first homology of which the
linking pairing is the Seifert pairing. Two loops that cannot be joined do not meet, and the pairing
is their linking number at the level zero.

## Main definitions

* `Published2.Links.BirmanCraggs.homologyForm`: a pairing of classes of loops in a surface, on the
  first homology of a space that is mapped to it.

## Main results

* `Published2.Links.BirmanCraggs.isSeifertPairing_homologyForm`: on the first homology of a Seifert
  surface in the level zero the linking pairing is the Seifert pairing.
* `Published2.Links.BirmanCraggs.exists_isPositiveCollar`: compact connected parts of the surface
  lie in Seifert surfaces in the level zero.
* `Published2.Links.BirmanCraggs.eq_levelPairing_iff`: these properties determine the linking
  pairing.
-/

open Set Filter Topology Function StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BirmanCraggs

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {c : Canon.LayerCollar F} {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {S : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The level zero of a collar is embedded. -/
theorem isEmbedding_levelZero (c : Canon.LayerCollar F) :
    IsEmbedding fun q : F => c.toFun (q, 0) :=
  (IsLocalHomeomorph.isOpenEmbedding_of_injective c.isLocalDiffeomorph.isLocalHomeomorph
    c.injective).isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- A Seifert surface in the level zero of the collar is a part of the surface with the collar. -/
theorem IsPositiveCollar.exists_map (hc : IsPositiveCollar c S ν) :
    ∃ i : C(S, F), ∀ p, c.toFun (i p, 0) = p := by
  choose i hi _ using fun p : S => hc p p.2
  exact ⟨⟨i, (isEmbedding_levelZero c).continuous_iff.2
    (continuous_subtype_val.congr fun p => (hi p).symm)⟩, hi⟩

/-- A curve in the surface is smooth when it is smooth in space. -/
theorem contMDiff_of_contDiff {f : ℝ → F} (hf : ContDiff ℝ ∞ fun t => c.toFun (f t, 0)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f := fun t => by
  have : Nonempty (F × ℝ) := ⟨(f t, 0)⟩
  have hl := leftInverse_invFun c.injective
  have h := contMDiffAt_fst.comp t
    ((Manifold.contMDiffAt_of_leftInverse_of_isLocalDiffeomorph c.isLocalDiffeomorph hl
      (f t, 0)).comp t hf.contMDiff.contMDiffAt)
  exact h.congr_of_eventuallyEq (.of_forall fun s => (congrArg Prod.fst (hl (f s, 0))).symm)

/-- A smooth loop that lies in a part of the level zero is a closed curve in this part. -/
theorem exists_circleMap {γ : SmoothLoop F} (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ.toFun)
    (h : ∀ t, c.toFun (γ.toFun t, 0) ∈ S) :
    ∃ a : C(Circle, S), (∀ t, c.toFun (γ.toFun t, 0) = a (Circle.exp (2 * Real.pi * t))) ∧
      ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
  have h2π : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'
  have hs : ContDiff ℝ ∞ fun t => c.toFun (γ.toFun t, 0) := contMDiff_iff_contDiff.1
    (c.isLocalDiffeomorph.contMDiff.comp (hγ.prodMk contMDiff_const))
  replace hs := hs.comp ((contDiff_const (c := (2 * Real.pi)⁻¹)).mul contDiff_id)
  obtain ⟨a, ha⟩ := Knot.exists_circleMap_of_periodic (X := S)
    (f := fun t => ⟨c.toFun (γ.toFun ((2 * Real.pi)⁻¹ * t), 0), h _⟩)
    (hs.continuous.subtype_mk _) fun t => by simp only [mul_add, h2π, γ.periodic _]
  exact ⟨a, fun t => by rw [ha, ← mul_assoc, h2π, one_mul], by simp only [ha]; exact hs⟩

/-- The linking pairing of two loops that do not meet is their linking number at the level zero. -/
theorem levelPairing_class_of_forall_ne (c : Canon.LayerCollar F) {γ δ : SmoothLoop F}
    (h : ∀ s t, γ.toFun s ≠ δ.toFun t) :
    levelPairing c γ.latticeClass δ.latticeClass =
      Knot.curveLinkingNumber (fun t => c.toFun (γ.toFun ((2 * Real.pi)⁻¹ * t), 0))
        fun t => c.toFun (δ.toFun ((2 * Real.pi)⁻¹ * t), 0) := by
  have hne : ∀ u s t, levelLoop c γ 0 s ≠ levelLoop c δ u t := fun u s t e =>
    h s t (congrArg Prod.fst (c.injective e))
  have hD : Canon.AreDisjointLoops (levelLoop c γ 0) (levelLoop c δ 0) :=
    ⟨contDiff_levelLoop c γ 0, contDiff_levelLoop c δ 0, periodic_levelLoop c γ 0,
      periodic_levelLoop c δ 0, hne 0⟩
  have key := Canon.loopLinking_eq_of_homotopy (Γ := fun _ => levelLoop c γ 0)
    (Δ := levelLoop c δ) ((contDiff_levelLoop c γ 0).continuous.comp continuous_snd)
    (continuous_levelLoop c δ) (fun _ => periodic_levelLoop c γ 0) (periodic_levelLoop c δ)
    fun u _ => hne u
  rw [levelPairing_class c γ δ zero_lt_one, ← key, Canon.loopLinking_eq_linkingNumber hD,
    Knot.linkingNumber_eq_curveLinkingNumber hD]
  rfl

variable [IsManifold (𝓡 2) ∞ F]

/-- An element of the fundamental group that represents a loop has the class of the loop. -/
theorem markedClass_eq {X : Type*} [TopologicalSpace X] (i : C(X, F)) {γ : SmoothLoop F}
    {a : C(Circle, X)} (hγ : ∀ t, γ.toFun t = i (a (Circle.exp (2 * Real.pi * t)))) {x₀ : X}
    {g : FundamentalGroup X x₀} (hg : FundamentalGroup.RepresentsLoop g a) :
    markedClass i x₀ g = Multiplicative.ofAdd γ.latticeClass := by
  obtain ⟨q, hq⟩ := hg
  let α : ℝ → X := fun t => a (Circle.exp (2 * Real.pi * t))
  have hα : IsLoop α := ⟨by fun_prop, fun t => by
    simp only [α, mul_add, mul_one, Circle.periodic_exp _]⟩
  have e : α 0 = a 1 := by simp [α]
  have h := markedClass_conj i hα (q.cast rfl e) ((FundamentalGroup.circleLoop a).cast e e)
    fun t => rfl
  have hg : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((q.trans (FundamentalGroup.circleLoop a)).trans q.symm)) := by
    rw [FundamentalGroup.mk_trans_trans_symm, ← hq,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  rw [hg]
  refine Eq.trans ?_ (h.trans (congrArg Multiplicative.ofAdd (Subtype.ext ?_)))
  · congr 3
  · exact DFunLike.ext _ _ fun k => congrArg (winding k) (funext fun t => (hγ t).symm)

/-- A pairing of classes of loops in the surface, on the first homology of a space `X` with a map to
the surface. -/
def homologyForm (B : loopLattice F →+ (loopLattice F →+ ℤ)) {X : Type*} [TopologicalSpace X]
    (i : C(X, F)) (x₀ : X) :
    LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup X x₀))) :=
  let φ := MonoidHom.toAdditiveLeft (Abelianization.lift (markedClass i x₀))
  LinearMap.mk₂ ℤ (fun x y => B (φ x) (φ y)) (by simp) (by simp) (by simp) (by simp)

/-- The value of a pairing at the classes of two loops. -/
theorem homologyForm_apply (B : loopLattice F →+ (loopLattice F →+ ℤ)) {X : Type*}
    [TopologicalSpace X] {i : C(X, F)} {x₀ : X} {γ δ : SmoothLoop F} {a b : C(Circle, X)}
    (hγ : ∀ t, γ.toFun t = i (a (Circle.exp (2 * Real.pi * t))))
    (hδ : ∀ t, δ.toFun t = i (b (Circle.exp (2 * Real.pi * t)))) {g h : FundamentalGroup X x₀}
    (hg : FundamentalGroup.RepresentsLoop g a) (hh : FundamentalGroup.RepresentsLoop h b) :
    homologyForm B i x₀ (Additive.ofMul (Abelianization.of g))
      (Additive.ofMul (Abelianization.of h)) = B γ.latticeClass δ.latticeClass := by
  show B (markedClass i x₀ g).toAdd (markedClass i x₀ h).toAdd = _
  rw [markedClass_eq i hγ hg, markedClass_eq i hδ hh]
  rfl

/-- **The linking pairing gives Seifert pairings**: on the first homology of a Seifert surface in
the level zero the linking pairing is a Seifert pairing. -/
theorem isSeifertPairing_homologyForm (hS : Knot.IsSeifertMatrix.IsOrientedSurface L S ν)
    (hc : IsPositiveCollar c S ν) {i : C(S, F)} (hi : ∀ p, c.toFun (i p, 0) = p) (x₀ : S) :
    IsSeifertPairing L S ν (homologyForm (levelPairing c) i x₀) := by
  refine ⟨hS, fun a b g h ha hb hg hh => ?_⟩
  have hl : ∀ a : C(Circle, S), ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t)).1) →
      ∃ γ : SmoothLoop F, ∀ t, γ.toFun t = i (a (Circle.exp (2 * Real.pi * t))) := fun a ha =>
    ⟨⟨fun t => i (a (Circle.exp (2 * Real.pi * t))), (contMDiff_of_contDiff (c := c)
      (by simp only [hi]; exact ha.comp (contDiff_const.mul contDiff_id))).of_le (by simp),
      fun t => by simp only [mul_add, mul_one, Circle.periodic_exp _]⟩, fun t => rfl⟩
  obtain ⟨γ, hγ⟩ := hl a ha
  obtain ⟨δ, hδ⟩ := hl b hb
  filter_upwards [hc.eventually_curveLinkingNumber_eq hS (fun t => by rw [hγ, hi])
    (fun t => by rw [hδ, hi]) ha hb] with ε hε
  rw [hε, homologyForm_apply _ hγ hδ hg hh]

/-- **Seifert surfaces in the level zero**: each compact connected part of a surface with a collar
lies in a Seifert surface in the level zero, which the collar leaves on the positive side. -/
theorem exists_isPositiveCollar (c : Canon.LayerCollar F) {K : Set F}
    (hK : IsCompact K) (hK' : IsConnected K) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (S : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      Knot.IsSeifertMatrix.IsOrientedSurface L S ν ∧ IsPositiveCollar c S ν ∧
        ∀ q ∈ K, c.toFun (q, 0) ∈ S := by
  obtain ⟨q₀, hq₀⟩ := hK'.nonempty
  have : Nonempty (F × ℝ) := ⟨(q₀, 0)⟩
  have hl := leftInverse_invFun c.injective
  have hcs := c.isLocalDiffeomorph.contMDiff
  have hW := c.isLocalDiffeomorph.isOpen_range
  have hce := isEmbedding_levelZero c
  have : T2Space F := hce.t2Space
  have : SecondCountableTopology F := hce.secondCountableTopology
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)
  -- a function on the surface with compact sublevel sets and a regular value above the given part
  obtain ⟨k, hk, hkc, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡 2) (F := F)
      fun x => BoundarylessManifold.isInteriorPoint
  obtain ⟨m, hm⟩ := hK.bddAbove_image hk.continuous.continuousOn
  obtain ⟨t, ht, htk⟩ := hreg m
  have hKt : K ⊆ k ⁻¹' Iic t := fun q hq => (hm (mem_image_of_mem k hq)).trans ht.le
  -- functions of the collar as functions in space
  set ψ := invFun c.toFun
  have hψ : ∀ u : F × ℝ → ℝ, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ u →
      ContDiffOn ℝ ∞ (u ∘ ψ) (range c.toFun) := by
    rintro u hu _ ⟨y, rfl⟩
    exact (hu.contMDiffAt.comp _ (Manifold.contMDiffAt_of_leftInverse_of_isLocalDiffeomorph
      c.isLocalDiffeomorph hl y)).contDiffAt.contDiffWithinAt
  have hd : ∀ u : F × ℝ → ℝ, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ u → ∀ y v,
      fderiv ℝ (u ∘ ψ) (c.toFun y) (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun y v) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) u y v := fun u hu y v => by
    have h1 := mfderiv_comp y (((hψ u hu).contMDiffOn.contMDiffAt
      (hW.mem_nhds (mem_range_self y))).mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (x := y) (by simp))
    rw [comp_assoc, hl.comp_eq_id, comp_id, mfderiv_eq_fderiv] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hk' : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (k ∘ Prod.fst : F × ℝ → ℝ) :=
    hk.comp contMDiff_fst
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := Prod.snd ∘ ψ
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => t - ((k ∘ Prod.fst) ∘ ψ) x
  set G := (fun q => c.toFun (q, 0)) '' (k ⁻¹' Iic t)
  have hGW : ∀ x, x ∈ G ↔ x ∈ range c.toFun ∧ f x = 0 ∧ 0 ≤ g x := fun x => by
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self _, congrArg Prod.snd (hl (q, 0)), sub_nonneg.2
        ((congrArg (k ·.1) (hl (q, 0))).trans_le hq)⟩
    · rintro ⟨⟨y, rfl⟩, h0, h1⟩
      simp only [f, g, comp_apply, hl y, sub_nonneg] at h0 h1
      exact ⟨y.1, h1, by rw [← h0]⟩
  obtain ⟨n, L, h⟩ := Knot.exists_isOrientedSpan_of_level hW (hψ _ contMDiff_snd)
    (contDiffOn_const.sub (hψ _ hk')) ((hkc t).image hce.continuous) hGW (by
      rintro _ ⟨y, rfl⟩ - h0
      have h1 := hd _ contMDiff_snd y (0, 1)
      rw [h0, mfderiv_snd] at h1
      exact zero_ne_one h1) (by
      rintro _ ⟨y, rfl⟩ - h1
      obtain ⟨u, hu⟩ : ∃ u, mfderiv (𝓡 2) 𝓘(ℝ) k y.1 u ≠ 0 := by
        by_contra! h
        refine htk y.1 (((sub_eq_zero.1 h1).trans ?_).symm) (ContinuousLinearMap.ext h)
        rw [comp_apply, hl, comp_apply]
      refine ⟨_, (hd _ contMDiff_snd y (u, 0)).trans ?_, ?_⟩
      · rw [mfderiv_snd]
        rfl
      · have h2 := hd _ hk' y (u, 0)
        rw [mfderiv_comp y (hk.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
          mfderiv_fst] at h2
        rw [fderiv_const_sub]
        exact neg_ne_zero.2 (h2 ▸ hu)) (mem_image_of_mem _ (hKt hq₀))
  obtain ⟨ε, μ, hμ, hμν⟩ := Published3.Links.SeifertSurface.exists_isOrientedSurface_reorient h
  refine ⟨n, _, _, μ, hμ, fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨q, -, rfl⟩ := connectedComponentIn_subset _ _ hp
    refine ⟨q, rfl, ?_⟩
    have h1 : ContDiff ℝ ∞ fun z : ℝ => c.toFun (q, z) :=
      contMDiff_iff_contDiff.1 (hcs.comp (contMDiff_const.prodMk contMDiff_id))
    have h2 := (((hψ _ contMDiff_snd).contDiffAt
      (hW.mem_nhds (mem_range_self (q, 0)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (h1.differentiable (by simp) 0).hasDerivAt
    replace h2 : fderiv ℝ f (c.toFun (q, 0)) (deriv (fun z => c.toFun (q, z)) 0) = 1 :=
      h2.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun z => congrArg Prod.snd (hl (q, z))))
    rw [hμν hp, Knot.inner_normalize_toDual_symm, h2, mul_one, inv_pos, norm_pos_iff]
    intro h3
    rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h3] at h2
    exact zero_ne_one h2
  · exact (hK'.isPreconnected.image _ hce.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hq₀) (image_mono hKt) (mem_image_of_mem _ hq)

/-- **The linking pairing of a collar is determined by Seifert pairings and linking numbers**: it is
the only pairing of classes of loops in the surface that is a Seifert pairing on the first homology
of each Seifert surface in the level zero, which the collar leaves on the positive side, and that is
the linking number at the level zero for loops that do not meet. -/
theorem eq_levelPairing_iff {B : loopLattice F →+ (loopLattice F →+ ℤ)} :
    B = levelPairing c ↔
      (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (S : Set (EuclideanSpace ℝ (Fin 3)))
        (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i : C(S, F)) (x₀ : S),
        Knot.IsSeifertMatrix.IsOrientedSurface L S ν → IsPositiveCollar c S ν →
          (∀ p, c.toFun (i p, 0) = p) → IsSeifertPairing L S ν (homologyForm B i x₀)) ∧
      ∀ γ δ : SmoothLoop F, (∀ s t, γ.toFun s ≠ δ.toFun t) →
        B γ.latticeClass δ.latticeClass =
          Knot.curveLinkingNumber (fun t => c.toFun (γ.toFun ((2 * Real.pi)⁻¹ * t), 0))
            fun t => c.toFun (δ.toFun ((2 * Real.pi)⁻¹ * t), 0) := by
  constructor
  · rintro rfl
    exact ⟨fun n L S ν i x₀ hS hc hi => isSeifertPairing_homologyForm hS hc hi x₀,
      fun γ δ h => levelPairing_class_of_forall_ne c h⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ γ δ : SmoothLoop F, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ.toFun →
        ContMDiff 𝓘(ℝ) (𝓡 2) ∞ δ.toFun →
          B γ.latticeClass δ.latticeClass = levelPairing c γ.latticeClass δ.latticeClass := by
      intro γ δ hγ hδ
      by_cases hj : Joined (γ.toFun 0) (δ.toFun 0)
      · obtain ⟨p⟩ := hj
        have hK : IsCompact (range γ.toFun ∪ range p ∪ range δ.toFun) :=
          ((γ.periodic.compact_of_continuous one_ne_zero hγ.continuous).union
            (isCompact_range p.continuous)).union
              (δ.periodic.compact_of_continuous one_ne_zero hδ.continuous)
        have hK' : IsConnected (range γ.toFun ∪ range p ∪ range δ.toFun) :=
          IsConnected.union ⟨δ.toFun 0, .inr ⟨1, p.target⟩, 0, rfl⟩
            (IsConnected.union ⟨γ.toFun 0, ⟨0, rfl⟩, 0, p.source⟩ (isConnected_range hγ.continuous)
              (isConnected_range p.continuous)) (isConnected_range hδ.continuous)
        obtain ⟨n, L, S, ν, hS, hc, hKS⟩ := exists_isPositiveCollar c hK hK'
        obtain ⟨a, ha, ha'⟩ := exists_circleMap hγ fun t => hKS _ (.inl (.inl (mem_range_self t)))
        obtain ⟨b, hb, hb'⟩ := exists_circleMap hδ fun t => hKS _ (.inr (mem_range_self t))
        obtain ⟨i, hi⟩ := hc.exists_map
        have : ConnectedSpace S := hS.1.choose_spec.connectedSpace
        have : PathConnectedSpace S := Knot.pathConnectedSpace_of_surface hS.2.1 hS.2.2.1
        obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop (a 1) a
        obtain ⟨h, hh⟩ := FundamentalGroup.exists_representsLoop (a 1) b
        have hV := h1 n L S ν i (a 1) hS hc hi
        rw [← apply_eq_levelPairing hV hc ha hb ha' hb' hg hh, homologyForm_apply B
          (fun t => congrArg Prod.fst (c.injective ((ha t).trans (hi _).symm)))
          (fun t => congrArg Prod.fst (c.injective ((hb t).trans (hi _).symm))) hg hh]
      · have hne : ∀ s t, γ.toFun s ≠ δ.toFun t := fun s t e => hj
          (((PathConnectedSpace.joined 0 s).map hγ.continuous).trans
            (e ▸ (PathConnectedSpace.joined t 0).map hδ.continuous))
        rw [h2 γ δ hne, levelPairing_class_of_forall_ne c hne]
    refine loopLattice_hom_ext fun γ => loopLattice_hom_ext fun δ => ?_
    obtain ⟨γ', hγ, eγ⟩ := exists_smoothLoop_toClass_eq γ.isLoop
    obtain ⟨δ', hδ, eδ⟩ := exists_smoothLoop_toClass_eq δ.isLoop
    rw [show γ.latticeClass = γ'.latticeClass from Subtype.ext eγ.symm,
      show δ.latticeClass = δ'.latticeClass from Subtype.ext eδ.symm]
    exact key γ' δ' hγ hδ

end Published2.Links.BirmanCraggs

end

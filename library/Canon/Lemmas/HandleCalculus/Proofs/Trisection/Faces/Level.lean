/-
Handlebodies in regular levels of a four-manifold.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Lemmas.Surface.TypeGenus
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Node
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly

/-!
# Handlebodies in levels

The sides of a splitting of a three-manifold embedded onto a level are handlebodies in the level
with one boundary surface.  The flow of a field carries a handlebody in the level of one cut to one
in the level of another, if it crosses that level.

## Main definitions and results

* `HandleCalculus.Trisect.IsLevelHandlebody g h F S`;
* `HandleCalculus.Trisect.exists_isSmoothHeegaardSplitting_of_isSplittingSet`;
* `HandleCalculus.Trisect.exists_isLevelHandlebody`: the two sides;
* `HandleCalculus.Trisect.IsLevelHandlebody.image_crossPoint`: carried by the flow.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The closed sides of a splitting set of a Morse function on a closed connected three-manifold are
a smooth Heegaard splitting. -/
theorem exists_isSmoothHeegaardSplitting_of_isSplittingSet {N : ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier] {f : N.carrier → ℝ} {U : Set N.carrier}
    (hf : IsMorseFunction (𝓡 3) f) (hU : IsSplittingSet f U) :
    ∃ g, Manifold3.IsSmoothHeegaardSplitting g (closure U) Uᶜ := by
  obtain ⟨H, m, hmov, -⟩ := hU.exists_middleSurface hf
  obtain ⟨e, -, he⟩ := hmov.exists_diffeomorph
  have he' : ∀ A : Set N.carrier, e.symm '' (e '' A) = A := fun A => by simp [image_image]
  refine ⟨(SplittingNode.mk H m).genus, ?_⟩
  have h := (Bridge.isSmoothHeegaardSplitting_node (SplittingNode.mk H m)).image e.symm
  rw [show (SplittingNode.mk H m).middle.lowSide = e '' U from he.symm] at h
  rwa [show e.symm '' closure (e '' U) = closure U by
      exact (e.symm.toHomeomorph.image_closure _).trans (congrArg closure (he' U)),
    show e.symm '' (e '' U)ᶜ = Uᶜ by
      rw [← image_compl_eq (f := ⇑e) e.bijective]
      exact he' _] at h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A smooth embedding of the standard handlebody of genus `g` onto `F` in the zero level of `h`,
carrying the surface onto `S`. -/
def IsLevelHandlebody (g : ℕ) (h : M → ℝ) (F S : Set M) : Prop :=
  ∃ (f : EuclideanSpace ℝ (Fin 3) → M) (U : Set (EuclideanSpace ℝ (Fin 3))),
    IsOpen U ∧ Manifold3.smoothHandlebody g ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ f U ∧
      MapsTo f U {x | h x = 0} ∧
      (∀ x ∈ Manifold3.smoothHandlebody g, Injective (mfderiv (𝓡 3) (𝓡 4) f x)) ∧
      InjOn f (Manifold3.smoothHandlebody g) ∧ f '' Manifold3.smoothHandlebody g = F ∧
      f '' frontier (Manifold3.smoothHandlebody g) = S

omit [IsManifold (𝓡 4) ∞ M] in
/-- Two handlebodies with one boundary surface have one genus. -/
theorem IsLevelHandlebody.genus_eq [T2Space M] {g g' : ℕ} {h h' : M → ℝ} {F F' S : Set M}
    (hF : IsLevelHandlebody g h F S) (hF' : IsLevelHandlebody g' h' F' S) : g = g' := by
  have key : ∀ {g : ℕ} {h : M → ℝ} {F : Set M}, IsLevelHandlebody g h F S →
      Nonempty (Surface.standard g ≃ₜ S) := by
    rintro g h F ⟨f, U, -, hHU, hf, -, -, hinj, -, hS⟩
    have hsub := (Manifold3.isClosed_smoothHandlebody g).frontier_subset
    rw [Manifold3.frontier_smoothHandlebody] at hS hsub
    have : CompactSpace (Surface.StandardModel.carrier g) :=
      isCompact_iff_compactSpace.1 (Surface.StandardModel.isCompact_carrier g)
    have hcont : Continuous fun p : Surface.StandardModel.carrier g => f p :=
      (hf.continuousOn.mono (hsub.trans hHU)).domRestrict
    have hi : Injective fun p : Surface.StandardModel.carrier g => f p :=
      fun p p' e => Subtype.ext (hinj (hsub p.2) (hsub p'.2) e)
    exact ⟨(hcont.isClosedEmbedding hi).toIsEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr ((image_eq_range _ _).symm.trans hS))⟩
  obtain ⟨e⟩ := key hF
  obtain ⟨e'⟩ := key hF'
  exact ContinuousLog.eq_of_homeomorph_doubleSet (Surface.isHoleData_standard g)
    (Surface.isHoleData_standard g') (e.trans e'.symm)

variable {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The two closed sides of a splitting of a three-manifold embedded onto a level are handlebodies
in the level with one surface. -/
theorem exists_isLevelHandlebody {κ : N.carrier → M} {h : M → ℝ}
    (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) (hlev : ∀ q, h (κ q) = 0)
    {f : N.carrier → ℝ} {U : Set N.carrier} (hf : IsMorseFunction (𝓡 3) f)
    (hU : IsSplittingSet f U) :
    ∃ g, IsLevelHandlebody g h (κ '' closure U) (κ '' frontier U) ∧
      IsLevelHandlebody g h (κ '' Uᶜ) (κ '' frontier U) := by
  obtain ⟨g, hs⟩ := exists_isSmoothHeegaardSplitting_of_isSplittingSet hf hU
  obtain ⟨_, k, hk, hkU⟩ := hU
  have hUo : IsOpen U := hkU ▸ isOpen_lt hk.cut.contMDiff.continuous continuous_const
  have key : ∀ {A : Set N.carrier}, Manifold3.IsSmoothHandlebody g A →
      frontier A = frontier U → IsLevelHandlebody g h (κ '' A) (κ '' frontier U) := by
    rintro A ⟨e, he, hei, rfl⟩ hfr
    choose Ψ hΨ using fun x : Manifold3.smoothHandlebody g => he x
    have hat : ∀ x ∈ ⋃ i, (Ψ i).source, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x := fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨Ψ i, hi, (hΨ i).2⟩
    refine ⟨κ ∘ e, ⋃ i, (Ψ i).source, isOpen_iUnion fun i => (Ψ i).open_source,
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hΨ ⟨x, hx⟩).1⟩,
      fun x hx => ((hκ _).comp x (hat x hx).contMDiffAt).contMDiffWithinAt,
      fun x _ => hlev _, fun x hx => ?_, fun a ha b hb hab => hei ha hb (hinj hab),
      image_comp κ e _, ?_⟩
    · rw [mfderiv_comp x (hκ.mdifferentiableAt (by simp))
        ((he ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp))]
      exact (himm _).comp ((he ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)).injective
    · rw [image_comp, ← hfr, Manifold3.IsSmoothHandlebody.frontier_eq he hei,
        Manifold3.frontier_smoothHandlebody]
  have hmid : closure U ∩ Uᶜ = frontier U := by rw [hUo.frontier_eq, Set.sdiff_eq]
  exact ⟨g, key hs.isSmoothHandlebody_fst (hs.inter_eq_frontier_fst.symm.trans hmid),
    key hs.isSmoothHandlebody_snd (hs.inter_eq_frontier_snd.symm.trans hmid)⟩

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {a b : M → ℝ}

/-- The flow carries a handlebody in the level of a cut which crosses the level of another cut to
one there. -/
theorem IsLevelHandlebody.image_crossPoint (hφ : IsFlowOf φ X) (hb : IsFlowCut X b)
    (ha : IsFlowCut X a) {g : ℕ} {F S : Set M} (hF : IsLevelHandlebody g b F S)
    (hcross : F ⊆ IsFlowCut.crossed φ a) :
    IsLevelHandlebody g a (Cerf.crossPoint φ a '' F) (Cerf.crossPoint φ a '' S) := by
  obtain ⟨f, U, hU, hHU, hf, hlev, himm, hinj, rfl, rfl⟩ := hF
  have hsm : ∀ y ∈ U ∩ f ⁻¹' IsFlowCut.crossed φ a,
      ContMDiffAt (𝓡 3) (𝓡 4) ∞ (Cerf.crossPoint φ a ∘ f) y := fun y hy =>
    (Cerf.contMDiffAt_crossPoint ha hφ hy.2).comp y (hf.contMDiffAt (hU.mem_nhds hy.1))
  have hU' : IsOpen (U ∩ f ⁻¹' IsFlowCut.crossed φ a) :=
    hf.continuousOn.isOpen_inter_preimage hU (Cerf.isOpen_crossed ha hφ)
  have hback : ∀ y ∈ U ∩ f ⁻¹' IsFlowCut.crossed φ a,
      Cerf.crossPoint φ a (f y) ∈ IsFlowCut.crossed φ b ∧
        Cerf.crossPoint φ b (Cerf.crossPoint φ a (f y)) = f y := fun y hy =>
    Cerf.crossPoint_eq_of_flow_eq hb hφ (t := IsFlowCut.crossTime φ a (f y))
      (hφ.apply_neg _ _) (hlev hy.1)
  have hsub : Manifold3.smoothHandlebody g ⊆ U ∩ f ⁻¹' IsFlowCut.crossed φ a :=
    fun y hy => ⟨hHU hy, hcross (mem_image_of_mem f hy)⟩
  refine ⟨Cerf.crossPoint φ a ∘ f, _, hU', hsub, fun y hy => (hsm y hy).contMDiffWithinAt,
    fun y hy => Cerf.apply_crossPoint hy.2, fun y hy => ?_, fun y hy z hz e => ?_,
    image_comp _ _ _, image_comp _ _ _⟩
  · have hd := mfderiv_comp y
      ((Cerf.contMDiffAt_crossPoint hb hφ (hback y (hsub hy)).1).mdifferentiableAt (by simp))
      ((hsm y (hsub hy)).mdifferentiableAt (by simp))
    have hev : Cerf.crossPoint φ b ∘ (Cerf.crossPoint φ a ∘ f) =ᶠ[𝓝 y] f :=
      (hU'.eventually_mem (hsub hy)).mono fun z hz => (hback z hz).2
    rw [hev.mfderiv_eq] at hd
    refine fun v w e => himm y hy ?_
    rw [hd]
    exact congrArg (mfderiv (𝓡 4) (𝓡 4) (Cerf.crossPoint φ b) (Cerf.crossPoint φ a (f y))) e
  · refine hinj hy hz ?_
    rw [← (hback y (hsub hy)).2, ← (hback z (hsub hz)).2]
    exact congrArg _ e

end HandleCalculus.Trisect

end

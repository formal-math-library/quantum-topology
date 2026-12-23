import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Naturality.Proofs.TripleWitness
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.StageChain

/-!
# Guards

A guard of two systems on the surface of a stage is a finite set off the circles on which each
periodic domain shows the values that admissibility for one class and one flavour asks for, read
on lifts.  An admitted pair has one, a guard proves that a pair is admitted, and a guard stays
one while the second system moves off it and the basepoint.

## Main definitions

* `FloerTheory.IsGuard o f s A a b Q`: the set `Q` is a guard of the pair.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.exists_isGuard`: admitted pairs have guards.
* `FurtherProofs.DInvariant.FloerTheory.IsGuard.isAdmissibleFor`: guarded pairs are admitted.
* `FurtherProofs.DInvariant.FloerTheory.IsGuard.move`: guards follow isotopies of the second system.
-/

open Set Function Topology Canon HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis _root_.FloerAnalysis.MOV
  FurtherProofs.DInvariant.FloerAnalysis.MOV _root_.FloerAnalysis.Isotopy
  FurtherProofs.DInvariant.FloerAnalysis.Isotopy _root_.FloerAnalysis.SpinAdmissible
  FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible

open HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b b' : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- The set `Q` off two systems is a guard of them for the class and the flavour: for some cuts
along the circles and the pairing as a function of the coefficients it is a witness. -/
def IsGuard (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M)
    (a b : Fin A.diagram.d → Circle → A.diagram.Surface) (Q : Set A.diagram.Surface) : Prop :=
  Disjoint Q (Manifold3.circleSet a ∪ Manifold3.circleSet b) ∧
    ∃ (F G : CutFamily A.diagram.Surface (Fin A.diagram.d)) (h : (Fin A.diagram.d → ℤ) →+ ℝ),
      F.union = Manifold3.circleSet a ∧ G.union = Manifold3.circleSet b ∧
      IsPairingFunction o (closure A.side) A.sideᶜ A.map F s h ∧
      IsPairingWitness f (h.comp (-AddMonoidHom.id (Fin A.diagram.d → ℤ))) F G
        (range A.diagram.w) Q

/-- The circles of a system are a family of closed curves. -/
theorem isCurveFamily_of_isSystem {S : Set A.diagram.Surface} (ha : IsSystem S a) :
    IsCurveFamily a :=
  Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint

/-- The only basepoint. -/
theorem range_w (A : Stage M) (m : Fin A.diagram.k) : range A.diagram.w = {A.diagram.w m} := by
  have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  exact Subset.antisymm
    (range_subset_iff.2 fun m' => congrArg A.diagram.w (Subsingleton.elim m' m))
    (singleton_subset_iff.2 (mem_range_self _))

/-- On the surface of a stage each periodic domain of a pair has a pairing with each class. -/
theorem exists_pairing [ConnectedSpace M.carrier] (hside : IsSide A.side)
    (g : A.IsSystemPair a b) {z : M.carrier} {φ : M.carrier → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (range A.map) (Manifold3.circleSet fun i => A.map ∘ a i)
      (Manifold3.circleSet fun i => A.map ∘ b i) {z} φ)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    ∃ k, HasChernPairing o (closure A.side) A.sideᶜ (fun i => A.map ∘ a i) (fun i => A.map ∘ b i)
      φ s k := by
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame o
  suffices key : ∀ {k : ℕ}, k = 1 → ∀ (hk : A.diagram.genus + k - 1 = A.diagram.d)
      {w : Fin k → M.carrier}, Manifold3.IsPointedHeegaardDiagram A.diagram.genus k
        (closure A.side) A.sideᶜ (fun i => A.map ∘ a (Fin.cast hk i))
        (fun i => A.map ∘ b (Fin.cast hk i)) w →
      ∃ θ : C(M.carrier, Circle), HasChernPairing.IsDual (closure A.side) A.sideᶜ
        (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) φ fun y => (θ y : ℂ) by
    obtain ⟨θ, hθ⟩ := key A.k_eq_one g.stage.diagram.genus_add_k_sub_one
      (g.stage.isComplexHeegaardDiagram hside).isPointed
    exact exists_hasChernPairing o he ho (continuous_subtype_val.comp θ.continuous)
      (fun y => Circle.norm_coe _) hθ s
  rintro k rfl hk w hp
  have hcast : ∀ γ : Fin A.diagram.d → Circle → A.diagram.Surface,
      Manifold3.circleSet (fun i => A.map ∘ γ (Fin.cast hk i)) =
        Manifold3.circleSet fun i => A.map ∘ γ i :=
    fun γ => (finCongr hk).surjective.iUnion_comp fun i => range (A.map ∘ γ i)
  obtain ⟨θ, hθ⟩ := Orientation.exists_isDual_of_isPeriodicDomain o hp (b := {z}) (φ := φ)
    (by rwa [hcast, hcast, A.closure_inter_compl])
  exact ⟨θ, isDual_reindex hk hθ⟩

/-- The pairing on the surface of a stage is one function of the coefficients. -/
theorem exists_isPairingFunction (hside : IsSide A.side)
    (F : CutFamily A.diagram.Surface (Fin A.diagram.d))
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    ∃ h, IsPairingFunction o (closure A.side) A.sideᶜ A.map F s h := by
  obtain ⟨h, hh⟩ := exists_forall_chernPairing_eq
    (liftsFromSurface_of_isHeegaardSplitting
      (A.isComplexHeegaardDiagram hside).isPointed.isHeegaardSplitting A.placed.isEmbedding
      A.closure_inter_compl.symm) F o s
  exact ⟨h, fun {_ _ _ _ _} hk hc => hh hk hc⟩

/-- The region off the circles of a pair, in the manifold. -/
theorem region_eq (a b : Fin A.diagram.d → Circle → A.diagram.Surface) :
    range A.map \ (Manifold3.circleSet (fun i => A.map ∘ a i) ∪
      Manifold3.circleSet fun i => A.map ∘ b i) =
      A.map '' (Manifold3.circleSet a ∪ Manifold3.circleSet b)ᶜ := by
  rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, compl_eq_univ_sdiff,
    Manifold3.image_sdiff_union A.placed.isEmbedding.injective, image_univ]

/-- **Admitted pairs have guards.** -/
theorem exists_isGuard [ConnectedSpace M.carrier] (g : A.IsSystemPair a b)
    (hg : g.stage.IsAdmissibleFor o f s) : ∃ Q, Q.Finite ∧ IsGuard o f s A a b Q := by
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  have hside : IsSide A.side := hg.1
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w A m₀
  have hfa := isCurveFamily_of_isSystem g.lower
  have hfb := isCurveFamily_of_isSystem g.upper
  obtain ⟨Q, hQf, -, hQd, hmeet⟩ := Diag.exists_finite_meetsEveryRegion hfa hfb g.crosses
    (W := ∅) finite_empty (empty_disjoint _)
  rw [iUnion_union_distrib] at hQd
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles g.lower.isSmoothEmbedding g.lower.disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles g.upper.isSmoothEmbedding g.upper.disjoint
  have hFu : F.union = Manifold3.circleSet a := by
    simp only [CutFamily.union, Manifold3.circleSet, hF]
  have hGu : G.union = Manifold3.circleSet b := by
    simp only [CutFamily.union, Manifold3.circleSet, hG]
  obtain ⟨h, hh⟩ := exists_isPairingFunction hside F o s
  refine ⟨Q, hQf, hQd, F, G, h, hFu, hGu, hh, ?_⟩
  rw [hw₀]
  have hR : (closure A.side ∩ A.sideᶜ) \ (Manifold3.circleSet (fun i => A.map ∘ a i) ∪
      Manifold3.circleSet fun i => A.map ∘ b i) = A.map '' (F.union ∪ G.union)ᶜ := by
    rw [hS, region_eq, hFu, hGu]
  refine isPairingWitness_of_admissible (c₁ := fun φ k => HasChernPairing o (closure A.side)
      A.sideᶜ (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) φ s k) hι hfa hfb g.crosses hFu hGu
    (fun x hx => ?_) rfl (fun φ k v u L hL hv hk => ?_)
    (fun φ hφ => exists_pairing hside g hφ o s) fun φ hφ hne k hk => ?_
  · obtain ⟨q, hq, hqx⟩ := hmeet x (by
      rw [hFu, hGu] at hx
      rw [iUnion_union_distrib]
      exact hx)
    refine ⟨q, hq, ?_⟩
    rw [hFu, hGu, ← compl_eq_univ_sdiff]
    simpa only [iUnion_union_distrib, Manifold3.circleSet, Function.comp_apply] using hqx
  · simpa using (hh.eq_of_lift hι hS hfa hfb g.crosses hFu hGu hL hv).1 hk
  · refine ⟨fun hf m hm => ?_, fun hf h0 => ?_⟩
    · have key := hg.2.1 hf m₀ φ
      dsimp [Stage.IsSystemPair.stage, Stage.IsSystemPair.diagram, ofSystems] at key
      rw [hR, hS] at key
      exact key hφ hne m (hm ▸ hk)
    · have key := hg.2.2 hf m₀ φ
      dsimp [Stage.IsSystemPair.stage, Stage.IsSystemPair.diagram, ofSystems] at key
      rw [hR, hS] at key
      exact key hφ hne (h0 ▸ hk)

/-- A periodic domain that is not zero has lifts with a coefficient on the first family. -/
theorem coeff_ne_zero (g : A.IsSystemPair a b) {F G : CutFamily A.diagram.Surface (Fin A.diagram.d)}
    (hG : G.union = Manifold3.circleSet b) {v u : Fin A.diagram.d → ℤ}
    {L : C(A.diagram.Surface, ℝ)} (hL : IsPeriodicLift F G (range A.diagram.w) v u L)
    {x : A.diagram.Surface} (hx : liftValue F G v u L x ≠ 0) : v ≠ 0 := by
  have hlp : LocallyPathConnectedSpace A.diagram.Surface :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  rintro rfl
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hwG : A.diagram.w m₀ ∉ G.union := by
    rw [hG]
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (g.upper.disjoint_avoid i) hi (mem_range_self _)
  have hpre : IsPreconnected G.unionᶜ := by
    rw [hG]
    exact g.upper.isPreconnected_compl
  obtain rfl := hL.eq_zero_of_joinedIn fun y hy => ⟨A.diagram.w m₀, mem_range_self _,
    (G.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨_, hwG⟩, hpre⟩).joinedIn _ hwG y hy⟩
  exact hx (hL.value_eq_zero ⟨_, mem_range_self m₀⟩ x)

/-- **Guarded pairs are admitted.** -/
theorem IsGuard.isAdmissibleFor (hQ : IsGuard o f s A a b Q) (g : A.IsSystemPair a b)
    (hside : IsSide A.side) : g.stage.IsAdmissibleFor o f s := by
  obtain ⟨hQd, F, G, h, hFu, hGu, hh, hwit⟩ := hQ
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  have hfa := isCurveFamily_of_isSystem g.lower
  have hfb := isCurveFamily_of_isSystem g.upper
  have key : ∀ (m : Fin A.diagram.k) (φ : M.carrier → ℤ),
      Manifold3.IsPeriodicDomain (closure A.side ∩ A.sideᶜ)
        (Manifold3.circleSet fun i => A.map ∘ a i) (Manifold3.circleSet fun i => A.map ∘ b i)
        {A.map (A.diagram.w m)} φ →
      (∃ y ∈ (closure A.side ∩ A.sideᶜ) \ (Manifold3.circleSet (fun i => A.map ∘ a i) ∪
        Manifold3.circleSet fun i => A.map ∘ b i), φ y ≠ 0) →
      ∃ V : A.diagram.Surface → ℝ, (∀ q ∈ Q, V q = φ (A.map q)) ∧
        ∀ k, HasChernPairing o (closure A.side) A.sideᶜ (fun i => A.map ∘ a i)
          (fun i => A.map ∘ b i) φ s k → IsFlavourWitness f (k : ℝ) V Q := by
    intro m φ hφ hne
    rw [hS, region_eq] at hne
    rw [hS] at hφ
    have hw : A.diagram.w m ∉ F.union ∪ G.union := by
      rw [hFu, hGu]
      rintro (h' | h') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      · exact disjoint_left.1 (g.lower.disjoint_avoid i) hi (mem_range_self _)
      · exact disjoint_left.1 (g.upper.disjoint_avoid i) hi (mem_range_self _)
    obtain ⟨v, u, L, hL, hv⟩ := exists_lift_of_domain hι hfa hfb g.crosses hFu hGu hw hφ
    obtain ⟨_, ⟨x, hx, rfl⟩, hφx⟩ := hne
    rw [← hFu, ← hGu] at hx
    have hv0 : v ≠ 0 := coeff_ne_zero g hGu (x := x) (by rwa [range_w A m]) <| by
      rw [hv x hx]
      exact Int.cast_ne_zero.2 hφx
    refine ⟨liftValue F G v u L, fun q hq => hv q ?_, fun k hk => ?_⟩
    · rw [hFu, hGu]
      exact disjoint_left.1 hQd hq
    · have := hwit v u L (by rwa [range_w A m]) hv0
      simpa [(hh.eq_of_lift hι hS hfa hfb g.crosses hFu hGu hL hv).1 hk] using this
  have hmem : ∀ q ∈ Q, A.map q ∈ (closure A.side ∩ A.sideᶜ) \
      (Manifold3.circleSet (fun i => A.map ∘ a i) ∪
        Manifold3.circleSet fun i => A.map ∘ b i) := fun q hq => by
    rw [hS, region_eq]
    exact mem_image_of_mem _ (disjoint_left.1 hQd hq)
  refine ⟨hside, fun hf m φ hφ hne k hk => ?_, fun hf m φ hφ hne hk => ?_⟩
  · obtain ⟨V, hV, hW⟩ := key m φ hφ hne
    obtain ⟨q, hq, hlt⟩ := (hW _ hk).1 hf k (by push_cast; rfl)
    rw [hV q hq] at hlt
    exact ⟨A.map q, hmem q hq, by exact_mod_cast hlt⟩
  · obtain ⟨V, hV, hW⟩ := key m φ hφ hne
    obtain ⟨⟨q, hq, hlt⟩, q', hq', hlt'⟩ := (hW _ hk).2 hf (by simp)
    rw [hV q hq] at hlt
    rw [hV q' hq'] at hlt'
    exact ⟨⟨A.map q, hmem q hq, by exact_mod_cast hlt⟩,
      A.map q', hmem q' hq', by exact_mod_cast hlt'⟩

/-- **Guards follow isotopies** of the second system that avoid them and the basepoint. -/
theorem IsGuard.move (hQ : IsGuard o f s A a b Q) (hQf : Q.Finite)
    (hiso : IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) b b') : IsGuard o f s A a b' Q := by
  obtain ⟨hQd, F, G, h, hFu, hGu, hh, hwit⟩ := hQ
  obtain ⟨e, he, he0, hfix, hrange⟩ :=
    exists_homeomorphs_of_isotopy ((finite_range A.diagram.w).union hQf).isClosed hiso
  refine ⟨disjoint_union_right.2 ⟨(disjoint_union_right.1 hQd).1,
    (disjoint_of_isotopy hiso).mono_left subset_union_right⟩, F, G.comap (e 1), h, hFu, ?_, hh,
    hwit.move he he0 hfix⟩
  have hu : Manifold3.circleSet b' = e 1 ⁻¹' Manifold3.circleSet b := by
    rw [Manifold3.circleSet, ← sUnion_range,
      show (fun i => range (b' i)) = range ∘ b' from rfl, ← hrange, sUnion_range]
    exact preimage_iUnion.symm
  rw [hu, ← hGu]
  exact preimage_iUnion.symm

end FurtherProofs.DInvariant.FloerTheory

end

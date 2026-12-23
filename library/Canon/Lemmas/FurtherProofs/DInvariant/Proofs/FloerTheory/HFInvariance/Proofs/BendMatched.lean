import Canon.HeegaardFloer.Invariance.Proofs.NeckSigns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.BendDuality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.DiffeomorphismMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.ModelPlacement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.StabilisationMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.StageDuality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageClassClosed

/-!
# Matchings at bends

For the bound of the multiplicities of two strongly admissible stages at a bend a long neck model
has the discs of the stage at the side with their signs and domains, and it is carried to the
stage at the bend keeping domains outside the region of the basepoint.  A map to the circle dual
to a domain at the bend is dual to the same domain at the side, and each periodic domain has a
dual map.  So the two stages are matched in both orders (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 10.1 and Proposition 2.15).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.signedMatched_of_isBendStep`: the matchings.
-/

open scoped Manifold ContDiff

open Set Function Metric FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.MOV
  FurtherProofs.DInvariant.FloerAnalysis.MOV FloerAnalysis.FlavourLevels

open FloerAnalysis.Stab FloerAnalysis.Degeneration

open HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer HeegaardFloer.SignedStages

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.HFInvariance

open FurtherProofs.DInvariant

/-- Circles carried to circles are numbered alike when placed in a space. -/
theorem exists_equiv_placed {S S' M : Type} {ι : S' → M} {Φ : S → S'} (hΦ : Injective Φ)
    {n n' : ℕ} {a : Fin n → Circle → S} {b : Fin n' → Circle → S'}
    (ha : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (h : range (fun i => range (Φ ∘ a i)) = range (range ∘ b)) :
    ∃ τ : Fin n ≃ Fin n', ∀ i, range ((ι ∘ Φ) ∘ a i) = range (ι ∘ b (τ i)) := by
  obtain ⟨τ, hτ⟩ := FloerAnalysis.Transport.exists_equiv_of_range_eq
    (f := fun j => range (b j)) (f' := fun i => range (Φ ∘ a i))
    (FloerAnalysis.Transport.injective_range_of_disjoint hb) (fun i j hij =>
      FloerAnalysis.Transport.injective_range_of_disjoint ha (hΦ.image_injective (by
        simpa only [range_comp] using hij))) h.symm
  exact ⟨τ, fun i => by rw [comp_assoc, range_comp ι, hτ i, ← range_comp]⟩

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A B : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **The two stages of a bend are matched** on the generators of a structure, in both orders and
every flavour, where both have a strong domain antichain on them. -/
theorem signedMatched_of_isBendStep (h : Stage.IsBendStep A B)
    (hA : A.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s)
    (hB : B.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s)
    (hAs : HasStrongDomainAntichain A.diagram (A.spinSet s))
    (hBs : HasStrongDomainAntichain B.diagram (B.spinSet s)) (f : Flavour) :
    SignedMatched f (⟨A.diagram, closure A.side, A.sideᶜ, A.map, A.spinSet s⟩ : PlacedSet M.carrier)
        ⟨B.diagram, closure B.side, B.sideᶜ, B.map, B.spinSet s⟩ ∧
      SignedMatched f
        (⟨B.diagram, closure B.side, B.sideᶜ, B.map, B.spinSet s⟩ : PlacedSet M.carrier)
        ⟨A.diagram, closure A.side, A.sideᶜ, A.map, A.spinSet s⟩ := by
  obtain ⟨ψ, q, g, hψ, hq, hl, hu, hw, ⟨m, hqm⟩, -, hmap, hBw, hfix, a, b, ha, hb⟩ := id h
  have hsets : IsStabilisedSet g (A.spinSet s) (B.spinSet s) := fun x y hxy =>
    ⟨fun hx => Stage.mem_spinSet_of_over hψ hl hu hw hmap hBw hfix ha hb hxy hx, fun hy => by
      obtain ⟨t, ht, -⟩ := Stage.existsUnique_mem_spinSet hA.1 x
      obtain rfl : t = s := (Stage.existsUnique_mem_spinSet hB.1 y).unique
        (Stage.mem_spinSet_of_over hψ hl hu hw hmap hBw hfix ha hb hxy ht) hy
      exact ht⟩
  obtain ⟨N₁, hN₁⟩ := hAs.exists_hasMultiplicityBound
  obtain ⟨N₂, hN₂⟩ := hBs.exists_hasMultiplicityBound
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData A.diagram
  obtain ⟨J₀, hJ₀⟩ := exists_isPlusRegular A₀
  obtain ⟨c, hc, hdis, A₁, J₁, hc₁, hJ₁, o₀, o₁, -, -, horb⟩ :=
    NeckSigns.exists_model_levelOrbits_diskSign A.k_eq_one hA.2.1 hJ₀ m (max N₁ N₂)
  obtain ⟨Φ, hΦ, hval, himg⟩ :=
    exists_modelDiffeomorph_eqOn (hc := hc) (hdis := hdis) hmap hBw.symm m hqm hc₁
  obtain ⟨-, hΦl, hΦu, -⟩ := id hΦ
  obtain ⟨hD₁, hk₁⟩ := admissible_and_k_of_isStabilisationAt A.k_eq_one hA.2.1
    (isStabilisationAt_model hc hdis)
  set S₁ := modelGenerator hc hdis '' A.spinSet s
  have himg₁ : IsImageSet Φ S₁ (B.spinSet s) := himg _ _ hsets
  have hcl₁ : IsClassClosed (modelDiagram A.diagram c hc hdis) S₁ :=
    (Stage.isClassClosed_spinSet hB.1 s).of_isImageSet hΦ himg₁
  have hanti₁ : HasStrongDomainAntichain (modelDiagram A.diagram c hc hdis) S₁ :=
    hBs.of_isImageSet hΦ himg₁
  have hN₁' : HasMultiplicityBound (max N₁ N₂) A.diagram (A.spinSet s) :=
    fun x hx y hy φ F hμ hF h0 i =>
      (hN₁ x hx y hy φ F hμ hF h0 i).trans (by exact_mod_cast le_max_left N₁ N₂)
  have hN₂' : HasMultiplicityBound (max N₁ N₂) (modelDiagram A.diagram c hc hdis) S₁ :=
    fun x hx y hy φ F hμ hF h0 i =>
    (hN₂.of_isImageSet hΦ himg₁ x hx y hy φ F hμ hF h0 i).trans
      (by exact_mod_cast le_max_right N₁ N₂)
  -- the model, placed
  set Pm : PlacedSet M.carrier :=
    ⟨(modelDiagram A.diagram c hc hdis), closure B.side, B.sideᶜ, B.map ∘ Φ, S₁⟩
  have hemb : Topology.IsEmbedding (B.map ∘ Φ) :=
    B.placed.isEmbedding.comp Φ.toHomeomorph.isEmbedding
  obtain ⟨τl, hτl⟩ :=
    exists_equiv_placed (ι := B.map) (show Injective (⇑Φ) from Φ.injective)
      (modelDiagram A.diagram c hc hdis).lower_disjoint B.diagram.lower_disjoint hΦl
  obtain ⟨τu, hτu⟩ :=
    exists_equiv_placed (ι := B.map) (show Injective (⇑Φ) from Φ.injective)
      (modelDiagram A.diagram c hc hdis).upper_disjoint B.diagram.upper_disjoint hΦu
  have hel := fun i =>
    hemb.comp ((modelDiagram A.diagram c hc hdis).lower_isSmoothEmbedding i).isEmbedding
  have heu := fun i =>
    hemb.comp ((modelDiagram A.diagram c hc hdis).upper_isSmoothEmbedding i).isEmbedding
  have hBl := fun i => B.placed.isEmbedding.comp (B.diagram.lower_isSmoothEmbedding i).isEmbedding
  have hBu := fun i => B.placed.isEmbedding.comp (B.diagram.upper_isSmoothEmbedding i).isEmbedding
  set R : Set A.diagram.Surface := connectedComponentIn
    (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ (A.diagram.w m) \
      range A.diagram.w with hR
  have hqR : q ∈ R := ⟨hqm, fun hq' => by
    obtain ⟨_, _, _, hp', -⟩ := hmap
    exact hp' (Or.inr hq')⟩
  have hU := isRegionMap_oldPiece (hc := hc) (hdis := hdis)
  -- pulled back duality
  have hpull : ∀ (θ : C(M.carrier, Circle)) (G : (modelDiagram A.diagram c hc hdis).Surface → ℤ)
      (T' : M.carrier → ℤ) (F : A.diagram.Surface → ℤ) (n : ℤ),
      (∀ p ∈ offCurves (range ∘ (modelDiagram A.diagram c hc hdis).lower)
          (range ∘ (modelDiagram A.diagram c hc hdis).upper), T' (B.map (Φ p)) = G p) →
      (∀ p ∈ offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper),
        ∀ p' ∈ connectedComponentIn (offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper))
          p, F p' = F p) →
      (∀ p ∈ (oldPiece c).source ∩ offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper),
        G (oldPiece c p) = F p + n) →
      HasChernPairing.IsDual (closure B.side) B.sideᶜ
        (fun i => (B.map ∘ Φ) ∘ (modelDiagram A.diagram c hc hdis).lower i)
        (fun i => (B.map ∘ Φ) ∘ (modelDiagram A.diagram c hc hdis).upper i) T'
        (fun y => (θ y : ℂ)) →
      ∃ T : M.carrier → ℤ,
        (∀ p ∈ offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper),
          T (A.map p) = F p) ∧
        HasChernPairing.IsDual (closure A.side) A.sideᶜ (fun i => A.map ∘ A.diagram.lower i)
          (fun i => A.map ∘ A.diagram.upper i) T fun y => (θ y : ℂ) := by
    intro θ G T' F n hT' hF hGF hd
    obtain ⟨T, hTd, hTv, -⟩ := exists_isDual_pullback
      (_root_.Manifold.Orientation.ofOther M.orientation) hA.1 hψ hq hl hu hmap hfix θ
      (hd.congr_range hel hBl heu hBu (τ := τl.symm) (σ := τu.symm)
        (fun i => by rw [hτl, τl.apply_symm_apply]) fun i => by rw [hτu, τu.apply_symm_apply])
    have hinj := A.placed.isEmbedding.injective
    have hTc : ∀ p ∈ offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper),
        ∀ p' ∈ connectedComponentIn (offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper))
          p, T p' = T p := fun p hp p' hp' => by
      have := eq_on_regions_of_isDual A hTd p hp p' hp'
      rwa [hinj.extend_apply, hinj.extend_apply] at this
    have hout : ∀ p ∈ offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper), p ∉ R →
        T p = F p + n := fun p hp hpR => by
      obtain ⟨hps, hΦp⟩ := hval p hpR
      rw [← hGF p ⟨hps, hp⟩, ← hT' _ (hU.1 p ⟨hps, hp⟩).2, hΦp]
      exact (hTv p (fun h' => hp h') fun e => hpR (e ▸ hqR)).2
    have hTF : ∀ p ∈ offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper),
        T p = F p + n := fun p hp => by
      by_cases hpR : p ∈ R
      · have hwo := A.diagram.w_notMem m
        have hpc : p ∈ connectedComponentIn
            (offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper)) (A.diagram.w m) := by
          rw [offCurves_eq]
          exact hpR.1
        rw [hTc _ hwo p hpc, hF _ hwo p hpc]
        exact hout _ hwo fun h' => h'.2 (mem_range_self m)
      · exact hout p hp hpR
    refine ⟨extend A.map F 0, fun p _ => hinj.extend_apply F 0 p, Orientation.isDual_congr
      (Orientation.isDual_add_const hTd (-n)) ?_⟩
    rw [A.surface_sdiff_circles]
    rintro _ ⟨p, hp, rfl⟩
    simp only [hinj.extend_apply]
    have := hTF p (fun h' => hp h')
    omega
  obtain ⟨h₁, h₂⟩ := signedMatched_of_levelOrbits
    (P := (⟨A.diagram, closure A.side, A.sideᶜ, A.map, A.spinSet s⟩ : PlacedSet M.carrier))
    (Q := Pm) (f := f) A.k_eq_one hk₁ hD₁ (Stage.isClassClosed_spinSet hA.1 s) hcl₁ (Or.inl hAs)
    (Or.inl hanti₁) hN₁' hN₂' (modelGenerator hc hdis)
    (fun x => ((modelGenerator hc hdis).injective.mem_set_image).symm) hU
    exists_class_of_oldPiece exists_class_oldPiece hpull
    (by
      intro θ T F G x φ n hT hG hGF hd
      have hper := Diag.isPeriodicDomain_image hemb (φ := extend (B.map ∘ Φ) G 0) (by
        rw [show extend (B.map ∘ Φ) G 0 ∘ (B.map ∘ Φ) = G from
          funext fun p => hemb.injective.extend_apply G 0 p]
        exact hG.isPeriodicDomain
          (fun i => ((modelDiagram A.diagram c hc hdis).isClosed_circles i).1)
          (fun i => ((modelDiagram A.diagram c hc hdis).isClosed_circles i).2) (B := ∅) (by simp))
      have hcs : ∀ {a : Fin (modelDiagram A.diagram c hc hdis).d → Circle →
            (modelDiagram A.diagram c hc hdis).Surface}
          {b : Fin B.diagram.d → Circle → B.diagram.Surface}
          {τ : Fin (modelDiagram A.diagram c hc hdis).d ≃ Fin B.diagram.d},
          (∀ i, range ((B.map ∘ Φ) ∘ a i) = range (B.map ∘ b (τ i))) →
          (B.map ∘ Φ) '' curveUnion (fun i => range (a i)) =
            Manifold3.circleSet fun i => B.map ∘ b i := fun {a b τ} h => by
        rw [curveUnion, image_iUnion]
        exact (iUnion_congr fun i => (range_comp _ _).symm.trans (h i)).trans
          (τ.surjective.iUnion_comp fun i => range (B.map ∘ b i))
      rw [hcs hτl, hcs hτu, image_univ, range_comp B.map Φ,
        (show Surjective (⇑Φ) from Φ.surjective).range_eq, image_univ,
        ← B.closure_inter_compl] at hper
      obtain ⟨θ', hθ'⟩ := exists_isDual_stage B hB.1 hper
      have hθm := hθ'.congr_range hBl hel hBu heu (τ := τl) (σ := τu) hτl hτu
      obtain ⟨T₂, hT₂, hT₂d⟩ := hpull θ' G _ F n
        (fun p _ => hemb.injective.extend_apply G 0 p)
        (fun p hp p' hp' => by
          rw [← hT p hp, ← hT p' (connectedComponentIn_subset _ _ hp')]
          exact eq_on_regions_of_isDual A hd p hp p' hp') hGF hθm
      refine ⟨_, θ', fun p _ => hemb.injective.extend_apply G 0 p, hθm,
        fun δ => map_eq_of_isDual_stage A hA.1 δ (Orientation.isDual_congr hT₂d ?_) hd⟩
      rw [A.surface_sdiff_circles]
      rintro _ ⟨p, hp, rfl⟩
      exact (hT p fun h' => hp h').trans (hT₂ p fun h' => hp h').symm)
    m m hJ₀ hJ₁ o₀ o₁ (fun x _ y _ n _ hn => by
      obtain ⟨e, he⟩ := horb x y n hn
      refine ⟨e, fun O φ φ' hμ hO hO' => ⟨(he O φ φ' hμ hO hO').1, ?_⟩⟩
      obtain ⟨F, hF⟩ := exists_isDomain φ
      obtain ⟨G, hG⟩ := exists_isDomain φ'
      exact ⟨F, G, 0, hF, hG, fun p hp => by
        rw [add_zero]
        exact (he O φ φ' hμ hO hO').2 F G hF hG p hp.2 (oldPiece_source_subset c hp.1)⟩)
  -- the model and the stage at the bend
  have h₃ : SignedMatched f Pm
      ⟨B.diagram, closure B.side, B.sideᶜ, B.map, B.spinSet s⟩ :=
    signedMatched_of_isPointedDiffeomorphism (P := Pm)
      (Q := ⟨B.diagram, closure B.side, B.sideᶜ, B.map, B.spinSet s⟩) Φ hΦ hk₁ himg₁ hemb rfl rfl
      rfl hcl₁ (Or.inl hanti₁) (Stage.isClassClosed_spinSet hB.1 s) (Or.inl hBs)
  have himg₂ : IsImageSet Φ.symm (B.spinSet s) S₁ := fun hd x y p hx hy => by
    refine (himg₁ hd.symm y x (fun i => Φ.symm (p (Fin.cast hd i))) hy ?_).symm
    rw [hx]
    exact congrArg SymmetricProductSpace.mk (funext fun i => by simp)
  have h₄ : SignedMatched f
      (⟨B.diagram, closure B.side, B.sideᶜ, B.map, B.spinSet s⟩ : PlacedSet M.carrier) Pm :=
    signedMatched_of_isPointedDiffeomorphism (Q := Pm)
      (P := ⟨B.diagram, closure B.side, B.sideᶜ, B.map, B.spinSet s⟩) Φ.symm
      (isPointedDiffeomorphism_symm hΦ) B.k_eq_one himg₂ B.placed.isEmbedding
      (funext fun p => by simp [Pm]) rfl rfl (Stage.isClassClosed_spinSet hB.1 s) (Or.inl hBs)
      hcl₁ (Or.inl hanti₁)
  have hkm : 0 < Pm.diagram.k :=
    show 0 < (modelDiagram A.diagram c hc hdis).k by rw [hk₁]; exact one_pos
  exact ⟨h₁.trans h₃ hkm fun hne _ => hne.image _, h₄.trans h₂ hkm fun _ hne => hne.image _⟩

end FurtherProofs.DInvariant.FloerTheory.HFInvariance

end

/-
Systems of circles of a based surface that kill each other are joined by isotopies and slides.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Descent
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CappedSlide

/-!
# Chains of systems

Two systems of circles of a based surface bound discs in the same compression body, off the arc at
the basepoint, when they kill each other on the surface without this point. Then isotopies off the
basepoint and handleslides lead from one to the other. A handleslide of one circle over a second one
is an isotopy of the first circle after surgery on the second one.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSystem`: systems of circles.
* `FurtherProofs.FloerNaturality.IsSystemMove`: isotopies and slides, read by trivial
  diffeomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.exists_systemMoves`: the chain of moves.
-/

noncomputable section

open FurtherProofs.DInvariant
open Set Function Topology TopologicalSpace Canon FloerAnalysis Sutured.Slides
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

variable {F : BasedSurface} {n m : ℕ}

/-- A system of circles of a based surface: they are disjoint, miss the basepoint and do not
separate the surface together. -/
structure IsSystem (a : Fin n → SimpleClosedCurve (𝓡 2) F) : Prop where
  disjoint : Pairwise fun i j => Disjoint (a i).range (a j).range
  notMem : ∀ i, F.point ∉ (a i).range
  isConnected : IsConnected (⋃ i, (a i).range)ᶜ

/-- Two systems that differ by an isotopy off the basepoint, or in one circle only, which is
isotopic to the new one after surgery on a second circle, off the basepoint and the others. -/
structure IsSystemMove (a b : Fin n → SimpleClosedCurve (𝓡 2) F) : Prop where
  left : IsSystem a
  right : IsSystem b
  move : (∃ g : F.Diffeo F, g.IsTrivial ∧ ∀ i, g '' (a i).range = (b i).range) ∨
    ∃ i j, i ≠ j ∧ (∀ l ≠ j, (b l).range = (a l).range) ∧
      ∀ K : Cut F, K.curve.range = (a i).range → ∃ h : K.base.Diffeo K.base, h.IsTrivial ∧
        h '' (K.cap.toFun '' (a j).range) = K.cap.toFun '' (b j).range ∧
        ∀ l, l ≠ i → l ≠ j → ∀ x ∈ (a l).range, h (K.cap.toFun x) = K.cap.toFun x

/-- A system stays one under renumbering. -/
theorem IsSystem.comp {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : IsSystem a) (τ : Fin m ≃ Fin n) :
    IsSystem (a ∘ τ) :=
  ⟨h.disjoint.comp_of_injective τ.injective, fun i => h.notMem _, by
    rw [show (⋃ i, ((a ∘ τ) i).range) = ⋃ i, (a i).range from
      τ.surjective.iUnion_comp fun i => (a i).range]
    exact h.isConnected⟩

/-- A move stays one under renumbering. -/
theorem IsSystemMove.comp {a b : Fin n → SimpleClosedCurve (𝓡 2) F} (h : IsSystemMove a b)
    (τ : Fin m ≃ Fin n) : IsSystemMove (a ∘ τ) (b ∘ τ) := by
  refine ⟨h.left.comp τ, h.right.comp τ, ?_⟩
  rcases h.move with ⟨g, hg, hab⟩ | ⟨i, j, hij, hl, hK⟩
  · exact .inl ⟨g, hg, fun i => hab _⟩
  · refine .inr ⟨τ.symm i, τ.symm j, τ.symm.injective.ne hij, fun l hlj => hl _ fun h => hlj ?_,
      fun K hKi => ?_⟩
    · rw [← h, τ.symm_apply_apply]
    · obtain ⟨h, hh, hj, hfix⟩ := hK K (by simpa using hKi)
      exact ⟨h, hh, by simpa using hj, fun l hi hj => hfix _ (fun e => hi (by
        rw [← e, τ.symm_apply_apply])) fun e => hj (by rw [← e, τ.symm_apply_apply])⟩

/-- What is killed stays killed on a homeomorphic space. -/
theorem _root_.Sutured.Slides.IsKilledBy.preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} {A : ι → Set X} {S : Set X} (h : IsKilledBy A S) (e : Y ≃ₜ X) :
    IsKilledBy (fun i => e ⁻¹' A i) (e ⁻¹' S) := fun G _ φ hφ hA => by
  have hback : (fun a b => φ (e.symm (e a)) (e.symm (e b))) = φ := by simp
  have h' := h G (fun x y => φ (e.symm x) (e.symm y)) (isLocalCocycle_comap hφ e.symm.continuous)
    fun i => by
      have := Killed.map_homeomorph (φ := fun x y => φ (e.symm x) (e.symm y)) e (A := e ⁻¹' A i)
        (by simpa using hA i)
      rwa [image_preimage_eq _ e.surjective] at this
  have := Killed.comap (A := e ⁻¹' S) e.continuous (by rwa [image_preimage_eq _ e.surjective])
  exact hback ▸ this

section Reading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)

/-- The Riemann surface without the basepoint. -/
private def punctured : Opens S := ⟨{Φ.symm F.point}ᶜ, isOpen_compl_singleton⟩

/-- The circles of the punctured Riemann surface are those of the based surface. -/
private def Reads (γ : Fin n → Circle → punctured Φ) (a : Fin n → SimpleClosedCurve (𝓡 2) F) :
    Prop :=
  ∀ i, (range fun u => Φ (γ i u)) = (a i).range

variable {Φ}

/-- Curves off the basepoint are smooth circles of the punctured Riemann surface. -/
private theorem exists_reads_circle {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    (ha : ∀ i, F.point ∉ (a i).range) :
    ∃ γ : Fin n → Circle → punctured Φ, Reads Φ γ a ∧
      ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i) := by
  have hS : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  choose c hc hca using fun i => exists_circle_of_curve Φ (a i)
  have hmem : ∀ i u, c i u ∈ punctured Φ := fun i u h => ha i (hca i ▸
    ⟨_, mem_range_self u, (congrArg Φ h).trans (Φ.apply_symm_apply _)⟩)
  exact ⟨fun i u => ⟨c i u, hmem i u⟩, fun i => (range_comp Φ (c i)).trans (hca i), fun i =>
    FloerTheory.AbsoluteGrading.isSmoothEmbedding_codRestrict (hc i) (hmem i)⟩

/-- The punctured Riemann surface is an open part of the based surface. -/
private theorem isOpenEmbedding_punctured :
    IsOpenEmbedding fun x : punctured Φ => Φ (x : S) :=
  Φ.toHomeomorph.isOpenEmbedding.comp (punctured Φ).isOpen.isOpenEmbedding_subtypeVal

/-- The punctured Riemann surface is the based surface without its point. -/
private theorem range_punctured : (range fun x : punctured Φ => Φ (x : S)) = {F.point}ᶜ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ h
    exact x.2 ((Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm h))
  · intro hy
    exact ⟨⟨Φ.symm y, fun h => hy (Φ.symm.injective h)⟩, Φ.apply_symm_apply y⟩

/-- The circles as preimages of the curves. -/
private theorem Reads.preimage {γ : Fin n → Circle → punctured Φ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : Reads Φ γ a) (i : Fin n) :
    (fun x : punctured Φ => Φ (x : S)) ⁻¹' (a i).range = range (γ i) := by
  rw [← h i, range_comp' (fun x : punctured Φ => Φ (x : S)) (γ i),
    preimage_image_eq _ isOpenEmbedding_punctured.injective]

/-- The complement of the circles as a preimage. -/
private theorem Reads.preimage_compl {γ : Fin n → Circle → punctured Φ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : Reads Φ γ a) :
    (fun x : punctured Φ => Φ (x : S)) ⁻¹' (⋃ i, (a i).range)ᶜ = (⋃ i, range (γ i))ᶜ := by
  rw [Set.preimage_compl, preimage_iUnion]
  exact congrArg compl (iUnion_congr h.preimage)

/-- The circles of a system are a complete system of the punctured Riemann surface. -/
private theorem isCompleteSystem_of_reads {γ : Fin n → Circle → punctured Φ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : Reads Φ γ a) (ha : IsSystem a)
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) : IsCompleteSystem γ := by
  refine ⟨hγ, fun i j hij => ?_, fun p hp hc => ?_⟩
  · show Disjoint (range (γ i)) (range (γ j))
    rw [← h.preimage i, ← h.preimage j]
    exact (ha.disjoint hij).preimage _
  set j : punctured Φ → F := fun x => Φ (x : S)
  have : LocallyConnectedSpace (punctured Φ) := ChartedSpace.locallyConnectedSpace ℂ _
  set V := connectedComponentIn (⋃ i, range (γ i))ᶜ p
  have hO : IsOpen (⋃ i, range (γ i))ᶜ :=
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hγ i).isEmbedding.continuous).isClosed).isOpen_compl
  have hVO : IsOpen (j '' V) := isOpenEmbedding_punctured.isOpenMap _ hO.connectedComponentIn
  have hpV : p ∈ V := mem_connectedComponentIn hp
  have hsub := ha.isConnected.isPreconnected.subset_of_closure_inter_subset hVO
    ⟨j p, h.preimage_compl.symm.subset hp, mem_image_of_mem j hpV⟩ ?_
  · obtain ⟨x, -, hx⟩ := hsub (show F.point ∈ (⋃ i, (a i).range)ᶜ from fun h' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact ha.notMem i hi)
    exact range_punctured.subset (mem_range_self x) hx
  · rintro y ⟨hy, hy'⟩
    have hcl := (hc.image isOpenEmbedding_punctured.continuous).isClosed
    obtain ⟨x, hx, rfl⟩ := hcl.closure_subset_iff.2 (image_mono subset_closure) hy
    have ht : IsPreconnected (closure V ∩ (⋃ i, range (γ i))ᶜ) :=
      isPreconnected_connectedComponentIn.subset_closure
        (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left
    exact mem_image_of_mem j (ht.subset_connectedComponentIn ⟨subset_closure hpV, hp⟩
      inter_subset_right ⟨hx, h.preimage_compl.subset hy'⟩)

/-- The curves of a complete system of the punctured Riemann surface are a system. -/
private theorem isSystem_of_reads {γ : Fin n → Circle → punctured Φ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : Reads Φ γ a) (hγ : IsCompleteSystem γ) :
    IsSystem a := by
  set j : punctured Φ → F := fun x => Φ (x : S)
  have himage : ∀ i, (a i).range = j '' range (γ i) := fun i =>
    (h i).symm.trans (range_comp j (γ i))
  have hw : ∀ i, F.point ∉ (a i).range := fun i hi => by
    rw [himage] at hi
    exact range_punctured.subset (image_subset_range _ _ hi) rfl
  refine ⟨fun i k hik => ?_, hw, ?_⟩
  · show Disjoint (a i).range (a k).range
    rw [himage, himage]
    exact (disjoint_image_iff isOpenEmbedding_punctured.injective).2 (hγ.disjoint hik)
  set O : Set F := (⋃ i, (a i).range)ᶜ
  have hO : IsOpen O :=
    (isClosed_iUnion_of_finite fun i => (a i).isCompact_range.isClosed).isOpen_compl
  have hwO : F.point ∈ O := fun h' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact hw i hi
  have : LocallyConnectedSpace F := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  suffices hsub : O ⊆ connectedComponentIn O F.point by
    rw [hsub.antisymm (connectedComponentIn_subset _ _)]
    exact isConnected_connectedComponentIn_iff.2 hwO
  intro p hp
  by_contra hpw
  have hCw : Disjoint (connectedComponentIn O F.point) (connectedComponentIn O p) :=
    disjoint_left.2 fun z hz hz' => hpw (by
      rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq hz']
      exact mem_connectedComponentIn hp)
  have hcl : closure (connectedComponentIn O p) ⊆ range j := by
    rw [range_punctured, subset_compl_singleton_iff]
    exact disjoint_left.1 (hCw.closure_right hO.connectedComponentIn)
      (mem_connectedComponentIn hwO)
  obtain ⟨p', rfl⟩ := hcl (subset_closure (mem_connectedComponentIn hp))
  refine hγ.reaches p' (h.preimage_compl.subset hp) ?_
  have hK : IsCompact (j ⁻¹' closure (connectedComponentIn O (j p'))) := by
    rw [isOpenEmbedding_punctured.isInducing.isCompact_iff]
    exact (image_preimage_eq_of_subset hcl).symm ▸ isClosed_closure.isCompact
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_
      (isClosed_closure.preimage isOpenEmbedding_punctured.continuous))
  refine fun x hx => subset_closure ?_
  refine (isPreconnected_connectedComponentIn.image j
    isOpenEmbedding_punctured.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem j (mem_connectedComponentIn (h.preimage_compl.subset hp))) ?_
    (mem_image_of_mem j hx)
  rintro _ ⟨y, hy, rfl⟩
  exact h.preimage_compl.symm.subset (connectedComponentIn_subset _ _ hy)

/-- Two circles of a system do not separate the surface. -/
private theorem isPreconnected_compl_pair {γ : Fin n → Circle → punctured Φ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : Reads Φ γ a) (hγ : IsCompleteSystem γ)
    (i k : Fin n) : IsPreconnected ((a i).range ∪ (a k).range)ᶜ := by
  have hd : Dense (⋃ i, range fun u => (γ i u : S))ᶜ := dense_compl_iUnion_range
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (fun i => FloerTheory.AbsoluteGrading.isSmoothEmbedding_coe_comp (hγ.isSmoothEmbedding i))
      fun i k hik => by
        beta_reduce
        rw [range_comp' Subtype.val (γ i), range_comp' Subtype.val (γ k)]
        exact (disjoint_image_iff Subtype.val_injective).2 (hγ.disjoint hik))
  have hd' : Dense (⋃ i, (a i).range)ᶜ := by
    refine (Φ.surjective.denseRange.dense_image Φ.continuous hd).mono ?_
    rintro _ ⟨x, hx, rfl⟩ hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    obtain ⟨u, hu⟩ := (h i).symm.subset hi
    exact hx (mem_iUnion.2 ⟨i, u, Φ.injective hu⟩)
  exact (isSystem_of_reads h hγ).isConnected.isPreconnected.subset_closure
    (compl_subset_compl.2 (union_subset (subset_iUnion (fun i => (a i).range) i)
      (subset_iUnion (fun i => (a i).range) k))) fun x _ => hd' x

/-- A move of systems on the Riemann surface is one on the based surface. -/
private theorem exists_isSystemMove [CompactSpace S] {γ γ' : Fin n → Circle → punctured Φ}
    {a a' : Fin n → SimpleClosedCurve (𝓡 2) F} (h : Reads Φ γ a) (h' : Reads Φ γ' a')
    (hs : IsSystemStep γ γ') : ∃ τ : Equiv.Perm (Fin n), IsSystemMove a (a' ∘ τ) := by
  obtain ⟨hγ, hγ', hmove⟩ := hs
  have ha := isSystem_of_reads h hγ
  have ha' := isSystem_of_reads h' hγ'
  rcases hmove with ⟨G, hG, h0, h1, ht⟩ | ⟨τ, i, k, hik, hl, U, P, hU, hsub, hinj, hP, -, -, hdis,
    hbd⟩
  · have hval : ∀ {H H' : Fin n → Circle → punctured Φ},
        (range fun i => range (H i)) = (range fun i => range (H' i)) →
          (range fun i => range fun u => (H i u : S)) =
            range fun i => range fun u => (H' i u : S) :=
      fun {H H'} e => by
        have := congrArg (image (image (Subtype.val : punctured Φ → S))) e
        simpa only [← range_comp, comp_def] using this
    have hS : IsSmoothCircleIsotopy ({Φ.symm F.point} : Set S) (fun i u => (γ i u : S))
        fun i u => (γ' i u : S) :=
      ⟨fun i p => (G i p : S), fun i => contMDiff_subtype_val.comp (hG i), hval h0, hval h1,
        fun t ht' => ⟨fun i => ⟨FloerTheory.AbsoluteGrading.isSmoothEmbedding_coe_comp
          ((ht t ht').1 i).1, disjoint_left.2 (by rintro _ ⟨u, rfl⟩; exact (G i (t, u)).2)⟩,
          fun i k hik => by
            beta_reduce
            rw [range_comp' Subtype.val fun u => G i (t, u),
              range_comp' Subtype.val fun u => G k (t, u)]
            exact (disjoint_image_iff Subtype.val_injective).2 ((ht t ht').2 hik)⟩⟩
    obtain ⟨D, hD, hD', hD0, hfix, hcarry⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
      isClosed_singleton isCompact_univ (subset_univ _) hS
    obtain ⟨g, hg, hgD⟩ := BasedSurface.exists_isTrivial_of_diffeotopy Φ D hD hD' hD0
      fun t => hfix t _ rfl
    have hex : ∀ i, ∃ k, (a' k).range = g '' (a i).range := fun i => by
      obtain ⟨k, hk⟩ := hcarry.subset (mem_range_self i)
      refine ⟨k, ?_⟩
      rw [← h' k, ← h i, ← range_comp, range_comp' Φ fun u => (γ' k u : S),
        show (range fun u => (γ' k u : S)) = D 1 '' range fun u => (γ i u : S) from hk,
        ← range_comp, ← range_comp]
      exact congrArg range (funext fun u => (hgD _).symm)
    choose τ hτ using hex
    have hτi : Injective τ := fun i k hik => by
      by_contra hne
      have e : (a i).range = (a k).range := g.toDiffeomorph.injective.image_injective
        ((hτ i).symm.trans ((congrArg (fun l => (a' l).range) hik).trans (hτ k)))
      exact disjoint_left.1 (ha.disjoint hne) ⟨0, rfl⟩ (e ▸ ⟨0, rfl⟩)
    let τ' : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi)
    exact ⟨τ', ha, ha'.comp τ', .inl ⟨g, hg, fun i => (hτ i).symm⟩⟩
  · set j : punctured Φ → F := fun x => Φ (x : S)
    have hjγ : ∀ l, j '' range (γ l) = (a l).range := fun l => (range_comp j (γ l)).symm.trans (h l)
    have hjγ' : ∀ l, j '' range (γ' l) = (a' l).range := fun l =>
      (range_comp j (γ' l)).symm.trans (h' l)
    refine ⟨τ, ha, ha'.comp τ, .inr ⟨i, k, hik, fun l hlk => ?_, fun K hK => ?_⟩⟩
    · exact (hjγ' _).symm.trans ((congrArg (image j) (hl l hlk)).trans (hjγ l))
    set W : Set F := insert F.point (⋃ l, ⋃ (_ : l ≠ i ∧ l ≠ k), (a l).range)
    have hW : IsClosed W := isClosed_singleton.union (isClosed_iUnion_of_finite fun l =>
      isClosed_iUnion_of_finite fun _ => (a l).isCompact_range.isClosed)
    have hPW : Disjoint ((fun z => j (P z)) '' Manifold3.discWithHoles 2) W := disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩ (hx | hx)
      · exact range_punctured.subset (mem_range_self (P z)) hx
      · obtain ⟨l, ⟨hli, hlk⟩, hl'⟩ := mem_iUnion₂.1 hx
        exact disjoint_left.1 (hdis l hli hlk) (mem_image_of_mem P hz) (h.preimage l ▸ hl')
    obtain ⟨f, hf, hfk, hfix⟩ := K.exists_isTrivial_of_pants (P := fun z => j (P z)) (a := a k)
      (b := a' (τ k)) (isOpenEmbedding_punctured.continuous.comp_continuousOn
        (hP.continuousOn.mono hsub)) (isOpenEmbedding_punctured.injective.comp_injOn
        (hinj.mono hsub)) (by
          have := congrArg (image (image j)) hbd
          simpa only [image_insert_eq, image_singleton, image_image, hjγ, hjγ', hK] using this)
      (hK ▸ isPreconnected_compl_pair h hγ i k) hW (mem_insert _ _) hPW
    exact ⟨f, hf, hfk, fun l hli hlk x hx => hfix x (.inr (mem_iUnion₂.2 ⟨l, ⟨hli, hlk⟩, hx⟩))⟩

/-- A chain of moves on the Riemann surface is one on the based surface. -/
private theorem exists_chain [CompactSpace S] {γ γ' : Fin n → Circle → punctured Φ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : Reads Φ γ a)
    (hs : Relation.ReflTransGen IsSystemStep γ γ') (hγ : IsCompleteSystem γ) :
    ∀ {a' : Fin n → SimpleClosedCurve (𝓡 2) F}, Reads Φ γ' a' →
      ∃ τ : Equiv.Perm (Fin n), Relation.ReflTransGen IsSystemMove a (a' ∘ τ) := by
  have hS : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  induction hs with
  | refl =>
    intro a' h'
    obtain ⟨τ, hτ⟩ := exists_isSystemMove h h' (hγ.isSystemStep hγ rfl)
    exact ⟨τ, .single hτ⟩
  | @tail δ ε _ hstep ih =>
    intro a' h'
    choose b hb using fun i => exists_curve Φ
      (FloerTheory.AbsoluteGrading.isSmoothEmbedding_coe_comp (hstep.1.isSmoothEmbedding i))
    have hb' : Reads Φ δ b := fun i => (range_comp Φ fun u => (δ i u : S)).trans (hb i).symm
    obtain ⟨τ, hτ⟩ := ih hb'
    obtain ⟨τ', hτ'⟩ := exists_isSystemMove hb' h' hstep
    exact ⟨τ.trans τ', hτ.tail (hτ'.comp τ)⟩

end Reading

/-- **Systems that kill each other off the basepoint** are joined by moves. -/
theorem exists_systemMoves {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    {b : Fin m → SimpleClosedCurve (𝓡 2) F} (ha : IsSystem a) (hb : IsSystem b)
    (hab : ∀ j, IsKilledBy (fun i => (Subtype.val ⁻¹' (a i).range : Set ({F.point}ᶜ : Set F)))
      (Subtype.val ⁻¹' (b j).range))
    (hba : ∀ i, IsKilledBy (fun j => (Subtype.val ⁻¹' (b j).range : Set ({F.point}ᶜ : Set F)))
      (Subtype.val ⁻¹' (a i).range)) :
    ∃ τ : Fin n ≃ Fin m, Relation.ReflTransGen IsSystemMove a (b ∘ τ) := by
  obtain ⟨S, _, _, _, _, _, ⟨Φ⟩⟩ := F.exists_complexStructure
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  obtain ⟨γ, hγ, hγs⟩ := exists_reads_circle (Φ := Φ) ha.notMem
  obtain ⟨δ, hδ, hδs⟩ := exists_reads_circle (Φ := Φ) hb.notMem
  have hγc := isCompleteSystem_of_reads hγ ha hγs
  have hδc := isCompleteSystem_of_reads hδ hb hδs
  let e : punctured Φ ≃ₜ ({F.point}ᶜ : Set F) :=
    (isOpenEmbedding_punctured (Φ := Φ)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr range_punctured)
  have hpre : ∀ A : Set F, e ⁻¹' (Subtype.val ⁻¹' A) =
      (fun x : punctured Φ => Φ (x : S)) ⁻¹' A := fun _ => rfl
  obtain ⟨τ, hτ⟩ := systemsJoined_of_killed hγc hδc
    (fun j => by simpa only [hpre, hγ.preimage, hδ.preimage] using (hab j).preimage e)
    fun i => by simpa only [hpre, hγ.preimage, hδ.preimage] using (hba i).preimage e
  obtain ⟨τ', hτ'⟩ := exists_chain hγ hτ hγc (a' := b ∘ τ) fun i => hδ (τ i)
  exact ⟨τ'.trans τ, hτ'⟩

end FurtherProofs.FloerNaturality

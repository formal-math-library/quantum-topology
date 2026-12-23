import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmoothPants
import Canon.Lemmas.Links3.Proofs.Heegaard.Handleslide
import Canon.Lemmas.Links3.Proofs.Heegaard.PointedDiagram
import Canon.Lemmas.Sutured.Moves.MoveAlgebra

/-!
# Isotopies and handleslides of pointed Heegaard diagrams

The moves of a pointed diagram on a smooth surface that keep the surface and the base points are the
isotopies and handleslides of the pointed diagram on a Riemann surface that is isomorphic to it. A
diagram on a smooth surface changes by its circles, as subsets of the surface, and one on a Riemann
surface by its parametrised circles, which enter through their images.

## Main results

* `Published3.Links.Heegaard.exists_isCircleHandleslide`,
  `Published3.Links.Heegaard.isSmoothHandleslide_of_isCircleHandleslide`: a handleslide of smooth
  circles over an embedded pair of pants is one over a smooth pair of pants.
* `Published3.Links.Heegaard.IsIsomorphism.exists_pointedDiagram`,
  `Published3.Links.Heegaard.IsIsomorphism.exists_isIsotopyOrHandleslide`: each kind of move gives
  one of the other kind.
* `Published3.Links.Heegaard.IsIsomorphism.isIsotopyOrHandleslide_iff`: up to isomorphism the two
  kinds of moves lead to the same diagrams.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon Canon.Floer.Heegaard Sutured.Nice

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

section CurveChange

variable {H K : PointedHeegaardDiagram} {Θ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ K.surface}

/-- The condition on the base points, carried back along a diffeomorphism. -/
theorem existsUnique_base_preimage (hw : Θ '' range H.curves.base = range K.curves.base)
    {A : Set H.surface} {B : Set K.surface} (hB : Θ '' A = B)
    (h : ∀ z ∈ Bᶜ, ∃! i, K.curves.base i ∈ connectedComponentIn Bᶜ z) :
    ∀ z ∈ Aᶜ, ∃! i, H.curves.base i ∈ connectedComponentIn Aᶜ z := by
  intro z hz
  have hAB : Bᶜ = Θ.toHomeomorph '' Aᶜ := by
    rw [← hB, image_compl_eq Θ.toHomeomorph.bijective]
    rfl
  obtain ⟨j, hj, hju⟩ := h (Θ z) (hAB ▸ mem_image_of_mem Θ hz)
  have hcomp : connectedComponentIn Bᶜ (Θ z) = Θ '' connectedComponentIn Aᶜ z := by
    rw [hAB]
    exact (Θ.toHomeomorph.image_connectedComponentIn hz).symm
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hw.symm ▸ mem_range_self (f := K.curves.base) j
  refine ⟨i, ?_, fun i' hi' => injective_base H (Θ.injective ?_)⟩
  · rw [← hi, hcomp] at hj
    exact (Injective.mem_set_image (f := Θ) Θ.injective).1 hj
  · obtain ⟨j', hj'⟩ := hw ▸ mem_image_of_mem Θ (mem_range_self (f := H.curves.base) i')
    have hmem : K.curves.base j' ∈ connectedComponentIn Bᶜ (Θ z) := by
      rw [hj', hcomp]
      exact mem_image_of_mem Θ hi'
    exact hj'.symm.trans ((congrArg K.curves.base (hju j' hmem)).trans hi.symm)

/-- Circles carried to smooth circles by a diffeomorphism are smooth. -/
theorem exists_circle_preimage {ι κ : Type*} {a : ι → Set H.surface} {c : κ → Set K.surface}
    (ha : (range fun i => Θ '' a i) = range c)
    (hc : ∀ j, ∃ f : Circle → K.surface,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = c j) (i : ι) :
    ∃ f : Circle → H.surface, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = a i := by
  obtain ⟨j, hj⟩ : Θ '' a i ∈ range c := ha ▸ mem_range_self i
  obtain ⟨f, hf, hfr⟩ := hc j
  refine ⟨Θ.symm ∘ f, isSmoothEmbedding_comp Θ.symm hf, ?_⟩
  rw [range_comp, hfr, hj]
  simp [image_image]

/-- The union of the circles, carried along a diffeomorphism. -/
theorem image_iUnion_eq {ι κ : Type*} {a : ι → Set H.surface} {c : κ → Set K.surface}
    (ha : (range fun i => Θ '' a i) = range c) : Θ '' ⋃ i, a i = ⋃ j, c j := by
  rw [image_iUnion, ← sUnion_range, ha, sUnion_range]

/-- Circles that a diffeomorphism carries to the circles of another diagram, with the same base
points, are the circles of a diagram. -/
theorem exists_isCurveChange (hΘ : IsOrientationPreserving H.orientation K.orientation Θ)
    (hw : Θ '' range H.curves.base = range K.curves.base)
    {a b : Fin (H.genus + H.numBasepoints - 1) → Set H.surface}
    (ha : (range fun i => Θ '' a i) = range K.curves.alpha)
    (hb : (range fun i => Θ '' b i) = range K.curves.beta)
    (had : Pairwise (Disjoint on a)) (hbd : Pairwise (Disjoint on b)) :
    ∃ (H' : PointedHeegaardDiagram) (Θ' : H'.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ K.surface),
      H.IsCurveChange ⟨a, b, H.curves.base⟩ H' ∧ IsIsomorphism Θ' := by
  let c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints :=
    ⟨a, b, H.curves.base⟩
  have hα : Θ '' c.alphaUnion = K.curves.alphaUnion := image_iUnion_eq ha
  have hβ : Θ '' c.betaUnion = K.curves.betaUnion := image_iUnion_eq hb
  have hback : ∀ {A : Set H.surface} {B : Set K.surface}, Θ '' A = B → Θ.symm '' B = A :=
      fun h => by
    rw [← h, image_image]
    simp
  have ht : c.IsTransverse H.orientation :=
    isTransverse_map K.isTransverse hΘ.symm_diffeomorph (hback hα) (hback hβ)
  have hbase : ∀ i, c.base i ∈ c.complement := fun i hi => by
    obtain ⟨j, hj⟩ : Θ (H.curves.base i) ∈ range K.curves.base :=
      hw ▸ mem_image_of_mem Θ (mem_range_self i)
    refine K.base_mem_complement j ?_
    rw [hj, ← hα, ← hβ, ← image_union]
    exact mem_image_of_mem Θ hi
  let H' : PointedHeegaardDiagram := { H with
    curves := c
    alpha_circle := exists_circle_preimage ha K.alpha_circle
    beta_circle := exists_circle_preimage hb K.beta_circle
    alpha_disjoint := had
    beta_disjoint := hbd
    isTransverse := ht
    base_mem_complement := hbase
    existsUnique_base_alpha := existsUnique_base_preimage hw hα K.existsUnique_base_alpha
    existsUnique_base_beta := existsUnique_base_preimage hw hβ K.existsUnique_base_beta }
  exact ⟨H', Θ, ⟨_, _, _, _, _, _, _, _, rfl⟩, hΘ, ha, hb, hw⟩

end CurveChange

/-- Disjoint non-empty sets are different. -/
theorem injective_of_disjoint {ι X : Type*} {a : ι → Set X} (ha : Pairwise (Disjoint on a))
    (ha' : ∀ i, (a i).Nonempty) : Injective a := fun i j hij => by_contra fun hne => by
  have h : Disjoint (a i) (a j) := ha hne
  rw [hij, disjoint_self] at h
  exact (ha' j).ne_empty h

/-- Two numbered families of disjoint sets with the same members differ by their numbering. -/
theorem exists_numbering {ι κ X : Type*} {a : ι → Set X} {b : κ → Set X}
    (ha : Pairwise (Disjoint on a)) (hb : Pairwise (Disjoint on b)) (hb' : ∀ j, (b j).Nonempty)
    (h : range a = range b) : ∃ σ : ι ≃ κ, ∀ i, b (σ i) = a i := by
  have ha' : ∀ i, (a i).Nonempty := fun i => by
    obtain ⟨j, hj⟩ := h ▸ mem_range_self (f := a) i
    exact hj ▸ hb' j
  refine ⟨((Equiv.ofInjective a (injective_of_disjoint ha ha')).trans (Equiv.setCongr h)).trans
    (Equiv.ofInjective b (injective_of_disjoint hb hb')).symm, fun i => ?_⟩
  simp [Equiv.apply_ofInjective_symm]

/-- The boundary circles of the standard pair of pants lie in it. -/
theorem mem_discWithHoles {z : ℂ} (h : (‖z‖ = 3 ∨ ‖z‖ = 1 / 4) ∨ ‖z - 1‖ = 1 / 4) :
    z ∈ Manifold3.discWithHoles 2 := by
  have h1 := norm_sub_le z (z - 1)
  have h2 := abs_le.1 (abs_norm_sub_norm_le z (z - 1))
  rw [sub_sub_cancel, norm_one] at h1 h2
  rw [FloerAnalysis.mem_discWithHoles_two]
  rcases h with (h | h) | h <;> rw [h] at h1 h2 ⊢ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A handleslide over a smooth pair of pants is one over an embedded pair of pants, after a
renumbering. -/
theorem exists_isCircleHandleslide {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {A : Set S} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (h : FloerAnalysis.IsSmoothHandleslide A γ γ') :
    ∃ σ : Fin n ≃ Fin m, Manifold3.IsCircleHandleslide univ A γ (γ' ∘ σ) := by
  obtain ⟨σ, i, j, hij, hl, U, P, -, hsub, hinj, hP, -, hPA, hPl, hset⟩ := h
  have : CompactSpace (Manifold3.discWithHoles 2) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_discWithHoles 2)
  let Q : C(Manifold3.discWithHoles 2, S) :=
    ⟨fun z => P z, continuousOn_iff_continuous_domRestrict.1 (hP.continuousOn.mono hsub)⟩
  have hQ : range Q = P '' Manifold3.discWithHoles 2 := (image_eq_range P _).symm
  have himg : ∀ {B : Set ℂ}, B ⊆ Manifold3.discWithHoles 2 →
      Q '' (Subtype.val ⁻¹' B) = P '' B := fun hB => by
    rw [show ⇑Q = P ∘ Subtype.val from rfl, image_comp, Subtype.image_preimage_coe,
      inter_eq_right.2 hB]
  refine ⟨σ, i, j, hij, hl, Q, (Q.continuous.isClosedEmbedding fun z w h =>
    Subtype.ext (hinj (hsub z.2) (hsub w.2) h)).isEmbedding, ?_,
    fun l hli hlj => hQ ▸ hPl l hli hlj, ?_⟩
  · rw [hQ]
    exact fun x hx => ⟨mem_univ x, disjoint_left.1 hPA hx⟩
  · have hs : ∀ (c : ℂ) (r : ℝ), Metric.sphere c r = {z | ‖z - c‖ = r} := fun c r => by
      ext z
      exact mem_sphere_iff_norm
    simp only [hs, sub_zero] at hset
    rwa [← himg (B := {z | ‖z‖ = 3}) fun z hz => mem_discWithHoles (Or.inl (Or.inl hz)),
      ← himg (B := {z | ‖z‖ = 1 / 4}) fun z hz => mem_discWithHoles (Or.inl (Or.inr hz)),
      ← himg (B := {z | ‖z - 1‖ = 1 / 4}) fun z hz => mem_discWithHoles (Or.inr hz)] at hset

/-- **Smooth handleslides.** On a closed Riemann surface a handleslide of smooth circles over an
embedded pair of pants is one over a smooth pair of pants. -/
theorem isSmoothHandleslide_of_isCircleHandleslide {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {A : Set S} {n m : ℕ}
    {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (hγ : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ l))
    (hγ' : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' l)) (σ : Fin n ≃ Fin m)
    (h : Manifold3.IsCircleHandleslide univ A γ (γ' ∘ σ)) :
    FloerAnalysis.IsSmoothHandleslide A γ γ' := by
  obtain ⟨i, j, hij, hsame, P, hP, hPr, hPl, hPc⟩ := h
  have hsm : ∀ B ∈ ({range (γ i), range (γ j), range (γ' (σ j))} : Set (Set S)),
      ∃ a : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a ∧ B = range a := by
    rintro B (rfl | rfl | rfl)
    exacts [⟨_, hγ i, rfl⟩, ⟨_, hγ j, rfl⟩, ⟨_, hγ' (σ j), rfl⟩]
  obtain ⟨a₀, ha₀, hr₀⟩ := hsm _ (hPc.subset (mem_insert _ _))
  obtain ⟨a₁, ha₁, hr₁⟩ := hsm _ (hPc.subset (mem_insert_of_mem _ (mem_insert _ _)))
  obtain ⟨a₂, ha₂, hr₂⟩ := hsm _ (hPc.subset
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType S
  obtain ⟨U, Q, hU, hsub, hQi, hQ, hQ', hq3, hq0, hq1, hQP⟩ :=
    FloerAnalysis.MOV.exists_smoothPants hg hP (c := ![a₀, a₁, a₂])
      (fun l => by fin_cases l <;> assumption) hr₀ hr₁ hr₂
  refine ⟨σ, i, j, hij, hsame, U, Q, hU, hsub, hQi, hQ, hQ',
    disjoint_left.2 fun x hx => (hPr (hQP hx)).2,
    fun l hli hlj => (hPl l hli hlj).mono_left hQP, ?_⟩
  rw [hq3, hq0, hq1]
  show ({range a₀, range a₁, range a₂} : Set (Set S)) = _
  rw [← hr₀, ← hr₁, ← hr₂]
  exact hPc

section Families

variable {X S : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {Θ : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S} {k m n n' : ℕ} {w : Fin k → X} {c c' : Fin m → Set X}
  {γ : Fin n → Circle → S} {γ' : Fin n' → Circle → S}

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [RiemannSurface S] in
/-- A curve carried back and forth along a diffeomorphism. -/
theorem image_range_symm (f : Circle → S) : Θ '' (range fun u => Θ.symm (f u)) = range f := by
  rw [← range_comp]
  simp [comp_def]

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [RiemannSurface S] in
/-- A numbering of the circles of a family on the smooth surface by those on the Riemann surface. -/
theorem exists_circle_numbering (hcd : Pairwise (Disjoint on c))
    (hγ : Pairwise (Disjoint on fun i => range (γ i)))
    (hc : (range fun i => Θ '' c i) = range fun i => range (γ i)) :
    ∃ σ : Fin m ≃ Fin n, ∀ i, range (γ (σ i)) = Θ '' c i :=
  exists_numbering (fun _ _ hij => (disjoint_image_iff (f := ⇑Θ) Θ.injective).2 (hcd hij)) hγ
    (fun _ => range_nonempty _) hc

/-- An isotopy of smooth circles on a Riemann surface is one on the smooth surface. -/
theorem exists_isCircleIsotopy (h : FloerAnalysis.IsSmoothCircleIsotopy (Θ '' range w) γ γ')
    (hcd : Pairwise (Disjoint on c)) (hc : (range fun i => Θ '' c i) = range fun i => range (γ i)) :
    ∃ c' : Fin m → Set X, CurveSystem.IsCircleIsotopy w c c' ∧ Pairwise (Disjoint on c') ∧
      (range fun i => Θ '' c' i) = range fun i => range (γ' i) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  obtain ⟨σ, hσ⟩ := exists_circle_numbering hcd (ht 0 (by simp)).2 (hc.trans h0.symm)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      Pairwise (Disjoint on fun i => range fun u => Θ.symm (F (σ i) (t, u))) := by
    intro t hts i j hij
    refine (disjoint_image_iff (f := ⇑Θ) Θ.injective).1 ?_
    simpa only [image_range_symm] using (ht t hts).2 (σ.injective.ne hij)
  refine ⟨fun i => range fun u => Θ.symm (F (σ i) (1, u)), ⟨fun i => Θ.symm ∘ F (σ i),
    fun i => Θ.symm.contMDiff.comp (hF _), fun i => ?_, fun i => rfl, fun t hts => ⟨fun i => ?_,
    fun i => ?_, hd t hts⟩⟩, hd 1 (by simp), ?_⟩
  · exact image_injective.2 Θ.injective ((image_range_symm _).trans (hσ i))
  · exact isSmoothEmbedding_comp Θ.symm ((ht t hts).1 (σ i)).1
  · refine (disjoint_image_iff (f := ⇑Θ) Θ.injective).1 ?_
    rw [show Θ '' (range fun z => (Θ.symm ∘ F (σ i)) (t, z)) = _ from image_range_symm _]
    exact ((ht t hts).1 (σ i)).2
  · simp only [image_range_symm]
    exact (σ.surjective.range_comp fun i => range fun u => F i (1, u)).trans h1

/-- An isotopy of smooth circles on a smooth surface is one on the Riemann surface. -/
theorem isSmoothCircleIsotopy_of (h : CurveSystem.IsCircleIsotopy w c c')
    (hcd : Pairwise (Disjoint on c)) (hγ : Pairwise (Disjoint on fun i => range (γ i)))
    (hc : (range fun i => Θ '' c i) = range fun i => range (γ i))
    (hc' : (range fun i => Θ '' c' i) = range fun i => range (γ' i)) :
    FloerAnalysis.IsSmoothCircleIsotopy (Θ '' range w) γ γ' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  obtain ⟨σ, -⟩ := exists_circle_numbering hcd hγ hc
  have hr : ∀ t i, range (fun u => Θ (F i (t, u))) = Θ '' range fun u => F i (t, u) := fun t i =>
    range_comp Θ _
  have hr' : ∀ t, (range fun i => range fun u => Θ (F (σ.symm i) (t, u))) =
      range fun i => Θ '' range fun u => F i (t, u) := fun t =>
    (σ.symm.surjective.range_comp fun i => range fun u => Θ (F i (t, u))).trans
      (congrArg range (funext (hr t)))
  refine ⟨fun i p => Θ (F (σ.symm i) p), fun i => Θ.contMDiff.comp (hF _), ?_, ?_, fun t hts =>
    ⟨fun i => ⟨isSmoothEmbedding_comp Θ ((ht t hts).1 _), ?_⟩, fun i j hij => ?_⟩⟩
  · simp only [hr', h0]
    exact hc
  · simp only [hr', h1]
    exact hc'
  · rw [hr]
    exact (disjoint_image_iff (f := ⇑Θ) Θ.injective).2 ((ht t hts).2.1 _)
  · simp only [hr]
    exact (disjoint_image_iff (f := ⇑Θ) Θ.injective).2
      ((ht t hts).2.2 (σ.symm.injective.ne hij))

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- A handleslide of smooth circles on a Riemann surface is one on the smooth surface. -/
theorem exists_isCircleSlide (h : FloerAnalysis.IsSmoothHandleslide (Θ '' range w) γ γ')
    (hcd : Pairwise (Disjoint on c)) (hγ : Pairwise (Disjoint on fun i => range (γ i)))
    (hγ' : Pairwise (Disjoint on fun i => range (γ' i))) (hγc : ∀ i, Continuous (γ i))
    (hγc' : ∀ i, Continuous (γ' i))
    (hc : (range fun i => Θ '' c i) = range fun i => range (γ i)) :
    ∃ c' : Fin m → Set X, CurveSystem.IsCircleSlide w c c' ∧ Pairwise (Disjoint on c') ∧
      (range fun i => Θ '' c' i) = range fun i => range (γ' i) := by
  obtain ⟨τ, hτ⟩ := exists_isCircleHandleslide h
  obtain ⟨σ, hσ⟩ := exists_circle_numbering hcd hγ hc
  have hι : IsEmbedding Θ := Θ.toHomeomorph.isEmbedding
  refine ⟨fun i => range fun u => Θ.symm (γ' (τ (σ i)) u), (isCircleSlide_iff hι
    (fun i => hγc (σ i)) (fun i => hγc' (τ (σ i))) hσ fun i => (image_range_symm _).symm).2 ?_,
    fun i j hij => ?_, ?_⟩
  · rw [show range Θ = univ from Θ.toHomeomorph.surjective.range_eq]
    exact Sutured.circleHandleslide_reindex σ hτ
  · refine (disjoint_image_iff (f := ⇑Θ) Θ.injective).1 ?_
    simpa only [image_range_symm] using hγ' (τ.injective.ne (σ.injective.ne hij))
  · simp only [image_range_symm]
    exact (σ.trans τ).surjective.range_comp fun i => range (γ' i)

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- A handleslide of smooth circles on a smooth surface is one on the Riemann surface. -/
theorem isSmoothHandleslide_of [CompactSpace S] [ConnectedSpace S]
    (h : CurveSystem.IsCircleSlide w c c')
    (hcd : Pairwise (Disjoint on c)) (hcd' : Pairwise (Disjoint on c'))
    (hγ : Pairwise (Disjoint on fun i => range (γ i)))
    (hγ' : Pairwise (Disjoint on fun i => range (γ' i)))
    (hγs : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ l))
    (hγs' : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' l))
    (hc : (range fun i => Θ '' c i) = range fun i => range (γ i))
    (hc' : (range fun i => Θ '' c' i) = range fun i => range (γ' i)) :
    FloerAnalysis.IsSmoothHandleslide (Θ '' range w) γ γ' := by
  obtain ⟨σ, hσ⟩ := exists_circle_numbering hcd hγ hc
  obtain ⟨σ', hσ'⟩ := exists_circle_numbering hcd' hγ' hc'
  have hι : IsEmbedding Θ := Θ.toHomeomorph.isEmbedding
  have h' := (isCircleSlide_iff hι (fun i => (hγs (σ i)).contMDiff.continuous)
    (fun i => (hγs' (σ' i)).contMDiff.continuous) hσ hσ').1 h
  rw [show range Θ = univ from Θ.toHomeomorph.surjective.range_eq] at h'
  replace h' := Sutured.circleHandleslide_reindex σ.symm h'
  simp only [σ.apply_symm_apply] at h'
  exact isSmoothHandleslide_of_isCircleHandleslide hγs hγs' (σ.symm.trans σ') h'

end Families

section Moves

variable {H : PointedHeegaardDiagram} {D D' : FloerAnalysis.PointedDiagram}
  {Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D).surface}

/-- A biholomorphism preserves orientation. -/
theorem isOrientationPreservingOn_realDiffeomorph (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) :
    FloerAnalysis.IsOrientationPreservingOn (FloerAnalysis.MOV.realDiffeomorph e) univ :=
  fun x _ => FloerAnalysis.BP.det_mfderiv_pos_of_complex (e.contMDiff.mdifferentiable (by simp) x)
    (e.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- Moves of a pointed diagram are moves of the smooth diagram isomorphic to it. -/
theorem IsIsomorphism.exists_isIsotopyOrHandleslide (hΦ : IsIsomorphism Φ)
    (h : D.IsIsotopic ∅ D' ∅ ∨ D.IsHandleslide ∅ D' ∅) :
    ∃ (H' : PointedHeegaardDiagram) (Φ' : H'.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D').surface),
      H.IsIsotopyOrHandleslide H' ∧ IsIsomorphism Φ' := by
  obtain ⟨e, hw, h⟩ : ∃ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface, e '' range D.w = range D'.w ∧
      (FloerAnalysis.IsSmoothCircleIsotopy (range D'.w ∪ ∅) (fun i => e ∘ D.lower i) D'.lower ∧
        FloerAnalysis.IsSmoothCircleIsotopy (range D'.w ∪ ∅) (fun i => e ∘ D.upper i) D'.upper ∨
      (range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) ∧
        FloerAnalysis.IsSmoothHandleslide (range D'.w ∪ ∅) (fun i => e ∘ D.upper i) D'.upper ∨
      range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper) ∧
        FloerAnalysis.IsSmoothHandleslide (range D'.w ∪ ∅) (fun i => e ∘ D.lower i) D'.lower)) := by
    rcases h with ⟨e, hw, -, h⟩ | ⟨e, hw, -, h⟩
    exacts [⟨e, hw, Or.inl h⟩, ⟨e, hw, Or.inr h⟩]
  let ε := FloerAnalysis.MOV.realDiffeomorph e
  let Ω : (smoothDiagram D).surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D').surface :=
    (toPlane D.Surface).symm.trans (ε.trans (toPlane D'.Surface))
  have hΩ : IsOrientationPreserving (smoothDiagram D).orientation (smoothDiagram D').orientation
      Ω := (isOrientationPreserving_iff rfl).2 (isOrientationPreservingOn_realDiffeomorph e)
  let Θ : H.surface ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D'.Surface := (Φ.trans Ω).trans (toPlane D'.Surface).symm
  have hα : (range fun i => Θ '' H.curves.alpha i) = range fun i => range (e ∘ D.lower i) :=
    (range_image_comp e Φ _).trans <| (congrArg (image (image e)) hΦ.range_alpha).trans <|
      (range_comp _ _).symm.trans (range_image_alpha D e)
  have hβ : (range fun i => Θ '' H.curves.beta i) = range fun i => range (e ∘ D.upper i) :=
    (range_image_comp e Φ _).trans <| (congrArg (image (image e)) hΦ.range_beta).trans <|
      (range_comp _ _).symm.trans (range_image_beta D e)
  have hbase : Θ '' range H.curves.base = range D'.w := by
    rw [← hw]
    exact (image_comp e Φ _).trans (congrArg (image e) hΦ.image_base)
  rw [union_empty, ← hbase] at h
  have key : ∀ {a b : Fin (H.genus + H.numBasepoints - 1) → Set H.surface},
      Pairwise (Disjoint on a) → Pairwise (Disjoint on b) →
      ((range fun i => Θ '' a i) = range fun i => range (D'.lower i)) →
      ((range fun i => Θ '' b i) = range fun i => range (D'.upper i)) →
      (H.curves.IsIsotopic ⟨a, b, H.curves.base⟩ ∨ H.curves.IsHandleslide ⟨a, b, H.curves.base⟩) →
      ∃ (H' : PointedHeegaardDiagram) (Φ' : H'.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D').surface),
        H.IsIsotopyOrHandleslide H' ∧ IsIsomorphism Φ' := fun had hbd ha hb hab => by
    obtain ⟨H', Φ', hH', hΦ'⟩ := exists_isCurveChange (K := smoothDiagram D') (Θ := Φ.trans Ω)
      (hΩ.comp hΦ.isOrientationPreserving (Ω.contMDiff.mdifferentiable (by simp))
        (Φ.contMDiff.mdifferentiable (by simp))) hbase
      (ha.trans (range_alpha_smoothDiagram D').symm) (hb.trans (range_beta_smoothDiagram D').symm)
      had hbd
    exact ⟨H', Φ', ⟨_, hH', hab⟩, hΦ'⟩
  have he : ∀ {A B : Set D.Surface}, Disjoint A B → Disjoint (e '' A) (e '' B) :=
    (disjoint_image_iff (f := ⇑e) e.injective).2
  have hed : Pairwise (Disjoint on fun i => range (e ∘ D.lower i)) := fun i j hij => by
    simpa only [range_comp] using he (D.lower_disjoint hij)
  have hed' : Pairwise (Disjoint on fun i => range (e ∘ D.upper i)) := fun i j hij => by
    simpa only [range_comp] using he (D.upper_disjoint hij)
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨a, ha, had, har⟩ := exists_isCircleIsotopy ha H.alpha_disjoint hα
    obtain ⟨b, hb, hbd, hbr⟩ := exists_isCircleIsotopy hb H.beta_disjoint hβ
    exact key had hbd har hbr (Or.inl ⟨rfl, ha, hb⟩)
  · obtain ⟨b, hb, hbd, hbr⟩ := exists_isCircleSlide hb H.beta_disjoint hed' D'.upper_disjoint
      (fun i => e.continuous.comp (D.upper_isSmoothEmbedding i).contMDiff.continuous)
      (fun i => (D'.upper_isSmoothEmbedding i).contMDiff.continuous) hβ
    exact key H.alpha_disjoint hbd (hα.trans ha) hbr (Or.inr ⟨rfl, Or.inr ⟨hb, rfl⟩⟩)
  · obtain ⟨a, ha, had, har⟩ := exists_isCircleSlide ha H.alpha_disjoint hed D'.lower_disjoint
      (fun i => e.continuous.comp (D.lower_isSmoothEmbedding i).contMDiff.continuous)
      (fun i => (D'.lower_isSmoothEmbedding i).contMDiff.continuous) hα
    exact key had H.beta_disjoint har (hβ.trans hb) (Or.inr ⟨rfl, Or.inl ⟨ha, rfl⟩⟩)

/-- Moves of a smooth diagram are moves of the pointed diagram isomorphic to it. -/
theorem IsIsomorphism.exists_pointedDiagram (hΦ : IsIsomorphism Φ) {H' : PointedHeegaardDiagram}
    (h : H.IsIsotopyOrHandleslide H') :
    ∃ (E : FloerAnalysis.PointedDiagram)
      (Φ' : H'.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram E).surface),
      (D.IsIsotopic ∅ E ∅ ∨ D.IsHandleslide ∅ E ∅) ∧ IsIsomorphism Φ' := by
  obtain ⟨c, ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, rfl⟩, h⟩ := h
  have hd : 0 < H.genus + H.numBasepoints - 1 := by
    obtain ⟨i, -⟩ := (hΦ.range_alpha.trans (range_alpha_smoothDiagram D)).symm ▸
      mem_range_self (f := fun i => range (D.lower i)) ⟨0, D.d_pos⟩
    exact i.pos
  let Θ : H.surface ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D.Surface := Φ.trans (toPlane D.Surface).symm
  let H' : PointedHeegaardDiagram := { H with
    curves := c
    alpha_circle := hα
    beta_circle := hβ
    alpha_disjoint := hαd
    beta_disjoint := hβd
    isTransverse := ht
    base_mem_complement := hw
    existsUnique_base_alpha := hwα
    existsUnique_base_beta := hwβ }
  have hΘ : IsOrientationPreserving H'.orientation (wholeFrame D.Surface).orientation
    (Θ.trans (toPlane D.Surface)) := hΦ.isOrientationPreserving
  refine ⟨complexDiagram (H := H') hd hΘ, _, ?_, isIsomorphism_complexDiagram (H := H') hd hΘ⟩
  have hα1 : (range fun i => Θ '' H.curves.alpha i) = range fun i => range (D.lower i) :=
    hΦ.range_alpha.trans (range_alpha_smoothDiagram D)
  have hβ1 : (range fun i => Θ '' H.curves.beta i) = range fun i => range (D.upper i) :=
    hΦ.range_beta.trans (range_beta_smoothDiagram D)
  have hα2 : (range fun i => Θ '' c.alpha i) = range fun i => range (alphaCircle H' Θ i) :=
    congrArg range (funext fun i => (range_alphaCircle H' Θ i).symm)
  have hβ2 : (range fun i => Θ '' c.beta i) = range fun i => range (betaCircle H' Θ i) :=
    congrArg range (funext fun i => (range_betaCircle H' Θ i).symm)
  have hw1 : Θ '' range H.curves.base = range (Θ ∘ c.base) := by
    rw [range_comp, show c.base = H.curves.base from h.elim And.left And.left]
  have hw2 : FloerAnalysis.MOV.sameSurface D '' range D.w = range (Θ ∘ c.base) :=
    (image_id _).trans (hΦ.image_base.symm.trans hw1)
  replace hw1 := hw1.trans (union_empty _).symm
  rcases h with ⟨-, ha, hb⟩ | ⟨-, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
  · have hl := isSmoothCircleIsotopy_of ha H.alpha_disjoint D.lower_disjoint hα1 hα2
    have hu := isSmoothCircleIsotopy_of hb H.beta_disjoint D.upper_disjoint hβ1 hβ2
    rw [hw1] at hl hu
    exact Or.inl ⟨FloerAnalysis.MOV.sameSurface D, hw2, image_id _, hl, hu⟩
  · have hl := isSmoothHandleslide_of ha H.alpha_disjoint hαd D.lower_disjoint
      (pairwise_disjoint_alphaCircle H' Θ) D.lower_isSmoothEmbedding
      (isSmoothEmbedding_alphaCircle H' Θ) hα1 hα2
    rw [hw1] at hl
    exact Or.inr ⟨FloerAnalysis.MOV.sameSurface D, hw2, image_id _,
      Or.inr ⟨hβ1.symm.trans (hb ▸ hβ2), hl⟩⟩
  · have hu := isSmoothHandleslide_of hb H.beta_disjoint hβd D.upper_disjoint
      (pairwise_disjoint_betaCircle H' Θ) D.upper_isSmoothEmbedding
      (isSmoothEmbedding_betaCircle H' Θ) hβ1 hβ2
    rw [hw1] at hu
    exact Or.inr ⟨FloerAnalysis.MOV.sameSurface D, hw2, image_id _,
      Or.inl ⟨hα1.symm.trans (ha ▸ hα2), hu⟩⟩

/-- **Isotopies and handleslides.** Let a smooth diagram be isomorphic to the pointed diagram `D`.
Up to isomorphism its isotopies and handleslides lead to the same diagrams as those of `D`. -/
theorem IsIsomorphism.isIsotopyOrHandleslide_iff (hΦ : IsIsomorphism Φ) :
    (∃ (H' : PointedHeegaardDiagram) (Φ' : H'.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D').surface),
      H.IsIsotopyOrHandleslide H' ∧ IsIsomorphism Φ') ↔
    ∃ E : FloerAnalysis.PointedDiagram,
      (D.IsIsotopic ∅ E ∅ ∨ D.IsHandleslide ∅ E ∅) ∧ E.AreDiffeomorphic ∅ D' ∅ := by
  constructor
  · rintro ⟨H', Φ', h, hΦ'⟩
    obtain ⟨E, Ψ, hE, hΨ⟩ := hΦ.exists_pointedDiagram h
    exact ⟨E, hE, exists_isIsomorphism_iff.1 ⟨_, hΨ.symm.trans hΦ'⟩⟩
  · rintro ⟨E, hE, hED⟩
    obtain ⟨H', Φ', h, hΦ'⟩ := hΦ.exists_isIsotopyOrHandleslide hE
    obtain ⟨Ψ, hΨ⟩ := exists_isIsomorphism_iff.2 hED
    exact ⟨H', _, h, hΦ'.trans hΨ⟩

end Moves

end Published3.Links.Heegaard

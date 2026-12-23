/-
The relations of coloured boundary circles are those of coloured marked points after capping.
-/
import Canon.Lemmas.FurtherNotions.MarkedPoints.Relations
import Canon.Lemmas.FurtherNotions.Proofs.CappedBoundary.CollarBand
import Canon.Lemmas.FurtherNotions.Proofs.CappedBoundary.CollarDisc

/-!
# The relations of a bordered surface and of the capped surface

Let a bordered surface with coloured boundary circles and coloured marked points be capped with
discs, whose centres are marked points with the colours of the circles.  The isomorphism of skein
modules given by the inclusion carries the relations of the operator space of the bordered surface
onto those of the closed surface with all the marked points.

## Main results

* `FurtherNotions.CappedBoundary.map_relator`: a relation of a boundary circle in the capped surface.
* `FurtherNotions.CappedBoundary.map_pointRelator`: a relation of a marked point in the capped surface.
* `FurtherNotions.CappedBoundary.map_relations`: the relations correspond.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open QuantumRep

noncomputable section

namespace FurtherNotions.CappedBoundary

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} (κ : Capping S X n) {C : Set S}
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X}

omit [T2Space S] in
/-- The shadow of a framed link in the capped surface. -/
theorem shadow_map_capMap (hκ : o.Preserves o' κ.map)
    (L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ)) :
    shadow (L.map (capMap κ C) :
        Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (cappedPoints κ C) × ℝ)) =
      Prod.map κ.map id '' shadow L := by
  obtain ⟨h, hi, ho⟩ := capMap_spec κ C hκ
  rw [shadow, Skein.FramedLink.coe_map h hi ho, shadow, image_image, image_image]
  rfl

/-- A disc of the capped surface around a marked point gives a multiple of the relation of this
point. -/
theorem map_sub_smul_eq (hκ : o.Preserves o' κ.map) (hCf : C.Finite) {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (A : ℂˣ)
    {L L' : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ)} {q : X} {D : ℂ → X}
    (hD : MarkedPoints.IsPointDisc (cappedPoints κ C) q D)
    (h1 : Disjoint (Prod.map κ.map id '' shadow L) ((D '' sphere 0 1) ×ˢ (univ : Set ℝ)))
    (h2 : Prod.map κ.map id '' shadow L' =
      Prod.map κ.map id '' shadow L ∪ (D '' sphere 0 1) ×ˢ Icc (-1 : ℝ) 1) (a : ℂ) :
    Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
        (capMap κ C) (Skein.SkeinModule.mk _ ℂ A L' - a • Skein.SkeinModule.mk _ ℂ A L) =
      (MarkedPoints.pointClass o' A (cappedPoints κ C) q - algebraMap ℂ _ a) *
        Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
          (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
          (capMap κ C) (Skein.SkeinModule.mk _ ℂ A L) := by
  obtain ⟨h, hinj, ho⟩ := capMap_spec κ C hκ
  rw [← shadow_map_capMap κ hκ] at h1
  rw [← shadow_map_capMap κ hκ, ← shadow_map_capMap κ hκ] at h2
  rw [map_sub, map_smul, Skein.SkeinModule.map_mk h hinj ho, Skein.SkeinModule.map_mk h hinj ho,
    sub_mul, ← Algebra.smul_def,
    MarkedPoints.mk_eq_pointClass_mul o' A hX (finite_cappedPoints κ hCf) hD h1 h2]

/-- **A relation of a boundary circle** of a bordered surface becomes, in the capped surface, a
multiple of the relation of the marked point in the centre of the disc glued to this circle. -/
theorem map_relator (hκ : o.Preserves o' κ.map) (hCf : C.Finite) {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (A : ℂˣ)
    {L L' : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ)}
    {e : Circle × ℝ → S} (hec : ContinuousOn e (univ ×ˢ Icc 0 1))
    (hei : InjOn e (univ ×ˢ Icc 0 1)) (heC : Disjoint (e '' (univ ×ˢ Icc 0 1)) (closure C))
    {i : Fin n} (hi : κ.map '' (e '' (univ ×ˢ {0})) = κ.disc i '' sphere 0 1)
    (hL : Disjoint (shadow L) ((e '' (univ ×ˢ Icc 0 1)) ×ˢ univ))
    (hL' : shadow L' = shadow L ∪ (e '' (univ ×ˢ {1})) ×ˢ Icc (-1) 1) (a : ℂ) :
    Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
        (capMap κ C) (Skein.SkeinModule.mk _ ℂ A L' - a • Skein.SkeinModule.mk _ ℂ A L) =
      (MarkedPoints.pointClass o' A (cappedPoints κ C) (κ.disc i 0) - algebraMap ℂ _ a) *
        Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
          (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
          (capMap κ C) (Skein.SkeinModule.mk _ ℂ A L) := by
  obtain ⟨D, hD, hDs⟩ := exists_isPointDisc κ hec hei heC hi
  refine map_sub_smul_eq κ hκ hCf hX A hD ?_ ?_ a
  · rw [hDs, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨⟨_, hx, hxq⟩, -⟩
    rw [κ.injective_map hxq] at hx
    exact disjoint_left.1 hL hq
      ⟨image_mono (prod_mono_right (singleton_subset_iff.2 (by simp))) hx, trivial⟩
  · rw [hL', image_union, prodMap_image_prod, image_id, hDs]

/-- **A relation of a marked point** of a bordered surface becomes, in the capped surface, a
multiple of the relation of this marked point. -/
theorem map_pointRelator (hκ : o.Preserves o' κ.map) (hCf : C.Finite) {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (A : ℂˣ)
    {L L' : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ)}
    {e : ℂ → S} (hec : ContinuousOn e (closedBall 0 1)) (hei : InjOn e (closedBall 0 1))
    (heC : e '' closedBall 0 1 ∩ closure C = {e 0})
    (hL : Disjoint (shadow L) ((e '' closedBall 0 1) ×ˢ univ))
    (hL' : shadow L' = shadow L ∪ (e '' sphere 0 1) ×ˢ Icc (-1) 1) (a : ℂ) :
    Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
        (capMap κ C) (Skein.SkeinModule.mk _ ℂ A L' - a • Skein.SkeinModule.mk _ ℂ A L) =
      (MarkedPoints.pointClass o' A (cappedPoints κ C) (κ.map (e 0)) - algebraMap ℂ _ a) *
        Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
          (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
          (capMap κ C) (Skein.SkeinModule.mk _ ℂ A L) := by
  have hs : (κ.map ∘ e) '' sphere 0 1 = κ.map '' (e '' sphere 0 1) := image_comp _ _ _
  refine map_sub_smul_eq κ hκ hCf hX A (D := κ.map ∘ e)
    ⟨κ.contMDiff_map.continuous.comp_continuousOn hec, κ.injective_map.comp_injOn hei, rfl, ?_⟩
    ?_ ?_ a
  · rw [image_comp, closure_cappedPoints, inter_union_distrib_left, ← image_inter κ.injective_map,
      heC, image_singleton]
    refine union_eq_right.2 ?_
    rintro _ ⟨⟨x, -, rfl⟩, hx⟩
    exact (map_notMem_centres κ x hx).elim
  · rw [hs, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨⟨_, hx, hxq⟩, -⟩
    rw [κ.injective_map hxq] at hx
    exact disjoint_left.1 hL hq ⟨image_mono sphere_subset_closedBall hx, trivial⟩
  · rw [hL', image_union, prodMap_image_prod, image_id, hs]

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The boundary circles of a bordered surface correspond to the discs of a capping. -/
theorem exists_circleEquiv : ∃ σ : ConnectedComponents ((𝓡∂ 2).boundary S) ≃ Fin n, ∀ b,
    κ.map '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) = κ.disc (σ b) '' sphere 0 1 := by
  choose σ hσ using κ.exists_image_component_eq
  refine ⟨Equiv.ofBijective σ ⟨fun b b' h => ?_, fun i => ?_⟩, hσ⟩
  · have h1 := Subtype.val_injective.image_injective
      (κ.injective_map.image_injective ((hσ b).trans (h ▸ (hσ b').symm)))
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe b
    exact h1.subset rfl
  · obtain ⟨x, hx, hxi⟩ := κ.exists_boundary_eq_disc i ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨w, -, hw⟩ := (hσ (ConnectedComponents.mk ⟨x, hx⟩)).subset ⟨x, ⟨⟨x, hx⟩, rfl, rfl⟩, rfl⟩
    exact ⟨_, (κ.eq_of_disc_eq (hw.trans hxi)).1⟩

/-- A relation of a marked point of the bordered surface in the capped surface comes from such a
relation in the bordered surface. -/
theorem exists_pointRelator (hκ : o.Preserves o' κ.map)
    (hC : ∀ x ∈ closure C, ∀ i, κ.map x ∉ range (κ.disc i)) (A : ℂˣ) (d : S → ℕ) {x : S}
    (hx : x ∈ C) {L L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (cappedPoints κ C) × ℝ)}
    {e : ℂ → X} (he : MarkedPoints.IsPointDisc (cappedPoints κ C) (κ.map x) e)
    (hL : Disjoint (shadow L) ((e '' closedBall 0 1) ×ˢ univ))
    (hL' : shadow L' = shadow L ∪ (e '' sphere 0 1) ×ˢ Icc (-1) 1) :
    ∃ z ∈ markedPointRelators (Skein.thickenedOrientation (o.restrictOpens (punctured C))) A d,
      Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
          (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
          (capMap κ C) z =
        Skein.SkeinModule.mk _ ℂ A L' -
          peripheralValue (A : ℂ) (d x) • Skein.SkeinModule.mk _ ℂ A L := by
  obtain ⟨G, ψ, hGc, hGi, hGr, hGx, hG, hψ, hψi, hψo, hψK, -⟩ := exists_inverse_embedding κ hκ hC A
  have : Nonempty S := ⟨x⟩
  have hleft : ∀ s, invFun κ.map (κ.map s) = s := leftInverse_invFun κ.injective_map
  have hxC : x ∈ closure C := subset_closure hx
  -- the disc read in the bordered surface
  have hecl : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∉ κ.centres := fun z hz h => by
    have h1 : e z ∈ ({κ.map x} : Set X) := he.inter_closure ▸
      ⟨mem_image_of_mem e hz, subset_closure (Or.inl h)⟩
    exact map_notMem_centres κ x (h1 ▸ h)
  have hmap : ∀ z ∈ closedBall (0 : ℂ) 1, κ.map (invFun κ.map (G (e z))) = G (e z) := fun z hz =>
    invFun_eq (hGr (hecl z hz))
  have h0 : invFun κ.map (G (e 0)) = x := by rw [he.apply_zero, hGx x hxC, hleft]
  have hsh : ∀ K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (cappedPoints κ C) × ℝ),
      shadow (K.map ψ : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ)) =
        Prod.map (invFun κ.map ∘ G) id '' shadow K := fun K => by
    rw [shadow, Skein.FramedLink.coe_map hψ hψi hψo, shadow, image_image, image_image]
    exact image_congr fun q _ => Prod.ext (by
      show ((ψ q).1 : S) = invFun κ.map (G q.1)
      rw [← (hG q).1, hleft]) (hG q).2
  refine ⟨_, ⟨L.map ψ, L'.map ψ, invFun κ.map ∘ G ∘ e, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rwa [comp_apply, comp_apply, h0]
  · refine κ.isClosedEmbedding_map.isInducing.continuousOn_iff.2 ?_
    exact (hGc.comp he.continuousOn hecl).congr hmap
  · intro z hz w hw h
    exact he.injOn hz hw (hGi ((hmap z hz).symm.trans ((congrArg κ.map h).trans (hmap w hw))))
  · rw [comp_apply, comp_apply, h0]
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, by simp, h0⟩, hxC⟩)
    rintro _ ⟨⟨z, hz, rfl⟩, hzC⟩
    have h1 := hGi ((hGx _ hzC).trans (hmap z hz))
    have h2 : e z ∈ ({κ.map x} : Set X) := he.inter_closure ▸
      ⟨mem_image_of_mem e hz, (closure_cappedPoints κ C).symm ▸ Or.inr ⟨_, hzC, h1⟩⟩
    exact κ.injective_map (h1.trans h2)
  · rw [hsh, disjoint_left]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨⟨z, hz, hzq⟩, -⟩
    have h1 : invFun κ.map (G (e z)) = (ψ q).1 := hzq.trans (by
      show invFun κ.map (G q.1) = _
      rw [← (hG q).1, hleft])
    refine disjoint_left.1 hL (mem_image_of_mem _ hq) ⟨⟨z, hz, hGi ?_⟩, trivial⟩
    rw [← hmap z hz, h1]
    exact (hG q).1
  · rw [hsh, hsh, hL', image_union, prodMap_image_prod, image_id, ← image_comp]
    rfl
  · rw [comp_apply, comp_apply, h0, ← Skein.SkeinModule.map_mk hψ hψi hψo,
      ← Skein.SkeinModule.map_mk hψ hψi hψo, ← map_smul, ← map_sub, hψK]

/-- **The relations correspond.**  Let the bordered surface `S` with marked points be capped with
discs, no marked point lying in the planes about the discs, and let the centre of every disc have
the colour of the boundary circle of the disc.  The isomorphism of skein modules induced by the
inclusion carries the relations of the operator space of `S` onto those of the closed surface with
the centres of the discs and the marked points of `S` as marked points. -/
theorem map_relations (hκ : o.Preserves o' κ.map) (hCf : C.Finite)
    (hC : ∀ x ∈ C, ∀ i, κ.map x ∉ range (κ.disc i)) {g : ℕ} (hX : Surface.IsOfType X g 0 0)
    (A : ℂˣ) {c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ} {d₀ : S → ℕ}
    (c' : ConnectedComponents ((𝓡 2).boundary X) → ℕ) {d : X → ℕ}
    {σ : ConnectedComponents ((𝓡∂ 2).boundary S) ≃ Fin n}
    (hσ : ∀ b, κ.map '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) =
      κ.disc (σ b) '' sphere 0 1) (hd : ∀ b, d (κ.disc (σ b) 0) = c b)
    (hd₀ : ∀ x ∈ C, d (κ.map x) = d₀ x) :
    (relations (Skein.thickenedOrientation (o.restrictOpens (punctured C))) A c d₀).map
        (Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
          (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
          (capMap κ C)) =
      relations (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C))))
        A c' d := by
  rw [← hCf.isClosed.closure_eq] at hC
  obtain ⟨h, hinj, ho⟩ := capMap_spec κ C hκ
  obtain ⟨-, ψ, -, -, -, -, -, hψ, hψi, hψo, hψK, hb⟩ := exists_inverse_embedding κ hκ hC A
  rw [MarkedPoints.relations_eq o' A hX (finite_cappedPoints κ hCf)]
  refine le_antisymm ?_ (sup_le ?_ (iSup₂_le ?_))
  · rw [relations, Submodule.map_sup]
    refine sup_le_sup ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact map_mem_radical h hinj ho hx
    · rw [Submodule.map_span_le]
      rintro _ (⟨L, L', e, he0, hec, hei, heC, hL, hL', rfl⟩ |
        ⟨L, L', e, b, hec, hei, heb, heC, hL, hL', rfl⟩)
      · rw [map_pointRelator κ hκ hCf hX A hec hei heC hL hL', ← hd₀ _ he0]
        exact Submodule.mem_iSup_of_mem _
          (Submodule.mem_iSup_of_mem (Or.inr (mem_image_of_mem _ he0)) ⟨_, rfl⟩)
      · rw [map_relator κ hκ hCf hX A hec hei heC (by rw [heb, hσ]) hL hL', ← hd b]
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (Or.inl ⟨σ b, rfl⟩) ⟨_, rfl⟩)
  · intro x hx
    exact ⟨_, Submodule.mem_sup_left (map_mem_radical hψ hψi hψo hx), hψK x⟩
  · rintro _ (⟨i, rfl⟩ | ⟨x, hx, rfl⟩) _ ⟨y, rfl⟩
    · obtain ⟨x, rfl⟩ := hb.surjective y
      obtain ⟨b, rfl⟩ := σ.surjective i
      rw [LinearMap.mulLeft_apply]
      induction x using Skein.SkeinModule.induction_on with
      | hmk L =>
        obtain ⟨e, L', hec, hei, heb, heC, hL, hL'⟩ := exists_collar_disjoint κ hC (hσ b) L
        rw [← map_relator κ hκ hCf hX A hec hei heC (by rw [heb, hσ]) hL hL']
        refine Submodule.mem_map_of_mem (Submodule.mem_sup_right (Submodule.subset_span (Or.inr
          ⟨L, L', e, b, hec, hei, heb, heC, hL, hL', ?_⟩)))
        rw [hd b]
      | hadd x y hx hy =>
        rw [map_add, mul_add]
        exact Submodule.add_mem _ hx hy
      | hsmul r x hx =>
        rw [map_smul, mul_smul_comm]
        exact Submodule.smul_mem _ r hx
    · have hq : κ.map x ∈ cappedPoints κ C := Or.inr (mem_image_of_mem _ hx)
      rw [LinearMap.mulLeft_apply, hd₀ x hx]
      induction y using Skein.SkeinModule.induction_on with
      | hmk L =>
        obtain ⟨e, he, hL, L', hL'⟩ := MarkedPoints.exists_isPointDisc_disjoint o'
          (finite_cappedPoints κ hCf) hq L
        obtain ⟨z, hz, hzL⟩ := exists_pointRelator κ hκ hC A d₀ hx he hL hL'
        rw [sub_mul, ← Algebra.smul_def, ← MarkedPoints.mk_eq_pointClass_mul o' A hX
          (finite_cappedPoints κ hCf) he
          (hL.mono_right (prod_mono_left (image_mono sphere_subset_closedBall))) hL', ← hzL]
        exact Submodule.mem_map_of_mem
          (Submodule.mem_sup_right (Submodule.subset_span (Or.inl hz)))
      | hadd x y hx hy =>
        rw [mul_add]
        exact Submodule.add_mem _ hx hy
      | hsmul r x hx =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r hx

end FurtherNotions.CappedBoundary

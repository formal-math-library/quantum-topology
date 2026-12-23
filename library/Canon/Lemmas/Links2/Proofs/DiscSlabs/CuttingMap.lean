/-
Maps of the ball onto a body that undo a cut along discs.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap
import Canon.Lemmas.Links2.Proofs.DiscSlabs.Body
import Canon.Lemmas.Links2.Proofs.DiscSlabs.SphereCollars

/-!
# Bodies cut into a ball

The proofs on handlebodies use cutting maps: maps of the closed ball onto a body that glue discs of
the sphere in pairs, with parameters of these discs and of collars around them.  Without the
parameters these are the official presentations of the body as a ball with discs of its boundary
glued in pairs, `Published2.DiscSlabs.IsCutBall`: the parameters of the discs exist since a disc has
only the trivial double covering, and the collars exist by the Schoenflies theorem.

## Main definitions

* `Published2.Links.DiscSlabs.ballMap P`: a cutting map as a map into the body.
* `Published2.Links.DiscSlabs.spanningDisc P i`: the discs that the body is cut along.

## Main results

* `Published2.Links.DiscSlabs.isCutBall_iff`: a map presents a body as a glued ball exactly when it
  comes from a cutting map.
* `Published2.Links.DiscSlabs.isCutBall_ballMap`, `Published2.Links.DiscSlabs.image_boundary_disc`:
  every cutting map of a body and its boundary surface, and its curves.
-/

open Set Metric Topology
open Manifold3 (complexClosedBallHomeomorph)

noncomputable section

namespace Published2.Links.DiscSlabs

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} {U F : Set X} {c : Fin m → Set X}

/-- A cutting map as a map of the ball into the body. -/
def ballMap (P : Canon.CuttingMap U F c) (x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : U :=
  ⟨P.toFun x, P.image_eq.subset (mem_image_of_mem _ x.2)⟩

/-- The spanning discs of a cutting map, as subsets of the body. -/
def spanningDisc (P : Canon.CuttingMap U F c) (i : Fin m) : Set U :=
  Subtype.val ⁻¹' (P.toFun '' (P.disc (i, true) '' closedBall 0 1))

/-- A cutting map of a body `U` and its boundary surface `F` presents the body as a ball with discs
of its boundary glued in pairs. -/
theorem isCutBall_ballMap (P : Canon.CuttingMap U F c)
    (hF : Subtype.val '' TopManifold.boundary 3 U = F) :
    Published2.DiscSlabs.IsCutBall (spanningDisc P) (ballMap P) := by
  have hball := Canon.isTopologicalManifoldWithBoundary_closedBall (n := 3)
  have hdisc (p : Fin m × Bool) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedBall 0 1) :
      P.disc p z ∈ closedBall 0 1 := sphere_subset_closedBall (P.mapsTo_disc p hz)
  have hcont : Continuous (ballMap P) :=
    (P.continuousOn_toFun.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  -- the points over the discs
  have hmem {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} {i : Fin m} :
      ballMap P x ∈ spanningDisc P i ↔ ∃ b, ∃ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (x : EuclideanSpace ℝ (Fin 3)) = P.disc (i, b) z := by
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      rcases P.eq_or_of_apply_eq (hdisc _ hz) x.2 h with h | ⟨j, b, w, hw, h1, h2⟩
      · exact ⟨true, z, hz, h.symm⟩
      · obtain ⟨hp, rfl⟩ := P.disc_injective hz hw h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨_, z, hz, h2⟩
    · rintro ⟨b, z, hz, h⟩
      refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      change _ = P.toFun x
      rw [h]
      cases b
      · exact P.apply_disc i z hz
      · rfl
  have hbd {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} :
      ballMap P x ∈ TopManifold.boundary 3 U ↔ P.toFun x ∈ F :=
    Subtype.val_injective.mem_set_image.symm.trans (Set.ext_iff.1 hF _)
  refine ⟨fun i => ?_, fun i j hij => ?_, inferInstance,
    TopManifold.IsTopologicalManifold.ofOther hball, hcont, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨κ, hκ⟩ : ∃ κ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ z, ‖(κ z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ :=
      ⟨complexClosedBallHomeomorph, norm_complexClosedBallHomeomorph⟩
    have hd (z) : P.disc (i, true) (κ z) ∈ closedBall 0 1 := hdisc _ (κ z).2
    let f (z : closedBall (0 : ℂ) 1) : U := ballMap P ⟨P.disc (i, true) (κ z), hd z⟩
    have hf : Continuous f := hcont.comp (((P.continuousOn_disc _).comp_continuous
      (continuous_subtype_val.comp κ.continuous) fun z => (κ z).2).subtype_mk _)
    have hfi : Function.Injective f := by
      intro z w h
      rcases P.eq_or_of_apply_eq (hd z) (hd w) (congrArg Subtype.val h) with
        h | ⟨j, b, v, hv, h1, h2⟩
      · exact κ.injective (Subtype.ext (P.disc_injective (κ z).2 (κ w).2 h).2)
      · have h1 := (P.disc_injective (κ z).2 hv h1).1
        have h2 := (P.disc_injective (κ w).2 hv h2).1
        cases b <;> simp at h1 h2
    refine ⟨f, (hf.isClosedEmbedding hfi).isEmbedding, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨_, ⟨_, (κ z).2, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        exact ⟨κ.symm ⟨z, hz⟩, Subtype.ext (by simpa [f, ballMap] using h)⟩
    · ext z
      refine hbd.trans ((P.mem_iff (hd z)).trans ⟨fun h => ?_, fun h => ?_⟩)
      · refine (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun hlt => h.2 (i, true) ⟨κ z, ?_, rfl⟩
        rwa [mem_ball_zero_iff, hκ]
      · refine ⟨P.mapsTo_disc _ (κ z).2, ?_⟩
        rintro q ⟨w, hw, he⟩
        obtain ⟨-, rfl⟩ := P.disc_injective (ball_subset_closedBall hw) (κ z).2 he
        rw [mem_ball_zero_iff, hκ] at hw
        exact hw.ne h
  · refine Set.disjoint_left.2 fun x hx hx' => hij ?_
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := id hx
    obtain rfl : ballMap P ⟨P.disc (i, true) z, hdisc _ hz⟩ = x := Subtype.ext h
    obtain ⟨b, w, hw, h'⟩ := hmem.1 hx'
    exact congrArg Prod.fst (P.disc_injective hz hw h').1
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := P.image_eq.superset hy
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro x hx y hy h
    rcases P.eq_or_of_apply_eq x.2 y.2 (congrArg Subtype.val h) with h | ⟨i, b, z, hz, h, -⟩
    · exact Subtype.ext h
    · exact absurd (mem_iUnion.2 ⟨i, hmem.2 ⟨b, z, hz, h⟩⟩) hx
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨b, z, hz, h⟩ := hmem.1 hi
    rw [TopManifold.boundary_eq_other_of_other hball, Canon.mem_manifoldBoundary_closedBall_iff, h]
    exact mem_sphere_zero_iff_norm.1 (P.mapsTo_disc _ hz)
  · intro y hy
    obtain ⟨i, _, ⟨z, hz, rfl⟩, h⟩ := mem_iUnion.1 hy
    have hpair : ballMap P ⁻¹' {y} =
        {⟨P.disc (i, true) z, hdisc _ hz⟩, ⟨P.disc (i, false) z, hdisc _ hz⟩} := by
      ext x
      constructor
      · intro hx
        rcases P.eq_or_of_apply_eq x.2 (hdisc _ hz) ((congrArg Subtype.val hx).trans h.symm) with
          h | ⟨j, b, w, hw, h1, h2⟩
        · exact .inl (Subtype.ext h)
        · obtain ⟨hp, rfl⟩ := P.disc_injective hz hw h2
          obtain ⟨rfl, hb⟩ := Prod.mk.inj hp
          cases b
          · exact .inr (Subtype.ext h1)
          · cases hb
      · rintro (rfl | rfl)
        · exact Subtype.ext h
        · exact Subtype.ext ((P.apply_disc i z hz).symm.trans h)
    rw [hpair, ncard_pair]
    intro he
    simpa using (P.disc_injective hz hz (congrArg Subtype.val he)).1
  · intro x
    -- the union of the discs that do not contain the point
    let A (q : Fin m × Bool) : Set (EuclideanSpace ℝ (Fin 3)) := P.disc q '' closedBall 0 1
    let K : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ (q) (_ : x.1 ∉ A q), A q
    have hK : IsClosed K := isClosed_iUnion_of_finite fun q => isClosed_iUnion_of_finite fun _ =>
      ((isCompact_closedBall _ _).image_of_continuousOn (P.continuousOn_disc q)).isClosed
    have hx : x.1 ∉ K := by
      simp only [K, mem_iUnion, not_exists]
      exact fun q hq => hq
    refine ⟨Subtype.val ⁻¹' Kᶜ, (hK.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx,
      fun a ha b hb h => ?_⟩
    rcases P.eq_or_of_apply_eq a.2 b.2 (congrArg Subtype.val h) with h | ⟨i, k, z, hz, h1, h2⟩
    · exact Subtype.ext h
    · have hin {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ K) {q} (hq : y ∈ A q) : x.1 ∈ A q :=
        by_contra fun hn => hy (mem_iUnion₂.2 ⟨q, hn, hq⟩)
      obtain ⟨v, hv, h3⟩ := hin ha ⟨z, hz, h1.symm⟩
      obtain ⟨w, hw, h4⟩ := hin hb ⟨z, hz, h2.symm⟩
      have := congrArg Prod.snd (P.disc_injective hv hw (h3.trans h4.symm)).1
      cases k <;> cases this

/-- The boundary of a body off the discs of a cut is that of the ball. -/
theorem apply_mem_boundary_iff {ι U : Type*} [TopologicalSpace U] [T2Space U] [Finite ι]
    {D : ι → Set U} {π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → U}
    (h : Published2.DiscSlabs.IsCutBall D π) {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : π x ∉ ⋃ i, D i) :
    π x ∈ TopManifold.boundary 3 U ↔ ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  obtain ⟨hD, -, -, -, hπ, hsurj, hinj, -⟩ := h
  have hcl : IsClosed (⋃ i, D i) := isClosed_iUnion_of_finite fun i => by
    obtain ⟨f, hf, hfD, -⟩ := hD i
    exact hfD ▸ (isCompact_range hf.continuous).isClosed
  set V := (π ⁻¹' ⋃ i, D i)ᶜ with hV
  have hVo : IsOpen V := (hcl.preimage hπ).isOpen_compl
  have hopen : IsOpenEmbedding fun y : V => π y := by
    refine .of_continuous_injective_isOpenMap (hπ.comp continuous_subtype_val)
      (injOn_iff_injective.1 hinj) fun O hO => ?_
    have hO' := hVo.isOpenMap_subtype_val O hO
    have : (fun y : V => π y) '' O = (π '' (Subtype.val '' O)ᶜ)ᶜ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
        have he : π w = π z := he
        have hwV : w ∈ V := fun hn => z.2 (mem_preimage.2 (he ▸ mem_preimage.1 hn))
        exact hw ⟨z, hz, (hinj hwV z.2 he).symm⟩
      · intro hy
        obtain ⟨z, rfl⟩ := hsurj y
        obtain ⟨w, hw, rfl⟩ := not_not.1 fun hn => hy ⟨z, hn, rfl⟩
        exact ⟨w, hw, rfl⟩
    rw [this]
    exact (hO'.isClosed_compl.isCompact.image hπ).isClosed.isOpen_compl
  have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hopen ⟨x, hx⟩
  have h2 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    hVo.isOpenEmbedding_subtypeVal ⟨x, hx⟩
  rw [TopManifold.boundary_closedBall] at h2
  exact h1.trans h2.symm

/-- A map that presents a body as a ball with discs of its boundary glued in pairs comes from a
cutting map. -/
theorem exists_cuttingMap {D : Fin m → Set U}
    {π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → U}
    (h : Published2.DiscSlabs.IsCutBall D π) :
    ∃ P : Canon.CuttingMap U (Subtype.val '' TopManifold.boundary 3 U)
      fun i => Subtype.val '' (D i ∩ TopManifold.boundary 3 U),
      ballMap P = π ∧ spanningDisc P = D := by
  classical
  obtain ⟨f, d, hfD, hfi, hfb, hdc, hdπ, hdi, hdx⟩ := exists_lifted_discs h
  obtain ⟨c, hcc, hci, hc0, hcoff, hco⟩ := exists_sphere_collars hdc hdi
  have hbd {x} := apply_mem_boundary_iff h (x := x)
  obtain ⟨-, -, -, -, hπ, hsurj, hinj, -⟩ := h
  -- the parameters of the proofs are in the Euclidean plane
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have he {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedBall 0 1) : e z ∈ closedBall 0 1 := by
    rwa [mem_closedBall_zero_iff, e.norm_map, ← mem_closedBall_zero_iff]
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  let G (x : EuclideanSpace ℝ (Fin 3)) : X :=
    if hx : x ∈ closedBall 0 1 then π ⟨x, hx⟩ else π ⟨0, h0⟩
  have hG {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closedBall 0 1) : G x = π ⟨x, hx⟩ := dif_pos hx
  let δ (p : Fin m × Bool) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
    if hz : z ∈ closedBall 0 1 then d p ⟨e z, he hz⟩ else 0
  have hδ (p) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedBall 0 1) :
      δ p z = d p ⟨e z, he hz⟩ := dif_pos hz
  have hGδ (p) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedBall 0 1) :
      G (δ p z) = f p.1 ⟨e z, he hz⟩ := by
    rw [hδ p hz, hG (sphere_subset_closedBall (d p _).2), hdπ]
  have hG1 : ContinuousOn G (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp hπ).congr fun x => (hG x.2).symm)
  have hδ1 (p) : ContinuousOn (δ p) (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp ((hdc p).comp ((e.continuous.comp
      continuous_subtype_val).subtype_mk fun z => he z.2))).congr fun z => (hδ p z.2).symm)
  have he' (z : closedBall (0 : ℂ) 1) : e.symm z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, e.symm.norm_map]
    exact mem_closedBall_zero_iff.1 z.2
  have hδ' (p) (z : closedBall (0 : ℂ) 1) : δ p (e.symm z) = d p z := by
    rw [hδ p (he' z)]
    congr 2
    exact Subtype.ext (e.apply_symm_apply _)
  have hDf {i : Fin m} {z} : f i z ∈ D i := hfD i ▸ mem_range_self z
  -- the part of the ball over the surface
  have hmem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closedBall 0 1) :
      G x ∈ Subtype.val '' TopManifold.boundary 3 U ↔
        x ∈ sphere 0 1 ∧ ∀ p, x ∉ δ p '' ball 0 1 := by
    rw [hG hx, Subtype.val_injective.mem_set_image]
    by_cases hS : π ⟨x, hx⟩ ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hS
      obtain ⟨b, z, hz⟩ := hdx ⟨x, hx⟩ i hi
      obtain rfl : x = d (i, b) z := hz
      rw [hdπ, hfb, and_iff_right (d (i, b) z).2]
      constructor
      · rintro h1 p ⟨w, hw, h⟩
        rw [hδ p (ball_subset_closedBall hw)] at h
        rw [← (hdi (Subtype.ext h)).2, e.norm_map] at h1
        exact (mem_ball_zero_iff.1 hw).ne h1
      · refine fun h => (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun hlt =>
          h (i, b) ⟨e.symm z, ?_, hδ' _ z⟩
        rwa [mem_ball_zero_iff, e.symm.norm_map]
    · rw [hbd hS, mem_sphere_zero_iff_norm]
      refine (and_iff_left ?_).symm
      rintro p ⟨w, hw, rfl⟩
      refine hS (mem_iUnion.2 ⟨p.1, ?_⟩)
      have := hGδ p (ball_subset_closedBall hw)
      rw [hG hx] at this
      rw [Subtype.ext this]
      exact hDf
  have hoff {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
      (∀ q (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → d q z ≠ x) ↔
        ∀ p, (x : EuclideanSpace ℝ (Fin 3)) ∉ δ p '' ball 0 1 := by
    constructor
    · rintro h p ⟨w, hw, hx⟩
      rw [hδ p (ball_subset_closedBall hw)] at hx
      refine h p _ ?_ (Subtype.ext hx)
      rw [e.norm_map]
      exact mem_ball_zero_iff.1 hw
    · rintro h q z hz rfl
      refine h q ⟨e.symm z, ?_, hδ' q z⟩
      rwa [mem_ball_zero_iff, e.symm.norm_map]
  have heS {a : EuclideanSpace ℝ (Fin 2) × ℝ} (ha : a ∈ sphere 0 1 ×ˢ Icc (0 : ℝ) 1) :
      (e a.1, a.2) ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨by rw [mem_sphere_zero_iff_norm, e.norm_map]; exact mem_sphere_zero_iff_norm.1 ha.1, ha.2⟩
  refine ⟨{ toFun := G, disc := δ, collar := fun p a => c p (e a.1, a.2),
            subset := ?_, continuousOn_toFun := hG1, image_eq := ?_, continuousOn_disc := hδ1,
            mapsTo_disc := ?_, disc_injective := ?_, apply_disc := ?_, eq_or_of_apply_eq := ?_,
            mem_iff := hmem, rim_eq := ?_, continuousOn_collar := ?_, mapsTo_collar := ?_,
            collar_injective := ?_, collar_zero := ?_, exists_isOpen := ?_ }, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hG hx ▸ Subtype.prop _
    · intro hy
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      exact ⟨x, x.2, (hG x.2).trans (congrArg Subtype.val hx)⟩
  · intro p z hz
    rw [hδ p hz]
    exact Subtype.prop _
  · intro p q z w hz hw h
    rw [hδ p hz, hδ q hw] at h
    have := hdi (Subtype.ext h)
    exact ⟨this.1, e.injective (congrArg Subtype.val this.2)⟩
  · intro i z hz
    rw [hGδ _ hz, hGδ _ hz]
  · intro x y hx hy h
    rw [hG hx, hG hy] at h
    have h := Subtype.ext h
    by_cases hS : π ⟨x, hx⟩ ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hS
      obtain ⟨b, z, hz⟩ := hdx ⟨x, hx⟩ i hi
      obtain ⟨b', w, hw⟩ := hdx ⟨y, hy⟩ i (h ▸ hi)
      obtain rfl : x = d (i, b) z := hz
      obtain rfl : y = d (i, b') w := hw
      rw [hdπ, hdπ] at h
      obtain rfl := hfi i h
      by_cases hb : b' = b
      · exact .inl (by rw [hb])
      · refine .inr ⟨i, b, e.symm z, he' z, (hδ' _ z).symm, ?_⟩
        rw [hδ', Bool.eq_not_of_ne hb]
    · refine .inl (congrArg Subtype.val (hinj hS (fun hn => hS ?_) h))
      rw [h]
      exact hn
  · intro p
    ext y
    constructor
    · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      rw [hGδ p (sphere_subset_closedBall hθ)]
      refine ⟨_, ⟨hDf, (hfb _ _).2 ?_⟩, rfl⟩
      rw [e.norm_map]
      exact mem_sphere_zero_iff_norm.1 hθ
    · rintro ⟨y, ⟨hy, hyb⟩, rfl⟩
      obtain ⟨z, rfl⟩ := (hfD p.1).superset hy
      refine ⟨_, ⟨e.symm z, ?_, hδ' p z⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
        exact (hfb _ _).1 hyb
      · rw [hG (sphere_subset_closedBall (d p z).2), hdπ]
  · exact fun p => (continuous_subtype_val.comp ((hcc p).comp (by fun_prop))).continuousOn
  · exact fun p a ha => ⟨sphere_subset_closedBall (c p _).2,
      (hmem (sphere_subset_closedBall (c p _).2)).2 ⟨(c p _).2, hoff.1 (hcoff p _ (heS ha))⟩⟩
  · intro p q a b ha hb h
    obtain ⟨hp, hab⟩ := hci (heS ha) (heS hb) (Subtype.ext h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact ⟨hp, Prod.ext (e.injective h1) h2⟩
  · intro p θ hθ
    rw [hδ p (sphere_subset_closedBall hθ)]
    refine congrArg Subtype.val (hc0 p ⟨e θ, _⟩ ?_)
    rw [e.norm_map]
    exact mem_sphere_zero_iff_norm.1 hθ
  · intro p
    obtain ⟨W, hW, h⟩ := hco p
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.1 hW
    refine ⟨W, hWo, ?_⟩
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (0 : ℝ) 1 :=
        ⟨ha.1, Ico_subset_Icc_self ha.2⟩
      have := h.subset ⟨(e a.1, a.2), ⟨(heS ha').1, ha.2⟩, rfl⟩
      exact ⟨this.1, sphere_subset_closedBall (c p _).2,
        (hmem (sphere_subset_closedBall (c p _).2)).2 ⟨(c p _).2, hoff.1 this.2⟩⟩
    · rintro ⟨hxW, hx, hxF⟩
      obtain ⟨hxS, hxo⟩ := (hmem hx).1 hxF
      obtain ⟨a, ha, hax⟩ := (Set.ext_iff.1 h ⟨x, hxS⟩).2 ⟨hxW, hoff.2 hxo⟩
      refine ⟨(e.symm a.1, a.2), ⟨?_, ha.2⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
        exact mem_sphere_zero_iff_norm.1 ha.1
      · simp only [e.apply_symm_apply]
        exact congrArg Subtype.val hax
  · exact funext fun x => Subtype.ext (hG x.2)
  · ext i y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      rw [← Subtype.ext ((hGδ _ hz).symm.trans h)]
      exact hDf
    · intro hy
      obtain ⟨z, rfl⟩ := (hfD i).superset hy
      refine ⟨_, ⟨e.symm z, he' z, hδ' _ z⟩, ?_⟩
      change G _ = _
      rw [hG (sphere_subset_closedBall (d (i, true) z).2), hdπ]

omit [T2Space X] in
/-- The curves of a cutting map of a body and its boundary surface are the boundaries of the discs
that the body is cut along. -/
theorem image_boundary_disc (P : Canon.CuttingMap U F c)
    (hF : Subtype.val '' TopManifold.boundary 3 U = F) (i : Fin m) :
    Subtype.val '' (spanningDisc P i ∩ TopManifold.boundary 3 U) = c i := by
  rw [← P.rim_eq (i, true)]
  ext y
  constructor
  · rintro ⟨y, ⟨⟨_, ⟨z, hz, rfl⟩, h⟩, hy⟩, rfl⟩
    refine ⟨_, ⟨z, ?_, rfl⟩, h⟩
    have hyF : P.toFun (P.disc (i, true) z) ∈ F := hF.subset ⟨y, hy, h.symm⟩
    have hn := ((P.mem_iff (sphere_subset_closedBall (P.mapsTo_disc _ hz))).1 hyF).2 (i, true)
    exact mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun hlt =>
      hn ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩)
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨y, hy, h⟩ := hF.superset (P.apply_rim_mem (i, true) hz).1
    exact ⟨y, ⟨⟨_, ⟨z, sphere_subset_closedBall hz, rfl⟩, h.symm⟩, hy⟩, h⟩

/-- **Bodies cut into a ball.** Let `U` be a body in a Hausdorff space.  A map `π` of the closed
ball presents `U` as a ball with discs of its boundary glued in pairs, over the discs `D i`, exactly
when it comes from a cutting map of `U` and its boundary surface along the boundary curves of the
discs `D i`. -/
theorem isCutBall_iff {D : Fin m → Set U} {π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → U} :
    Published2.DiscSlabs.IsCutBall D π ↔
      ∃ P : Canon.CuttingMap U (Subtype.val '' TopManifold.boundary 3 U)
        fun i => Subtype.val '' (D i ∩ TopManifold.boundary 3 U),
        ballMap P = π ∧ spanningDisc P = D := by
  refine ⟨exists_cuttingMap, ?_⟩
  rintro ⟨P, h₁, h₂⟩
  have := isCutBall_ballMap P rfl
  rwa [h₁, h₂] at this

end Published2.Links.DiscSlabs

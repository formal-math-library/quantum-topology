/-
Surgery of four-dimensional bordisms along circle tubes.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.PuncturedSphereDisc
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Surgery along a circle tube

Every circle tube in a four-dimensional bordism has an exchange fixing the ends: the complement
of the core is glued to a tube of a sphere along the exchange of meridians, and the collars are
cut down so as to avoid the core.  The fundamental group plays no role.

## Main results

* `HandleCalculus.Wall.exists_bordismSurgery`: the surgery of a bordism.
* `HandleCalculus.Wall.IsCircleTube.exists_surgery`: the exchange.
-/

open Set Function Filter Topology Metric Module
open BordismB.SphereDiscModel
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour} {A₀ B₀ : BordismB.ClosedOrientedManifold 3} {X : BordismB A₀ B₀}

/-- A sphere tube lies in some closed manifold. -/
private theorem exists_sphereTube : ∃ (W : ClosedFour) (F : SphereModel → W.carrier),
    IsSphereTube W F := by
  have : SimplyConnectedSpace (BordismB.sphere 3).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 4) (by norm_num)
  obtain ⟨x, hx⟩ := exists_isInteriorPoint (BordismB.sphere 3)
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum (BordismB.sphere 3) hx
  obtain ⟨T, F, h, e⟩ := exists_exchange_of_sphereProductSum hW
  exact ⟨W, F, e.sphereTube⟩

/-- The map of a punctured tube to a sphere tube by the exchange of meridians. -/
private theorem exists_tubeMap {W : ClosedFour} {T : CircleModel → X.carrier}
    {G : SphereModel → W.carrier} (hTd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T)
    (hTi : Injective T)
    (hTo : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      X.orientation T)
    (hG : IsSphereTube W G) :
    ∃ ρ : X.carrier → W.carrier, (∀ p, ρ (T p) = G (exchange p)) ∧
      ∀ p : CircleModel, p.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ ρ (T p) ∧
        X.orientation.PreservesAt W.orientation ρ (T p) := by
  have : Nonempty CircleModel := ⟨(0, 1)⟩
  have hρ : ∀ p, (fun z => G (exchange (invFun T z))) (T p) = G (exchange p) :=
    fun p => congrArg (fun q => G (exchange q)) (leftInverse_invFun hTi p)
  refine ⟨fun z => G (exchange (invFun T z)), hρ, fun p hp => ?_⟩
  have hd : IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (G ∘ exchange) p :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_exchange hp) (hG.isLocalDiffeomorph _)
  have h := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (ψ := fun z => G (exchange (invFun T z))) (hTd p) hd (Eventually.of_forall hρ)
  refine ⟨h, Manifold.Orientation.PreservesAt.of_comp_right (j := T) (w := p) (hTo p) ?_
    (h.contMDiffAt.mdifferentiableAt (by simp))
    ((hTd p).contMDiffAt.mdifferentiableAt (by simp))⟩
  rw [show (fun z => G (exchange (invFun T z))) ∘ T = G ∘ exchange from funext hρ]
  exact Manifold.Orientation.PreservesAt.comp (hG.preserves _)
    (Manifold.preservesAt_meridianSwap hp)
    ((hG.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiffAt_exchange hp).mdifferentiableAt (by simp))

/-- **Surgery of a bordism along a circle tube**: a bordism with the same ends and a sphere tube
in it, with a diffeomorphism of the complements of the cores which exchanges the meridians and
fixes the ends. -/
theorem exists_bordismSurgery {T : CircleModel → X.carrier}
    (hTd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T) (hTi : Injective T)
    (hTo : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      X.orientation T) :
    ∃ (M : BordismB A₀ B₀) (F : SphereModel → M.carrier) (h : X.carrier → M.carrier),
      (IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F ∧ Injective F ∧
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
          M.orientation F) ∧
      (∀ x, x ∉ T '' {p | p.1 = 0} → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h x ∧
        X.orientation.PreservesAt M.orientation h x) ∧
      InjOn h (T '' {p | p.1 = 0})ᶜ ∧
      h '' (T '' {p | p.1 = 0})ᶜ = (F '' {q | q.2 = 0})ᶜ ∧
      (∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
        h (T (a, θ)) = F (exchange (a, θ))) ∧
      (∀ x, h (X.inEnd x) = M.inEnd x) ∧ ∀ y, h (X.outEnd y) = M.outEnd y := by
  obtain ⟨W, G, hG⟩ := exists_sphereTube
  obtain ⟨ρ, hρT, hρ⟩ := exists_tubeMap hTd hTi hTo hG
  set C : Set X.carrier := T '' {p | p.1 = 0}
  have hmem : ∀ {p}, T p ∈ C ↔ p.1 = 0 := hTi.mem_set_image
  have hTopen : IsOpenEmbedding T :=
    hTd.isLocalHomeomorph.isOpenEmbedding_of_injective hTi
  have hCc : IsCompact C := by
    refine IsCompact.image ?_ hTd.contMDiff.continuous
    rw [show {p : CircleModel | p.1 = 0} = {0} ×ˢ univ from by ext p; simp]
    exact isCompact_singleton.prod isCompact_univ
  let A : TopologicalSpace.Opens X.carrier := ⟨Cᶜ, hCc.isClosed.isOpen_compl⟩
  let B : TopologicalSpace.Opens W.carrier := ⟨range G, hG.isLocalDiffeomorph.isOpen_range⟩
  let U : TopologicalSpace.Opens A :=
    ⟨Subtype.val ⁻¹' range T, hTd.isOpen_range.preimage continuous_subtype_val⟩
  let G' : SphereModel → B := fun q => ⟨G q, mem_range_self q⟩
  have hA : ∀ p : CircleModel, p.1 ≠ 0 → T p ∈ A := fun p hp hc => hp (hmem.1 hc)
  have : Nonempty B := ⟨G' (exchange (EuclideanSpace.single 0 1, 1))⟩
  have : Nonempty A := ⟨⟨T (EuclideanSpace.single 0 1, 1), hA _ (by simp)⟩⟩
  classical
  let σ : A → B := fun x =>
    if hx : ρ x ∈ B then ⟨ρ x, hx⟩ else Classical.arbitrary B
  have hσ : ∀ x ∈ U, (σ x : W.carrier) = ρ x := by
    rintro x ⟨p, hp⟩
    exact congrArg Subtype.val (dif_pos (hp ▸ (hρT p).symm ▸ mem_range_self (exchange p)))
  have hU : ∀ x ∈ U, ∃ p : CircleModel, p.1 ≠ 0 ∧ T p = x.1 := by
    rintro x ⟨p, hp⟩
    exact ⟨p, fun h0 => x.2 (hp ▸ hmem.2 h0), hp⟩
  have hσT : ∀ (p : CircleModel) (hp : p.1 ≠ 0), σ ⟨T p, hA p hp⟩ = G' (exchange p) :=
    fun p _ => Subtype.ext ((hσ _ (mem_range_self p)).trans (hρT p))
  have hσd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ x ∧
      (X.orientation.restrictOpens A).PreservesAt (W.orientation.restrictOpens B) σ x := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hU x hx
    obtain ⟨hd, ho⟩ := hρ p hp
    rw [hpx] at hd ho
    have hev : (fun z : A => ρ z) =ᶠ[𝓝 x] fun z => (σ z : W.carrier) :=
      eventually_of_mem (U.isOpen.mem_nhds hx) fun z hz => (hσ z hz).symm
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 4) (n := ∞) A x
    have hdσ : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ x :=
      Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
        (Manifold.isLocalDiffeomorph_subtype_val B (σ x))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp _ _ hv hd) hev)
    refine ⟨hdσ, Manifold.Orientation.PreservesAt.of_comp_left
      (g := (Subtype.val : B → W.carrier)) (W.orientation.restrictOpens_preserves B (σ x))
      ((Manifold.Orientation.PreservesAt.comp (g := ρ) ho
        (X.orientation.restrictOpens_preserves A x) (hd.contMDiffAt.mdifferentiableAt (by simp))
        (hv.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) B (σ x)).mdifferentiableAt (by simp))
      (hdσ.mdifferentiableAt (by simp))⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ
    (fun x hx y hy hxy => Subtype.ext (by
      obtain ⟨p, hp, hpx⟩ := hU x hx
      obtain ⟨q, hq, hqy⟩ := hU y hy
      have := congrArg Subtype.val hxy
      rw [hσ x hx, hσ y hy, ← hpx, ← hqy, hρT, hρT] at this
      rw [← hpx, ← hqy, injOn_exchange hp hq (hG.injective this)])) fun x hx => (hσd x hx).1
  have hDU' : ∀ (p : CircleModel) (hp : p.1 ≠ 0), (⟨T p, hA p hp⟩ : A) ∈ D.U := fun p _ => by
    rw [hDU]
    exact mem_range_self p
  have hV : ∀ q : SphereModel, q.2 ≠ 0 → G' q ∈ D.V := fun q hq => by
    have := hσT _ (exchangeInv_fst_ne hq)
    rw [exchange_exchangeInv hq] at this
    exact hDV.symm.subset ⟨_, mem_range_self _, this⟩
  have hD1 : D.IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have := Manifold.OpenGluing.isManifold hD
  have : IsManifold (𝓡∂ 4) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  have hnorm : ∀ p : CircleModel, ‖(exchange p).2‖ = ‖p.1‖ := fun p => by
    simp [exchange, norm_smul, Manifold.CircleSurgery.norm_circleVector]
  have hK : IsCompact (T '' {p : CircleModel | ‖p.1‖ ≤ 1}) := by
    refine IsCompact.image ?_ hTd.contMDiff.continuous
    rw [show {p : CircleModel | ‖p.1‖ ≤ 1} = closedBall 0 1 ×ˢ univ from by ext p; simp]
    exact (isCompact_closedBall _ _).prod isCompact_univ
  have hout : ∀ y : B, ∃ q, G' q = y := fun ⟨_, q, rfl⟩ => ⟨q, rfl⟩
  -- a thinner sphere tube keeps away from the rest
  have : T2Space D.Space := D.t2Space fun x y hx hy => by
    obtain ⟨q, rfl⟩ := hout y
    refine ⟨Subtype.val ⁻¹' (T '' {p | ‖p.1‖ ≤ 1})ᶜ,
      Subtype.val ⁻¹' (G '' {q | ‖q.2‖ < 1}),
      hK.isClosed.isOpen_compl.preimage continuous_subtype_val,
      (hG.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage
        continuous_subtype_val, ?_, ⟨q, ?_, rfl⟩, ?_⟩
    · rintro ⟨p, -, hp⟩
      exact hx (by rw [hDU]; exact ⟨p, hp⟩)
    · show ‖q.2‖ < 1
      rw [show q.2 = 0 from of_not_not fun h0 => hy (hV q h0)]
      simp
    · intro x' hx' hxU ⟨q', hq', hqe⟩
      rw [hDU] at hxU
      obtain ⟨p, hp, hpx⟩ := hU x' hxU
      rw [hDσ, hσ x' hxU, ← hpx, hρT] at hqe
      refine hx' ⟨p, ?_, hpx⟩
      show ‖p.1‖ ≤ 1
      rw [← hnorm, ← hG.injective hqe]
      exact le_of_lt hq'
  have hlt : IsOpen (T '' {p : CircleModel | ‖p.1‖ < 1}) :=
    hTopen.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have : CompactSpace D.Space := by
    refine D.compactSpace (K₁ := Subtype.val ⁻¹' (T '' {p : CircleModel | ‖p.1‖ < 1})ᶜ)
      (K₂ := Subtype.val ⁻¹' (G '' {q : SphereModel | ‖q.2‖ ≤ 1})) ?_ ?_ (fun x => ?_) fun y => ?_
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hlt.isClosed_compl.isCompact
      · refine fun z hz => ⟨⟨z, fun ⟨p, (hp : p.1 = 0), hpe⟩ => hz ⟨p, ?_, hpe⟩⟩, rfl⟩
        simp [hp]
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · refine IsCompact.image ?_ hG.isLocalDiffeomorph.contMDiff.continuous
        rw [show {q : SphereModel | ‖q.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 from by ext q; simp]
        exact isCompact_univ.prod (isCompact_closedBall _ _)
      · rintro _ ⟨q, -, rfl⟩
        exact ⟨G' q, rfl⟩
    · by_cases hx : x.1 ∈ T '' {p | ‖p.1‖ < 1}
      · obtain ⟨p, hp, hpx⟩ := hx
        refine Or.inr ⟨by rw [hDU]; exact ⟨p, hpx⟩, exchange p, ?_, ?_⟩
        · show ‖(exchange p).2‖ ≤ 1
          rw [hnorm]
          exact le_of_lt hp
        · rw [hDσ, hσ x ⟨p, hpx⟩, ← hpx, hρT]
      · exact Or.inl hx
    · obtain ⟨q, rfl⟩ := hout y
      by_cases hq : ‖q.2‖ ≤ 1
      · exact Or.inl ⟨q, hq, rfl⟩
      · have h0 : q.2 ≠ 0 := fun h0 => hq (by simp [h0])
        have hp := exchangeInv_fst_ne h0
        have hτ : D.τ (G' q) = ⟨T (exchangeInv q), hA _ hp⟩ := by
          have h := D.τ_σ _ (hDU' _ hp)
          rwa [hDσ, hσT _ hp, exchange_exchangeInv h0] at h
        refine Or.inr ⟨hV q h0, ?_⟩
        rw [hτ]
        rintro ⟨p, hp', hpe⟩
        refine hq (le_of_lt ?_)
        rw [← norm_exchangeInv_fst, ← hTi hpe]
        exact hp'
  obtain ⟨o, hol, hor⟩ := Manifold.OpenGluing.exists_orientation hD1
    (X.orientation.restrictOpens A) (W.orientation.restrictOpens B) fun x hx => by
      rw [hDU] at hx
      rw [hDσ]
      exact (hσd x hx).2
  -- the collars
  have hCint : ∀ x ∈ C, x ∉ (𝓡∂ (3 + 1)).boundary X.carrier := by
    rintro _ ⟨p, -, rfl⟩ h
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (T p)).1
      (((hTd p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) h
  obtain ⟨δi, hδi, havi⟩ := BordismB.exists_collar_avoid X
    X.isLocalDiffeomorph_inCollar.contMDiff.continuous (BordismB.inEnd_mem_boundary X)
    hCc.isClosed hCint
  obtain ⟨δo, hδo, havo⟩ := BordismB.exists_collar_avoid X
    X.isLocalDiffeomorph_outCollar.contMDiff.continuous (BordismB.outEnd_mem_boundary X)
    hCc.isClosed hCint
  let h : X.carrier → D.Space :=
    extend (Subtype.val : A → X.carrier) D.inl fun _ => D.inr (Classical.arbitrary B)
  let F : SphereModel → D.Space := fun q => D.inr (G' q)
  have hh : ∀ x : A, h x = D.inl x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hhd : ∀ {z}, z ∉ C → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h z ∧
      X.orientation.PreservesAt o h z := fun {z} hz => by
    have hd := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Subtype.val : A → X.carrier)) (w := ⟨z, hz⟩)
      (Manifold.isLocalDiffeomorph_subtype_val A _)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _) (Eventually.of_forall hh)
    exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : A → X.carrier))
      (w := ⟨z, hz⟩) (X.orientation.restrictOpens_preserves A _)
      (by rw [show h ∘ Subtype.val = D.inl from funext hh]; exact hol _)
      (hd.mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A _).mdifferentiableAt (by simp))⟩
  have hhi : InjOn h Cᶜ := fun x hx y hy e =>
    congrArg Subtype.val (D.inl_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (by rw [← hh, ← hh]; exact e))
  let ci : EuclideanHalfSpace 1 × A₀.carrier → X.carrier := Manifold.shrunkCollar X.inCollar δi
  let co : EuclideanHalfSpace 1 × B₀.carrier → X.carrier := Manifold.shrunkCollar X.outCollar δo
  have hci : ∀ p, ci p ∉ C := fun p hm => by
    obtain ⟨q, hq, hqe⟩ := Manifold.shrunkCollar_mem_image X.inCollar hδi p
    exact havi q hq (hqe ▸ hm)
  have hco : ∀ p, co p ∉ C := fun p hm => by
    obtain ⟨q, hq, hqe⟩ := Manifold.shrunkCollar_mem_image X.outCollar hδo p
    exact havo q hq (hqe ▸ hm)
  have hci0 : ∀ {p : EuclideanHalfSpace 1 × A₀.carrier}, p.1.1 0 = 0 → ci p = X.inCollar p :=
    fun hp0 => Manifold.shrunkCollar_of_lt hδi (by rw [hp0]; linarith)
  have hco0 : ∀ {p : EuclideanHalfSpace 1 × B₀.carrier}, p.1.1 0 = 0 → co p = X.outCollar p :=
    fun hp0 => Manifold.shrunkCollar_of_lt hδo (by rw [hp0]; linarith)
  have hcid := Manifold.isLocalDiffeomorph_shrunkCollar X.isLocalDiffeomorph_inCollar hδi
  have hcod := Manifold.isLocalDiffeomorph_shrunkCollar X.isLocalDiffeomorph_outCollar hδo
  have hbA : ∀ x : A,
      x ∈ (𝓡∂ 4).boundary A ↔ (x : X.carrier) ∈ (𝓡∂ 4).boundary X.carrier := by
    intro x
    show (𝓡∂ 4).IsBoundaryPoint x ↔ (𝓡∂ 4).IsBoundaryPoint (x : X.carrier)
    rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A x).isInteriorPoint_iff (by simp)
  have hbB : ∀ y : B, y ∉ (𝓡∂ 4).boundary B := fun y hy =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint y).1
      (((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) B y).isInteriorPoint_iff (by simp)).2
        BoundarylessManifold.isInteriorPoint) hy
  let M : BordismB A₀ B₀ :=
    { carrier := D.Space
      orientation := o
      inCollar := fun p => h (ci p)
      outCollar := fun p => h (co p)
      isLocalDiffeomorph_inCollar := fun p =>
        IsLocalDiffeomorphAt.comp _ _ (hcid p) (hhd (hci p)).1
      injective_inCollar := fun p q e =>
        Manifold.injective_shrunkCollar X.injective_inCollar hδi (hhi (hci p) (hci q) e)
      preserves_inCollar := fun p => Manifold.Orientation.PreservesAt.comp (hhd (hci p)).2
        (Manifold.Orientation.Preserves.shrunkCollar X.isLocalDiffeomorph_inCollar
          X.preserves_inCollar hδi p)
        ((hhd (hci p)).1.mdifferentiableAt (by simp)) ((hcid p).mdifferentiableAt (by simp))
      isLocalDiffeomorph_outCollar := fun p =>
        IsLocalDiffeomorphAt.comp _ _ (hcod p) (hhd (hco p)).1
      injective_outCollar := fun p q e =>
        Manifold.injective_shrunkCollar X.injective_outCollar hδo (hhi (hco p) (hco q) e)
      reverses_outCollar := fun p => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hhd (hco p)).2)
        (Manifold.Orientation.Preserves.shrunkCollar X.isLocalDiffeomorph_outCollar
          X.reverses_outCollar hδo p)
        ((hhd (hco p)).1.mdifferentiableAt (by simp)) ((hcod p).mdifferentiableAt (by simp))
      disjoint_range := by
        rw [disjoint_left]
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        obtain ⟨p', -, hp'⟩ := Manifold.shrunkCollar_mem_image X.inCollar hδi p
        obtain ⟨q', -, hq'⟩ := Manifold.shrunkCollar_mem_image X.outCollar hδo q
        exact disjoint_left.1 X.disjoint_range ⟨p', rfl⟩
          ⟨q', hq'.trans ((hhi (hco q) (hci p) hq).trans hp'.symm)⟩
      boundary_eq := by
        show (𝓡∂ 4).boundary D.Space = _
        rw [Manifold.OpenGluing.boundary_eq hD (by simp)]
        ext z
        simp only [mem_union, mem_image, mem_ofPred_eq]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, -⟩)
          · have hx' := (hbA x).1 hx
            rw [X.boundary_eq] at hx'
            rcases hx' with ⟨p, hp0, hpe⟩ | ⟨p, hp0, hpe⟩
            · exact Or.inl ⟨p, hp0, by rw [hci0 hp0, hpe, hh]⟩
            · exact Or.inr ⟨p, hp0, by rw [hco0 hp0, hpe, hh]⟩
          · exact absurd hy (hbB y)
        · rintro (⟨p, hp0, rfl⟩ | ⟨p, hp0, rfl⟩)
          · refine Or.inl ⟨⟨ci p, hci p⟩, (hbA _).2 ?_, (hh _).symm⟩
            show ci p ∈ _
            rw [hci0 hp0, X.boundary_eq]
            exact Or.inl ⟨p, hp0, rfl⟩
          · refine Or.inl ⟨⟨co p, hco p⟩, (hbA _).2 ?_, (hh _).symm⟩
            show co p ∈ _
            rw [hco0 hp0, X.boundary_eq]
            exact Or.inr ⟨p, hp0, rfl⟩ }
  have hG'd : ∀ q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G' q := fun q =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val B (G' q)) (hG.isLocalDiffeomorph q)
  have hF : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F ∧ Injective F ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
        M.orientation F := ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (hG'd q)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _),
    D.inr_injective.comp fun q q' e => hG.injective (congrArg Subtype.val e),
    fun q => Manifold.Orientation.PreservesAt.comp (hor _)
      (Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : B → W.carrier))
        (W.orientation.restrictOpens_preserves B _) (hG.preserves q)
        ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) B _).mdifferentiableAt (by simp))
        ((hG'd q).mdifferentiableAt (by simp)))
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _).mdifferentiableAt (by simp))
      ((hG'd q).mdifferentiableAt (by simp))⟩
  refine ⟨M, F, h, hF, fun z hz => hhd hz, hhi, ?_, fun a ha θ => ?_, fun a => ?_, fun b => ?_⟩
  · refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩ ⟨q, hq, hqe⟩
      have hq' : D.inr (G' q) = D.inl ⟨z, hz⟩ := hqe.trans (hh ⟨z, hz⟩)
      obtain ⟨hzU, hzq⟩ := D.inl_eq_inr_iff.1 hq'.symm
      rw [hDU] at hzU
      rw [hDσ] at hzq
      obtain ⟨p, hp, hpz⟩ := hU _ hzU
      have := congrArg Subtype.val hzq
      rw [hσ _ hzU, ← hpz, hρT] at this
      exact hp (norm_eq_zero.1 ((hnorm p).symm.trans (norm_eq_zero.2
        ((congrArg Prod.snd (hG.injective this)).trans hq))))
    · obtain ⟨x | y, rfl⟩ := D.surjective_proj w
      · exact ⟨x, x.2, hh x⟩
      · obtain ⟨q, rfl⟩ := hout y
        have h0 : q.2 ≠ 0 := fun h0 => hw ⟨q, h0, rfl⟩
        refine ⟨_, hA _ (exchangeInv_fst_ne h0), (hh ⟨_, hA _ (exchangeInv_fst_ne h0)⟩).trans ?_⟩
        rw [← D.inr_σ (hDU' _ (exchangeInv_fst_ne h0)), hDσ, hσT _ (exchangeInv_fst_ne h0),
          exchange_exchangeInv h0]
        rfl
  · refine (hh ⟨T (a, θ), hA (a, θ) ha⟩).trans ?_
    rw [← D.inr_σ (hDU' _ ha), hDσ, hσT _ ha]
  · show h (X.inEnd a) = h (ci (Manifold.halfLineMk 0, a))
    rw [hci0 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)]
    rfl
  · show h (X.outEnd b) = h (co (Manifold.halfLineMk 0, b))
    rw [hco0 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)]
    rfl

/-- **Surgery exists along every circle tube.** -/
theorem IsCircleTube.exists_surgery {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T) :
    ∃ (M : ClosedFour) (F : SphereModel → M.carrier) (h : Z.carrier → M.carrier),
      IsExchange Z M T F h := by
  obtain ⟨M, F, h, hF, hh, hinj, him, htube, -, -⟩ :=
    exists_bordismSurgery hT.isLocalDiffeomorph hT.injective hT.preserves
  exact ⟨M, F, h, hT, ⟨hF.1, hF.2.1, hF.2.2⟩, fun z hz => (hh z hz).1, fun z hz => (hh z hz).2,
    hinj, him, htube⟩

end HandleCalculus.Wall

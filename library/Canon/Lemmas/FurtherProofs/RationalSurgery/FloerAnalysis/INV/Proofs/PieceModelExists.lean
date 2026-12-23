/-
Every piece of a pointed family with few basepoints is a punctured plane.
-/
import Canon.Lemmas.FloerAnalysis.INV.PieceModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.BandPants
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.Proofs.SphereComponents
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ExchangeModel

/-!
# Plane models of the pieces exist

On a surface of genus `g` let `g + m` circles leave at most `m + 1` pieces.  Cut along them and
capped by discs, the surface has Euler characteristic `2 m + 2`, so it consists of spheres.  The
sphere of a piece without the point of the basepoint is a plane, in which the centres of the
capping discs can be put at the first points of the axis with any of them at zero.

## Main results

* `FloerAnalysis.INV.exists_pieceModel`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.INV

open _root_.FloerAnalysis _root_.FloerAnalysis.INV

/-- A map into a surface with a left inverse that makes it a local diffeomorphism of the plane is
an immersion. -/
theorem injective_mfderiv_of_comp_isLocalDiffeomorphAt {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    {f : ℂ → X} {F : X → Y} {h : ℂ → Y} {z : ℂ} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) F (f z))
    (hh : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ h z) (he : F ∘ f =ᶠ[𝓝 z] h) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) := by
  have h1 := (hh.bijective_mfderiv (by simp)).1
  rw [← he.mfderiv_eq, mfderiv_comp z hF hf] at h1
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) F (f z)) h1

/-- A germ of an immersion of the plane into a surface gives a disc about its centre, after a
reflection if necessary. -/
theorem exists_isDisc_at_zero_of_immersion {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {q : ℂ → X} {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q V)
    (hq' : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q z)) :
    ∃ (ψ : ℂ → X) (O : Set ℂ), BP.IsDisc ψ O ∧ (0 : ℂ) ∈ O ∧ ψ 0 = q 0 ∧
      ∀ r : ℝ, ψ '' sphere 0 r = q '' sphere 0 r := by
  obtain ⟨t, ht, hti⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
    ((hq.contMDiffAt (hV.mem_nhds h0)).of_le (by simp)) (hq' 0 h0)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hV.mem_nhds h0) ht)
  have hsub : ball (0 : ℂ) δ ⊆ V := fun z hz => (hδsub hz).1
  obtain ⟨κ, hκ, hψ⟩ := exists_isDisc_of_immersion (Q := q) isOpen_ball
    (convex_ball 0 δ).isPreconnected (fun z hz => by simpa [Complex.norm_conj] using hz)
    (hq.mono hsub) (hti.mono fun z hz => (hδsub hz).2) fun z hz => hq' z (hsub hz)
  refine ⟨q ∘ κ, ball 0 δ, hψ, mem_ball_self hδ, ?_, fun r => ?_⟩
  · rcases hκ with rfl | rfl <;> simp
  · rcases hκ with rfl | rfl
    · rfl
    · rw [image_comp]
      congr 1
      exact (Complex.conjLIE.image_sphere 0 r).trans (by rw [map_zero])

/-- Each piece of a pointed family of `g + m` circles with `m + 1` basepoints on a surface of genus
`g` has a plane model with any circle of its boundary at zero. -/
theorem exists_pieceModel {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {g m d : ℕ} (hX : Surface.IsOfType X g 0 0)
    (hd : d = g + m) {w : Fin (m + 1) → X} {γ : Fin d → Circle → X} (hγ : IsPointedFamily w γ)
    (j : Fin (m + 1)) {i : Fin d}
    (hi : (closure (connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)) ∩ range (γ i)).Nonempty) :
    ∃ (N : ℕ) (f : ℂ → X) (idx : ℕ → Fin d), IsPieceModel w γ j N f idx ∧ idx 0 = i := by
  classical
  have : RiemannSurface X := { }
  obtain ⟨T, D, hconn, hcard⟩ := MOV.exists_closedSurface_diffeomorph X hX
  obtain ⟨b, hb, hbd, hcore, hcompl⟩ := MOV.exists_bands D hγ.isSmoothEmbedding hγ.disjoint
  obtain ⟨C⟩ := Canon.nonempty_bandCapping b hb hbd
  set Γ : Set X := ⋃ l, range (γ l)
  set P₀ : Set X := connectedComponentIn Γᶜ (w j)
  have hmemW : ∀ {x : X}, x ∈ Γᶜ → D x ∈ Canon.coreCompl b := fun hx =>
    hcompl ▸ mem_image_of_mem D hx
  set fromX : X → C.surface.carrier := C.toFun ∘ D with hfromX
  set toX : C.surface.carrier → X := D.symm ∘ C.invFun with htoX
  set Z : Set C.surface.carrier := range fun k => C.disc k 0
  have hZ : Z.Finite := finite_range _
  have hfrom : ∀ x ∈ Γᶜ, toX (fromX x) = x := fun x hx => by
    simp [toX, fromX, C.leftInvOn (hmemW hx)]
  have hto : ∀ y ∈ Zᶜ, fromX (toX y) = y := fun y hy => by
    simp [toX, fromX, C.rightInvOn hy]
  have htoΓ : ∀ y ∈ Zᶜ, toX y ∈ Γᶜ := fun y hy => by
    have h := C.mapsTo_invFun hy
    rw [hcompl] at h
    obtain ⟨x, hx, e⟩ := h
    simpa [toX, ← e] using hx
  have hfromc : ContinuousOn fromX Γᶜ := C.contMDiffOn_toFun.continuousOn.comp
    D.continuous.continuousOn fun x hx => hmemW hx
  -- the capped surface consists of spheres
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  have hcomps : Nat.card (ConnectedComponents C.surface.carrier) ≤ m + 1 := by
    have hsurj : Surjective fun n : Fin (m + 1) => ConnectedComponents.mk (fromX (w n)) := by
      intro c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y', hy'Z, hy'⟩ : ∃ y', y' ∉ Z ∧ y' ∈ connectedComponent y := by
        obtain ⟨y', h1, h2⟩ := (Canon.dense_compl_finset_surface
          (Finset.univ.image fun k => C.disc k 0)).inter_open_nonempty _
            isOpen_connectedComponent ⟨y, mem_connectedComponent⟩
        exact ⟨y', by simpa [Z] using h2, h1⟩
      obtain ⟨n, hn, -⟩ := hγ.component (toX y') (htoΓ y' hy'Z)
      refine ⟨n, ConnectedComponents.coe_eq_coe'.2 ?_⟩
      rw [connectedComponent_eq hy']
      exact (isPreconnected_connectedComponentIn.image fromX
        (hfromc.mono (connectedComponentIn_subset _ _))).subset_connectedComponent
          ⟨_, mem_connectedComponentIn (htoΓ y' hy'Z), hto y' hy'Z⟩ ⟨_, hn, rfl⟩
    simpa using Nat.card_le_card_of_surjective _ hsurj
  have hχ := C.hasEulerChar _ (Canon.ClosedOrientedManifold.hasEulerChar_of_homTwoCard hcard)
  set y₀ := fromX (w j) with hy₀
  have hY₀ := isSurfaceOfType_zero_connectedComponent C.surface hχ (by omega) y₀
  -- the sphere of the piece
  let U : TopologicalSpace.Opens C.surface.carrier :=
    ⟨connectedComponent y₀, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let Y : Canon.ClosedOrientedManifold 2 :=
    { carrier := U, orientation := C.surface.orientation.restrict U }
  have : ConnectedSpace Y.carrier := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨ψ₀, dI, hψ₀, hψ₀i, hdI, hψ₀r, hψd⟩ :=
    (show Canon.IsSurfaceOfType 0 0 Y.carrier from hY₀).exists_planeChart_inversion
  -- the sides that are on this sphere
  have hmaps : MapsTo fromX P₀ (U : Set C.surface.carrier) := fun x hx =>
    (isPreconnected_connectedComponentIn.image fromX
      (hfromc.mono (connectedComponentIn_subset _ _))).subset_connectedComponent
        ⟨w j, mem_connectedComponentIn (hγ.notMem j), rfl⟩ ⟨x, hx, rfl⟩
  set S : Finset (Fin d × Bool) := Finset.univ.filter fun k => C.disc k 0 ∈ U with hS
  have hdisc : ∀ k, ∀ v, C.disc k v ∈ connectedComponent (C.disc k 0) := fun k v =>
    (isPreconnected_range (C.isLocalDiffeomorph_disc k).contMDiff.continuous
      ).subset_connectedComponent ⟨0, rfl⟩ ⟨v, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, (i, b₀) ∈ S := by
    obtain ⟨y, hyP, hyi⟩ := hi
    obtain ⟨t, ht⟩ := (hcore i).symm.subset hyi
    have hopen : IsOpenMap fun q => D.symm (b i q) := D.toHomeomorph.symm.isOpenMap.comp
      (Manifold.isOpenMap_of_bijective_mfderiv ((hb i).contMDiff.of_le (by simp))
        (hb i).bijective_mfderiv)
    obtain ⟨_, ⟨q, -, rfl⟩, hq⟩ := mem_closure_iff.1 hyP _ (hopen univ isOpen_univ)
      ⟨(t, 0), mem_univ _, ht⟩
    have hq0 : q.2 ≠ 0 := fun h0 => by
      refine connectedComponentIn_subset _ _ hq (mem_iUnion.2 ⟨i, (hcore i).subset ⟨q.1, ?_⟩⟩)
      rw [← h0]
    have key : ∀ b₀, 0 < Canon.coreSide b₀ * q.2 → (i, b₀) ∈ S := fun b₀ h => by
      have hmem := hmaps hq
      rw [hfromX, comp_apply, D.apply_symm_apply, C.toFun_band i b₀ q h] at hmem
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      change C.disc (i, b₀) 0 ∈ connectedComponent y₀
      rw [connectedComponent_eq hmem, ← connectedComponent_eq (hdisc (i, b₀) _)]
      exact mem_connectedComponent
    rcases hq0.lt_or_gt with h | h
    · exact ⟨false, key false (by simpa [Canon.coreSide] using h)⟩
    · exact ⟨true, key true (by simpa [Canon.coreSide] using h)⟩
  obtain ⟨N, hN⟩ : ∃ N, S.card = N + 1 :=
    ⟨S.card - 1, by have := Finset.card_pos.2 ⟨_, hb₀⟩; omega⟩
  let E₁ : Fin (N + 1) ≃ S := (finCongr hN.symm).trans S.equivFin.symm
  let E : Fin (N + 1) ≃ S := (Equiv.swap 0 (E₁.symm ⟨_, hb₀⟩)).trans E₁
  have hE0 : (E 0 : Fin d × Bool) = (i, b₀) := by simp [E]
  have hES : ∀ k : Fin d × Bool, k ∈ S → ∃ l, (E l : Fin d × Bool) = k := fun k hk =>
    ⟨E.symm ⟨k, hk⟩, by simp⟩
  -- germs at the punctures and at infinity
  set L := Complex.orthonormalBasisOneI.repr with hL
  let c : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin 2) → Y.carrier := fun l =>
    match l with
    | some l => fun v => ψ₀ (L (axisPoint l) + v)
    | none => dI
  have hcl : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c l) 0 := fun l => by
    cases l with
    | none => exact hdI 0
    | some l =>
      let A : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
        { toEquiv := Equiv.addLeft (L (axisPoint l))
          contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
          contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
      exact (A.isLocalDiffeomorph 0).comp (g := ψ₀) (hg := hψ₀ _)
  have hne : ∀ a, ψ₀ a ≠ dI 0 := fun a => hψ₀r.le (mem_range_self a)
  have hcinj : Injective fun l => c l 0 := fun l l' h => by
    cases l <;> cases l' <;> simp [c] at h ⊢
    · exact hne _ h.symm
    · exact hne _ h
    · exact Fin.ext (MOV.axisPoint_injective (L.injective (hψ₀i h)))
  have hlift : ∀ l : Fin (N + 1), ∃ h : EuclideanSpace ℝ (Fin 2) → Y.carrier,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h 0 ∧
      Subtype.val ∘ h =ᶠ[𝓝 0] C.disc (E l) := fun l => by
    obtain ⟨h, h1, -, h3⟩ := U.exists_isLocalDiffeomorphAt_lift
      (u := ⟨C.disc (E l) 0, (Finset.mem_filter.1 (E l).2).2⟩) (C.isLocalDiffeomorph_disc (E l) 0)
      rfl
    exact ⟨h, h1, h3⟩
  choose hc hc1 hc2 using hlift
  let y₁ : Y.carrier := ⟨y₀, mem_connectedComponent⟩
  obtain ⟨g₁, hg₁, hg₁0⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 2)
    (isOpen_univ (X := Y.carrier)) isPreconnected_univ (mem_univ (dI 0)) (mem_univ y₁)
  obtain ⟨G₁, hG₁⟩ := hg₁.exists_diffeomorph
  let c' : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin 2) → Y.carrier := fun l =>
    match l with
    | some l => hc l
    | none => G₁ ∘ dI
  have hc'l : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c' l) 0 := fun l => by
    cases l with
    | none => exact (hdI 0).comp (g := G₁) (hg := G₁.isLocalDiffeomorph _)
    | some l => exact hc1 l
  have hy₀Z : y₀ ∉ Z := fun h => C.mapsTo_toFun (hmemW (hγ.notMem j)) h
  have hG₁0 : G₁ (dI 0) = y₁ := by rw [← hg₁0]; exact congrFun hG₁ _
  have hc'0 : ∀ l, ((c' (some l) 0 : Y.carrier) : C.surface.carrier) = C.disc (E l) 0 := fun l =>
    (hc2 l).eq_of_nhds
  have hc'inj : Injective fun l => c' l 0 := fun l l' h => by
    have h' := congrArg (fun y : Y.carrier => (y : C.surface.carrier)) h
    cases l with
    | none =>
      cases l' with
      | none => rfl
      | some l' =>
        simp only [c', comp_apply, hG₁0] at h'
        exact absurd ⟨(E l' : Fin d × Bool), (hc'0 l').symm.trans h'.symm⟩ hy₀Z
    | some l =>
      cases l' with
      | none =>
        simp only [c', comp_apply, hG₁0] at h'
        exact absurd ⟨(E l : Fin d × Bool), (hc'0 l).symm.trans h'⟩ hy₀Z
      | some l' =>
        refine congrArg some (E.injective (Subtype.ext (by_contra fun hne' => ?_)))
        exact disjoint_left.1 (C.disjoint_disc hne') ⟨0, (hc'0 l).symm⟩
          ⟨0, (hc'0 l').symm.trans h'.symm⟩
  let Q : Bool → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := fun a =>
    bif a then Canon.polarReflection else LinearIsometryEquiv.refl ℝ _
  let sg : Bool → ℤˣ := fun a => bif a then -1 else 1
  have hQ : ∀ a t r, Q a (Canon.turnPolar (t, r)) =
      Canon.turnPolar (((sg a : ℤ) : ℝ) * t, r) := fun a t r => by
    cases a <;> simp [Q, sg, Canon.polarReflection_turnPolar]
  have hT : ∀ (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      {h : EuclideanSpace ℝ (Fin 2) → Y.carrier}, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h 0 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (h ∘ T) 0 := fun T h hh =>
    (T.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := h)
      (hg := (map_zero T).symm ▸ hh)
  let p := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have hor : ∀ (h : EuclideanSpace ℝ (Fin 2) → Y.carrier),
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h 0 → ∃ a, Canon.PreservesOrientationAt
        (Canon.ManifoldOrientation.ofVectorSpace p) Y.orientation (h ∘ Q a) 0 := fun h hh =>
    (Canon.preservesOrientationAt_or_comp Y.orientation hh p Canon.polarReflection
      Canon.det_polarReflection).elim (fun h' => ⟨false, by simpa [Q] using h'⟩)
        fun h' => ⟨true, by simpa [Q] using h'⟩
  choose a ha using fun l => hor _ (hcl l)
  choose a' ha' using fun l => hor _ (hc'l l)
  obtain ⟨γG, hγG, hgerm⟩ := Canon.exists_isCompactlyIsotopicToId_germs le_rfl
    (fun l => hT (Q (a l)) (hcl l)) (fun l => hT (Q (a' l)) (hc'l l)) ha ha'
    (fun l l' h => hcinj (by simpa using h)) (fun l l' h => hc'inj (by simpa using h))
  obtain ⟨G, hG⟩ := hγG.isIsotopicToIdIn_univ.exists_diffeomorph
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (∀ l, G (c l (Q (a l) v)) = c' l (Q (a' l) v)) ∧
      ∀ l, ((hc l (Q (a' (some l)) v) : Y.carrier) : C.surface.carrier) =
        C.disc (E l) (Q (a' (some l)) v) := by
    refine ((eventually_all.2 hgerm).mono fun v hv l => ?_).and (eventually_all.2 fun l => ?_)
    · exact (congrFun hG _).trans (hv l)
    · exact ((Q (a' (some l))).continuous.tendsto' 0 0 (map_zero _)).eventually (hc2 l)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have h00 := hball 0 (mem_ball_self hρ₀)
  -- the chart
  set P : Set ℂ := axisPoint '' Iic N with hPdef
  let φ : ℂ → Y.carrier := fun z => G (ψ₀ (L z))
  have hφ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ := fun z =>
    ((L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (g := ψ₀)
      (hg := hψ₀ _)).comp (g := G) (hg := G.isLocalDiffeomorph _)
  have hφi : Injective φ := G.injective.comp (hψ₀i.comp L.injective)
  have hcentre : ∀ l : Fin (N + 1), (φ (axisPoint l) : C.surface.carrier) = C.disc (E l) 0 := by
    intro l
    have h1 := h00.1 (some l)
    simp only [map_zero, c, c', add_zero] at h1
    rw [show φ (axisPoint l) = hc l 0 from h1]
    exact hc'0 l
  have hinf : G (dI 0) = y₁ := by
    have h1 := h00.1 none
    simpa [c, c', hG₁0] using h1
  have hφZ : ∀ z ∉ P, (φ z : C.surface.carrier) ∉ Z := by
    rintro z hz ⟨k, hk⟩
    obtain ⟨l, rfl⟩ := hES k (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      show C.disc k 0 ∈ U
      rw [show C.disc k 0 = (φ z : C.surface.carrier) from hk]
      exact (φ z).2⟩)
    refine hz ⟨l, mem_Iic.2 (Nat.lt_succ_iff.1 l.2), hφi (Subtype.ext ?_)⟩
    rw [hcentre]
    exact hk
  have hPo : IsOpen Pᶜ := ((finite_Iic N).image _).isClosed.isOpen_compl
  set f : ℂ → X := fun z => toX (φ z) with hf
  have htoc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ toX Zᶜ :=
    D.symm.contMDiff.comp_contMDiffOn C.contMDiffOn_invFun
  have hfromd : ∀ x ∈ Γᶜ, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) fromX x := fun x hx =>
    ((C.contMDiffOn_toFun.contMDiffAt ((Canon.isOpen_coreCompl hb).mem_nhds (hmemW hx))).comp x
      D.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have himm : ∀ {h : ℂ → Y.carrier} {V : Set ℂ}, IsOpen V →
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ h → (∀ z ∈ V, (h z : C.surface.carrier) ∉ Z) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => toX (h z)) V ∧
        ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => toX (h z)) z) := by
    intro h V hV hh hhZ
    have hval : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞
        (fun z => (h z : C.surface.carrier)) z := fun z =>
      (hh z).comp (g := (Subtype.val : U → C.surface.carrier))
        (hg := U.isLocalDiffeomorph_val _)
    have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => toX (h z)) V :=
      htoc.comp (fun z _ => (hval z).contMDiffAt.contMDiffWithinAt) fun z hz => hhZ z hz
    refine ⟨hsm, fun z hz => injective_mfderiv_of_comp_isLocalDiffeomorphAt
      ((hsm.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp))
      (hfromd _ (htoΓ _ (hhZ z hz))) (hval z) ?_⟩
    filter_upwards [hV.mem_nhds hz] with z' hz'
    exact hto _ (hhZ z' hz')
  obtain ⟨hfd, hfd'⟩ := himm hPo hφ hφZ
  have hfi : InjOn f Pᶜ := fun z hz z' hz' h => hφi <| Subtype.ext <| by
    rw [← hto _ (hφZ z hz), ← hto _ (hφZ z' hz')]
    exact congrArg fromX h
  -- the image
  have himage : f '' Pᶜ = P₀ \ {w j} := by
    have hUc : IsPreconnected ((U : Set C.surface.carrier) \ Z) :=
      Manifold.isPreconnected_diff_finite (I := 𝓡 2)
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) U.2
        isPreconnected_connectedComponent (fun _ _ => BoundarylessManifold.isInteriorPoint) hZ
    have hsub : toX '' ((U : Set C.surface.carrier) \ Z) ⊆ P₀ :=
      (hUc.image toX (htoc.continuousOn.mono fun y hy => hy.2)).subset_connectedComponentIn
        ⟨y₀, ⟨mem_connectedComponent, hy₀Z⟩, hfrom _ (hγ.notMem j)⟩
        (image_subset_iff.2 fun y hy => htoΓ y hy.2)
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨hsub ⟨_, ⟨(φ z).2, hφZ z hz⟩, rfl⟩, fun h => ?_⟩
      have h1 : φ z = y₁ := Subtype.ext (by rw [← hto _ (hφZ z hz)]; exact congrArg fromX h)
      exact hne _ (G.injective (h1.trans hinf.symm))
    · rintro x ⟨hx, hxw⟩
      have hxΓ := connectedComponentIn_subset _ _ hx
      let y : Y.carrier := ⟨fromX x, hmaps hx⟩
      have hy1 : G.symm y ≠ dI 0 := fun h => hxw <| by
        have := congrArg (fun y : Y.carrier => toX y) ((congrArg G h).trans hinf)
        simpa [y, y₁, y₀, hfrom _ hxΓ, hfrom _ (hγ.notMem j)] using this
      obtain ⟨v, hv⟩ := hψ₀r.ge hy1
      have hφv : φ (L.symm v) = y := by simp [φ, hv]
      refine ⟨L.symm v, ?_, ?_⟩
      · rintro ⟨l, hl, e⟩
        have h1 := hcentre ⟨l, Nat.lt_succ_iff.2 (mem_Iic.1 hl)⟩
        rw [show axisPoint ((⟨l, Nat.lt_succ_iff.2 (mem_Iic.1 hl)⟩ : Fin (N + 1)) : ℕ) = L.symm v
          from e, hφv] at h1
        exact C.mapsTo_toFun (hmemW hxΓ) ⟨_, h1.symm⟩
      · show toX (φ (L.symm v)) = x
        rw [hφv]
        exact hfrom x hxΓ
  -- the ends
  let idx : ℕ → Fin d := fun l => if h : l ≤ N then (E ⟨l, Nat.lt_succ_iff.2 h⟩ : Fin d × Bool).1
    else i
  have hend : ∀ l ≤ N, ∃ A ε, IsSmoothEnd 𝓘(ℝ, ℂ) f (axisPoint l) 0 A ε ∧
      A '' sphere 0 1 = range (γ (idx l)) := by
    intro l hl
    set l' : Fin (N + 1) := ⟨l, Nat.lt_succ_iff.2 hl⟩
    set k : Fin d × Bool := (E l' : Fin d × Bool) with hk
    have hidx : idx l = k.1 := by simp only [idx, dif_pos hl]; rfl
    set a₁ := a (some l')
    set a₂ := a' (some l')
    set σ : ℤ := ((sg (xor a₁ a₂) : ℤˣ) : ℤ)
    have hσ : σ * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hband : ∀ t s, D.symm (b k.1 (t + 1, s)) = D.symm (b k.1 (t, s)) := fun t s =>
      congrArg D.symm ((hb k.1).periodic t s)
    have hinj : ∀ q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (D.symm ∘ b k.1) q) := fun q => by
      rw [mfderiv_comp q (D.symm.mdifferentiable (by simp) _)
        ((hb k.1).contMDiff.mdifferentiableAt (by simp))]
      exact ((D.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
        ((hb k.1).bijective_mfderiv q).1
    obtain ⟨A, hA, hAr⟩ := MOV.exists_isSmoothEnd_of_band (f := f) (p := axisPoint l)
      (e := D.symm ∘ b k.1) (D.symm.contMDiff.comp (hb k.1).contMDiff) hinj hband
      (fun t t' h => ((hb k.1).injective_mod _ _ (D.symm.injective h)).2) hσ
      (Canon.coreSide_mul_self k.2) (lt_min hρ₀ one_pos) (min_le_right _ _) fun r t hr hrρ => by
        have hv : Canon.turnPolar (((sg a₂ : ℤ) : ℝ) * t, r) ∈ ball 0 ρ₀ := by
          rw [mem_ball_zero_iff, Canon.norm_turnPolar, abs_of_pos hr]
          exact hrρ.trans_le (min_le_left _ _)
        obtain ⟨h1, h2⟩ := hball _ hv
        have h1' := h1 (some l')
        have h2' := h2 l'
        rw [hQ, hQ] at h1'
        rw [hQ] at h2'
        have e1 : ((sg a₁ : ℤ) : ℝ) * (((sg a₂ : ℤ) : ℝ) * t) = (σ : ℝ) * t := by
          simp only [σ]; cases a₁ <;> cases a₂ <;> simp [sg]
        have e2 : ((sg a₂ : ℤ) : ℝ) * (((sg a₂ : ℤ) : ℝ) * t) = t := by
          cases a₂ <;> simp [sg]
        rw [e1, e2] at h1'
        rw [e2] at h2'
        have hq : (0 : ℝ) < Canon.coreSide k.2 * (Canon.coreSide k.2 * r) := by
          rwa [← mul_assoc, Canon.coreSide_mul_self, one_mul]
        have h3 : C.toFun (b k.1 (t, Canon.coreSide k.2 * r)) =
            C.disc k (Canon.turnPolar (t, r)) := by
          rw [C.toFun_band k.1 k.2 _ hq, ← mul_assoc, Canon.coreSide_mul_self, one_mul]
        have h4 : φ (axisPoint l + (r : ℂ) * Complex.exp ((2 * π * ((σ : ℝ) * t) : ℝ) *
          Complex.I)) =
            hc l' (Canon.turnPolar (t, r)) :=
          (congrArg (fun v => G (ψ₀ v)) (map_add L _ _)).trans h1'
        show toX (φ _) = D.symm (b k.1 (t, Canon.coreSide k.2 * r))
        rw [h4, h2', ← hk, ← h3]
        simp only [toX, comp_apply]
        exact congrArg D.symm (C.leftInvOn (Canon.apply_mem_coreCompl hb hbd k.1
          (mul_ne_zero (Canon.coreSide_ne_zero _) hr.ne')))
    exact ⟨A, _, hA, hidx ▸ hAr.trans (hcore k.1)⟩
  -- the disc at infinity
  let q : ℂ → Y.carrier := fun z => G₁ (dI (L z))
  have hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ q := fun z =>
    ((L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (g := dI)
      (hg := hdI _)).comp (g := G₁) (hg := G₁.isLocalDiffeomorph _)
  have hVo : IsOpen {z : ℂ | (q z : C.surface.carrier) ∉ Z} :=
    hZ.isClosed.isOpen_compl.preimage (continuous_subtype_val.comp hq.contMDiff.continuous)
  have hq0 : q 0 = y₁ := by simp [q, hG₁0]
  obtain ⟨hqd, hqd'⟩ := himm hVo hq fun z hz => hz
  obtain ⟨ψ, O, hψ, h0O, hψ0, hψs⟩ := exists_isDisc_at_zero_of_immersion hVo
    (show (q 0 : C.surface.carrier) ∉ Z by rw [hq0]; exact hy₀Z) hqd hqd'
  refine ⟨N, f, idx, ⟨hfd, hfd', hfi, himage, hend, ψ, O, hψ, h0O, ?_, ?_⟩, ?_⟩
  · rw [hψ0]
    show toX (q 0) = w j
    rw [hq0]
    exact hfrom _ (hγ.notMem j)
  · filter_upwards [eventually_gt_atTop ρ₀⁻¹] with R hR
    have hR0 : 0 < R := (inv_pos.2 hρ₀).trans hR
    have hsm : R⁻¹ < ρ₀ := (inv_lt_comm₀ hρ₀ hR0).1 hR
    set v' : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 R⁻¹
    have hinv : ψ₀ '' sphere (0 : EuclideanSpace ℝ (Fin 2)) R = dI '' v' := by
      apply Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hv
        have hn : ‖(‖v‖ ^ 2)⁻¹ • v‖ = R⁻¹ := by
          rw [norm_smul, norm_inv, norm_pow, norm_norm, hv]
          field_simp
        refine ⟨(‖v‖ ^ 2)⁻¹ • v, mem_sphere_zero_iff_norm.2 hn, ?_⟩
        rw [← hψd _ (norm_pos_iff.1 (by rw [hn]; positivity)), hn, smul_smul, hv]
        congr 1
        field_simp
        exact one_smul ℝ v
      · rintro _ ⟨v, hv, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hv
        refine ⟨(‖v‖ ^ 2)⁻¹ • v, mem_sphere_zero_iff_norm.2 ?_,
          hψd v (norm_pos_iff.1 (by rw [hv]; positivity))⟩
        rw [norm_smul, norm_inv, norm_pow, norm_norm, hv]
        field_simp
    have hG' : G '' (dI '' v') = (G₁ ∘ dI) '' v' := by
      have key : ∀ v ∈ v', G (dI (Q (a none) v)) = G₁ (dI (Q (a' none) v)) := fun v hv =>
        (hball v (by rw [mem_sphere_zero_iff_norm] at hv; rw [mem_ball_zero_iff]; linarith)).1 none
      have hQi : ∀ b, Q b '' v' = v' := fun b => by
        rw [(Q b).image_sphere, map_zero]
      calc G '' (dI '' v') = G '' (dI '' (Q (a none) '' v')) := by rw [hQi]
        _ = (fun v => G₁ (dI (Q (a' none) v))) '' v' := by
            rw [image_image, image_image]; exact image_congr key
        _ = (G₁ ∘ dI) '' v' := (image_comp (G₁ ∘ dI) (Q (a' none)) v').trans (by rw [hQi])
    have hLs : ∀ r : ℝ, L '' sphere (0 : ℂ) r = sphere 0 r := fun r => by
      rw [L.image_sphere, map_zero]
    rw [hψs]
    calc f '' sphere 0 R = (fun y : Y.carrier => toX y) '' (G '' (ψ₀ '' (L '' sphere 0 R))) := by
          simp only [image_image]; rfl
      _ = (fun y : Y.carrier => toX y) '' ((G₁ ∘ dI) '' (L '' sphere 0 R⁻¹)) := by
          rw [hLs, hinv, hG', hLs]
      _ = _ := by simp only [image_image]; rfl
  · simp only [idx, dif_pos (Nat.zero_le N)]
    rw [show (⟨0, Nat.lt_succ_iff.2 (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 from rfl, hE0]

end FurtherProofs.RationalSurgery.FloerAnalysis.INV

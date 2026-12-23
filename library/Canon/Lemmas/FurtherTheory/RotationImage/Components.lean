/-
The rotations at the single boundary components.
-/
import Canon.Lemmas.FurtherTheory.RotationImage.Basic

/-!
# Rotations at single boundary components

A boundary interval and its two ends lie on one boundary component.  So the flags that a rotation
gives to the special points of one component come from the flags there alone: rotations at
different components commute, and their product over all components is the rotation.

## Main results

* `FurtherTheory.RotationImage.mid_mem_component_iff`: an interval and its ends share a component.
* `FurtherTheory.RotationImage.exists_isComponentRotationImage`: existence.
* `FurtherTheory.RotationImage.componentRotation_commute`: commutation.
* `FurtherTheory.RotationImage.isRotationImage_of_components`: the product.
-/

open Surface Filter Topology FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups Manifold

noncomputable section

namespace FurtherTheory.RotationImage

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] {P : Finset M} {F E : Type*}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- **A boundary interval lies with both its ends on one component of the boundary.** -/
theorem mid_mem_component_iff {f : F} {k : Fin 3} (hb : T.IsBoundaryEdge (T.side f k)) (x : M) :
    ((T.faceMap f (triangleMid k) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x ↔
      (cornerPoint T (f, k) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x) ∧
    ((T.faceMap f (triangleMid k) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x ↔
      (cornerPoint T (f, k + 1) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x) := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  set B := TopManifold.boundary 2 M
  set side : Set idealTriangle := {z | (z : Fin 3 → ℝ) (k + 2) = 0}
  set S : Set M := (fun z => (T.faceMap f z : M)) '' side
  have hb' : ∀ q : F × Fin 3, T.side q.1 q.2 = T.side f k → q = (f, k) := fun q hq => by
    obtain ⟨p, -, hp⟩ := hb
    exact (hp q hq).trans (hp (f, k) rfl).symm
  have hsub : S ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    show _ ∈ TopManifold.boundary 2 M
    rw [TopManifold.boundary_eq_modelBoundary]
    exact (IdealRealization.apply_mem_boundary_iff (isOpenEmbedding_toHomeomorph T) _).2
      ((IdealRealization.mk_mem_boundary_iff f z).2 ⟨k, hz, hb'⟩)
  have hside : IsPreconnected side := by
    have e : side =
        Set.range fun t : Set.Ioo (0 : ℝ) 1 => (⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩ :
          idealTriangle) := by
      ext z
      constructor
      · intro hz
        refine ⟨⟨(z : Fin 3 → ℝ) (k + 1), (idealTriangle_pos_of_side z.2 hz).2,
          idealTriangle_lt_one z.2 _⟩, ?_⟩
        exact Subtype.ext (eq_sideAt z.2 hz).symm
      · rintro ⟨t, rfl⟩
        exact sideAt_add_two k _
    have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    rw [e]
    refine isPreconnected_range ((continuous_pi fun i => ?_).subtype_mk _)
    unfold sideAt
    split_ifs <;> fun_prop
  have hS : IsPreconnected (closure S) := (hside.image _
    (continuous_subtype_val.comp (T.continuous_faceMap f)).continuousOn).closure
  have hB : IsClosed B := by
    show IsClosed (TopManifold.boundary 2 M)
    rw [TopManifold.boundary_eq_modelBoundary]
    exact isClosed_boundary
  have hcl : closure S ⊆ B := closure_minimal hsub hB
  obtain ⟨u, v, hu, hv, huv⟩ := exists_sidePoints_tendsto k k
  have hmem : ∀ {w : ℝ → idealTriangle} {i : Fin 3},
      Tendsto w (𝓝[>] 0) (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ side) → (cornerPoint T (f, i) : M) ∈ closure S := fun hw he =>
    mem_closure_of_tendsto ((tendsto_cornerPoint T f _).comp hw)
      (he.mono fun t ht => Set.mem_image_of_mem _ ht)
  have h0 := hmem hu (huv.mono fun t ht => by
    show (u t : Fin 3 → ℝ) (k + 2) = 0
    rw [ht.1, sideAt_add_two])
  have h1 := hmem hv (huv.mono fun t ht => by
    show (v t : Fin 3 → ℝ) (k + 2) = 0
    rw [ht.2, sideAt_add_two])
  have hm : (T.faceMap f (triangleMid k) : M) ∈ closure S :=
    subset_closure ⟨_, sideAt_add_two k _, rfl⟩
  have key : ∀ {a c : M}, a ∈ closure S → c ∈ closure S → a ∈ connectedComponentIn B x →
      c ∈ connectedComponentIn B x := fun ha hc hax => by
    rw [connectedComponentIn_eq hax]
    exact hS.subset_connectedComponentIn ha hcl hc
  exact ⟨⟨key hm h0, key h0 hm⟩, ⟨key hm h1, key h1 hm⟩⟩

variable {L L' : FramedLocalSystem K m P} {G G' : F → Fin 3 → Flag K m}

/-- **The rotation at one component at the corners.** -/
theorem isComponentRotationImage_iff (x : M)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    (hG' : ∀ f i, IsCornerFlag T L' f i triangleCentre (G' f i)) :
    IsComponentRotationImage T x L L' ↔ L'.localSystem = L.localSystem ∧
      (∀ f i, (cornerPoint T (f, i) : M) ∉ connectedComponentIn (TopManifold.boundary 2 M) x →
        G' f i = G f i) ∧
      ∀ f k, T.IsBoundaryEdge (T.side f k) →
        (cornerPoint T (f, k) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x →
        G' f k = G f (k + 1) := by
  refine and_congr_right fun hls => and_congr ?_ ?_
  · have hθ : ∀ f a b, classTransport L'.localSystem (T.faceClass f a b) =
        MonoidHom.id _ (classTransport L.localSystem (T.faceClass f a b)) := fun f a b => by
      rw [hls]; rfl
    have hR : ∀ (A : PGL(m, K)) (Φ Ψ : Flag K m), Ψ = Φ → A • Ψ = A • Φ :=
      fun A _ _ h => congrArg (A • ·) h
    refine ⟨fun h f i hi => rel_of_eventually_flag (R := fun Φ Ψ => Ψ = Φ) _ hθ hR (h _ hi)
      (hG f i) (hG' f i), fun h p hp => eventually_flag_rel (R := fun Φ Ψ => Ψ = Φ) _ hθ hR p ?_⟩
    rintro f i rfl
    exact ⟨_, _, hG f i, hG' f i, h f i hp⟩
  · refine forall₂_congr fun f k => forall_congr' fun hb => ?_
    refine imp_congr (mid_mem_component_iff hb x).1
      ⟨?_, fun e => ⟨_, (hG f (k + 1)).move _, hls ▸ e ▸ (hG' f k).move (triangleMid k)⟩⟩
    rintro ⟨Φ, h1, h2⟩
    have e := (h2.unique ((hG' f k).move _)).symm.trans (h1.unique ((hG f (k + 1)).move _))
    rw [hls] at e
    exact smul_left_cancel _ e

omit [CompactSpace M] in
/-- The midpoint of a boundary side is a boundary point. -/
theorem mid_mem_boundary {f : F} {k : Fin 3} (hb : T.IsBoundaryEdge (T.side f k)) :
    (T.faceMap f (triangleMid k) : M) ∈ TopManifold.boundary 2 M := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  obtain ⟨p, -, hp⟩ := hb
  rw [TopManifold.boundary_eq_modelBoundary]
  exact (IdealRealization.apply_mem_boundary_iff (isOpenEmbedding_toHomeomorph T) _).2
    ((IdealRealization.mk_mem_boundary_iff f (triangleMid k)).2
      ⟨k, sideAt_add_two k _, fun q hq => (hp q hq).trans (hp (f, k) rfl).symm⟩)

omit [CompactSpace M] in
/-- On a connected boundary the rotation at a boundary component is the whole rotation. -/
theorem isComponentRotationImage_iff_isRotationImage {x : M}
    (hx : connectedComponentIn (TopManifold.boundary 2 M) x = TopManifold.boundary 2 M) :
    IsComponentRotationImage T x L L' ↔ IsRotationImage T L L' := by
  unfold IsComponentRotationImage IsRotationImage
  rw [hx]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun f k => forall_congr' fun hb => imp_iff_right (mid_mem_boundary hb)

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- Two corners on glued sides lie on the same component. -/
theorem mem_component_of_isMate {f g : F} {k l : Fin 3} (h : T.IsMate (f, k) (g, l)) (x : M) :
    (cornerPoint T (f, k) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x ↔
      (cornerPoint T (g, l + 1) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x := by
  rw [(cornerPoint_eq_of_isMate h).1]

/-- **The flags of a component rotation**: those of the rotation at the special points of the
component and the old ones elsewhere. -/
theorem componentRotation_flags {L R : FramedLocalSystem K m P} {x : M}
    (h : IsComponentRotationImage T x L L') (hR : IsRotationImage T L R)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    (hG' : ∀ f i, IsCornerFlag T L' f i triangleCentre (G' f i)) {H : F → Fin 3 → Flag K m}
    (hH : ∀ f i, IsCornerFlag T R f i triangleCentre (H f i)) (f : F) (i : Fin 3) :
    ((cornerPoint T (f, i) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x →
      G' f i = H f i) ∧
    ((cornerPoint T (f, i) : M) ∉ connectedComponentIn (TopManifold.boundary 2 M) x →
      G' f i = G f i) := by
  classical
  obtain ⟨hls, hout, hin⟩ := (isComponentRotationImage_iff x hG hG').1 h
  obtain ⟨hlsR, hptR, hbdR⟩ := (isRotationImage_iff hG hH).1 hR
  refine ⟨fun hi => ?_, hout f i⟩
  have e : G' = fun f i =>
      if (cornerPoint T (f, i) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x then H f i
      else G f i := by
    refine cornerFlags_unique (T := T) (L := L) (fun f g k l hm => ?_) (fun f g k l hm => ?_)
      (fun f i hp => ?_) fun f k hk => ?_
    · rw [← centreCrossing_of_localSystem_eq hls]
      exact centreCrossing_smul hG' hm
    · simp only [mem_component_of_isMate hm x]
      split_ifs with hc
      · rw [← centreCrossing_of_localSystem_eq hlsR]
        exact centreCrossing_smul hH hm
      · exact centreCrossing_smul hG hm
    · rw [if_neg fun hc => hp (connectedComponentIn_subset _ _ hc)]
      exact hout f i fun hc => hp (connectedComponentIn_subset _ _ hc)
    · split_ifs with hc
      · rw [hin f k hk hc, hbdR f k hk]
      · exact hout f k hc
  rw [e]
  exact if_pos hi

/-- **Every system has a rotation image at each component.** -/
theorem exists_isComponentRotationImage (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (x : M) (L : FramedLocalSystem K m P) : ∃ L', IsComponentRotationImage T x L L' := by
  classical
  obtain ⟨R, hR⟩ := exists_isRotationImage T L
  choose G hG using fun f i => exists_isCornerFlag T L f i triangleCentre
  choose H hH using fun f i => exists_isCornerFlag T R f i triangleCentre
  obtain ⟨hlsR, -, hbdR⟩ := (isRotationImage_iff hG hH).1 hR
  obtain ⟨L', hls, hL'⟩ := exists_system_with_flags (T := T) L (G := fun f i =>
      if (cornerPoint T (f, i) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x then H f i
      else G f i) fun f g k l hm => by
    simp only [mem_component_of_isMate hm x]
    split_ifs with hc
    · rw [← centreCrossing_of_localSystem_eq hlsR]
      exact centreCrossing_smul hH hm
    · exact centreCrossing_smul hG hm
  refine ⟨L', (isComponentRotationImage_iff x hG hL').2
    ⟨hls, fun f i hc => if_neg hc, fun f k hk hc => ?_⟩⟩
  rw [if_pos hc, hbdR f k hk]

/-- **The rotation at a component is one on isomorphism classes**: images of isomorphic systems
are isomorphic. -/
theorem isIsomorphic_of_isComponentRotationImage {L₁ L₂ L₂' : FramedLocalSystem K m P} {x : M}
    (h₁ : IsComponentRotationImage T x L L₁) (h₂ : IsComponentRotationImage T x L₂ L₂')
    (hi : L.IsIsomorphic L₂) : L₁.IsIsomorphic L₂' := by
  obtain ⟨η, hη⟩ := hi
  choose G hG using fun f i => exists_isCornerFlag T L f i triangleCentre
  choose G₁ hG₁ using fun f i => exists_isCornerFlag T L₁ f i triangleCentre
  choose H hH using fun f i => exists_isCornerFlag T L₂ f i triangleCentre
  choose H' hH' using fun f i => exists_isCornerFlag T L₂' f i triangleCentre
  obtain ⟨hls, hout, hin⟩ := (isComponentRotationImage_iff x hG hG₁).1 h₁
  obtain ⟨hls₂, hout₂, hin₂⟩ := (isComponentRotationImage_iff x hH hH').1 h₂
  have hH0 : ∀ f i, H f i = η (T.faceMap f triangleCentre) • G f i := fun f i =>
    (hH f i).unique ((hG f i).map hη)
  refine isIsomorphic_of_starts hη hls hls₂ hG₁ hH' (fun f i hp => ?_) fun f k hk => ?_
  · have hc : (cornerPoint T (f, i) : M) ∉ connectedComponentIn (TopManifold.boundary 2 M) x :=
      fun hc => hp (connectedComponentIn_subset _ _ hc)
    rw [hout₂ f i hc, hH0, hout f i hc]
  · by_cases hc : (cornerPoint T (f, k) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x
    · rw [hin₂ f k hk hc, hH0, hin f k hk hc]
    · rw [hout₂ f k hc, hH0, hout f k hc]

/-- Systems with isomorphic images under the rotation at a component are isomorphic. -/
theorem isIsomorphic_of_isComponentRotationImage_right {L₁ L₂ L₂' : FramedLocalSystem K m P}
    {x : M} (h₁ : IsComponentRotationImage T x L L₁) (h₂ : IsComponentRotationImage T x L₂ L₂')
    (hi : L₁.IsIsomorphic L₂') : L.IsIsomorphic L₂ :=
  isIsomorphic_of_isComponentRotationImage ((isComponentRotationImage_mirrored x L L₁).2 h₁)
    ((isComponentRotationImage_mirrored x L₂ L₂').2 h₂) hi

/-- The flags after rotations at different components, as far as they are done. -/
theorem flags_of_rotation_sequence {N : ℕ} (x : ℕ → M) (S : ℕ → FramedLocalSystem K m P)
    (hS : ∀ n < N, IsComponentRotationImage T (x n) (S n) (S (n + 1)))
    (hdisj : ∀ i < N, ∀ j < N, i ≠ j → ∀ y,
      y ∈ connectedComponentIn (TopManifold.boundary 2 M) (x i) →
        y ∉ connectedComponentIn (TopManifold.boundary 2 M) (x j))
    {R : FramedLocalSystem K m P} (hR : IsRotationImage T (S 0) R)
    (hG : ∀ f i, IsCornerFlag T (S 0) f i triangleCentre (G f i)) {H : F → Fin 3 → Flag K m}
    (hH : ∀ f i, IsCornerFlag T R f i triangleCentre (H f i)) :
    ∀ n ≤ N, (S n).localSystem = (S 0).localSystem ∧ ∀ f i,
      (∀ j < n, (cornerPoint T (f, i) : M) ∈
        connectedComponentIn (TopManifold.boundary 2 M) (x j) →
          IsCornerFlag T (S n) f i triangleCentre (H f i)) ∧
      ((∀ j < n, (cornerPoint T (f, i) : M) ∉
        connectedComponentIn (TopManifold.boundary 2 M) (x j)) →
          IsCornerFlag T (S n) f i triangleCentre (G f i)) := by
  classical
  intro n hn
  induction n with
  | zero => exact ⟨rfl, fun f i => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ => hG f i⟩⟩
  | succ n ih =>
    obtain ⟨hls, hflag⟩ := ih (by omega)
    choose G₀ hG₀ using fun f i => exists_isCornerFlag T (S n) f i triangleCentre
    choose G₁ hG₁ using fun f i => exists_isCornerFlag T (S (n + 1)) f i triangleCentre
    obtain ⟨R₀, hR₀⟩ := exists_isRotationImage T (S n)
    choose H₀ hH₀ using fun f i => exists_isCornerFlag T R₀ f i triangleCentre
    obtain ⟨hlsR, hptR, hbdR⟩ := (isRotationImage_iff hG hH).1 hR
    obtain ⟨hlsR₀, hptR₀, hbdR₀⟩ := (isRotationImage_iff hG₀ hH₀).1 hR₀
    set C := connectedComponentIn (TopManifold.boundary 2 M) (x n)
    have hold : ∀ f i, (cornerPoint T (f, i) : M) ∈ C → G₀ f i = G f i := fun f i hc =>
      (hG₀ f i).unique ((hflag f i).2 fun j hj => hdisj n (by omega) j (by omega) (by omega) _ hc)
    -- the rotation at the component sees the old flags only
    have hloc : ∀ f i, (cornerPoint T (f, i) : M) ∈ C → H₀ f i = H f i := fun f i hc => by
      have e : H₀ = fun f i => if (cornerPoint T (f, i) : M) ∈ C then H f i else H₀ f i := by
        refine cornerFlags_unique (T := T) (L := S n) (fun f g k l hm => ?_) (fun f g k l hm => ?_)
          (fun f i hp => (if_neg fun hc => hp (connectedComponentIn_subset _ _ hc)).symm)
          fun f k hk => ?_
        · rw [← centreCrossing_of_localSystem_eq hlsR₀]
          exact centreCrossing_smul hH₀ hm
        · simp only [C, mem_component_of_isMate hm (x n)]
          split_ifs
          · rw [centreCrossing_of_localSystem_eq hls, ← centreCrossing_of_localSystem_eq hlsR]
            exact centreCrossing_smul hH hm
          · rw [← centreCrossing_of_localSystem_eq hlsR₀]
            exact centreCrossing_smul hH₀ hm
        · split_ifs with hc
          · rw [hbdR₀ f k hk, hbdR f k hk, hold]
            exact (mid_mem_component_iff hk _).2.1 ((mid_mem_component_iff hk _).1.2 hc)
          · rfl
      rw [e]
      exact if_pos hc
    have hstep := fun f i => componentRotation_flags (hS n (by omega)) hR₀ hG₀ hG₁ hH₀ f i
    refine ⟨(hS n (by omega)).1.trans hls, fun f i => ⟨fun j hj hc => ?_, fun hc => ?_⟩⟩
    · by_cases hn' : (cornerPoint T (f, i) : M) ∈ C
      · rw [← hloc f i hn', ← (hstep f i).1 hn']
        exact hG₁ f i
      · have hj' : j < n :=
          lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun e => hn' (by subst e; exact hc)
        rw [← (hG₀ f i).unique ((hflag f i).1 j hj' hc), ← (hstep f i).2 hn']
        exact hG₁ f i
    · rw [← (hG₀ f i).unique ((hflag f i).2 fun j hj => hc j (by omega)),
        ← (hstep f i).2 (hc n (by omega))]
      exact hG₁ f i

/-- **The product over the components is the rotation.** -/
theorem isRotationImage_of_components {N : ℕ} (x : ℕ → M) (S : ℕ → FramedLocalSystem K m P)
    (hS : ∀ n < N, IsComponentRotationImage T (x n) (S n) (S (n + 1)))
    (hdisj : ∀ i < N, ∀ j < N, i ≠ j → ∀ y,
      y ∈ connectedComponentIn (TopManifold.boundary 2 M) (x i) →
        y ∉ connectedComponentIn (TopManifold.boundary 2 M) (x j))
    (hcov : ∀ p : P, (p : M) ∈ TopManifold.boundary 2 M →
      ∃ i < N, (p : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) (x i)) :
    IsRotationImage T (S 0) (S N) := by
  obtain ⟨R, hR⟩ := exists_isRotationImage T (S 0)
  choose G hG using fun f i => exists_isCornerFlag T (S 0) f i triangleCentre
  choose H hH using fun f i => exists_isCornerFlag T R f i triangleCentre
  obtain ⟨hls, h⟩ := flags_of_rotation_sequence x S hS hdisj hR hG hH N le_rfl
  obtain ⟨-, hpt, hbd⟩ := (isRotationImage_iff hG hH).1 hR
  refine (isRotationImage_iff hG (G' := H) fun f i => ?_).2 ⟨hls, hpt, hbd⟩
  by_cases hp : (cornerPoint T (f, i) : M) ∈ TopManifold.boundary 2 M
  · obtain ⟨j, hj, hc⟩ := hcov _ hp
    exact (h f i).1 j hj hc
  · rw [hpt f i hp]
    exact (h f i).2 fun j _ hc => hp (connectedComponentIn_subset _ _ hc)

/-- **Rotations at two different components commute.** -/
theorem componentRotation_commute {L₁ L₂ N₁ N₂ : FramedLocalSystem K m P} {x y : M}
    (hxy : connectedComponentIn (TopManifold.boundary 2 M) x ∩
      connectedComponentIn (TopManifold.boundary 2 M) y = ∅)
    (h₁ : IsComponentRotationImage T x L L₁) (h₂ : IsComponentRotationImage T y L₁ L₂)
    (k₁ : IsComponentRotationImage T y L N₁) (k₂ : IsComponentRotationImage T x N₁ N₂) :
    L₂.IsIsomorphic N₂ := by
  obtain ⟨R, hR⟩ := exists_isRotationImage T L
  choose G hG using fun f i => exists_isCornerFlag T L f i triangleCentre
  choose H hH using fun f i => exists_isCornerFlag T R f i triangleCentre
  have hd : ∀ z, z ∈ connectedComponentIn (TopManifold.boundary 2 M) x →
      z ∉ connectedComponentIn (TopManifold.boundary 2 M) y := fun z hz hz' =>
    (Set.eq_empty_iff_forall_notMem.1 hxy z) ⟨hz, hz'⟩
  obtain ⟨hlsA, hA⟩ := flags_of_rotation_sequence (N := 2) (fun n => if n = 0 then x else y)
    (fun n => if n = 0 then L else if n = 1 then L₁ else L₂)
    (fun n hn => by interval_cases n <;> simpa)
    (fun i hi j hj hij z hz => by
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact hd z (by simpa using hz)
      · exact fun hz' => hd z (by simpa using hz') (by simpa using hz)
      · exact absurd rfl hij)
    hR hG hH 2 le_rfl
  obtain ⟨hlsB, hB⟩ := flags_of_rotation_sequence (N := 2) (fun n => if n = 0 then y else x)
    (fun n => if n = 0 then L else if n = 1 then N₁ else N₂)
    (fun n hn => by interval_cases n <;> simpa)
    (fun i hi j hj hij z hz => by
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact fun hz' => hd z (by simpa using hz') (by simpa using hz)
      · exact hd z (by simpa using hz)
      · exact absurd rfl hij)
    hR hG hH 2 le_rfl
  simp only [if_neg (show (2 : ℕ) ≠ 0 by decide), if_neg (show (2 : ℕ) ≠ 1 by decide), if_true]
    at hA hB hlsA hlsB
  refine ⟨fun _ => 1, isIsomorphism_of_faces (T := T) _ (fun f a b => ?_) fun f i => ?_⟩
  · rw [hlsA, hlsB]; simp
  · simp only [one_smul]
    by_cases hc : (cornerPoint T (f, i) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x
    · exact ⟨_, (hA f i).1 0 (by omega) (by simpa using hc),
        (hB f i).1 1 (by omega) (by simpa using hc)⟩
    by_cases hc' : (cornerPoint T (f, i) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) y
    · exact ⟨_, (hA f i).1 1 (by omega) (by simpa using hc'),
        (hB f i).1 0 (by omega) (by simpa using hc')⟩
    exact ⟨_, (hA f i).2 (fun j hj => by interval_cases j <;> simpa),
      (hB f i).2 (fun j hj => by interval_cases j <;> simpa)⟩

end FurtherTheory.RotationImage

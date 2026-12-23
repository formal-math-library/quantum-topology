/-
The part of a three-manifold near balls which contain the missing points of a puncturing.
-/
import Canon.Bridge.Proofs.KneserMilnor.DoubleCap
import Canon.Bridge.Proofs.KneserMilnor.SphereSum
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Family
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Ends

/-!
# The part of a manifold near the caps

Let the space `X` be cut along spheres and capped by the manifold `Y`.  All points which are missing
in `Y` lie in balls `D v`, one for each component of `Y`.  The part of `X` near these balls is
connected, its ends are the necks over the boundaries of the balls, and it becomes a trivial piece
when all but a tree of the spheres are removed.

* `UniversalPairing.SphereGluing.exists_isTrivialPiece_sdiff`: trivial pieces joined by spheres.
* `UniversalPairing.SphereGluing.exists_isCentral`: the balls.
* `UniversalPairing.SphereGluing.near`, `UniversalPairing.SphereGluing.neck`,
  `UniversalPairing.SphereGluing.hasEnds_near`: the part near the balls and its ends.
* `UniversalPairing.SphereGluing.exists_isTrivialPiece_near`: the spheres to be removed.
-/

open Set Metric Filter Function Topology KneserMilnor TopManifold

noncomputable section

namespace UniversalPairing.SphereGluing

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

section Merge

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
private theorem exists_subset_of_subset_sUnion {𝒬 : Set (Set X)} (ho : ∀ Q ∈ 𝒬, IsOpen Q)
    (hd : 𝒬.PairwiseDisjoint id) {C : Set X} (hC : IsConnected C) (hsub : C ⊆ ⋃₀ 𝒬) :
    ∃ Q ∈ 𝒬, C ⊆ Q := by
  obtain ⟨x, hx⟩ := hC.nonempty
  obtain ⟨Q, hQ, hxQ⟩ := hsub hx
  refine ⟨Q, hQ, hC.isPreconnected.subset_left_of_subset_union (ho Q hQ)
    (isOpen_sUnion fun P hP => ho P hP.1) (v := ⋃₀ (𝒬 \ {Q})) (disjoint_sUnion_right.2
      fun P hP => hd hQ hP.1 (Ne.symm hP.2)) (fun y hy => ?_) ⟨x, hx, hxQ⟩⟩
  obtain ⟨P, hP, hyP⟩ := hsub hy
  rcases eq_or_ne P Q with rfl | hne
  · exact .inl hyP
  · exact .inr ⟨P, ⟨hP, hne⟩, hyP⟩

private theorem isConnected_half (T : Set ℝ) (hT : IsConnected T) :
    IsConnected ((univ : Set S2) ×ˢ T) := by
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  obtain ⟨u⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact (show IsConnected (univ : Set S2) from ⟨⟨u, trivial⟩, isPreconnected_univ⟩).prod hT

/-- A connected set made of trivial pieces and spheres between them becomes a trivial piece when
suitable spheres are removed. -/
theorem exists_isTrivialPiece_sdiff (n : ℕ) : ∀ {F 𝒬 : Set (Set X)}, IsSphereFamily F →
    𝒬.ncard = n + 1 → (∀ Q ∈ 𝒬, IsOpen Q ∧ Q.Nonempty ∧ IsTrivialPiece Q) →
    𝒬.PairwiseDisjoint id → Disjoint (⋃₀ 𝒬) (⋃₀ F) → IsOpen (⋃₀ 𝒬 ∪ ⋃₀ F) →
    IsPreconnected (⋃₀ 𝒬 ∪ ⋃₀ F) →
    ∃ L ⊆ F, IsTrivialPiece ((⋃₀ 𝒬 ∪ ⋃₀ F) \ ⋃₀ L) ∧ L.ncard + n = F.ncard := by
  induction n with
  | zero =>
    intro F 𝒬 _ hcard hQ _ hQF _ _
    obtain ⟨Q, rfl⟩ := ncard_eq_one.1 hcard
    refine ⟨F, Subset.rfl, ?_, rfl⟩
    rw [sUnion_singleton] at hQF ⊢
    rw [union_sdiff_right, hQF.sdiff_eq_left]
    exact (hQ Q rfl).2.2
  | succ n ih =>
    intro F 𝒬 hF hcard hQ hQd hQF hRo hRc
    have hfin : 𝒬.Finite := finite_of_ncard_ne_zero (by omega)
    have : Nonempty X := by
      obtain ⟨Q, hQ'⟩ := nonempty_of_ncard_ne_zero (show 𝒬.ncard ≠ 0 by omega)
      exact (hQ Q hQ').2.1.to_subtype.map Subtype.val
    set R := ⋃₀ 𝒬 ∪ ⋃₀ F with hR
    have hne : ∀ {S T : Set X}, S ∈ F → T ∈ F → S ≠ T → Disjoint S T := fun hS hT h =>
      hF.pairwiseDisjoint hS hT h
    -- collars whose halves lie in pieces
    have hcol : ∀ S ∈ F, ∃ c : S2 × ℝ → X, IsOpenEmbedding c ∧ (range fun u => c (u, 0)) = S ∧
        ∃ P ∈ 𝒬, ∃ Q ∈ 𝒬, (∀ u t, 0 < t → c (u, t) ∈ P) ∧ ∀ u t, t < 0 → c (u, t) ∈ Q := by
      intro S hS
      have hcl : IsClosed (⋃₀ (F \ {S})) := by
        rw [sUnion_eq_biUnion]
        exact hF.finite.sdiff.isClosed_biUnion fun T hT =>
          (hF.isBicollared T hT.1).isCompact.isClosed
      obtain ⟨c, hc, hcS, hcR⟩ := (hF.isBicollared S hS).exists_collar_subset (hRo.sdiff hcl)
        (subset_sdiff.2 ⟨(subset_sUnion_of_mem hS).trans subset_union_right,
          disjoint_sUnion_right.2 fun T hT => hne hS hT.1 (Ne.symm hT.2)⟩)
      have hmem : ∀ u t, t ≠ 0 → c (u, t) ∈ ⋃₀ 𝒬 := fun u t ht => by
        refine (hcR ⟨(u, t), rfl⟩).1.resolve_right fun ⟨T, hT, h⟩ => ?_
        rcases eq_or_ne T S with rfl | hTS
        · obtain ⟨v, hv⟩ := hcS.superset h
          exact ht (congrArg Prod.snd (hc.injective hv)).symm
        · exact (hcR ⟨(u, t), rfl⟩).2 ⟨T, ⟨hT, hTS⟩, h⟩
      have hside : ∀ J : Set ℝ, IsConnected J → (∀ t ∈ J, t ≠ 0) →
          ∃ P ∈ 𝒬, ∀ u, ∀ t ∈ J, c (u, t) ∈ P := fun J hJ h0 => by
        obtain ⟨P, hP, hsub⟩ := exists_subset_of_subset_sUnion (fun Q hQ' => (hQ Q hQ').1) hQd
          ((isConnected_half J hJ).image c hc.continuous.continuousOn)
          (by rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩; exact hmem u t (h0 t ht))
        exact ⟨P, hP, fun u t ht => hsub ⟨(u, t), ⟨trivial, ht⟩, rfl⟩⟩
      obtain ⟨P, hP, hcP⟩ := hside (Ioi 0) isConnected_Ioi fun t ht => ne_of_gt ht
      obtain ⟨Q, hQ, hcQ⟩ := hside (Iio 0) isConnected_Iio fun t ht => ne_of_lt ht
      exact ⟨c, hc, hcS, P, hP, Q, hQ, hcP, hcQ⟩
    choose! c hc hcS p hp q hq hcp hcq using hcol
    have hrange : ∀ S ∈ F, range (c S) ⊆ p S ∪ q S ∪ S := by
      rintro S hS _ ⟨⟨u, t⟩, rfl⟩
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact .inl (.inr (hcq S hS u t h))
      · exact .inr ((hcS S hS).subset ⟨u, rfl⟩)
      · exact .inl (.inl (hcp S hS u t h))
    have hSc : ∀ S ∈ F, S ⊆ range (c S) := fun S hS x hx => by
      obtain ⟨u, hu⟩ := (hcS S hS).superset hx
      exact ⟨(u, 0), hu⟩
    have hoff : ∀ S ∈ F, ∀ Q ∈ 𝒬, Disjoint Q S := fun S hS Q hQ' =>
      hQF.mono (subset_sUnion_of_mem hQ') (subset_sUnion_of_mem hS)
    obtain ⟨S, hS, hpq⟩ : ∃ S ∈ F, p S ≠ q S := by
      by_contra! hall
      obtain ⟨Q₁, hQ₁, Q₂, hQ₂, h12⟩ := (one_lt_ncard hfin).1 (by omega)
      let A := Q₁ ∪ ⋃ S ∈ {S ∈ F | p S = Q₁}, range (c S)
      let B := ⋃₀ (𝒬 \ {Q₁}) ∪ ⋃ S ∈ {S ∈ F | p S ≠ Q₁}, range (c S)
      obtain ⟨x, -, hxA, hxB⟩ := hRc A B
        ((hQ Q₁ hQ₁).1.union (isOpen_biUnion fun S hS => (hc S hS.1).isOpen_range))
        ((isOpen_sUnion fun Q hQ' => (hQ Q hQ'.1).1).union
          (isOpen_biUnion fun S hS => (hc S hS.1).isOpen_range))
        (by
          rintro x (⟨Q, hQ', hx⟩ | ⟨S, hS, hx⟩)
          · rcases eq_or_ne Q Q₁ with rfl | h
            · exact .inl (.inl hx)
            · exact .inr (.inl ⟨Q, ⟨hQ', h⟩, hx⟩)
          · by_cases h : p S = Q₁
            · exact .inl (.inr (mem_biUnion (x := S) ⟨hS, h⟩ (hSc S hS hx)))
            · exact .inr (.inr (mem_biUnion (x := S) ⟨hS, h⟩ (hSc S hS hx))))
        ((hQ Q₁ hQ₁).2.1.mono fun x hx => ⟨.inl ⟨Q₁, hQ₁, hx⟩, .inl hx⟩)
        ((hQ Q₂ hQ₂).2.1.mono fun x hx => ⟨.inl ⟨Q₂, hQ₂, hx⟩, .inl ⟨Q₂, ⟨hQ₂, h12.symm⟩, hx⟩⟩)
      have hA : x ∈ Q₁ ∨ ∃ S ∈ F, p S = Q₁ ∧ x ∈ S := by
        rcases hxA with h | h
        · exact .inl h
        · obtain ⟨S, ⟨hS, hpS⟩, hx⟩ := mem_iUnion₂.1 h
          rcases hrange S hS hx with (h | h) | h
          · exact .inl (hpS ▸ h)
          · exact .inl (hpS ▸ hall S hS ▸ h)
          · exact .inr ⟨S, hS, hpS, h⟩
      have hB : (∃ Q ∈ 𝒬, Q ≠ Q₁ ∧ x ∈ Q) ∨ ∃ S ∈ F, p S ≠ Q₁ ∧ x ∈ S := by
        rcases hxB with ⟨Q, hQ', hx⟩ | h
        · exact .inl ⟨Q, hQ'.1, hQ'.2, hx⟩
        · obtain ⟨S, ⟨hS, hpS⟩, hx⟩ := mem_iUnion₂.1 h
          rcases hrange S hS hx with (h | h) | h
          · exact .inl ⟨p S, hp S hS, hpS, h⟩
          · exact .inl ⟨p S, hp S hS, hpS, hall S hS ▸ h⟩
          · exact .inr ⟨S, hS, hpS, h⟩
      rcases hA with hA | ⟨S, hS, hpS, hxS⟩ <;>
        rcases hB with ⟨Q, hQ', hne', hxQ⟩ | ⟨T, hT, hpT, hxT⟩
      · exact disjoint_left.1 (hQd hQ' hQ₁ hne') hxQ hA
      · exact disjoint_left.1 (hoff T hT Q₁ hQ₁) hA hxT
      · exact disjoint_left.1 (hoff S hS Q hQ') hxQ hxS
      · exact disjoint_left.1 (hne hS hT fun h => hpT (h ▸ hpS)) hxS hxT
    -- join the two pieces across the sphere
    obtain ⟨e, he⟩ := (hQ _ (hp S hS)).2.2
    obtain ⟨e', he', -⟩ := exists_merge (Y := S3) .of_chartedSpace_euclideanSpace (hQ _ (hp S hS)).1
      (hQ _ (hq S hS)).1 (hQd (hp S hS) (hq S hS) hpq) he (hQ _ (hq S hS)).2.2 (hc S hS)
      (hcp S hS) (hcq S hS) (by rw [hcS S hS]; exact hoff S hS _ (hp S hS))
      (by rw [hcS S hS]; exact hoff S hS _ (hq S hS))
    set W := p S ∪ q S ∪ range (c S) with hW
    have hWeq : W = p S ∪ q S ∪ S := subset_antisymm
      (union_subset subset_union_left (hrange S hS)) (union_subset_union_right _ (hSc S hS))
    set 𝒬' := insert W (𝒬 \ {p S, q S}) with h𝒬'
    have hWd : ∀ Q ∈ 𝒬 \ {p S, q S}, Disjoint W Q := fun Q hQ' => by
      rw [hWeq]
      refine ((hQd (hp S hS) hQ'.1 fun h => hQ'.2 (.inl h.symm)).union_left
        (hQd (hq S hS) hQ'.1 fun h => hQ'.2 (.inr h.symm))).union_left (hoff S hS Q hQ'.1).symm
    have hWn : W.Nonempty := (hQ _ (hp S hS)).2.1.mono fun x hx => .inl (.inl hx)
    have hcard' : 𝒬'.ncard = n + 1 := by
      rw [h𝒬', ncard_insert_of_notMem (fun h => hWn.ne_empty (disjoint_self.1 (hWd W h)))
        hfin.sdiff, ncard_sdiff (by rintro _ (rfl | rfl); exacts [hp S hS, hq S hS]) (toFinite _),
        ncard_pair hpq, hcard]
      omega
    have hU : ⋃₀ 𝒬' ∪ ⋃₀ (F \ {S}) = R := by
      rw [h𝒬', sUnion_insert, hWeq]
      ext x
      constructor
      · rintro ((((h | h) | h) | ⟨Q, hQ', h⟩) | ⟨T, hT, h⟩)
        exacts [.inl ⟨_, hp S hS, h⟩, .inl ⟨_, hq S hS, h⟩, .inr ⟨S, hS, h⟩, .inl ⟨Q, hQ'.1, h⟩,
          .inr ⟨T, hT.1, h⟩]
      · rintro (⟨Q, hQ', h⟩ | ⟨T, hT, h⟩)
        · by_cases hQp : Q = p S
          · exact .inl (.inl (.inl (.inl (hQp ▸ h))))
          by_cases hQq : Q = q S
          · exact .inl (.inl (.inl (.inr (hQq ▸ h))))
          exact .inl (.inr ⟨Q, ⟨hQ', by rintro (h | h); exacts [hQp h, hQq h]⟩, h⟩)
        · rcases eq_or_ne T S with rfl | hTS
          · exact .inl (.inl (.inr h))
          · exact .inr ⟨T, ⟨hT, hTS⟩, h⟩
    obtain ⟨L, hL, hLt, hLn⟩ := ih (F := F \ {S}) (𝒬 := 𝒬')
      ⟨hF.finite.sdiff, hF.pairwiseDisjoint.subset sdiff_subset, fun T hT => hF.isBicollared T hT.1⟩
      hcard' (forall_mem_insert.2 ⟨⟨((hQ _ (hp S hS)).1.union (hQ _ (hq S hS)).1).union
        (hc S hS).isOpen_range, hWn, e', he'⟩, fun Q hQ' => hQ Q hQ'.1⟩)
      ((hQd.subset sdiff_subset).insert fun Q hQ' _ => hWd Q hQ') (by
        rw [h𝒬', sUnion_insert, hWeq]
        have h1 : Disjoint S (⋃₀ (F \ {S})) := disjoint_sUnion_right.2 fun T hT =>
          hne hS hT.1 (Ne.symm hT.2)
        have h2 : ∀ Q ∈ 𝒬, Disjoint Q (⋃₀ (F \ {S})) := fun Q hQ' =>
          disjoint_sUnion_right.2 fun T hT => hoff T hT.1 Q hQ'
        exact (((h2 _ (hp S hS)).union_left (h2 _ (hq S hS))).union_left h1).union_left
          (disjoint_sUnion_left.2 fun Q hQ' => h2 Q hQ'.1))
      (hU ▸ hRo) (hU ▸ hRc)
    refine ⟨L, hL.trans sdiff_subset, hU ▸ hLt, ?_⟩
    rw [← ncard_sdiff_singleton_add_one hS hF.finite, ← hLn]
    ring

end Merge

section Coordinates

variable {X : Type*} [TopologicalSpace X]

/-- The spheres of a family have disjoint collars in every open set that contains them. -/
theorem exists_disjoint_collars [T2Space X] {F : Set (Set X)} (hF : IsSphereFamily F) {U : Set X}
    (hU : IsOpen U) (hFU : ⋃₀ F ⊆ U) :
    ∃ d : F → S2 × ℝ → X, (∀ S, IsOpenEmbedding (d S)) ∧
      (∀ S : F, (range fun u => d S (u, 0)) = S) ∧ (∀ S, range (d S) ⊆ U) ∧
      Pairwise fun S T => Disjoint (range (d S)) (range (d T)) := by
  obtain ⟨W, hW, hWd⟩ := Set.PairwiseDisjoint.exists_mem_filter (l := fun S : Set X => 𝓝ˢ S)
    (fun S hS T hT hne => separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact
      (hF.isBicollared S hS).isCompact (hF.isBicollared T hT).isCompact
      (hF.pairwiseDisjoint hS hT hne))) hF.finite
  have key : ∀ S : F, ∃ c : S2 × ℝ → X, IsOpenEmbedding c ∧ (range fun u => c (u, 0)) = S ∧
      range c ⊆ U ∩ interior (W S) := fun S =>
    (hF.isBicollared S S.2).exists_collar_subset (hU.inter isOpen_interior)
      (subset_inter ((subset_sUnion_of_mem S.2).trans hFU)
        (subset_interior_iff_mem_nhdsSet.2 (hW S)))
  choose d hd hdS hdU using key
  exact ⟨d, hd, hdS, fun S => (hdU S).trans inter_subset_left, fun S T hne =>
    (hWd S.2 T.2 fun h => hne (Subtype.ext h)).mono
      ((hdU S).trans (inter_subset_right.trans interior_subset))
      ((hdU T).trans (inter_subset_right.trans interior_subset))⟩

/-- Finitely many points of a connected open set lie in a ball with coordinates in the set. -/
theorem exists_chart_of_finite (hX : IsTopologicalManifold 3 X) {U : Set X} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hn : U.Nonempty)
    (hchart : ∀ x ∈ U, ∃ e : E3 → X, IsOpenEmbedding e ∧ x ∈ range e) {K : Set X} (hK : K.Finite)
    (hKU : K ⊆ U) :
    ∃ D : E3 → X, IsOpenEmbedding D ∧ range D ⊆ U ∧ K ⊆ D '' closedBall 0 (1 / 2) := by
  have := hX.t2Space
  induction K, hK using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hn
    obtain ⟨D, hD, hDU, -⟩ := exists_isOpenEmbedding_centred hU hchart hx
    exact ⟨D, hD, hDU, empty_subset _⟩
  | @insert p K hpK hK ih =>
    obtain ⟨D, hD, hDU, hKD⟩ := ih ((subset_insert p K).trans hKU)
    obtain ⟨_, ⟨z, hz, rfl⟩, hzK⟩ := (dense_compl_finite hX hK).inter_open_nonempty _
      (hD.isOpenMap _ (isOpen_ball (x := (0 : E3)) (ε := 1 / 2)))
      ⟨D 0, mem_image_of_mem D (mem_ball_self (by norm_num))⟩
    obtain ⟨g, hg, hgz⟩ := exists_isMove_apply_eq (hU.sdiff hK.isClosed)
      (isPreconnected_diff_finite hX hU hUc hK) (fun x hx => hchart x hx.1)
      ⟨hDU (mem_range_self z), hzK⟩ ⟨hKU (mem_insert p K), hpK⟩
    refine ⟨g ∘ D, g.isOpenEmbedding.comp hD, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact (hg.mono sdiff_subset).apply_mem (hDU (mem_range_self w))
    · rintro x (rfl | hx)
      · exact ⟨z, ball_subset_closedBall hz, hgz⟩
      · obtain ⟨w, hw, rfl⟩ := hKD hx
        exact ⟨w, hw, hg.apply_of_notMem fun h => h.2 hx⟩

/-- The map `D` chooses a ball with coordinates in every component of the space, and the set `Z` is
well inside these balls. -/
structure IsCentral {Y : Type*} [TopologicalSpace Y] (D : ConnectedComponents Y → E3 → Y)
    (Z : Set Y) : Prop where
  /-- The balls have coordinates. -/
  isOpenEmbedding : ∀ v, IsOpenEmbedding (D v)
  /-- There is one in every component. -/
  coe_apply : ∀ v z, (D v z : ConnectedComponents Y) = v
  /-- The set is well inside. -/
  subset : Z ⊆ ⋃ v, D v '' closedBall 0 (1 / 2)

theorem IsCentral.mono {Y : Type*} [TopologicalSpace Y] {D : ConnectedComponents Y → E3 → Y}
    {Z Z' : Set Y} (h : IsCentral D Z) (hZ : Z' ⊆ Z) : IsCentral D Z' :=
  ⟨h.isOpenEmbedding, h.coe_apply, hZ.trans h.subset⟩

/-- In the components of a three-manifold there are balls with coordinates, such that finitely many
given points of the interior are well inside. -/
theorem exists_isCentral {Y : Type u} [TopologicalSpace Y] (hY : IsTopologicalManifold 3 Y)
    {K : Set Y} (hK : K.Finite) (hKi : K ⊆ manifoldInterior 3 Y) :
    ∃ D : ConnectedComponents Y → E3 → Y, IsCentral D K := by
  have := hY.locallyPathConnectedSpace
  have key : ∀ v : ConnectedComponents Y, ∃ D : E3 → Y, IsOpenEmbedding D ∧
      (∀ z, (D z : ConnectedComponents Y) = v) ∧
      ∀ x ∈ K, (x : ConnectedComponents Y) = v → x ∈ D '' closedBall 0 (1 / 2) := by
    intro v
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe v
    obtain ⟨W, hW, -, -, -, hWn⟩ := exists_isOpen_isPreconnected_inter_interior hY
      (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y)))
    obtain ⟨D, hD, hDU, hKD⟩ := exists_chart_of_finite hY
      (isOpen_connectedComponent.inter (isOpen_manifoldInterior hY))
      (isPreconnected_inter_manifoldInterior hY isOpen_connectedComponent
        isPreconnected_connectedComponent) (hWn.mono (inter_subset_inter_left _ hW))
      (fun x hx => exists_isOpenEmbedding_of_mem_manifoldInterior hY hx.2)
      (hK.inter_of_left (connectedComponent y)) fun x hx => ⟨hx.2, hKi hx.1⟩
    exact ⟨D, hD, fun z => ConnectedComponents.coe_eq_coe'.2 (hDU (mem_range_self z)).1,
      fun x hx hxy => hKD ⟨hx, ConnectedComponents.coe_eq_coe'.1 hxy⟩⟩
  choose D hD hDv hDK using key
  exact ⟨D, hD, hDv, fun x hx => mem_iUnion.2 ⟨_, hDK _ x hx rfl⟩⟩

/-- A thin collar of the unit sphere, whose positive half lies inside. -/
structure IsShell (r : S2 × ℝ → E3) : Prop where
  /-- The collar is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding r
  /-- It is thin. -/
  lt_norm : ∀ q, 3 / 4 < ‖r q‖
  /-- Its positive half lies inside. -/
  norm_lt_one_iff : ∀ u t, ‖r (u, t)‖ < 1 ↔ 0 < t
  /-- Its middle is the unit sphere. -/
  apply_zero : ∀ u, r (u, 0) = u

/-- The unit sphere of space has a thin collar. -/
theorem exists_isShell : ∃ r : S2 × ℝ → E3, IsShell r := by
  have hγ : IsOpenEmbedding fun t : ℝ => -8⁻¹ * Real.arctan t :=
    (Homeomorph.mulLeft₀ (-8⁻¹ : ℝ) (by norm_num)).isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  refine ⟨fun q => Real.exp (-8⁻¹ * Real.arctan q.2) • (q.1 : E3),
    Schoenflies.isOpenEmbedding_exp_smul.comp (IsOpenEmbedding.id.prodMap hγ), fun q => ?_,
    fun u t => ?_, fun u => by simp⟩
  · rw [norm_exp_smul]
    have h1 := Real.add_one_le_exp (-8⁻¹ * Real.arctan q.2)
    have h2 := Real.arctan_lt_pi_div_two q.2
    have h3 := Real.pi_le_four
    linarith
  · rw [norm_exp_smul, Real.exp_lt_one_iff, ← Real.arctan_pos]
    constructor <;> intro h <;> linarith

end Coordinates

section Necks

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {D : ConnectedComponents Y → E3 → Y} {Z : Set Y} {η : OpenPartialHomeomorph X Y}
  {r : S2 × ℝ → E3}

theorem IsCentral.apply_mem_iff (h : IsCentral D Z) {v : ConnectedComponents Y} {z : E3}
    {A : Set E3} : D v z ∈ ⋃ w, D w '' A ↔ z ∈ A := by
  refine ⟨fun hz => ?_, fun hz => mem_iUnion.2 ⟨v, mem_image_of_mem _ hz⟩⟩
  obtain ⟨w, z', hz', hw⟩ := mem_iUnion.1 hz
  obtain rfl : w = v := by rw [← h.coe_apply w z', hw, h.coe_apply]
  rwa [← (h.isOpenEmbedding w).injective hw]

/-- The space less what lies over the outside of the balls of radius `ρ`. -/
def near (η : OpenPartialHomeomorph X Y) (D : ConnectedComponents Y → E3 → Y) (ρ : ℝ) : Set X :=
  {x | x ∈ η.source → η x ∈ ⋃ v, D v '' ball 0 ρ}

/-- The outside of the balls, with half of the collars. -/
def far (D : ConnectedComponents Y → E3 → Y) (r : S2 × ℝ → E3) : Set Y :=
  (⋃ v, D v '' (closedBall 0 1 \ r '' univ ×ˢ Ioo (-1) 1))ᶜ

/-- The collar over the unit sphere of a ball. -/
def neck (η : OpenPartialHomeomorph X Y) (D : ConnectedComponents Y → E3 → Y) (r : S2 × ℝ → E3)
    (v : ConnectedComponents Y) (q : S2 × ℝ) : X := η.symm (D v (r q))

theorem near_mono {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') : near η D ρ ⊆ near η D ρ' := fun _ hx hxs =>
  iUnion_mono (fun _ => image_mono (ball_subset_ball hρ)) (hx hxs)

theorem mem_target (h : IsCentral D η.targetᶜ) (hr : IsShell r) (v : ConnectedComponents Y)
    (q : S2 × ℝ) : D v (r q) ∈ η.target := by
  by_contra hn
  have := mem_closedBall_zero_iff.1 (h.apply_mem_iff.1 (h.subset hn))
  linarith [hr.lt_norm q]

theorem neck_mem_source (h : IsCentral D η.targetᶜ) (hr : IsShell r) (v : ConnectedComponents Y)
    (q : S2 × ℝ) : neck η D r v q ∈ η.source := η.map_target (mem_target h hr v q)

theorem apply_neck (h : IsCentral D η.targetᶜ) (hr : IsShell r) (v : ConnectedComponents Y)
    (q : S2 × ℝ) : η (neck η D r v q) = D v (r q) := η.right_inv (mem_target h hr v q)

theorem isOpenEmbedding_neck (h : IsCentral D η.targetᶜ) (hr : IsShell r)
    (v : ConnectedComponents Y) : IsOpenEmbedding (neck η D r v) := by
  obtain ⟨u₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let A := ((h.isOpenEmbedding v).comp hr.isOpenEmbedding).toOpenPartialHomeomorph (D v ∘ r)
  refine (A.trans η.symm).isOpenEmbedding ?_
  rw [OpenPartialHomeomorph.trans_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    univ_inter, eq_univ_iff_forall]
  exact mem_target h hr v

theorem isOpen_near [T2Space X] [CompactSpace Y] (h : IsCentral D η.targetᶜ) {ρ : ℝ}
    (hρ : 1 / 2 < ρ) : IsOpen (near η D ρ) := by
  have hC : (⋃ v, D v '' ball 0 ρ)ᶜ ⊆ η.target := fun y hy => by
    by_contra hn
    exact hy (iUnion_mono (fun v => image_mono (closedBall_subset_ball hρ)) (h.subset hn))
  have hcl : IsClosed (η.symm '' (⋃ v, D v '' ball 0 ρ)ᶜ) :=
    ((isOpen_iUnion fun v => (h.isOpenEmbedding v).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
      |>.image_of_continuousOn (η.continuousOn_symm.mono hC)).isClosed
  convert hcl.isOpen_compl using 1
  rw [η.symm.image_eq_target_inter_inv_preimage hC]
  ext x
  simp [near]

theorem isOpen_far [LocallyConnectedSpace Y] [CompactSpace Y] [T2Space Y] (h : IsCentral D Z)
    (hr : IsShell r) : IsOpen (far D r) :=
  (isClosed_iUnion_of_finite fun v => (((isCompact_closedBall 0 1).diff
    (hr.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))).image
      (h.isOpenEmbedding v).continuous).isClosed).isOpen_compl

/-- A point over the outside of the balls which is near lies in a neck. -/
theorem exists_neck_eq (h : IsCentral D Z) (hr : IsShell r) {x : X} (hx : x ∈ η.source)
    (hxf : η x ∈ far D r) (hxn : x ∈ near η D 1) :
    ∃ v u, ∃ t ∈ Ioo (0 : ℝ) 1, neck η D r v (u, t) = x := by
  obtain ⟨v, z, hz, hzx⟩ := mem_iUnion.1 (hxn hx)
  have h1 : z ∈ r '' univ ×ˢ Ioo (-1) 1 := by
    by_contra hn
    exact hxf (hzx ▸ h.apply_mem_iff.2 ⟨ball_subset_closedBall hz, hn⟩)
  obtain ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ := h1
  exact ⟨v, u, t, ⟨(hr.norm_lt_one_iff u t).1 (mem_ball_zero_iff.1 hz), ht.2⟩, by
    rw [neck, hzx, η.left_inv hx]⟩

theorem neck_mem_far (h : IsCentral D η.targetᶜ) (hr : IsShell r) (v : ConnectedComponents Y)
    (u : S2) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : η (neck η D r v (u, t)) ∈ far D r := by
  rw [apply_neck h hr, far, mem_compl_iff, h.apply_mem_iff]
  exact fun hn => hn.2 ⟨(u, t), ⟨trivial, ht⟩, rfl⟩

theorem neck_notMem_near (h : IsCentral D η.targetᶜ) (hr : IsShell r) (v : ConnectedComponents Y)
    (q : S2 × ℝ) : neck η D r v q ∉ near η D (3 / 4) := fun hn => by
  have := hn (neck_mem_source h hr v q)
  rw [apply_neck h hr, h.apply_mem_iff, mem_ball_zero_iff] at this
  exact (hr.lt_norm q).not_gt this

theorem mem_near_of_notMem_far (hr : IsShell r) {x : X} (hx : x ∈ η.source → η x ∉ far D r) :
    x ∈ near η D 1 := fun hxs => by
  obtain ⟨v, z, hz, hzx⟩ := mem_iUnion.1 (not_not.1 (hx hxs))
  refine mem_iUnion.2 ⟨v, z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne
    fun h1 => hz.2 ?_), hzx⟩
  exact ⟨(⟨z, mem_sphere_zero_iff_norm.2 h1⟩, 0), ⟨trivial, by norm_num⟩, hr.apply_zero _⟩

/-- The space near the balls ends in the necks. -/
theorem hasEnds_near [T2Space X] [CompactSpace X] [LocallyConnectedSpace Y] [CompactSpace Y]
    [T2Space Y] (h : IsCentral D η.targetᶜ) (hr : IsShell r) :
    HasEnds (near η D 1) (neck η D r) where
  isOpen := isOpen_near h (by norm_num)
  isOpenEmbedding := isOpenEmbedding_neck h hr
  mem v u t ht _ := by
    rw [apply_neck h hr, h.apply_mem_iff, mem_ball_zero_iff]
    exact (hr.norm_lt_one_iff u t).2 ht
  notMem v u hn := by
    have := hn (neck_mem_source h hr v (u, 0))
    rw [apply_neck h hr, h.apply_mem_iff, mem_ball_zero_iff, hr.norm_lt_one_iff] at this
    exact lt_irrefl _ this
  disjoint v w hne := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ ⟨q', -, hq⟩
    have := congrArg η hq
    rw [apply_neck h hr, apply_neck h hr] at this
    exact hne (by rw [← h.coe_apply v (r q), ← this, h.coe_apply])
  isCompact := by
    refine IsClosed.isCompact ?_
    convert (η.isOpen_inter_preimage (isOpen_far h hr)).isClosed_compl using 1
    ext x
    constructor
    · rintro ⟨hx, hxn⟩ ⟨hxs, hxf⟩
      obtain ⟨v, u, t, ht, rfl⟩ := exists_neck_eq h hr hxs hxf hx
      exact hxn (mem_iUnion.2 ⟨v, (u, t), ⟨trivial, ht⟩, rfl⟩)
    · intro hx
      refine ⟨mem_near_of_notMem_far hr fun hxs hxf => hx ⟨hxs, hxf⟩, fun hxn => ?_⟩
      obtain ⟨v, ⟨u, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hxn
      exact hx ⟨neck_mem_source h hr v _, neck_mem_far h hr v u ⟨neg_one_lt_zero.trans ht.1, ht.2⟩⟩

end Necks

section Core

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The part of the space over a ball with coordinates is a trivial piece, if the space is
the second one less finitely many points. -/
theorem isTrivialPiece_inter_preimage {η : OpenPartialHomeomorph X Y} (hη : η.targetᶜ.Finite)
    {i : E3 → Y} (hi : IsOpenEmbedding i) :
    IsTrivialPiece (η.source ∩ η ⁻¹' (i '' ball 0 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨w⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let I := hi.toOpenPartialHomeomorph i
  let Ψ := (I.symm.trans OpenPartialHomeomorph.univUnitBall.symm).trans (stereographic' 3 w).symm
  have hΨs : Ψ.source = i '' ball 0 1 := by
    ext y
    simp only [Ψ, I, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, stereographic'_target, preimage_univ,
      inter_univ, OpenPartialHomeomorph.univUnitBall_target, mem_inter_iff, mem_range,
      mem_preimage]
    constructor
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, by rwa [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, rfl⟩, by rwa [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]⟩
  have hΨt : Ψ.target = {w}ᶜ := by
    ext y
    simp [Ψ, I, OpenPartialHomeomorph.univUnitBall]
  have hs : (η.trans Ψ).source = η.source ∩ η ⁻¹' (i '' ball 0 1) := by
    rw [OpenPartialHomeomorph.trans_source, hΨs]
  refine ⟨η.trans Ψ, hs ▸ (η.trans Ψ).isOpenEmbedding_restrict, ?_⟩
  rw [← hs, (η.trans Ψ).image_source_eq_target, OpenPartialHomeomorph.trans_target, hΨt]
  refine ((hη.image Ψ).insert w).subset fun y hy => ?_
  by_contra h
  rw [mem_insert_iff, not_or] at h
  refine hy ⟨h.1, ?_⟩
  by_contra hn
  exact h.2 ⟨_, hn, Ψ.right_inv (hΨt ▸ h.1)⟩

variable {η : OpenPartialHomeomorph X Y} {D : ConnectedComponents Y → E3 → Y}

/-- The part of the space over the ball in a component. -/
def ballPart (η : OpenPartialHomeomorph X Y) (D : ConnectedComponents Y → E3 → Y)
    (v : ConnectedComponents Y) : Set X := η.source ∩ η ⁻¹' (D v '' ball 0 1)

theorem isOpen_ballPart (h : IsCentral D η.targetᶜ) (v : ConnectedComponents Y) :
    IsOpen (ballPart η D v) :=
  η.isOpen_inter_preimage ((h.isOpenEmbedding v).isOpenMap _ isOpen_ball)

theorem image_ballPart (v : ConnectedComponents Y) :
    η.symm '' (D v '' ball 0 1 \ η.targetᶜ) = ballPart η D v := by
  rw [η.symm.image_eq_target_inter_inv_preimage fun y hy => not_not.1 hy.2]
  ext x
  refine and_congr_right fun hx => ?_
  exact and_iff_left (not_not.2 (η.map_source hx))

theorem isConnected_ballPart (hY : IsTopologicalManifold 3 Y) (h : IsCentral D η.targetᶜ)
    (hη : η.targetᶜ.Finite) (v : ConnectedComponents Y) : IsConnected (ballPart η D v) := by
  have ho := (h.isOpenEmbedding v).isOpenMap _ (isOpen_ball (x := (0 : E3)) (ε := 1))
  rw [← image_ballPart]
  refine ⟨.image _ ?_, (isPreconnected_diff_finite hY ho ((convex_ball _ _).isPreconnected.image _
    (h.isOpenEmbedding v).continuous.continuousOn) hη).image _
      (η.continuousOn_symm.mono fun y hy => not_not.1 hy.2)⟩
  exact (dense_compl_finite hY hη).inter_open_nonempty _ ho
    ⟨D v 0, mem_image_of_mem _ (mem_ball_self one_pos)⟩

theorem near_eq : near η D 1 = (⋃ v, ballPart η D v) ∪ η.sourceᶜ := by
  ext x
  by_cases hx : x ∈ η.source <;> simp [near, ballPart, hx]

theorem isPreconnected_near [PreconnectedSpace X] [T2Space X] [CompactSpace Y]
    (hY : IsTopologicalManifold 3 Y) (h : IsCentral D η.targetᶜ) (hη : η.targetᶜ.Finite) :
    IsPreconnected (near η D 1) := by
  have := hY.locallyPathConnectedSpace
  have hR : IsOpen (near η D 1) := isOpen_near h (by norm_num)
  have hQR : ∀ v, ballPart η D v ⊆ near η D 1 := fun v =>
    near_eq (η := η) (D := D) ▸ (subset_iUnion _ v).trans subset_union_left
  let P : ConnectedComponents Y → Set X := fun v =>
    η.source ∩ η ⁻¹' ((↑) ⁻¹' {v} : Set Y)
  have hP : ∀ v, IsOpen (P v) := fun v => η.isOpen_inter_preimage
    ((isOpen_discrete {v}).preimage ConnectedComponents.continuous_coe)
  have hPR : ∀ v, near η D 1 ∩ P v ⊆ ballPart η D v := by
    rintro v x ⟨hx, hxs, hxv⟩
    obtain ⟨w, z, hz, hzx⟩ := mem_iUnion.1 (hx hxs)
    obtain rfl : w = v := by rw [← h.coe_apply w z, hzx]; exact hxv
    exact ⟨hxs, z, hz, hzx⟩
  intro a b ha hb hab hna hnb
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  have hside : ∀ v, ballPart η D v ⊆ a ∨ ballPart η D v ⊆ b := fun v => by
    by_contra! hv
    obtain ⟨x, hx, hxa⟩ := not_subset.1 hv.1
    obtain ⟨y, hy, hyb⟩ := not_subset.1 hv.2
    obtain ⟨z, hz, hz'⟩ := (isConnected_ballPart hY h hη v).isPreconnected a b ha hb
      ((hQR v).trans hab) ⟨y, hy, (hab (hQR v hy)).resolve_right hyb⟩
      ⟨x, hx, (hab (hQR v hx)).resolve_left hxa⟩
    exact hn.subset ⟨hQR v hz, hz'⟩
  obtain ⟨x, -, hxa, hxb⟩ := PreconnectedSpace.isPreconnected_univ (α := X)
    (near η D 1 ∩ a ∪ ⋃ v ∈ {v | ballPart η D v ⊆ a}, P v)
    (near η D 1 ∩ b ∪ ⋃ v ∈ {v | ballPart η D v ⊆ b}, P v)
    ((hR.inter ha).union (isOpen_biUnion fun v _ => hP v))
    ((hR.inter hb).union (isOpen_biUnion fun v _ => hP v)) (fun x _ => by
      by_cases hx : x ∈ near η D 1
      · exact (hab hx).imp (fun h => .inl ⟨hx, h⟩) fun h => .inl ⟨hx, h⟩
      · have hxs : x ∈ η.source := by
          by_contra hxs
          exact hx fun h => absurd h hxs
        exact (hside (η x : ConnectedComponents Y)).imp
          (fun h => .inr (mem_biUnion (x := (η x : ConnectedComponents Y)) h ⟨hxs, rfl⟩))
          fun h => .inr (mem_biUnion (x := (η x : ConnectedComponents Y)) h ⟨hxs, rfl⟩))
    (hna.mono fun x hx => ⟨trivial, .inl hx⟩) (hnb.mono fun x hx => ⟨trivial, .inl hx⟩)
  rcases hxa with ⟨hx, hxa⟩ | hxa <;> rcases hxb with ⟨hx', hxb⟩ | hxb
  · exact hn.subset ⟨hx, hxa, hxb⟩
  · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hxb
    exact hn.subset ⟨hx, hxa, hv (hPR v ⟨hx, hxv⟩)⟩
  · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hxa
    exact hn.subset ⟨hx', hv (hPR v ⟨hx', hxv⟩), hxb⟩
  · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hxa
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hxb
    obtain rfl : v = w := hxv.2.symm.trans hxw.2
    obtain ⟨y, hy⟩ := (isConnected_ballPart hY h hη v).nonempty
    exact hn.subset ⟨hQR v hy, hv hy, hw hy⟩

/-- The space near the balls becomes a trivial piece when suitable spheres are removed. -/
theorem exists_isTrivialPiece_near [PreconnectedSpace X] [T2Space X] [CompactSpace Y] [Nonempty Y]
    (hY : IsTopologicalManifold 3 Y) (h : IsCentral D η.targetᶜ) (hη : η.targetᶜ.Finite)
    {F : Set (Set X)} (hF : IsSphereFamily F) (hηF : η.source = cut F) :
    ∃ m, m + Nat.card (ConnectedComponents Y) = F.ncard + 1 ∧
    ∃ d : Fin m → S2 × ℝ → X, (∀ l, IsOpenEmbedding (d l)) ∧
      (∀ l, range (d l) ⊆ near η D (3 / 4)) ∧
      (Pairwise fun l k => Disjoint (range (d l)) (range (d k))) ∧
      IsTrivialPiece (near η D 1 \ ⋃ l, range fun u => d l (u, 0)) := by
  have := hY.locallyPathConnectedSpace
  have hFn : ∀ ρ, ⋃₀ F ⊆ near η D ρ := fun ρ x hx hxs => absurd hx (hηF.subset hxs)
  have hdisj : Pairwise fun v w => Disjoint (ballPart η D v) (ballPart η D w) := fun v w hne => by
    refine disjoint_left.2 ?_
    rintro x ⟨-, z, -, hz⟩ ⟨-, z', -, hz'⟩
    exact hne (by rw [← h.coe_apply v z, hz, ← hz', h.coe_apply])
  have hinj : Injective (ballPart η D) := fun v w hvw => by
    by_contra hne
    obtain ⟨x, hx⟩ := (isConnected_ballPart hY h hη v).nonempty
    exact disjoint_left.1 (hdisj hne) hx (hvw ▸ hx)
  have hR : ⋃₀ range (ballPart η D) ∪ ⋃₀ F = near η D 1 := by
    rw [near_eq, sUnion_range, hηF, cut, compl_compl]
  obtain ⟨n, hn⟩ : ∃ n, Nat.card (ConnectedComponents Y) = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  obtain ⟨L, hLF, hLt, hLn⟩ := exists_isTrivialPiece_sdiff n hF (𝒬 := range (ballPart η D))
    (by rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, hn])
    (by
      rintro _ ⟨v, rfl⟩
      exact ⟨isOpen_ballPart h v, (isConnected_ballPart hY h hη v).nonempty,
        isTrivialPiece_inter_preimage hη (h.isOpenEmbedding v)⟩)
    (by
      rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hne
      exact hdisj fun h => hne (h ▸ rfl))
    (by
      rw [sUnion_range]
      exact disjoint_left.2 fun x hx hxF => by
        obtain ⟨v, hv⟩ := mem_iUnion.1 hx
        exact hηF.subset hv.1 hxF)
    (hR ▸ isOpen_near h (by norm_num)) (hR ▸ isPreconnected_near hY h hη)
  obtain ⟨d, hd, hdS, hdU, hdd⟩ := exists_disjoint_collars hF (isOpen_near h (by norm_num))
    (hFn (3 / 4))
  have : Finite L := (hF.finite.subset hLF).to_subtype
  let e : Fin L.ncard ≃ L := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq L)).symm
  refine ⟨L.ncard, by omega, fun l => d ⟨e l, hLF (e l).2⟩, fun l => hd _, fun l => hdU _,
    fun l k hlk => hdd fun h =>
      hlk (e.injective (Subtype.ext (congrArg (fun S : F => (S : Set X)) h))), ?_⟩
  rw [hR] at hLt
  convert hLt using 2
  rw [sUnion_eq_iUnion, ← e.surjective.iUnion_comp]
  exact iUnion_congr fun l => hdS ⟨e l, hLF (e l).2⟩

end Core

end UniversalPairing.SphereGluing

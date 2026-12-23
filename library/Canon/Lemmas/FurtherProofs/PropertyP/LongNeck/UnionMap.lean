/-
Maps between unions with the same left half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SegmentFrame

/-!
# Maps between unions

Let a half be a part of another one with the same neck.  Then the union of the first half and a left
half is a part of the union of the second half and the left half.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_eq_or`,
  `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_neck_eq`: the points of the halves.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isPart_right`: the map.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R R' : TwistedHalf f' A' c} {X X' : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X}
  {i' : OpenPartialHomeomorph L.toPiece X'} {k' : OpenPartialHomeomorph R'.toPiece X'} {T : ℝ}

/-- The points of both halves of a union are points of the neck. -/
theorem IsUnion.exists_neck_eq (h : L.IsUnion R X i k T) {x : L.toPiece} {w : R.toPiece}
    (hx : L.neckTime x < 2 * T) (hw : R.neckTime w < 2 * T) (hxw : i x = k w) :
    ∃ t ∈ Ioo 0 (2 * T), ∃ y, L.neck (t, y) = x ∧ R.neck (2 * T - t, y) = w := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have h1 := hσ.left.apply_eq x hx
  have h2 := hσ.right.apply_eq w hw
  rw [hxw] at h1
  have h3 : 0 < L.neckTime x := by linarith
  obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x h3
  refine ⟨_, ⟨h3, hx⟩, y, hy, k.injOn ?_ (hσ.right.source_eq.superset hw) ?_⟩
  · rw [hσ.right.source_eq]
    exact (R.isProductEnd.height _ (by linarith)).trans_lt (by linarith)
  · rw [← h.apply_neck _ y h3 hx, hy, hxw]

/-- Every point of a union is a point of one of the halves. -/
theorem IsUnion.exists_eq_or (h : L.IsUnion R X i k T) (z : X) :
    (∃ x, L.neckTime x < 2 * T ∧ i x = z) ∨ ∃ w, R.neckTime w < 2 * T ∧ k w = z := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  rcases lt_or_ge (σ z) T with h1 | h1
  · have h2 : z ∈ i.target := hσ.left.target_eq.superset h1
    exact .inl ⟨_, hσ.left.mem_source_iff.1 (i.map_target h2), i.right_inv h2⟩
  · have h2 : z ∈ k.target := hσ.right.target_eq.superset (show -σ z < T by linarith)
    exact .inr ⟨_, hσ.right.mem_source_iff.1 (k.map_target h2), k.right_inv h2⟩

/-- **A part of the right half** with the same neck gives a part of the union, if the frames are
joined by segments. -/
theorem IsUnion.exists_isPart_right [Nonempty N] (h : L.IsUnion R X i k T)
    (h' : L.IsUnion R' X' i' k' T) {g : R'.toPiece → R.toPiece} (hg : Piece.IsPart g)
    (hgt : ∀ x, R.neckTime (g x) = R'.neckTime x)
    (hgn : ∀ t y, 0 < t → g (R'.neck (t, y)) = R.neck (t, y))
    (hgm : ∀ x, ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • M).det ≠ 0) ∧
      ∀ m, mfderiv (𝓡 4) (𝓡 4) g x (R'.toPiece.frame m x) = ∑ l, M m l • R.toPiece.frame l (g x))
    (hgc : ∀ x, R.complexField (g x) = R'.complexField x) :
    ∃ φ : X'.toPiece → X.toPiece, Piece.IsPart φ ∧
      Piece.CarriesField φ X'.complexField X.complexField ∧
      (∀ x, L.neckTime x < 2 * T → φ (i' x) = i x) ∧
      ∀ x, R'.neckTime x < 2 * T → φ (k' x) = k (g x) := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  obtain ⟨σ', hσ'⟩ := h'.exists_isLongNeck
  have hT := h.one_le
  have hL : Nonempty L.toPiece := ⟨L.neck (1, Classical.arbitrary N)⟩
  have hR : Nonempty R'.toPiece := ⟨R'.neck (1, Classical.arbitrary N)⟩
  have hi (x) : x ∈ i.source ↔ L.neckTime x < 2 * T := hσ.left.mem_source_iff
  have hi' (x) : x ∈ i'.source ↔ L.neckTime x < 2 * T := hσ'.left.mem_source_iff
  have hk (x) : x ∈ k.source ↔ R.neckTime x < 2 * T := hσ.right.mem_source_iff
  have hk' (x) : x ∈ k'.source ↔ R'.neckTime x < 2 * T := hσ'.right.mem_source_iff
  let φ (z : X'.toPiece) : X.toPiece := if z ∈ i'.target then i (i'.symm z) else k (g (k'.symm z))
  have h1 (x) (hx : L.neckTime x < 2 * T) : φ (i' x) = i x :=
    (if_pos (i'.map_source ((hi' x).2 hx))).trans (congrArg i (i'.left_inv ((hi' x).2 hx)))
  have h2 (x) (hx : R'.neckTime x < 2 * T) : φ (k' x) = k (g x) := by
    by_cases h2 : k' x ∈ i'.target
    · have h3 := (hi' _).1 (i'.map_target h2)
      obtain ⟨t, ht, y, hy, rfl⟩ := h'.exists_neck_eq h3 hx (i'.right_inv h2)
      rw [← h'.apply_neck t y ht.1 ht.2, h1 _ (by rwa [hy]), h.apply_neck t y ht.1 ht.2,
        hgn _ _ (by linarith [ht.2])]
    · exact (if_neg h2).trans (congrArg (fun x => k (g x)) (k'.left_inv ((hk' x).2 hx)))
  have h3 := h'.exists_eq_or
  have h4 (x x') (hx : L.neckTime x < 2 * T) (hx' : R'.neckTime x' < 2 * T)
      (hxx : i x = k (g x')) : i' x = k' x' := by
    obtain ⟨t, ht, y, rfl, hy⟩ := h.exists_neck_eq hx (by rwa [hgt]) hxx
    rw [← hgn _ _ (by linarith [ht.2])] at hy
    rw [h'.apply_neck t y ht.1 ht.2, hg.injective hy]
  have hφi : Function.Injective φ := fun z z' hz => by
    rcases h3 z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases h3 z' with ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩
    · rw [h1 x hx, h1 x' hx'] at hz
      rw [i.injOn ((hi x).2 hx) ((hi x').2 hx') hz]
    · rw [h1 x hx, h2 x' hx'] at hz
      exact h4 x x' hx hx' hz
    · rw [h2 x hx, h1 x' hx'] at hz
      exact (h4 x' x hx' hx hz.symm).symm
    · rw [h2 x hx, h2 x' hx'] at hz
      rw [hg.injective (k.injOn ((hk _).2 (by rwa [hgt])) ((hk _).2 (by rwa [hgt])) hz)]
  -- the map is an embedding
  have hiP : Piece.IsPartOn (X := L.toPiece) (Y := X.toPiece) i {x | L.neckTime x < 2 * T - 0} :=
    IsLongNeck.isPartOn (L := L.toPiece) (R := R.toPiece) (X := X.toPiece) hσ le_rfl
  have hiP' : Piece.IsPartOn (X := L.toPiece) (Y := X'.toPiece) i' {x | L.neckTime x < 2 * T - 0} :=
    IsLongNeck.isPartOn (L := L.toPiece) (R := R'.toPiece) (X := X'.toPiece) hσ' le_rfl
  have hkP : Piece.IsPartOn (X := R.toPiece) (Y := X.toPiece) k {x | R.neckTime x < 2 * T - 0} :=
    IsLongNeck.isPartOn (L := R.toPiece) (R := L.toPiece) (X := X.toPiece) hσ.symm le_rfl
  have hkP' : Piece.IsPartOn (X := R'.toPiece) (Y := X'.toPiece) k'
      {x | R'.neckTime x < 2 * T - 0} :=
    IsLongNeck.isPartOn (L := R'.toPiece) (R := L.toPiece) (X := X'.toPiece) hσ'.symm le_rfl
  rw [sub_zero] at hiP hiP' hkP hkP'
  obtain ⟨r, hr, hr'⟩ := hiP'.exists_inverse
  obtain ⟨s, hs, hs'⟩ := hkP'.exists_inverse
  have h5 : Piece.IsPartOn φ (i' '' {x | L.neckTime x < 2 * T}) := by
    refine (hiP.comp hr ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩
      rwa [hr' x hx]
    · rintro _ ⟨x, hx, rfl⟩
      exact (h1 x hx).trans (congrArg i (hr' x hx)).symm
  have h6 : Piece.IsPartOn φ (k' '' {x | R'.neckTime x < 2 * T}) := by
    refine (hkP.comp ((Piece.isPartOn_univ.2 hg).comp hs fun _ _ => trivial) ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩
      show R.neckTime (g (s (k' x))) < 2 * T
      rwa [hs' x hx, hgt]
    · rintro _ ⟨x, hx, rfl⟩
      exact (h2 x hx).trans (congrArg (fun x => k (g x)) (hs' x hx)).symm
  have h7 : i' '' {x | L.neckTime x < 2 * T} ∪ k' '' {x | R'.neckTime x < 2 * T} = univ :=
    eq_univ_of_forall h3
  have hφ : Piece.IsPart φ := Piece.isPartOn_univ.1 (h7 ▸ h5.union h6 hφi.injOn)
  refine ⟨φ, hφ, hφ.carriesField_of_segment (fun z => ?_) fun z => ?_, h1, h2⟩
  · have key {Y : Piece (Fin 2 → ℤˣ) pairTwist} {j : Y → X'.toPiece} {j' : Y → X.toPiece} {x : Y}
        (hj : MDifferentiableAt (𝓡 4) (𝓡 4) j x) (hjj : φ ∘ j =ᶠ[𝓝 x] j') (m : Fin 4)
        (hm : mfderiv (𝓡 4) (𝓡 4) j x (Y.frame m x) = X'.toPiece.frame m (j x)) :
        (mfderiv (𝓡 4) (𝓡 4) φ (j x) (X'.toPiece.frame m (j x)) : EuclideanSpace ℝ (Fin 4)) =
          mfderiv (𝓡 4) (𝓡 4) j' x (Y.frame m x) :=
      (congrArg (mfderiv (𝓡 4) (𝓡 4) φ (j x)) hm).symm.trans ((mfderiv_comp_apply x
        ((hφ.contMDiff (j x)).mdifferentiableAt (by simp)) hj _).symm.trans
          (DFunLike.congr_fun hjj.mfderiv_eq (Y.frame m x)))
    have hone (m : Fin 4) (w : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
        w m = ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) m l • w l := by simp [Matrix.one_apply]
    rcases h3 z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · refine ⟨1, fun t _ => by simp [← add_smul], fun m => ?_⟩
      refine (key (hσ'.left.identification.mdifferentiableAt ((hi' x).2 hx)) (j' := i) ?_ m
        (hσ'.left.identification.mfderiv_eq x ((hi' x).2 hx) m)).trans ?_
      · filter_upwards [i'.open_source.mem_nhds ((hi' x).2 hx)] with w hw using h1 w ((hi' w).1 hw)
      · refine (hσ.left.identification.mfderiv_eq x ((hi x).2 hx) m).trans ?_
        rw [h1 x hx]
        exact hone m fun l => X.frame l (i x)
    · obtain ⟨M, hM, hM'⟩ := hgm x
      refine ⟨M, hM, fun m => ?_⟩
      have hx' := (hk (g x)).2 ((hgt x).trans_lt hx)
      refine (key (hσ'.right.identification.mdifferentiableAt ((hk' x).2 hx)) (j' := k ∘ g) ?_ m
        (hσ'.right.identification.mfderiv_eq x ((hk' x).2 hx) m)).trans ?_
      · filter_upwards [k'.open_source.mem_nhds ((hk' x).2 hx)] with w hw using h2 w ((hk' w).1 hw)
      · refine (mfderiv_comp_apply x (hσ.right.identification.mdifferentiableAt hx')
          ((hg.contMDiff x).mdifferentiableAt (by simp)) _).trans ?_
        rw [hM', map_sum, h2 x hx]
        exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
          (congrArg _ (hσ.right.identification.mfderiv_eq _ hx' l))
  · rcases h3 z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h1 x hx, h.complexField_left x ((hi x).2 hx), h'.complexField_left x ((hi' x).2 hx)]
    · rw [h2 x hx, h.complexField_right _ ((hk _).2 ((hgt x).trans_lt hx)), hgc,
        h'.complexField_right x ((hk' x).2 hx)]

end FurtherProofs.PropertyP.TwistedHalf

/-
Unions along necks of disjoint unions of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedCount
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumInsertions

/-!
# Unions of disjoint unions

Let two halves of a twisted space with a neck be disjoint unions of halves, whose ends correspond.
Then the twisted space is the disjoint union of the unions of the parts, with the data of the parts.

## Main definitions

* `FurtherProofs.PropertyP.TwistedSpace.IsSum X Y l`: the twisted space `X` is the disjoint union
  of the twisted spaces `Y a`.
* `FurtherProofs.PropertyP.IsUnionMap i k σ i' k' σ' j j' l`: the map `l` of one union of two
  halves to another one is given by the maps `j` and `j'` of the halves.

## Main results

* `FurtherProofs.PropertyP.IsUnionMap.gluedForm_apply`,
  `FurtherProofs.PropertyP.IsUnionMap.gluedPoints_apply`: glued connections and points on a part.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isSum`: unions of disjoint unions are
  disjoint unions of unions.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isDataUnion`: their data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map which is given on a part by embeddings of this part preserves the frames there. -/
private theorem contMDiffAt_and_mfderiv_eq {G : Type} [Group G] {q : G → ℍ[ℝ]}
    {M L X Y : Piece G q} {i' : OpenPartialHomeomorph M Y} {i : OpenPartialHomeomorph L X}
    (hi' : IsFrameIdentification M.frame Y.frame i') (hi : IsFrameIdentification L.frame X.frame i)
    {j : M → L} (hj : Piece.IsEmbedding j) {l : Y → X} {x : M} (hx : x ∈ i'.source)
    (hjx : j x ∈ i.source) (hl : ∀ x ∈ i'.source, l (i' x) = i (j x)) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ l (i' x) ∧
      ∀ n, mfderiv (𝓡 4) (𝓡 4) l (i' x) (Y.frame n (i' x)) = X.frame n (l (i' x)) := by
  have h1 : l ∘ i' =ᶠ[𝓝 x] i ∘ j := by
    filter_upwards [i'.open_source.mem_nhds hx] with y hy using hl y hy
  have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ l (i' x) :=
    (isLocalDiffeomorphAt_of_symm_contMDiffOn i' hi'.contMDiffOn hi'.contMDiffOn_symm
      hx).contMDiffAt_comp_iff.1 (((hi.contMDiffOn.contMDiffAt (i.open_source.mem_nhds hjx)).comp x
        (hj.contMDiff x)).congr_of_eventuallyEq h1)
  refine ⟨h2, fun n => ?_⟩
  have h3 := mfderiv_comp_apply x (h2.mdifferentiableAt (by simp)) (hi'.mdifferentiableAt hx)
    (M.frame n x)
  have h4 := mfderiv_comp_apply x (hi.mdifferentiableAt hjx)
    ((hj.contMDiff x).mdifferentiableAt (by simp)) (M.frame n x)
  rw [hi'.mfderiv_eq x hx, h1.mfderiv_eq] at h3
  rw [hj.mfderiv_frame, hi.mfderiv_eq _ hjx] at h4
  exact h3.symm.trans (h4.trans
    (congrArg (fun y => (X.frame n y : EuclideanSpace ℝ (Fin 4))) (hl x hx).symm))

variable {α : Type*}

/-- The twisted space `X` is the disjoint union of the twisted spaces `Y a`. -/
structure TwistedSpace.IsSum (X : TwistedSpace) (Y : α → TwistedSpace)
    (l : ∀ a, (Y a).toPiece → X.toPiece) : Prop where
  isEmbedding (a : α) : Piece.IsEmbedding (l a)
  bijective : Bijective fun p : Σ a, (Y a).toPiece => l p.1 p.2
  complexField_eq (a : α) (x : (Y a).toPiece) : X.complexField (l a x) = (Y a).complexField x

instance (X : TwistedSpace) : MeasurableSpace X.toPiece := borel X.toPiece

instance (X : TwistedSpace) : BorelSpace X.toPiece := ⟨rfl⟩

/-- The map `l` of one union of two halves to another one is `j` on the left half and `j'` on the
right half. -/
structure IsUnionMap {L R X M Q Y : Type*} [TopologicalSpace L] [TopologicalSpace R]
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace Y]
    (i : OpenPartialHomeomorph L X) (k : OpenPartialHomeomorph R X) (σ : X → ℝ)
    (i' : OpenPartialHomeomorph M Y) (k' : OpenPartialHomeomorph Q Y) (σ' : Y → ℝ) (j : M → L)
    (j' : Q → R) (l : Y → X) : Prop where
  time_eq (z : Y) : σ (l z) = σ' z
  apply_left : ∀ x ∈ i'.source, l (i' x) = i (j x)
  apply_right : ∀ x ∈ k'.source, l (k' x) = k (j' x)

section Forms

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {L R X M Q Y : Piece G q}
  {i : OpenPartialHomeomorph L X} {k : OpenPartialHomeomorph R X} {s : L → ℝ} {s' : R → ℝ}
  {σ : X → ℝ} {i' : OpenPartialHomeomorph M Y} {k' : OpenPartialHomeomorph Q Y} {t : M → ℝ}
  {t' : Q → ℝ} {σ' : Y → ℝ} {j : M → L} {j' : Q → R} {l : Y → X} {T : ℝ}

/-- The perturbation of a half on a disjoint union. -/
private theorem isCarriedBy_of_isSum [Fintype α] {M Y : α → Piece G q}
    [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [∀ a, MeasurableSpace (Y a)]
    [∀ a, BorelSpace (Y a)] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace X] [BorelSpace X]
    {i' : ∀ a, OpenPartialHomeomorph (M a) (Y a)} {t : ∀ a, M a → ℝ} {j : ∀ a, M a → L}
    {l : ∀ a, Y a → X} {P : Perturbation (I := 𝓡 4) L.frame q}
    {P' : Perturbation (I := 𝓡 4) X.frame q} {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q}
    {Q' : ∀ a, Perturbation (I := 𝓡 4) (Y a).frame q} (hj : ∀ a, Piece.IsEmbedding (j a))
    (hb : Bijective fun p : Σ a, M a => j p.1 p.2) (hl : ∀ a, Piece.IsEmbedding (l a))
    (hli : ∀ a, ∀ x ∈ (i' a).source, l a (i' a x) = i (j a x)) (hs : ∀ a x, s (j a x) = t a x)
    (hi : ∀ x, x ∈ i.source ↔ s x < 2 * T) (hi' : ∀ a x, x ∈ (i' a).source ↔ t a x < 2 * T)
    (hT : 0 < T) (hP : P.IsSum Q j) (hP' : P'.IsSum Q' l)
    (h : ∀ a, (Q a).IsCarriedBy (Q' a) (fun x => max 0 (t a x)) (i' a)) :
    P.IsCarriedBy P' (fun x => max 0 (s x)) i := by
  have h1 : ∀ a x, j a x ∈ i.source → x ∈ (i' a).source := fun a x hx => by
    rwa [hi', ← hs, ← hi]
  have h2 : ∀ a x y, x ∈ (i' a).source → max 0 (t a y) = max 0 (t a x) →
      l a (i' a y) = i (j a y) := fun a x y hx hxy => hli a y ((hi' a y).2
    ((le_max_right 0 _).trans_lt (hxy.trans_lt (max_lt (by linarith) ((hi' a x).1 hx)))))
  refine ⟨fun {A B x} m hA hB hx hAB => ?_, fun {A a' B b' x} m hA ha hB hb' hx hAB hab => ?_⟩
  · obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb x
    have h3 := h1 a x hx
    rw [← hli a x h3, hP'.toFun_eq, hP.toFun_eq]
    refine (h a).toFun_eq m ((hl a).isConnection_comp hA) ((hj a).isConnection_comp hB) h3
      fun y hy n => ?_
    rw [h2 a x y h3 hy]
    exact hAB _ (by rwa [hs, hs]) n
  · obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb x
    have h3 := h1 a x hx
    rw [← hli a x h3, hP'.deriv_eq, hP.deriv_eq]
    refine (h a).deriv_eq m ((hl a).isConnection_comp hA) ((hl a).isConnection_comp ha)
      ((hj a).isConnection_comp hB) ((hj a).isConnection_comp hb') h3 (fun y hy n => ?_)
      fun y hy n => ?_
    all_goals rw [h2 a x y h3 hy]
    · exact hAB _ (by rwa [hs, hs]) n
    · exact hab _ (by rwa [hs, hs]) n

/-- The insertions of a half on a disjoint union. -/
private theorem isImage_of_isSum {ι₁ ι' κ Φ : Type} {ι₁' ι : α → Type} {M Y : α → Piece G q}
    {i' : ∀ a, OpenPartialHomeomorph (M a) (Y a)} {j : ∀ a, M a → L} {l : ∀ a, Y a → X}
    {C₁ : Insertions L.frame G ι₁ κ Φ} {C₁' : ∀ a, Insertions (M a).frame G (ι₁' a) κ Φ}
    {C : Insertions X.frame G ι' κ Φ} {C' : ∀ a, Insertions (Y a).frame G (ι a) κ Φ}
    {f₁ : (Σ a, ι₁' a) ≃ ι₁} {f : (Σ a, ι a) ≃ ι'} {g : ∀ a, ι₁' a → ι a} {g' : ι₁ → ι'}
    (hg : ∀ a n, f ⟨a, g a n⟩ = g' (f₁ ⟨a, n⟩)) (hC₁ : C₁.IsSum C₁' f₁ j) (hC : C.IsSum C' f l)
    (hli : ∀ a, ∀ x ∈ (i' a).source, l a (i' a x) = i (j a x))
    (h : ∀ a, (C₁' a).IsImage (i' a) (g a) (C' a))
    (hs : ∀ a (g : G), ∀ x, g • x ∈ (i' a).source → x ∈ (i' a).source)
    (hr : ∀ a n k, ((C₁' a).path n k).RunsIn ((C₁' a).region n))
    (hi : ∀ a n, (C₁' a).region n ⊆ (i' a).source)
    (hd : ∀ a n, (C₁' a).domain n ⊆ (C₁' a).region n) :
    C₁.IsImage i g' C := by
  have h1 : ∀ a (U : Set (M a)), U ⊆ (i' a).source → l a '' (i' a '' U) = i '' (j a '' U) :=
    fun a U hU => by
      rw [image_image, image_image]
      exact image_congr fun x hx => hli a x (hU hx)
  have h2 : ∀ a n k, ((C₁' a).path n k).source ⊆ (i' a).source := fun a n k x hx =>
    hs a _ x (((C₁' a).path n k).point_one hx ▸ hi a n (hr a n k x hx 1))
  refine ⟨fun m k => ⟨?_, fun {x} hx s => ?_, fun {x} hx n s => ?_⟩, fun m k x hx => ?_,
    fun m x hx => ?_, fun m => ?_, fun m => ?_⟩
  all_goals
    obtain ⟨⟨a, n⟩, rfl⟩ := f₁.surjective m
    rw [← hg]
  · rw [((hC.isImage a).path (g a n) k).element_eq, ((h a).path n k).element_eq,
      ((hC₁.isImage a).path n k).element_eq]
  · rw [hC₁.source_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← hli a y (h2 a n k hy), hC.point_eq, ((h a).path n k).point_eq hy, hC₁.point_eq]
    exact hli a _ (hi a n (hr a n k y hy s))
  · rw [hC₁.source_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← hli a y (h2 a n k hy), hC.velocity_eq, ((h a).path n k).velocity_eq hy, hC₁.velocity_eq]
  · rw [(hC₁.isImage a).region_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← hli a y (hi a n hy), (hC.isImage a).weight_eq _ k, (h a).weight_eq n k hy,
      (hC₁.isImage a).weight_eq n k hy]
    exact ((h a).region_eq n).superset ⟨y, hy, rfl⟩
  · rw [(hC₁.isImage a).region_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← hli a y (hi a n hy), (hC.isImage a).place_eq, (h a).place_eq n hy,
      (hC₁.isImage a).place_eq n hy]
    exact ((h a).region_eq n).superset ⟨y, hy, rfl⟩
  · rw [(hC.isImage a).region_eq, (h a).region_eq, h1 a _ (hi a n), (hC₁.isImage a).region_eq]
  · rw [(hC.isImage a).domain_eq, (h a).domain_eq, h1 a _ ((hd a n).trans (hi a n)),
      (hC₁.isImage a).domain_eq]

/-- **Glued connections** on a part of a union. -/
theorem IsUnionMap.gluedForm_apply (hl : IsUnionMap i k σ i' k' σ' j j' l)
    (h : IsLongNeck G L.frame R.frame X.frame i k s s' σ T)
    (h' : IsLongNeck G M.frame Q.frame Y.frame i' k' t t' σ' T) (hs : ∀ x, s (j x) = t x)
    (hs' : ∀ x, s' (j' x) = t' x) (hT : 0 < T) (r : ℝ) (x a : Fin 4 → L → ℍ[ℝ])
    (y b : Fin 4 → R → ℍ[ℝ]) (m : Fin 4) (z : Y) : gluedForm i k s s' σ r x a y b m (l z) =
      gluedForm i' k' t t' σ' r (fun m w => x m (j w)) (fun m w => a m (j w))
        (fun m w => y m (j' w)) (fun m w => b m (j' w)) m z := by
  have h1 := hl.time_eq z
  unfold gluedForm neckGlue
  rw [h1]
  split_ifs with h2
  · have h3 : z ∈ i'.target := h'.left.target_eq.superset (h2.trans_lt hT)
    have h4 := i'.map_target h3
    have h5 := hl.apply_left _ h4
    rw [i'.right_inv h3] at h5
    rw [h5, i.left_inv (by
      rwa [h.left.mem_source_iff, hs, ← h'.left.mem_source_iff])]
    exact congrArg (fun u => x m (j _) + stepCutoff r u • (a m (j _) - x m (j _))) (hs _)
  · have h3 : z ∈ k'.target := h'.right.target_eq.superset (by
      show -σ' z < T
      linarith)
    have h4 := k'.map_target h3
    have h5 := hl.apply_right _ h4
    rw [k'.right_inv h3] at h5
    rw [h5, k.left_inv (by
      rwa [h.right.mem_source_iff, hs', ← h'.right.mem_source_iff])]
    exact congrArg (fun u => y m (j' _) + stepCutoff r u • (b m (j' _) - y m (j' _))) (hs' _)

/-- **Glued points** on a part of a union. -/
theorem IsUnionMap.gluedPoints_apply (hl : IsUnionMap i k σ i' k' σ' j j' l)
    {ι₁ ι₂ ι₁' ι₂' : Type*} {p : ι₁ → L} {p' : ι₂ → R} {u : ι₁' → M} {u' : ι₂' → Q} {f : ι₁' → ι₁}
    {f' : ι₂' → ι₂} (hp : ∀ n, p (f n) = j (u n)) (hp' : ∀ n, p' (f' n) = j' (u' n))
    (hu : ∀ n, u n ∈ i'.source) (hu' : ∀ n, u' n ∈ k'.source) (n : ι₁' ⊕ ι₂') :
    gluedPoints i k L.frame R.frame p p' 0 (n.map f f') =
      l (gluedPoints i' k' M.frame Q.frame u u' 0 n) := by
  rcases n with n | n
  · refine (congrArg i (frameShift_zero.trans (hp n))).trans
      ((hl.apply_left _ (hu n)).symm.trans ?_)
    exact congrArg (fun x => l (i' x)) frameShift_zero.symm
  · refine (congrArg k (frameShift_zero.trans (hp' n))).trans
      ((hl.apply_right _ (hu' n)).symm.trans ?_)
    exact congrArg (fun x => l (k' x)) frameShift_zero.symm

end Forms

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e e' : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B B' : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]} {φ : ∀ a, K a → N}

namespace TwistedHalf

variable {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)}
  {Q : ∀ a, TwistedHalf (e' a) (B' a) (b a)} {j : ∀ a, (M a).toPiece → L.toPiece}
  {j' : ∀ a, (Q a).toPiece → R.toPiece} {X : TwistedSpace} {Y : α → TwistedSpace} {T : ℝ}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
  {i' : ∀ a, OpenPartialHomeomorph (M a).toPiece (Y a)}
  {k' : ∀ a, OpenPartialHomeomorph (Q a).toPiece (Y a)} {σ' : ∀ a, Y a → ℝ}

/-- **Unions of disjoint unions** are disjoint unions of unions. -/
theorem IsUnion.exists_isSum (h : L.IsUnion R X i k T) (hσ : IsLongNeck (Fin 2 → ℤˣ)
      L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime R.neckTime σ T)
    (h' : ∀ a, (M a).IsUnion (Q a) (Y a) (i' a) (k' a) T) (hσ' : ∀ a, IsLongNeck (Fin 2 → ℤˣ)
      (M a).toPiece.frame (Q a).toPiece.frame (Y a).frame (i' a) (k' a) (M a).neckTime
      (Q a).neckTime (σ' a) T) (hL : L.IsSum M φ j) (hR : R.IsSum Q φ j') :
    ∃ l : ∀ a, (Y a).toPiece → X.toPiece, X.IsSum Y l ∧
      ∀ a, IsUnionMap i k σ (i' a) (k' a) (σ' a) (j a) (j' a) (l a) := by
  have hT : 0 < T := one_pos.trans_le h.one_le
  have hi : ∀ a x, j a x ∈ i.source ↔ x ∈ (i' a).source := fun a x => by
    rw [hσ.left.mem_source_iff, hL.neckTime_eq, (hσ' a).left.mem_source_iff]
  have hk : ∀ a x, j' a x ∈ k.source ↔ x ∈ (k' a).source := fun a x => by
    rw [hσ.right.mem_source_iff, hR.neckTime_eq, (hσ' a).right.mem_source_iff]
  -- points of the necks
  have hik : ∀ a, ∀ x ∈ (i' a).source, ∀ y ∈ (k' a).source, i' a x = k' a y →
      i (j a x) = k (j' a y) := fun a x hx y hy hxy => by
    obtain ⟨h1, h2, h3, v, hv, hv'⟩ := (hσ' a).exists_eq_of_apply_eq (M a).isProductEnd.isNeckEnd
      (Q a).isProductEnd.isNeckEnd (h' a).apply_neck hx hy hxy
    rw [← hv, ← hv', ← hL.neck_eq a _ v h1, ← hR.neck_eq a _ v h2,
      h.apply_neck _ _ h1 (by linarith), ← h3, add_sub_cancel_left]
  have hik' : ∀ a b, ∀ x ∈ (i' a).source, ∀ y ∈ (k' b).source, i (j a x) = k (j' b y) →
      (⟨a, i' a x⟩ : Σ a, (Y a).toPiece) = ⟨b, k' b y⟩ := fun a b x hx y hy hxy => by
    obtain ⟨h1, h2, h3, v, hv, hv'⟩ := hσ.exists_eq_of_apply_eq L.isProductEnd.isNeckEnd
      R.isProductEnd.isNeckEnd h.apply_neck ((hi a x).2 hx) ((hk b y).2 hy) hxy
    rw [hL.neckTime_eq] at h1 h3 hv
    obtain ⟨w, hw⟩ := (M a).isProductEnd.isNeckEnd.exists_eq x h1
    have h4 := (hL.neck_eq a _ w h1).trans ((congrArg (j a) hw).trans hv.symm)
    have h5 (v) : ((M a).neckTime x, v) ∈ L.neck.source :=
      L.isProductEnd.isProductPart.mem_source (p := (_, v)) h1
    obtain rfl : φ a w = v := congrArg Prod.snd (L.neck.injOn (h5 _) (h5 _) h4)
    have h6 := hR.bijective.1 (a₁ := ⟨a, _⟩) (a₂ := ⟨b, y⟩) ((hR.neck_eq a _ w h2).symm.trans hv')
    have h7 := (h' a).apply_neck _ w h1 (by linarith)
    rw [hw, show 2 * T - (M a).neckTime x = R.neckTime (j' b y) by linarith] at h7
    generalize R.neckTime (j' b y) = t at h6 h7
    cases h6
    exact congrArg (Sigma.mk a) h7
  have hl : ∀ a (z : Y a), ∃ w : X, (∀ x ∈ (i' a).source, i' a x = z → i (j a x) = w) ∧
      ∀ y ∈ (k' a).source, k' a y = z → k (j' a y) = w := fun a z => by
    rcases (hσ' a).exists_apply_eq hT z with ⟨x, hx, -, rfl⟩ | ⟨y, hy, -, rfl⟩
    · exact ⟨_, fun x' hx' h1 => by rw [(i' a).injOn hx' hx h1], fun y hy h1 =>
        (hik a x hx y hy h1.symm).symm⟩
    · exact ⟨_, fun x hx h1 => hik a x hx y hy h1, fun y' hy' h1 => by rw [(k' a).injOn hy' hy h1]⟩
  choose l hli hlk using hl
  have h1 : ∀ a, ∀ x ∈ (i' a).source, l a (i' a x) = i (j a x) := fun a x hx =>
    (hli a _ x hx rfl).symm
  have h2 : ∀ a, ∀ y ∈ (k' a).source, l a (k' a y) = k (j' a y) := fun a y hy =>
    (hlk a _ y hy rfl).symm
  have hY : ∀ a (z : Y a), (∃ x ∈ (i' a).source, i' a x = z) ∨ ∃ y ∈ (k' a).source, k' a y = z :=
    fun a z => ((hσ' a).exists_apply_eq hT z).imp (fun ⟨x, hx, _, h3⟩ => ⟨x, hx, h3⟩)
      fun ⟨x, hx, _, h3⟩ => ⟨x, hx, h3⟩
  have hlb : Bijective fun p : Σ a, (Y a).toPiece => l p.1 p.2 := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨a, z⟩ ⟨b, w⟩ hzw
      dsimp only at hzw
      rcases hY a z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
        rcases hY b w with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [h1 a x hx, h1 b y hy] at hzw
        have h3 := hL.bijective.1 (a₁ := ⟨a, x⟩) (a₂ := ⟨b, y⟩)
          (i.injOn ((hi a x).2 hx) ((hi b y).2 hy) hzw)
        cases h3
        rfl
      · rw [h1 a x hx, h2 b y hy] at hzw
        exact hik' a b x hx y hy hzw
      · rw [h2 a x hx, h1 b y hy] at hzw
        exact (hik' b a y hy x hx hzw.symm).symm
      · rw [h2 a x hx, h2 b y hy] at hzw
        have h3 := hR.bijective.1 (a₁ := ⟨a, x⟩) (a₂ := ⟨b, y⟩)
          (k.injOn ((hk a x).2 hx) ((hk b y).2 hy) hzw)
        cases h3
        rfl
    · rcases hσ.exists_apply_eq hT z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
      · obtain ⟨⟨a, x⟩, rfl⟩ := hL.bijective.2 x
        exact ⟨⟨a, i' a x⟩, h1 a x ((hi a x).1 hx)⟩
      · obtain ⟨⟨a, x⟩, rfl⟩ := hR.bijective.2 x
        exact ⟨⟨a, k' a x⟩, h2 a x ((hk a x).1 hx)⟩
  refine ⟨l, ⟨fun a => ?_, hlb, fun a z => ?_⟩, fun a => ⟨fun z => ?_, h1 a, h2 a⟩⟩
  · have h3 : ∀ z, ContMDiffAt (𝓡 4) (𝓡 4) ∞ (l a) z ∧ ∀ n, mfderiv (𝓡 4) (𝓡 4) (l a) z
        ((Y a).toPiece.frame n z) = X.toPiece.frame n (l a z) := fun z => by
      rcases hY a z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact contMDiffAt_and_mfderiv_eq (X := X.toPiece) (Y := (Y a).toPiece)
          (hσ' a).left.identification hσ.left.identification (hL.isEmbedding a) hx
          ((hi a x).2 hx) (h1 a)
      · exact contMDiffAt_and_mfderiv_eq (X := X.toPiece) (Y := (Y a).toPiece)
          (hσ' a).right.identification hσ.right.identification (hR.isEmbedding a) hx
          ((hk a x).2 hx) (h2 a)
    refine ⟨fun z w hzw => ?_, fun z => (h3 z).1, fun g z => ?_, fun n z => (h3 z).2 n⟩
    · exact eq_of_heq (Sigma.mk.inj (hlb.1 (a₁ := ⟨a, z⟩) (a₂ := ⟨a, w⟩) hzw)).2
    · rcases hY a z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨h4, h5⟩ := (hσ' a).left.smul_mem_source (hσ' a).time_left g hx
        refine (congrArg (l a) h5.symm).trans ((h1 a _ h4).trans ?_)
        rw [(hL.isEmbedding a).map_smul, h1 a x hx]
        exact (hσ.left.smul_mem_source hσ.time_left g ((hi a x).2 hx)).2
      · obtain ⟨h4, h5⟩ := (hσ' a).right.smul_mem_source (hσ' a).time_right g hx
        refine (congrArg (l a) h5.symm).trans ((h2 a _ h4).trans ?_)
        rw [(hR.isEmbedding a).map_smul, h2 a x hx]
        exact (hσ.right.smul_mem_source hσ.time_right g ((hk a x).2 hx)).2
  · rcases hY a z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h1 a x hx, h.complexField_left _ ((hi a x).2 hx), hL.complexField_eq,
        (h' a).complexField_left x hx]
    · rw [h2 a x hx, h.complexField_right _ ((hk a x).2 hx), hR.complexField_eq,
        (h' a).complexField_right x hx]
  · rcases hY a z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h1 a x hx, hσ.left.apply_eq _ (hσ.left.mem_source_iff.1 ((hi a x).2 hx)), hL.neckTime_eq,
        (hσ' a).left.apply_eq x ((hσ' a).left.mem_source_iff.1 hx)]
    · have h3 := hσ.right.apply_eq _ (hσ.right.mem_source_iff.1 ((hk a x).2 hx))
      have h4 := (hσ' a).right.apply_eq x ((hσ' a).right.mem_source_iff.1 hx)
      rw [hR.neckTime_eq, ← h2 a x hx] at h3
      linarith

variable [Fintype α] [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece]
  [∀ a, MeasurableSpace (Q a).toPiece] [∀ a, BorelSpace (Q a).toPiece]
  {ι₁ ι₂ κ : Type} {ι₁' ι₂' : α → Type}
  {PL : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {PR : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {P₁ : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}
  {P₂ : ∀ a, Perturbation (I := 𝓡 4) (Q a).toPiece.frame pairTwist}
  {P : ∀ a, Perturbation (I := 𝓡 4) (Y a).toPiece.frame pairTwist}
  {CL : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι₁ κ ℂ}
  {CR : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι₂ κ ℂ}
  {C₁ : ∀ a, Insertions (M a).toPiece.frame (Fin 2 → ℤˣ) (ι₁' a) κ ℂ}
  {C₂ : ∀ a, Insertions (Q a).toPiece.frame (Fin 2 → ℤˣ) (ι₂' a) κ ℂ}
  {C : ∀ a, Insertions (Y a).frame (Fin 2 → ℤˣ) (ι₁' a ⊕ ι₂' a) κ ℂ}
  {l : ∀ a, (Y a).toPiece → X.toPiece} {P' : Perturbation (I := 𝓡 4) X.toPiece.frame pairTwist}
  {C' : Insertions X.frame (Fin 2 → ℤˣ) (ι₁ ⊕ ι₂) κ ℂ} {f₁ : (Σ a, ι₁' a) ≃ ι₁}
  {f₂ : (Σ a, ι₂' a) ≃ ι₂}

/-- The data on a union of disjoint unions. -/
private theorem isDataUnion_of_isSum (hσ : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame
      X.frame i k L.neckTime R.neckTime σ T) (hT : 0 < T)
    (hik : ∀ t y, 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y)))
    (h : ∀ a, (M a).IsDataUnion (Q a) (Y a) (i' a) (k' a) (σ' a) T (P₁ a) (P₂ a) (P a) (C₁ a)
      (C₂ a) (C a)) (hL : L.IsSum M φ j) (hR : R.IsSum Q φ j') (hX : X.IsSum Y l)
    (hl : ∀ a, IsUnionMap i k σ (i' a) (k' a) (σ' a) (j a) (j' a) (l a)) (hPL : PL.IsSum P₁ j)
    (hPR : PR.IsSum P₂ j') (hCL : CL.IsSum C₁ f₁ j) (hCR : CR.IsSum C₂ f₂ j')
    (hr₁ : ∀ a n k, ((C₁ a).path n k).RunsIn ((C₁ a).region n))
    (hr₂ : ∀ a n k, ((C₂ a).path n k).RunsIn ((C₂ a).region n))
    (hi₁ : ∀ a n, (C₁ a).region n ⊆ {x | (M a).neckTime x < 2 * T})
    (hi₂ : ∀ a n, (C₂ a).region n ⊆ {x | (Q a).neckTime x < 2 * T})
    (hd₁ : ∀ a n, (C₁ a).domain n ⊆ (C₁ a).region n)
    (hd₂ : ∀ a n, (C₂ a).domain n ⊆ (C₂ a).region n)
    (hP' : P'.IsSum P l)
    (hC' : C'.IsSum (X := X.toPiece) (M := fun a => (Y a).toPiece) C
      ((Equiv.sigmaSumDistrib ι₁' ι₂').trans (f₁.sumCongr f₂)) l) (hCP : C'.IsAdmissible P') :
    L.IsDataUnion R X i k σ T PL PR P' CL CR C' where
  isLongNeck := hσ
  apply_neck := hik
  isCarriedBy_left := isCarriedBy_of_isSum hL.isEmbedding hL.bijective hX.isEmbedding
    (fun a => (hl a).apply_left) hL.neckTime_eq (fun _ => hσ.left.mem_source_iff)
    (fun a _ => (h a).isLongNeck.left.mem_source_iff) hT hPL
    hP' fun a => (h a).isCarriedBy_left
  isCarriedBy_right := isCarriedBy_of_isSum hR.isEmbedding hR.bijective hX.isEmbedding
    (fun a => (hl a).apply_right) hR.neckTime_eq (fun _ => hσ.right.mem_source_iff)
    (fun a _ => (h a).isLongNeck.right.mem_source_iff) hT hPR hP' fun a => (h a).isCarriedBy_right
  isLocalOver := hP'.isLocalOver hX.bijective fun a => by
    have h1 : (fun x => max (-T) (min T (σ (l a x)))) = fun x => max (-T) (min T (σ' a x)) :=
      funext fun x => by rw [(hl a).time_eq x]
    exact h1 ▸ (h a).isLocalOver
  bound_eq := by
    refine hP'.majorant_bound_eq.trans ?_
    rw [hPL.majorant_bound_eq, hPR.majorant_bound_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (h a).bound_eq
  isImage_left := isImage_of_isSum (X := X.toPiece) (Y := fun a => (Y a).toPiece) (fun _ _ => rfl)
    hCL hC' (fun a => (hl a).apply_left) (fun a => (h a).isImage_left)
    (fun a g x hx => by
      rw [(h a).isLongNeck.left.mem_source_iff] at hx ⊢
      rwa [(M a).isNeckTimeFunction.smul] at hx) hr₁
    (fun a n x hx => (h a).isLongNeck.left.mem_source_iff.2 (hi₁ a n hx)) hd₁
  isImage_right := isImage_of_isSum (X := X.toPiece) (Y := fun a => (Y a).toPiece) (fun _ _ => rfl)
    hCR hC' (fun a => (hl a).apply_right) (fun a => (h a).isImage_right)
    (fun a g x hx => by
      rw [(h a).isLongNeck.right.mem_source_iff] at hx ⊢
      rwa [(Q a).isNeckTimeFunction.smul] at hx) hr₂
    (fun a n x hx => (h a).isLongNeck.right.mem_source_iff.2 (hi₂ a n hx)) hd₂
  isAdmissible := hCP
  hasCompactDomain := by
    choose K hK hKP using fun a => (h a).hasCompactDomain
    exact ⟨⋃ a, l a '' K a, isCompact_iUnion fun a =>
      (hK a).image (hX.isEmbedding a).contMDiff.continuous,
      hP'.hasDomain hX.bijective fun a f f' hf => hKP a f f' fun x hx =>
        hf (mem_iUnion.2 ⟨a, mem_image_of_mem _ hx⟩)⟩

/-- **Unions of disjoint unions, with their data**: the data on the union of the sums are the sums
of the data on the unions of the parts. -/
theorem IsUnion.exists_isDataUnion (h : L.IsUnion R X i k T) (hσ : IsLongNeck (Fin 2 → ℤˣ)
      L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime R.neckTime σ T)
    (hU : ∀ a, (M a).IsUnion (Q a) (Y a) (i' a) (k' a) T)
    (hD : ∀ a, (M a).IsDataUnion (Q a) (Y a) (i' a) (k' a) (σ' a) T (P₁ a) (P₂ a) (P a) (C₁ a)
      (C₂ a) (C a)) (hL : L.IsSum M φ j) (hR : R.IsSum Q φ j') (hPL : PL.IsSum P₁ j)
    (hPR : PR.IsSum P₂ j') (hCL : CL.IsSum C₁ f₁ j) (hCR : CR.IsSum C₂ f₂ j')
    (hr₁ : ∀ a n k, ((C₁ a).path n k).RunsIn ((C₁ a).region n))
    (hr₂ : ∀ a n k, ((C₂ a).path n k).RunsIn ((C₂ a).region n))
    (hi₁ : ∀ a n, (C₁ a).region n ⊆ {x | (M a).neckTime x < 2 * T})
    (hi₂ : ∀ a n, (C₂ a).region n ⊆ {x | (Q a).neckTime x < 2 * T})
    (hd₁ : ∀ a n, (C₁ a).domain n ⊆ (C₁ a).region n)
    (hd₂ : ∀ a n, (C₂ a).domain n ⊆ (C₂ a).region n) :
    ∃ (l : ∀ a, (Y a).toPiece → X.toPiece)
      (P' : Perturbation (I := 𝓡 4) X.toPiece.frame pairTwist)
      (C' : Insertions X.toPiece.frame (Fin 2 → ℤˣ) (ι₁ ⊕ ι₂) κ ℂ), X.IsSum Y l ∧
      (∀ a, IsUnionMap i k σ (i' a) (k' a) (σ' a) (j a) (j' a) (l a)) ∧ P'.IsSum P l ∧
      C'.IsSum (M := fun a => (Y a).toPiece) C
        ((Equiv.sigmaSumDistrib ι₁' ι₂').trans (f₁.sumCongr f₂)) l ∧
      L.IsDataUnion R X i k σ T PL PR P' CL CR C' := by
  obtain ⟨l, hX, hl⟩ := h.exists_isSum hσ hU (fun a => (hD a).isLongNeck) hL hR
  obtain ⟨P', hP'⟩ := Piece.exists_sigma_perturbation hX.isEmbedding hX.bijective P
  obtain ⟨C', hC', hCP⟩ := Piece.exists_sigma_insertions hX.isEmbedding hX.bijective hP'
    (fun a => (hD a).isAdmissible) ((Equiv.sigmaSumDistrib ι₁' ι₂').trans (f₁.sumCongr f₂))
  exact ⟨l, P', C', hX, hl, hP', hC', isDataUnion_of_isSum hσ (one_pos.trans_le h.one_le)
    h.apply_neck hD hL hR hX hl hPL hPR hCL hCR hr₁ hr₂ hi₁ hi₂ hd₁ hd₂ hP' hC' hCP⟩

end TwistedHalf

end FurtherProofs.PropertyP

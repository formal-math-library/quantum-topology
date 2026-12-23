import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.CutSum
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.StrandRelabel
import Canon.HomologySphere.FiniteType
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Result
import Canon.Lemmas.Links3.Proofs.Manifold3.KeptStrands

/-!
# Cut sums of braids are alternating sums of surgeries

The cut sum of a pure braid with numbers at its strands adds, with signs, the classes of the
homology spheres that the closure of the braid presents when some of the strands in a set `S` are
deleted. It leaves out the terms that are no homology spheres. The official alternating sum is that
of a framed link in an oriented 3-manifold, and it exists only if all its terms are homology
spheres.

Here the closure is any framed link in the 3-sphere that is a closure of a word of the braid, with
any tube that has the given numbers as framings. Each term of the cut sum is the official class of
the surgery on the strands that are left. Surgery on the strands outside `S` gives a manifold in
which the strands in `S` form a framed link. The official alternating sum of this link exists
exactly when the cut sum leaves out no term, and then it is the cut sum up to the sign of the number
of strands in `S`.

## Main results

* `Published2.Links.CutSum.isTubeSurgery_comp_iff`: surgery in stages.
* `Published2.Links.CutSum.closureClass_forgetStrands_eq_single_iff`,
  `Published2.Links.CutSum.closureClass_forgetStrands_eq_zero_iff`: the terms.
* `Published2.Links.CutSum.isAlternatingSum_iff`: the sums.
* `Published2.Links.CutSum.exists_closure`: closures, tubes and surgeries as above exist.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.CutSum

open Canon Canon.BraidGroup Canon.BraidWord Published3 Published3.Links

section Stages

variable {n : ℕ} {Y M W : BordismB.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) Y.carrier n}
  {T : Knot.Tube L} {R X : Finset (Fin n)} {ψ : Y.carrier → M.carrier}
  {ν : R → ℝ × ℂ → M.carrier}

/-- The tubes of some components, as maps of the open solid torus. -/
theorem isFramedLinkTubes_circleTube (hT : T.PreservesOrientation Y.orientation) {ι : Type}
    [Finite ι] {e : ι → Fin n} (he : Injective e) :
    IsFramedLinkTubes Y.orientation.toOther fun i => T.circleTube (e i) :=
  ⟨fun _ => (T.isFramedLinkTubes_circleTube hT).tube _, fun _ _ hij =>
    (T.isFramedLinkTubes_circleTube hT).disjoint (he.ne hij), inferInstance⟩

/-- A tube is the map of the open solid torus read on `ℝ × ℂ`. -/
theorem solidTorusCover_circleTube (i : Fin n) : solidTorusCover (T.circleTube i) = T i :=
  funext fun q => T.circleTube_exp i q.1 q.2

/-- Surgery along some tubes of a link has a result. -/
theorem exists_isTubeSurgery (hT : T.PreservesOrientation Y.orientation) (s : Finset (Fin n)) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      Clasper.IsTubeSurgery Y.orientation (fun p : s => T p) N.orientation := by
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery Y
    (T.sublink (s.orderEmbOfFin rfl).toEmbedding) (fun i => hT _) (p := fun _ => 0)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  exact ⟨N, _, (s.orderIsoOfFin rfl).toEquiv, _, _, fun _ => rfl, hN⟩

/-- The map of a surgery along some components carries the tubes of other components to framed solid
tori, and surgery along all of them is surgery along these solid tori. -/
theorem comp_tubes (hT : T.PreservesOrientation Y.orientation) (hRX : Disjoint R X)
    (h : Clasper.IsFramedSurgery Y.orientation (fun p : R => T p) M.orientation ψ ν)
    (hW : Clasper.IsTubeSurgery Y.orientation (fun p : ↥(R ∪ X) => T p) W.orientation) :
    IsFramedLinkTubes M.orientation.toOther (fun p : X => ψ ∘ T.circleTube p) ∧
      Clasper.IsTubeSurgery M.orientation (fun p : X => ψ ∘ T p) W.orientation := by
  let E : R ⊕ X ≃ ↥(R ∪ X) := Equiv.Finset.union R X hRX
  have h₂ := (FramedSurgery.isFramedSurgery_iff_isTubeSurgery (oN := W.orientation)
    (isFramedLinkTubes_circleTube hT (Subtype.val_injective.comp E.injective))).2
    (by simpa only [solidTorusCover_circleTube, comp_apply] using hW.reindex E)
  rw [show (fun i => T.circleTube ((Subtype.val ∘ E) i)) =
    Sum.elim (fun p : R => T.circleTube p) fun p : X => T.circleTube p from
    funext fun i => by cases i <;> rfl] at h₂
  obtain ⟨σ₂, ψ₂, g₂⟩ := h₂
  obtain ⟨σ, g⟩ := (FramedSurgery.exists_isFramedSurgeryGluing_iff
    (isFramedLinkTubes_circleTube hT Subtype.val_injective) M.orientation ψ).2
    ⟨ν, by simpa only [solidTorusCover_circleTube] using h⟩
  obtain ⟨θ, hθ⟩ := g.sublink g₂
  refine ⟨hθ.link, ?_⟩
  simp only [← solidTorusCover_circleTube]
  exact (FramedSurgery.isFramedSurgery_iff_isTubeSurgery hθ.link).1 ⟨_, _, hθ⟩

/-- **Surgery in stages.**  Surgery along some components of a link, and then along the images of
others, is surgery along all of them. -/
theorem isTubeSurgery_comp_iff (hT : T.PreservesOrientation Y.orientation) (hRX : Disjoint R X)
    (h : Clasper.IsFramedSurgery Y.orientation (fun p : R => T p) M.orientation ψ ν) :
    Clasper.IsTubeSurgery M.orientation (fun p : X => ψ ∘ T p) W.orientation ↔
      Clasper.IsTubeSurgery Y.orientation (fun p : ↥(R ∪ X) => T p) W.orientation := by
  refine ⟨fun hW => ?_, fun hW => (comp_tubes hT hRX h hW).2⟩
  obtain ⟨N, hN⟩ := exists_isTubeSurgery hT (R ∪ X)
  exact hN.congr_right ((comp_tubes hT hRX h hN).2.diffeomorphic hW)

/-- Surgery on the components outside `S` has a result, and the components in `S` have tubes in
it. -/
theorem exists_stage (hT : T.PreservesOrientation Y.orientation) (S : Finset (Fin n)) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (ψ : Y.carrier → M.carrier)
      (ν : ↥Sᶜ → ℝ × ℂ → M.carrier) (L' : Knot.Link (𝓡 3) M.carrier S.card) (T' : Knot.Tube L'),
      Clasper.IsFramedSurgery Y.orientation (fun p : ↥Sᶜ => T p) M.orientation ψ ν ∧
        ∀ i, T' i = ψ ∘ T (S.orderEmbOfFin rfl i) := by
  obtain ⟨M, hM⟩ := exists_isTubeSurgery hT Sᶜ
  have hl := isFramedLinkTubes_circleTube hT (e := fun p : ↥Sᶜ => (p : Fin n)) Subtype.val_injective
  obtain ⟨σ, ψ, g⟩ := (FramedSurgery.isFramedSurgery_iff_isTubeSurgery (oN := M.orientation) hl).2
    (by simpa only [solidTorusCover_circleTube] using hM)
  obtain ⟨ν, hν⟩ := (FramedSurgery.exists_isFramedSurgeryGluing_iff hl _ ψ).1 ⟨σ, g⟩
  simp only [solidTorusCover_circleTube] at hν
  obtain ⟨N, hN⟩ := exists_isTubeSurgery hT (Sᶜ ∪ S)
  have h := (comp_tubes hT disjoint_compl_left hν hN).1
  have h' : IsFramedLinkTubes M.orientation.toOther fun i : Fin S.card =>
      ψ ∘ T.circleTube (S.orderEmbOfFin rfl i) :=
    ⟨fun i => h.tube (S.orderIsoOfFin rfl i), fun i j hij =>
      h.disjoint ((S.orderIsoOfFin rfl).injective.ne hij), inferInstance⟩
  obtain ⟨L', T', -, hT', -⟩ := h'.exists_tube
  refine ⟨M, ψ, ν, L', T', hν, fun i => (hT' i).trans ?_⟩
  rw [← solidTorusCover_circleTube]
  rfl

end Stages

section Closure

variable {n : ℕ} {β : pureBraidGroup n} {φ : Fin n → ℤ} {w : List (Fin (n - 1) × Bool)}
  {C : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T₀ : Knot.Tube C.toLink}

/-- **The terms of the cut sum.**  Let `C` be a framed closure in the 3-sphere of a word of the pure
braid `β`, with a tube that has the numbers `φ` as framings. The class of the braid with the strands
in `U` cut is that of the homology sphere given by surgery on the other strands of `C`. -/
theorem closureClass_forgetStrands_eq_single_iff (hw : ofWord w = β)
    (hC : Braid.IsFramedClosure w C (ReshetikhinTuraev.Component.mk w))
    (hT : T₀.PreservesOrientation (Manifold.sphereOrientation 3))
    (hφ : ∀ p, T₀.HasFraming p (φ p)) (U : Finset (Fin n)) (c : Manifold3.HomologySphereClass) :
    closureClass (forgetStrands U β : BraidGroup n) (cutFraming φ U) =
        Finsupp.single (Manifold3.HomologySphereClass.otherEquiv c) 1 ↔
      IsSublinkSurgeryClass (M := KeptStrands.sphereThree) T₀ Uᶜ c := by
  obtain ⟨L₀, v, hv, g, hiso, hL, hg, -⟩ := hC.exists_isLabelledClosure
  obtain rfl : g = id := funext fun p => hC.bijective.1 (hg p)
  have h1 : Knot.Link.ofPeriodOne L₀.toPeriodOne (Equiv.refl _) = L₀ := Knot.Link.ext fun i t => by
    change L₀ i (2 * Real.pi * ((2 * Real.pi)⁻¹ * t)) = L₀ i t
    rw [mul_inv_cancel_left₀ (by positivity)]
  let G : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  have hCG : C.toLink.IsotopicB (KeptStrands.sphereLink G) := by
    rwa [show KeptStrands.sphereLink G = L₀.toSphere from congrArg Knot.Link.toSphere h1]
  have h2 := KeptStrands.isSublinkSurgeryClass_iff (β := (β : BraidGroup n)) (G := G) (f := id)
    (φ := cutFraming φ U) (hw ▸ hL) hCG T₀ hT Uᶜ (fun p hp =>
      ((T₀.hasFraming_iff_corePair hT p _).1 (hφ p)).trans
        (if_neg (Finset.mem_compl.1 hp)).symm) c
  rw [closureClass_forgetStrands_eq_keepClass U β (φ := cutFraming φ U) fun p hp =>
    .inl (if_pos hp)]
  exact (Iff.of_eq (congrArg (keepClass (β : BraidGroup n) (cutFraming φ U) · = _)
    (funext fun p => decide_eq_decide.2 Finset.mem_compl.symm))).trans h2.symm

/-- The term of the strands outside `U` is left out exactly when surgery on them gives no homology
sphere. -/
theorem closureClass_forgetStrands_eq_zero_iff (hw : ofWord w = β)
    (hC : Braid.IsFramedClosure w C (ReshetikhinTuraev.Component.mk w))
    (hT : T₀.PreservesOrientation (Manifold.sphereOrientation 3))
    (hφ : ∀ p, T₀.HasFraming p (φ p)) (U : Finset (Fin n)) :
    closureClass (forgetStrands U β : BraidGroup n) (cutFraming φ U) = 0 ↔
      ∀ c, ¬ IsSublinkSurgeryClass (M := KeptStrands.sphereThree) T₀ Uᶜ c := by
  simp only [← closureClass_forgetStrands_eq_single_iff hw hC hT hφ]
  refine ⟨fun h c hc => ?_, fun h => closureClass_of_not fun ⟨c, hc⟩ => ?_⟩
  · exact one_ne_zero (Finsupp.single_eq_zero.1 (hc.symm.trans h))
  · refine h (Manifold3.HomologySphereClass.otherEquiv.symm c) ?_
    rw [Equiv.apply_symm_apply, hc.closureClass_eq]

variable {S : Finset (Fin n)} {M : BordismB.ClosedOrientedManifold 3}
  {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier} {ν : ↥Sᶜ → ℝ × ℂ → M.carrier}
  {L : Knot.Link (𝓡 3) M.carrier S.card} {T : Knot.Tube L}

/-- The strands of `S` that are not in the set `X` of marked ones. -/
def unmarked (S : Finset (Fin n)) (X : Finset (Fin S.card)) : Finset (Fin n) :=
  S \ X.map (S.orderEmbOfFin rfl).toEmbedding

/-- In a manifold given by surgery on the strands outside `S`, surgery on the marked strands gives
the term of the cut sum in which the unmarked ones are cut. -/
theorem isSublinkSurgeryClass_iff (hw : ofWord w = β)
    (hC : Braid.IsFramedClosure w C (ReshetikhinTuraev.Component.mk w))
    (hT₀ : T₀.PreservesOrientation (Manifold.sphereOrientation 3))
    (hφ : ∀ p, T₀.HasFraming p (φ p))
    (hM : Clasper.IsFramedSurgery (Manifold.sphereOrientation 3) (fun p : ↥Sᶜ => T₀ p)
      M.orientation ψ ν) (hT : ∀ i, T i = ψ ∘ T₀ (S.orderEmbOfFin rfl i))
    (X : Finset (Fin S.card)) (c : Manifold3.HomologySphereClass) :
    IsSublinkSurgeryClass T X c ↔
      closureClass (forgetStrands (unmarked S X) β : BraidGroup n) (cutFraming φ (unmarked S X)) =
        Finsupp.single (Manifold3.HomologySphereClass.otherEquiv c) 1 := by
  rw [closureClass_forgetStrands_eq_single_iff hw hC hT₀ hφ]
  refine exists₂_congr fun W _ => and_congr_left' ?_
  have hX : Disjoint Sᶜ (X.map (S.orderEmbOfFin rfl).toEmbedding) := by
    rw [Finset.disjoint_left]
    rintro p hp hpX
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hpX
    exact Finset.mem_compl.1 hp (S.orderEmbOfFin_mem rfl i)
  rw [show (unmarked S X)ᶜ = Sᶜ ∪ X.map (S.orderEmbOfFin rfl).toEmbedding by
    simp [unmarked, Finset.sdiff_eq_inter_compl, Finset.compl_inter],
    ← isTubeSurgery_comp_iff (Y := KeptStrands.sphereThree) hT₀ hX hM,
    ← Clasper.isTubeSurgery_reindex_iff (X.equivMap (S.orderEmbOfFin rfl).toEmbedding)]
  simp only [hT]
  rfl

/-- Every set of strands in `S` is the set of the unmarked ones, for one set of marks. -/
theorem exists_unmarked_eq {U : Finset (Fin n)} (hU : U ⊆ S) : ∃ X, unmarked S X = U := by
  refine ⟨Finset.univ.filter fun i => S.orderEmbOfFin rfl i ∉ U, ?_⟩
  ext p
  simp only [unmarked, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨hp, hne⟩ => ?_, fun hp => ⟨hU hp, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := (Set.ext_iff.1 (S.range_orderEmbOfFin rfl) p).2 hp
    by_contra h
    exact hne ⟨i, h, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact hi hp

/-- A sum with signs over the sets of marks is one over the sets of unmarked strands. -/
theorem sum_unmarked (g : Finset (Fin n) → Canon.HomologySphereClass →₀ ℚ) :
    ∑ X : Finset (Fin S.card), (-1 : ℚ) ^ X.card • g (unmarked S X) =
      (-1 : ℚ) ^ S.card • ∑ U ∈ S.powerset, (-1 : ℚ) ^ U.card • g U := by
  have hinj : Injective (unmarked S) := fun X Y h => by
    have h' := Finset.sdiff_eq_sdiff_iff_inter_eq_inter.1 h
    rw [Finset.inter_eq_right.2, Finset.inter_eq_right.2] at h'
    · exact Finset.map_injective _ h'
    all_goals
      intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
      exact S.orderEmbOfFin_mem rfl i
  rw [Finset.smul_sum, show S.powerset = Finset.univ.image (unmarked S) from ?_,
    Finset.sum_image fun X _ Y _ h => hinj h]
  · refine Finset.sum_congr rfl fun X _ => ?_
    have hcard : (unmarked S X).card + X.card = S.card := by
      rw [unmarked, Finset.card_sdiff_of_subset fun p hp => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
        exact S.orderEmbOfFin_mem rfl i, Finset.card_map]
      exact Nat.sub_add_cancel (by simpa using Finset.card_le_univ X)
    rw [smul_smul, ← pow_add, show S.card + (unmarked S X).card =
      X.card + 2 * (unmarked S X).card by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · ext U
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨exists_unmarked_eq, fun ⟨X, h⟩ => h ▸ Finset.sdiff_subset⟩

/-- **The cut sum of a pure braid is an alternating sum of surgeries.**  Let `C` be a framed closure
in the 3-sphere of a word of the pure braid `β`, with a tube `T₀` that has the numbers `φ` as
framings. Let surgery on the strands outside `S` give the oriented manifold `M`, with the complement
of these strands carried over by `ψ`, and let `L` be the link in `M` whose tubes `T` are the images
of those of the strands in `S`. The official alternating sum of this framed link exists exactly when
every term of the cut sum is the class of a homology sphere, and then it is the cut sum times
`(-1) ^ #S`. -/
theorem isAlternatingSum_iff (hw : ofWord w = β)
    (hC : Braid.IsFramedClosure w C (ReshetikhinTuraev.Component.mk w))
    (hT₀ : T₀.PreservesOrientation (Manifold.sphereOrientation 3))
    (hφ : ∀ p, T₀.HasFraming p (φ p))
    (hM : Clasper.IsFramedSurgery (Manifold.sphereOrientation 3) (fun p : ↥Sᶜ => T₀ p)
      M.orientation ψ ν) (hT : ∀ i, T i = ψ ∘ T₀ (S.orderEmbOfFin rfl i))
    (x : Manifold3.HomologySphereClass →₀ ℚ) :
    HomologySphere.IsAlternatingSum ℚ T x ↔
      (∀ U ⊆ S, closureClass (forgetStrands U β : BraidGroup n) (cutFraming φ U) ≠ 0) ∧
        Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv x =
          (-1 : ℚ) ^ S.card • cutSum φ S β := by
  have key {c : Finset (Fin S.card) → Manifold3.HomologySphereClass}
      (hc : ∀ X, IsSublinkSurgeryClass T X (c X)) :
      Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv
        (∑ X : Finset (Fin S.card), (-1 : ℚ) ^ X.card • Finsupp.single (c X) 1) =
          (-1 : ℚ) ^ S.card • cutSum φ S β := by
    rw [cutSum, ← sum_unmarked fun U =>
      closureClass (forgetStrands U β : BraidGroup n) (cutFraming φ U), map_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [(isSublinkSurgeryClass_iff hw hC hT₀ hφ hM hT X _).1 (hc X)]
    simp
  constructor
  · rintro ⟨W, hW, h, rfl⟩
    have hc (X) : IsSublinkSurgeryClass T X (.mk (W X) (hW X)) := ⟨W X, hW X, h X, rfl⟩
    refine ⟨fun U hU => ?_, key hc⟩
    obtain ⟨X, rfl⟩ := exists_unmarked_eq hU
    rw [(isSublinkSurgeryClass_iff hw hC hT₀ hφ hM hT X _).1 (hc X)]
    simp
  · rintro ⟨h, hx⟩
    have hc (X : Finset (Fin S.card)) : ∃ c, IsSublinkSurgeryClass T X c := by
      by_contra! hc
      refine h (unmarked S X) Finset.sdiff_subset (closureClass_of_not fun ⟨c, h'⟩ => ?_)
      refine hc (Manifold3.HomologySphereClass.otherEquiv.symm c)
        ((isSublinkSurgeryClass_iff hw hC hT₀ hφ hM hT X _).2 ?_)
      rw [Equiv.apply_symm_apply, h'.closureClass_eq]
    choose c W hW hs hcW using hc
    obtain rfl : c = fun X => .mk (W X) (hW X) := funext hcW
    exact ⟨W, hW, hs, Finsupp.mapDomain_injective
      Manifold3.HomologySphereClass.otherEquiv.injective
        (hx.trans (key fun X => ⟨W X, hW X, hs X, rfl⟩).symm)⟩

/-- The closures, tubes and surgeries of the comparison exist for all words, numbers and sets of
strands. -/
theorem exists_closure (hw : ofWord w = β) (φ : Fin n → ℤ) (S : Finset (Fin n)) :
    ∃ (C : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (T₀ : Knot.Tube C.toLink) (M : BordismB.ClosedOrientedManifold 3)
      (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier)
      (ν : ↥Sᶜ → ℝ × ℂ → M.carrier) (L : Knot.Link (𝓡 3) M.carrier S.card) (T : Knot.Tube L),
      Braid.IsFramedClosure w C (ReshetikhinTuraev.Component.mk w) ∧
      T₀.PreservesOrientation (Manifold.sphereOrientation 3) ∧ (∀ p, T₀.HasFraming p (φ p)) ∧
      Clasper.IsFramedSurgery (Manifold.sphereOrientation 3) (fun p : ↥Sᶜ => T₀ p) M.orientation
        ψ ν ∧
      ∀ i, T i = ψ ∘ T₀ (S.orderEmbOfFin rfl i) := by
  have h1 : Braid.strandPerm w = 1 := by
    rw [← Braid.track_perm_eq_strandPerm]
    change (toPerm (ofWord w))⁻¹ = 1
    rw [hw, MonoidHom.mem_ker.1 β.2, inv_one]
  have hid (k : Fin n) : ∃! c : Fin n, (Braid.strandPerm w).SameCycle (id c) k := by simp [h1]
  let C : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
    ⟨(Braid.ClosedBraid.closedBraid w id hid).toSphere, fun c => ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w c) (ReshetikhinTuraev.Component.mk w c)⟩
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T₁, -⟩ := Knot.Tube.exists_isZeroFramed_sphere C.toLink
  obtain ⟨T₀, hz, ho, -⟩ :=
    T₁.exists_isZeroFramed_preservesOrientation (Manifold.sphereOrientation 3)
  have hT : (T₀.twist φ).PreservesOrientation (Manifold.sphereOrientation 3) := fun j =>
    (Knot.Tube.twist_preserves_iff φ).2 (ho j)
  obtain ⟨M, ψ, ν, L, T, hM, hL⟩ := exists_stage (Y := KeptStrands.sphereThree) hT S
  refine ⟨C, T₀.twist φ, M, ψ, ν, L, T,
    ⟨id, _, Braid.ClosedBraid.isClosedBraidFrom_closedBraid _ _ _, Knot.Link.IsotopicB.refl _,
      fun _ => rfl, fun _ => rfl⟩, hT, fun p => ?_, hM, hL⟩
  simpa using (T₀.hasFraming_twist_iff φ p 0).2 (T₀.isZeroFramed_iff_forall_hasFraming_zero.1 hz p)

end Closure

end Published2.Links.CutSum

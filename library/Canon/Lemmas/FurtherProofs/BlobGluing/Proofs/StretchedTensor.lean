/-
The blob complex of two manifolds with a cylinder between them as a tensor product.
-/
import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.CutLabels
import Canon.Lemmas.FurtherProofs.BlobGluing.SumCycles

/-!
# The blob complex of `M ∪ Y × [0, 1] ∪ M'` as a tensor product

The tensor product of the modules of blob complexes of `M` and of `M'` over the category of `Y` is
the homotopy colimit, over the finite sets of heights between `0` and `1`, of the sums of the tensor
products of the blob complexes of the parts between these heights.  These sums are the subcomplexes
of the chains on `M ∪ Y × [0, 1] ∪ M'` that split along the heights, so their homotopy colimit is
the blob complex of `M ∪ Y × [0, 1] ∪ M'`.

## Main results

* `FurtherProofs.BlobGluing.quasiIso_hocolimDesc_decompositionCocone`
* `FurtherProofs.BlobGluing.nonempty_homotopyEquiv_tensorProduct`
-/

open PLBlob SystemOfFields LocalRelations Set OneBall CategoryTheory MonoidalCategory Limits
  CutDiagram FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] {U : LocalRelations S K}

section Missing

variable {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {q : ℕ}
  {z : (U.blobComplex C).X (q + 1)}

theorem IsOnto.d_mem {N : ChainComplex (ModuleCat.{w} K) ℕ} {f : N ⟶ U.blobComplex C}
    {T : Set (Finset (Blob X) × S.Field X)} (hf : IsOnto f T)
    (hz : ∀ a, terms U C (q + 1) z a ≠ 0 → a ∈ T) :
    ∀ a, terms U C q ((U.blobComplex C).d (q + 1) q z) a ≠ 0 → a ∈ T := by
  obtain ⟨y, rfl⟩ := (hf.mem_range_iff _ z).2 hz
  exact (hf.mem_range_iff q _).1 ⟨_, congr($(f.comm (q + 1) q) y).symm⟩

/-- The boundary of a chain on blobs that miss an interval of levels. -/
theorem terms_d_eq_zero (h : X → ℝ)
    (hz : ∀ a, ¬MissesLevels (orderedBlob X) h a.1 → terms U C (q + 1) z a = 0) :
    ∀ a, ¬MissesLevels (orderedBlob X) h a.1 →
      terms U C q ((U.blobComplex C).d (q + 1) q z) a = 0 := fun a ha => by
  refine (terms_apply q _ a.1 a.2).trans ?_
  rw [← setDiff_chainsToSets]
  by_contra h0
  have h1 : setDiff K _ (chainsToSets U C (orderedBlob X) (q + 1) z) a.1 ≠ 0 := fun h1 =>
    h0 congr($h1 a.2)
  obtain ⟨B, b, -, hB, hab⟩ := exists_erase_of_setDiff_ne_zero h1
  refine hB (Finsupp.ext fun f => (terms_apply ..).symm.trans (hz (B, f) fun h' => ha ?_))
  exact hab ▸ h'.mono (B.erase_subset b)

end Missing

variable {M M' W : Manifold (n + 1)} {Y : Manifold n} {G : GluedAlong M M' Y W}
  {r : S.Field G.left.rest} {r' : S.Field G.right.rest} {d : S.Field Y.bdry}

variable (U) in
include U in
theorem cutUpper_cons (u : Cut d) (l : List (Cut d)) :
    cutUpper G r r' none (u :: l) = {c | ∃ b ∈ cutUpper G r r' (some u) l,
      ∃ a ∈ diagrams (rightConditions G.left r (.mk u.1.2.1) u.2),
        Glued (G.leftIncl rfl u.1.2.2.le) (G.rightIncl u.1.2.1.le rfl) a b c} :=
  Set.ext fun _ => ⟨fun ⟨b, hb, _, h⟩ => ⟨b, hb, h⟩,
    fun ⟨b, hb, h⟩ => ⟨b, hb, cutUpper_subset U _ l hb, h⟩⟩

variable (U) in
include U in
theorem cutUpper_some_cons {u v : Cut d} (huv : u.1 < v.1) (l : List (Cut d)) :
    cutUpper G r r' (some u) (v :: l) = {c | ∃ b ∈ cutUpper G r r' (some v) l,
      ∃ a ∈ diagrams (cylinderConditions (.mk huv) u.2 v.2),
        Glued (G.right.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left huv v.1.2.2))
          (G.right.collarIncl (hm := by exact .inr rfl) (hm' := .inr rfl)
            (subset_right huv v.1.2.2)) a b c} :=
  Set.ext fun _ => ⟨fun ⟨b, hb, _, _, h⟩ => ⟨b, hb, h⟩,
    fun ⟨b, hb, h⟩ => ⟨b, hb, cutUpper_subset U _ l hb, huv, h⟩⟩

variable {A : U.BlobCategory d} (R : A.RightModule G.left r) (L : A.LeftModule G.right r')

/-- The chains above a cut that are glued from chains on the parts between further cuts. -/
theorem isOnto_upperMap : ∀ (u : Cut d) (l : List (Cut d)) (h : (u :: l).Pairwise (·.1 < ·.1)),
    IsOnto (U := U) (X := UpperPart G (some u)) (C := upperConditions G r r' (some u))
      (upperMap (C := Ioo (0 : ℝ) 1)
        (H := fun u v h => (U.cylinderComplex d u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
        (E := fun u => (BlobCategory.leftComplex U d G.right r' u.2).obj (.mk u.1.2.2))
        (fun u v w h h' => A.comp u.2 v.2 w.2 h h')
        (fun u v h => L.act u.2 v.2 h v.1.2.2) u l [] h (List.nil_sublist l))
      (cutUpper G r r' (some u) l)
  | u, [], h => isOnto_id
  | u, v :: l, h => by
    have huv := (List.pairwise_cons.1 h).1 v List.mem_cons_self
    rw [cutUpper_some_cons U huv, upperMap]
    exact (isOnto_upperMap v l (List.pairwise_cons.1 h).2).gluingMap
      (L.isGluingMap_act u.2 v.2 huv v.1.2.2) (cutUpper_subset U _ l)

variable {m : ∀ u : Cut d, (BlobCategory.rightComplex U d G.left r u.2).obj (.mk u.1.2.1) ⊗
    (BlobCategory.leftComplex U d G.right r' u.2).obj (.mk u.1.2.2) ⟶
      U.blobComplex (G.stretchConditions r r' d)}
  (hm : ∀ u, U.IsGluingMap (G.leftIncl (J := .mk u.1.2.1) rfl u.1.2.2.le)
    (G.rightIncl (J := .mk u.1.2.2) u.1.2.1.le rfl) (m u))

include hm

/-- The chains that are glued from chains on the parts between cuts. -/
theorem isOnto_total : ∀ (l : List (Cut d)) (h : l.Pairwise (·.1 < ·.1)) (hne : l ≠ []),
    IsOnto (total (C := Ioo (0 : ℝ) 1)
      (H := fun u v h => (U.cylinderComplex d u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (E := fun u => (BlobCategory.leftComplex U d G.right r' u.2).obj (.mk u.1.2.2))
      (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => L.act u.2 v.2 h v.1.2.2) m l h hne)
      (cutUpper G r r' none l)
  | [], _, hne => absurd rfl hne
  | u :: l, h, _ => by
    rw [cutUpper_cons U]
    exact (isOnto_upperMap L u l h).gluingMap (hm u) (cutUpper_subset U _ l)

/-- The chains that are glued from chains on the parts between the cuts `x`, with any labels. -/
theorem isOnto_totalSum {x : Finset (Ioo (0 : ℝ) 1)} (hx : x.Nonempty) :
    IsOnto (totalSum (C := Ioo (0 : ℝ) 1)
      (H := fun u v h => (U.cylinderComplex d u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (E := fun u => (BlobCategory.leftComplex U d G.right r' u.2).obj (.mk u.1.2.2))
      (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => L.act u.2 v.2 h v.1.2.2) m x hx)
      {c | ∃ β : x → CutLabel d, c ∈ cutAt G r r' x β} :=
  have h (β : x → CutLabel d) := isOnto_total L hm _ (pairwise_labelled x β) (labelled_ne_nil hx β)
  have h' := sigmaDesc_range _ (terms_injective U _)
    (fun _ _ _ hβ hγ => eq_of_mem_cutAt U hβ (restricts_of_mem_cutAt U hγ))
    (fun β => (h β).injective) (fun β => (h β).mem_range_iff) fun _ z β hz =>
      exists_terms_cutAt z β hz
  ⟨h'.1, h'.2⟩

include L

/-- Relative cycles that are glued from chains on the parts between cuts. -/
theorem exists_sub_cutUpper {l : List (Cut d)} (h : l.Pairwise (·.1 < ·.1)) (hne : l ≠ []) {q : ℕ}
    {z : (U.blobComplex (G.stretchConditions r r' d)).X q}
    (hz : ∀ a, terms U (G.stretchConditions r r' d) q z a ≠ 0 → a ∈ cutUpper G r r' none l)
    (hdz : ∀ a, ¬MissesLevels (orderedBlob G.stretch) (fun x => (G.height x).1) a.1 →
      terms U (G.stretchConditions r r' d) (q - 1) ((U.blobComplex _).d q (q - 1) z) a = 0) :
    ∃ w, (∀ a, terms U (G.stretchConditions r r' d) (q + 1) w a ≠ 0 → a ∈ cutUpper G r r' none l) ∧
        ∀ a, ¬MissesLevels (orderedBlob G.stretch) (fun x => (G.height x).1) a.1 →
          terms U (G.stretchConditions r r' d) q (z - (U.blobComplex _).d (q + 1) q w) a = 0 := by
  obtain ⟨u, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [cutUpper_cons U] at hz ⊢
  have h1 : (0 : ℝ) < u.1 := u.1.2.1
  have h2 : (0 : ℝ) < 1 - u.1 := sub_pos.2 u.1.2.2
  let f₁ (x : G.left.collar (.mk u.1.2.1) 0 (.inl rfl)) : ℝ := (G.left.collarHeight x).1 / u.1
  let f₂ (y : G.right.collar (.mk u.1.2.2) 1 (.inr rfl)) : ℝ :=
    ((G.right.collarHeight (hm := .inr rfl) y).1 - u.1) / (1 - u.1)
  have hf₁ : Continuous f₁ :=
    (continuous_subtype_val.comp BoundaryPart.isPL_collarHeight.continuous).div_const _
  refine (isOnto_upperMap L u l h).exists_sub_gluingMap (hm u) (cutUpper_subset U _ l)
    (Q₁ := {a | MissesLevels (orderedBlob _) f₁ a.1}) {b | MissesLevels (orderedBlob _) f₂ b.1}
    (Q := {a | MissesLevels (orderedBlob _) (fun x => (G.height x).1) a.1})
    (fun a b c ⟨_, _, h⟩ => h.missesLevels_iff (f := fun x => (G.height x).1) (f₁ := f₁) (f₂ := f₂)
      h1 u.1.2.2 (fun x => (mul_div_cancel₀ _ h1.ne').symm) (fun y => ?_)
      (fun x => (div_le_one h1).2 (G.left.collarHeight x).2.2)
      fun y => div_nonneg (sub_nonneg.2 (G.right.collarHeight (hm := .inr rfl) y).2.1) h2.le)
    (fun p x hx => terms_d_eq_zero f₁ hx) (fun p x hx => exists_terms_sub hf₁ p x hx) hz hdz
  rw [mul_div_cancel₀ _ h2.ne', add_sub_cancel]
  rfl

theorem exists_sub_cutAt {x : Finset (Ioo (0 : ℝ) 1)} (hx : x.Nonempty) {q : ℕ}
    {z : (U.blobComplex (G.stretchConditions r r' d)).X q}
    (hz : ∀ a, terms U (G.stretchConditions r r' d) q z a ≠ 0 →
      ∃ β : x → CutLabel d, a ∈ cutAt G r r' x β)
    (hdz : ∀ a, ¬MissesLevels (orderedBlob G.stretch) (fun x => (G.height x).1) a.1 →
      terms U (G.stretchConditions r r' d) (q - 1) ((U.blobComplex _).d q (q - 1) z) a = 0) :
    ∃ w, (∀ a, terms U (G.stretchConditions r r' d) (q + 1) w a ≠ 0 →
      ∃ β : x → CutLabel d, a ∈ cutAt G r r' x β) ∧
        ∀ a, ¬MissesLevels (orderedBlob G.stretch) (fun x => (G.height x).1) a.1 →
          terms U (G.stretchConditions r r' d) q (z - (U.blobComplex _).d (q + 1) q w) a = 0 :=
  exists_sub_of_disjoint (terms_injective U _) (P := fun β => cutAt G r r' x β)
    (fun _ _ _ hβ hγ => eq_of_mem_cutAt U hβ (restricts_of_mem_cutAt U hγ))
    {a | MissesLevels (orderedBlob G.stretch) (fun x => (G.height x).1) a.1}
    (fun _ z β hz => exists_terms_cutAt z β hz)
    (fun β _ _ hz => (isOnto_total L hm _ (pairwise_labelled x β) (labelled_ne_nil hx β)).d_mem hz)
    (fun β _ _ hz hdz =>
      exists_sub_cutUpper L hm (pairwise_labelled x β) (labelled_ne_nil hx β) hz hdz) hz hdz

/-- **The tensor product** of the modules of blob complexes of `M` and `M'` is the blob complex of
`M ∪ Y × [0, 1] ∪ M'`, by gluing along the cuts. -/
theorem quasiIso_hocolimDesc_decompositionCocone (ht) :
    QuasiIso (hocolimDesc (decompositionCocone R.toRightModule L.toLeftModule m ht)) := by
  have := nonempty_Ioo_subtype (zero_lt_one' ℝ)
  refine quasiIso_hocolimDesc_of_isOnto
    (decompositionCocone R.toRightModule L.toLeftModule m ht).ι
    (P := fun x => {c | ∃ β : x → CutLabel d, c ∈ cutAt G r r' x β}) (fun c hc => ?_)
    (fun x => isOnto_totalSum L hm x.ofDual.2) (h := fun x => (G.height x).1)
    (continuous_subtype_val.comp G.isPL_height.continuous)
    (fun B hB => exists_eventually_cutAt U G hB)
    fun x hx q z hz hdz => exists_sub_cutAt L hm hx hz hdz
  obtain ⟨β, hβ⟩ := exists_labelled_eq (x := (∅ : Finset (Ioo (0 : ℝ) 1)))
    (l := ([] : List (Cut d))) (by simp)
  exact ⟨β, (congrArg (cutUpper G r r' none) hβ).ge hc⟩

omit hm

/-- The tensor product of the modules of blob complexes of `M` and `M'` is equivalent to the blob
complex of `M ∪ Y × [0, 1] ∪ M'`. -/
theorem nonempty_homotopyEquiv_tensorProduct :
    Nonempty (HomotopyEquiv (AInfinityCategory.tensorProduct R.toRightModule L.toLeftModule)
      (U.blobComplex (G.stretchConditions r r' d))) := by
  obtain ⟨m, hm, ht⟩ := exists_gluingMaps_stretch R L
  have := quasiIso_hocolimDesc_decompositionCocone R L hm ht
  exact (HomologicalComplex.nonempty_homotopyEquiv_of_quasiIso
    (hocolimDesc (decompositionCocone R.toRightModule L.toLeftModule m ht))).nonempty

end FurtherProofs.BlobGluing

end

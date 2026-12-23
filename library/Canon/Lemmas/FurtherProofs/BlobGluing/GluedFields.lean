/-
The fields of glued diagrams.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.FieldChains
import Canon.StatementNotions.PLBlobMaps

/-!
# The fields of glued diagrams

Over a field, a labelled diagram is a combination of fields.  Gluing and disjoint unions of diagrams
are the same operations on these combinations.

## Main results

* `FurtherProofs.BlobGluing.toFields_pushDiagrams`
* `FurtherProofs.BlobGluing.toFields_sumDiagrams`
-/

open PLBlob SystemOfFields CategoryTheory Opposite

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] {U : LocalRelations S K}
  {X Y Z W : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field Y.boundary)}
  {E : Set (S.Field Z.boundary)} {D : Set (S.Field W.boundary)}

theorem toFields_diagram_empty {x : S.Field X} {v} (hx : U.IsDiagram C ∅ x v) :
    toFields U C ∅ (U.diagram C ∅ x v) = Finsupp.single x 1 := by
  classical
  have h : fieldsOutside (outside ⟨x, hx.1⟩) = {x} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨hx.1, rfl⟩)
    rintro y ⟨hy, h⟩
    have h' := Quot.eqvGen_exact h
    suffices ∀ a b : CutField C ∅, Relation.EqvGen _ a b → a = b from
      congrArg Subtype.val (this _ _ h')
    intro a b hab
    induction hab with
    | rel a b hab => exact absurd hab.choose.2.1 (Finset.notMem_empty _)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  ext y
  rw [toFields_diagram ∅ hx, h, Finsupp.single_apply]
  refine if_congr (Set.mem_singleton_iff.trans eq_comm) ?_ rfl
  have : IsEmpty (Twig (∅ : Finset (Blob X))) := ⟨fun t => Finset.notMem_empty _ t.2.1⟩
  exact Fintype.prod_empty _

section Push

variable (h : GluingSequence Z W) (hD : ∀ x, S.bd x ∈ E → ∃ w, S.Splits h w x ∧ S.bd w ∈ D)

theorem toFields_pushDiagrams_eq (Q : Finset (Blob Z)) (y : (U.labels E).obj (op Q)) :
    toFields U D _ (U.pushDiagrams h hD Q y) = toFields U D _ (U.pushDiagrams h hD ∅
      (SignedTuples.res (U.labels E) (Finset.empty_subset Q) y)) :=
  (toFields_res _ _).symm.trans
    (congrArg (toFields U D _) (U.pushDiagrams_res h hD (Finset.empty_subset Q) y).symm)

theorem toFields_pushDiagrams_single {x : S.Field Z} {v} (hx : U.IsDiagram E ∅ x v) {w : S.Field W}
    (hw : S.Splits h w x) : toFields U D _ (U.pushDiagrams h hD ∅ (U.diagram E ∅ x v)) =
      Finsupp.single w 1 := by
  obtain ⟨w', hw', hbd⟩ := hD x hx.1.2
  obtain rfl := hw.eq hw'
  refine (congrArg _ (U.isPush_pushDiagrams h hD ∅ x v w hx hw)).trans (toFields_diagram_empty
    ⟨⟨hx.1.1.push hw fun b hb => absurd hb (Finset.notMem_empty b), hbd⟩,
      fun t ht => absurd ht.1 (Finset.notMem_empty t)⟩)

/-- The combination of fields of a glued diagram. -/
theorem toFields_pushDiagrams {Q : Finset (Blob Z)} (y : (U.labels E).obj (op Q)) {x : S.Field Z}
    {w : S.Field W} (hw : S.Splits h w x) :
    toFields U D _ (U.pushDiagrams h hD Q y) w = toFields U E Q y x := by
  rw [toFields_pushDiagrams_eq h hD, ← toFields_res (Finset.empty_subset Q) y]
  generalize SignedTuples.res (U.labels E) (Finset.empty_subset Q) y = y
  suffices key : Finsupp.lapply w ∘ₗ toFields U D _ ∘ₗ U.pushDiagrams h hD ∅ =
      Finsupp.lapply x ∘ₗ toFields U E ∅ from congr($key y)
  refine LocalRelations.labels_hom_ext fun x' v hx' => ?_
  obtain ⟨w', hw', hbd⟩ := hD x' hx'.1.2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toFields_pushDiagrams_single h hD hx' hw',
    LinearMap.comp_apply, toFields_diagram_empty hx']
  classical
  simp only [Finsupp.lapply_apply, Finsupp.single_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl
    exact S.restricts_unique hw'.restricts_proj hw.restricts_proj
  · rintro rfl
    exact hw'.eq hw

/-- The fields of a glued diagram are glued. -/
theorem exists_splits_of_toFields_ne_zero {Q : Finset (Blob Z)} {y : (U.labels E).obj (op Q)}
    {w : S.Field W} (hne : toFields U D _ (U.pushDiagrams h hD Q y) w ≠ 0) :
    ∃ x, S.Splits h w x := by
  by_contra hw
  refine hne ?_
  rw [toFields_pushDiagrams_eq h hD]
  generalize SignedTuples.res (U.labels E) (Finset.empty_subset Q) y = y
  suffices key : Finsupp.lapply w ∘ₗ toFields U D _ ∘ₗ U.pushDiagrams h hD ∅ = 0 from congr($key y)
  refine LocalRelations.labels_hom_ext fun x v hx => ?_
  obtain ⟨w', hw', hbd⟩ := hD x hx.1.2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toFields_pushDiagrams_single h hD hx hw']
  exact Finsupp.single_eq_of_ne fun h => hw ⟨x, h ▸ hw'⟩

end Push

section Sum

variable {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
  (hE : ∀ x y z, S.Restricts i z x → S.Restricts j z y → S.bd x ∈ C → S.bd y ∈ C' → S.bd z ∈ E)
include hE

/-- The combination of fields of a disjoint union of diagrams. -/
theorem toFields_sumDiagrams {Q : Finset (Blob X)} {Q' : Finset (Blob Y)}
    (a : (U.labels C).obj (op Q)) (b : (U.labels C').obj (op Q')) {z : S.Field Z} {x : S.Field X}
    {y : S.Field Y} (hx : S.Restricts i z x) (hy : S.Restricts j z y) :
    toFields U E _ (U.sumDiagrams h hE Q Q' a b) z = toFields U C Q a x * toFields U C' Q' b y := by
  have h1 : toFields U E _ (U.sumDiagrams h hE Q Q' a b) = toFields U E _ (U.sumDiagrams h hE ∅ ∅
      (SignedTuples.res (U.labels C) (Finset.empty_subset Q) a)
      (SignedTuples.res (U.labels C') (Finset.empty_subset Q') b)) :=
    (toFields_res _ _).symm.trans (congrArg (toFields U E _) (U.sumDiagrams_res h hE
      (Finset.empty_subset Q) (Finset.empty_subset Q') a b).symm)
  rw [h1, ← toFields_res (Finset.empty_subset Q) a, ← toFields_res (Finset.empty_subset Q') b]
  generalize SignedTuples.res (U.labels C) (Finset.empty_subset Q) a = a
  generalize SignedTuples.res (U.labels C') (Finset.empty_subset Q') b = b
  suffices key : (U.sumDiagrams h hE ∅ ∅).compr₂ (Finsupp.lapply z ∘ₗ toFields U E _) =
      (LinearMap.mul K K).compl₁₂ (Finsupp.lapply x ∘ₗ toFields U C ∅)
        (Finsupp.lapply y ∘ₗ toFields U C' ∅) from congr($key a b)
  refine LocalRelations.labels_hom_ext fun x' v hx' =>
    LocalRelations.labels_hom_ext fun y' v' hy' => ?_
  obtain ⟨z', hzx, hzy⟩ := S.exists_sum h x' y'
  have hQ : ∀ b : Blob Z, b ∉ SignedTuples.join (Blob.sumEmb h) ∅ ∅ := fun b hb =>
    Finset.notMem_empty b hb
  have h2 : toFields U E _ (U.sumDiagrams h hE ∅ ∅ (U.diagram C ∅ x' v) (U.diagram C' ∅ y' v')) =
      Finsupp.single z' 1 :=
    (congrArg _ (U.isUnion_sumDiagrams h hE ∅ ∅ x' v y' v' z' hx' hy' hzx hzy)).trans
      (toFields_diagram_empty ⟨⟨hx'.1.1.sum h hy'.1.1 hzx hzy fun b hb => absurd hb (hQ b),
        hE x' y' z' hzx hzy hx'.1.2 hy'.1.2⟩, fun t ht => absurd ht.1 (hQ t)⟩)
  rw [LinearMap.compr₂_apply, LinearMap.comp_apply, h2, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, toFields_diagram_empty hx',
    toFields_diagram_empty hy', LinearMap.mul_apply']
  classical
  simp only [Finsupp.lapply_apply, Finsupp.single_apply]
  have h3 : z' = z ↔ x' = x ∧ y' = y := by
    constructor
    · rintro rfl
      exact ⟨S.restricts_unique hzx hx, S.restricts_unique hzy hy⟩
    · rintro ⟨rfl, rfl⟩
      exact S.eq_of_restricts_summands h hzx hzy hx hy
  by_cases h4 : x' = x <;> by_cases h5 : y' = y <;> simp [h3, h4, h5]

end Sum

end FurtherProofs.BlobGluing

end

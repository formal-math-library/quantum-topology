/-
Cohomology classes on a space glued from compact spaces along homeomorphisms.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Integral
import Canon.Lemmas.SingularCohomology.DisjointUnion
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Vanishing

/-!
# Classes on a glued space

A space `F` is covered by the images of open maps `q i : M i → F`, and two points of the `M i` have
the same image exactly when one of some homeomorphisms carries one to the other.  If classes descend
to the images of the single maps, then families of classes on the `M i` that these homeomorphisms
respect are classes on `F`.

## Main results

* `GromovWitten.FixedMaps.existsUnique_pullback_subtypeVal`: disjoint unions.
* `GromovWitten.FixedMaps.existsUnique_pullback_of_homeomorph`
-/

open AlgebraicTopology Function Set Topology

universe u

noncomputable section

namespace GromovWitten.FixedMaps

/-- A class on a disjoint union of finitely many spaces is given by its restrictions to these. -/
theorem existsUnique_pullback_sigmaMk {ι : Type u} [Finite ι] {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] (c : ∀ i, ComplexCohomology (Y i)) :
    ∃! a : ComplexCohomology (Σ i, Y i), ∀ i, ComplexCohomology.pullback (.sigmaMk i) a = c i := by
  classical
  choose a ha hu using fun n => singularCohomologyB.existsUnique_map_sigmaMk fun i => c i n
  have := Fintype.ofFinite ι
  let s : Finset ℕ := Finset.univ.biUnion fun i => DFinsupp.support (c i)
  have h0 n (hn : n ∉ s) : a n = 0 := (hu n 0 fun i => by
    rw [map_zero]
    by_contra h
    exact hn (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ i, DFinsupp.mem_support_iff.2 (Ne.symm h)⟩)).symm
  have h1 n : (DFinsupp.mk s fun n => a n : ComplexCohomology (Σ i, Y i)) n = a n := by
    rw [DFinsupp.mk_apply]
    split_ifs with hn
    exacts [rfl, (h0 n hn).symm]
  refine ⟨DFinsupp.mk s fun n => a n, fun i => DFinsupp.ext fun n => ?_,
    fun b hb => DFinsupp.ext fun n => ?_⟩
  · rw [StableMappingClass.ComplexCohomology.pullback_apply, h1, ha]
  · rw [h1]
    exact hu n _ fun i => by rw [← StableMappingClass.ComplexCohomology.pullback_apply, hb]

/-- Pulling back along a homeomorphism and its inverse. -/
theorem pullback_symm_pullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (H : X ≃ₜ Y)
    (a : ComplexCohomology Y) :
    ComplexCohomology.pullback (H.symm : C(Y, X)) (ComplexCohomology.pullback (H : C(X, Y)) a) =
      a := by
  refine (singularCohomologyRingMap_map ℂ _ _ a).trans ?_
  rw [show (H : C(X, Y)).comp (H.symm : C(Y, X)) = .id Y from
    ContinuousMap.ext H.apply_symm_apply, singularCohomologyRingMap_id]
  rfl

/-- A class on a space that is a disjoint union of finitely many open sets is given by its
restrictions to these sets. -/
theorem existsUnique_pullback_subtypeVal {ι : Type} [Finite ι] {X : Type u} [TopologicalSpace X]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hx : ∀ x, ∃! i, x ∈ U i)
    (c : ∀ i, ComplexCohomology (U i)) : ∃! a : ComplexCohomology X,
      ∀ i, ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩ a = c i := by
  obtain ⟨H, hH⟩ : ∃ H : (Σ i : ULift.{u} ι, U i.down) ≃ₜ X, ∀ p, H p = p.2 := by
    let f : (Σ i : ULift.{u} ι, U i.down) → X := fun p => p.2
    have hf : Bijective f := by
      refine ⟨?_, fun x => ?_⟩
      · rintro ⟨⟨i⟩, x⟩ ⟨⟨j⟩, y⟩ (h : (x : X) = y)
        obtain rfl := (hx x).unique x.2 (h ▸ y.2)
        obtain rfl := Subtype.ext h
        rfl
      · obtain ⟨i, hi, -⟩ := hx x
        exact ⟨⟨⟨i⟩, x, hi⟩, rfl⟩
    exact ⟨(Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen
      (continuous_sigma fun i => continuous_subtype_val)
      (isOpenMap_sigma.2 fun i => (hU i.down).isOpenMap_subtype_val), fun p => rfl⟩
  have h1 (i : ULift.{u} ι) (b : ComplexCohomology X) : ComplexCohomology.pullback
      (ContinuousMap.sigmaMk (X := fun i : ULift.{u} ι => U i.down) i)
        (ComplexCohomology.pullback (H : C(Σ i : ULift.{u} ι, U i.down, X)) b) =
        ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩ b := by
    rw [singularCohomologyRingMap_map]
    exact congrArg (ComplexCohomology.pullback · b) (ContinuousMap.ext fun x => hH ⟨i, x⟩)
  obtain ⟨a, ha, hu⟩ := existsUnique_pullback_sigmaMk fun i : ULift.{u} ι => c i.down
  refine ⟨ComplexCohomology.pullback (H.symm : C(X, Σ i : ULift.{u} ι, U i.down)) a, fun i => ?_,
    fun b hb => ?_⟩
  · rw [← h1 ⟨i⟩]
    exact (congrArg _ (pullback_symm_pullback H.symm a)).trans (ha ⟨i⟩)
  · rw [← hu (ComplexCohomology.pullback (H : C(Σ i : ULift.{u} ι, U i.down, X)) b)
      fun i => (h1 i b).trans (hb i.down), pullback_symm_pullback]

/-- A map onto its range. -/
def rangeMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (q : C(X, Y)) :
    C(X, range q) :=
  ⟨rangeFactorization q, q.continuous.subtype_mk _⟩

variable {I : Type} [Finite I] {F : Type u} {M : I → Type u} [∀ i, TopologicalSpace (M i)]
  [TopologicalSpace F] {q : ∀ i, C(M i, F)} {S : ∀ i j, Set (M i ≃ₜ M j)}

/-- **Classes on a glued space** are the families of classes that the homeomorphisms respect, if
this holds for the image of every single map. -/
theorem existsUnique_pullback_of_homeomorph (hq : ∀ i, IsOpenMap (q i))
    (hsurj : ∀ p, ∃ i x, q i x = p) (h : ∀ i j x y, q i x = q j y ↔ ∃ e ∈ S i j, e x = y)
    (hinj : ∀ i, Injective (ComplexCohomology.pullback (rangeMap (q i))))
    (hex : ∀ i a, (∀ e ∈ S i i, ComplexCohomology.pullback (e : C(M i, M i)) a = a) →
      ∃ b, ComplexCohomology.pullback (rangeMap (q i)) b = a)
    {c : ∀ i, ComplexCohomology (M i)}
    (hc : ∀ i j, ∀ e ∈ S i j, ComplexCohomology.pullback (e : C(M i, M j)) (c j) = c i) :
    ∃! a : ComplexCohomology F, ∀ i, ComplexCohomology.pullback (q i) a = c i := by
  have h1 {i j} {e : M i ≃ₜ M j} (he : e ∈ S i j) : (q j).comp (e : C(M i, M j)) = q i :=
    ContinuousMap.ext fun x => ((h ..).2 ⟨e, he, rfl⟩).symm
  have h2 {i j x} (hi : x ∈ range (q i)) (hj : x ∈ range (q j)) : range (q i) = range (q j) := by
    obtain ⟨y, rfl⟩ := hi
    obtain ⟨z, hz⟩ := hj
    obtain ⟨e, he, -⟩ := (h ..).1 hz.symm
    rw [← h1 he]
    exact e.surjective.range_comp (q j)
  let ι := Quotient (Setoid.ker fun i => range (q i))
  have hout (i : I) : range (q (Quotient.mk _ i : ι).out) = range (q i) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk _ i : ι))
  choose b hb using fun k : ι => hex k.out (c k.out) fun e he => hc _ _ e he
  obtain ⟨a, ha, hu⟩ := existsUnique_pullback_subtypeVal (U := fun k : ι => range (q k.out))
    (fun k => (hq _).isOpen_range) (fun x => by
      obtain ⟨i, y, rfl⟩ := hsurj x
      refine ⟨Quotient.mk _ i, (hout i).ge (mem_range_self y), fun k hk => ?_⟩
      rw [← Quotient.out_eq k]
      exact Quotient.sound (h2 hk (mem_range_self y))) b
  have h3 (i) (a : ComplexCohomology F) : ComplexCohomology.pullback (rangeMap (q i))
      (ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩ a) =
        ComplexCohomology.pullback (q i) a :=
    singularCohomologyRingMap_map ℂ _ _ a
  refine ⟨a, fun i => ?_, fun a' ha' => hu a' fun k => hinj _ ?_⟩
  · rcases isEmpty_or_nonempty (M i) with hM | ⟨⟨x⟩⟩
    · have := FurtherTheory.DeligneMumford.subsingleton_cohomology_of_isEmpty (X := M i)
      exact Subsingleton.elim _ _
    · obtain ⟨z, hz⟩ := (hout i).ge (mem_range_self x)
      obtain ⟨e, he, -⟩ := (h ..).1 hz.symm
      rw [← h1 he, ← singularCohomologyRingMap_map, ← h3, ha, hb, hc _ _ _ he]
  · rw [hb, h3, ha']

end GromovWitten.FixedMaps

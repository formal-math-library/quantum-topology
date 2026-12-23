/-
Coherent orientations over four-manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Cuts
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Signs

/-!
# Coherent signs over manifolds and orbifolds

If an orbifold of dimension four with a bundle and its ends are a manifold with a bundle and its
ends, then coherent orientations over the manifold are coherent over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.plainSigns`: orientations over a cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPlain.signs`: orientations for all limits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPlain.isCoherent_signs`: **coherent
  orientations.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm Pieces carried)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M 4} {S : InstantonKnot.MetricFrame I M 4} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} (h : F.toMetricBundle.IsPlain G.toMetricBundle)
  {κ : Type*} {N₀ : κ → InstantonKnot.SliceDatum J} {ε : κ → ℝ}

attribute [local instance] plainSpace

/-- The bundle over a cylinder. -/
theorem isPlain_cylinderBundle {N : InstantonKnot.SliceDatum J} :
    (plainSlice N).bundle.cylinder.toMetricBundle.IsPlain N.bundle.cylinder.toMetricBundle :=
  isPlain_plainSlice.cylinder

section Pieces

variable {W : F.Ends (fun k => plainSlice (N₀ k)) ε} {W₀ : G.Ends N₀ ε} (hW : W.IsPlain W₀)
include hW

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem lateTimeOn_eq (k : κ) :
    InstantonKnot.lateTimeOn W₀.time (fun k => (W₀.toEnd k).toEnd) {k} =
      lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} := by
  have h1 : (W.endAt k).map = (W₀.endAt k).map := eq_of_heq (hW.map_heq k)
  funext x
  by_cases hx : x ∈ (W.endAt k).map.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = x :=
      ⟨_, (W.endAt k).map.map_target hx, (W.endAt k).map.right_inv hx⟩
    refine Eq.trans ?_ (W.isEndSystem.lateTimeOn_map (S := {k}) rfl hp).symm
    rw [h1] at hp ⊢
    exact W₀.isEndSystem.lateTimeOn_map (S := {k}) rfl hp
  · rw [lateTimeOn, InstantonKnot.lateTimeOn, indicator_of_notMem, indicator_of_notMem]
    · rwa [biUnion_singleton]
    · rw [h1] at hx
      rwa [biUnion_singleton]

/-- **The ends are cut** at the same places. -/
private theorem isCarried_pieces (k : κ) (r : Ioi (0 : ℝ)) :
    (W.pieces k r).IsCarried (W₀.pieces k r) h.formJets h.formLp
      (h.formJets.prodCongr isPlain_cylinderBundle.formJets)
      (h.formLp.prodCongr isPlain_cylinderBundle.formLp) := by
  have h1 : (W.endAt k).map = (W₀.endAt k).map := eq_of_heq (hW.map_heq k)
  have h2 := lateTimeOn_eq hW k
  refine h.imaginaryForms.isCarried_pieces h.imaginaryForms
    (isPlain_cylinderBundle (N := N₀ k)).imaginaryForms (X := W.isEndSystem.neck k r.2)
    (Y := W₀.isEndSystem.neck k r.2) h2 rfl ?_ ?_ ?_ (ImaginaryForm 4) _ _ _ _
  · have h3 {s t : Set M} (hs : IsOpen s) (ht : IsOpen t) (hst : s = t) :
        OpenPartialHomeomorph.ofSet s hs = .ofSet t ht := by
      subst hst
      rfl
    exact h3 _ _ (congrArg (fun f : M → ℝ => {x | f x < 2 * (r : ℝ)}) h2)
  · exact congrArg (fun e : OpenPartialHomeomorph (ℝ × (N₀ k).Slice) M =>
      ((InstantonKnot.translate (N₀ k).Slice (ε k * (2 * r + 3))).trans e).restrOpen
        {p | -ε k * p.1 < 2 * r} (isOpen_lt (by fun_prop) continuous_const)) h1.symm
  · exact funext fun x => congrArg (· - (r : ℝ)) (congrFun h2 x)

private theorem isCarried_piecesSwap (k : κ) (r : Ioi (0 : ℝ)) :
    (W.piecesSwap k r).IsCarried (W₀.piecesSwap k r) h.formJets h.formLp
      (isPlain_cylinderBundle.formJets.prodCongr h.formJets)
      (isPlain_cylinderBundle.formLp.prodCongr h.formLp) := by
  have h1 : W₀.piecesSwap k r = (W₀.pieces k r).swap := W₀.isEndSystem.piecesSwap_eq _ _ _ r
  have h2 : W.piecesSwap k r = (W.pieces k r).swap := W.isEndSystem.piecesSwap_eq _ _ _ r
  exact (congrArg₂ (fun P P' => Pieces.IsCarried P P' h.formJets h.formLp _ _) h2 h1).mpr
    (isCarried_pieces h hW k r).swap

end Pieces

variable {N : κ → SliceDatum J} {W : F.Ends N ε} {W₀ : G.Ends N₀ ε} (hW : W.IsPlain W₀)
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Q : Family F Λ}
  {P : InstantonKnot.Family G Λ}
  (hQ : (Q.problem fun _ _ => ()).IsPlain (P.problem fun _ _ => ()))

namespace QuaternionBundle.Ends.IsPlain

/-- **Orientations for all limits** over the manifold as ones over the orbifold. -/
def signs (o : ∀ x, P.Signs (W₀.withLimits x)) (x : ∀ k, (N k).CriticalClass) :
    Q.Signs (W.withLimits x) :=
  hQ.signs h (fun _ hz => (hW.withLimits_eq h x).subset hz) (o fun k => (hW.classes k).symm (x k))

variable {B : ∀ k, {B // (N k).term.IsCritical B}} {B' : ∀ k, {B // (N₀ k).term.IsCritical B}}

omit [T2Space M] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
include h in
private theorem near_subset (hB : ∀ k, (hW.critical k).symm (B k) = B' k) (U : Set Λ) :
    {z : Λ × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ W.near B} ⊆ {z | z.1 ∈ U ∧ z.2 ∈ W₀.near B'} :=
  fun _ hz => ⟨hz.1, funext hB ▸ (hW.near_eq h B).subset hz.2⟩

omit [T2Space M] in
/-- The signs at the connections near given ones. -/
private theorem sign_nearSigns (hB : ∀ k, (hW.critical k).symm (B k) = B' k) {U : Set Λ}
    {o : ∀ x, P.Signs (W₀.withLimits x)}
    (z : T.FieldSpace {z : Λ × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ W.near B}) {p q : ℕ}
    (L : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)) :
    (W.nearSigns (hW.signs h hQ o) U B).sign z L = (W₀.nearSigns o U B').sign
      (h.fields (hW.near_subset h hB U) z) (carried h.formJets h.formLp L) := by
  have key {x y : ∀ k, (N₀ k).CriticalClass} (hxy : x = y) {w : Λ × (M → FormSpace)}
      (hx : w.2 ∈ W₀.withLimits x) (hy : w.2 ∈ W₀.withLimits y) :
      (o x).sign ⟨w, hx⟩ (carried h.formJets h.formLp L) =
        (o y).sign ⟨w, hy⟩ (carried h.formJets h.formLp L) := by
    subst hxy
    rfl
  exact key (funext fun k => (hW.mk_critical_symm k (B k)).symm.trans
    (congrArg (Quotient.mk _) (hB k))) _ _

end QuaternionBundle.Ends.IsPlain

/-- **Orientations over a cylinder** as ones over the cylinder of the orbifold. -/
def plainSigns {N : InstantonKnot.SliceDatum J} (o : N.Signs) : (plainSlice N).Signs :=
  (SliceDatum.isPlain_cylinder N).signs isPlain_cylinderBundle isPlain_sliceFamily o

/-- The same for a slice which is equal to the closed three-manifold. -/
def plainSignsOf {N : InstantonKnot.SliceDatum J} {N' : SliceDatum J} (h : plainSlice N = N')
    (o : N.Signs) : N'.Signs := h ▸ plainSigns o

/-- The signs on a cylinder near given limits. -/
private theorem isPullback_plainSigns {N : InstantonKnot.SliceDatum J} (o : N.Signs)
    {B : ∀ k, {B // (Sum.elim (fun _ : Fin 1 => plainSlice N) (fun _ : Fin 1 => plainSlice N)
      k).term.IsCritical B}}
    {B' : ∀ k, {B // (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).term.IsCritical B}}
    (hB : ∀ k, ((SliceDatum.isPlain_cylinder N).critical k).symm (B k) = B' k) :
    InstantonKnot.Orientation.IsPullback ((plainSlice N).cylinder.nearSigns (plainSigns o) univ B)
      (N.cylinder.nearSigns o univ B') (isPlain_cylinderBundle.fields
        ((SliceDatum.isPlain_cylinder N).near_subset isPlain_cylinderBundle hB univ))
      isPlain_cylinderBundle.formJets isPlain_cylinderBundle.formLp :=
  ⟨fun _ => isPlain_sliceFamily.fieldOperator_apply isPlain_cylinderBundle, fun _ _ =>
    (SliceDatum.isPlain_cylinder N).sign_nearSigns isPlain_cylinderBundle isPlain_sliceFamily hB
      _ _⟩

open Classical in
/-- **Coherent orientations** over the manifold are coherent over the orbifold. -/
theorem QuaternionBundle.Ends.IsPlain.isCoherent_signs {r : κ → ℕ}
    {d : ∀ k, (N₀ k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N₀ k).Signs}
    {o : ∀ x, P.Signs (W₀.withLimits x)} (ho : W₀.IsCoherent r d o₀ P o) :
    W.IsCoherent r (fun k s => d k ((hW.classes k).symm s))
      (fun k => plainSignsOf (hW.slice_eq k) (o₀ k)) Q (hW.signs h hQ o) := by
  obtain rfl : (fun k => plainSlice (N₀ k)) = N := funext hW.slice_eq
  have h1 {B : ∀ k, {B // (plainSlice (N₀ k)).term.IsCritical B}} {k : κ}
      (C : {B // (plainSlice (N₀ k)).term.IsCritical B}) (j : κ) :
      (hW.critical j).symm (update B k C j) =
        update (fun j => (hW.critical j).symm (B j)) k ((hW.critical k).symm C) j :=
    apply_update (fun j => (hW.critical j).symm) B k C j
  refine ⟨fun x => hQ.isInvariant_signs h _ (ho.isInvariant _), fun l B k C hk => ?_,
    fun l B k C hk => ?_⟩
  · obtain ⟨U, hU, hg⟩ := ho.incoming l (fun j => (hW.critical j).symm (B j))
      ((hW.critical k).symm C) hk
    have h2 := isPullback_plainSigns (o₀ k) (B := fun | .inl _ => C | .inr _ => B k)
      (B' := fun | .inl _ => (hW.critical k).symm C | .inr _ => (hW.critical k).symm (B k))
        (Sum.rec (fun _ => rfl) fun _ => rfl)
    exact ⟨U, hU, hg.of_isPullback (.of_forall fun r => isCarried_pieces h hW k r)
      (e := h.fields (hW.near_subset h (h1 C) U)) (fun z => hQ.fieldOperator_apply h)
        (fun z _ _ => hW.sign_nearSigns h hQ (h1 C) z)
          (e₁ := h.fields (hW.near_subset h (fun _ => rfl) U))
            ⟨fun z => hQ.fieldOperator_apply h, fun _ _ =>
              hW.sign_nearSigns h hQ (fun _ => rfl) _ _⟩ h2⟩
  · obtain ⟨U, hU, hg⟩ := ho.outgoing l (fun j => (hW.critical j).symm (B j))
      ((hW.critical k).symm C) hk
    have h2 := isPullback_plainSigns (o₀ k) (B := fun | .inl _ => B k | .inr _ => C)
      (B' := fun | .inl _ => (hW.critical k).symm (B k) | .inr _ => (hW.critical k).symm C)
        (Sum.rec (fun _ => rfl) fun _ => rfl)
    exact ⟨U, hU, hg.of_isPullback (.of_forall fun r => isCarried_piecesSwap h hW k r)
      (e := h.fields (hW.near_subset h (h1 C) U)) (fun z => hQ.fieldOperator_apply h)
        (fun z _ _ => hW.sign_nearSigns h hQ (h1 C) z) h2
          (e₂ := h.fields (hW.near_subset h (fun _ => rfl) U))
            ⟨fun z => hQ.fieldOperator_apply h, fun _ _ =>
              hW.sign_nearSigns h hQ (fun _ => rfl) _ _⟩⟩

end FurtherProofs.Orbifold

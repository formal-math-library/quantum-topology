/-
The index of a triangle on the sum with a handle from that on the old surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Transport
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleSplit
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Jumps
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.OldPiece

/-!
# The index on the sum

Let data of pushes and sections on the old surface and on the sum agree through the old piece
along the old circles, keep old and new circles apart, and have zeros that differ by the eight of
the neck.  If a class of triangles of the sum has as domain the glued one, up to a constant, and
as angles those of a class of the old triple with those of a handle appended, then four times its
index exceeds that of the old class by the value of the handle, which knows neither of the old
class nor of the order of the last two old families.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsHandleData`: the data on the two surfaces.
* `FloerTheory.AbsoluteGrading.handleValue`: the value of the handle.

## Main results

* `FloerTheory.AbsoluteGrading.IsHandleData.swap`: the last two old families interchanged.
* `FloerTheory.AbsoluteGrading.IsHandleData.four_mul_shiftedIndex`: the index on the sum.
-/

open Set Metric Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment FloerAnalysis.Stab HeegaardFloer HeegaardFloer.ModelDisk
  HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}
  {I : IndexData D.Surface} {W : Set D.Surface} {I' : IndexData (ModelSurface C)}
  {W' : Set (ModelSurface C)}

/-- Data on the old surface and on the sum that agree through the old piece along the old circles,
with every crossing among the points, the old and new circles apart, and the sums over the zeros
differing by eight times the value on the disc. -/
structure IsHandleData (C : BoundaryCoordinates D.Surface 1) (z : D.Surface)
    (a b c : Fin D.d → Circle → D.Surface) (δ : Fin 3 → Circle → AngleTorus)
    (I : IndexData D.Surface) (W : Set D.Surface) (I' : IndexData (ModelSurface C))
    (W' : Set (ModelSurface C)) : Prop where
  /-- The old data. -/
  old : IsIndexData I W z
  /-- The data on the sum. -/
  new : IsIndexData I' W' (oldMap C z)
  /-- The times. -/
  time : I'.time = I.time
  /-- The old systems. -/
  oldSystem : ∀ g, g = a ∨ g = b ∨ g = c → IsSystemData I W z g
  /-- The systems of the sum. -/
  newSystem : ∀ g, g = a ∨ g = b ∨ g = c → ∀ i,
    IsSystemData I' W' (oldMap C z) (modelCircles D C g (δ i))
  /-- The pushes agree along the old circles. -/
  push : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c, ∀ t, |t| ≤ |I.time| →
    I.push t p ∈ (oldMap C).source ∧ I'.push t (oldMap C p) = oldMap C (I.push t p)
  /-- The new circles are pushed within the piece of the torus. -/
  pushNew : ∀ i s t, |t| ≤ |I.time| → I'.push t (newMap C (δ i s)) ∈ (newMap C).target
  /-- The fields agree along the old circles. -/
  field : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c, I'.field (oldMap C p) = I.field p
  /-- The sections agree along the old circles. -/
  sect : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c, I'.sect (oldMap C p) = I.sect p
  /-- The old and the new circles are apart. -/
  mixed : PushApart I'.push (oldMap C '' (circleSet a ∪ circleSet b ∪ circleSet c))
    (newMap C '' ⋃ i, range (δ i)) I'.time
  /-- The crossings of the old families are among the points. -/
  crossings : circleSet a ∩ circleSet b ∪ circleSet b ∩ circleSet c ∪ circleSet a ∩ circleSet c ⊆ W
  /-- The old points are among the new ones. -/
  image_subset : oldMap C '' W ⊆ W'
  /-- So are the crossings of the handle. -/
  crossingsNew : ∀ i j, i ≠ j → newMap C '' (range (δ i) ∩ range (δ j)) ⊆ W'
  /-- The sums over the zeros. -/
  sum_zeros : ∀ (f : D.Surface → ℤ) (η : AngleTorus → ℤ),
    (∀ p ∈ (C.coord 0).source, f p = f (C.point 0)) →
    (∀ y ∈ (torusCoordinates.coord 0).source, η y = 0) →
    ∑ q ∈ I'.zeros, I'.sign q * handleDomain C f η q =
      ∑ q ∈ I.zeros, I.sign q * f q - 8 * f (C.point 0)
  /-- The signed number of the old zeros. -/
  sum_sign : ∑ q ∈ I.zeros, I.sign q = 4 * (2 - 2 * (D.d : ℤ))

/-- The last two old families may be interchanged. -/
theorem IsHandleData.swap (h : IsHandleData C z a b c δ I W I' W') :
    IsHandleData C z a c b δ I W I' W' := by
  have hU : circleSet a ∪ circleSet c ∪ circleSet b = circleSet a ∪ circleSet b ∪ circleSet c :=
    union_right_comm _ _ _
  have hW : circleSet a ∩ circleSet c ∪ circleSet c ∩ circleSet b ∪ circleSet a ∩ circleSet b =
      circleSet a ∩ circleSet b ∪ circleSet b ∩ circleSet c ∪ circleSet a ∩ circleSet c := by
    rw [inter_comm (circleSet c) (circleSet b)]
    ac_rfl
  exact { h with
    oldSystem := fun g hg => h.oldSystem g (hg.imp_right Or.symm)
    newSystem := fun g hg => h.newSystem g (hg.imp_right Or.symm)
    push := hU ▸ h.push
    field := hU ▸ h.field
    sect := hU ▸ h.sect
    mixed := hU ▸ h.mixed
    crossings := hW ▸ h.crossings }

/-- The value of the handle: the terms of the index that live on the new circles. -/
def handleValue (C : BoundaryCoordinates D.Surface 1) (δ : Fin 3 → Circle → AngleTorus)
    (I' : IndexData (ModelSurface C)) (η : AngleTorus → ℤ) (H : TriangleAngles 1) : ℂ :=
  ((4 * pushValues I' (fun _ : Fin 1 => newMap C ∘ δ 0) (fun q => η ((newMap C).symm q)) H +
      4 * cornerTurns I' (fun _ : Fin 1 => newMap C ∘ δ 0) (fun _ => newMap C ∘ δ 1)
        (fun _ => newMap C ∘ δ 2) H : ℤ) : ℂ) * (2 * π * Complex.I) -
    4 * edgeBoxes I' (fun _ : Fin 1 => newMap C ∘ δ 0) (fun _ => newMap C ∘ δ 1)
      (fun _ => newMap C ∘ δ 2) H +
    (edgeTurning I' (fun _ : Fin 1 => newMap C ∘ δ 0) H.startA H.endA +
      edgeTurning I' (fun _ : Fin 1 => newMap C ∘ δ 2) H.startC H.endC +
      edgeTurning I' (fun _ : Fin 1 => newMap C ∘ δ 1) H.startB H.endB)

/-- A crossing of two sum families is an old one or one of the handle. -/
theorem circleSet_inter_modelCircles_subset (hs : IsHandleSetting C z a b c δ)
    (hd : IsHandleData C z a b c δ I W I' W') {g g' : Fin D.d → Circle → D.Surface}
    (hg : g = a ∨ g = b ∨ g = c) (hg' : g' = a ∨ g' = b ∨ g' = c)
    (hW : circleSet g ∩ circleSet g' ⊆ W) {i j : Fin 3} (hij : i ≠ j) :
    circleSet (modelCircles D C g (δ i)) ∩ circleSet (modelCircles D C g' (δ j)) ⊆ W' := by
  have hsrc : ∀ g : Fin D.d → Circle → D.Surface, (g = a ∨ g = b ∨ g = c) →
      ∀ p ∈ circleSet g, p ∈ (oldMap C).source := by
    intro g hg p hp
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
    rw [oldMap_source]
    rcases hg with rfl | rfl | rfl
    exacts [notMem_small_disc C (hs.notMem_source k t).1,
      notMem_small_disc C (hs.notMem_source k t).2.1,
      notMem_small_disc C (hs.notMem_source k t).2.2]
  have hdisj : ∀ i, Disjoint (torusCoordinates.coord 0).source (range (δ i)) := fun i =>
    disjoint_right.2 fun _ ⟨t, ht⟩ => ht ▸ hs.handle.notMem i t
  simp only [circleSet_modelCircles]
  rintro q ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, ⟨p', hp', e⟩ | ⟨p', hp', e⟩⟩
  · exact hd.image_subset
      ⟨p, hW ⟨hp, (oldMap C).injOn (hsrc g' hg' _ hp') (hsrc g hg _ hp) e ▸ hp'⟩, rfl⟩
  · exact absurd ⟨p', hp', e⟩
      (oldMap_notMem_newMap_image C (hsrc g hg _ hp) (hdisj j) hs.target)
  · exact absurd ⟨p, hp, e.symm⟩
      (oldMap_notMem_newMap_image C (hsrc g' hg' _ hp') (hdisj i) hs.target)
  · refine hd.crossingsNew i j hij ⟨p, ⟨hp, ?_⟩, rfl⟩
    have hsr : ∀ {i y}, y ∈ range (δ i) → y ∈ (newMap C).source := fun {i y} hy => by
      rw [newMap_source C hs.target]
      exact notMem_small_disc torusCoordinates fun h => disjoint_left.1 (hdisj i) h hy
    exact (newMap C).injOn (hsr hp') (hsr hp) e ▸ hp'

/-- Carried pair increments of two old families. -/
theorem IsHandleData.pushBox_oldMap (hd : IsHandleData C z a b c δ I W I' W')
    {g g' : Fin D.d → Circle → D.Surface} (hg : g = a ∨ g = b ∨ g = c)
    (hg' : g' = a ∨ g' = b ∨ g' = c) (hsub : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c,
      p ∈ (oldMap C).source) (x x' y y' : Fin D.d → ℝ)
    (hx : ∀ k, g k (Circle.exp (x k)) ∈ W ∧ g k (Circle.exp (x' k)) ∈ W)
    (hy : ∀ k, g' k (Circle.exp (y k)) ∈ W ∧ g' k (Circle.exp (y' k)) ∈ W) :
    pushBox (I'.push I'.time) (fun k => oldMap C ∘ g k) (fun k => oldMap C ∘ g' k) x x' y y' =
      pushBox (I.push I.time) g g' x x' y y' := by
  have hU : ∀ {g}, (g = a ∨ g = b ∨ g = c) → ∀ k t, g k t ∈ circleSet a ∪ circleSet b ∪ circleSet c :=
    fun {g} hg k t => by
      rcases hg with rfl | rfl | rfl
      exacts [Or.inl (Or.inl (mem_iUnion.2 ⟨k, t, rfl⟩)),
        Or.inl (Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)), Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)]
  simp only [pushBox]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show ((I'.push I'.time ∘ (oldMap C ∘ g' l)) ∘ Circle.exp) =
      oldMap C ∘ ((I.push I.time ∘ g' l) ∘ Circle.exp) from funext fun t => by
        simp only [Function.comp_apply, hd.time, (hd.push _ (hU hg' l _) _ le_rfl).2],
    show ((oldMap C ∘ g k) ∘ Circle.exp) = oldMap C ∘ (g k ∘ Circle.exp) from rfl]
  refine pairIncrement_map (oldMap C).open_source (contMDiffOn_oldMap_real C).1
    (isOrientationPreservingOn_oldMap C) (oldMap C).injOn
    (((hd.oldSystem g hg).family.continuous k).comp Circle.exp.continuous)
    (((hd.old.push.continuous.comp (Continuous.prodMk continuous_const
      ((hd.oldSystem g' hg').family.continuous l))) :
        Continuous fun t => I.push I.time (g' l t)).comp Circle.exp.continuous)
    (fun t => hsub _ (hU hg k _)) (fun t => (hd.push _ (hU hg' l _) _ le_rfl).1) ?_
  have hne := hd.old.ne_zero
  rintro ⟨p, q⟩ (⟨-, hq⟩ | ⟨hp, -⟩)
  · have hw : g' l (Circle.exp q) ∈ W := by
      rcases hq with rfl | rfl
      exacts [(hy l).1, (hy l).2]
    exact ((hd.oldSystem g hg).points.symm).ne hd.old.push.apply_zero hne le_rfl
      (mem_iUnion.2 ⟨k, mem_range_self _⟩) hw
  · have hw : g k (Circle.exp p) ∈ W := by
      rcases hp with rfl | rfl
      exacts [(hx k).1, (hx k).2]
    exact (hd.oldSystem g' hg').points.ne hd.old.push.apply_zero hne le_rfl hw
      (mem_iUnion.2 ⟨l, mem_range_self _⟩)

/-- The turns at a point of the old circles are the old ones. -/
theorem IsHandleData.turnTerm_oldMap (hd : IsHandleData C z a b c δ I W I' W')
    (hsub : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c, p ∈ (oldMap C).source)
    {g g' : Fin D.d → Circle → D.Surface}
    (hg : circleSet g ⊆ circleSet a ∪ circleSet b ∪ circleSet c)
    (hg' : circleSet g' ⊆ circleSet a ∪ circleSet b ∪ circleSet c) {p : D.Surface}
    (hp : p ∈ circleSet a ∪ circleSet b ∪ circleSet c) :
    Index.turnTerm (fun k => oldMap C ∘ g k) (fun k => oldMap C ∘ g' k) I'.field (oldMap C p) =
      Index.turnTerm g g' I.field p := by
  classical
  have hv : ∀ k t, velocity (oldMap C ∘ g k) t = velocity (g k) t := fun k t =>
    velocity_oldMap_comp C (fun u => hsub _ (hg (mem_iUnion.2 ⟨k, u, rfl⟩))) t
  have hv' : ∀ k t, velocity (oldMap C ∘ g' k) t = velocity (g' k) t := fun k t =>
    velocity_oldMap_comp C (fun u => hsub _ (hg' (mem_iUnion.2 ⟨k, u, rfl⟩))) t
  simp only [Index.turnTerm]
  refine if_congr (exists_congr fun i => exists_congr fun s => exists_congr fun j =>
    exists_congr fun t => ?_) rfl rfl
  rw [hv, hv', hd.field p hp]
  simp only [Function.comp_apply]
  rw [(oldMap C).injOn.eq_iff (hsub _ (hg (mem_iUnion.2 ⟨i, s, rfl⟩))) (hsub _ hp),
    (oldMap C).injOn.eq_iff (hsub _ (hg' (mem_iUnion.2 ⟨j, t, rfl⟩))) (hsub _ hp)]

variable [CompactSpace (ModelSurface C)]

/-- **The index on the sum** is the old index and the value of the handle. -/
theorem IsHandleData.four_mul_shiftedIndex (hs : IsHandleSetting C z a b c δ)
    (hd : IsHandleData C z a b c δ I W I' W') [CompactSpace D.Surface]
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f : D.Surface → ℤ} {O : TriangleAngles D.d} (h : IsTriangleDomain ψ f O)
    (hf : ∀ p ∈ (C.coord 0).source, f p = f (C.point 0))
    {x' y' v' : SymmetricProductSpace (ModelSurface C) (D.d + 1)}
    {ψ' : TriangleClass (torus (range ∘ modelCircles D C a (δ 0)))
      (torus (range ∘ modelCircles D C b (δ 1))) (torus (range ∘ modelCircles D C c (δ 2))) x' y' v'}
    {η : AngleTorus → ℤ} {H : TriangleAngles 1} {f' : ModelSurface C → ℤ} {κ : ℤ}
    (hη : ∀ y ∈ (torusCoordinates.coord 0).source, η y = 0)
    (h' : IsTriangleDomain ψ' f' (O.snoc H))
    (hf' : ∀ q, q ∉ circleSet (modelCircles D C a (δ 0)) → q ∉ circleSet (modelCircles D C b (δ 1)) →
      q ∉ circleSet (modelCircles D C c (δ 2)) → f' q = handleDomain C f η q + κ)
    {F F' : ℤ} (hF : HasShiftedIndex z ψ F) (hF' : HasShiftedIndex (oldMap C z) ψ' F') :
    ((4 * F' : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((4 * F : ℤ) : ℂ) * (2 * π * Complex.I) + handleValue C δ I' η H := by
  obtain ⟨-, -, -, -, hab, hac, hbc, -⟩ := hs.triple
  have hA : a = a ∨ a = b ∨ a = c := Or.inl rfl
  have hB : b = a ∨ b = b ∨ b = c := Or.inr (Or.inl rfl)
  have hC : c = a ∨ c = b ∨ c = c := Or.inr (Or.inr rfl)
  have hn := hs.notMem_source
  have hδ := hs.handle.notMem
  have hsub : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c, p ∈ (oldMap C).source := by
    intro p hp
    rw [oldMap_source]
    rcases hp with (hp | hp) | hp <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
    exacts [notMem_small_disc C (hn k t).1, notMem_small_disc C (hn k t).2.1,
      notMem_small_disc C (hn k t).2.2]
  have inA : ∀ k t, a k t ∈ circleSet a ∪ circleSet b ∪ circleSet c := fun k t =>
    Or.inl (Or.inl (mem_iUnion.2 ⟨k, t, rfl⟩))
  have inB : ∀ k t, b k t ∈ circleSet a ∪ circleSet b ∪ circleSet c := fun k t =>
    Or.inl (Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩))
  have inC : ∀ k t, c k t ∈ circleSet a ∪ circleSet b ∪ circleSet c := fun k t =>
    Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)
  -- the vertices
  have hpts : ∀ {S : Type} [TopologicalSpace S] {n : ℕ} {g : Fin n → Circle → S} {s : Fin n → ℝ}
      {p : SymmetricProductSpace S n},
      SymmetricProductSpace.mk (fun k => g k (Circle.exp (s k))) = p →
      ∀ q ∈ points p, q ∈ circleSet g := by
    intro S _ n g s p hp q hq
    rw [← hp, mem_points_mk] at hq
    obtain ⟨k, rfl⟩ := hq
    exact mem_iUnion.2 ⟨k, _, rfl⟩
  have hxW : ∀ p ∈ points x, p ∈ W := fun p hp =>
    hd.crossings (Or.inl (Or.inl ⟨hpts h.edgeA.start p hp, hpts h.edgeB.finish p hp⟩))
  have hyW : ∀ p ∈ points y, p ∈ W := fun p hp =>
    hd.crossings (Or.inl (Or.inr ⟨hpts h.edgeB.start p hp, hpts h.edgeC.finish p hp⟩))
  have hvW : ∀ p ∈ points v, p ∈ W := fun p hp =>
    hd.crossings (Or.inr ⟨hpts h.edgeA.finish p hp, hpts h.edgeC.start p hp⟩)
  have hcr : ∀ {S : Set D.Surface}, S ⊆ circleSet a ∩ circleSet b ∪ circleSet b ∩ circleSet c ∪
      circleSet a ∩ circleSet c → S ⊆ W := fun hS => hS.trans hd.crossings
  have hxW' : ∀ p ∈ points x', p ∈ W' := fun p hp =>
    circleSet_inter_modelCircles_subset hs hd hA hB
      (hcr (subset_union_left.trans subset_union_left)) (by decide)
      ⟨hpts h'.edgeA.start p hp, hpts h'.edgeB.finish p hp⟩
  have hyW' : ∀ p ∈ points y', p ∈ W' := fun p hp =>
    circleSet_inter_modelCircles_subset hs hd hB hC
      (hcr (subset_union_right.trans subset_union_left)) (by decide)
      ⟨hpts h'.edgeB.start p hp, hpts h'.edgeC.finish p hp⟩
  have hvW' : ∀ p ∈ points v', p ∈ W' := fun p hp =>
    circleSet_inter_modelCircles_subset hs hd hA hC (hcr subset_union_right) (by decide)
      ⟨hpts h'.edgeA.finish p hp, hpts h'.edgeC.start p hp⟩
  -- the two identities
  have e := h.four_mul_shiftedIndex hd.old (hd.oldSystem a hA) (hd.oldSystem b hB)
    (hd.oldSystem c hC) hab.crosses hbc.crosses hac.crosses hxW hyW hvW hF
  have hN : ∀ g, (g = a ∨ g = b ∨ g = c) → ∀ i,
      IsSystemData I' W' (oldMap C z) (modelCircles D C g (δ i)) := hd.newSystem
  have hcross : ∀ {g g' : Fin D.d → Circle → D.Surface} {i j : Fin 3}, i ≠ j →
      (∀ k t, g k t ∉ (C.coord 0).source) → (∀ k t, g' k t ∉ (C.coord 0).source) → Crosses g g' →
      Crosses (modelCircles D C g (δ i)) (modelCircles D C g' (δ j)) := by
    intro g g' i j hij hg hg' hgg k l s t
    exact crosses_modelCircles hs.target hg hg' hgg (hδ i) (hδ j)
      (hs.handle.transverse i j hij) k l s t
  have e' := h'.four_mul_shiftedIndex hd.new (hN a hA 0) (hN b hB 1) (hN c hC 2)
    (hcross (by decide) (fun k t => (hn k t).1) (fun k t => (hn k t).2.1) hab.crosses)
    (hcross (by decide) (fun k t => (hn k t).2.1) (fun k t => (hn k t).2.2) hbc.crosses)
    (hcross (by decide) (fun k t => (hn k t).1) (fun k t => (hn k t).2.2) hac.crosses)
    hxW' hyW' hvW' hF'
  have hz : z ∈ (oldMap C).source := by
    rw [oldMap_source]; exact notMem_small_disc C hs.basepoint_notMem
  -- the basepoint and the zeros
  have ez : f' (oldMap C z) = f z + κ := by
    rw [hf' _ (hN a hA 0).basepoint_notMem (hN b hB 1).basepoint_notMem
      (hN c hC 2).basepoint_notMem, handleDomain_oldMap hf hη hz]
  have hone : ∑ q ∈ I'.zeros, I'.sign q = ∑ q ∈ I.zeros, I.sign q - 8 := by
    have := hd.sum_zeros (fun _ => 1) (fun _ => 0) (fun _ _ => rfl) fun _ _ => rfl
    have hc1 : ∀ q, handleDomain C (fun _ => (1 : ℤ)) (fun _ => 0) q = 1 := fun q => by
      unfold handleDomain; split_ifs <;> rfl
    simpa only [hc1, mul_one] using this
  have eZ : ∑ q ∈ I'.zeros, I'.sign q * f' q =
      ∑ q ∈ I.zeros, I.sign q * f q - 8 * f (C.point 0) + κ * (4 * (2 - 2 * (D.d : ℤ)) - 8) := by
    have hz' := zeros_off_systems hd.new (hN a hA 0) (hN b hB 1) (hN c hC 2)
    rw [← hd.sum_zeros f η hf hη, ← hd.sum_sign, ← hone, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hf' q (fun hm => hz' q hq (Or.inl hm)) (fun hm => hz' q hq (Or.inr (Or.inl hm)))
      fun hm => hz' q hq (Or.inr (Or.inr hm))]
    ring
  -- the values at the pushes
  have hs' := isSmallTime_of_systems hd.new (hN a hA 0) (hN b hB 1) (hN c hC 2)
  have hne := hd.new.ne_zero
  have hval : ∀ p ∈ W', ∀ t, t ≠ 0 → |t| ≤ |I'.time| →
      f' (I'.push t p) = handleDomain C f η (I'.push t p) + κ := fun p hp t ht hts => by
    have hoff := push_notMem_circles hd.new.push hs' hp ht hts
    exact hf' _ (fun hm => hoff (Or.inl hm)) (fun hm => hoff (Or.inr (Or.inl hm)))
      fun hm => hoff (Or.inr (Or.inr hm))
  have hWx : ∀ k, a k (Circle.exp (O.startA k)) ∈ W ∧ a k (Circle.exp (O.endA k)) ∈ W := fun k =>
    ⟨hxW _ (h.edgeA.start ▸ mem_points_mk.2 ⟨k, rfl⟩),
      hvW _ (h.edgeA.finish ▸ mem_points_mk.2 ⟨k, rfl⟩)⟩
  have hWb : ∀ k, b k (Circle.exp (O.startB k)) ∈ W ∧ b k (Circle.exp (O.endB k)) ∈ W := fun k =>
    ⟨hyW _ (h.edgeB.start ▸ mem_points_mk.2 ⟨k, rfl⟩),
      hxW _ (h.edgeB.finish ▸ mem_points_mk.2 ⟨k, rfl⟩)⟩
  have hWc : ∀ k, c k (Circle.exp (O.startC k)) ∈ W ∧ c k (Circle.exp (O.endC k)) ∈ W := fun k =>
    ⟨hvW _ (h.edgeC.start ▸ mem_points_mk.2 ⟨k, rfl⟩),
      hyW _ (h.edgeC.finish ▸ mem_points_mk.2 ⟨k, rfl⟩)⟩
  have hWH : newMap C (δ 0 (Circle.exp (H.startA 0))) ∈ W' := by
    refine hxW' _ (h'.edgeA.start ▸ mem_points_mk.2 ⟨Fin.last _, ?_⟩)
    simp [TriangleAngles.snoc, modelCircles]
  have epush : pushValues I' (modelCircles D C a (δ 0)) f' (O.snoc H) =
      pushValues I a f O + 2 * (D.d : ℤ) * κ +
        (pushValues I' (fun _ : Fin 1 => newMap C ∘ δ 0) (fun q => η ((newMap C).symm q)) H +
          2 * (f (C.point 0) + κ)) := by
    rw [show modelCircles D C a (δ 0) = Fin.snoc (fun k => oldMap C ∘ a k) (newMap C ∘ δ 0) from rfl,
      pushValues_snoc]
    have hold : ∀ t, t ≠ 0 → |t| ≤ |I.time| → ∀ k,
        f' (I'.push t (oldMap C (a k (Circle.exp (O.startA k))))) =
          f (I.push t (a k (Circle.exp (O.startA k)))) + κ := fun t ht hts k => by
      rw [hval _ (hd.image_subset ⟨_, (hWx k).1, rfl⟩) t ht (hd.time.symm ▸ hts),
        (hd.push _ (inA k _) t hts).2, handleDomain_oldMap hf hη (hd.push _ (inA k _) t hts).1]
    have hnew : ∀ t, t ≠ 0 → |t| ≤ |I.time| →
        f' (I'.push t (newMap C (δ 0 (Circle.exp (H.startA 0))))) =
          f (C.point 0) + η ((newMap C).symm (I'.push t (newMap C (δ 0 (Circle.exp (H.startA 0)))))) +
            κ := fun t ht hts => by
      have hm := hd.pushNew 0 (Circle.exp (H.startA 0)) t hts
      rw [hval _ hWH t ht (hd.time.symm ▸ hts)]
      conv_lhs => rw [← (newMap C).right_inv hm, handleDomain_newMap hf hη ((newMap C).map_target hm)]
    simp only [pushValues, Fin.sum_univ_one, Function.comp_apply, hd.time,
      hold _ hd.old.ne_zero le_rfl, hold _ (neg_ne_zero.2 hd.old.ne_zero) (abs_neg _).le,
      hnew _ hd.old.ne_zero le_rfl, hnew _ (neg_ne_zero.2 hd.old.ne_zero) (abs_neg _).le,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- the turns, the increments and the boxes
  have hold : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c,
      oldMap C p ∉ range (newMap C ∘ δ 0) ∪ range (newMap C ∘ δ 1) ∪ range (newMap C ∘ δ 2) := by
    intro p hp
    simp only [range_comp, ← image_union]
    refine oldMap_notMem_newMap_image C (hsub p hp) (disjoint_right.2 ?_) hs.target
    rintro q ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) <;> exact hδ _ t
  have hnew : ∀ (i : Fin 3) t, newMap C (δ i t) ∉ circleSet (fun k => oldMap C ∘ a k) ∪
      circleSet (fun k => oldMap C ∘ b k) ∪ circleSet (fun k => oldMap C ∘ c k) := by
    intro i t hm
    refine newMap_notMem_oldMap_target C
      (by rw [newMap_source C hs.target]; exact notMem_small_disc torusCoordinates (hδ i t))
      (hδ i t) ?_
    rcases hm with (hm | hm) | hm <;> obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm <;>
      rw [← hu]
    exacts [(oldMap C).map_source (hsub _ (inA k u)), (oldMap C).map_source (hsub _ (inB k u)),
      (oldMap C).map_source (hsub _ (inC k u))]
  have eturn : cornerTurns I' (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (O.snoc H) = cornerTurns I a b c O +
        cornerTurns I' (fun _ : Fin 1 => newMap C ∘ δ 0) (fun _ => newMap C ∘ δ 1)
          (fun _ => newMap C ∘ δ 2) H := by
    simp only [modelCircles]
    rw [cornerTurns_snoc I' (a := fun k => oldMap C ∘ a k) (b := fun k => oldMap C ∘ b k)
      (c := fun k => oldMap C ∘ c k) O H (fun k t => ⟨hold _ (inA k t), hold _ (inB k t)⟩)
      fun t => ⟨hnew 0 t, hnew 1 t⟩]
    congr 1
    simp only [cornerTurns, Function.comp_apply]
    have sA : circleSet a ⊆ circleSet a ∪ circleSet b ∪ circleSet c :=
      subset_union_left.trans subset_union_left
    have sB : circleSet b ⊆ circleSet a ∪ circleSet b ∪ circleSet c :=
      subset_union_right.trans subset_union_left
    simp only [hd.turnTerm_oldMap hsub sA subset_union_right (inA _ _),
      hd.turnTerm_oldMap hsub sA sB (inA _ _),
      hd.turnTerm_oldMap hsub sB subset_union_right (inB _ _)]
  have eturning : ∀ (g : Fin D.d → Circle → D.Surface) (i : Fin 3) (s t : Fin D.d → ℝ) (s₀ t₀ : Fin 1 → ℝ),
      (∀ k u, g k u ∈ circleSet a ∪ circleSet b ∪ circleSet c) →
      edgeTurning I' (modelCircles D C g (δ i)) (Fin.snoc s (s₀ 0)) (Fin.snoc t (t₀ 0)) =
        edgeTurning I g s t + edgeTurning I' (fun _ : Fin 1 => newMap C ∘ δ i) s₀ t₀ := by
    intro g i s t s₀ t₀ hg
    simp only [modelCircles]
    rw [edgeTurning_snoc]
    congr 1
    refine Finset.sum_congr rfl fun k _ => increment_congr fun u _ => ?_
    simp only [fieldRatio, Function.comp_apply, hd.field _ (hg k _), hd.sect _ (hg k _)]
  have ebox : edgeBoxes I' (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (O.snoc H) = edgeBoxes I a b c O +
        edgeBoxes I' (fun _ : Fin 1 => newMap C ∘ δ 0) (fun _ => newMap C ∘ δ 1)
          (fun _ => newMap C ∘ δ 2) H := by
    have hcont : ∀ i, Continuous (newMap C ∘ δ i) := fun i =>
      (newMap C).continuousOn.comp_continuous
        ((Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
          (hs.handle.contMDiff i).continuous)
        fun t => by rw [newMap_source C hs.target]; exact notMem_small_disc torusCoordinates (hδ i t)
    have hcold : ∀ g, (g = a ∨ g = b ∨ g = c) →
        (∀ k u, g k u ∈ circleSet a ∪ circleSet b ∪ circleSet c) →
        ∀ k, Continuous (oldMap C ∘ g k) := fun g hg hgU k =>
      (oldMap C).continuousOn.comp_continuous ((hd.oldSystem g hg).family.continuous k)
        fun t => hsub _ (hgU k t)
    have hmix : ∀ p ∈ circleSet (fun k => oldMap C ∘ a k) ∪ circleSet (fun k => oldMap C ∘ b k) ∪
        circleSet (fun k => oldMap C ∘ c k),
        ∀ q ∈ range (newMap C ∘ δ 0) ∪ range (newMap C ∘ δ 1) ∪ range (newMap C ∘ δ 2),
        p ≠ I'.push I'.time q ∧ q ≠ I'.push I'.time p := by
      intro p hp q hq
      have hp' : p ∈ oldMap C '' (circleSet a ∪ circleSet b ∪ circleSet c) := by
        rcases hp with (hm | hm) | hm <;> obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hm
        exacts [⟨_, inA k u, rfl⟩, ⟨_, inB k u, rfl⟩, ⟨_, inC k u, rfl⟩]
      have hq' : q ∈ newMap C '' ⋃ i, range (δ i) := by
        rcases hq with (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩ <;>
          exact ⟨_, mem_iUnion.2 ⟨_, t, rfl⟩, rfl⟩
      exact ⟨hd.mixed.ne hd.new.push.apply_zero hne le_rfl hp' hq',
        hd.mixed.symm.ne hd.new.push.apply_zero hne le_rfl hq' hp'⟩
    simp only [modelCircles]
    rw [edgeBoxes_snoc I' (hd.new.push.continuous.comp (Continuous.prodMk continuous_const
      continuous_id)) (hcold a hA inA) (hcold b hB inB) (hcold c hC inC) (hcont 0) (hcont 1)
      (hcont 2) hmix O H]
    congr 1
    simp only [edgeBoxes, hd.pushBox_oldMap hC hA hsub _ _ _ _ hWc hWx,
      hd.pushBox_oldMap hB hA hsub _ _ _ _ hWb hWx, hd.pushBox_oldMap hB hC hsub _ _ _ _ hWb hWc]
  rw [ez, eZ, epush, eturn, ebox] at e'
  simp only [TriangleAngles.snoc, eturning a 0 _ _ _ _ inA, eturning b 1 _ _ _ _ inB,
    eturning c 2 _ _ _ _ inC] at e'
  unfold handleValue
  push_cast at e e' ⊢
  linear_combination e' - e

end FloerTheory.AbsoluteGrading

end

/-
The value of the layer of caps at a vertex, read off the order of the positions.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.PlanarCaps
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackCaps

/-!
# The value of the caps at a vertex

Above the crossing the points of the rows are read in the order of their positions. So read, a
layer of caps and legs as in `LatticeConjectures.Skein.ThickGraph.exists_stackCaps` has as value
the row of the caps of the two sides of every corner between straight strands.

## Main results

* `LatticeConjectures.Skein.StackProfile.pointList_topPoint`: the two rows in that order.
* `LatticeConjectures.Skein.StackProfile.exists_adjacentCaps_stackCaps`: the value of the layer.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB
open LatticeConjectures.Modular (wordObj)
open TangleB.RibbonCat (signedObj)

noncomputable section

namespace LatticeConjectures.Skein.StackProfile

universe u w v t

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {v : V} {C : Type w} {K : StackProfile}
  {G : ThickGraph Γ} {X : C} {dir : Bool} {up : E → Bool} {col : E → C} {α : Type t}
  {lab : α → StackLabel L p v} {pts : α → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {l : List α}

/-- **A row above the crossing**, read in the order of the positions: a boundary whose points
are those of a set of points of the rows has them as its list, if they are listed from left to
right. -/
theorem pointList_topPoint {B : Boundary C} {S : Set (StackLabel L p v)}
    (hB : B.pts = (fun i => K.topPoint G X dir up col i) '' S)
    (hpts : ∀ a ∈ l, pts a = K.topPoint G X dir up col (lab a))
    (hl : l.Pairwise fun a b => G.topPosition (lab a) < G.topPosition (lab b))
    (hmem : ∀ i, i ∈ S ↔ ∃ a ∈ l, lab a = i) : B.pointList = l.map pts := by
  refine (B.eq_pointList ?_ fun z => ?_).symm
  · refine List.pairwise_map.2 (hl.imp_of_mem fun {a b} ha hb h => Or.inl ?_)
    rw [hpts a ha, hpts b hb]
    exact K.rowAt_lt_rowAt
      (K.mem_range_across (Ioo_subset_Icc_self (ThickGraph.topPosition_mem_box (G := G) _)))
      (K.mem_range_across (Ioo_subset_Icc_self (ThickGraph.topPosition_mem_box (G := G) _))) h
  · simp only [hB, List.mem_map, mem_image, hmem]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨lab a, ⟨a, ha, rfl⟩, (hpts a ha).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, hpts a ha⟩

/-- The labels of a strictly sorted list are told apart by their points of the rows. -/
theorem eq_of_lab_eq (hl : l.Pairwise fun a b => G.topPosition (lab a) < G.topPosition (lab b))
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (h : lab a = lab b) : a = b :=
  List.inj_on_of_nodup_map (List.pairwise_map.2 (hl.imp fun {_ _} (h : _ < _) e =>
    h.ne (congrArg G.topPosition e))) ha hb h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of the layer of caps and legs at a vertex.** Let `l` list labels of all points of
the rows from left to right and its sublist `l'` those of the points that are not on corners, and
let `σ` carry a label of a corner to that of its other side.
Then a layer with the properties of `ThickGraph.exists_stackCaps` has as value the row of the caps
of the two sides of the corners, for any pairing that is that of the ribbon structure. -/
theorem exists_adjacentCaps_stackCaps (hθ : TensorCat.IsRibbon θ) {A Z : Boundary C}
    (hA : A.pts = range fun i : StackLabel L p v => K.topPoint G X dir up col i)
    (hZ : Z.pts = (fun i : StackLabel L p v => K.topPoint G X dir up col i) ''
      {i | i.corner = false})
    (hAc : A.IsCentred) (hZc : Z.IsCentred) (Λ : Diagram A Z) (h0 : Λ.graph.coupons = 0)
    (hann : ∀ r, Λ.graph.annular r = false) (hplane : Λ.InCentrePlane)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (Λ.strand r) s).2.2 = 0 →
      iteratedDeriv 2 (fun s => (Λ.strand r s).2.2) s < 0)
    (hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (Λ.strand r) s).2.2 = 0 → (deriv (Λ.strand r) s').2.2 = 0 → s = s')
    (hlegs : ∀ i : StackLabel L p v, i.corner = false → ∃ r e e',
      Λ.strand r (level e) = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level false) ∧
      Λ.strand r (level e') = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level true))
    (hends : ∀ i j : StackLabel L p v, i ≠ j → ∀ r e e',
      Λ.strand r (level e) = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level false) →
      Λ.strand r (level e') = ((1 / 2 : ℝ), K.rowAt (G.topPosition j), level false) →
      ∃ q q' : LoopEnd L p v, i = Sum.inl q ∧ j = Sum.inl q' ∧ q.1.2.1 = true ∧
        q'.1 = joinPoint q.1)
    {l' : List α} (hsub : l'.Sublist l)
    (hpts : ∀ a ∈ l, pts a = K.topPoint G X dir up col (lab a))
    (hl : l.Pairwise fun a b => G.topPosition (lab a) < G.topPosition (lab b))
    (hmem : ∀ i, ∃ a ∈ l, lab a = i) (hmem' : ∀ a ∈ l, a ∈ l' ↔ (lab a).corner = false)
    {σ : α → α} (hσ : ∀ a ∈ l, ∀ q : LoopEnd L p v, lab a = Sum.inl q → q.1.2.1 = true →
      σ a ∈ l ∧ ∃ h, lab (σ a) = Sum.inl ⟨joinPoint q.1, h⟩)
    (cap : ∀ a, signedObj ((pts a).2.2.1, (pts a).2.2.2) ⊗
      signedObj ((pts (σ a)).2.2.1, (pts (σ a)).2.2.2) ⟶ 𝟙_ C)
    (hcap : ∀ a ∈ l, σ a ∈ l →
      ∃ ha : ((pts a).2.2.1, (pts a).2.2.2) = ((pts (σ a)).2.2.1, !(pts (σ a)).2.2.2),
        eqToHom (congrArg signedObj ha) ▷ signedObj ((pts (σ a)).2.2.1, (pts (σ a)).2.2.2) ≫
          (letterPairing θ ((pts (σ a)).2.2.1, (pts (σ a)).2.2.2)).evaluation' = cap a) :
    ∃ (f : wordObj (fun a => signedObj ((pts a).2.2.1, (pts a).2.2.2)) l ⟶
        wordObj (fun a => signedObj ((pts a).2.2.1, (pts a).2.2.2)) l')
      (e : Autonomous.listObj signedObj A.colWord =
        wordObj (fun a => signedObj ((pts a).2.2.1, (pts a).2.2.2)) l)
      (e' : wordObj (fun a => signedObj ((pts a).2.2.1, (pts a).2.2.2)) l' =
        Autonomous.listObj signedObj Z.colWord),
      AdjacentCaps (obj := fun a => signedObj ((pts a).2.2.1, (pts a).2.2.2)) σ cap l l' f ∧
        Λ.presentedVal hθ hAc hZc =
          A.evalObjIso.hom ≫ eqToHom e ≫ f ≫ eqToHom e' ≫ Z.evalObjIso.inv := by
  have hA' : A.pts = (fun i : StackLabel L p v => K.topPoint G X dir up col i) '' univ := by
    rw [hA, image_univ]
  have hlA := pointList_topPoint hA' hpts hl fun i => iff_of_true (mem_univ i) (hmem i)
  have hlZ := pointList_topPoint hZ (fun a ha => hpts a (hsub.subset ha)) (hl.sublist hsub)
    fun i => ⟨fun hi => by
        obtain ⟨a, ha, rfl⟩ := hmem i
        exact ⟨a, (hmem' a ha).2 hi, rfl⟩,
      fun ⟨a, ha, h⟩ => h ▸ (hmem' a (hsub.subset ha)).1 ha⟩
  have hpt : ∀ a ∈ l, ((pts a).1.1, (pts a).1.2) =
      ((1 / 2 : ℝ), K.rowAt (G.topPosition (lab a))) := fun a ha => by
    rw [hpts a ha, topPoint]
  have hlegs' : ∀ a ∈ l', ∃ r e e',
      Λ.strand r (level e) = ((pts a).1.1, (pts a).1.2, level false) ∧
      Λ.strand r (level e') = ((pts a).1.1, (pts a).1.2, level true) := fun a ha => by
    obtain ⟨r, e, e', h₁, h₂⟩ := hlegs (lab a) ((hmem' a (hsub.subset ha)).1 ha)
    simp only [Prod.mk.injEq] at hpt
    obtain ⟨p₁, p₂⟩ := hpt a (hsub.subset ha)
    exact ⟨r, e, e', by rw [h₁, p₁, p₂], by rw [h₂, p₁, p₂]⟩
  have hadj : ∀ x y, x ∉ l' → ¬[x, y, σ x].Sublist l := fun x y hx' h => by
    have hx : x ∈ l := h.subset (by simp)
    have hy : y ∈ l := h.subset (by simp)
    have hc : (lab x).corner = true := by
      by_contra hc
      exact hx' ((hmem' x hx).2 (by simpa using hc))
    rcases hi : lab x with q | d
    · rw [hi] at hc
      obtain ⟨-, hq', hlab⟩ := hσ x hx q hi hc
      obtain ⟨hxy, hrest⟩ := List.pairwise_cons.1 (hl.sublist h)
      have h₁ := hxy y (by simp)
      have h₂ := (List.pairwise_cons.1 hrest).1 (σ x) (by simp)
      rw [hi] at h₁
      rw [hlab] at h₂
      rcases G.eq_of_topPosition_between (q' := ⟨joinPoint q.1, hq'⟩) hc rfl (i := lab y)
        (mem_uIcc_of_le h₁.le h₂.le) with e | e <;> rw [e] at h₁ h₂
      exacts [lt_irrefl _ h₁, lt_irrefl _ h₂]
    · simp [hi, StackLabel.corner] at hc
  have hends' : ∀ a b, [a, b].Sublist l → ∀ r e e',
      Λ.strand r (level e) = ((pts a).1.1, (pts a).1.2, level false) →
      Λ.strand r (level e') = ((pts b).1.1, (pts b).1.2, level false) →
      b = σ a ∧ a ∉ l' ∧ b ∉ l' := fun a b hab r e e' h₁ h₂ => by
    have ha : a ∈ l := hab.subset (by simp)
    have hb : b ∈ l := hab.subset (by simp)
    have hne : lab a ≠ lab b := fun e =>
      ((List.pairwise_cons.1 (hl.sublist hab)).1 b (by simp)).ne (congrArg G.topPosition e)
    simp only [Prod.mk.injEq] at hpt
    rw [(hpt a ha).1, (hpt a ha).2] at h₁
    rw [(hpt b hb).1, (hpt b hb).2] at h₂
    obtain ⟨q, q', hq, hq'', hc, hj⟩ := hends _ _ hne r e e' h₁ h₂
    obtain ⟨hσl, h', hlab⟩ := hσ a ha q hq hc
    refine ⟨eq_of_lab_eq hl hb hσl ?_, fun h => ?_, fun h => ?_⟩
    · rw [hlab, hq'']
      exact congrArg Sum.inl (Subtype.ext hj)
    · have := (hmem' a ha).1 h
      rw [hq] at this
      simp [StackLabel.corner, hc] at this
    · have := (hmem' b hb).1 h
      rw [hq''] at this
      obtain ⟨-, hcj, -⟩ := joinPoint_corner hc
      rw [← hj] at hcj
      simp [StackLabel.corner, hcj] at this
  obtain ⟨f, hf, hval⟩ := exists_adjacentCaps_presentedVal hθ Λ h0 hann hAc hZc hplane hcrit hone
    pts pts σ l l' hlA hlZ hsub (fun _ _ => rfl) hlegs' hadj hends' cap
    (fun a h _ _ => hcap a (h.subset (by simp)) (h.subset (by simp)))
  exact ⟨f, _, _, hf, hval⟩

end LatticeConjectures.Skein.StackProfile

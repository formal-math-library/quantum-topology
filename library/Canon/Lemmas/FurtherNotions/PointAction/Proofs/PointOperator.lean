/-
The operator of a framed link of a thickened surface on the space of the surface with banded points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Lemmas.FurtherNotions.PointAction.CollarInsertion
import Canon.Lemmas.FurtherNotions.PointAction.GluingSets
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.CollarLink
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# The operator of a framed link beside the strands of banded points

Let `Σ` be a surface with banded points.  A framed link of the thickened surface `Σ × ℝ` that does
not meet the intervals of the banded points gives an operator on the vector space of the surface
with these points: a 3-manifold with a tangle is glued with the cylinder over the surface, with the
straight strands over the points and the framed link in it.

## Main results

* `FurtherNotions.PointAction.exists_pointOperator`: the operator.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumAction (cylinder collarChart isGluing_cylinder_collar)

variable {S E' : ExtendedSurface} {P : BandedPoints S}

/-- A 3-manifold with a tangle that starts at the cables of banded points is the gluing of the
cylinder with the straight strands and of itself: the cylinder fills the part of the collar below
a height up to which the tangle is straight. -/
theorem exists_isGluing_inCollar (N : ExtendedBordismB S E') {K : Set N.toBordismB.carrier} {ε : ℝ}
    (hε : 0 < ε) (hc : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < ε →
      (N.toBordismB.inCollar q ∈ K ↔ q.2 ∈ P.cableSet)) {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    ∃ i : N.toBordismB.carrier → N.toBordismB.carrier,
      (cylinder S).IsGluing N N (collarChart N.toBordismB ε β) i ∧
      i '' K ∪ collarChart N.toBordismB ε β '' P.strands = K ∧
      (∀ w, collarChart N.toBordismB ε β w ∈ K ↔
        (cylinderDiffeomorph S.surface w).2 ∈ P.cableSet) ∧
      ∀ w, (∀ q, halfLineCoord q.1 < ε → N.toBordismB.inCollar q ≠ w) → i w = w := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id one_pos
  have hg := isGluing_cylinder_collar N hε hβ Φ hmono hΦ0 fun t ht => hΦR t (by linarith)
  have hc' : ∀ q, Manifold.shrunkCollar N.toBordismB.inCollar ε q ∈ K ↔ q.2 ∈ P.cableSet :=
    fun q => hc (halfLineMap (SmoothReparam.shrink ε) q.1, q.2)
      (halfLineCoord_halfLineMap_shrink_lt hε q.1)
  have h₁ : ∀ w, collarChart N.toBordismB ε β w ∈ K ↔
      (cylinderDiffeomorph S.surface w).2 ∈ P.cableSet := fun w =>
    hc' (halfLineMk (β (cylinderDiffeomorph S.surface w).1), _)
  have h₂ : ∀ w, collarTwist (shrunkCollar N.toBordismB.inCollar ε) Φ w ∈ K ↔ w ∈ K := by
    intro w
    by_cases hw : w ∈ range (shrunkCollar N.toBordismB.inCollar ε)
    · obtain ⟨q, rfl⟩ := hw
      rw [collarTwist_apply (injective_shrunkCollar N.toBordismB.injective_inCollar hε), hc', hc']
    · rw [collarTwist_of_notMem_range hw]
  refine ⟨_, hg, Subset.antisymm ?_ fun x hx => ?_, h₁, fun w hw =>
    collarTwist_of_notMem_range (by
      rintro ⟨q, rfl⟩
      obtain ⟨q', hq', h⟩ := shrunkCollar_mem_image N.toBordismB.inCollar hε q
      exact hw q' hq' h) _⟩
  · rintro x (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (h₂ w).2 hw
    · exact (h₁ w).2 hw
  · rcases hg.1.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inr ⟨w, (h₁ w).1 hx, rfl⟩
    · exact Or.inl ⟨w, (h₂ w).1 hx, rfl⟩

variable {p : ℕ} {A : ℂˣ}

/-- A 3-manifold with a tangle has a glued value with every test manifold. -/
theorem exists_isGluedValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F : PointFilling P) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
    {K : Set N.toBordismB.carrier} (hK : P.IsTangle N.toBordismB.inCollar K) :
    ∃ z, F.IsGluedValue p A N K z := by
  have := F.1.2
  obtain ⟨X, k₁, k₂, h⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 N
  obtain ⟨LX, hLX⟩ := F.2.2.2.exists_framedLink_union h.1 hK
  obtain ⟨z, hz, -⟩ := existsUnique_isExtendedValue hp hA X LX
  exact ⟨z, X, LX, k₁, k₂, h, hLX, hz⟩

/-- A union of images of which one is added to a set. -/
theorem image_union_union {α β : Type*} (f : α → β) (C : Set α) {D : Set α} {a T : Set β}
    (h : a ∪ f '' D = T) : f '' C ∪ T = a ∪ f '' (C ∪ D) := by
  rw [image_union, ← h]
  ac_rfl

/-- A gluing of a bordism with a bordism on either side embeds the thickened surface without the
intervals of the banded points. -/
theorem exists_framedLink_offSqueeze {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
    {j : (BordismB.cylinder S.surface).carrier → X} (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hji : Injective j) (hjo : (BordismB.cylinder S.surface).orientation.Preserves o j) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (j ∘ offSqueeze P) ∧
      Injective (j ∘ offSqueeze P) ∧ (offOrientation P).Preserves o (j ∘ offSqueeze P) :=
  ⟨hj.comp (contMDiff_offSqueeze P), hji.comp (injective_offSqueeze P), fun q =>
    (hjo _).comp (preserves_offSqueeze P q) (hj.mdifferentiable (by simp) _)
      ((contMDiff_offSqueeze P).mdifferentiable (by simp) _)⟩

/-- A framed link of the thickened surface without the intervals of the banded points, put into the
collar of a 3-manifold with a tangle, makes a tangle with it. -/
theorem isTangle_collar {F : PointFilling P}
    {j₁ : F.2.1.toBordismB.carrier → F.2.1.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → F.2.1.toBordismB.carrier}
    (hj : F.2.1.IsGluing (cylinder S) F.2.1 j₁ j₂)
    (hjc : ∀ w, j₂ w ∈ F.2.2.1 ↔ (cylinderDiffeomorph S.surface w).2 ∈ P.cableSet)
    (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    P.IsTangle F.2.1.toBordismB.outCollar (j₂ '' (offSqueeze P '' L) ∪ F.2.2.1) := by
  obtain ⟨hκ, hκi, hκo⟩ := exists_framedLink_offSqueeze (P := P) hj.1.contMDiff_right
    hj.1.injective_right hj.1.preserves_right
  rw [← image_comp]
  refine isTangle_image_union F.2.2.2 hκ hκi hκo ?_ L
    ((PointStateSpace.isTangle_empty_outCollar_iff F.2.1 _).2
      ⟨_, Skein.FramedLink.coe_map hκ hκi hκo L⟩)
  rw [disjoint_left]
  rintro _ ⟨q, rfl⟩ hq
  exact offSqueeze_snd_notMem P q (cableSet_subset_intervalSet P ((hjc _).1 hq))

/-- **The operator of a framed link.**  A framed link of the thickened surface that does not meet
the intervals of the banded points has an operator on the space of the surface with these points:
it sends the vector of a 3-manifold with a tangle to the vector of its gluing with the cylinder
over the surface, with the straight strands and the framed link added to the tangle. -/
theorem exists_pointOperator (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (P : BandedPoints S)
    (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    ∃ T : Module.End ℂ (PointStateSpace p A P), ∀ (F : PointFilling P)
      (X : ExtendedBordismB F.1.1 S) (LX : Set X.toBordismB.carrier)
      (hLX : P.IsTangle X.toBordismB.outCollar LX)
      (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
      F.2.1.IsGluing (cylinder S) X j₁ j₂ →
      LX = j₁ '' F.2.2.1 ∪ j₂ '' (offSqueeze P '' L ∪ P.strands) →
      T (PointStateSpace.mk p A F) = PointStateSpace.mk p A ⟨F.1, X, LX, hLX⟩ := by
  choose j₁ j₂ hj hjT hjo hjc using exists_isGluing_collar (P := P)
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hT : ∀ F : PointFilling P, P.IsTangle F.2.1.toBordismB.outCollar
      (j₂ F '' (offSqueeze P '' L) ∪ F.2.2.1) := fun F => isTangle_collar (hj F) (hjc F) L
  obtain ⟨T, hT'⟩ := PointStateSpace.exists_map_mk (p := p) (A := A)
    (fun F : PointFilling P => (⟨F.1, F.2.1, _, hT F⟩ : PointFilling P))
    (fun E' N K hK => by
      have := E'.2
      obtain ⟨ε, hε, hc⟩ := hK.2
      obtain ⟨i₂, hN, hNK, hNc, -⟩ := exists_isGluing_inCollar N hε hc hβ
      obtain ⟨hi, hii, hio⟩ := exists_framedLink_offSqueeze (P := P) hN.1.contMDiff_left
        hN.1.injective_left hN.1.preserves_left
      have key : ∀ (F : PointFilling P) z, PointFilling.IsGluedValue
          (⟨F.1, F.2.1, _, hT F⟩ : PointFilling P) p A N K z →
            F.IsGluedValue p A N ((collarChart N.toBordismB ε β ∘ offSqueeze P) '' L ∪ K) z := by
        rintro F z ⟨X, LX, k₁, k₂, h, hLX, hz⟩
        refine ⟨X, LX, _, _, (hj F).assoc hN h, hLX.trans (Eq.trans (congrArg₂ _ (congrArg _
          (image_union_union (j₂ F) (offSqueeze P '' L) (hjT F))) rfl) ?_), hz⟩
        rw [image_comp _ (offSqueeze P), image_union_union _ (offSqueeze P '' L) hNK]
        exact image_gluing_assoc (hj F).1 hN.1 h.1 _ _ _
      refine ⟨E', N, _, isTangle_image_union hK hi hii hio (by
        rw [disjoint_left]
        rintro _ ⟨q, rfl⟩ hq
        exact offSqueeze_snd_notMem P q (cableSet_subset_intervalSet P ((hNc _).1 hq))) L
        ((PointStateSpace.isTangle_empty_inCollar_iff N _).2
          ⟨_, Skein.FramedLink.coe_map hi hii hio L⟩), fun F z => ⟨key F z, fun hz => ?_⟩⟩
      obtain ⟨z', hz'⟩ := exists_isGluedValue hp hA (⟨F.1, F.2.1, _, hT F⟩ : PointFilling P) N hK
      exact F.isGluedValue_unique hp hA (key F z' hz') hz ▸ hz')
    (fun F h => hasTurnback_union h (by
      obtain ⟨hκ, hκi, hκo⟩ := exists_framedLink_offSqueeze (P := P) (hj F).1.contMDiff_right
        (hj F).1.injective_right (hj F).1.preserves_right
      rw [← image_comp, ← Skein.FramedLink.coe_map hκ hκi hκo L]
      exact (Skein.FramedLink.isCompact_coe _).isClosed) (fun t x hx => by
      rintro ⟨_, ⟨q, -, rfl⟩, hq⟩
      obtain ⟨t', ht'⟩ := hjo F (offSqueeze P q)
      have h2 := congrArg Prod.snd (F.2.1.toBordismB.injective_outCollar (ht'.symm.trans hq))
      exact offSqueeze_snd_notMem P q (h2 ▸ hx)) (hT F))
  refine ⟨T, fun F X LX hLX i₁ i₂ hX hset => ?_⟩
  exact (hT' F).trans (PointStateSpace.mk_eq_mk_of_isGluing hp hA (L := F.2.2.1) (hj F) hX
    (image_union_union (j₂ F) (offSqueeze P '' L) (hjT F)) hset)

end FurtherNotions.PointAction

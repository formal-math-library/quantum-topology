/-
Lemmas only: the tuples of the points of generators and tops of pushed families.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.FingerRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.TranslateBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedSplit

/-!
# Tuples at an upper step

The points of a generator of a bordered diagram are an injective tuple, determined up to order by
its set.  A tuple with its places on the left and right upper circles is the glued pair of the two.
The circles of a node lie in the interior of the right core, the neck marks are off all circles of
pushed families, and the vertices of the region of a short shift lie on its circles.

## Main results

* `FloerTheory.BorderedUniqueness.exists_range_eq`, `mk_eq_mk_of_range_eq`: the tuples.
* `FloerTheory.BorderedUniqueness.mk_sumElim_eq_glue`: the glued pair.
* `FloerTheory.BorderedUniqueness.disjoint_neckMarks_pushed`: the neck marks.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve topPoint)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FarFloer.Signs (HasWaveRegion)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The points of a generator as an injective tuple. -/
theorem exists_range_eq {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    (x : H.Generator) : ∃ g : Fin H.genus → H.Surface, Injective g ∧ range g = x.1 := by
  choose g hg hu using fun j => x.2.2.1 j
  refine ⟨g, fun i j hij => ?_, Subset.antisymm ?_ fun p hp => ?_⟩
  · by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.1 hne) (hg i).2 (hij ▸ (hg j).2)
  · rintro _ ⟨i, rfl⟩
    exact (hg i).1
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 hp).2
    exact ⟨j, (hu j p ⟨hp, hj⟩).symm⟩

/-- A tuple is determined up to order by its points when one with them is injective. -/
theorem mk_eq_mk_of_range_eq {S : Type*} [TopologicalSpace S] {n : ℕ} {t t' : Fin n → S}
    (ht : Injective t) (h : range t = range t') :
    SymmetricProductSpace.mk t = SymmetricProductSpace.mk t' := by
  choose f hf using fun k => (h ▸ mem_range_self k : t k ∈ range t')
  have hinj : Injective f := fun i j hij => ht ((hf i).symm.trans ((congrArg t' hij).trans (hf j)))
  exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨(Equiv.ofBijective f
    (Finite.injective_iff_bijective.1 hinj)).symm, funext fun k => ((hf _).symm.trans
      (congrArg t' ((Equiv.ofBijective f _).apply_symm_apply k))).symm⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A tuple over the upper circles is the glued pair of its two sides. -/
theorem mk_sumElim_eq_glue (hn : H.genus + L.genus = (gluedBased L H).d)
    (p : Fin L.genus → GluedSurface L H) (q : Fin H.genus → GluedSurface L H) :
    SymmetricProductSpace.mk (fun k => Sum.elim p q (upperIndex L H k)) =
      castTuple hn (gluePair (inclusion L H)
        (SymmetricProductSpace.mk q, SymmetricProductSpace.mk p)) := by
  refine SymmetricProductSpace.ext
    (Eq.trans ?_ ((points_castTuple hn _).trans (points_gluePair _ _)).symm)
  rw [Cap.inclusion, OpenPartialHomeomorph.ofSet_apply, Multiset.map_id]
  simp only [SymmetricProductSpace.points_mk]
  have h : ∀ {m : ℕ} (f : Fin m → GluedSurface L H),
      (↑(List.ofFn f) : Multiset (GluedSurface L H)) = Finset.univ.val.map f :=
    fun f => (Fin.univ_val_map f).symm
  rw [h, h, h]
  have hsum : (Finset.univ : Finset (Fin L.genus ⊕ Fin H.genus)).val =
      Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := rfl
  have hcomp : (fun k => Sum.elim p q (upperIndex L H k)) =
      Sum.elim p q ∘ upperIndex L H := rfl
  rw [hcomp, ← Multiset.map_map, Multiset.map_univ_val_equiv, hsum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  exact add_comm _ _

variable {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H} {Qw : Set (GluedSurface L H)}

/-- The circles of a node lie in the interior of the right core. -/
theorem range_subset_interior_rightCore {c : Fin H.genus → Circle → GluedSurface L H}
    (h : IsRightNode L H Qw c) (j : Fin H.genus) : range (c j) ⊆ interior (rightCore L H) := by
  rintro _ ⟨s, rfl⟩
  obtain ⟨h₁, h₂⟩ := h.system.mem_target j s
  rw [← (right L H).right_inv h₁]
  exact right_mem_interior_rightCore L H
    (notMem_disc H (fun h' => h₂ (subset_closure h')) (Metric.closedBall_subset_ball (by norm_num)))

/-- The neck marks are off the lower circles and those of pushed families. -/
theorem disjoint_neckMarks_pushed (hGL : IsLeftBands L H GB)
    {c c' : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw c)
    (h' : IsRightNode L H Qw c') {v v' : ℝ} (hv : |v| < 1 / 2) (hv' : |v'| < 1 / 2) :
    Disjoint (neckMarks L H) (circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v c) ∪ circleSet (pushedWith L H GB v' c')) := by
  refine disjoint_left.2 fun z hz => ?_
  obtain ⟨hC, hK, -, hlow⟩ := (neckMarks_spec L H).2 z hz
  have hp : ∀ {u : ℝ} {e : Fin H.genus → Circle → GluedSurface L H}, IsRightNode L H Qw e →
      |u| < 1 / 2 → z ∉ circleSet (pushedWith L H GB u e) := fun he hu hz' => by
    rw [circleSet_pushedWith] at hz'
    rcases hz' with hz' | hz' <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hz'
    exacts [hC (interior_subset (range_bandCurve_subset_interior hGL hu k hk)),
      hK (range_subset_rightCore he k hk)]
  rintro ((h₁ | h₁) | h₁)
  exacts [hlow h₁, hp h hv h₁, hp h' hv' h₁]

/-- The vertices of the region of a short shift are on its circles. -/
theorem mem_circleSets_of_hasWaveRegion {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {G : Fin d → ℝ × ℝ → S} {α : Fin d → Circle → S} {ε : ℝ} {v v' : ℝ × ℝ} {k i : Fin d}
    {x y : S} (hreg : HasWaveRegion G α ε v v' k i x y) :
    (x ∈ range (α k) ∧ x ∈ range (bandCurve G v i)) ∧
      y ∈ range (α k) ∧ y ∈ range (bandCurve G v' i) := by
  obtain ⟨K, E, Φ, Ψ, φ, hR, -, rfl, rfl, -⟩ := hreg
  obtain ⟨σa, σb, σc, La, Lb, Lc, ha, hc, hb, -⟩ := hR.directions
  have hbot : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi]
    simp
  have htop : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hπ := Real.pi_pos
  refine ⟨⟨(hR.side_subset hR.vertex_mem).1, ?_⟩, ?_, ?_⟩
  · exact ⟨_, (hb _ (right_mem_Icc.2 (by linarith))).trans (by rw [hbot])⟩
  · exact ⟨_, (ha _ (right_mem_Icc.2 (by linarith))).trans (by rw [htop])⟩
  · exact ⟨_, (hc _ (left_mem_Icc.2 (by linarith))).trans (by rw [htop])⟩

end FloerTheory.BorderedUniqueness

end

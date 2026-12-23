/-
Isomorphisms of marked bundles over closed orbifolds of dimension three.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueConjugations
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedNear

/-!
# Marked bundles over closed three-orbifolds

Two bundles with the same marking over a closed orbifold of dimension three are isomorphic, and the
isomorphism fits to their lifts to the unit quaternions.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsMarked.exists_isConjugation`
-/

open scoped Quaternion Topology
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] [T2Space X] {T : MetricFrame I X 3}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 3}

/-- **Marked bundles over closed three-orbifolds are isomorphic**, by the conjugation by unit
quaternions which are continuous with respect to the lifts. -/
theorem QuaternionBundle.IsMarked.exists_isConjugation (hd : IsLocallyDouble I X)
    (hX : IsSharp I X) {w : Set X} (hw : IsMarking I w) {F : QuaternionBundle T}
    (hF : F.IsMarked w (fun _ : Unit => (singularSet I X ∪ w)ᶜ) fun _ _ => 1)
    {F' : QuaternionBundle T'} {w' : Set X'} {κ : Type*} {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]}
    (hF' : F'.IsMarked w' O p) {j : OpenPartialHomeomorph X X'} (hjs : j.source = univ)
    (hj : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hjw : ∀ x, j x ∈ w' ↔ x ∈ w) :
    ∃ f : X → ℍ[ℝ], F.IsConjugation F' j (singularSet I X ∪ w)ᶜ f ∧
      ∀ k, ContinuousOn (fun y => (p k (j y))⁻¹ * f y) (j ⁻¹' O k) := by
  set V := (singularSet I X ∪ w)ᶜ with hV
  have hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X)) := fun y hy => by
    have h := mt proj_mem_singularSet.2 fun h => hy (.inl h)
    push Not at h
    exact hX y h
  have hs (x : X) : x ∈ j.source := hjs ▸ mem_univ x
  have hjc : Continuous j := continuousOn_univ.1 (hjs ▸ j.continuousOn)
  have hO (x : X) : x ∈ V ↔ ∃ k, j x ∈ O k := by
    obtain ⟨e, he⟩ := hj x
    rw [← mem_iUnion, hF'.isUnitLift.iUnion_eq]
    exact not_congr (or_congr he.mem_singularSet_iff.symm (hjw x).symm)
  choose A hA g hxA hg hgp using fun x => hF.exists_isConjugation_near hd hX hw hF'
    (fun x _ => hj x) (fun x _ => hjw x) (hs x)
  have h0 (x y : X) : g x y ≠ 0 := norm_ne_zero_iff.1 (by simp [(hg x).norm_eq_one])
  have hp (k : κ) (x : X') : p k x ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [(hF'.isUnitLift.isUnitFrame k).1])
  have hgg (x x' : X) : ContinuousOn (fun y => (g x y)⁻¹ * g x' y) (A x ∩ A x' ∩ V) := by
    refine continuousOn_of_locally_continuousOn fun y hy => ?_
    obtain ⟨k, hk⟩ := (hO y).1 hy.2
    refine ⟨j ⁻¹' O k, (hF'.isUnitLift.isOpen k).preimage hjc, hk, ?_⟩
    refine ((((hgp x k).mono fun z hz => ⟨⟨hz.1.1.1, hs z⟩, hz.2⟩).inv₀ fun z _ =>
      mul_ne_zero (inv_ne_zero (hp _ _)) (h0 _ _)).mul ((hgp x' k).mono fun z hz =>
        ⟨⟨hz.1.1.2, hs z⟩, hz.2⟩)).congr fun z _ => ?_
    rw [Pi.mul_apply, Pi.inv_apply, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left₀ (hp _ _)]
  obtain ⟨O', hO', f, hKO, -, hf, hfc⟩ := F.exists_isConjugation hd F' (V := V)
    (by rw [hV, preimage_compl, compl_compl]; exact hw.isNonseparating) hVr
    (fun x hx q => by simpa using (hF.isUnitLift.isUnitFrame ()).2 x hx.2 q)
    (fun x y _ => hs y) hg hgg isCompact_univ fun x _ => mem_iUnion.2 ⟨x, hxA x⟩
  obtain rfl := univ_subset_iff.1 hKO
  have h1 : j.restrOpen univ hO' = j :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (by simp)
  refine ⟨f, h1 ▸ hf, fun k => continuousOn_of_locally_continuousOn fun y _ =>
    ⟨A y, hA y, hxA y, ?_⟩⟩
  refine (((hgp y k).mono fun z hz => ⟨⟨hz.2, hs z⟩, hz.1⟩).mul ((hfc y).mono fun z hz =>
    ⟨⟨hz.2, mem_univ z⟩, (hO z).2 ⟨k, hz.1⟩⟩)).congr fun z _ => ?_
  rw [Pi.mul_apply, mul_assoc, mul_inv_cancel_left₀ (h0 y z)]

end FurtherProofs.Orbifold

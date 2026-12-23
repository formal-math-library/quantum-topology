import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Bridge.Proofs.Surface.CurveSmoothingDisjoint
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.HomotopicTwists
import Canon.Lemmas.Links2.Proofs.Topology.LoopRepresents
import Canon.Lemmas.Topology.DisjointConnectedFamilies
import Canon.Surface.ConjugacyProblem.Proofs.Setting

/-!
# Multicurves of the conjugacy problem

The algorithm for the conjugacy problem lists the elements of a surface group that the curves of a
multicurve carry. Here the curves together form an official multicurve of a closed surface, no two
of them isotopic.

## Main results

* `Published2.Links.ConjugacyMulticurve.isMulticurve_iff`.
-/

open Set Function Topology Surface
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace Published2.Links.ConjugacyMulticurve

/-- The constant loop, joined to the base point by a path, is the unit. -/
theorem fromPath_trans_refl_trans_symm {X : Type*} [TopologicalSpace X] {x z : X} (p : Path x z) :
    FundamentalGroup.fromPath (.mk ((p.trans (.refl z)).trans p.symm)) = 1 := by
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.mk_symm]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans_symm _)

/-- Disjoint simple closed curves that together form a multicurve do not bound discs. -/
theorem not_boundsDisk_of_isMulticurve {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ}
    {c : Fin k → Set X} (hc : ∀ j, IsSimpleClosedCurve (c j)) (hd : Pairwise (Disjoint on c))
    (h : Surface.IsMulticurve (⋃ j, c j)) (j : Fin k) : ¬ BoundsDisk (c j) := by
  obtain ⟨n, d, hd', hdd, he⟩ := h
  obtain ⟨i, hi⟩ := (hc j).isConnected.exists_subset_of_subset_iUnion
    (fun i => (hd' i).1.isCompact.isClosed) hdd (he ▸ subset_iUnion c j)
  obtain ⟨l, hl⟩ := (hd' i).1.isConnected.exists_subset_of_subset_iUnion
    (fun i => (hc i).isCompact.isClosed) hd (he ▸ subset_iUnion d i)
  obtain rfl : j = l := by
    by_contra hne
    obtain ⟨x, hx⟩ := (hc j).isConnected.nonempty
    exact disjoint_left.1 (hd hne) hx (hl (hi hx))
  rw [hi.antisymm hl]
  exact (hd' i).2

/-- The range of a map of the circle is that of its turn. -/
theorem range_eq_of_turn {X : Type*} [TopologicalSpace X] {γ : C(Circle, X)} {δ : ℝ → X}
    (h : ∀ t : ℝ, γ (Circle.exp (2 * Real.pi * t)) = δ t) : range γ = range δ := by
  rw [← (Circle.exp_surjective.comp
    (mul_left_surjective₀ (by positivity : 2 * Real.pi ≠ 0))).range_comp γ]
  exact congrArg range (funext h)

/-- A map of the circle is injective exactly when its turn is injective up to the period. -/
theorem injective_iff_of_turn {X : Type*} [TopologicalSpace X] {γ : C(Circle, X)} {δ : ℝ → X}
    (h : ∀ t : ℝ, γ (Circle.exp (2 * Real.pi * t)) = δ t) :
    Injective γ ↔ ∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have key : ∀ s t : ℝ, Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) ↔
      ∃ n : ℤ, t = s + n := fun s t => by
    rw [eq_comm, Circle.exp_eq_exp]
    exact exists_congr fun n => by
      rw [← mul_comm (2 * Real.pi), ← mul_add, mul_right_inj' hpi]
  constructor
  · intro hi s t he
    rw [← h, ← h] at he
    exact (key s t).1 (hi he)
  · intro hi z w he
    obtain ⟨s, rfl⟩ := (Circle.exp_surjective.comp (mul_left_surjective₀ hpi)) z
    obtain ⟨t, rfl⟩ := (Circle.exp_surjective.comp (mul_left_surjective₀ hpi)) w
    exact (key s t).2 (hi s t ((h s).symm.trans (he.trans (h t))))

/-- **Multicurves agree.** Elements of the group of a closed surface form a multicurve in the sense
of the conjugacy problem exactly when, for some identification of the group with the fundamental
group of a closed surface of that genus, they are the classes of disjoint simple closed curves that
together form an official multicurve and of which no two are isotopic. -/
theorem isMulticurve_iff {G k : ℕ} (C : Fin k → SurfaceGroup G) :
    NormalSurfaces.Conjugacy.IsMulticurve C ↔
      ∃ (S : Type) (_ : TopologicalSpace S) (x : S)
        (e : SurfaceGroup G ≃* FundamentalGroup.Concat S x) (γ : Fin k → C(Circle, S)),
        IsOfType S G 0 0 ∧ (∀ j, IsEmbedding (γ j)) ∧
        (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
        Surface.IsMulticurve (⋃ j, range (γ j)) ∧
        (Pairwise fun i j => ¬ IsotopicB (range (γ i)) (range (γ j))) ∧
        ∀ j, FundamentalGroup.RepresentsLoop (e (C j)).unop (γ j) := by
  constructor
  · rintro ⟨S, _, _, _, _, x, e, c, hS, hrep, hne, hpair⟩
    have hc : ∀ j, Continuous (c j).toFun := fun j => (c j).contMDiff_toFun.continuous
    choose γ hγ using fun j => exists_circleMap_of_periodic (hc j) (c j).periodic
    have hr : ∀ j, range (γ j) = range (c j).toFun := fun j => range_eq_of_turn (hγ j)
    have hemb : ∀ j, IsEmbedding (γ j) := fun j =>
      ((γ j).continuous.isClosedEmbedding
        ((injective_iff_of_turn (hγ j)).2 (c j).injective_mod)).isEmbedding
    have hdis : Pairwise (Disjoint on fun j => range (γ j)) := fun i j hij => by
      simpa only [onFun, hr] using (hpair hij).1
    refine ⟨S, inferInstance, x, e, γ, hS, hemb, hdis, ⟨k, fun j => range (γ j), fun j =>
      ⟨⟨γ j, hemb j, rfl⟩, fun hb => hne j ?_⟩, hdis, rfl⟩, fun i j hij h => (hpair hij).2 ?_,
      fun j => (Topology.loopRepresents_iff_representsLoop (hγ j)).1 (hrep j)⟩
    · obtain ⟨z, hz⟩ := hb.exists_loopHomotopic_const (hc j) (c j).periodic fun t =>
        (hr j).symm.subset (mem_range_self t)
      obtain ⟨ℓ, p, hℓ, h⟩ := loopRepresents_of_loopHomotopic hz (hrep j)
      obtain rfl : ℓ = Path.refl _ := Path.ext (funext fun t => hℓ t)
      exact e.injective ((MulOpposite.unop_injective
        (h.trans (fromPath_trans_refl_trans_symm p))).trans (map_one e).symm)
    · rw [hr, hr] at h
      exact exists_sign_loopHomotopic_of_isotopicB (hc i) (c i).periodic (c i).injective_mod (hc j)
        (c j).periodic (c j).injective_mod h
  · rintro ⟨S, _, x, e, γ, hS, hemb, hdis, hM, hiso, hrep⟩
    obtain ⟨Φ⟩ := hS.nonempty_homeomorph_standard
    have hst : IsOfType (standard G) G 0 0 := isOfType_standard_iff.2 rfl
    have : CompactSpace (standard G) := hst.compactSpace
    have : T2Space S := Φ.symm.t2Space
    have ha : ∀ j, IsSimpleClosedCurve (range (γ j)) := fun j => ⟨γ j, hemb j, rfl⟩
    obtain ⟨F, c, -, hF⟩ := exists_homeomorph_forall_image_eq_range
      (a := fun j => Φ '' range (γ j))
      (fun j => (isSimpleClosedCurve_image_homeomorph Φ _).2 (ha j))
      fun i j hij => (disjoint_image_iff Φ.injective).2 (hdis hij)
    let Ψ : S ≃ₜ standard G := Φ.trans F
    have hΨ : ∀ j, Ψ '' range (γ j) = (c j).range := fun j => by
      rw [← hF, image_image]; rfl
    let e' : SurfaceGroup G ≃* FundamentalGroup.Concat (standard G) (Ψ x) :=
      e.trans (MulEquiv.op (MulEquiv.ofBijective (FundamentalGroup.map (Ψ : C(S, standard G)) x)
        (FundamentalGroup.map_homeomorph_bijective Ψ x)))
    have key : ∀ j, ∃ d : Canon.SimpleClosedCurve (𝓡 2) (standard G),
        d.range = Ψ '' range (γ j) ∧ Canon.LoopRepresents d.toFun (e' (C j)).unop := fun j => by
      let δ : ℝ → standard G := fun t => Ψ (γ j (Circle.exp (2 * Real.pi * t)))
      have hδ : ∀ t : ℝ, (Ψ : C(S, standard G)).comp (γ j) (Circle.exp (2 * Real.pi * t)) = δ t :=
        fun _ => rfl
      have hrδ : range δ = (c j).range := by
        rw [← range_eq_of_turn hδ, ← hΨ, ← range_comp]
        rfl
      obtain ⟨ε, hε, hh⟩ := exists_sign_loopHomotopic (δ := δ) (c j).contMDiff_toFun.continuous
        (c j).periodic (c j).injective_mod (by fun_prop)
        (fun t => by simp only [δ, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi])
        ((injective_iff_of_turn hδ).1 (Ψ.injective.comp (hemb j).injective)) hrδ.subset
      have h := loopRepresents_of_loopHomotopic hh
        ((Topology.loopRepresents_iff_representsLoop hδ).2 ((hrep j).map _))
      rcases hε with rfl | rfl
      · simp only [one_mul] at h
        exact ⟨c j, (hΨ j).symm, h⟩
      · simp only [neg_one_mul] at h
        exact ⟨(c j).reparam _ Canon.SimpleClosedCurve.isParameterChange_neg, by
          rw [Canon.SimpleClosedCurve.range_reparam, hΨ], h⟩
    choose d hd hdrep using key
    have hnb : ∀ j, ¬ BoundsDisk (d j).range := fun j => by
      rw [hd, boundsDisk_image_homeomorph]
      exact not_boundsDisk_of_isMulticurve ha hdis hM j
    refine ⟨standard G, inferInstance, inferInstance, inferInstance, inferInstance, Ψ x, e', d, hst,
      hdrep, fun j hj => ?_, fun i j hij => ⟨?_, fun h => hiso hij ?_⟩⟩
    · have h := hdrep j
      rw [hj, map_one] at h
      obtain ⟨H, hH, h0, h1⟩ := h.exists_homotopy (γ₁ := fun _ => Ψ x)
        ⟨.refl _, .refl _, fun _ => rfl, (fromPath_trans_refl_trans_symm _).symm⟩
        (d j).periodic fun _ => rfl
      exact (d j).not_loopHomotopic_const_of_not_boundsDisk
        (Manifold.Orientation.toOther (standardOrientation G)) (hnb j) (Ψ x)
        ⟨H, H.continuous, h0 0 le_rfl, h1 1 le_rfl, hH⟩
    · show Disjoint (d i).range (d j).range
      rw [hd, hd]
      exact (disjoint_image_iff Ψ.injective).2 (hdis hij)
    · have hj : IsEssentialCurve (d j).range :=
        ⟨(d j).isSimpleClosedCurve_range, hnb j, not_isPeripheralLoop_of_compactSpace _⟩
      have h' := EssentialCurveClass.isotopicB_of_mem
        (mem_of_isHomotopicTo (a := .mk _ hj) ⟨hj, rfl⟩ h) ⟨hj, rfl⟩
      rw [hd, hd] at h'
      simpa [image_image] using h'.image Ψ.symm

end Published2.Links.ConjugacyMulticurve

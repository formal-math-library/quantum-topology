import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Homotopies lifted to a double cover

Let `v` be a map to the circle, continuous on an open set `O` of a space, and let the double cover
of `O` by the square roots of `v` be an open part of a space `Z`.  A homotopy of the first space
that starts with the identity and moves only points of a compact part of `O`, within this part, is
lifted to `Z`.

## Main results

* `HandleCalculus.Gompf.exists_coverLift`: the lifted homotopy.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace HandleCalculus.Gompf

variable {X : Type*} [TopologicalSpace X] {O K : Set X} {v : X → Circle} {H : C(I × X, X)}

/-- The square root of the quotient of the values of a map to the circle along a homotopy. -/
theorem exists_root_homotopy (hv : ContinuousOn v O) (hHO : ∀ t, ∀ x ∈ O, H (t, x) ∈ O)
    (hH0 : ∀ x, H (0, x) = x) (hHK : ∀ t, ∀ x ∉ K, H (t, x) = x) :
    ∃ ρ : I × X → Circle, ContinuousOn ρ (univ ×ˢ O) ∧
      (∀ t, ∀ x ∈ O, ρ (t, x) ^ 2 * v x = v (H (t, x))) ∧ (∀ x, ρ (0, x) = 1) ∧
      ∀ t, ∀ x ∉ K, ρ (t, x) = 1 := by
  classical
  let R : C(I × O, Circle) := ⟨fun p => v (H (p.1, p.2)) / v p.2, by
    refine .div' ?_ ?_
    · exact hv.comp_continuous (by fun_prop) fun p => hHO p.1 p.2 p.2.2
    · exact hv.comp_continuous (by fun_prop) fun p => p.2.2⟩
  have hR0 : ∀ x, R (0, x) = Circle.exp (ContinuousMap.const O (0 : ℝ) x) := fun x => by
    simp [R, hH0]
  let A := Circle.isCoveringMap_exp.liftHomotopy R (.const O 0) hR0
  have hA : ∀ p, Circle.exp (A p) = R p := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts R _ hR0) p
  have hA0 : ∀ x, A (0, x) = 0 := fun x => Circle.isCoveringMap_exp.liftHomotopy_zero R _ hR0 x
  have hAK : ∀ t, ∀ x : O, (x : X) ∉ K → A (t, x) = 0 := fun t x hx => by
    refine (Circle.isCoveringMap_exp.const_of_comp (g := fun t : I => A (t, x)) (by fun_prop)
      (fun s t => ?_) t 0).trans (hA0 x)
    rw [hA, hA]
    simp [R, hHK _ _ hx]
  refine ⟨fun p => if h : p.2 ∈ O then Circle.exp (A (p.1, ⟨p.2, h⟩) / 2) else 1, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun p : (univ ×ˢ O : Set (I × X)) =>
        Circle.exp (A (p.1.1, ⟨p.1.2, p.2.2⟩) / 2) := by fun_prop
    refine this.congr fun p => ?_
    rw [domRestrict_apply, dif_pos p.2.2]
  · intro t x hx
    have h := hA (t, ⟨x, hx⟩)
    simp only [dif_pos hx]
    rw [sq, ← Circle.exp_add, add_halves, h]
    simp [R]
  · intro x
    by_cases hx : x ∈ O
    · simp [hx, hA0]
    · simp [hx]
  · intro t x hx
    by_cases hO : x ∈ O
    · simp [hO, hAK t ⟨x, hO⟩ hx]
    · simp [hO]

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [T2Space X]
  {j : {q : X × Circle // q.1 ∈ O ∧ q.2 ^ 2 = v q.1} → Z}

/-- The part of the cover over a compact set is closed. -/
theorem isClosed_image_cover (hv : ContinuousOn v O) (hj : Continuous j) (hK : IsCompact K)
    (hKO : K ⊆ O) : IsClosed (j '' {q | q.1.1 ∈ K}) := by
  refine IsCompact.isClosed (IsCompact.image ?_ hj)
  rw [Subtype.isCompact_iff]
  have : Subtype.val '' {q : {q : X × Circle // q.1 ∈ O ∧ q.2 ^ 2 = v q.1} | q.1.1 ∈ K} =
      (K ×ˢ univ) ∩ {q | q.2 ^ 2 = v q.1} := by
    ext q
    exact ⟨fun ⟨q', h, e⟩ => e ▸ ⟨⟨h, trivial⟩, q'.2.2⟩,
      fun ⟨h, h'⟩ => ⟨⟨q, hKO h.1, h'⟩, h.1, rfl⟩⟩
  rw [this]
  have hc : IsClosed (K ×ˢ (univ : Set Circle)) := hK.isClosed.prod isClosed_univ
  refine (hK.prod isCompact_univ).of_isClosed_subset ?_ inter_subset_left
  refine ContinuousOn.preimage_isClosed_of_isClosed (f := fun q : X × Circle => (q.2 ^ 2, v q.1))
    ?_ hc (isClosed_diagonal (X := Circle))
  exact .prodMk (by fun_prop) ((hv.mono hKO).comp continuousOn_fst fun q hq => hq.1)

/-- **The lifted homotopy.** -/
theorem exists_coverLift (hv : ContinuousOn v O) (hj : IsOpenEmbedding j) (hK : IsCompact K)
    (hKO : K ⊆ O) (hH0 : ∀ x, H (0, x) = x) (hHK : ∀ t, ∀ x ∉ K, H (t, x) = x)
    (hH : ∀ t, ∀ x ∈ K, H (t, x) ∈ K) :
    ∃ (F : C(I × Z, Z)) (ρ : I × X → Circle), (∀ z, F (0, z) = z) ∧
      (∀ t, ∀ z ∉ j '' {q | q.1.1 ∈ K}, F (t, z) = z) ∧ (∀ x, ρ (0, x) = 1) ∧
      (∀ t, ∀ x ∉ K, ρ (t, x) = 1) ∧ ContinuousOn ρ (univ ×ˢ O) ∧
      ∀ t q, ∃ h, F (t, j q) = j ⟨(H (t, q.1.1), ρ (t, q.1.1) * q.1.2), h⟩ := by
  classical
  have hHO : ∀ t, ∀ x ∈ O, H (t, x) ∈ O := fun t x hx => by
    by_cases hxK : x ∈ K
    · exact hKO (hH t x hxK)
    · rwa [hHK t x hxK]
  obtain ⟨ρ, hρ, hρv, hρ0, hρK⟩ := exists_root_homotopy hv hHO hH0 hHK
  have hmem : ∀ (t : I) (q : {q : X × Circle // q.1 ∈ O ∧ q.2 ^ 2 = v q.1}),
      H (t, q.1.1) ∈ O ∧ (ρ (t, q.1.1) * q.1.2) ^ 2 = v (H (t, q.1.1)) := fun t q =>
    ⟨hHO t _ q.2.1, by rw [mul_pow, q.2.2, hρv t _ q.2.1]⟩
  let g : I × {q : X × Circle // q.1 ∈ O ∧ q.2 ^ 2 = v q.1} → Z := fun p =>
    j ⟨(H (p.1, p.2.1.1), ρ (p.1, p.2.1.1) * p.2.1.2), hmem p.1 p.2⟩
  have hg : Continuous g := hj.continuous.comp <| by
    refine Continuous.subtype_mk (.prodMk (by fun_prop) (.mul ?_ (by fun_prop))) _
    exact hρ.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2.1⟩
  have hgK : ∀ t q, q.1.1 ∉ K → g (t, q) = j q := fun t q hq => congrArg j <| Subtype.ext <|
    Prod.ext (hHK t _ hq) ((congrArg (· * q.1.2) (hρK t _ hq)).trans (one_mul _))
  -- the part that is moved is closed
  have hKc := isClosed_image_cover hv hj.continuous hK hKO
  let F : I × Z → Z := fun p => if h : p.2 ∈ range j then g (p.1, h.choose) else p.2
  have hF : ∀ t q, F (t, j q) = g (t, q) := fun t q => by
    have h : j q ∈ range j := mem_range_self q
    show dite _ _ _ = _
    rw [dif_pos h]
    exact congrArg (fun q => g (t, q)) (hj.injective h.choose_spec)
  have hFK : ∀ t, ∀ z ∉ j '' {q | q.1.1 ∈ K}, F (t, z) = z := fun t z hz => by
    by_cases h : z ∈ range j
    · obtain ⟨q, rfl⟩ := h
      exact (hF t q).trans (hgK t q fun hq => hz ⟨q, hq, rfl⟩)
    · exact dif_neg h
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun ⟨t, z⟩ => by
    by_cases hz : z ∈ range j
    · obtain ⟨q, rfl⟩ := hz
      have hi : IsOpenEmbedding (Prod.map id j : I × _ → I × Z) := IsOpenEmbedding.id.prodMap hj
      refine (hi.continuousAt_iff (x := (t, q))).1 ?_
      exact (hg.congr fun p => (hF p.1 p.2).symm).continuousAt
    · have h : (univ ×ˢ (j '' {q | q.1.1 ∈ K})ᶜ : Set (I × Z)) ∈ 𝓝 (t, z) :=
        (isOpen_univ.prod hKc.isOpen_compl).mem_nhds
          ⟨trivial, fun h => hz (image_subset_range _ _ h)⟩
      refine continuousAt_snd.congr ?_
      filter_upwards [h] with p hp using (hFK p.1 p.2 hp.2).symm
  refine ⟨⟨F, hFc⟩, ρ, fun z => ?_, hFK, hρ0, hρK, hρ, fun t q => ⟨hmem t q, hF t q⟩⟩
  by_cases hz : z ∈ range j
  · obtain ⟨q, rfl⟩ := hz
    exact (hF 0 q).trans (congrArg j (Subtype.ext (Prod.ext (hH0 _)
      ((congrArg (· * q.1.2) (hρ0 _)).trans (one_mul _)))))
  · exact dif_neg hz

end HandleCalculus.Gompf

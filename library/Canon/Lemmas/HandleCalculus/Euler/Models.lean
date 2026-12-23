/-
The Euler characteristics of handlebodies and collars of their boundaries.
-/
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.HandleCalculus.Euler.Gluing
import Canon.Lemmas.HandleCalculus.OneHandlebody.Boundary
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# The Euler characteristics of the pieces of a trisection

The disc with `g` holes is a disc without `g` smaller discs, so the handlebody of genus `g` has
Euler characteristic `1 - g`; its boundary surface has `2 - 2 g`.  The four-dimensional model
with `k` one-handles and its interior have the homotopy type of the handlebody of genus `k`.  The
boundary surface of a set homeomorphic to a handlebody has a collar in it, hence a neighbourhood
that deforms to it.

## Main results

* `HandleCalculus.hasFiniteEuler_of_homeomorph_handlebody`.
* `HandleCalculus.hasFiniteEuler_of_homeomorph_frontier_handlebody`.
* `HandleCalculus.nonempty_homotopyEquiv_interior_model`.
* `HandleCalculus.exists_deformsTo_handlebody_boundary`.
-/

open Set Topology Metric AlgebraicTopology Manifold3
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The disc with holes has Euler characteristic `1 - g`. -/
theorem hasFiniteEuler_discWithHoles (g : ℕ) : HasFiniteEuler (discWithHoles g) (1 - g) := by
  have hR : (0 : ℝ) ≤ (g : ℝ) + 1 := by positivity
  let X : Set ℂ := closedBall 0 ((g : ℝ) + 1)
  have hcon : ContractibleSpace X :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 hR)
  have hi : ∀ i : Fin g, (i : ℝ) + 1 ≤ g := fun i => by exact_mod_cast i.2
  have hmem : ∀ (i : Fin g) (p : closedBall (0 : ℂ) 1), (i : ℂ) + (p : ℂ) / 4 ∈ X := fun i p => by
    have := norm_add_le (i : ℂ) ((p : ℂ) / 4)
    have h2 : ‖(p : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2
    rw [Complex.norm_natCast, norm_div, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num] at this
    exact mem_closedBall_zero_iff.2 (by linarith [hi i])
  have hdist : ∀ (i j : Fin g), i ≠ j → (1 : ℝ) ≤ ‖(i : ℂ) - (j : ℂ)‖ := fun i j hij => by
    have hne : (i : ℤ) - j ≠ 0 := sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h))
    rw [show (i : ℂ) - (j : ℂ) = ((((i : ℤ) - j : ℤ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hsub : discWithHoles g ⊆ X := fun z hz => mem_closedBall_zero_iff.2 hz.1
  let e : Fin g → closedBall (0 : ℂ) 1 × PUnit.{1} → X := fun i p => ⟨_, hmem i p.1⟩
  have hmore := eulerCharacteristic_of_handles
    (X := X) (K := PUnit.{1}) (A := Subtype.val ⁻¹' discWithHoles g)
    ((isClosed_discWithHoles g).preimage continuous_subtype_val) e (fun i => by fun_prop)
    (fun i j p q h => by
      have h' : (i : ℂ) + (p.1 : ℂ) / 4 = (j : ℂ) + (q.1 : ℂ) / 4 := congrArg Subtype.val h
      have hij : i = j := by
        by_contra hne
        have h1 : (i : ℂ) - (j : ℂ) = (q.1 : ℂ) / 4 - (p.1 : ℂ) / 4 := by linear_combination h'
        have h2 := hdist i j hne
        rw [h1] at h2
        have h3 := norm_sub_le ((q.1 : ℂ) / 4) ((p.1 : ℂ) / 4)
        have hp : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
        have hq : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
        rw [norm_div, norm_div, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num] at h3
        linarith
      subst hij
      exact ⟨rfl, Prod.ext (Subtype.ext (by linear_combination 4 * h')) rfl⟩)
    (fun x => by
      by_cases hx : (x : ℂ) ∈ discWithHoles g
      · exact Or.inl hx
      · simp only [discWithHoles, mem_ofPred_eq, not_and, not_forall, not_le] at hx
        obtain ⟨k, hk, hlt⟩ := hx (mem_closedBall_zero_iff.1 x.2)
        refine Or.inr ⟨⟨k, hk⟩, (⟨4 * ((x : ℂ) - k), mem_closedBall_zero_iff.2 ?_⟩, ⟨⟩),
          Subtype.ext ?_⟩
        · rw [norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
          linarith
        · show (k : ℂ) + 4 * ((x : ℂ) - k) / 4 = x
          ring)
    (fun i p => by
      have hp : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
      have h4 : ‖(p.1 : ℂ) / 4‖ = ‖(p.1 : ℂ)‖ / 4 := by
        rw [norm_div, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
      constructor
      · intro h
        have h1 := h.2 i i.2
        rw [show ((e i p : X) : ℂ) - (i : ℕ) = (p.1 : ℂ) / 4 by simp [e], h4] at h1
        linarith
      · intro h
        refine ⟨mem_closedBall_zero_iff.1 (e i p).2, fun k hk => ?_⟩
        rw [show ((e i p : X) : ℂ) - (k : ℕ) = ((i : ℂ) - k) + (p.1 : ℂ) / 4 by simp [e]; ring]
        by_cases hki : k = i
        · rw [hki, sub_self, zero_add, h4, h]
        · have h1 := hdist i ⟨k, hk⟩ fun h' => hki (by rw [h'])
          have h2 := norm_sub_le (((i : ℂ) - k) + (p.1 : ℂ) / 4) ((p.1 : ℂ) / 4)
          rw [add_sub_cancel_right, h4, h] at h2
          linarith)
    (isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
  have hA := hmore.1.2 ⟨1, isHomologyFinite_of_contractibleSpace⟩
  have heq := hmore.2 hA
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace X,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace PUnit] at heq
  obtain ⟨N, hN⟩ := hA
  exact HasFiniteEuler.of_homeomorph ⟨N, hN, by linarith⟩
    (SingularHomology.subspaceHomeomorph _ hsub fun _ => Iff.rfl).symm

/-- A set homeomorphic to the handlebody of genus `g` has Euler characteristic `1 - g`. -/
theorem hasFiniteEuler_of_homeomorph_handlebody {F : Type} [TopologicalSpace F] {g : ℕ}
    (e : F ≃ₜ handlebody g) : HasFiniteEuler F (1 - g) := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  exact (hasFiniteEuler_discWithHoles g).prod_contractible.of_homeomorph
    (e.trans (Homeomorph.Set.prod _ _))

/-- A closed surface homeomorphic to the boundary of the handlebody of genus `g` has Euler
characteristic `2 - 2 g`. -/
theorem hasFiniteEuler_of_homeomorph_frontier_handlebody {S : Type} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : ℕ}
    (e : S ≃ₜ frontier (handlebody g)) : HasFiniteEuler S (2 - 2 * g) := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 2) S
  refine ⟨N, hN, ?_⟩
  rw [eulerCharacteristic_eq_of_homeomorph e,
    (isOfType_frontier_handlebody g).eulerCharacteristic_eq_of_punctured]
  simp

/-- The model with `k` one-handles has the homotopy type of a handlebody of genus `k`. -/
theorem nonempty_homotopyEquiv_model (k : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (Trisection.model k) (handlebody k)) := by
  obtain ⟨e, -⟩ := exists_homeomorph_smoothHandlebody_handlebody k
  exact ⟨(OneHandlebody.homotopyEquiv k).trans e.toHomotopyEquiv⟩

/-- The interior of the model has the same homotopy type. -/
theorem nonempty_homotopyEquiv_interior_model (k : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(interior (Trisection.model k)) (handlebody k)) := by
  let := OneHandlebody.chartedSpace k
  have := OneHandlebody.isManifold k
  have : CompactSpace (Trisection.model k) :=
    isCompact_iff_compactSpace.1 (Model.isCompact_model k)
  obtain ⟨e, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 4) (F := Trisection.model k)
  have himg : (Subtype.val : Trisection.model k → EuclideanSpace ℝ (Fin 4)) ''
      (𝓡∂ 4).interior (Trisection.model k) = interior (Trisection.model k) := by
    rw [Model.interior_model]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (OneHandlebody.isInteriorPoint_iff k x).1 hx
    · intro hq
      exact ⟨⟨q, Model.mem_model_iff.2 (le_of_lt hq)⟩,
        (OneHandlebody.isInteriorPoint_iff k _).2 hq, rfl⟩
  exact (nonempty_homotopyEquiv_model k).map
    (((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr himg)).symm.toHomotopyEquiv.trans e).trans

/-- **The boundary surface of a handlebody in a space has a neighbourhood in it that deforms to
it.** -/
theorem exists_deformsTo_handlebody_boundary {X : Type} [TopologicalSpace X] [T2Space X] {g : ℕ}
    {F S : Set X} (hSF : S ⊆ F) (e : F ≃ₜ handlebody g)
    (he : ∀ x : F, (x : X) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)) :
    ∃ W : Set X, IsOpen W ∧ DeformsTo (F ∩ W) S := by
  have : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  have : CompactSpace F := e.symm.compactSpace
  have hmfd : TopManifold.IsTopologicalManifold 3 F :=
    TopManifold.isTopologicalManifold_of_compactSpace
      (exists_halfSpaceChart_of_homeomorph_handlebody e)
  obtain ⟨κ, hκ, hκ0, -, hκo⟩ := TopManifold.exists_boundaryCollar hmfd
  let J : Set ℝ := Ico 0 1
  have hJI : ∀ t : J, (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => ⟨t.2.1, t.2.2.le⟩
  let ι : TopManifold.boundary 3 F × J → TopManifold.boundary 3 F × I :=
    fun p => (p.1, ⟨p.2, hJI p.2⟩)
  have hι : IsEmbedding ι := IsEmbedding.id.prodMap
    (IsEmbedding.inclusion (show J ⊆ Icc (0 : ℝ) 1 from fun t ht => ⟨ht.1, ht.2.le⟩))
  let θ : TopManifold.boundary 3 F × J → X := fun p => (κ (ι p) : X)
  have hθ : IsEmbedding θ := IsEmbedding.subtypeVal.comp (hκ.isEmbedding.comp hι)
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 hκo
  have hr : range θ = F ∩ W := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(κ (ι p)).2, ?_⟩
      have : κ (ι p) ∈ Subtype.val ⁻¹' W := hWeq.symm ▸ ⟨ι p, p.2.2.2, rfl⟩
      exact this
    · rintro ⟨hxF, hxW⟩
      obtain ⟨⟨y, t⟩, ht, hyt⟩ := hWeq.subset (show (⟨x, hxF⟩ : F) ∈ Subtype.val ⁻¹' W from hxW)
      exact ⟨(y, ⟨t, t.2.1, ht⟩), congrArg Subtype.val hyt⟩
  obtain ⟨W', hW', -, hdef⟩ := exists_deformsTo_of_collar (convex_Ico 0 1)
    (show (0 : ℝ) ∈ J from ⟨le_rfl, zero_lt_one⟩) hθ hW hr isOpen_univ (DeformsTo.refl univ)
  refine ⟨W', hW', ?_⟩
  have hend : (fun y => θ (y, ⟨0, show (0 : ℝ) ∈ J from ⟨le_rfl, zero_lt_one⟩⟩)) '' univ = S := by
    have hκ0' : ∀ y, θ (y, ⟨0, show (0 : ℝ) ∈ J from ⟨le_rfl, zero_lt_one⟩⟩) = ((y : F) : X) :=
      fun y => congrArg Subtype.val (hκ0 y)
    ext x
    simp only [image_univ, mem_range, hκ0']
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact (he y).2 ((mem_boundary_iff_of_homeomorph_handlebody e y).1 hy)
    · intro hx
      exact ⟨⟨⟨x, hSF hx⟩, (mem_boundary_iff_of_homeomorph_handlebody e _).2 ((he _).1 hx)⟩, rfl⟩
  rwa [hend] at hdef

end HandleCalculus

end

/-
The first handlebody of a Heegaard splitting as a bordism.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Inside
import Canon.Lemmas.WRT.HeegaardPairing

/-!
# The first handlebody of a splitting as a bordism

A Heegaard splitting of the 3-sphere along a surface `F` contains the interiors of its handlebodies
and a two-sided collar of `F`.  The closed first handlebody, the complement of the interior of the
second, is a compact 3-manifold with boundary, and the negative half of the two-sided collar is a
collar of its boundary.

## Main results

* `FurtherNotions.QuantumAction.exists_handlebody`: the closed first handlebody as a bordism from the
  empty surface to every surface diffeomorphic to `F`.
* `FurtherNotions.QuantumAction.exists_isInside`: the first handlebody is the inside of every such
  bordism.
* `FurtherNotions.QuantumAction.exists_handlebody_isInside`: both together.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Set WRT FurtherNotions.ColouredCylinder

noncomputable section

namespace FurtherNotions.QuantumAction

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- The interior of the closed first handlebody is the first handlebody. -/
theorem interior_compl_upper :
    interior (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ = s.lower := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal (fun x hx =>
    Set.disjoint_left.1 s.isSplittingCollar.disjoint hx) s.lower.2)
  by_contra hl
  obtain ⟨⟨a, t⟩, ⟨-, rfl⟩, rfl⟩ : x ∈ s.bicollar '' (univ ×ˢ {0}) :=
    s.image_zero ▸ fun h => h.elim hl (interior_subset hx)
  have hc : Continuous fun t : ℝ => s.bicollar (a, t) :=
    s.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  obtain ⟨t, ht, ht0⟩ := ((hc.continuousAt.eventually (isOpen_interior.mem_nhds hx)).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact interior_subset ht (s.mem_upper a t ht0)

variable (S : ClosedOrientedManifold 2) {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier}

section

variable {S} {H : BordismB (ClosedOrientedManifold.empty 2) S}
  {j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The inside of the closed first handlebody.**  If `j` embeds the bordism `H` in the sphere as
the closed first handlebody, the first handlebody is the inside of `H`. -/
theorem exists_isInside (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ j) (hji : Injective j)
    (hjo : H.orientation.Preserves s.orientation j) (hjr : range j =
      (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)
    (hjb : ∀ x, j (H.outEnd (e x)) = s.bicollar (x, 0)) :
    ∃ ι : s.lower → H.carrier, (∀ y, j (ι y) = y) ∧ IsInside s.lowerOrientation H ι := by
  have hjl : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ j w := fun w hw =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hw
      (Filter.Eventually.of_forall fun y => hj.contMDiffAt) (hjo w).bijective_mfderiv
  have hex : ∀ y : s.lower, ∃ w, j w = y := fun y => hjr.ge
    ((interior_compl_upper s).ge.trans interior_subset y.2)
  choose ι hι using hex
  have hιint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint (ι y) := fun y =>
    (isInteriorPoint_iff_notMem_outCollar H _).2 fun ⟨⟨t, z⟩, ht, hz⟩ => by
      obtain rfl : t = Manifold.halfLineMk 0 :=
        (Manifold.halfLineMk_coord t).symm.trans (congrArg _ ht)
      have h : (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = s.bicollar (e.symm z, 0) := by
        rw [← hι, ← hz, ← hjb, e.apply_symm_apply]
        rfl
      exact (s.image_zero ▸ ⟨(e.symm z, 0), ⟨mem_univ _, rfl⟩, h.symm⟩ :
        (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
          ((s.lower : Set _) ∪ (s.upper : Set _))ᶜ) (Or.inl y.2)
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : s.lower → _) :=
    Manifold.isLocalDiffeomorph_subtype_val _
  have hcomp : j ∘ ι = Subtype.val := funext hι
  have hιl : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ ι := fun y =>
    Manifold.isLocalDiffeomorphAt_of_comp_left hji (hjl _ (hιint y)) (hcomp ▸ hval y)
  refine ⟨ι, hι, hιl, fun y y' h => Subtype.ext ((hι y).symm.trans ((congrArg j h).trans (hι y'))),
    fun y => Manifold.Orientation.PreservesAt.of_comp_left (g := j) (hjo _)
      (hcomp ▸ s.preserves_lower y) ((hjl _ (hιint y)).mdifferentiableAt (by simp))
      ((hιl y).mdifferentiableAt (by simp)), ?_⟩
  refine Subset.antisymm (range_subset_iff.2 hιint) fun w hw => ?_
  have h : j w ∈ (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [← interior_compl_upper, ← hjr, mem_interior_iff_mem_nhds]
    exact (hjl w hw).range_mem_nhds
  exact ⟨⟨j w, h⟩, hji (hι _)⟩

end

variable (he : oF.Preserves S.orientation e)
include he

/-- The two-sided collar with the height first, over a surface diffeomorphic to `F`, preserves
orientation: exchanging the height and the point of a surface does. -/
theorem preserves_bicollar_swap : (Manifold.lineOrientation.prod S.orientation).Preserves
    s.orientation fun p : ℝ × S.carrier => s.bicollar (e.symm p.2, p.1) := fun p => by
  have h1 : (Manifold.lineOrientation.prod S.orientation).PreservesAt
      (Skein.thickenedOrientation S.orientation) Prod.swap p :=
    Manifold.lineOrientation.preserves_prod_swap_of_even S.orientation (by simp) p
  have h2 : (Skein.thickenedOrientation S.orientation).Preserves (Skein.thickenedOrientation oF)
      (Prod.map e.symm (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.diffeomorph_symm he)
      (Manifold.Orientation.Preserves.id _) (e.symm.mdifferentiable (by simp)) mdifferentiable_id
  have d1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.swap : ℝ × S.carrier → S.carrier × ℝ) p :=
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have d2 : MDifferentiable ((𝓡 2).prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ))
      (Prod.map e.symm (id : ℝ → ℝ)) := (e.symm.mdifferentiable (by simp)).prodMap
        mdifferentiable_id
  exact Manifold.Orientation.PreservesAt.comp (s.preserves _)
    (Manifold.Orientation.PreservesAt.comp (h2 p.swap) h1 (d2 _) d1)
    (s.isLocalDiffeomorph.contMDiff.mdifferentiable (n := ∞) (by simp) _) ((d2 _).comp p d1)

/-- **The first handlebody as a bordism.**  The closed first handlebody is a bordism from the empty
surface to `S`, smoothly embedded in the sphere with its orientation, whose collar is near the
boundary the negative half of the two-sided collar of the splitting. -/
theorem exists_handlebody :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) S)
      (j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ j ∧ Injective j ∧ H.orientation.Preserves s.orientation j ∧
      range j = (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∧
      (∀ x, j (H.outEnd (e x)) = s.bicollar (x, 0)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.carrier, Manifold.halfLineCoord p.1 < ε →
        j (H.outCollar p) = s.bicollar (e.symm p.2, -Manifold.halfLineCoord p.1) := by
  -- the sphere over the half-space
  let Ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  let oX := Manifold.OverHalfSpace.orientation (2 + 1) s.orientation
  have hΨ : s.orientation.Preserves oX Ψ := Manifold.ModelChange.preserves_equiv _ _ _
  let γ : ℝ × S.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => s.bicollar (e.symm p.2, p.1)
  have hγ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ γ := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ S.carrier ∞).trans
        (e.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞))).isLocalDiffeomorph p)
      (s.isLocalDiffeomorph _)
  have hγo := preserves_bicollar_swap s S he
  have hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (Ψ ∘ γ) := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (hγ p) (Ψ.isLocalDiffeomorph _)
  have hβo : (Manifold.lineOrientation.prod S.orientation).Preserves oX (Ψ ∘ γ) := fun p =>
    Manifold.Orientation.PreservesAt.comp (hΨ _) (hγo p)
      (Ψ.mdifferentiable (by simp) _) ((hγ p).mdifferentiableAt (by simp))
  have hneg : ∀ p : ℝ × S.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2))
      (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun q : ℝ × S.carrier => (-q.1, q.2)) p := fun p =>
    ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.prodCongr
      (Diffeomorph.refl (𝓡 2) S.carrier ∞)).isLocalDiffeomorph p
  -- the closed handlebody cut out of the sphere along the negative half of the collar
  have hcl : IsClosed (Ψ '' (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) :=
    (s.upper.2.isClosed_compl.isCompact.image Ψ.continuous).isClosed
  have hP : interior (Ψ '' (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) =
      Ψ '' (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    (Ψ.toHomeomorph.image_interior _).symm.trans (congrArg _ (interior_compl_upper s))
  obtain ⟨H, j, hjs, hji, hjr, hjl, -, ε, hε, -, hcol⟩ := exists_of_bicollars oX
    (ClosedOrientedManifold.empty 2) S (fun p => isEmptyElim p.2) (fun p => (Ψ ∘ γ) (-p.1, p.2))
    (Ψ '' (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) one_pos
    hcl.isCompact
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun p => isEmptyElim p.2)
    (fun p _ => IsLocalDiffeomorphAt.comp _ _ (hneg p) (hβ _)) (fun p => isEmptyElim p.2)
    (fun p _ q _ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (s.injective (Ψ.injective h))
      exact Prod.ext (neg_injective h2) (e.symm.injective h1))
    (Set.disjoint_left.2 fun x ⟨p, _⟩ => isEmptyElim p.2) (fun p => isEmptyElim p.2)
    (fun p _ => Manifold.Orientation.PreservesAt.halfCollar_neg (hβo _)
      ((hβ _).mdifferentiableAt (by simp))) (fun p => isEmptyElim p.2)
    (fun p _ => by
      refine (Function.Injective.mem_set_image (f := Ψ) Ψ.injective).trans ?_
      rw [mem_compl_iff, SetLike.mem_coe, s.isSplittingCollar.mem_right_iff, not_lt,
        Left.neg_nonpos_iff])
    (fun x hx => by
      rw [frontier, hP, hcl.closure_eq] at hx
      obtain ⟨⟨y, hy, rfl⟩, hyl⟩ := hx
      obtain ⟨⟨a, t⟩, ⟨-, rfl⟩, rfl⟩ : y ∈ s.bicollar '' (univ ×ˢ {0}) :=
        s.image_zero ▸ fun h => h.elim (fun h => hyl ⟨y, h, rfl⟩) hy
      refine Or.inr ⟨(0, e a), rfl, ?_⟩
      show Ψ (s.bicollar (e.symm (e a), -0)) = _
      rw [e.symm_apply_apply, neg_zero])
  have hcol' : ∀ p : EuclideanHalfSpace 1 × S.carrier, Manifold.halfLineCoord p.1 < ε →
      (Ψ.symm ∘ j) (H.outCollar p) = γ (-Manifold.halfLineCoord p.1, p.2) := fun p hp =>
    (congrArg Ψ.symm (hcol p hp)).trans (Ψ.symm_apply_apply _)
  have hjs' : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (Ψ.symm ∘ j) := Ψ.symm.contMDiff.comp hjs
  refine ⟨H, Ψ.symm ∘ j, hjs', Ψ.symm.injective.comp hji, fun w => ?_, ?_, fun x => ?_, ε, hε,
    hcol'⟩
  · by_cases hw : (𝓡∂ (2 + 1)).IsInteriorPoint w
    · exact (Manifold.Orientation.Preserves.diffeomorph_symm hΨ _).comp (hjl w hw).2
        (Ψ.symm.mdifferentiable (by simp) _) ((hjl w hw).1.mdifferentiableAt (by simp))
    · obtain ⟨p, hp, rfl⟩ := not_not.1 fun h => hw ((isInteriorPoint_iff_notMem_outCollar H w).2 h)
      have hpε : {q : EuclideanHalfSpace 1 × S.carrier | Manifold.halfLineCoord q.1 < ε} ∈ 𝓝 p :=
        (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
          continuous_const).mem_nhds ((show p.1.1 0 = 0 from hp).trans_lt hε)
      have h := (Manifold.Orientation.PreservesAt.halfCollar_neg (hγo _)
        ((hγ _).mdifferentiableAt (by simp)) (p := p)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hpε fun q hq => (hcol' q hq).symm)
      exact Manifold.Orientation.preservesAt_neg_neg_iff.1
        (Manifold.Orientation.PreservesAt.of_comp_right (H.reverses_outCollar p) h
          (hjs'.mdifferentiable (by simp) _)
          ((H.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp)))
  · rw [range_comp, hjr]
    exact Ψ.symm_image_image _
  · have h0 := Manifold.halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))
    refine (hcol' (Manifold.halfLineMk 0, e x) (h0.trans_lt hε)).trans ?_
    show s.bicollar (e.symm (e x), -Manifold.halfLineCoord (Manifold.halfLineMk 0)) = _
    rw [h0, neg_zero, e.symm_apply_apply]

/-- **The first handlebody and its collar.**  The closed first handlebody `H` as a bordism and the
first handlebody as its inside: near the boundary the collar of `H` is the two-sided collar of the
splitting. -/
theorem exists_handlebody_isInside :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) S)
      (j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ι : s.lower → H.carrier)
      (ε : ℝ), ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ j ∧ Injective j ∧
      H.orientation.Preserves s.orientation j ∧
      range j = (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∧
      (∀ x, j (H.outEnd (e x)) = s.bicollar (x, 0)) ∧ (∀ y, j (ι y) = y) ∧
      IsInside s.lowerOrientation H ι ∧ 0 < ε ∧ ∀ (x : F) (t : ℝ) (ht : t < 0), -ε < t →
        ι ⟨s.bicollar (x, t), s.mem_lower x t ht⟩ =
          H.outCollar (Manifold.halfLineMk (-t), e x) := by
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, ε, hε, hcol⟩ := exists_handlebody s S he
  obtain ⟨ι, hjι, hι⟩ := exists_isInside s hj hji hjo hjr hjb
  refine ⟨H, j, ι, ε, hj, hji, hjo, hjr, hjb, hjι, hι, hε, fun x t ht htε => hji ?_⟩
  have h0 := Manifold.halfLineCoord_mk_of_nonneg (neg_pos.2 ht).le
  rw [hjι, hcol _ (h0.trans_lt (neg_lt.1 htε)), h0, neg_neg, e.symm_apply_apply]

end FurtherNotions.QuantumAction

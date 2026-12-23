/-
Surgery along a submanifold with trivial normal bundle.
-/
import Canon.Lemmas.Bordism.OpenSurgery.LevelCut
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.FibreEnd

/-!
# Surgery along the fibre of a tube

Let `τ : ℝ^j × F → N` be a tube about a closed submanifold of a closed oriented manifold, and let
the map `f` of `N` be, along the tube, a function of the normal coordinate and of a map `u` of `F`.
If `u` extends over an open manifold with the end `F`, then `f` is bordant to a map which takes no
value of `f` near the core of the tube, but only values off it and values of the function off the
core.

## Main results

* `FurtherTheorems.StableTheory.exists_isBordantMap_fibreSurgery`: the surgery.
* `FurtherTheorems.StableTheory.exists_isBordantMap_cubeSurgery`: the surgery for a tube over a cube.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The coordinates of the two factors in one half-space. -/
theorem exists_sumEquiv {j q m : ℕ} (h : j + q = m) :
    ∃ e : Fin j ⊕ Fin (q + 1) ≃ Fin (m + 1), e (Sum.inr 0) = 0 := by
  subst h
  let e₀ : Fin j ⊕ Fin (q + 1) ≃ Fin (j + q + 1) := finSumFinEquiv
  exact ⟨e₀.trans (Equiv.swap (e₀ (Sum.inr 0)) 0), Equiv.swap_apply_left _ _⟩

/-- The product of a Euclidean space and a manifold without boundary is diffeomorphic to a
manifold without boundary charted over the half-space. -/
theorem exists_diffeomorph_halfSpace {j q m : ℕ} (h : j + q = m) (Q : Type) [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin (q + 1))) Q] [IsManifold (𝓡 (q + 1)) ∞ Q] :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) P)
      (_ : IsManifold (𝓡∂ (m + 1)) ∞ P) (_ : BoundarylessManifold (𝓡∂ (m + 1)) P),
      Nonempty ((EuclideanSpace ℝ (Fin j) × Q) ≃ₘ^∞⟮(𝓡 j).prod (𝓡 (q + 1)), 𝓡∂ (m + 1)⟯ P) := by
  obtain ⟨ν, hν⟩ := exists_sumEquiv h
  have : IsManifold (𝓡 (q + 1)) 1 Q := IsManifold.of_le (n := ∞) (by simp)
  exact ⟨Manifold.EuclideanProdOverHalfSpace ν hν
      (EuclideanSpace ℝ (Fin j) × Manifold.OverHalfSpace (q + 1) Q), inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨(Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 j) (EuclideanSpace ℝ (Fin j)) ∞)
      (Manifold.OverHalfSpace.diffeomorph (q + 1) Q ∞)).trans
      (Manifold.EuclideanProdOverHalfSpace.diffeomorph ν hν _ ∞)⟩⟩

/-- **Surgery along the fibre of a tube.** -/
theorem exists_isBordantMap_fibreSurgery {m j q : ℕ} (hjq : j + q = m)
    (N : ClosedOrientedManifold m) (F : ClosedOrientedManifold q) [Nonempty F.carrier]
    (oV : Manifold.Orientation (𝓡 j) (EuclideanSpace ℝ (Fin j)))
    (τ : EuclideanSpace ℝ (Fin j) × F.carrier → N.carrier) (hτi : Injective τ)
    (hτd : ∀ p, IsLocalDiffeomorphAt ((𝓡 j).prod (𝓡 q)) (𝓡 m) ∞ τ p)
    (hτo : ∀ p, (oV.prod F.orientation).PreservesAt N.orientation τ p)
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(N.carrier, Y))
    (u : C(F.carrier, Z)) (hu : IsEndExtendable u) (G : C(EuclideanSpace ℝ (Fin j) × Z, Y))
    (hf : ∀ p, f (τ p) = G (p.1, u p.2)) :
    ∃ (L : ClosedOrientedManifold m) (f₁ : C(L.carrier, Y)), IsBordantMap f f₁ ∧
      range f₁ ⊆ f '' (τ '' {p | ‖p.1‖ < 1 / 4})ᶜ ∪ G '' {y | 1 / 4 ≤ ‖y.1‖} := by
  obtain ⟨Q, _, _, _, _, _, oQ, e, v, hei, hed, heo, hec, heK, hev⟩ := hu
  have : IsManifold (𝓡 (q + 1)) 1 Q := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 q) 1 F.carrier := IsManifold.of_le (n := ∞) (by simp)
  let V := EuclideanSpace ℝ (Fin j)
  obtain ⟨P, _, _, _, _, ⟨toP⟩⟩ := exists_diffeomorph_halfSpace hjq Q
  have : IsManifold ((𝓡 j).prod (𝓡 (q + 1))) 1 (V × Q) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (m + 1)) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space P := toP.toHomeomorph.symm.isEmbedding.t2Space
  have : SigmaCompactSpace P := toP.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  obtain ⟨oVQ, hoVQ⟩ := exists_preservesAt_fibreEnd (F := F.carrier) (Q := Q) oV hed heo
  obtain ⟨oP, hoP, -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oVQ toP
  let b : ℝ × (V × F.carrier) → P := fun r => toP (fibreEnd V e r)
  have hbsets : ∀ S : Set (ℝ × (V × F.carrier)), b '' S = toP '' (fibreEnd V e '' S) :=
    fun S => (image_image _ _ _).symm
  have hed' := fun r => isLocalDiffeomorphAt_fibreEnd (V := V) hed r
  let π : P → V := fun p => (toP.symm p).1
  have hπd : ∀ y, Surjective (mfderiv (𝓡∂ (m + 1)) (𝓡 j) π y) := fun y w => by
    obtain ⟨w', hw'⟩ := ((toP.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)).2
      ((w, (0 : EuclideanSpace ℝ (Fin (q + 1)))) : V × EuclideanSpace ℝ (Fin (q + 1)))
    refine ⟨w', ?_⟩
    rw [show π = Prod.fst ∘ toP.symm from rfl, mfderiv_comp y mdifferentiableAt_fst
      (toP.symm.mdifferentiable (by simp) y), mfderiv_fst]
    exact congrArg Prod.fst hw'
  obtain ⟨L, f₁, hf₁, hr⟩ := exists_isBordantMap_tubeSurgery N oV F.orientation τ hτi hτd hτo
    oP π (contMDiff_fst.comp toP.symm.contMDiff) hπd b
    (fun r r' h => injective_fibreEnd hei (toP.injective h))
    (fun r => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) P (hed' r) (toP.isLocalDiffeomorph _))
    (fun r => Manifold.Orientation.PreservesAt.comp (g := toP) (hoP _) (hoVQ r)
      (toP.mdifferentiable (by simp) _) ((hed' r).mdifferentiableAt (by simp)))
    (fun r => congrArg Prod.fst (toP.symm_apply_apply (fibreEnd V e r)))
    (fun s₀ => by
      rw [hbsets]
      exact toP.toHomeomorph.isClosedMap _ (isClosed_fibreEnd_image hec s₀))
    (fun s₀ r => by
      have h := (isCompact_fibreEnd_piece (V := V)
        (IsLocalDiffeomorph.isLocalHomeomorph hed) heK s₀ r).image toP.continuous
      convert h using 1
      rw [hbsets]
      ext y
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨toP.symm y, ⟨h1, fun h => h2 ⟨_, h, toP.apply_symm_apply y⟩⟩,
          toP.apply_symm_apply y⟩
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        refine ⟨?_, fun ⟨w, hw, he⟩ => h2 (toP.injective he ▸ hw)⟩
        show ‖(toP.symm (toP z)).1‖ ≤ r
        rw [toP.symm_apply_apply]
        exact h1)
    f (G.comp ⟨fun p => ((toP.symm p).1, v (toP.symm p).2),
      toP.symm.continuous.fst.prodMk (v.continuous.comp toP.symm.continuous.snd)⟩)
    (fun r => by
      show f (τ r.2) = G ((toP.symm (toP (fibreEnd V e r))).1,
        v (toP.symm (toP (fibreEnd V e r))).2)
      rw [toP.symm_apply_apply, hf]
      exact congrArg (fun z => G (r.2.1, z)) (hev (-r.1, r.2.2)).symm)
  refine ⟨L, f₁, hf₁, hr.trans (union_subset_union_right _ ?_)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨((toP.symm y).1, v (toP.symm y).2), hy, rfl⟩

/-- **Surgery along the core of a tube over a cube.**  The tube need only be defined near its core,
where the map is a function of the normal coordinate and of a map of the core. -/
theorem exists_isBordantMap_cubeSurgery {m j q : ℕ} (hjq : j + q = m)
    (N : ClosedOrientedManifold m) (F : ClosedOrientedManifold q)
    (w : Manifold.Orientation 𝓘(ℝ, Fin j → ℝ) (Fin j → ℝ)) (T : (Fin j → ℝ) × F.carrier → N.carrier)
    {δ : ℝ} (hδ : 0 < δ) (hTi : InjOn T {p | ∀ l, |p.1 l| < δ})
    (hTd : ∀ p, (∀ l, |p.1 l| < δ) →
      IsLocalDiffeomorphAt (𝓘(ℝ, Fin j → ℝ).prod (𝓡 q)) (𝓡 m) ∞ T p)
    (hTo : ∀ p, (∀ l, |p.1 l| < δ) → (w.prod F.orientation).PreservesAt N.orientation T p)
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(N.carrier, Y))
    (u : C(F.carrier, Z)) (hu : IsEndExtendable u) (G : C((Fin j → ℝ) × Z, Y))
    (hf : ∀ p, (∀ l, |p.1 l| < δ) → f (T p) = G (p.1, u p.2)) :
    ∃ (L : ClosedOrientedManifold m) (f₁ : C(L.carrier, Y)), IsBordantMap f f₁ ∧
      range f₁ ⊆ f '' (T '' {p | p.1 = 0})ᶜ ∪ G '' {y | y.1 ≠ 0 ∧ ∀ l, |y.1 l| < δ} := by
  rcases isEmpty_or_nonempty F.carrier with hF | hF
  · exact ⟨N, f, IsBordantMap.refl f, fun _ ⟨x, hx⟩ =>
      Or.inl ⟨x, fun ⟨p, _, _⟩ => hF.elim p.2, hx⟩⟩
  obtain ⟨sq, hsq, hsq0, hsqδ, hsqi, hsqd⟩ := Manifold.exists_squash_cube j hδ
  let e : EuclideanSpace ℝ (Fin j) ≃L[ℝ] (Fin j → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ => ℝ
  let s : EuclideanSpace ℝ (Fin j) → Fin j → ℝ := fun v => sq (e v)
  have hs : ContDiff ℝ ∞ s := hsq.comp e.contDiff
  have hsm : ContMDiff (𝓡 j) 𝓘(ℝ, Fin j → ℝ) ∞ s := hs.contMDiff
  have hsb : ∀ v, Bijective (mfderiv (𝓡 j) 𝓘(ℝ, Fin j → ℝ) s v) := fun v => by
    have h := fderiv_comp v ((hsq.differentiable (by simp)) (e v)) e.differentiableAt
    rw [mfderiv_eq_fderiv]
    rw [show s = sq ∘ e from rfl, h, e.fderiv]
    exact (hsqd (e v)).comp e.bijective
  have hsd : ∀ v, IsLocalDiffeomorphAt (𝓡 j) 𝓘(ℝ, Fin j → ℝ) ∞ s v := fun v =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hsm y) (hsb v)
  have hsmd : ∀ v, MDifferentiableAt (𝓡 j) 𝓘(ℝ, Fin j → ℝ) s v := fun v =>
    (hsm v).mdifferentiableAt (by simp)
  let oV := w.comap s (hsm.of_le (by simp)) hsb
  have hoV : oV.Preserves w s := Manifold.Orientation.preserves_comap _ _ _ _
  let τ : EuclideanSpace ℝ (Fin j) × F.carrier → N.carrier := fun p => T (s p.1, p.2)
  have hc : ∀ p : EuclideanSpace ℝ (Fin j) × F.carrier, ∀ l, |(s p.1, p.2).1 l| < δ :=
    fun p l => hsqδ _ l
  have : IsManifold (𝓡 q) 1 F.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hsp : ∀ p : EuclideanSpace ℝ (Fin j) × F.carrier,
      IsLocalDiffeomorphAt ((𝓡 j).prod (𝓡 q)) (𝓘(ℝ, Fin j → ℝ).prod (𝓡 q)) ∞
        (Prod.map s (id : F.carrier → F.carrier)) p := fun p =>
    (hsd p.1).prodMap ((Diffeomorph.refl (𝓡 q) F.carrier ∞).isLocalDiffeomorph p.2)
  obtain ⟨L, f₁, hf₁, hr⟩ := exists_isBordantMap_fibreSurgery hjq N F oV τ
    (fun p p' h => by
      have h1 := Prod.mk.inj (hTi (hc p) (hc p') h)
      exact Prod.ext (e.injective (hsqi h1.1)) h1.2)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡 m) N.carrier (hsp p) (hTd _ (hc p)))
    (fun p => Manifold.Orientation.PreservesAt.comp (g := T) (hTo _ (hc p))
      ((hoV p.1).prodMap (Manifold.Orientation.preservesAt_id F.orientation p.2) (hsmd p.1)
        mdifferentiableAt_id)
      ((hTd _ (hc p)).mdifferentiableAt (by simp)) ((hsmd p.1).prodMap mdifferentiableAt_id))
    f u hu (G.comp ⟨fun y => (s y.1, y.2), by fun_prop⟩) fun p => hf _ (hc p)
  have hs0 : ∀ v, s v = 0 → v = 0 := fun v hv => by
    have h1 : e v = 0 := hsqi (hv.trans hsq0.symm)
    simpa using h1
  refine ⟨L, f₁, hf₁, hr.trans (union_subset_union (image_mono ?_) ?_)⟩
  · rintro x hx ⟨⟨v, y⟩, hv, rfl⟩
    refine hx ⟨(0, y), by simp, ?_⟩
    show T (s 0, y) = T (v, y)
    rw [show v = 0 from hv, show s 0 = 0 by simp [s, hsq0]]
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(s y.1, y.2), ⟨fun h => ?_, fun l => hsqδ _ l⟩, rfl⟩
    have h1 : (1 : ℝ) / 4 ≤ ‖y.1‖ := hy
    rw [hs0 _ h, norm_zero] at h1
    norm_num at h1

end FurtherTheorems.StableTheory

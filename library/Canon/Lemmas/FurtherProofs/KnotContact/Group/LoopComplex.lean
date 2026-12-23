/-
Compact spaces without first cohomology that carry a given subgroup of a fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.CompactExhaustion
import Canon.Lemmas.FurtherProofs.KnotContact.Group.BallLift
import Mathlib.GroupTheory.Finiteness

/-!
# Complexes of loops

A finitely generated subgroup of a fundamental group without non-trivial homomorphisms to the
integers comes from a rose with finitely many squares attached: finitely many relations between the
generators are enough to make every homomorphism to the integers trivial.

## Main results

* `Manifold3.exists_finset_relators`: finitely many relators which no non-trivial homomorphism to
  the integers respects.
* `Manifold3.exists_rose`: loops in a space come from a rose.
* `Manifold3.exists_filled`: filling loops that are null-homotopic in another space.
* `Manifold3.exists_map_hasArguments`: the complex of a subgroup.
-/

open Topology unitInterval

namespace Manifold3

/-- If a quotient of a free group of finite rank has no non-trivial homomorphisms to the integers,
finitely many elements of the kernel have the same effect as the whole kernel. -/
theorem exists_finset_relators {ι G : Type*} [Finite ι] [Group G] (φ : FreeGroup ι →* G)
    (hφ : Function.Surjective φ) (h : ∀ χ : G →* Multiplicative ℤ, χ = 1) :
    ∃ S : Finset (FreeGroup ι), (∀ r ∈ S, φ r = 1) ∧
      ∀ χ : FreeGroup ι →* Multiplicative ℤ, (∀ r ∈ S, χ r = 1) → χ = 1 := by
  classical
  have := Fintype.ofFinite ι
  let ab : FreeGroup ι →* Multiplicative (ι → ℤ) :=
    FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)
  obtain ⟨s, hs, hss⟩ := Submodule.fg_span_iff_fg_span_finset_subset
    ((fun r => (ab r).toAdd) '' (φ.ker : Set (FreeGroup ι))) |>.1
      (IsNoetherian.noetherian (Submodule.span ℤ _))
  obtain ⟨S, hS, rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨S, fun r hr => hS hr, fun χ hχ => ?_⟩
  let ℓ : (ι → ℤ) →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ fun i => (χ (.of i)).toAdd
  have hℓ : ∀ r, ℓ (ab r).toAdd = (χ r).toAdd := by
    have : (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom).comp ab = χ := by
      ext i
      simp [ab, ℓ]
    exact fun r => congrArg Multiplicative.toAdd (DFunLike.congr_fun this r)
  have hker : φ.ker ≤ χ.ker := fun r hr => by
    have h0 : Submodule.span ℤ ((fun r => (ab r).toAdd) '' (φ.ker : Set (FreeGroup ι))) ≤
        LinearMap.ker ℓ := by
      rw [hss, Submodule.span_le]
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      simp [hℓ, hχ q hq]
    simpa [hℓ] using h0 (Submodule.subset_span ⟨r, hr, rfl⟩)
  have hinv := Function.rightInverse_surjInv hφ
  ext i
  rw [← φ.liftOfRightInverse_comp_apply _ hinv ⟨χ, hker⟩ (.of i),
    h (φ.liftOfRightInverse _ hinv ⟨χ, hker⟩)]
  simp

/-- **A rose.**  Finitely many loops in a space are the images of the petals of a rose.  A map from
the rose to the circle has an argument if it is null-homotopic on each petal. -/
theorem exists_rose {X : Type*} [TopologicalSpace X] {x : X} {ι : Type} [Finite ι] [Nonempty ι]
    (a : ι → Path x x) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (y : Y) (e : ι → Path y y) (f : C(Y, X)),
      CompactSpace Y ∧ PathConnectedSpace Y ∧ LocallyPathConnectedSpace Y ∧ f y = x ∧
      (∀ i t, f (e i t) = a i t) ∧
      ∀ u : C(Y, Circle), (∀ i, ((e i).map u.continuous).Homotopic (Path.refl (u y))) →
        ∃ g : C(Y, ℝ), ∀ z, Circle.exp (g z) = u z := by
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let r : (Σ _ : ι, I) → (Σ _ : ι, I) → Prop := fun p q =>
    (p.2 = 0 ∨ p.2 = 1) ∧ (q.2 = 0 ∨ q.2 = 1)
  let i₀ : ι := Classical.arbitrary ι
  let y : Quot r := Quot.mk r ⟨i₀, 0⟩
  let e : ι → Path y y := fun i =>
    { toFun := fun t => Quot.mk r ⟨i, t⟩
      continuous_toFun := continuous_quot_mk.comp continuous_sigmaMk
      source' := Quot.sound ⟨.inl rfl, .inl rfl⟩
      target' := Quot.sound ⟨.inr rfl, .inl rfl⟩ }
  have ha : ∀ i (t : I), t = 0 ∨ t = 1 → a i t = x := by
    rintro i t (rfl | rfl) <;> simp
  let f : C(Quot r, X) :=
    ⟨Quot.lift (fun p => a p.1 p.2) fun p q h => (ha _ _ h.1).trans (ha _ _ h.2).symm,
      continuous_quot_lift _ (continuous_sigma fun i => (a i).continuous)⟩
  refine ⟨Quot r, inferInstance, y, e, f, inferInstance, ⟨⟨y⟩, fun z w => ?_⟩, inferInstance,
    (a i₀).source, fun i t => rfl, fun u hu => ?_⟩
  · have hj : ∀ z : Quot r, Joined y z := by
      rintro ⟨i, t⟩
      exact ((isPathConnected_range (e i).continuous).joinedIn _ ⟨0, (e i).source⟩ _
        ⟨t, rfl⟩).joined
    exact (hj z).symm.trans (hj w)
  · obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (u y)
    have hu0 : ∀ i, (((e i).map u.continuous : Path _ _) : C(I, Circle)) 0 = Circle.exp t₀ :=
      fun i => by simp [ht₀]
    let Γ : ι → C(I, ℝ) := fun i => Circle.isCoveringMap_exp.liftPath _ t₀ (hu0 i)
    have hΓ : ∀ i (t : I), t = 0 ∨ t = 1 → Γ i t = t₀ := by
      rintro i t (rfl | rfl)
      · exact Circle.isCoveringMap_exp.liftPath_zero _ t₀ (hu0 i)
      · exact (Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel (hu i) t₀ (hu0 i)
          (by simp [ht₀])).trans
          (DFunLike.congr_fun (Circle.isCoveringMap_exp.liftPath_const (x := u y) ht₀.symm) 1)
    refine ⟨⟨Quot.lift (fun p => Γ p.1 p.2) fun p q h => (hΓ _ _ h.1).trans (hΓ _ _ h.2).symm,
      continuous_quot_lift _ (continuous_sigma fun i => (Γ i).continuous)⟩, ?_⟩
    rintro ⟨i, t⟩
    exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ t₀ (hu0 i)) t

variable {Y J : Type} [TopologicalSpace Y] {y : Y}

/-- Squares attached to a space: the first edge of each runs along a given loop, the other three
edges go to the base point. -/
inductive SquareRel (γ : J → Path y y) : Y ⊕ (Σ _ : J, I × I) → Y ⊕ (Σ _ : J, I × I) → Prop
  | loop (j : J) (t : I) : SquareRel γ (.inr ⟨j, (0, t)⟩) (.inl (γ j t))
  | point (j : J) (p : I × I) (hp : p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) :
      SquareRel γ (.inr ⟨j, p⟩) (.inl y)

/-- **Filling loops.**  Let `f` be a map from a compact space `Y` to `X` which makes finitely many
loops null-homotopic.  Then `f` extends to a compact space `K` in which these loops are already
null-homotopic, and arguments of maps to the circle extend from `Y` to `K`. -/
theorem exists_filled [CompactSpace Y] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {X : Type} [TopologicalSpace X] (f : C(Y, X)) [Finite J] (γ : J → Path y y)
    (hγ : ∀ j, ((γ j).map f.continuous).Homotopic (Path.refl (f y))) :
    ∃ (K : Type) (_ : TopologicalSpace K) (k : C(Y, K)) (f' : C(K, X)),
      CompactSpace K ∧ PathConnectedSpace K ∧ LocallyPathConnectedSpace K ∧ f'.comp k = f ∧
      (∀ j, ((γ j).map k.continuous).Homotopic (Path.refl (k y))) ∧
      ∀ (u : C(K, Circle)) (g : C(Y, ℝ)), (∀ z, Circle.exp (g z) = u (k z)) →
        ∃ g' : C(K, ℝ), ∀ z, Circle.exp (g' z) = u z := by
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let k : C(Y, Quot (SquareRel γ)) := ⟨fun z => Quot.mk _ (.inl z),
    continuous_quot_mk.comp continuous_inl⟩
  let s : J → C(I × I, Quot (SquareRel γ)) := fun j => ⟨fun p => Quot.mk _ (.inr ⟨j, p⟩),
    continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩
  have hs0 : ∀ j t, s j (0, t) = k (γ j t) := fun j t => Quot.sound (.loop j t)
  have hs : ∀ j p, p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → s j p = k y := fun j p hp =>
    Quot.sound (.point j p hp)
  -- maps out of the filled space
  have hext : ∀ {Z : Type} [TopologicalSpace Z] (g : C(Y, Z)) (F : J → C(I × I, Z)),
      (∀ j t, F j (0, t) = g (γ j t)) → (∀ j p, p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → F j p = g y) →
      ∃ G : C(Quot (SquareRel γ), Z), (∀ z, G (k z) = g z) ∧ ∀ j p, G (s j p) = F j p := by
    intro Z _ g F h0 h
    refine ⟨⟨Quot.lift (Sum.elim g fun q => F q.1 q.2) ?_, continuous_quot_lift _
      (g.continuous.sumElim (continuous_sigma fun j => (F j).continuous))⟩, fun z => rfl,
      fun j p => rfl⟩
    rintro _ _ (⟨j, t⟩ | ⟨j, p, hp⟩)
    exacts [h0 j t, h j p hp]
  let F := fun j => (hγ j).some
  obtain ⟨f', hf', -⟩ := hext f (fun j => (F j).toContinuousMap) (fun j t => (F j).apply_zero t)
    (fun j p hp => by
      obtain ⟨a, b⟩ := p
      obtain rfl | hb := hp
      · exact (F j).apply_one b
      · refine ((F j).eq_fst a (x := b) (by simpa using hb)).trans ?_
        obtain rfl | rfl := hb <;> simp)
  refine ⟨_, inferInstance, k, f', inferInstance, ⟨⟨k y⟩, fun z w => ?_⟩, inferInstance,
    ContinuousMap.ext hf', fun j => ⟨⟨⟨s j, fun t => hs0 j t, fun t => hs j _ (.inl rfl)⟩,
      fun t x hx => ?_⟩⟩, fun u g hg => ?_⟩
  · have hj : ∀ z : Quot (SquareRel γ), Joined (k y) z := by
      rintro ⟨z | ⟨j, p⟩⟩
      · exact ⟨(PathConnectedSpace.somePath y z).map k.continuous⟩
      · exact ⟨(((PathConnectedSpace.somePath 1 p.1).prod (PathConnectedSpace.somePath 0 p.2)).map
          (s j).continuous).cast (hs j _ (.inl rfl)).symm rfl⟩
    exact (hj z).symm.trans (hj w)
  · refine (hs j _ (.inr (by simpa using hx))).trans ?_
    obtain rfl | rfl := hx <;> simp
  · have H0 : ∀ j t, u.comp (s j) (0, t) = Circle.exp (g.comp (γ j : C(I, Y)) t) := fun j t =>
      (congrArg u (hs0 j t)).trans (hg _).symm
    let L : J → C(I × I, ℝ) := fun j => Circle.isCoveringMap_exp.liftHomotopy _ _ (H0 j)
    have hL : ∀ j p, Circle.exp (L j p) = u (s j p) := fun j =>
      congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts _ _ (H0 j))
    have hL0 : ∀ j t, L j (0, t) = g (γ j t) := fun j =>
      Circle.isCoveringMap_exp.liftHomotopy_zero _ _ (H0 j)
    have hL1 : ∀ j (c : C(I, I × I)), (∀ t, (c t).1 = 1 ∨ (c t).2 = 0 ∨ (c t).2 = 1) → ∀ t t',
        L j (c t) = L j (c t') := fun j c hc =>
      Circle.isCoveringMap_exp.const_of_comp (g := fun t => L j (c t)) (by fun_prop)
        fun t t' => by simp [hL, hs j _ (hc t), hs j _ (hc t')]
    obtain ⟨g', hg', hg''⟩ := hext g L hL0 fun j ⟨a, b⟩ hp => by
      have h0 : ∀ a, L j (a, 0) = g y := fun a =>
        (hL1 j ⟨fun t => (t, 0), by fun_prop⟩ (fun t => .inr (.inl rfl)) a 0).trans
          (by simp [hL0])
      obtain rfl | rfl | rfl := hp
      · exact (hL1 j ⟨fun t => (1, t), by fun_prop⟩ (fun t => .inl rfl) b 0).trans (h0 1)
      · exact h0 a
      · exact (hL1 j ⟨fun t => (t, 1), by fun_prop⟩ (fun t => .inr (.inr rfl)) a 0).trans
          (by simp [hL0])
    refine ⟨g', ?_⟩
    rintro ⟨z | ⟨j, p⟩⟩
    · exact (congrArg Circle.exp (hg' z)).trans (hg z)
    · exact (congrArg Circle.exp (hg'' j p)).trans (hL j p)

open FundamentalGroup Path.Homotopic.Quotient in
/-- A finitely generated subgroup of a fundamental group without non-trivial homomorphisms to the
integers comes from a map of a compact space whose maps to the circle have arguments. -/
theorem exists_map_hasArguments {X : Type} [TopologicalSpace X] (x : X)
    (H : Subgroup (FundamentalGroup X x)) (hH : H.FG)
    (h : ∀ χ : ↥H →* Multiplicative ℤ, χ = 1) :
    ∃ (K : Type) (_ : TopologicalSpace K) (k : K) (f : C(K, X)) (hf : f k = x), CompactSpace K ∧
      PathConnectedSpace K ∧ LocallyPathConnectedSpace K ∧ HasArguments K ∧
        H ≤ (FundamentalGroup.mapOfEq f hf).range := by
  obtain ⟨T, rfl⟩ := hH
  -- generators, with the neutral element to have at least one
  let s : Option T → Subgroup.closure (T : Set (FundamentalGroup X x)) := fun i =>
    i.elim 1 fun z => ⟨z, Subgroup.subset_closure z.2⟩
  have hs : Function.Surjective (FreeGroup.lift s) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, eq_top_iff,
      ← Subgroup.closure_closure_coe_preimage]
    exact Subgroup.closure_mono fun z hz => ⟨some ⟨z, hz⟩, rfl⟩
  obtain ⟨S, hS, hS'⟩ := exists_finset_relators (FreeGroup.lift s) hs h
  choose a ha using fun i => mk_surjective (toPath (s i).1)
  obtain ⟨Y, _, y, e, f, _, _, _, rfl, hf, hY⟩ := exists_rose a
  let ψ : FreeGroup (Option T) →* FundamentalGroup Y y :=
    FreeGroup.lift fun i => fromPath (mk (e i))
  have hψ : ∀ w, map f y (ψ w) = FreeGroup.lift s w := by
    have : (map f y).comp ψ = (Subgroup.subtype _).comp (FreeGroup.lift s) := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      simp only [ψ, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Subgroup.coe_subtype]
      refine Eq.trans ?_ (ha i)
      refine (mk_map (e i) f).symm.trans (congrArg mk (Path.ext (funext fun t => hf i t)))
    exact DFunLike.congr_fun this
  choose γ hγ using fun r : S => mk_surjective (toPath (ψ r))
  obtain ⟨K, _, k, f', _, _, _, hf', hk, hK⟩ := exists_filled f γ fun r => by
    have h1 := hψ r
    rw [hS r r.2] at h1
    refine Path.Homotopic.Quotient.eq.1 ((mk_map (γ r) f).trans ?_)
    rw [hγ r]
    exact h1
  refine ⟨K, inferInstance, k y, f', DFunLike.congr_fun hf' y, inferInstance, inferInstance,
    inferInstance, fun u => ?_, fun z hz => ?_⟩
  · let χ : FreeGroup (Option T) →* Multiplicative ℤ :=
      (Circle.fundamentalGroupEquiv _).toMonoidHom.comp ((map (u.comp k) y).comp ψ)
    have hχ : χ = 1 := hS' χ fun r hr => by
      have h1 : map k y (ψ r) = 1 := by
        refine Eq.trans ?_ (Path.Homotopic.Quotient.eq.2 (hk ⟨r, hr⟩))
        rw [mk_map, hγ]
        rfl
      simp only [χ, MonoidHom.comp_apply, map_comp_apply, h1, map_one]
    obtain ⟨g, hg⟩ := hY (u.comp k) fun i => by
      have h1 : χ (.of i) = 1 := by rw [hχ, MonoidHom.one_apply]
      simp only [χ, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        EmbeddingLike.map_eq_one_iff, ψ, FreeGroup.lift_apply_of] at h1
      exact Path.Homotopic.Quotient.eq.1 ((mk_map (e i) (u.comp k)).trans h1)
    exact hK u g hg
  · obtain ⟨w, hw⟩ := hs ⟨z, hz⟩
    exact ⟨map k y (ψ w), (mapOfEq_map hf' y _ _).trans ((hψ w).trans (congrArg _ hw))⟩

end Manifold3

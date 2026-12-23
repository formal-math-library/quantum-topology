/-
Placed and exact diagrams carried to other manifolds and along homotopies of parametrisations.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Exact
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# Transport of placements

An orientation preserving diffeomorphism carries a placed diagram to the other manifold, a
homeomorphism an exact one, and a homotopy of the parametrisation of the boundary which stays
below the side carries a placed diagram to the new parametrisation.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.transport`, `FloerTheory.BorderedSides.IsExact.transport`
* `FloerTheory.BorderedSides.IsPlaced.of_slide`
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter BorderedFloer

noncomputable section

namespace FloerTheory.BorderedSides

open Module in
/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preserves {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {B B' : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] {J : ModelWithCorners ℝ E B} {J' : ModelWithCorners ℝ E' B'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold J 1 M]
    [TopologicalSpace N] [ChartedSpace B' N] [IsManifold J' 1 N]
    {o : Manifold.Orientation J M} {o' : Manifold.Orientation J' N} {f : M → N}
    (hf : o.Preserves o' f) (x : M) (h : Module.finrank ℝ E = Module.finrank ℝ E')
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace J x))
    (hb : b.orientation = o.toFun x) :
    ∃ c : Module.Basis (Fin (Module.finrank ℝ E')) ℝ (TangentSpace J' (f x)),
      c.orientation = o'.toFun (f x) ∧ ∀ i, mfderiv J J' f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf x
  let b₀ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := b
  let A₀ : E ≃ₗ[ℝ] E' := A
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (Module.finrank ℝ E)) A₀ b₀.orientation) =
        ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  refine ⟨(b₀.map A₀).reindex (finCongr A₀.finrank_eq), ?_, fun i => ?_⟩
  · refine key.symm.trans ?_
    rw [← hb] at hAo
    exact hAo
  · have h1 : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)) (Fin.cast h i) = A₀ (b₀ i) := by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
    exact ((hA _).symm.trans rfl).trans h1.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

private theorem lowerBody_comp {P Y Y' : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Y'] (G : Y ≃ₜ Y') (ι : P → Y) (U : Set P) :
    lowerBody (G ∘ ι) U = G '' lowerBody ι U := by
  rw [lowerBody, lowerBody, G.image_compl, image_comp]

variable {Y Y' : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) ∞ Y']
  {o : Manifold.Orientation (𝓡∂ 3) Y} {o' : Manifold.Orientation (𝓡∂ 3) Y'}
  {φ φ' : Z.Surface → Y} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] {ι : P → Y} {U : Set P} {e : H.Surface → P}

omit [T2Space Y] [T2Space Y'] in
/-- A cooriented surface is carried to one by an orientation preserving diffeomorphism. -/
private theorem isCooriented_comp {g : H.Surface → Y} {S : Set Y} (h : H.IsCooriented o g S)
    (Φ : Y ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Y') (ho : o.Preserves o' Φ) :
    H.IsCooriented o' (Φ ∘ g) (Φ '' S) := by
  intro x hx
  obtain ⟨γ, b, hγ0, hγS, hγd, h2, h0, h1, hb⟩ := h x hx
  obtain ⟨c, hc, hbc⟩ := exists_basis_of_preserves ho (g x) rfl b hb
  have hΦd : ∀ y, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) Φ y :=
    fun y => Φ.contMDiff.mdifferentiable (by simp) y
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) g x := by
    by_contra hcon
    refine b.ne_zero ((0 : Fin 3).cast finrank_euclideanSpace_fin.symm) ?_
    rw [mfderiv_zero_of_not_mdifferentiableAt hcon] at h0
    exact h0
  have key : ∀ i : Fin 3,
      (c (i.cast finrank_euclideanSpace_fin.symm) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ (g x) (b (i.cast finrank_euclideanSpace_fin.symm)) :=
    fun i => (hbc (i.cast finrank_euclideanSpace_fin.symm)).symm
  refine ⟨Φ ∘ γ, c, congrArg Φ hγ0, hγS.mono fun t ht => mem_image_of_mem Φ ht,
    (hΦd _).comp 0 hγd, ?_, ?_, ?_, hc⟩
  · refine ((key 2).trans (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ (g x)) h2)).trans ?_
    refine Eq.trans ?_ (mfderiv_comp_apply (0 : ℝ) (hΦd _) hγd (1 : ℝ)).symm
    exact congrArg (fun y => (mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ y
      (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin 3))) hγ0.symm
  · exact ((key 0).trans (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ (g x)) h0)).trans
      (mfderiv_comp_apply x (hΦd _) hgd (1 : ℂ)).symm
  · exact ((key 1).trans (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ (g x)) h1)).trans
      (mfderiv_comp_apply x (hΦd _) hgd Complex.I).symm

omit [T2Space Y] [T2Space Y'] in
/-- An orientation preserving diffeomorphism carries placed diagrams. -/
theorem IsPlaced.transport (h : IsPlaced H o φ ι U e) (Φ : Y ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Y')
    (ho : o.Preserves o' Φ) : IsPlaced H o' (Φ ∘ φ) (Φ ∘ ι) U e := by
  set G : C(Y, Y') := ⟨Φ, Φ.continuous⟩
  have hlow : lowerBody (Φ ∘ ι) U = Φ '' lowerBody ι U := lowerBody_comp Φ.toHomeomorph ι U
  have hrange : ∀ {X : Type} [TopologicalSpace X] {F : C(X, Y)}, range F ⊆ lowerBody ι U →
      range (G.comp F) ⊆ lowerBody (Φ ∘ ι) U := fun {X} _ {F} hF => by
    rw [hlow]
    rintro _ ⟨u, rfl⟩
    exact mem_image_of_mem Φ (hF (mem_range_self u))
  refine ⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv, h.range_eq, ?_, h.beta_null,
    fun i => ?_, ?_⟩
  · rw [image_comp]
    exact isCooriented_comp h.oriented Φ ho
  · obtain ⟨F, hF, hFb⟩ := h.alpha_null i
    exact ⟨G.comp F, hrange hF, fun ζ u hu => congrArg Φ (hFb ζ u hu)⟩
  · obtain ⟨τ, h0, h1, hτ, harc⟩ := h.arcs
    refine ⟨G.comp τ, congrArg Φ h0, congrArg Φ h1, hrange hτ, fun q s hs => ?_⟩
    obtain ⟨F, hF, hFa, hFc, hFs⟩ := harc q s hs
    exact ⟨G.comp F, hrange hF, fun t => congrArg Φ (hFa t), fun t => congrArg Φ (hFc t),
      fun r => ⟨congrArg Φ (hFs r).1, congrArg Φ (hFs r).2⟩⟩

omit [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y] [T2Space Y']
  [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) ∞ Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] in
/-- A homeomorphism to another manifold carries exact placements. -/
theorem IsExact.transport (h : IsExact H ι U e) (G : Y ≃ₜ Y') : IsExact H (G ∘ ι) U e := by
  refine ⟨h.beta_extends, ?_⟩
  rw [lowerBody_comp, Function.comp_assoc]
  exact h.alpha_extends.comp G

omit [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y] in
/-- A track and then a second one, run at double speed. -/
private theorem exists_concat {X : Type*} [TopologicalSpace X] {S : Set Y} (A B : C(X × I, Y))
    (hA : ∀ p, A p ∈ S) (hB : ∀ p, B p ∈ S) (hAB : ∀ x, A (x, 1) = B (x, 0)) :
    ∃ F : C(X × I, Y), range F ⊆ S ∧ (∀ x, F (x, 0) = A (x, 0)) ∧ (∀ x, F (x, 1) = B (x, 1)) ∧
      ∀ x r, F (x, r) = if (r : ℝ) ≤ 1 / 2 then A (x, projIcc 0 1 zero_le_one (2 * r))
        else B (x, projIcc 0 1 zero_le_one (2 * r - 1)) := by
  have hcont : Continuous fun p : X × I => if (p.2 : ℝ) ≤ 1 / 2
      then A (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))
      else B (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1)) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun p hp => ?_
    rw [hp]
    norm_num
    exact hAB p.1
  refine ⟨⟨_, hcont⟩, ?_, fun x => ?_, fun x => ?_, fun x r => rfl⟩
  · rintro _ ⟨p, rfl⟩
    show (if (p.2 : ℝ) ≤ 1 / 2 then _ else _) ∈ S
    split_ifs
    exacts [hA _, hB _]
  · show (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    norm_num
  · show (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    norm_num

omit [T2Space Y] in
/-- A homotopy of the parametrisation which stays below the side carries placed diagrams. -/
theorem IsPlaced.of_slide (h : IsPlaced H o φ ι U e) (K : C(I × Z.Surface, Y))
    (h0 : ∀ z, K (0, z) = φ z) (h1 : ∀ z, K (1, z) = φ' z) (hK : ∀ p, K p ∈ lowerBody ι U) :
    IsPlaced H o φ' ι U e := by
  obtain ⟨τ, hτ0, hτ1, hτ, harc⟩ := h.arcs
  set A₀ : C(Unit × I, Y) := τ.comp ⟨Prod.snd, continuous_snd⟩
  set B₀ : C(Unit × I, Y) := K.comp ⟨fun p => (p.2, Z.planePoint 0), by fun_prop⟩
  obtain ⟨T, hTS, hT0, hT1, hTdef⟩ := exists_concat (S := lowerBody ι U) A₀ B₀
    (fun p => hτ (mem_range_self _)) (fun p => hK _) fun _ => hτ1.trans (h0 _).symm
  refine { h with arcs := ⟨T.comp ⟨fun r => ((), r), by fun_prop⟩, (hT0 ()).trans hτ0,
    (hT1 ()).trans (h1 _), (range_comp_subset_range _ T).trans hTS, fun q s hs => ?_⟩ }
  obtain ⟨F, hF, hFa, hFc, hFs⟩ := harc q s hs
  have hcore : ∀ t : ℝ, Circle.exp (-(2 * Real.pi * t)) = 1 →
      coreFrom Z q t = Z.planePoint 0 := fun t ht => by
    rw [coreFrom, ht, PointedMatchedCircle.coreLoop, if_pos rfl]
  have hcore0 : coreFrom Z q ((0 : I) : ℝ) = Z.planePoint 0 := hcore _ (by simp)
  have hcore1 : coreFrom Z q ((1 : I) : ℝ) = Z.planePoint 0 := hcore _ (by
    rw [Icc.coe_one, mul_one, Circle.exp_eq_one]
    exact ⟨-1, by simp⟩)
  have hcc : Continuous fun t : I => coreFrom Z q t := by
    unfold coreFrom
    exact (Z.continuous_coreLoop q).comp (by fun_prop)
  set B : C(I × I, Y) := K.comp ⟨fun p => (p.2, coreFrom Z q p.1),
    continuous_snd.prodMk (hcc.comp continuous_fst)⟩
  obtain ⟨F', hF'S, hF'0, hF'1, hF'def⟩ := exists_concat (S := lowerBody ι U) F B
    (fun p => hF (mem_range_self p)) (fun p => hK _) fun t => (hFc t).trans (h0 _).symm
  refine ⟨F', hF'S, fun t => (hF'0 t).trans (hFa t), fun t => (hF'1 t).trans (h1 _),
    fun r => ⟨?_, ?_⟩⟩
  · rw [hF'def]
    refine Eq.trans ?_ (hTdef () r).symm
    split_ifs
    · exact (hFs _).1
    · exact congrArg K (Prod.ext rfl hcore0)
  · rw [hF'def]
    refine Eq.trans ?_ (hTdef () r).symm
    split_ifs
    · exact (hFs _).2
    · exact congrArg K (Prod.ext rfl hcore1)

end FloerTheory.BorderedSides

end

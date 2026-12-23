import Canon.Lemmas.GeometricCanonicalBasis.LocalLift

/-!
# Free cohomology sheaves

The cohomology of a complex of sheaves of modules is free if there are cocycles whose classes are a
basis of the cohomology of the complexes of sections, over sufficiently many objects of the site.

## Main results

* `exists_local_eq_of_app_eq_zero`: exact sequences of sheaves of modules are exact locally.
* `exists_isLocalBasis_homology`: cocycles that give a local basis of the cohomology sheaf.
-/

universe v u w

open CategoryTheory Opposite

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {S : ShortComplex (SheafOfModules.{w} R)}

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The value on a section of a composition of maps of sheaves of modules. -/
theorem app_comp_apply {M N P : SheafOfModules.{w} R} {f : M ⟶ N} {g : N ⟶ P} {h : M ⟶ P}
    (e : f ≫ g = h) {U : Cᵒᵖ} (s : M.val.obj U) : g.val.app U (f.val.app U s) = h.val.app U s :=
  congrArg (fun φ : M ⟶ P ↦ φ.val.app U s) e

/-- The sections in the kernel of a map of sheaves of modules are the cycles. -/
theorem exists_iCycles_eq {U : Cᵒᵖ} (s : S.X₂.val.obj U) (hs : S.g.val.app U s = 0) :
    ∃ t : S.cycles.val.obj U, S.iCycles.val.app U t = s :=
  exists_app_eq_of_app_eq_zero (S := .mk S.iCycles S.g S.iCycles_g)
    (ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel) s hs

/-- In an exact sequence of sheaves of modules the sections in the kernel are locally images. -/
theorem exists_local_eq_of_app_eq_zero (hS : S.Exact) {U : C} (s : S.X₂.val.obj (op U))
    (hs : S.g.val.app (op U) s = 0) : ∃ T ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), T f →
      ∃ t : S.X₁.val.obj (op V), S.f.val.app (op V) t = S.X₂.val.restrictₛₗ f.op s := by
  have := S.exact_iff_epi_toCycles.1 hS
  obtain ⟨y, rfl⟩ := exists_iCycles_eq s hs
  obtain ⟨T, hT, h⟩ := exists_local_lift S.toCycles y
  refine ⟨T, hT, fun V f hf ↦ (h f hf).imp fun t ht ↦ ?_⟩
  rw [← app_restrict, ← app_comp_apply S.toCycles_i]
  exact congrArg _ ht

variable {I : Type*} [Fintype I] {T : C} {z : I → S.X₂.val.obj (op T)}
  (hz : ∀ i, S.g.val.app (op T) (z i) = 0) {A : ObjectProperty C}
  (hA : ∀ ⦃U : C⦄ (P : Sieve U), (∀ (V : C) (f : V ⟶ U), A V → P f) → P ∈ J U)

include hz hA in
/-- Cocycles of a complex of sheaves of modules whose classes are a basis of the cohomology of the
complexes of sections over many objects of the site give a local basis of the cohomology sheaf. -/
theorem exists_isLocalBasis_homology [J.HasSheafCompose (forget RingCat.{w})]
    (h₁ : ∀ ⦃V : C⦄ (g : V ⟶ T), A V → ∀ (c : I → R.obj.obj (op V)) (w : S.X₁.val.obj (op V)),
      Fintype.linearCombination _ (fun i ↦ S.X₂.val.restrictₛₗ g.op (z i)) c =
        S.f.val.app (op V) w → c = 0)
    (h₂ : ∀ ⦃V : C⦄ (g : V ⟶ T), A V → ∀ x : S.X₂.val.obj (op V), S.g.val.app (op V) x = 0 →
      ∃ (c : I → R.obj.obj (op V)) (w : S.X₁.val.obj (op V)),
        x = Fintype.linearCombination _ (fun i ↦ S.X₂.val.restrictₛₗ g.op (z i)) c +
          S.f.val.app (op V) w) :
    ∃ e : I → S.homology.val.obj (op T), IsLocalBasis e := by
  choose y hy using fun i ↦ exists_iCycles_eq (z i) (hz i)
  have hy' {V : C} (g : V ⟶ T) (c : I → R.obj.obj (op V)) : S.iCycles.val.app (op V)
      (Fintype.linearCombination _ (fun i ↦ S.cycles.val.restrictₛₗ g.op (y i)) c) =
        Fintype.linearCombination _ (fun i ↦ S.X₂.val.restrictₛₗ g.op (z i)) c := by
    refine (map_linearCombination (S.iCycles.val.app (op V)).hom _ c).trans ?_
    refine congrArg (fun s ↦ Fintype.linearCombination (R.obj.obj (op V)) s c) (funext fun i ↦ ?_)
    exact (app_restrict S.iCycles g (y i)).trans (congrArg _ (hy i))
  have hπ {V : C} (g : V ⟶ T) (c : I → R.obj.obj (op V)) : S.homologyπ.val.app (op V)
      (Fintype.linearCombination _ (fun i ↦ S.cycles.val.restrictₛₗ g.op (y i)) c) =
        Fintype.linearCombination _ (fun i ↦ S.homology.val.restrictₛₗ g.op
          (S.homologyπ.val.app (op T) (y i))) c := by
    refine (map_linearCombination (S.homologyπ.val.app (op V)).hom _ c).trans ?_
    exact congrArg (fun s ↦ Fintype.linearCombination (R.obj.obj (op V)) s c)
      (funext fun i ↦ app_restrict S.homologyπ g (y i))
  refine ⟨fun i ↦ S.homologyπ.val.app (op T) (y i), isLocalBasis_of_local (fun V g ↦ ?_)
    fun V g s ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    obtain ⟨P, hP, h⟩ := exists_local_eq_of_app_eq_zero
      (S := .mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ)
      (ShortComplex.exact_of_g_is_cokernel _ S.homologyIsCokernel) _ ((hπ g c).trans hc)
    have hR := (isSheaf_iff_isSheaf_of_type J _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget RingCat.{w}) R.obj R.property)
    let Q : Sieve V :=
      { arrows := fun W f ↦ ∀ i, R.obj.map f.op (c i) = 0
        downward_closed := fun {W W' f} hf k i ↦ (R.obj.map_comp_apply f.op k.op (c i)).trans
          ((congrArg (R.obj.map k.op) (hf i)).trans (map_zero _)) }
    have hQ : Q ∈ J V := J.transitive hP _ fun W f hf ↦ hA _ fun W' k hW' ↦ by
      obtain ⟨t, ht⟩ := h f hf
      refine congrFun (h₁ ((k ≫ f) ≫ g) hW' (fun i ↦ R.obj.map (k ≫ f).op (c i))
        (S.X₁.val.restrictₛₗ k.op t) ?_)
      have h₃ := congrArg (S.iCycles.val.app (op W)) ht
      rw [app_restrict] at h₃
      rw [app_restrict, ← app_comp_apply S.toCycles_i]
      refine Eq.trans ?_ (congrArg (S.X₂.val.restrictₛₗ k.op) h₃).symm
      rw [hy', restrict_restrict, restrict_linearCombination]
      simp only [restrict_restrict]
    exact funext fun i ↦ (hR.isSeparated _ hQ).ext fun W f hf ↦
      (hf i).trans (map_zero (R.obj.map f.op).hom).symm
  · obtain ⟨P, hP, h⟩ := exists_local_lift S.homologyπ s
    let Q : Sieve V :=
      { arrows := fun W f ↦ ∃ c : I → R.obj.obj (op W), Fintype.linearCombination (R.obj.obj (op W))
          (fun i ↦ S.homology.val.restrictₛₗ f.op (S.homology.val.restrictₛₗ g.op
            (S.homologyπ.val.app (op T) (y i)))) c = S.homology.val.restrictₛₗ f.op s
        downward_closed := fun {W W' f} ⟨c, hc⟩ k ↦ ⟨fun i ↦ R.obj.map k.op (c i), by
          have h := congrArg (S.homology.val.restrictₛₗ k.op) hc
          rw [restrict_linearCombination] at h
          simpa only [restrict_restrict k f] using h⟩ }
    refine ⟨Q, J.transitive hP _ fun W f hf ↦ hA _ fun W' k hW' ↦ ?_, fun _ _ hf ↦ hf⟩
    obtain ⟨t, ht⟩ := h f hf
    obtain ⟨c, w, hcw⟩ := h₂ ((k ≫ f) ≫ g) hW'
      (S.iCycles.val.app (op W') (S.cycles.val.restrictₛₗ k.op t)) (app_comp_apply S.iCycles_g _)
    have h₃ : S.cycles.val.restrictₛₗ k.op t = Fintype.linearCombination _
        (fun i ↦ S.cycles.val.restrictₛₗ ((k ≫ f) ≫ g).op (y i)) c + S.toCycles.val.app _ w := by
      refine injective_app S.iCycles _ (hcw.trans ?_)
      rw [map_add, hy', app_comp_apply S.toCycles_i]
    refine ⟨c, ?_⟩
    have h₄ := congrArg (S.homologyπ.val.app (op W')) h₃
    rw [map_add, hπ, app_comp_apply S.toCycles_comp_homologyπ, app_restrict] at h₄
    simp only [restrict_restrict]
    refine (h₄.trans (add_zero _)).symm.trans ?_
    exact (congrArg (S.homology.val.restrictₛₗ k.op) ht).trans (restrict_restrict k f s)

end ComparisonTheorems.GeometricCanonicalBasis

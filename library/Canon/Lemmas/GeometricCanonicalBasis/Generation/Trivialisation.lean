import Canon.Lemmas.GeometricCanonicalBasis.Generation.GenericFibre
import Canon.Lemmas.GeometricCanonicalBasis.Generation.StrictlyLocal

/-!
# Locally free sheaves on normal schemes with separably closed function field

Let `B` be integrally closed in a separably closed field `K` that is a localisation of `B`. Then a
sheaf of `ℚ̄_ℓ`-modules on `Spec B` that is locally free of finite rank for the pro-étale topology
is free.
-/

universe v u

open CategoryTheory Limits Opposite AlgebraicGeometry StatementNotions

namespace ComparisonTheorems.GeometricCanonicalBasis

section Site

variable {C : Type (v + 1)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v + 1}} {M : SheafOfModules.{v + 1} R}

/-- If the sections of a sheaf of modules and of the sheaf of rings over `U ⨯ Y` extend uniquely to
`U`, then sections over `U` that are a local basis over `U ⨯ Y` are a local basis. -/
theorem IsLocalBasis.of_prod [HasBinaryProducts C] {Y : C}
    (hR : ∀ U : C, Function.Bijective
      (restrictHom (SheafOfModules.unit R) (prod.fst : U ⨯ Y ⟶ U)))
    (hM : ∀ U : C, Function.Bijective (restrictHom M (prod.fst : U ⨯ Y ⟶ U)))
    {U : C} {I : Type*} [Fintype I] {e : I → M.val.obj (op U)}
    (he : IsLocalBasis fun i ↦ restrictHom M (prod.fst : U ⨯ Y ⟶ U) (e i)) : IsLocalBasis e := by
  refine isLocalBasis_iff.2 fun V g ↦ (Function.Bijective.of_comp_iff' (hM V) _).1 ?_
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mpr
    ((isLocalBasis_iff.1 he (prod.map g (𝟙 Y))).comp
      (Function.Bijective.piMap fun _ : I ↦ hR V))
  refine (restrictHom_sum_smul M _ a _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [restrictHom_restrictHom, restrictHom_restrictHom, prod.map_fst]
  rfl

/-- If the objects with a property are stable under morphisms to them and some of them cover the
site, then they are dense. -/
theorem mem_of_coversTop {I : Type*} {V : I → C} (hV : J.CoversTop V) {P : C → Prop}
    (hP : ∀ ⦃U W : C⦄ (_ : U ⟶ W), P W → P U) (h : ∀ i, P (V i)) (U : C) (S : Sieve U)
    (hS : ∀ (W : C) (g : W ⟶ U), P W → S g) : S ∈ J U := by
  refine J.superset_covering (fun W g hg ↦ ?_) (hV U)
  obtain ⟨i, ⟨f⟩⟩ := hg
  exact hS W g (hP f (h i))

end Site

set_option backward.isDefEq.respectTransparency.types false in
/-- A sheaf on a normal scheme with separably closed function field is free if it is locally free of
finite rank for the pro-étale topology. -/
theorem exists_iso_free {ℓ : ℕ} [Fact ℓ.Prime] {B : Type u} (K : Type u) [CommRing B] [Field K]
    [IsSepClosed K] [Algebra B K] [IsIntegrallyClosedIn B K]
    [WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap B K)))] {F : AdicSheaf ℓ (Spec (.of B))}
    {J : Type*} {V : J → (Spec (.of B)).ProEt} (hV : (Scheme.ProEt.topology _).CoversTop V)
    (hF : ∀ j, ∃ (I : Type (u + 1)) (_ : Finite I),
      Nonempty (F.over (V j) ≅ SheafOfModules.free I)) :
    ∃ (I : Type (u + 1)) (_ : Finite I), Nonempty (F ≅ SheafOfModules.free I) := by
  let P (U : (Spec (.of B)).ProEt) : Prop :=
    ∃ (I : Type (u + 1)) (_ : Fintype I), ∃ e : I → F.val.obj (op U), IsLocalBasis e
  let Y : (Spec (.of B)).ProEt := .mk (Spec.map (CommRingCat.ofHom (algebraMap B K)))
  have hP (U : (Spec (.of B)).ProEt) (S : Sieve U) (hS : ∀ W (g : W ⟶ U), P W → S g) :
      S ∈ Scheme.ProEt.topology _ U := by
    refine mem_of_coversTop hV (fun U W f ⟨I, _, e, he⟩ ↦ ⟨I, _, _, he.restrict f⟩) (fun j ↦ ?_)
      U S hS
    obtain ⟨I, _, h⟩ := hF j
    have := Fintype.ofFinite I
    exact ⟨I, this, (nonempty_over_iso_free_iff (M := F)).1 h⟩
  have h₁ (U : (Spec (.of B)).ProEt) : Function.Bijective
      (restrictHom (SheafOfModules.unit (coefficientSheaf ℓ _)) (prod.fst : U ⨯ Y ⟶ U)) :=
    bijective_restrictHom_unit_fst ℓ U
  have h₂ (U : (Spec (.of B)).ProEt) :
      Function.Bijective (restrictHom F (prod.fst : U ⨯ Y ⟶ U)) :=
    bijective_restrictHom_fst_of_forall hP
      (fun W ⟨I, _, e, he⟩ ↦ he.bijective_restrictHom_fst (h₁ W)) U
  let S : Sieve Y :=
    { arrows := fun W _ ↦ P W
      downward_closed := fun ⟨I, _, e, he⟩ g ↦ ⟨I, _, _, he.restrict g⟩ }
  have hS : S = ⊤ := eq_top_of_mem_topology_of_isLocalRing _ (hP Y S fun W g h ↦ h)
  obtain ⟨I, _, e, he⟩ : P Y := (hS ▸ trivial : S (𝟙 Y))
  let T : (Spec (.of B)).ProEt := .mk (𝟙 _)
  have hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  choose s hs using fun i ↦ (h₂ T).2 (restrictHom F prod.snd (e i))
  have hs' : IsLocalBasis s := .of_prod h₁ h₂ (by simp only [hs]; exact he.restrict prod.snd)
  exact ⟨I, inferInstance, hs'.nonempty_iso_free hT⟩

end ComparisonTheorems.GeometricCanonicalBasis

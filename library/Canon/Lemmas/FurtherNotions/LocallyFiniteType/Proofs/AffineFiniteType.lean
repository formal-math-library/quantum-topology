import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothProductLocal
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothRetract
import Canon.Lemmas.DerivedGeometry.Laft.UnderPrestack
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AlmostFiniteTypeModels
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.Filtered.DiscreteColimit
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.FiniteExtension

/-!
# Affine schemes locally of finite type

An `n`-truncated algebra whose affine prestack preserves filtered colimits of `n`-truncated algebras
is almost of finite type: the identity factors through a stage of a filtered diagram of algebras
almost of finite type with this colimit. More generally, the argument bounds the homotopy groups of
an algebra with a map to such a colimit in the degrees where the map is bijective.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Lemma 1.6.6.

## Main results

* `FurtherNotions.LocallyFiniteType.finite_of_preservesFilteredColimits`: the general argument.
* `FurtherNotions.LocallyFiniteType.isAlmostFiniteType_of_preservesFilteredColimits`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open DerivedGeometry DerivedGeometry.animatedAlgebras DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions.LocallyFiniteType

/-- **Points at a filtered colimit come from a stage.** If a left fibration takes a cocone on a
filtered diagram to a colimit, every point over the apex is the end of an edge over a leg. -/
theorem exists_edge_stage {S Y K : SSet.{u}} {p : Y ⟶ S} (hp : leftFibrations p)
    {h : K ⊗ Δ[1] ⟶ S}
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = SSet.const v)
    (hw : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (y : Y _⦋0⦌) (hend : ι₁ ≫ h = SSet.const (p.app _ y)) :
    ∃ (v : K _⦋0⦌) (g : Y _⦋0⦌) (E : Edge g y),
      p.app _ E.edge = (InfinityCat.homotopyEdge h v).edge := by
  let s : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Eventual.conePoints p h y :=
    Subcomplex.isInitialBot.to _
  obtain ⟨v, H, hH₀, hH₁⟩ := hK _ (s ≫ Eventual.conePointsBase p h y)
  obtain ⟨-, m, -, -⟩ := Eventual.exists_eqvGen_homotopy_const_of_isWeakEquivalence (g := 𝟙 K) hp
    hK (by rwa [Category.comp_id]) hend s H hH₀ hH₁
  obtain ⟨E, hE⟩ := Eventual.exists_edge_conePoints m
  exact ⟨_, _, E, hE⟩

variable {k : Type u} [CommRing k]

/-- The maps of homotopy groups along a face of a simplex are bijective when those of the simplex
are. -/
theorem bijective_homotopyGroupMap_iff (n : ℕ) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    {σ : (animatedAlgebras k).obj m} {τ : (animatedAlgebras k).obj m'}
    (h : (animatedAlgebras k).map θ σ = τ) {i j : Fin (m'.unop.len + 1)} (hij : i ≤ j)
    {i' j' : Fin (m.unop.len + 1)} (hi : θ.unop.toOrderHom i = i') (hj : θ.unop.toOrderHom j = j')
    (hij' : i' ≤ j') :
    Function.Bijective (homotopyGroupMap n τ hij) ↔
      Function.Bijective (homotopyGroupMap n σ hij') := by
  subst hi hj
  obtain ⟨α, hα, hαn⟩ := exists_bijective_homotopyGroup_of_map_eq θ n h
  exact (Function.Bijective.of_comp_iff' (hα j) _).symm.trans ((iff_of_eq (congrArg
    Function.Bijective (funext (hαn i j hij)))).trans (Function.Bijective.of_comp_iff _ (hα i)))

/-- Finite generation passes from a module to another one whose semilinear image it covers. -/
theorem finite_of_semilinear {R S T M N P : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module T P]
    {ρ : R →+* T} {τ : S →+* T} (f : M →ₛₗ[ρ] P) (g : N →ₛₗ[τ] P) (hρ : Function.Surjective ρ)
    (hf : Function.Bijective f) (hg : Function.Surjective g) [hN : Module.Finite S N] :
    Module.Finite R M := by
  classical
  obtain ⟨t, ht⟩ := hN.fg_top
  choose c hc using fun x : N => hf.2 (g x)
  refine ⟨⟨t.image c, eq_top_iff.2 fun m _ => ?_⟩⟩
  obtain ⟨x, hx⟩ := hg (f m)
  have key : ∀ x ∈ Submodule.span S (t : Set N), c x ∈ Submodule.span R (t.image c : Set M) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem c hx))
    | zero =>
      rw [hf.1 (show f (c 0) = f 0 by rw [hc, map_zero, map_zero])]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [hf.1 (show f (c (x + y)) = f (c x + c y) by rw [hc, map_add, map_add, hc, hc])]
      exact add_mem hx hy
    | smul a x _ hx =>
      obtain ⟨r, hr⟩ := hρ (τ a)
      rw [hf.1 (show f (c (a • x)) = f (r • c x) by rw [hc, map_smulₛₗ, map_smulₛₗ, hc, hr])]
      exact Submodule.smul_mem _ _ hx
  rw [← hf.1 (show f (c x) = f m by rw [hc, hx])]
  exact key x (by rw [ht]; trivial)

/-- **Finiteness along a triangle.** If the long side of a triangle `A → B → C` of animated algebras
is bijective on `π₀` and `π_N`, these are finite over `k` and `π₀` at `A` when they are so at
`B`. -/
theorem finite_of_triangle {σ : (animatedAlgebras k) _⦋2⦌}
    (h₀ : Function.Bijective (homotopyGroupMap 0 σ (Fin.zero_le (2 : Fin 3)))) :
    (Algebra.FiniteType k ((piZeroChain σ).obj (1 : Fin 3)) →
      Algebra.FiniteType k ((piZeroChain σ).obj (0 : Fin 3))) ∧
    ∀ N, Function.Bijective (homotopyGroupMap N σ (Fin.zero_le (2 : Fin 3))) →
      Module.Finite ((piZeroChain σ).obj (1 : Fin 3)) (homotopyGroup N σ (1 : Fin 3)) →
        Module.Finite ((piZeroChain σ).obj (0 : Fin 3)) (homotopyGroup N σ (0 : Fin 3)) := by
  have hb := bijective_piZeroChain_map σ (Fin.zero_le (2 : Fin 3)) h₀
  refine ⟨fun h => ?_, fun N hN h => ?_⟩
  · let f := ((piZeroChain σ).map (homOfLE (Fin.zero_le (2 : Fin 3)))).hom
    let g := ((piZeroChain σ).map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).hom
    have hg : Function.Surjective g := fun y => by
      obtain ⟨x, rfl⟩ := hb.2 y
      refine ⟨((piZeroChain σ).map (homOfLE (Fin.zero_le (1 : Fin 3)))).hom x, ?_⟩
      exact congrArg (fun φ => φ.hom x) ((piZeroChain σ).map_comp
        (homOfLE (Fin.zero_le (1 : Fin 3))) (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).symm
    exact (h.of_surjective g hg).equiv (AlgEquiv.ofBijective f hb).symm
  · refine finite_of_semilinear (homotopyGroupMap N σ (Fin.zero_le (2 : Fin 3)))
      (homotopyGroupMap N σ (show (1 : Fin 3) ≤ 2 by decide)) hb.2 hN fun y => ?_
    obtain ⟨x, rfl⟩ := hN.2 y
    exact ⟨_, homotopyGroupMap_trans σ N (Fin.zero_le (1 : Fin 3)) (by decide) x⟩

/-- **An arrow to a filtered colimit factors through a stage**, for an algebra `A` whose affine
prestack preserves filtered colimits of `n`-truncated algebras. -/
theorem exists_triangle_stage {n : ℕ} {A : (animatedAlgebras k) _⦋0⦌}
    (hA : PreservesFilteredColimitsOfTruncated n (Spec A)) {J : Type u} [SmallCategory J]
    [IsFiltered J] {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
    {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hx : InfinityCat.IsColimitCocone h x)
    (e : Edge A x.1) :
    ∃ (σ : (animatedAlgebras k) _⦋2⦌) (j : (nerve (AsSmall.{u + 1} J)) _⦋0⦌),
      (animatedAlgebras k).δ 1 σ = e.edge ∧
        (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 0 σ) = ((ι₀ ≫ h).app _ j).1 := by
  have := animatedAlgebras.quasicategory k
  let p := (Spec A).proj
  have hp : leftFibrations p := (Spec A).property
  have hv : InfinityCat.IsStronglyInitial (Spec.identityPoint A) :=
    InfinityCat.HomInitial.isStronglyInitial_identity A
  obtain ⟨y, e₁, hy, he₁⟩ := hp.exists_edge_lift (Spec.identityPoint A)
    (Edge.mk e.edge (e.src_eq.trans (Spec.proj_identityPoint A).symm) e.tgt_eq)
  obtain ⟨j, g, E, hE⟩ := exists_edge_stage hp (h := h ≫ (truncated n).ι)
    (fun T _ s => exists_homotopy_const_nerve_of_isFiltered T s)
    ((isWeakEquivalence_fst_iff_pointsAtStart (Spec A) _ rfl).2
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 (hA J h x hx))) y (by
        rw [reassoc_of% hx.1, SSet.const_comp, hy]
        rfl)
  obtain ⟨a⟩ := hv.nonempty_edge g
  obtain ⟨s⟩ := hv.nonempty_compStruct a E e₁
  refine ⟨(s.map p).simplex, j, (s.map p).d₁.trans he₁, ?_⟩
  rw [(s.map p).d₀]
  exact (congrArg ((animatedAlgebras k).δ 1) hE).trans
    (InfinityCat.homotopyEdge (h ≫ (truncated n).ι) j).src_eq

/-- The homotopy groups of a vertex are finite over its `π₀` if they are so in a simplex. -/
theorem finite_of_vertex {m : SimplexCategoryᵒᵖ} (θ : m ⟶ op ⦋0⦌) {σ : (animatedAlgebras k).obj m}
    {A : (animatedAlgebras k) _⦋0⦌} (hA : (animatedAlgebras k).map θ σ = A)
    {j : Fin (m.unop.len + 1)} (hj : θ.unop.toOrderHom (0 : Fin 1) = j) :
    (Algebra.FiniteType k ((piZeroChain σ).obj j) →
      Algebra.FiniteType k ((piZeroChain A).obj (0 : Fin 1))) ∧
    ∀ N, Module.Finite ((piZeroChain σ).obj j) (homotopyGroup N σ j) →
        Module.Finite ((piZeroChain A).obj (0 : Fin 1)) (homotopyGroup N A (0 : Fin 1)) := by
  subst hj
  have : IsIso (pointHom (piZeroChain_eq_of_map_eq θ hA) (0 : Fin 1)) := by
    unfold pointHom
    infer_instance
  have hb : Function.Bijective (pointHom (piZeroChain_eq_of_map_eq θ hA) (0 : Fin 1)).hom :=
    ConcreteCategory.bijective_of_isIso (pointHom (piZeroChain_eq_of_map_eq θ hA) (0 : Fin 1))
  refine ⟨fun h => h.equiv (AlgEquiv.ofBijective _ hb).symm, fun N h => ?_⟩
  obtain ⟨α, hα, -⟩ := exists_bijective_homotopyGroup_of_map_eq θ N hA
  exact finite_of_semilinear (hN := h) (α (0 : Fin 1)) LinearMap.id hb.2 (hα 0)
    Function.surjective_id

/-- **Algebras of prestacks locally of finite type.** Let `Spec A` preserve filtered colimits of
`n`-truncated algebras, and let `A → B` be a map to a filtered colimit of algebras almost of finite
type that is bijective on `π₀`. Then `π₀ A` is of finite type, and `π_N A` is finite over it for
every `N` where the map is bijective. -/
theorem finite_of_preservesFilteredColimits {n : ℕ} {A : (animatedAlgebras k) _⦋0⦌}
    (hA : PreservesFilteredColimitsOfTruncated n (Spec A))
    {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hx : IsFilteredColimitOfFinite x)
    (e : Edge A x.1)
    (h₀ : Function.Bijective (homotopyGroupMap 0 e.edge (Fin.zero_le (1 : Fin 2)))) :
    Algebra.FiniteType k ((piZeroChain A).obj (0 : Fin 1)) ∧
      ∀ N, Function.Bijective (homotopyGroupMap N e.edge (Fin.zero_le (1 : Fin 2))) →
        Module.Finite ((piZeroChain A).obj (0 : Fin 1)) (homotopyGroup N A (0 : Fin 1)) := by
  obtain ⟨J, _, _, h, hx, hf⟩ := hx
  obtain ⟨σ, j, hσ, hj⟩ := exists_triangle_stage hA hx e
  have hB := (isAlmostFiniteType_map_iff
    (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)).op σ).1 (by
      rw [op_comp, CategoryTheory.Functor.map_comp_apply]
      exact hj ▸ hf j)
  have hA' : (animatedAlgebras k).map
      (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)).op σ = A := by
    rw [op_comp, CategoryTheory.Functor.map_comp_apply]
    exact (congrArg ((animatedAlgebras k).δ 1) hσ).trans e.src_eq
  obtain ⟨h₁, h₂⟩ := finite_of_vertex _ hA' (j := (0 : Fin 3)) rfl
  have hb N (hN : Function.Bijective (homotopyGroupMap N e.edge (Fin.zero_le (1 : Fin 2)))) :
      Function.Bijective (homotopyGroupMap N σ (Fin.zero_le (2 : Fin 3))) :=
    (bijective_homotopyGroupMap_iff N (SimplexCategory.δ (1 : Fin 3)).op hσ (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (0 : Fin 3)) (j' := (2 : Fin 3)) rfl rfl
      (Fin.zero_le _)).1 hN
  obtain ⟨h₃, h₄⟩ := finite_of_triangle (hb 0 h₀)
  exact ⟨h₁ (h₃ hB.1), fun N hN => h₂ N (h₄ N (hb N hN) (hB.2 N))⟩

/-- **Truncated algebras of prestacks locally of finite type.** If the affine prestack of an
`n`-truncated algebra preserves filtered colimits of such algebras, the algebra is almost of finite
type. -/
theorem isAlmostFiniteType_of_preservesFilteredColimits {n : ℕ}
    {A : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌}
    (hA : PreservesFilteredColimitsOfTruncated n (Spec A.1)) (hx : IsFilteredColimitOfFinite A) :
    IsAlmostFiniteType A.1 := by
  have := animatedAlgebras.quasicategory k
  have hb N := bijective_homotopyGroupMap_of_isInvertibleEdge N (Edge.id A.1)
    (InfinityCat.isInvertibleEdge_id _) rfl (Fin.zero_le (1 : Fin 2))
  have h := finite_of_preservesFilteredColimits hA hx (Edge.id A.1) (hb 0)
  exact ⟨h.1, fun N => h.2 N (hb N)⟩

end FurtherNotions.LocallyFiniteType

end

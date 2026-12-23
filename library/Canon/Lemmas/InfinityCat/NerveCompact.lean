import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Compact objects and fully faithful maps of nerves of preorders

A filtered diagram in the nerve of a preorder has nonempty directed image, so an element that is
compact in the order sense is compact in the nerve.  The map of nerves of an order embedding is
fully faithful.

## Main results

* `InfinityCat.NerveCompact.isCardinalCompact_nerve`
* `InfinityCat.NerveCompact.isFullyFaithful_nerveMap`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped Cardinal

namespace InfinityCat.NerveCompact

variable {P : Type} [Preorder P]

/-- A finite diagram in a filtered simplicial set is null homotopic. -/
theorem exists_null {K : SSet.{0}} (hfil : SSet.IsCardinalFiltered.{w} ℵ₀ K) (S : SSet.{0})
    [S.Finite] (s : S ⟶ K) :
    ∃ (a : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = SSet.const a := by
  have := Finite.of_surjective (fun t : S.N =>
    (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ m : ℕ, S.nonDegenerate m))
      fun t => ⟨SSet.N.mk t.2.1 t.2.2, rfl⟩
  obtain ⟨d⟩ := hfil.2 S s (lt_of_lt_of_le
    (Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite _))
    (Cardinal.aleph0_le_lift.2 le_rfl))
  exact ⟨coconeApex d, coconeCylinder d, ι₀_coconeCylinder d, ι₁_coconeCylinder d⟩

/-- The values of a filtered diagram in the nerve of a preorder are nonempty and directed. -/
theorem directed_range {K : SSet.{0}} (hfil : SSet.IsCardinalFiltered.{w} ℵ₀ K)
    (p : K ⟶ nerve P) :
    (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)).Nonempty ∧
      DirectedOn (· ≤ ·) (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) := by
  constructor
  · obtain ⟨m, -, -, -⟩ := exists_null hfil ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})
      ((Subcomplex.isInitialBot (X := Δ[0])).to K)
    exact ⟨_, m, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    let R : K.Subcomplex :=
      ⨆ i : Fin 2, Subcomplex.range (SSet.const (if i = 0 then a else b) : Δ[0] ⟶ K)
    have : SSet.Finite (R : SSet.{0}) := (finite_iSup_iff _).2 fun _ => inferInstance
    obtain ⟨m, H, h₀, h₁⟩ := exists_null hfil (R : SSet.{0}) R.ι
    have key : ∀ i : Fin 2,
        nerveEquiv (p.app _ (if i = 0 then a else b)) ≤ nerveEquiv (p.app _ m) := fun i => by
      have hmem : (if i = 0 then a else b) ∈ R.obj (op ⦋0⦌) :=
        le_iSup (fun i : Fin 2 => Subcomplex.range
          (SSet.const (if i = 0 then a else b) : Δ[0] ⟶ K)) i _
            ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
      exact leOfHom (nerve.homEquiv ((show Edge (if i = 0 then a else b) m from
        CommaNerveCat.toVertex H h₀ h₁ ⟨_, hmem⟩).map p))
    exact ⟨_, ⟨m, rfl⟩, key 0, key 1⟩

/-- A filtered simplicial set has a vertex. -/
theorem nonempty_vertex {K : SSet.{0}} (hfil : SSet.IsCardinalFiltered.{w} ℵ₀ K) :
    Nonempty (K _⦋0⦌) :=
  ⟨(exists_null hfil ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})
    ((Subcomplex.isInitialBot (X := Δ[0])).to K)).choose⟩

/-- An element of a preorder that lies under a member of every directed set under whose least
upper bound it lies is compact in the nerve. -/
theorem isCardinalCompact_nerve {x : P}
    (hx : ∀ (S : Set P) (a : P), S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S a → x ≤ a →
      ∃ s ∈ S, x ≤ s) :
    SSet.IsCardinalCompact.{w} ℵ₀ (X := nerve P) (nerveEquiv.symm x) := by
  intro K _ p c hfil hcol
  obtain ⟨a, α, ha, hα, -⟩ := InfinityCat.exists_legs_of_cocone.{0, 0} (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hlub := (NerveLimit.isColimitCocone_iff_isLUB p c).1 hcol
  rw [ha, Equiv.apply_symm_apply] at hlub
  refine CommaNerveCat.isWeakEquivalence_fst x (coconeHomotopy c) ?_
    (exists_null hfil) p ?_ α (fun k => ?_)
    (fun g => ?_) fun k g g' _ => ⟨k, Edge.id k, congrArg (· ≫ _) (Subsingleton.elim g g')⟩
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg SSet.const ha))
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans (ι₀_coconeCylinder c)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder]
    exact hα k
  · obtain ⟨hne, hdir⟩ := directed_range hfil p
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hx _ a hne hdir hlub (leOfHom g)
    exact ⟨k, homOfLE hk, Subsingleton.elim _ _⟩

/-- The map of nerves of an order embedding is fully faithful. -/
theorem isFullyFaithful_nerveMap {Q : Type} [Preorder Q] (f : P ↪o Q) :
    SSet.Quasicategory.IsFullyFaithful (nerveMap f.monotone.functor) := by
  intro x y
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  by_cases h : a ≤ b
  · have hT := isTerminalHomSpaceNerveOfLE h
    have hT' : IsTerminal (homSpace (nerve Q) (nerveEquiv.symm (f a)) (nerveEquiv.symm (f b))) :=
      isTerminalHomSpaceNerveOfLE (f.monotone h)
    exact ⟨hT.from _, ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hT.hom_ext _ _))⟩,
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hT'.hom_ext _ _))⟩⟩
  · have hY : IsEmpty ((homSpace (nerve Q) (nerveEquiv.symm (f a))
        (nerveEquiv.symm (f b))) _⦋0⦌) :=
      ⟨fun v => h (f.le_iff_le.1 (le_of_hom_homSpace_nerve (yonedaEquiv.symm v)))⟩
    have hX : IsEmpty ((homSpace (nerve P) (nerveEquiv.symm a) (nerveEquiv.symm b)) _⦋0⦌) :=
      ⟨fun v => h (le_of_hom_homSpace_nerve (yonedaEquiv.symm v))⟩
    exact ⟨fromOfIsEmptyVertices hY _,
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hom_ext_of_isEmpty_vertices hX _ _))⟩,
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hom_ext_of_isEmpty_vertices hY _ _))⟩⟩

/-- The nerve of the natural numbers is filtered. -/
theorem isCardinalFiltered_nerve_nat : SSet.IsCardinalFiltered.{w} ℵ₀ (nerve ℕ) :=
  (isCardinalFiltered_nerve_iff_bddAbove _).2 fun _ hS =>
    Set.Finite.bddAbove (Set.finite_coe_iff.1 ((hasCardinalLT_aleph0_iff _).1 hS))

/-- A monotone endomap equal to the identity induces the identity of the nerve. -/
theorem nerveMap_eq_id (f : P →o P) (h : ∀ x, f x = x) :
    nerveMap f.monotone.functor = 𝟙 (nerve P) :=
  nerve_hom_ext_of_vertices fun z => nerveEquiv.injective (h (nerveEquiv z))

/-- The identity preserves filtered colimits. -/
theorem preservesFilteredColimits_id (X : SSet.{0}) : PreservesFilteredColimits.{w} (𝟙 X) :=
  fun _ _ _ c _ hc => ⟨c, rfl, rfl, hc⟩

end InfinityCat.NerveCompact

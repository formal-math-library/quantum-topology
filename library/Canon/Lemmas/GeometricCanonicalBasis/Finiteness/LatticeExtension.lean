import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.LatticeIso
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.GoodCover
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.VanishingFunctions
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.VanishesOutside

/-!
# Lattices in extensions by zero

Let `U` be a quasi-compact open subscheme of a scheme `X` and `L` a sheaf of `ℚ̄_ℓ`-modules on `X`
that vanishes outside `U`. The sections of `L` that lie in a given lattice over `U` form a lattice
in `L`. Its reduction is the extension by zero of the reduction of the given lattice.

The sum of a series whose terms vanish near the complement of `U` also vanishes there, because the
pro-étale topology has neighbourhoods on which all sections of `L` are zero.

## Main definitions

* `AdicLattice.extension`: the lattice.

## Main results

* `AdicLattice.exists_isReduction_extension`: its reduction.
* `exists_isReduction_of_isZero_pullback`: the case of a constant reduction.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Lattice

variable {U X : Scheme.{u}} {j : U ⟶ X} [IsOpenImmersion j] {ℓ : ℕ} [Fact ℓ.Prime]
  {O : Subring (PadicAlgCl ℓ)} {ϖ : PadicAlgCl ℓ} {L : AdicSheaf ℓ X}
  (M : AdicLattice O ϖ ((AdicSheaf.restriction ℓ j).obj L))

/-- The sections of a sheaf whose restrictions to an open subscheme lie in a lattice. -/
def AdicLattice.extensionObj (V : X.ProEt) : AddSubgroup (L.val.obj (op V)) where
  carrier := {s | ∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V), L.val.map f.op s ∈ M.obj W}
  add_mem' hs ht W f := by
    rw [map_add]
    exact add_mem (hs W f) (ht W f)
  zero_mem' W f := by
    rw [map_zero]
    exact zero_mem _
  neg_mem' hs W f := by
    rw [map_neg]
    exact neg_mem (hs W f)

/-- These sections are stable under restriction. -/
theorem AdicLattice.map_mem_of_mem_extensionObj {V V' : X.ProEt} {s : L.val.obj (op V)}
    (hs : s ∈ M.extensionObj V) (f : V' ⟶ V) : L.val.map f.op s ∈ M.extensionObj V' := fun W g ↦ by
  have h := hs W (g ≫ f)
  rwa [op_comp, L.val.map_comp_apply] at h

/-- Over the open subscheme these sections are those of the lattice. -/
theorem AdicLattice.mem_extensionObj_iff {W : U.ProEt}
    {s : L.val.obj (op ((proEtMap j).obj W))} : s ∈ M.extensionObj ((proEtMap j).obj W) ↔
      (show ((AdicSheaf.restriction ℓ j).obj L).val.obj (op W) from s) ∈ M.obj W := by
  refine ⟨fun h ↦ ?_, fun h W' f ↦ ?_⟩
  · have := h W (𝟙 _)
    rwa [op_id, L.val.map_id] at this
  · obtain ⟨f, rfl⟩ := (proEtMap j).map_surjective f
    exact M.map_mem f h

/-- The restriction of a linear combination. -/
theorem map_constantCombination {V V' : X.ProEt} (f : V' ⟶ V) {n : ℕ} (a : Fin n → PadicAlgCl ℓ)
    (t : Fin n → L.val.obj (op V)) : L.val.restrictₛₗ f.op (constantCombination a t) =
      constantCombination a fun i ↦ L.val.restrictₛₗ f.op (t i) :=
  (map_sum (L.val.restrictₛₗ f.op) _ _).trans (Finset.sum_congr rfl fun _ _ ↦
    map_smulₛₗ (L.val.restrictₛₗ f.op) _ _)

variable (hL : VanishesOutside j L.val.presheaf)

include hL

/-- Locally every section is a linear combination of such sections. -/
theorem AdicLattice.exists_eq_combination_extensionObj {V : X.ProEt} (s : L.val.obj (op V)) :
    ∃ S ∈ Scheme.ProEt.topology X V, ∀ ⦃V' : X.ProEt⦄ (f : V' ⟶ V), S f →
      ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ) (t : Fin n → L.val.obj (op V')),
        (∀ i, t i ∈ M.extensionObj V') ∧ L.val.map f.op s = constantCombination a t := by
  let S : Sieve V :=
    { arrows V' f := ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ) (t : Fin n → L.val.obj (op V')),
        (∀ i, t i ∈ M.extensionObj V') ∧ L.val.map f.op s = constantCombination a t
      downward_closed := by
        rintro V₁ V₂ f ⟨n, a, t, ht, h⟩ g
        refine ⟨n, a, fun i ↦ L.val.restrictₛₗ g.op (t i),
          fun i ↦ M.map_mem_of_mem_extensionObj (ht i) g, ?_⟩
        rw [op_comp, L.val.map_comp_apply, h]
        exact map_constantCombination g a t }
  refine ⟨S, hL.mem_topology s (fun W f ↦ ?_) fun V' f hf ↦ ?_, fun _ _ ↦ id⟩
  · obtain ⟨T, hT, h⟩ := M.exists_eq_combination (U := W) (L.val.restrictₛₗ f.op s)
    refine (Scheme.ProEt.topology X).superset_covering ?_
      ((CoverPreserving.of_isContinuous (proEtMap j) _ _).cover_preserve hT)
    rintro V' _ ⟨W', g, k, hg, rfl⟩
    refine Sieve.downward_closed _ ?_ k
    obtain ⟨n, a, t, ht, h⟩ := h g hg
    refine ⟨n, a, t, fun i ↦ M.mem_extensionObj_iff.2 (ht i), ?_⟩
    rw [op_comp, L.val.map_comp_apply]
    exact h
  · exact ⟨0, 0, 0, finZeroElim, hf⟩

/-- Series of such sections have unique sums. -/
theorem AdicLattice.existsUnique_extensionObj [QuasiCompact j] {V : X.ProEt}
    {s : ℕ → L.val.obj (op V)} (hs : ∀ n, s n ∈ M.extensionObj V) :
    ∃! t : ℕ → L.val.obj (op V), ∀ n, t n ∈ M.extensionObj V ∧
      t n = s n + (scalarEnd ℓ ϖ L).val.app (op V) (t (n + 1)) := by
  have h0 {V₁ V₂ : X.ProEt} (f : V₂ ⟶ V₁) {s t t' : L.val.obj (op V₁)}
      (h : t = s + (scalarEnd ℓ ϖ L).val.app (op V₁) t') : L.val.restrictₛₗ f.op t =
        L.val.restrictₛₗ f.op s + (scalarEnd ℓ ϖ L).val.app (op V₂) (L.val.restrictₛₗ f.op t') := by
    rw [h, map_add]
    exact congrArg (L.val.restrictₛₗ f.op s + ·) (L.val.map_smul f.op _ _)
  have h1 (W : U.ProEt) {s : ℕ → L.val.obj (op ((proEtMap j).obj W))}
      (hs : ∀ n, s n ∈ M.extensionObj _) : ∃! t : ℕ → L.val.obj (op ((proEtMap j).obj W)),
        ∀ n, t n ∈ M.extensionObj _ ∧ t n = s n + (scalarEnd ℓ ϖ L).val.app _ (t (n + 1)) := by
    simp only [M.mem_extensionObj_iff] at hs ⊢
    exact M.existsUnique hs
  choose x hx hx' using fun (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V) ↦
    h1 W fun n ↦ M.map_mem_of_mem_extensionObj (hs n) f
  have h2 {W W' : U.ProEt} (g : W' ⟶ W) (f : (proEtMap j).obj W ⟶ V) :
      (fun n ↦ L.val.restrictₛₗ ((proEtMap j).map g).op (x W f n)) =
        x W' ((proEtMap j).map g ≫ f) := by
    refine hx' _ _ _ fun n ↦ ⟨M.map_mem_of_mem_extensionObj (hx W f n).1 _, ?_⟩
    rw [op_comp, L.val.map_comp_apply]
    exact h0 _ (hx W f n).2
  have h3 (n : ℕ) : ∃ y : L.val.obj (op V), ∀ W f, L.val.map f.op y = x W f n := by
    refine hL.exists_map_eq L.isSheaf (fun {W} f ↦ x W f n) (fun g f ↦ congrFun (h2 g f) n)
      fun S hS hS' ↦ mem_topology_of_isOpenImmersion j fun V' g hV' _ hg ↦ ?_
    obtain hg | hg := hg
    · exact apply_of_range_subset j hS g hg
    · refine hS' g fun W f ↦ congrFun (hx' W (f ≫ g) 0 fun m ↦ ⟨zero_mem _, ?_⟩).symm n
      have h3 : L.val.restrictₛₗ g.op (s m) = 0 :=
        (hL.subsingleton L.isSheaf hV' hg).elim _ _
      rw [op_comp, L.val.map_comp_apply]
      refine Eq.trans ?_ (congrArg₂ (· + ·) ((congrArg (L.val.restrictₛₗ f.op) h3).trans
        (map_zero _)).symm (map_zero ((scalarEnd ℓ ϖ L).val.app _).hom).symm)
      exact (add_zero _).symm
  choose y hy using h3
  refine ⟨y, fun n ↦ ⟨fun W f ↦ ?_, ?_⟩, fun t ht ↦ funext fun n ↦ ?_⟩
  · rw [hy]
    exact M.mem_extensionObj_iff.1 (hx W f n).1
  · refine hL.hom_ext L.isSheaf fun W f ↦ (hy n W f).trans ((hx W f n).2.trans ?_)
    rw [← hy]
    exact (h0 f rfl).symm
  · refine hL.hom_ext L.isSheaf fun W f ↦ Eq.trans ?_ (hy n W f).symm
    exact congrFun (hx' W f (fun n ↦ L.val.restrictₛₗ f.op (t n)) fun n ↦
      ⟨M.map_mem_of_mem_extensionObj (ht n).1 f, h0 f (ht n).2⟩) n

/-- The extension of a lattice in a sheaf that vanishes outside an open subscheme. -/
def AdicLattice.extension [QuasiCompact j] : AdicLattice O ϖ L where
  obj := M.extensionObj
  map_mem f _ hs := M.map_mem_of_mem_extensionObj hs f
  smul_mem {V a} ha s hs W f := by
    have h := M.smul_mem (U := W) (a := (coefficientPresheaf ℓ X).map f.op a)
      (fun x ↦ ha (f.left x)) (hs W f)
    exact (congrArg (· ∈ M.obj W) (L.val.map_smul f.op a s)).mpr h
  mem_of_local {V s S} hS h W f := by
    refine M.mem_of_local ((proEtMap j).cover_lift (Scheme.ProEt.topology U)
      (Scheme.ProEt.topology X) ((Scheme.ProEt.topology X).pullback_stable f hS)) fun W' g hg ↦ ?_
    have h := M.mem_extensionObj_iff.1 (h _ hg)
    rwa [op_comp, L.val.map_comp_apply] at h
  exists_eq_combination := M.exists_eq_combination_extensionObj hL
  eq_zero_of_combination {V n a} ha t ht h i := by
    refine hL.hom_ext L.isSheaf fun W f ↦ Eq.trans ?_ (map_zero _).symm
    refine M.eq_zero_of_combination ha (t := fun i ↦ L.val.restrictₛₗ f.op (t i))
      (fun i ↦ ht i W f) ?_ i
    refine (map_constantCombination f a t).symm.trans ?_
    rw [h]
    exact map_zero _
  existsUnique := M.existsUnique_extensionObj hL

variable {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}} (hG : VanishesOutside j G.obj)
  {π : ∀ W : U.ProEt, M.obj W →+ G.obj.obj (op ((proEtMap j).obj W))}
  (hπ : M.IsReduction (G := ((proEtMap j).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (Scheme.ProEt.topology U) (Scheme.ProEt.topology X)).obj G) π)

include hG hπ

/-- If a sheaf that vanishes outside an open subscheme is the reduction of a lattice over the
subscheme, then it is the reduction of the extended lattice. -/
theorem AdicLattice.exists_isReduction_extension [QuasiCompact j] (hϖ : ϖ ≠ 0) :
    ∃ π' : ∀ V : X.ProEt, (M.extension hL).obj V →+ G.obj.obj (op V),
      (M.extension hL).IsReduction π' := by
  have h1 (V : X.ProEt) (s : (M.extension hL).obj V) : ∃ y : G.obj.obj (op V),
      ∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V),
        G.obj.map f.op y = π W ⟨L.val.map f.op s.1, s.2 W f⟩ := by
    refine hG.exists_map_eq G.property (fun {W} f ↦ π W ⟨L.val.map f.op s.1, s.2 W f⟩)
      (fun {W W'} g f ↦ ?_) fun S hS hS' ↦ hL s.1 S hS fun V' g hg ↦ hS' g fun W f ↦ ?_
    · refine (hπ.naturality g ⟨L.val.map f.op s.1, s.2 W f⟩).symm.trans
        (congrArg (π W') (Subtype.ext ?_))
      exact (L.val.map_comp_apply f.op ((proEtMap j).map g).op s.1).symm
    · refine (congrArg (π W) (Subtype.ext ?_)).trans (map_zero _)
      refine (L.val.map_comp_apply g.op f.op s.1).trans ?_
      exact (congrArg (L.val.restrictₛₗ f.op) hg).trans (map_zero _)
  choose p hp using h1
  let π' (V : X.ProEt) : (M.extension hL).obj V →+ G.obj.obj (op V) :=
    .mk' (p V) fun s t ↦ hG.hom_ext G.property fun W f ↦ by
      rw [hp, map_add, hp, hp, ← map_add]
      exact congrArg (π W) (Subtype.ext (map_add (L.val.restrictₛₗ f.op) _ _))
  have h2 {V V' : X.ProEt} (g : V' ⟶ V) (s : (M.extension hL).obj V) :
      π' V' ⟨L.val.map g.op s.1, (M.extension hL).map_mem g s.2⟩ = G.obj.map g.op (π' V s) := by
    refine hG.hom_ext G.property fun W f ↦ (hp V' _ W f).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (G.obj.map_comp g.op f.op) (π' V s))
    refine Eq.trans ?_ (hp V s W (f ≫ g)).symm
    exact congrArg (π W) (Subtype.ext (L.val.map_comp_apply g.op f.op s.1).symm)
  have h3 {V : X.ProEt} {a b : PadicAlgCl ℓ} (hab : a * b = 1) (t : L.val.obj (op V)) :
      (scalarEnd ℓ a L).val.app (op V) ((scalarEnd ℓ b L).val.app (op V) t) = t := by
    have := scalarEnd_mul ℓ a b L
    rw [hab, scalarEnd_one] at this
    exact congrArg (fun φ : L ⟶ L ↦ φ.val.app (op V) t) this.symm
  have h4 {V V' : X.ProEt} (g : V' ⟶ V) (a : PadicAlgCl ℓ) (t : L.val.obj (op V)) :
      L.val.restrictₛₗ g.op ((scalarEnd ℓ a L).val.app (op V) t) =
        (scalarEnd ℓ a L).val.app (op V') (L.val.restrictₛₗ g.op t) :=
    L.val.map_smul g.op _ _
  refine ⟨π', ⟨h2, fun {V} s ↦ ⟨fun h ↦ ?_, ?_⟩, fun {V} g ↦ ?_⟩⟩
  · refine ⟨(scalarEnd ℓ ϖ⁻¹ L).val.app (op V) s.1, fun W f ↦ ?_, (h3 (mul_inv_cancel₀ hϖ) _).symm⟩
    obtain ⟨t, ht, hs⟩ := (hπ.eq_zero_iff ⟨L.val.map f.op s.1, s.2 W f⟩).1
      ((hp V s W f).symm.trans ((congrArg (G.obj.map f.op) h).trans (map_zero _)))
    have h5 : L.val.restrictₛₗ f.op ((scalarEnd ℓ ϖ⁻¹ L).val.app (op V) s.1) = t :=
      (h4 f ϖ⁻¹ s.1).trans ((congrArg ((scalarEnd ℓ ϖ⁻¹ L).val.app _) hs).trans
        (h3 (inv_mul_cancel₀ hϖ) _))
    exact (congrArg (· ∈ M.obj W) h5).mpr ht
  · rintro ⟨t, ht, hs⟩
    refine hG.hom_ext G.property fun W f ↦ (hp V s W f).trans ((hπ.eq_zero_iff _).2
      ⟨L.val.map f.op t, ht W f, ?_⟩ |>.trans (map_zero _).symm)
    exact (congrArg (L.val.restrictₛₗ f.op) hs).trans (h4 f ϖ t)
  · let S : Sieve V :=
      { arrows V' f := ∃ s, π' V' s = G.obj.map f.op g
        downward_closed := by
          rintro V₁ V₂ f ⟨s, hs⟩ k
          refine ⟨_, (h2 k s).trans ?_⟩
          rw [hs, op_comp, G.obj.map_comp]
          rfl }
    refine ⟨S, hG.mem_topology g (fun W f ↦ ?_) fun V' f hf ↦ ⟨0, (map_zero _).trans hf.symm⟩,
      fun _ _ ↦ id⟩
    obtain ⟨T, hT, h⟩ := hπ.exists_eq (G.obj.map f.op g)
    refine (Scheme.ProEt.topology X).superset_covering ?_
      ((CoverPreserving.of_isContinuous (proEtMap j) _ _).cover_preserve hT)
    rintro V' _ ⟨W', k, l, hk, rfl⟩
    refine Sieve.downward_closed _ ?_ l
    obtain ⟨s, hs⟩ := h k hk
    refine ⟨⟨s.1, M.mem_extensionObj_iff.2 s.2⟩, ?_⟩
    refine (ConcreteCategory.congr_hom (G.obj.map_id _) _).symm.trans ((hp _ _ W' (𝟙 _)).trans
      ((congrArg (π W') (Subtype.ext ?_)).trans (hs.trans ?_)))
    · exact congrArg (fun φ : L.val.presheaf.obj _ ⟶ _ ↦ φ s.1) (L.val.presheaf.map_id _)
    · exact (ConcreteCategory.congr_hom (G.obj.map_comp f.op ((proEtMap j).map k).op) g).symm

end Lattice

section Constant

variable {U X : Scheme.{u}} {j : U ⟶ X} [IsOpenImmersion j] {N : Type} [TopologicalSpace N]
  [DiscreteTopology N] [AddCommGroup N] [IsTopologicalAddGroup N]

/-- Locally constant functions that vanish on the complement of an open subscheme vanish in a
neighbourhood of the complement. -/
theorem vanishesOutside_vanishingSheaf :
    VanishesOutside j (vanishingSheaf (Set.range j)ᶜ N).obj := by
  intro V s S h1 h2
  let f : C(V.left, N) := s.down.1
  let W : Fin 2 → V.left.Opens := ![⟨f ⁻¹' {0}, (isOpen_discrete {0}).preimage f.continuous⟩,
    V.hom ⁻¹ᵁ j.opensRange]
  refine mem_topology_of_opens W (fun x ↦ ?_) S fun i ↦ ?_
  · by_cases hx : V.hom x ∈ Set.range j
    · exact ⟨1, hx⟩
    · exact ⟨0, s.down.2 x hx⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h2 _ (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ x.2)))
    · refine apply_of_range_subset j h1 _ ?_
      rintro _ ⟨x, rfl⟩
      exact x.2

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Subring (PadicAlgCl ℓ)} {ϖ : PadicAlgCl ℓ} {L : AdicSheaf ℓ X}
  (M : AdicLattice O ϖ ((AdicSheaf.restriction ℓ j).obj L))
  {π : ∀ W : U.ProEt, M.obj W →+ (vanishingSheaf (∅ : Set U) N).obj.obj (op W)}
  (hL : VanishesOutside j L.val.presheaf) (hπ : M.IsReduction π) (hϖ : ϖ ≠ 0)

include hπ hϖ

/-- If the reduction of a lattice is constant, then the reduction of the extended lattice is the
sheaf of locally constant functions that vanish on the complement. -/
theorem AdicLattice.exists_isReduction_vanishingSheaf [QuasiCompact j] :
    ∃ π' : ∀ V : X.ProEt, (M.extension hL).obj V →+
      (vanishingSheaf (Set.range j)ᶜ N).obj.obj (op V), (M.extension hL).IsReduction π' := by
  let e (W : U.ProEt) : (vanishingSheaf (∅ : Set U) N).obj.obj (op W) ≃+
      (vanishingSheaf (Set.range j)ᶜ N).obj.obj (op ((proEtMap j).obj W)) :=
    { toFun f := ⟨⟨f.down.1, fun x hx ↦ (hx ⟨W.hom x, rfl⟩).elim⟩⟩
      invFun f := ⟨⟨f.down.1, fun _ hx ↦ hx.elim⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  refine M.exists_isReduction_extension hL vanishesOutside_vanishingSheaf
    (π := fun W ↦ (e W).toAddMonoidHom.comp (π W)) ⟨fun f s ↦ ?_, fun s ↦ ?_, fun {W} g ↦ ?_⟩ hϖ
  · exact congrArg (e _) (hπ.naturality f s)
  · exact (e _).map_eq_zero_iff.trans (hπ.eq_zero_iff s)
  · obtain ⟨S, hS, h⟩ := hπ.exists_eq ((e W).symm g)
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    obtain ⟨s, hs⟩ := h f hf
    exact ⟨s, congrArg (e V) hs⟩

end Constant

/-- Let a sheaf vanish on a closed subscheme with quasi-compact complement `U`. A lattice over `U`
with constant reduction `N` gives a lattice whose reduction is the sheaf of locally constant
functions to `N` that vanish on the closed subscheme. -/
theorem exists_isReduction_of_isZero_pullback {U X Z : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    [QuasiCompact j] (i : Z ⟶ X) [IsClosedImmersion i] (h : IsCompl (Set.range i) (Set.range j))
    {ℓ : ℕ} [Fact ℓ.Prime] {O : Subring (PadicAlgCl ℓ)} {ϖ : PadicAlgCl ℓ} (hϖ : ϖ ≠ 0)
    {L : AdicSheaf ℓ X} (hL : IsZero ((AdicSheaf.pullback ℓ i).obj L))
    (M : AdicLattice O ϖ ((AdicSheaf.pullback ℓ j).obj L)) {N : Type} [TopologicalSpace N]
    [DiscreteTopology N] [AddCommGroup N] [IsTopologicalAddGroup N]
    {π : ∀ W : U.ProEt, M.obj W →+ (vanishingSheaf (∅ : Set U) N).obj.obj (op W)}
    (hπ : M.IsReduction π) : ∃ (L₀ : AdicLattice O ϖ L) (π' : ∀ V : X.ProEt, L₀.obj V →+
      (vanishingSheaf (Set.range i) N).obj.obj (op V)), L₀.IsReduction π' := by
  rw [h.eq_compl]
  exact ⟨_, (M.ofIso ((restrictionIsoPullback ℓ j).symm.app L)).exists_isReduction_vanishingSheaf
    (vanishesOutside_of_isZero_pullback i h hL) (hπ.ofIso _) hϖ⟩

end ComparisonTheorems.GeometricCanonicalBasis

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Product
import Canon.Lemmas.FurtherNotions.TwistedPairing.RankZero
import Canon.Lemmas.KTheory.SectionAction

/-!
# Naturality of exterior products of twisted classes

Maps of the three algebras of sections that respect the products on pairs of frames extend to
the algebras of products, so they take exterior products to exterior products.  Pullbacks and
extensions by zero along compatible maps of frames are such maps.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.map`: naturality.
* `KTheory.CompactOperatorBundle.Pairing.isPairingMap_of_comp`: pullbacks.
* `KTheory.CompactOperatorBundle.Pairing.isPairingMap_of_extend`: extensions by zero.
-/

noncomputable section

namespace KTheory

/-- Algebra maps that agree on the terms of a decomposition agree on the sum. -/
theorem algHom_eq_of_decomposition {R W A B C : Type*} [Semiring R] [Algebra ℂ R] [Semiring W]
    [Algebra ℂ W] [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B] [Semiring C] [Algebra ℂ C]
    (S T : R →ₐ[ℂ] W) (u : A →ₐ[ℂ] R) (v : B →ₐ[ℂ] R) (w : C →ₐ[ℂ] R)
    (hu : ∀ a, S (u a) = T (u a)) (hv : ∀ b, S (v b) = T (v b)) (hw : ∀ c, S (w c) = T (w c))
    {z : ℂ} {a : A} {b : B} {c : C} {r : R} (hr : r = algebraMap ℂ R z + u a + v b + w c) :
    S r = T r := by
  simp [hr, hu, hv, hw]

/-- A map of algebras that respects three generating families and their actions respects the
actions on the sums of their elements. -/
theorem action_comm_of_decomposition {G R W A B C A' B' C' : Type*} [Group G] [Semiring R]
    [Algebra ℂ R] [Semiring W] [Algebra ℂ W] [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]
    [Semiring C] [Algebra ℂ C] [Semiring A'] [Algebra ℂ A'] [Semiring B'] [Algebra ℂ B']
    [Semiring C'] [Algebra ℂ C'] {σ : G →* (R →ₐ[ℂ] R)} {σ' : G →* (W →ₐ[ℂ] W)}
    {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)} {γ : G →* (C →ₐ[ℂ] C)}
    {α' : G →* (A' →ₐ[ℂ] A')} {β' : G →* (B' →ₐ[ℂ] B')} {γ' : G →* (C' →ₐ[ℂ] C')}
    {u : A →ₐ[ℂ] R} {v : B →ₐ[ℂ] R} {w : C →ₐ[ℂ] R} {u' : A' →ₐ[ℂ] W} {v' : B' →ₐ[ℂ] W}
    {w' : C' →ₐ[ℂ] W} {φA : A →ₐ[ℂ] A'} {φB : B →ₐ[ℂ] B'} {φC : C →ₐ[ℂ] C'}
    (hu : ∀ g a, u (α g a) = σ g (u a)) (hv : ∀ g b, v (β g b) = σ g (v b))
    (hw : ∀ g c, w (γ g c) = σ g (w c)) (hu' : ∀ g a, u' (α' g a) = σ' g (u' a))
    (hv' : ∀ g b, v' (β' g b) = σ' g (v' b)) (hw' : ∀ g c, w' (γ' g c) = σ' g (w' c))
    (hA : ∀ g a, φA (α g a) = α' g (φA a)) (hB : ∀ g b, φB (β g b) = β' g (φB b))
    (hC : ∀ g c, φC (γ g c) = γ' g (φC c)) (Φ : R →ₐ[ℂ] W) (hl : ∀ a, Φ (u a) = u' (φA a))
    (hr : ∀ b, Φ (v b) = v' (φB b)) (ht : ∀ c, Φ (w c) = w' (φC c)) (g : G) {z : ℂ} {a : A}
    {b : B} {c : C} {r : R} (h : r = algebraMap ℂ R z + u a + v b + w c) :
    Φ (σ g r) = σ' g (Φ r) :=
  algHom_eq_of_decomposition (Φ.comp (σ g)) ((σ' g).comp Φ) u v w
    (fun a => by rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hu, hl, hl, hA, hu'])
    (fun b => by rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hv, hr, hr, hB, hv'])
    (fun c => by rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hw, ht, ht, hC, hw']) h

/-- Maps that commute with two products of commuting maps take solutions of the first equation to
solutions of the second. -/
theorem map_cross_eq {G R S D T R' S' D' T' : Type*} [Group G] [TopologicalSpace G]
    [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S] [Semiring D] [Algebra ℂ D]
    [Semiring T] [Algebra ℂ T] [Semiring R'] [Algebra ℂ R'] [Semiring S'] [Algebra ℂ S']
    [Semiring D'] [Algebra ℂ D'] [Semiring T'] [Algebra ℂ T']
    {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)} {δ : G →* (D →ₐ[ℂ] D)} {γ : G →* (T →ₐ[ℂ] T)}
    {α' : G →* (R' →ₐ[ℂ] R')} {β' : G →* (S' →ₐ[ℂ] S')} {δ' : G →* (D' →ₐ[ℂ] D')}
    {γ' : G →* (T' →ₐ[ℂ] T')} (i : CommutingMaps α β δ) (i' : CommutingMaps α' β' δ')
    {t : T →ₐ[ℂ] D} (ht : ∀ g u, t (γ g u) = δ g (t u)) {t' : T' →ₐ[ℂ] D'}
    (ht' : ∀ g u, t' (γ' g u) = δ' g (t' u)) {φ₁ : R →ₐ[ℂ] R'}
    (h₁ : ∀ g u, φ₁ (α g u) = α' g (φ₁ u)) {φ₂ : S →ₐ[ℂ] S'}
    (h₂ : ∀ g u, φ₂ (β g u) = β' g (φ₂ u)) {φ : T →ₐ[ℂ] T'}
    (h₀ : ∀ g u, φ (γ g u) = γ' g (φ u)) {Φ : D →ₐ[ℂ] D'}
    (hΦ : ∀ g u, Φ (δ g u) = δ' g (Φ u)) (hl : ∀ u, Φ (i.left u) = i'.left (φ₁ u))
    (hr : ∀ u, Φ (i.right u) = i'.right (φ₂ u)) (hc : ∀ u, Φ (t u) = t' (φ u))
    {x : equivariantK0 α} {y : equivariantK0 β} {z : equivariantK0 γ}
    (h : equivariantK0.map t ht z = equivariantK0.cross i x y) :
    equivariantK0.map t' ht' (equivariantK0.map φ h₀ z) =
      equivariantK0.cross i' (equivariantK0.map φ₁ h₁ x) (equivariantK0.map φ₂ h₂ y) := by
  have hk : ∀ g u, Φ.comp t (γ g u) = δ' g (Φ.comp t u) := fun g u => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ht, hΦ]
  have hp : IsCommutingPair α β δ' (Φ.comp i.left) (Φ.comp i.right) :=
    ⟨fun a b => (i.commute a b).map Φ,
      fun g a => by rw [AlgHom.comp_apply, AlgHom.comp_apply, i.left_comm, hΦ],
      fun g b => by rw [AlgHom.comp_apply, AlgHom.comp_apply, i.right_comm, hΦ]⟩
  have hp' : IsCommutingPair α β δ' (i'.left.comp φ₁) (i'.right.comp φ₂) :=
    ⟨fun a b => i'.commute _ _,
      fun g a => by rw [AlgHom.comp_apply, AlgHom.comp_apply, h₁, i'.left_comm],
      fun g b => by rw [AlgHom.comp_apply, AlgHom.comp_apply, h₂, i'.right_comm]⟩
  rw [k0_map_map_eq _ _ _ _ _ hk (fun u => (hc u).symm), ← k0_map_map t ht Φ hΦ hk, h,
    i.cross_eq_k0Product, i'.cross_eq_k0Product, map_k0Product _ Φ hΦ hp,
    k0Product_congr (AlgHom.ext hl) (AlgHom.ext hr) hp hp']
  exact (k0Product_map _ φ₁ h₁ φ₂ h₂ hp' x y).symm

/-- The lift of a pair of maps is the pair of the lifts. -/
theorem lift_prod_apply {W W' M : Type*} [Semiring W] [Algebra ℂ W] [Semiring W'] [Algebra ℂ W']
    [NonUnitalRing M] [Module ℂ M] [IsScalarTower ℂ M M] [SMulCommClass ℂ M M] (g : M →ₙₐ[ℂ] W)
    (k : M →ₙₐ[ℂ] W') (x : Unitization ℂ M) :
    Unitization.lift (g.prod k) x = (Unitization.lift g x, Unitization.lift k x) :=
  Prod.ext (by simp [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply])
    (by simp [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply])

/-- Three pairs of maps to two algebras, whose mixed products lie in the third pair and whose
first components are independent, give a map of the algebras they generate. -/
theorem exists_algHom_of_graph {W W' A B C : Type*} [Ring W] [Algebra ℂ W] [Ring W'] [Algebra ℂ W']
    [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
    (gA : A →ₙₐ[ℂ] W) (gB : B →ₙₐ[ℂ] W) (gC : C →ₙₐ[ℂ] W)
    (kA : A →ₙₐ[ℂ] W') (kB : B →ₙₐ[ℂ] W') (kC : C →ₙₐ[ℂ] W')
    (hab : ∀ a b, ∃ c, gA a * gB b = gC c ∧ kA a * kB b = kC c)
    (hba : ∀ a b, ∃ c, gB b * gA a = gC c ∧ kB b * kA a = kC c)
    (hac : ∀ a c, ∃ c', gA a * gC c = gC c' ∧ kA a * kC c = kC c')
    (hca : ∀ a c, ∃ c', gC c * gA a = gC c' ∧ kC c * kA a = kC c')
    (hbc : ∀ b c, ∃ c', gB b * gC c = gC c' ∧ kB b * kC c = kC c')
    (hcb : ∀ b c, ∃ c', gC c * gB b = gC c' ∧ kC c * kB b = kC c')
    (hind : ∀ z a b c, algebraMap ℂ W z + gA a + gB b + gC c = 0 →
      z = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0)
    (D : Subalgebra ℂ W) (hD : D = (Unitization.lift gA).range ⊔ (Unitization.lift gB).range ⊔
      (Unitization.lift gC).range)
    (D' : Subalgebra ℂ W') (hA : ∀ x, Unitization.lift kA x ∈ D')
    (hB : ∀ x, Unitization.lift kB x ∈ D') (hC : ∀ x, Unitization.lift kC x ∈ D') :
    ∃ Φ : D →ₐ[ℂ] D',
      (∀ x (h : Unitization.lift gA x ∈ D), (Φ ⟨_, h⟩ : W') = Unitization.lift kA x) ∧
      (∀ x (h : Unitization.lift gB x ∈ D), (Φ ⟨_, h⟩ : W') = Unitization.lift kB x) ∧
      ∀ x (h : Unitization.lift gC x ∈ D), (Φ ⟨_, h⟩ : W') = Unitization.lift kC x := by
  let Δ : Subalgebra ℂ (W × W') := (Unitization.lift (gA.prod kA)).range ⊔
    (Unitization.lift (gB.prod kB)).range ⊔ (Unitization.lift (gC.prod kC)).range
  have pair := fun {u v w : W} {u' v' w' : W'} (h : u * v = w) (h' : u' * v' = w') =>
    (Prod.ext h h' : (u, u') * (v, v') = (w, w'))
  have hsplit : ∀ {e}, e ∈ Δ → ∃ z a b c,
      e = algebraMap ℂ (W × W') z + gA.prod kA a + gB.prod kB b + gC.prod kC c := fun he =>
    exists_eq_of_mem_sup_range_lift _ _ _ (fun a b => (hab a b).imp fun _ h => pair h.1 h.2)
      (fun a b => (hba a b).imp fun _ h => pair h.1 h.2)
      (fun a c => (hac a c).imp fun _ h => pair h.1 h.2)
      (fun a c => (hca a c).imp fun _ h => pair h.1 h.2)
      (fun b c => (hbc b c).imp fun _ h => pair h.1 h.2)
      (fun b c => (hcb b c).imp fun _ h => pair h.1 h.2) he
  have hfst : Δ.map (AlgHom.fst ℂ W W') = D := by
    simp only [Δ, hD, Algebra.map_sup, ← AlgHom.range_comp]
    congr 3
  have hsnd : Δ.map (AlgHom.snd ℂ W W') ≤ D' := by
    simp only [Δ, Algebra.map_sup, ← AlgHom.range_comp]
    refine sup_le (sup_le ?_ ?_) ?_ <;> rintro _ ⟨u, rfl⟩
    · change (Unitization.lift (gA.prod kA) u).2 ∈ D'
      rw [lift_prod_apply]
      exact hA u
    · change (Unitization.lift (gB.prod kB) u).2 ∈ D'
      rw [lift_prod_apply]
      exact hB u
    · change (Unitization.lift (gC.prod kC) u).2 ∈ D'
      rw [lift_prod_apply]
      exact hC u
  let π₁ : Δ →ₐ[ℂ] D :=
    ((AlgHom.fst ℂ W W').comp Δ.val).codRestrict _ fun e => hfst ▸ ⟨e.1, e.2, rfl⟩
  let π₂ : Δ →ₐ[ℂ] D' :=
    ((AlgHom.snd ℂ W W').comp Δ.val).codRestrict _ fun e => hsnd ⟨e.1, e.2, rfl⟩
  have hbij : Function.Bijective π₁ := by
    refine ⟨(injective_iff_map_eq_zero π₁).2 fun e he => ?_, fun r => ?_⟩
    · obtain ⟨z, a, b, c, hz⟩ := hsplit e.2
      have h₀ : e.1.1 = 0 := congrArg Subtype.val he
      rw [hz] at h₀
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hind z a b c (by simpa using h₀)
      exact Subtype.ext (hz.trans (by simp))
    · have hr : r.1 ∈ Δ.map (AlgHom.fst ℂ W W') := by
        rw [hfst]
        exact r.2
      obtain ⟨e, he, h⟩ := hr
      exact ⟨⟨e, he⟩, Subtype.ext h⟩
  have key : ∀ (e : Δ) (d : D), (d : W) = e.1.1 →
      (π₂.comp (AlgEquiv.ofBijective π₁ hbij).symm.toAlgHom d : W') = e.1.2 := fun e d hd => by
    obtain rfl : d = AlgEquiv.ofBijective π₁ hbij e := Subtype.ext hd
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
    rfl
  exact ⟨π₂.comp (AlgEquiv.ofBijective π₁ hbij).symm.toAlgHom,
    fun x h => (key ⟨_, le_sup_left (b := (Unitization.lift (gC.prod kC)).range)
      (le_sup_left (b := (Unitization.lift (gB.prod kB)).range) ⟨x, rfl⟩)⟩ ⟨_, h⟩
      (congrArg Prod.fst (lift_prod_apply gA kA x)).symm).trans
        (congrArg Prod.snd (lift_prod_apply gA kA x)),
    fun x h => (key ⟨_, le_sup_left (b := (Unitization.lift (gC.prod kC)).range)
      (le_sup_right (a := (Unitization.lift (gA.prod kA)).range) ⟨x, rfl⟩)⟩ ⟨_, h⟩
      (congrArg Prod.fst (lift_prod_apply gB kB x)).symm).trans
        (congrArg Prod.snd (lift_prod_apply gB kB x)),
    fun x h => (key ⟨_, le_sup_right (a := (Unitization.lift (gA.prod kA)).range ⊔
      (Unitization.lift (gB.prod kB)).range) ⟨x, rfl⟩⟩ ⟨_, h⟩
      (congrArg Prod.fst (lift_prod_apply gC kC x)).symm).trans
        (congrArg Prod.snd (lift_prod_apply gC kC x))⟩

namespace CompactOperatorBundle

section UnitMap

variable {G G' X Y H H' P Q : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G' Y] [ContinuousSMul G' Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G' Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G' Y H' Q}

/-- A map of sections, with a unit adjoined. -/
def sectionUnitMap (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra) :
    Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] Unitization ℂ σ.sectionAlgebra :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ σ.sectionAlgebra).comp φ)

/-- The scalar part is kept by a map of sections with a unit adjoined. -/
theorem fst_sectionUnitMap (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra)
    (x : Unitization ℂ τ.sectionAlgebra) : (sectionUnitMap φ x).fst = x.fst :=
  add_zero _

/-- The part without unit is mapped. -/
theorem snd_sectionUnitMap (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra)
    (x : Unitization ℂ τ.sectionAlgebra) : (sectionUnitMap φ x).snd = φ x.snd :=
  zero_add _

/-- A map of sections that commutes with translations along a homomorphism is equivariant along
it with a unit adjoined. -/
theorem sectionUnitMap_action_along {ψ : G' → G} (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra)
    (hφ : ∀ k s, φ (τ.translate (ψ k) s) = σ.translate k (φ s)) (k : G')
    (x : Unitization ℂ τ.sectionAlgebra) :
    sectionUnitMap φ (τ.action (ψ k) x) = σ.action k (sectionUnitMap φ x) :=
  Unitization.ext
    (by rw [fst_sectionUnitMap, fst_action, fst_action, fst_sectionUnitMap])
    (by rw [snd_sectionUnitMap, snd_action, snd_action, snd_sectionUnitMap, hφ])

/-- A lift of a composite is the lift after the map with a unit adjoined. -/
theorem lift_comp_eq {W : Type*} [Semiring W] [Algebra ℂ W]
    (k : σ.sectionAlgebra →ₙₐ[ℂ] W) (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra)
    (x : Unitization ℂ τ.sectionAlgebra) :
    Unitization.lift (k.comp φ) x = Unitization.lift k (sectionUnitMap φ x) := by
  simp only [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, fst_sectionUnitMap,
    snd_sectionUnitMap, NonUnitalAlgHom.comp_apply]

end UnitMap

section UnitMapAction

variable {G X Y H H' P Q : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H' Q}

/-- A map of sections that commutes with translations is equivariant with a unit adjoined. -/
theorem sectionUnitMap_action (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra)
    (hφ : ∀ g s, φ (τ.translate g s) = σ.translate g (φ s)) (g : G)
    (x : Unitization ℂ τ.sectionAlgebra) :
    sectionUnitMap φ (τ.action g x) = σ.action g (sectionUnitMap φ x) :=
  sectionUnitMap_action_along (ψ := id) φ hφ g x

/-- A map of sections with a unit adjoined keeps the rank of classes. -/
theorem augmentation_map_sectionUnitMap (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra)
    (hφ : ∀ g s, φ (τ.translate g s) = σ.translate g (φ s)) (x : equivariantK0 τ.action) :
    σ.augmentation (equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action φ hφ) x) =
      τ.augmentation x :=
  FurtherNotions.TwistedPairing.augmentation_map _ _ (fst_sectionUnitMap φ) x

end UnitMapAction

namespace Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- A sum of a scalar and of sections of the three twistings determines its terms. -/
theorem decomposition_eq_zero (μ : Pairing τ₁ τ₂ τ f) (hf : Function.Surjective f.1) {z : ℂ}
    {a : τ₁.sectionAlgebra} {b : τ₂.sectionAlgebra} {c : τ.sectionAlgebra}
    (h : algebraMap ℂ (Ambient H τ₁ τ₂) z + μ.ofLeft a + μ.ofRight b + μ.ofTarget c = 0) :
    z = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hz : z = 0 := by
    simpa [ofLeft, ofRight, ofTarget, Unitization.algebraMap_eq_inl] using
      congrArg (fun u : Ambient H τ₁ τ₂ => u.1.fst) h
  have ha : a = 0 := by
    simpa [ofLeft, ofRight, ofTarget, Unitization.algebraMap_eq_inl] using
      congrArg (fun u : Ambient H τ₁ τ₂ => u.1.snd) h
  have hb : b = 0 := by
    simpa [ofLeft, ofRight, ofTarget, Unitization.algebraMap_eq_inl] using
      congrArg (fun u : Ambient H τ₁ τ₂ => u.2.1.snd) h
  subst hz ha hb
  refine ⟨rfl, rfl, rfl, μ.section_ext hf fun p q => ?_⟩
  have h' := congrFun (congrFun (congrArg (fun u : Ambient H τ₁ τ₂ => u.2.2) h) p) q
  simpa [ofTarget] using h'

/-- A decomposition in the ambient algebra as one in the algebra of products. -/
theorem eq_decomposition (μ : Pairing τ₁ τ₂ τ f) {r : μ.productAlgebra} {z : ℂ}
    {a : τ₁.sectionAlgebra} {b : τ₂.sectionAlgebra} {c : τ.sectionAlgebra}
    (h : r.1 = algebraMap ℂ _ z + μ.ofLeft a + μ.ofRight b + μ.ofTarget c) :
    r = algebraMap ℂ μ.productAlgebra z +
      μ.commutingMaps.left (a : Unitization ℂ τ₁.sectionAlgebra) +
      μ.commutingMaps.right (b : Unitization ℂ τ₂.sectionAlgebra) +
      μ.targetMap (c : Unitization ℂ τ.sectionAlgebra) :=
  Subtype.ext (h.trans (by
    simp only [Subalgebra.coe_add, Subalgebra.coe_algebraMap, commutingMaps, targetMap,
      AlgHom.coe_codRestrict, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
      Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add]))

variable {G' X₁' X₂' X' H₁' H₂' H' P₁' P₂' P' : Type*} [Group G'] [TopologicalSpace G']
  [TopologicalSpace X₁'] [MulAction G' X₁'] [ContinuousSMul G' X₁']
  [TopologicalSpace X₂'] [MulAction G' X₂'] [ContinuousSMul G' X₂']
  [TopologicalSpace X'] [MulAction G' X'] [ContinuousSMul G' X']
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁'] [Nontrivial H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂'] [CompleteSpace H₂'] [Nontrivial H₂']
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P₁'] [MulAction G' P₁'] [TopologicalSpace P₂'] [MulAction G' P₂']
  [TopologicalSpace P'] [MulAction G' P']
  {τ₁' : CompactOperatorBundle G' X₁' H₁' P₁'} {τ₂' : CompactOperatorBundle G' X₂' H₂' P₂'}
  {τ' : CompactOperatorBundle G' X' H' P'} {f' : EquivariantMap G' (X₁' × X₂') X'}

/-- Maps of the three algebras of sections that take the mixed products, read on pairs of frames,
to the mixed products. -/
structure IsPairingMap (μ : Pairing τ₁ τ₂ τ f) (μ' : Pairing τ₁' τ₂' τ' f')
    (φ₁ : τ₁.sectionAlgebra →ₙₐ[ℂ] τ₁'.sectionAlgebra)
    (φ₂ : τ₂.sectionAlgebra →ₙₐ[ℂ] τ₂'.sectionAlgebra)
    (φ : τ.sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra) : Prop where
  /-- It keeps `a ⊗ b`. -/
  left_mul_right : ∀ a b c, (∀ p q, c.1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q)) →
    ∀ p q, (φ c).1 (μ'.frame p q) = μ'.left ((φ₁ a).1 p) * μ'.right ((φ₂ b).1 q)
  /-- It keeps `(a ⊗ 1) c`. -/
  left_mul_target : ∀ a c c', (∀ p q, c'.1 (μ.frame p q) = μ.left (a.1 p) * c.1 (μ.frame p q)) →
    ∀ p q, (φ c').1 (μ'.frame p q) = μ'.left ((φ₁ a).1 p) * (φ c).1 (μ'.frame p q)
  /-- It keeps `c (a ⊗ 1)`. -/
  target_mul_left : ∀ a c c', (∀ p q, c'.1 (μ.frame p q) = c.1 (μ.frame p q) * μ.left (a.1 p)) →
    ∀ p q, (φ c').1 (μ'.frame p q) = (φ c).1 (μ'.frame p q) * μ'.left ((φ₁ a).1 p)
  /-- It keeps `(1 ⊗ b) c`. -/
  right_mul_target : ∀ b c c',
    (∀ p q, c'.1 (μ.frame p q) = μ.right (b.1 q) * c.1 (μ.frame p q)) →
    ∀ p q, (φ c').1 (μ'.frame p q) = μ'.right ((φ₂ b).1 q) * (φ c).1 (μ'.frame p q)
  /-- It keeps `c (1 ⊗ b)`. -/
  target_mul_right : ∀ b c c',
    (∀ p q, c'.1 (μ.frame p q) = c.1 (μ.frame p q) * μ.right (b.1 q)) →
    ∀ p q, (φ c').1 (μ'.frame p q) = (φ c).1 (μ'.frame p q) * μ'.right ((φ₂ b).1 q)

variable {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁' τ₂' τ' f'}
  {φ₁ : τ₁.sectionAlgebra →ₙₐ[ℂ] τ₁'.sectionAlgebra}
  {φ₂ : τ₂.sectionAlgebra →ₙₐ[ℂ] τ₂'.sectionAlgebra}
  {φ : τ.sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra}

/-- The values on frames of a product that is a section of the target. -/
theorem apply_frame_of_mul_eq {u v : Ambient H τ₁ τ₂} {c : τ.sectionAlgebra}
    (h : u * v = μ.ofTarget c) (p : P₁) (q : P₂) :
    c.1 (μ.frame p q) = u.2.2 p q * v.2.2 p q :=
  (congrFun (congrFun (congrArg (fun e : Ambient H τ₁ τ₂ => e.2.2) h) p) q).symm

/-- A product is the section of the target with its values on frames. -/
theorem mul_eq_ofTarget {u v : Ambient H' τ₁' τ₂'} {c : τ'.sectionAlgebra} (h₁ : u.1 * v.1 = 0)
    (h₂ : u.2.1 * v.2.1 = 0) (h : ∀ p q, c.1 (μ'.frame p q) = u.2.2 p q * v.2.2 p q) :
    u * v = μ'.ofTarget c :=
  Prod.ext h₁ (Prod.ext h₂ (funext fun p => funext fun q => (h p q).symm))

/-- A map of pairings takes `(a ⊗ 1)(1 ⊗ b)` to that of the images. -/
theorem IsPairingMap.map_left_right (hm : IsPairingMap μ μ' φ₁ φ₂ φ) (hf : IsHomeomorph f.1)
    (a : τ₁.sectionAlgebra) (b : τ₂.sectionAlgebra) : ∃ e, μ.ofLeft a * μ.ofRight b = μ.ofTarget e ∧
      μ'.ofLeft (φ₁ a) * μ'.ofRight (φ₂ b) = μ'.ofTarget (φ e) := by
  obtain ⟨c, hc⟩ := (μ.exists_mul_eq_ofTarget hf a b 0).1
  exact ⟨c, hc, mul_eq_ofTarget (mul_zero _) (zero_mul _)
    (hm.left_mul_right a b c (apply_frame_of_mul_eq hc))⟩

/-- A map of pairings takes `(1 ⊗ b)(a ⊗ 1)` to that of the images. -/
theorem IsPairingMap.map_right_left (hm : IsPairingMap μ μ' φ₁ φ₂ φ) (hf : IsHomeomorph f.1)
    (a : τ₁.sectionAlgebra) (b : τ₂.sectionAlgebra) : ∃ e, μ.ofRight b * μ.ofLeft a = μ.ofTarget e ∧
      μ'.ofRight (φ₂ b) * μ'.ofLeft (φ₁ a) = μ'.ofTarget (φ e) := by
  obtain ⟨c, hc⟩ := (μ.exists_mul_eq_ofTarget hf a b 0).2.1
  exact ⟨c, hc, mul_eq_ofTarget (zero_mul _) (mul_zero _) fun p q => (hm.left_mul_right a b c
    (fun p q => (apply_frame_of_mul_eq hc p q).trans (μ.commute_left_right _ _).eq.symm) p q).trans
      (μ'.commute_left_right _ _).eq⟩

/-- A map of pairings takes `(a ⊗ 1) c` to that of the images. -/
theorem IsPairingMap.map_left_target (hm : IsPairingMap μ μ' φ₁ φ₂ φ) (hf : IsHomeomorph f.1)
    (a : τ₁.sectionAlgebra) (c : τ.sectionAlgebra) : ∃ e, μ.ofLeft a * μ.ofTarget c = μ.ofTarget e ∧
      μ'.ofLeft (φ₁ a) * μ'.ofTarget (φ c) = μ'.ofTarget (φ e) := by
  obtain ⟨c', hc⟩ := (μ.exists_mul_eq_ofTarget hf a 0 c).2.2.1
  exact ⟨c', hc, mul_eq_ofTarget (mul_zero _) (mul_zero _)
    (hm.left_mul_target a c c' (apply_frame_of_mul_eq hc))⟩

/-- A map of pairings takes `c (a ⊗ 1)` to that of the images. -/
theorem IsPairingMap.map_target_left (hm : IsPairingMap μ μ' φ₁ φ₂ φ) (hf : IsHomeomorph f.1)
    (a : τ₁.sectionAlgebra) (c : τ.sectionAlgebra) : ∃ e, μ.ofTarget c * μ.ofLeft a = μ.ofTarget e ∧
      μ'.ofTarget (φ c) * μ'.ofLeft (φ₁ a) = μ'.ofTarget (φ e) := by
  obtain ⟨c', hc⟩ := (μ.exists_mul_eq_ofTarget hf a 0 c).2.2.2.1
  exact ⟨c', hc, mul_eq_ofTarget (zero_mul _) (mul_zero _)
    (hm.target_mul_left a c c' (apply_frame_of_mul_eq hc))⟩

/-- A map of pairings takes `(1 ⊗ b) c` to that of the images. -/
theorem IsPairingMap.map_right_target (hm : IsPairingMap μ μ' φ₁ φ₂ φ) (hf : IsHomeomorph f.1)
    (b : τ₂.sectionAlgebra) (c : τ.sectionAlgebra) :
      ∃ e, μ.ofRight b * μ.ofTarget c = μ.ofTarget e ∧
      μ'.ofRight (φ₂ b) * μ'.ofTarget (φ c) = μ'.ofTarget (φ e) := by
  obtain ⟨c', hc⟩ := (μ.exists_mul_eq_ofTarget hf 0 b c).2.2.2.2.1
  exact ⟨c', hc, mul_eq_ofTarget (mul_zero _) (mul_zero _)
    (hm.right_mul_target b c c' (apply_frame_of_mul_eq hc))⟩

/-- A map of pairings takes `c (1 ⊗ b)` to that of the images. -/
theorem IsPairingMap.map_target_right (hm : IsPairingMap μ μ' φ₁ φ₂ φ) (hf : IsHomeomorph f.1)
    (b : τ₂.sectionAlgebra) (c : τ.sectionAlgebra) :
      ∃ e, μ.ofTarget c * μ.ofRight b = μ.ofTarget e ∧
      μ'.ofTarget (φ c) * μ'.ofRight (φ₂ b) = μ'.ofTarget (φ e) := by
  obtain ⟨c', hc⟩ := (μ.exists_mul_eq_ofTarget hf 0 b c).2.2.2.2.2
  exact ⟨c', hc, mul_eq_ofTarget (mul_zero _) (zero_mul _)
    (hm.target_mul_right b c c' (apply_frame_of_mul_eq hc))⟩

/-- A map of pairings extends to the algebras of products. -/
theorem IsPairingMap.exists_algHom (hm : IsPairingMap μ μ' φ₁ φ₂ φ) (hf : IsHomeomorph f.1) :
    ∃ Φ : μ.productAlgebra →ₐ[ℂ] μ'.productAlgebra,
      (∀ x, Φ (μ.commutingMaps.left x) = μ'.commutingMaps.left (sectionUnitMap φ₁ x)) ∧
      (∀ y, Φ (μ.commutingMaps.right y) = μ'.commutingMaps.right (sectionUnitMap φ₂ y)) ∧
      ∀ x, Φ (μ.targetMap x) = μ'.targetMap (sectionUnitMap φ x) := by
  obtain ⟨Φ, hl, hr, ht⟩ := exists_algHom_of_graph μ.ofLeft μ.ofRight μ.ofTarget
    (μ'.ofLeft.comp φ₁) (μ'.ofRight.comp φ₂) (μ'.ofTarget.comp φ)
    (hm.map_left_right hf) (hm.map_right_left hf) (hm.map_left_target hf)
    (hm.map_target_left hf) (hm.map_right_target hf) (hm.map_target_right hf)
    (fun z a b c h => μ.decomposition_eq_zero hf.surjective h) μ.productAlgebra rfl
    μ'.productAlgebra
    (fun x => (congrArg (· ∈ μ'.productAlgebra) (lift_comp_eq μ'.ofLeft φ₁ x)).mpr
      (μ'.commutingMaps.left (sectionUnitMap φ₁ x)).2)
    (fun x => (congrArg (· ∈ μ'.productAlgebra) (lift_comp_eq μ'.ofRight φ₂ x)).mpr
      (μ'.commutingMaps.right (sectionUnitMap φ₂ x)).2)
    (fun x => (congrArg (· ∈ μ'.productAlgebra) (lift_comp_eq μ'.ofTarget φ x)).mpr
      (μ'.targetMap (sectionUnitMap φ x)).2)
  exact ⟨Φ,
    fun x => Subtype.ext ((hl x (μ.commutingMaps.left x).2).trans (lift_comp_eq μ'.ofLeft φ₁ x)),
    fun y => Subtype.ext ((hr y (μ.commutingMaps.right y).2).trans (lift_comp_eq μ'.ofRight φ₂ y)),
    fun x => Subtype.ext ((ht x (μ.targetMap x).2).trans (lift_comp_eq μ'.ofTarget φ x))⟩

/-- An extension of maps of sections that are equivariant along a homomorphism to the algebras of
products is equivariant along it. -/
theorem productMap_action (ψ : G' →* G) (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    (h₁ : ∀ k s, φ₁ (τ₁.translate (ψ k) s) = τ₁'.translate k (φ₁ s))
    (h₂ : ∀ k s, φ₂ (τ₂.translate (ψ k) s) = τ₂'.translate k (φ₂ s))
    (h₀ : ∀ k s, φ (τ.translate (ψ k) s) = τ'.translate k (φ s))
    {Φ : μ.productAlgebra →ₐ[ℂ] μ'.productAlgebra}
    (hl : ∀ x, Φ (μ.commutingMaps.left x) = μ'.commutingMaps.left (sectionUnitMap φ₁ x))
    (hr : ∀ y, Φ (μ.commutingMaps.right y) = μ'.commutingMaps.right (sectionUnitMap φ₂ y))
    (ht : ∀ x, Φ (μ.targetMap x) = μ'.targetMap (sectionUnitMap φ x)) (k : G')
    (r : μ.productAlgebra) : Φ (μ.productAction (ψ k) r) = μ'.productAction k (Φ r) := by
  obtain ⟨z, a, b, c, h⟩ := μ.exists_eq_of_mem_productAlgebra hf r.2
  exact action_comm_of_decomposition (σ := μ.productAction.comp ψ) (α := τ₁.action.comp ψ)
    (β := τ₂.action.comp ψ) (γ := τ.action.comp ψ)
    (fun _ => μ.commutingMaps.left_comm _) (fun _ => μ.commutingMaps.right_comm _)
    (fun _ => μ.targetMap_action _) μ'.commutingMaps.left_comm μ'.commutingMaps.right_comm
    μ'.targetMap_action (sectionUnitMap_action_along φ₁ h₁) (sectionUnitMap_action_along φ₂ h₂)
    (sectionUnitMap_action_along φ h₀) Φ hl hr ht k (μ.eq_decomposition h)

end Pairing

namespace Pairing

variable {G X₁ X₂ X X₁' X₂' X' H₁ H₂ H H₁' H₂' H' P₁ P₂ P P₁' P₂' P' : Type*} [Group G]
  [TopologicalSpace G] [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁'] [MulAction G X₁'] [ContinuousSMul G X₁']
  [TopologicalSpace X₂'] [MulAction G X₂'] [ContinuousSMul G X₂']
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁'] [Nontrivial H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂'] [CompleteSpace H₂'] [Nontrivial H₂']
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁'] [MulAction G P₁']
  [TopologicalSpace P₂'] [MulAction G P₂'] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {τ₁' : CompactOperatorBundle G X₁' H₁' P₁'} {τ₂' : CompactOperatorBundle G X₂' H₂' P₂'}
  {τ' : CompactOperatorBundle G X' H' P'} {f' : EquivariantMap G (X₁' × X₂') X'}
  {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁' τ₂' τ' f'}
  {φ₁ : τ₁.sectionAlgebra →ₙₐ[ℂ] τ₁'.sectionAlgebra}
  {φ₂ : τ₂.sectionAlgebra →ₙₐ[ℂ] τ₂'.sectionAlgebra}
  {φ : τ.sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra}

/-- **Maps of pairings take exterior products to exterior products.** -/
theorem IsProduct.map (hm : IsPairingMap μ μ' φ₁ φ₂ φ) (hf' : IsHomeomorph f'.1)
    (h₁ : ∀ g s, φ₁ (τ₁.translate g s) = τ₁'.translate g (φ₁ s))
    (h₂ : ∀ g s, φ₂ (τ₂.translate g s) = τ₂'.translate g (φ₂ s))
    (h₀ : ∀ g s, φ (τ.translate g s) = τ'.translate g (φ s))
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (h : μ.IsProduct x y z) :
    μ'.IsProduct (equivariantK0.map (sectionUnitMap φ₁) (sectionUnitMap_action _ h₁) x)
      (equivariantK0.map (sectionUnitMap φ₂) (sectionUnitMap_action _ h₂) y)
      (equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action _ h₀) z) := by
  obtain ⟨Φ, hl, hr, ht⟩ := hm.exists_algHom h.isHomeomorph
  exact μ'.isProduct_of_map_eq hf'
    ((augmentation_map_sectionUnitMap φ₁ h₁ x).trans h.augmentation_left)
    ((augmentation_map_sectionUnitMap φ₂ h₂ y).trans h.augmentation_right)
    (map_cross_eq μ.commutingMaps μ'.commutingMaps μ.targetMap_action μ'.targetMap_action
      (sectionUnitMap_action φ₁ h₁) (sectionUnitMap_action φ₂ h₂) (sectionUnitMap_action φ h₀)
      (productMap_action (MonoidHom.id G) μ h.isHomeomorph h₁ h₂ h₀ hl hr ht) hl hr ht
      h.map_eq_cross)

end Pairing

namespace Pairing

variable {G G' X₁ X₂ X X₁' X₂' X' H₁ H₂ H P₁ P₂ P P₁' P₂' P' : Type*} [Group G] [TopologicalSpace G]
  [Group G'] [TopologicalSpace G']
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁'] [MulAction G' X₁'] [ContinuousSMul G' X₁']
  [TopologicalSpace X₂'] [MulAction G' X₂'] [ContinuousSMul G' X₂']
  [TopologicalSpace X'] [MulAction G' X'] [ContinuousSMul G' X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁'] [MulAction G' P₁']
  [TopologicalSpace P₂'] [MulAction G' P₂'] [TopologicalSpace P'] [MulAction G' P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {τ₁' : CompactOperatorBundle G' X₁' H₁ P₁'} {τ₂' : CompactOperatorBundle G' X₂' H₂ P₂'}
  {τ' : CompactOperatorBundle G' X' H P'} {f' : EquivariantMap G' (X₁' × X₂') X'}
  {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁' τ₂' τ' f'}
  {φ₁ : τ₁.sectionAlgebra →ₙₐ[ℂ] τ₁'.sectionAlgebra}
  {φ₂ : τ₂.sectionAlgebra →ₙₐ[ℂ] τ₂'.sectionAlgebra}
  {φ : τ.sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra}

/-- **Pullbacks along compatible maps of frames respect products.** -/
theorem isPairingMap_of_comp {F₁ : P₁' → P₁} {F₂ : P₂' → P₂} {F : P' → P}
    (hl : μ'.left = μ.left) (hr : μ'.right = μ.right)
    (hF : ∀ p q, F (μ'.frame p q) = μ.frame (F₁ p) (F₂ q))
    (hφ₁ : ∀ s, (φ₁ s).1 = s.1 ∘ F₁) (hφ₂ : ∀ s, (φ₂ s).1 = s.1 ∘ F₂)
    (hφ : ∀ s, (φ s).1 = s.1 ∘ F) : IsPairingMap μ μ' φ₁ φ₂ φ := by
  constructor <;> intro u v w h p q <;>
    simp only [hφ₁, hφ₂, hφ, Function.comp_apply, hF, hl, hr, h]

/-- **Extensions by zero along compatible maps of frames respect products.** -/
theorem isPairingMap_of_extend {F₁ : P₁ → P₁'} {F₂ : P₂ → P₂'} {F : P → P'}
    (hl : μ'.left = μ.left) (hr : μ'.right = μ.right)
    (hF : ∀ p q, μ'.frame (F₁ p) (F₂ q) = F (μ.frame p q))
    (hrange : ∀ p q, μ'.frame p q ∈ Set.range F → p ∈ Set.range F₁ ∧ q ∈ Set.range F₂)
    (hi₁ : Function.Injective F₁) (hi₂ : Function.Injective F₂) (hi : Function.Injective F)
    (hφ₁ : ∀ s, (φ₁ s).1 = Function.extend F₁ s.1 0)
    (hφ₂ : ∀ s, (φ₂ s).1 = Function.extend F₂ s.1 0)
    (hφ : ∀ s, (φ s).1 = Function.extend F s.1 0) : IsPairingMap μ μ' φ₁ φ₂ φ := by
  have out : ∀ {p q}, ¬(p ∈ Set.range F₁ ∧ q ∈ Set.range F₂) →
      ∀ s, (φ s).1 (μ'.frame p q) = 0 := fun {p q} hpq s => by
    rw [hφ, Function.extend_apply' _ _ _ fun ⟨r, hr'⟩ => hpq (hrange p q ⟨r, hr'⟩)]
    rfl
  refine ⟨fun a b c h p q => ?_, fun a c c' h p q => ?_, fun a c c' h p q => ?_,
    fun b c c' h p q => ?_, fun b c c' h p q => ?_⟩ <;>
  by_cases hpq : p ∈ Set.range F₁ ∧ q ∈ Set.range F₂
  all_goals first
    | (obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hpq
       simp only [hF, hφ₁, hφ₂, hφ, hi₁.extend_apply, hi₂.extend_apply, hi.extend_apply, hl, hr, h])
    | skip
  · rw [out hpq]
    rcases not_and_or.1 hpq with hp | hq
    · rw [hφ₁, Function.extend_apply' _ _ _ hp, Pi.zero_apply, map_zero, zero_mul]
    · rw [hφ₂, Function.extend_apply' _ _ _ hq, Pi.zero_apply, map_zero, mul_zero]
  all_goals simp only [out hpq, mul_zero, zero_mul]

end Pairing

namespace Pairing

variable {G X₁ X₂ X X₁' X₂' X' H₁ H₂ H P₁ P₂ P P₁' P₂' P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁'] [MulAction G X₁'] [ContinuousSMul G X₁']
  [TopologicalSpace X₂'] [MulAction G X₂'] [ContinuousSMul G X₂']
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁'] [MulAction G P₁']
  [TopologicalSpace P₂'] [MulAction G P₂'] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {τ₁' : CompactOperatorBundle G X₁' H₁ P₁'} {τ₂' : CompactOperatorBundle G X₂' H₂ P₂'}
  {τ' : CompactOperatorBundle G X' H P'} {f' : EquivariantMap G (X₁' × X₂') X'}
  {μ' : Pairing τ₁' τ₂' τ' f'}

/-- Over a surjection, frames of products in the image of a map over an injection of the bases
come from frames in the images. -/
theorem mem_range_of_frame_mem_range {F₁ : P₁ → P₁'} {F₂ : P₂ → P₂'} {F : P → P'}
    {j₁ : X₁ → X₁'} {j₂ : X₂ → X₂'} {j : X → X'}
    (hF₁ : IsBundleMap τ₁ τ₁' j₁ F₁) (hF₂ : IsBundleMap τ₂ τ₂' j₂ F₂)
    (hF : IsBundleMap τ τ' j F) (hf : Function.Surjective f.1)
    (hf' : Function.Injective f'.1) (hj : ∀ y, f'.1 (j₁ y.1, j₂ y.2) = j (f.1 y)) (p : P₁')
    (q : P₂') (h : μ'.frame p q ∈ Set.range F) : p ∈ Set.range F₁ ∧ q ∈ Set.range F₂ := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨y, hy⟩ := hf (τ.proj r)
  have he : (j₁ y.1, j₂ y.2) = (τ₁'.proj p, τ₂'.proj q) :=
    hf' ((hj y).trans ((congrArg j hy).trans
      ((hF.proj_map r).symm.trans ((congrArg τ'.proj hr).trans (μ'.proj_frame p q)))))
  rw [hF₁.range_eq, hF₂.range_eq]
  exact ⟨⟨y.1, congrArg Prod.fst he⟩, ⟨y.2, congrArg Prod.snd he⟩⟩

end Pairing

end CompactOperatorBundle

end KTheory

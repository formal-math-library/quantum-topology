/-
The reduced space at `1` and the moduli space of holonomies.
-/
import Canon.Geometry.Manifold.FlatConnection.BoundaryHolonomyModuli
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Goldman.LiouvilleMeasure
import Canon.Surface.StandardGenerators
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The reduced space and the holonomies

For elements `a`, `b`, `c` presenting a group with the surface relation, the tuples in the level
set of `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ` modulo simultaneous conjugation are the homomorphisms with the `φ cⱼ`
in the classes, modulo conjugation.

## Main results

* `Goldman.isOpenEmbedding_of_parameter`: a criterion for open embeddings into sets of classes.
* `Surface.IsPresentedBySurfaceRelation.exists_hom`: a point of the level set is the values on
  the generators of a homomorphism.
* `LieGroup.exists_reducedSpace_homeomorph`.
-/

open scoped commutatorElement

noncomputable section

universe u

namespace Goldman

variable {π G : Type*} [Group π] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map to conjugacy classes of homomorphisms is open. -/
theorem isOpenMap_homConjMk :
    letI := homTopology π G
    letI := homConjTopology π G
    IsOpenMap (CharacterVariety.HomConj.mk : (π →* G) → CharacterVariety.HomConj π G) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  intro U hU
  rw [isOpen_coinduced]
  have e : CharacterVariety.HomConj.mk ⁻¹' (CharacterVariety.HomConj.mk '' U) =
      ⋃ h : G, (fun φ : π →* G => (MulAut.conj h).toMonoidHom.comp φ) ⁻¹' U := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨ψ, hψ, h⟩
      obtain ⟨γ, hγ⟩ := Quotient.exact h.symm
      exact ⟨γ, hγ ▸ hψ⟩
    · rintro ⟨h, hh⟩
      exact ⟨_, hh, Quotient.sound (CharacterVariety.IsHomConj.symm ⟨h, rfl⟩)⟩
  rw [e]
  refine isOpen_iUnion fun h => hU.preimage ?_
  refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
  exact (continuous_const.mul ((continuous_apply (A := fun _ : π => G) γ).comp
    (continuous_induced_dom (f := fun φ : π →* G => (φ : π → G))))).mul continuous_const

open Topology in
omit [IsTopologicalGroup G] in
/-- A continuous map to classes of homomorphisms is an open embedding into a set of classes when
it is injective and the homomorphisms over its range form an open set with a continuous
parameter, whose class it takes there. -/
theorem isOpenEmbedding_of_parameter {X : Type*} [TopologicalSpace X]
    {S : Set (CharacterVariety.HomConj π G)} {e : X → S} (he : Function.Injective e)
    (W : Set (π →* G)) (r : W → X) :
    letI := homTopology π G
    letI := homConjTopology π G
    Continuous (fun x => (e x).1) → IsOpen W → Continuous r →
    (∀ φ : W, (e (r φ)).1 = CharacterVariety.HomConj.mk φ.1) →
    (∀ φ : π →* G, ∀ x, (e x).1 = CharacterVariety.HomConj.mk φ → φ ∈ W) →
    IsOpenEmbedding e := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  intro hc hW hr hre hmem
  refine .of_continuous_injective_isOpenMap (hc.subtype_mk fun x => (e x).2) he fun U hU => ?_
  let T : Set (CharacterVariety.HomConj π G) := (fun x => (e x).1) '' U
  have hT : IsOpen T := by
    refine isOpen_coinduced.2 ?_
    have heq : CharacterVariety.HomConj.mk ⁻¹' T = Subtype.val '' (r ⁻¹' U) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro φ ⟨x, hx, hφ⟩
        have h := hmem φ x hφ
        have hx' : r ⟨φ, h⟩ = x := he (Subtype.ext ((hre ⟨φ, h⟩).trans hφ.symm))
        exact ⟨⟨φ, h⟩, show r _ ∈ U from hx' ▸ hx, rfl⟩
      · rintro φ ⟨ψ, hψ, rfl⟩
        exact ⟨r ψ, hψ, hre ψ⟩
    rw [heq]
    exact hW.isOpenMap_subtype_val _ (hU.preimage hr)
  have heq : e '' U = Subtype.val ⁻¹' T := by
    refine Set.Subset.antisymm (fun q ⟨x, hx, hq⟩ => ⟨x, hx, congrArg Subtype.val hq⟩) ?_
    rintro q ⟨x, hx, hq⟩
    exact ⟨x, hx, Subtype.ext hq⟩
  rw [heq]
  exact hT.preimage continuous_subtype_val

end Goldman

namespace Surface

/-- Elements satisfying the surface relation are the values on the generators of a
homomorphism. -/
theorem IsPresentedBySurfaceRelation.exists_hom {π G : Type*} [Group π] [Group G] {g r : ℕ}
    {a b : Fin g → π} {c : Fin r → π} (h : IsPresentedBySurfaceRelation a b c) {A B : Fin g → G}
    {C : Fin r → G} (hrel : (List.ofFn fun i => ⁅A i, B i⁆).prod * (List.ofFn C).prod = 1) :
    ∃ φ : π →* G, ∀ i, φ (Sum.elim (Sum.elim a b) c i) = Sum.elim (Sum.elim A B) C i := by
  have hker : (FreeGroup.lift (Sum.elim (Sum.elim a b) c)).ker ≤
      (FreeGroup.lift (Sum.elim (Sum.elim A B) C)).ker := by
    rw [h.2]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn]
    refine Eq.trans ?_ hrel
    simp [Function.comp_def, map_commutatorElement]
  refine ⟨(FreeGroup.lift (Sum.elim (Sum.elim a b) c)).liftOfSurjective h.1 ⟨_, hker⟩, fun i => ?_⟩
  have e := MonoidHom.liftOfRightInverse_comp_apply (FreeGroup.lift (Sum.elim (Sum.elim a b) c)) _
    (Function.rightInverse_surjInv h.1)
    ⟨FreeGroup.lift (Sum.elim (Sum.elim A B) C), hker⟩ (FreeGroup.of i)
  simpa [MonoidHom.liftOfSurjective] using e

end Surface

namespace LieGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : Type*} [Group π] {g r : ℕ}

/-- The reduced space of the word at `1` is the moduli space of holonomies, by the holonomies
along the generators. -/
theorem exists_reducedSpace_homeomorph {a b : Fin g → π} {ℓ : Fin r → π}
    (h : Surface.IsPresentedBySurfaceRelation a b ℓ) (κ : Fin r → G) :
    let P := (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))
    letI : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    let Φ : P → G := fun p =>
      (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod * (List.ofFn fun j => (p.2 j).1).prod
    letI := Goldman.homConjTopology π G
    ∃ e : reducedSpace Φ 1 ≃ₜ
        FlatConnection.boundaryHolonomyModuli ℓ fun j => ConjClasses.mk (κ j),
      ∀ (p : {p : P // Φ p = 1}) (φ : π →* G),
        (∀ i, φ (a i) = (p.1.1 i).1 ∧ φ (b i) = (p.1.1 i).2) →
        (∀ j, φ (ℓ j) = (p.1.2 j).1) →
        (e (Quotient.mk _ p)).1 = CharacterVariety.HomConj.mk φ := by
  intro P
  let _ : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  intro Φ
  let _ := Goldman.homTopology π G
  let _ := Goldman.homConjTopology π G
  obtain ⟨hsurj, hker⟩ := id h
  let L := FreeGroup.lift (Sum.elim (Sum.elim a b) ℓ)
  let t : P → (Fin g ⊕ Fin g) ⊕ Fin r → G := fun p =>
    Sum.elim (Sum.elim (fun i => (p.1 i).1) fun i => (p.1 i).2) fun j => (p.2 j).1
  have hex : ∀ x : {p : P // Φ p = 1}, ∃ φ : π →* G,
      ∀ i, φ (Sum.elim (Sum.elim a b) ℓ i) = t x.1 i := fun x => h.exists_hom x.2
  let hol : {p : P // Φ p = 1} → π →* G := fun x => (hex x).choose
  have hhol : ∀ x i, hol x (Sum.elim (Sum.elim a b) ℓ i) = t x.1 i := fun x => (hex x).choose_spec
  have huniq : ∀ x (φ : π →* G), (∀ i, φ (Sum.elim (Sum.elim a b) ℓ i) = t x.1 i) → φ = hol x :=
    fun x φ hφ => MonoidHom.ext fun γ => by
      obtain ⟨w, rfl⟩ := hsurj γ
      exact DFunLike.congr_fun (FreeGroup.ext_hom (f := φ.comp L) (g := (hol x).comp L)
        fun i => by simp [L, hφ, hhol]) w
  let C : Set (CharacterVariety.HomConj π G) :=
    FlatConnection.boundaryHolonomyModuli ℓ fun j => ConjClasses.mk (κ j)
  have hC : ∀ φ : π →* G, CharacterVariety.HomConj.mk φ ∈ C ↔
      ∀ j, φ (ℓ j) ∈ MulAction.orbit (ConjAct G) (κ j) := fun φ => by
    constructor
    · rintro ⟨ψ, hψ, hψℓ⟩ j
      obtain ⟨γ, rfl⟩ := Quotient.exact hψ
      refine ConjAct.mem_orbit_conjAct.2 (IsConj.trans ?_
        (ConjClasses.mk_eq_mk_iff_isConj.1 (hψℓ j)))
      exact (isConj_iff.2 ⟨γ, rfl⟩ : IsConj (ψ (ℓ j)) _).symm
    · exact fun hφ => ⟨φ, rfl, fun j =>
        ConjClasses.mk_eq_mk_iff_isConj.2 (ConjAct.mem_orbit_conjAct.1 (hφ j))⟩
  let q : {p : P // Φ p = 1} → C := fun x =>
    ⟨CharacterVariety.HomConj.mk (hol x), (hC _).2 fun j => by
      rw [show ℓ j = Sum.elim (Sum.elim a b) ℓ (Sum.inr j) from rfl, hhol]
      exact (x.1.2 j).2⟩
  -- every homomorphism with boundary values in the classes comes from the level set
  let back : {φ : π →* G // CharacterVariety.HomConj.mk φ ∈ C} → P := fun φ =>
    (fun i => (φ.1 (a i), φ.1 (b i)), fun j => ⟨φ.1 (ℓ j), (hC φ.1).1 φ.2 j⟩)
  have hback : ∀ φ, Φ (back φ) = 1 := fun φ => by
    have e : L ((List.ofFn fun i : Fin g =>
          ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r)),
            FreeGroup.of (Sum.inl (Sum.inr i))⁆).prod *
        (List.ofFn fun j : Fin r => FreeGroup.of (Sum.inr j)).prod) = 1 := by
      rw [← MonoidHom.mem_ker, hker]
      exact Subgroup.subset_normalClosure rfl
    have e' := congrArg φ.1 e
    rw [map_one, map_mul, map_mul, map_list_prod, map_list_prod, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn, List.map_ofFn, List.map_ofFn] at e'
    refine Eq.trans ?_ e'
    simp [Φ, back, L, Function.comp_def, map_commutatorElement]
  have hcont : Continuous hol := by
    refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
    obtain ⟨w, rfl⟩ := hsurj γ
    have e : (fun x => hol x (L w)) = fun x : {p : P // Φ p = 1} => FreeGroup.lift (t x.1) w :=
      funext fun x => DFunLike.congr_fun (FreeGroup.ext_hom (f := (hol x).comp L)
        (g := FreeGroup.lift (t x.1)) fun i => by simp [L, hhol]) w
    show Continuous fun x => hol x (L w)
    rw [e]
    clear e
    induction w using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of i =>
      simp only [FreeGroup.lift_apply_of]
      rcases i with (i | i) | j
      · exact (((continuous_apply i).comp continuous_fst).comp continuous_subtype_val).fst
      · exact (((continuous_apply i).comp continuous_fst).comp continuous_subtype_val).snd
      · exact continuous_subtype_val.comp
          (((continuous_apply j).comp continuous_snd).comp continuous_subtype_val)
    | inv_of i hi => exact hi.inv.congr fun z => by simp
    | mul x y hx hy => exact (hx.mul hy).congr fun z => by simp
  have hbackc : Continuous back := by
    have hev : ∀ γ, Continuous fun φ : {φ : π →* G // CharacterVariety.HomConj.mk φ ∈ C} =>
        φ.1 γ := fun γ =>
      ((continuous_apply γ).comp continuous_induced_dom).comp continuous_subtype_val
    exact (continuous_pi fun i => (hev (a i)).prodMk (hev (b i))).prodMk
      (continuous_pi fun j => (hev (ℓ j)).subtype_mk _)
  -- the level set is homeomorphic to these homomorphisms
  have hq : IsOpenMap q := by
    let h' : {p : P // Φ p = 1} ≃ₜ {φ : π →* G // CharacterVariety.HomConj.mk φ ∈ C} :=
      { toFun := fun x => ⟨hol x, (q x).2⟩
        invFun := fun φ => ⟨back φ, hback φ⟩
        left_inv := fun x => Subtype.ext <| Prod.ext
          (funext fun i => Prod.ext (hhol x (Sum.inl (Sum.inl i))) (hhol x (Sum.inl (Sum.inr i))))
          (funext fun j => Subtype.ext (hhol x (Sum.inr j)))
        right_inv := fun φ => Subtype.ext (huniq ⟨back φ, hback φ⟩ φ.1 fun i => by
          rcases i with (i | i) | j <;> rfl).symm
        continuous_toFun := hcont.subtype_mk _
        continuous_invFun := hbackc.subtype_mk _ }
    exact ((Goldman.isOpenMap_homConjMk (π := π) (G := G)).restrictPreimage C).comp h'.isOpenMap
  have hqc : Continuous q := (continuous_coinduced_rng.comp hcont).subtype_mk _
  have hrel : ∀ x y : {p : P // Φ p = 1},
      (MulAction.orbitRel (Subgroup.centralizer ({1} : Set G)) P).r x.1 y.1 ↔ q x = q y := by
    intro x y
    rw [Subtype.ext_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine Quotient.sound (CharacterVariety.IsHomConj.symm ⟨k.1, ?_⟩)
      refine (huniq x _ fun i => ?_).symm
      show k.1 * hol y (Sum.elim (Sum.elim a b) ℓ i) * k.1⁻¹ = t x.1 i
      rw [hhol, ← hk]
      rcases i with (i | i) | j <;> rfl
    · intro e
      obtain ⟨k, hk⟩ := Quotient.exact e.symm
      refine ⟨⟨k, fun z hz => by rw [Set.mem_singleton_iff.1 hz, one_mul, mul_one]⟩, ?_⟩
      have hk' : ∀ i, t x.1 i = k * t y.1 i * k⁻¹ := fun i => by
        rw [← hhol, ← hhol, hk]
        rfl
      exact Prod.ext (funext fun i => Prod.ext (hk' (Sum.inl (Sum.inl i))).symm
        (hk' (Sum.inl (Sum.inr i))).symm) (funext fun j => Subtype.ext (hk' (Sum.inr j)).symm)
  let f : reducedSpace Φ 1 → C := Quotient.lift q fun x y hxy => (hrel x y).1 hxy
  have hf : Function.Bijective f := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨x⟩ ⟨y⟩ hxy
      exact Quotient.sound ((hrel x y).2 hxy)
    · obtain ⟨φ, hφ⟩ := Quotient.mk_surjective z.1
      have hmem : CharacterVariety.HomConj.mk φ ∈ C :=
        show Quotient.mk _ φ ∈ C from hφ.symm ▸ z.2
      refine ⟨Quotient.mk _ ⟨back ⟨φ, hmem⟩, hback _⟩, Subtype.ext ?_⟩
      refine Eq.trans ?_ hφ
      exact congrArg _ (huniq ⟨back ⟨φ, hmem⟩, hback _⟩ φ fun i => by
        rcases i with (i | i) | j <;> rfl).symm
  have hfo : IsOpenMap f := fun U hU => by
    have e : f '' U = q '' (Quotient.mk _ ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
        exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩
    rw [e]
    exact hq _ (hU.preimage continuous_quot_mk)
  refine ⟨(Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen (hqc.quotient_lift _) hfo,
    fun x φ h₁ h₂ => congrArg _ (huniq x φ ?_).symm⟩
  rintro ((i | i) | j)
  exacts [(h₁ i).1, (h₁ i).2, h₂ j]

end LieGroup

end

/-
Lemmas on peripheral subgroups and the peripheral structure.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Lemmas on the peripheral structure

The subgroups `FundamentalGroup.peripheralSubgroupB A a γ` for varying paths `γ` from a fixed point
`a` of `A` to the base point are exactly the conjugates of any one of them; moving `a` inside a
path component of `A` does not change this class; a change of base point and a homeomorphism carry
peripheral subgroups to peripheral subgroups, and the classes of a subset to the classes of its
image.

The last section applies this to the boundary: the peripheral structure
`FundamentalGroup.peripheralStructureB n X x` is invariant under homeomorphisms and changes of
base point, and it is computed for products with an interval and for spaces with trivial
fundamental group.
-/

open CategoryTheory unitInterval

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An element of `π₁(X, x)` lies in `peripheralSubgroupB A a γ` exactly when it is the transport
along `γ` of the image of a class of loops in `A` at `a`. -/
theorem mem_peripheralSubgroup_iff {A : Set X} {x : X} {a : A} {γ : Path (a : X) x}
    {g : FundamentalGroup X x} :
    g ∈ peripheralSubgroupB A a γ ↔ ∃ l : FundamentalGroup A a,
      fundamentalGroupMulEquivOfPath γ
        (map ⟨((↑) : A → X), continuous_subtype_val⟩ a l) = g := by
  simp [peripheralSubgroupB, Subgroup.mem_map, MonoidHom.mem_range]

/-- The subgroup carried by `A` along `γ` consists of the classes of the loops `γ⁻¹ · l · γ`, for
`l` a loop in `A` at the starting point of `γ`. -/
theorem mem_peripheralSubgroup_iff_exists_loop (A : Set X) {x : X} (a : A) (γ : Path (a : X) x)
    (g : FundamentalGroup X x) :
    g ∈ peripheralSubgroupB A a γ ↔ ∃ l : Path a a,
      g = fromPath (Path.Homotopic.Quotient.mk
        (γ.symm.trans ((l.map continuous_subtype_val).trans γ))) := by
  rw [mem_peripheralSubgroup_iff]
  constructor
  · rintro ⟨l, rfl⟩
    induction l using Quotient.inductionOn with
    | _ l => exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fromPath (Path.Homotopic.Quotient.mk l), rfl⟩

/-- Prolonging the path by `δ` carries the peripheral subgroup along `δ`. -/
theorem peripheralSubgroup_trans (A : Set X) {x y : X} (a : A) (γ : Path (a : X) x)
    (δ : Path x y) :
    peripheralSubgroupB A a (γ.trans δ) =
      (peripheralSubgroupB A a γ).map (fundamentalGroupMulEquivOfPath δ).toMonoidHom := by
  ext g
  simp only [mem_peripheralSubgroup_iff, Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_coe]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨_, ⟨l, rfl⟩, (fundamentalGroupMulEquivOfPath_trans γ δ _).symm⟩
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨l, fundamentalGroupMulEquivOfPath_trans γ δ _⟩

/-- Prolonging the path by a loop at the base point conjugates the peripheral subgroup by the
class of the loop. -/
theorem peripheralSubgroup_trans_loop (A : Set X) {x : X} (a : A) (γ : Path (a : X) x)
    (l : Path x x) :
    peripheralSubgroupB A a (γ.trans l) =
      (peripheralSubgroupB A a γ).map
        (MulAut.conj (fromPath (Path.Homotopic.Quotient.mk l))).toMonoidHom := by
  rw [peripheralSubgroup_trans]
  congr 1

/-- Homotopic paths give the same peripheral subgroup. -/
theorem peripheralSubgroup_congrB (A : Set X) {x : X} (a : A) {γ γ' : Path (a : X) x}
    (h : γ.Homotopic γ') : peripheralSubgroupB A a γ = peripheralSubgroupB A a γ' := by
  unfold peripheralSubgroupB
  rw [fundamentalGroupMulEquivOfPath_congr h]

/-- Two paths from the same point of `A` to the base point give conjugate peripheral subgroups:
the conjugating element is the class of the loop `γ⁻¹ · γ'`. -/
theorem peripheralSubgroup_eq_map_conj (A : Set X) {x : X} (a : A) (γ γ' : Path (a : X) x) :
    peripheralSubgroupB A a γ' =
      (peripheralSubgroupB A a γ).map
        (MulAut.conj (fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans γ')))).toMonoidHom := by
  rw [← peripheralSubgroup_trans_loop]
  apply peripheralSubgroup_congrB
  have h1 : (γ.trans (γ.symm.trans γ')).Homotopic ((γ.trans γ.symm).trans γ') :=
    ⟨(Path.Homotopy.transAssoc γ γ.symm γ').symm⟩
  have h2 : ((γ.trans γ.symm).trans γ').Homotopic ((Path.refl _).trans γ') :=
    Path.Homotopic.hcomp ⟨(Path.Homotopy.reflTransSymm γ).symm⟩ (Path.Homotopic.refl γ')
  have h3 : ((Path.refl _).trans γ').Homotopic γ' := ⟨Path.Homotopy.reflTrans γ'⟩
  exact ((h1.trans h2).trans h3).symm

/-- Every conjugate of a peripheral subgroup is the peripheral subgroup of another path. -/
theorem exists_path_peripheralSubgroup_eq_map_conj (A : Set X) {x : X} (a : A)
    (γ : Path (a : X) x) (g : FundamentalGroup X x) :
    ∃ γ' : Path (a : X) x,
      peripheralSubgroupB A a γ' = (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom := by
  induction g using Quotient.inductionOn with
  | _ l => exact ⟨γ.trans l, peripheralSubgroup_trans_loop A a γ l⟩

/-- The conjugacy class of a peripheral subgroup is the set of the peripheral subgroups of all
paths from the same point of `A` to the base point. -/
theorem setOf_conj_peripheralSubgroup (A : Set X) {x : X} (a : A) (γ : Path (a : X) x) :
    {K | ∃ g : FundamentalGroup X x,
        K = (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom} =
      {K | ∃ γ' : Path (a : X) x, K = peripheralSubgroupB A a γ'} := by
  ext K
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨γ', h⟩ := exists_path_peripheralSubgroup_eq_map_conj A a γ g
    exact ⟨γ', h.symm⟩
  · rintro ⟨γ', rfl⟩
    exact ⟨_, peripheralSubgroup_eq_map_conj A a γ γ'⟩

/-- Moving the point of `A` along a path inside `A` does not change the peripheral subgroup, if
the path to the base point is prolonged accordingly. -/
theorem peripheralSubgroup_path_in (A : Set X) {x : X} {a a' : A} (δ : Path a a')
    (γ' : Path (a' : X) x) :
    peripheralSubgroupB A a ((δ.map continuous_subtype_val).trans γ') =
      peripheralSubgroupB A a' γ' := by
  ext g
  simp only [mem_peripheralSubgroup_iff]
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨fundamentalGroupMulEquivOfPath δ l, ?_⟩
    rw [fundamentalGroupMulEquivOfPath_trans]
    congr 1
    exact map_fundamentalGroupMulEquivOfPath ⟨((↑) : A → X), continuous_subtype_val⟩ δ l
  · rintro ⟨l, rfl⟩
    refine ⟨fundamentalGroupMulEquivOfPath δ.symm l, ?_⟩
    rw [fundamentalGroupMulEquivOfPath_trans]
    congr 1
    have h := map_fundamentalGroupMulEquivOfPath ⟨((↑) : A → X), continuous_subtype_val⟩ δ
      (fundamentalGroupMulEquivOfPath δ.symm l)
    rw [← h]
    congr 1
    have := fundamentalGroupMulEquivOfPath_symm_apply δ.symm l
    rwa [Path.symm_symm] at this

/-- A set of subgroups is one of the classes of `A` exactly when it is the set of the peripheral
subgroups of all paths from some point of `A` that can be joined to the base point. -/
theorem mem_peripheralClasses_iff {A : Set X} {x : X}
    {S : Set (Subgroup (FundamentalGroup X x))} :
    S ∈ peripheralClassesB A x ↔ ∃ a : A, Nonempty (Path (a : X) x) ∧
      S = {K | ∃ γ : Path (a : X) x, K = peripheralSubgroupB A a γ} := by
  constructor
  · rintro ⟨a, γ, rfl⟩
    exact ⟨a, ⟨γ⟩, setOf_conj_peripheralSubgroup A a γ⟩
  · rintro ⟨a, ⟨γ⟩, rfl⟩
    exact ⟨a, γ, (setOf_conj_peripheralSubgroup A a γ).symm⟩

/-- The class of a peripheral subgroup does not depend on the path. -/
theorem setOf_conj_peripheralSubgroup_eq (A : Set X) {x : X} (a : A) (γ γ' : Path (a : X) x) :
    {K | ∃ g : FundamentalGroup X x,
        K = (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom} =
      {K | ∃ g : FundamentalGroup X x,
        K = (peripheralSubgroupB A a γ').map (MulAut.conj g).toMonoidHom} := by
  rw [setOf_conj_peripheralSubgroup, setOf_conj_peripheralSubgroup]

/-- Two points in the same path component of `A` determine the same conjugacy class. -/
theorem setOf_conj_peripheralSubgroup_of_joined (A : Set X) {x : X} {a a' : A} (δ : Path a a')
    (γ : Path (a : X) x) (γ' : Path (a' : X) x) :
    {K | ∃ g : FundamentalGroup X x,
        K = (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom} =
      {K | ∃ g : FundamentalGroup X x,
        K = (peripheralSubgroupB A a' γ').map (MulAut.conj g).toMonoidHom} := by
  rw [← peripheralSubgroup_path_in A δ γ']
  exact setOf_conj_peripheralSubgroup_eq A a _ _

/-- The image of a conjugacy class of subgroups under a surjective homomorphism is the conjugacy
class of the image subgroup. -/
theorem image_map_setOf_conj {G G' : Type*} [Group G] [Group G'] (φ : G →* G')
    (hφ : Function.Surjective φ) (K₀ : Subgroup G) :
    (fun K : Subgroup G => K.map φ) '' {K | ∃ g : G, K = K₀.map (MulAut.conj g).toMonoidHom} =
      {K' | ∃ g' : G', K' = (K₀.map φ).map (MulAut.conj g').toMonoidHom} := by
  have key : ∀ g : G, (K₀.map (MulAut.conj g).toMonoidHom).map φ =
      (K₀.map φ).map (MulAut.conj (φ g)).toMonoidHom := by
    intro g
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext k
    simp
  ext K'
  constructor
  · rintro ⟨K, ⟨g, rfl⟩, rfl⟩
    exact ⟨φ g, key g⟩
  · rintro ⟨g', rfl⟩
    obtain ⟨g, rfl⟩ := hφ g'
    exact ⟨_, ⟨g, rfl⟩, key g⟩

/-- A continuous map `f` that sends `A` into `B` sends each peripheral subgroup of `(X, A)` into
the corresponding peripheral subgroup of `(Y, B)`. -/
theorem map_peripheralSubgroup_le (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    {x : X} (a : A) (γ : Path (a : X) x) :
    (peripheralSubgroupB A a γ).map (map f x) ≤
      peripheralSubgroupB B ⟨f a, hf a.2⟩ (γ.map f.continuous) := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨l, rfl⟩ := mem_peripheralSubgroup_iff.1 hg
  refine mem_peripheralSubgroup_iff.2
    ⟨map ⟨hf.restrict f A B, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ a l, ?_⟩
  rw [map_fundamentalGroupMulEquivOfPath]
  congr 1
  induction l using Quotient.inductionOn with
  | _ l => rfl

/-- A homeomorphism `h` carries each peripheral subgroup of `(X, A)` onto the corresponding
peripheral subgroup of `(Y, h '' A)`. -/
theorem map_peripheralSubgroup_homeomorph (h : X ≃ₜ Y) (A : Set X) {x : X} (a : A)
    (γ : Path (a : X) x) :
    (peripheralSubgroupB A a γ).map (map (h : C(X, Y)) x) =
      peripheralSubgroupB (h '' A) ⟨h a, Set.mem_image_of_mem _ a.2⟩ (γ.map h.continuous) := by
  apply le_antisymm
  · exact map_peripheralSubgroup_le (h : C(X, Y)) (Set.mapsTo_image h A) a γ
  · intro g hg
    obtain ⟨l, rfl⟩ := mem_peripheralSubgroup_iff.1 hg
    obtain ⟨l', rfl⟩ := (map_homeomorph_bijective (h.image A) a).2 l
    refine ⟨fundamentalGroupMulEquivOfPath γ
      (map ⟨((↑) : A → X), continuous_subtype_val⟩ a l'),
      mem_peripheralSubgroup_iff.2 ⟨l', rfl⟩, ?_⟩
    rw [map_fundamentalGroupMulEquivOfPath]
    congr 1
    induction l' using Quotient.inductionOn with
    | _ l' => rfl

/-- A homeomorphism `h` carries the classes of `A` in `X` onto the classes of `h '' A` in `Y`. -/
theorem image_peripheralClasses_homeomorph (h : X ≃ₜ Y) (A : Set X) (x : X) :
    (fun S => (fun K : Subgroup (FundamentalGroup X x) => K.map (map (h : C(X, Y)) x)) '' S) ''
      peripheralClassesB A x = peripheralClassesB (h '' A) (h x) := by
  have hφ := (map_homeomorph_bijective h x).2
  have key : ∀ (a : A) (γ : Path (a : X) x),
      (fun K : Subgroup (FundamentalGroup X x) => K.map (map (h : C(X, Y)) x)) ''
        {K | ∃ g : FundamentalGroup X x,
          K = (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom} =
      {K' | ∃ g' : FundamentalGroup Y (h x),
          K' = (peripheralSubgroupB (h '' A) ⟨h a, Set.mem_image_of_mem _ a.2⟩
            (γ.map h.continuous)).map (MulAut.conj g').toMonoidHom} := by
    intro a γ
    rw [image_map_setOf_conj _ hφ, map_peripheralSubgroup_homeomorph]
    rfl
  ext S'
  constructor
  · rintro ⟨S, ⟨a, γ, rfl⟩, rfl⟩
    exact ⟨⟨h a, Set.mem_image_of_mem _ a.2⟩, γ.map h.continuous, key a γ⟩
  · rintro ⟨⟨_, a, ha, rfl⟩, γ', rfl⟩
    let γ : Path ((⟨a, ha⟩ : A) : X) x :=
      (γ'.map h.symm.continuous).cast (h.symm_apply_apply a).symm (h.symm_apply_apply x).symm
    exact ⟨_, ⟨⟨a, ha⟩, γ, rfl⟩,
      (key ⟨a, ha⟩ γ).trans (setOf_conj_peripheralSubgroup_eq (h '' A) _ _ _)⟩

/-- The change of base point along a path carries the classes of `A` at the initial point onto
its classes at the end point. -/
theorem image_peripheralClasses_path (A : Set X) {x y : X} (δ : Path x y) :
    (fun S => (fun K : Subgroup (FundamentalGroup X x) =>
      K.map (fundamentalGroupMulEquivOfPath δ).toMonoidHom) '' S) ''
      peripheralClassesB A x = peripheralClassesB A y := by
  have key : ∀ (a : A) (γ : Path (a : X) x),
      (fun K : Subgroup (FundamentalGroup X x) =>
        K.map (fundamentalGroupMulEquivOfPath δ).toMonoidHom) ''
        {K | ∃ g : FundamentalGroup X x,
          K = (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom} =
      {K' | ∃ g' : FundamentalGroup X y,
          K' = (peripheralSubgroupB A a (γ.trans δ)).map (MulAut.conj g').toMonoidHom} := by
    intro a γ
    rw [image_map_setOf_conj _ (fundamentalGroupMulEquivOfPath δ).surjective,
      peripheralSubgroup_trans]
  ext S'
  constructor
  · rintro ⟨S, ⟨a, γ, rfl⟩, rfl⟩
    exact ⟨a, γ.trans δ, key a γ⟩
  · rintro ⟨a, γ', rfl⟩
    exact ⟨_, ⟨a, γ'.trans δ.symm, rfl⟩,
      (key a (γ'.trans δ.symm)).trans (setOf_conj_peripheralSubgroup_eq A _ _ _)⟩

/-- The empty subset determines no class. -/
theorem peripheralClasses_empty (x : X) : peripheralClassesB (∅ : Set X) x = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨a, ha⟩, -⟩
  exact ha

/-- The only conjugate of the whole group is the whole group. -/
theorem setOf_conj_top {G : Type*} [Group G] :
    {K : Subgroup G | ∃ g : G, K = (⊤ : Subgroup G).map (MulAut.conj g).toMonoidHom} = {⊤} := by
  ext K
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective
  · rintro rfl
    exact ⟨1, (Subgroup.map_top_of_surjective _ (MulAut.conj (1 : G)).surjective).symm⟩

/-- A larger subset has larger peripheral subgroups. -/
theorem peripheralSubgroup_mono {A A' : Set X} (h : A ⊆ A') {x : X} (a : A)
    (γ : Path (a : X) x) :
    peripheralSubgroupB A a γ ≤ peripheralSubgroupB A' ⟨a, h a.2⟩ γ := by
  intro g hg
  obtain ⟨l, rfl⟩ := mem_peripheralSubgroup_iff.1 hg
  refine mem_peripheralSubgroup_iff.2
    ⟨map ⟨Set.inclusion h, continuous_inclusion h⟩ a l, ?_⟩
  congr 1
  induction l using Quotient.inductionOn with
  | _ l => rfl

/-- Conjugating a subgroup twice is conjugating by the product. -/
theorem map_conj_map_conjB {G : Type*} [Group G] (K : Subgroup G) (g g' : G) :
    (K.map (MulAut.conj g').toMonoidHom).map (MulAut.conj g).toMonoidHom =
      K.map (MulAut.conj (g * g')).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext k
  simp [mul_assoc]

/-- Each class of `A` is closed under conjugation. -/
theorem map_conj_mem_of_mem_peripheralClasses {A : Set X} {x : X}
    {S : Set (Subgroup (FundamentalGroup X x))} (hS : S ∈ peripheralClassesB A x)
    {K : Subgroup (FundamentalGroup X x)} (hK : K ∈ S) (g : FundamentalGroup X x) :
    K.map (MulAut.conj g).toMonoidHom ∈ S := by
  obtain ⟨a, γ, rfl⟩ := hS
  obtain ⟨g', rfl⟩ := hK
  exact ⟨g * g', map_conj_map_conjB _ g g'⟩

/-- Any two subgroups in one class of `A` are conjugate. -/
theorem exists_eq_map_conj_of_mem_peripheralClasses {A : Set X} {x : X}
    {S : Set (Subgroup (FundamentalGroup X x))} (hS : S ∈ peripheralClassesB A x)
    {K K' : Subgroup (FundamentalGroup X x)} (hK : K ∈ S) (hK' : K' ∈ S) :
    ∃ g : FundamentalGroup X x, K' = K.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨a, γ, rfl⟩ := hS
  obtain ⟨g, rfl⟩ := hK
  obtain ⟨g', rfl⟩ := hK'
  refine ⟨g' * g⁻¹, ?_⟩
  rw [map_conj_map_conjB, inv_mul_cancel_right]

/-- The classes of `A` are nonempty. -/
theorem nonempty_of_mem_peripheralClasses {A : Set X} {x : X}
    {S : Set (Subgroup (FundamentalGroup X x))} (hS : S ∈ peripheralClassesB A x) :
    S.Nonempty := by
  obtain ⟨a, γ, rfl⟩ := hS
  exact ⟨_, 1, rfl⟩

/-- If `A` is path-connected, it determines at most one class: the class read at any point of
`A`. -/
theorem peripheralClasses_eq_singleton_of_isPathConnected {A : Set X}
    [PathConnectedSpace A] {x : X} (a : A) (γ : Path (a : X) x) :
    peripheralClassesB A x =
      {{K | ∃ g : FundamentalGroup X x,
        K = (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom}} := by
  ext S
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨a', γ', rfl⟩
    exact setOf_conj_peripheralSubgroup_of_joined A (PathConnectedSpace.somePath a' a) γ' γ
  · rintro rfl
    exact ⟨a, γ, rfl⟩

/-- Along the constant path the peripheral subgroup is the image of the fundamental group of
`A`. -/
theorem peripheralSubgroup_refl (A : Set X) (a : A) :
    peripheralSubgroupB A a (Path.refl (a : X)) =
      (map ⟨((↑) : A → X), continuous_subtype_val⟩ a).range := by
  ext g
  rw [mem_peripheralSubgroup_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l, (fundamentalGroupMulEquivOfPath_refl _).symm⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l, fundamentalGroupMulEquivOfPath_refl _⟩

/-- The conjugacy class of a subgroup that is not normal has more than one member. -/
theorem not_subsingleton_setOf_conj_of_not_normal {G : Type*} [Group G] (K : Subgroup G)
    (h : ¬ K.Normal) :
    ¬ {K' : Subgroup G | ∃ g : G, K' = K.map (MulAut.conj g).toMonoidHom}.Subsingleton := by
  intro hs
  apply h
  rw [Subgroup.normal_iff_map_conj_eq]
  intro g
  have h1 : K.map (MulAut.conj (1 : G)).toMonoidHom = K := by
    rw [map_one]
    exact Subgroup.map_id K
  exact (hs ⟨g, rfl⟩ ⟨1, rfl⟩).trans h1

/-- If a homeomorphism carries `A` to a subset whose only class is that of the whole group, then
the only class of `A` is that of the whole group. -/
theorem peripheralClasses_eq_top_of_homeomorph (h : X ≃ₜ Y) (A : Set X) (x : X)
    (hA : peripheralClassesB (h '' A) (h x) = {{⊤}}) : peripheralClassesB A x = {{⊤}} := by
  have himg := image_peripheralClasses_homeomorph h A x
  rw [hA] at himg
  have hbij := map_homeomorph_bijective h x
  have htop : ∀ K : Subgroup (FundamentalGroup X x), K.map (map (h : C(X, Y)) x) = ⊤ → K = ⊤ := by
    intro K hK
    rw [← Subgroup.map_top_of_surjective _ hbij.2] at hK
    exact Subgroup.map_injective hbij.1 hK
  have key : ∀ S ∈ peripheralClassesB A x, S = {⊤} := by
    intro S hS
    have h1 : (fun K : Subgroup (FundamentalGroup X x) => K.map (map (h : C(X, Y)) x)) '' S ∈
        ({{⊤}} : Set (Set (Subgroup (FundamentalGroup Y (h x))))) := by
      rw [← himg]
      exact ⟨S, hS, rfl⟩
    rw [Set.mem_singleton_iff] at h1
    have h2 : ∀ K ∈ S, K = ⊤ := by
      intro K hK
      apply htop
      have h3 : K.map (map (h : C(X, Y)) x) ∈
          ({⊤} : Set (Subgroup (FundamentalGroup Y (h x)))) := by
        rw [← h1]
        exact ⟨K, hK, rfl⟩
      exact h3
    obtain ⟨K₀, hK₀⟩ := nonempty_of_mem_peripheralClasses hS
    ext K
    rw [Set.mem_singleton_iff]
    constructor
    · exact h2 K
    · rintro rfl
      rw [← h2 K₀ hK₀]
      exact hK₀
  ext S
  rw [Set.mem_singleton_iff]
  constructor
  · exact key S
  · rintro rfl
    have h4 : ({⊤} : Set (Subgroup (FundamentalGroup Y (h x)))) ∈
        (fun S => (fun K : Subgroup (FundamentalGroup X x) => K.map (map (h : C(X, Y)) x)) '' S) ''
          peripheralClassesB A x := by
      rw [himg]
      rfl
    obtain ⟨S, hS, -⟩ := h4
    rw [← key S hS]
    exact hS

section Product

variable {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]

/-- In a product `B × C`, the peripheral subgroups of the slice `B × {c₀}` are the kernel of the
homomorphism induced by the second projection. -/
theorem peripheralSubgroup_univ_prod_singleton (c₀ : C)
    (a : (Set.univ ×ˢ {c₀} : Set (B × C))) {x : B × C} (γ : Path (a : B × C) x) :
    peripheralSubgroupB (Set.univ ×ˢ {c₀}) a γ = (map (ContinuousMap.snd : C(B × C, C)) x).ker := by
  obtain ⟨⟨b, c⟩, ha⟩ := a
  obtain rfl : c = c₀ := ha.2
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    obtain ⟨l, rfl⟩ := mem_peripheralSubgroup_iff.1 hg
    rw [map_fundamentalGroupMulEquivOfPath]
    have h1 : map (ContinuousMap.snd : C(B × C, C)) (b, c)
        (map ⟨((↑) : (Set.univ ×ˢ {c} : Set (B × C)) → B × C), continuous_subtype_val⟩
          ⟨(b, c), ha⟩ l) = 1 := by
      induction l using Quotient.inductionOn with
      | _ p =>
        change fromPath (Path.Homotopic.Quotient.mk
          ((p.map continuous_subtype_val).map continuous_snd)) =
            fromPath (Path.Homotopic.Quotient.mk (Path.refl c))
        congr 2
        ext t
        exact (p t).2.2
    rw [h1, map_one]
  · intro hg
    set g' := (fundamentalGroupMulEquivOfPath γ).symm g with hg'
    have hgg' : fundamentalGroupMulEquivOfPath γ g' = g := MulEquiv.apply_symm_apply _ g
    have h2 : map (ContinuousMap.snd : C(B × C, C)) (b, c) g' = 1 := by
      rw [← hgg', map_fundamentalGroupMulEquivOfPath] at hg
      exact (map_eq_one_iff _ (fundamentalGroupMulEquivOfPath _).injective).1 hg
    have h3 : g' = map (sliceLeft c) b (prodMulEquiv b c g').1 := by
      apply (prodMulEquiv b c).injective
      rw [prodMulEquiv_map_inl]
      exact Prod.ext rfl h2
    let s : C(B, (Set.univ ×ˢ {c} : Set (B × C))) :=
      ⟨fun b' => ⟨(b', c), ⟨Set.mem_univ _, rfl⟩⟩, by fun_prop⟩
    refine mem_peripheralSubgroup_iff.2 ⟨map s b (prodMulEquiv b c g').1, ?_⟩
    rw [← hgg']
    congr 1
    conv_rhs => rw [h3]
    generalize (prodMulEquiv b c g').1 = α
    induction α using Quotient.inductionOn with
    | _ p => rfl

/-- In a product `B × C` with `C` simply connected, every peripheral subgroup of a union of
slices `B × T` is the whole group. -/
theorem peripheralSubgroup_univ_prod [SimplyConnectedSpace C] (T : Set C)
    (a : (Set.univ ×ˢ T : Set (B × C))) {x : B × C} (γ : Path (a : B × C) x) :
    peripheralSubgroupB (Set.univ ×ˢ T) a γ = ⊤ := by
  rw [eq_top_iff]
  have hsub : (Set.univ ×ˢ {(a : B × C).2} : Set (B × C)) ⊆ Set.univ ×ˢ T := by
    rintro ⟨b, c⟩ ⟨-, hc⟩
    exact ⟨Set.mem_univ _, by rw [Set.mem_singleton_iff.1 hc]; exact a.2.2⟩
  refine le_trans ?_
    (peripheralSubgroup_mono hsub ⟨(a : B × C), ⟨Set.mem_univ _, rfl⟩⟩ γ)
  rw [peripheralSubgroup_univ_prod_singleton]
  intro g _
  rw [MonoidHom.mem_ker]
  exact Subsingleton.elim _ _

/-- In a product `B × C` with `B` path-connected and `C` simply connected, a nonempty union of
slices `B × T` determines the single class of the whole group. -/
theorem peripheralClasses_univ_prod [PathConnectedSpace B] [SimplyConnectedSpace C]
    {T : Set C} (hT : T.Nonempty) (x : B × C) :
    peripheralClassesB (Set.univ ×ˢ T : Set (B × C)) x = {{⊤}} := by
  ext S
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, γ, rfl⟩
    rw [peripheralSubgroup_univ_prod, setOf_conj_top]
  · rintro rfl
    obtain ⟨c, hc⟩ := hT
    refine ⟨⟨(x.1, c), ⟨Set.mem_univ _, hc⟩⟩, PathConnectedSpace.somePath _ _, ?_⟩
    rw [peripheralSubgroup_univ_prod, setOf_conj_top]

/-- The unit interval is simply connected. -/
theorem simplyConnectedSpace_unitInterval : SimplyConnectedSpace I := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact SimplyConnectedSpace.ofContractible I

/-- If the fundamental group of the path-connected space `X` is trivial and `A` is not empty,
the only class is that of the trivial subgroup. -/
theorem peripheralClasses_of_subsingleton_group [PathConnectedSpace X] {A : Set X}
    (hA : A.Nonempty) (x : X) [Subsingleton (FundamentalGroup X x)] :
    peripheralClassesB A x = {{⊥}} := by
  have hall : ∀ K : Subgroup (FundamentalGroup X x), K = ⊥ := fun K =>
    Subgroup.eq_bot_of_subsingleton K
  have key : ∀ S ∈ peripheralClassesB A x, S = {⊥} := by
    intro S hS
    obtain ⟨K₀, hK₀⟩ := nonempty_of_mem_peripheralClasses hS
    ext K
    rw [Set.mem_singleton_iff]
    exact ⟨fun _ => hall K, fun h => by rw [h, ← hall K₀]; exact hK₀⟩
  ext S
  rw [Set.mem_singleton_iff]
  constructor
  · exact key S
  · rintro rfl
    obtain ⟨a, ha⟩ := hA
    have hmem : {K | ∃ g : FundamentalGroup X x,
        K = (peripheralSubgroupB A ⟨a, ha⟩ (PathConnectedSpace.somePath a x)).map
          (MulAut.conj g).toMonoidHom} ∈ peripheralClassesB A x := ⟨⟨a, ha⟩, _, rfl⟩
    rw [← key _ hmem]
    exact hmem

end Product

section Boundary

variable (n : ℕ) [NeZero n]

/-- The peripheral structure is the set of the classes determined by the boundary. -/
theorem peripheralStructure_eq (x : X) :
    peripheralStructureB n X x = peripheralClassesB (TopManifold.boundary n X) x :=
  rfl

/-- A space without boundary points has the empty peripheral structure. -/
theorem peripheralStructure_eq_empty (h : TopManifold.boundary n X = ∅) (x : X) :
    peripheralStructureB n X x = ∅ := by
  rw [peripheralStructure_eq, h, peripheralClasses_empty]

/-- A homeomorphism carries the peripheral structure onto the peripheral structure. -/
theorem image_peripheralStructure_homeomorph (h : X ≃ₜ Y) (x : X) :
    (fun S => (fun K : Subgroup (FundamentalGroup X x) => K.map (map (h : C(X, Y)) x)) '' S) ''
      peripheralStructureB n X x = peripheralStructureB n Y (h x) := by
  rw [peripheralStructure_eq, peripheralStructure_eq, ← TopManifold.image_boundary h]
  exact image_peripheralClasses_homeomorph h _ x

/-- The change of base point along a path carries the peripheral structure at the initial point
onto the peripheral structure at the end point. -/
theorem image_peripheralStructure_path {x y : X} (δ : Path x y) :
    (fun S => (fun K : Subgroup (FundamentalGroup X x) =>
      K.map (fundamentalGroupMulEquivOfPath δ).toMonoidHom) '' S) ''
      peripheralStructureB n X x = peripheralStructureB n X y :=
  image_peripheralClasses_path _ δ

/-- If a homeomorphism carries `X` to a space whose peripheral structure is the single class of
the whole group, then the peripheral structure of `X` is the single class of the whole group. -/
theorem peripheralStructure_eq_top_of_homeomorph (h : X ≃ₜ Y) (x : X)
    (hY : peripheralStructureB n Y (h x) = {{⊤}}) : peripheralStructureB n X x = {{⊤}} := by
  rw [peripheralStructure_eq, ← TopManifold.image_boundary h] at hY
  exact peripheralClasses_eq_top_of_homeomorph h _ x hY

/-- The peripheral structure of a product `B × [0, 1]` of dimension `n`, whose boundary consists
of the two ends, is the single class of the whole group. -/
theorem peripheralStructure_prod_unitInterval {B : Type*} [TopologicalSpace B]
    [PathConnectedSpace B]
    (hb : TopManifold.boundary n (B × I) = {p | p.2 = 0 ∨ p.2 = 1}) (x : B × I) :
    peripheralStructureB n (B × I) x = {{⊤}} := by
  have := simplyConnectedSpace_unitInterval
  have hset : {p : B × I | p.2 = 0 ∨ p.2 = 1} = Set.univ ×ˢ {0, 1} := by
    ext p
    simp
  rw [peripheralStructure_eq, hb, hset]
  exact peripheralClasses_univ_prod (Set.insert_nonempty 0 {1}) x

/-- If the fundamental group of the path-connected space `X` is trivial and `X` has a boundary
point, the peripheral structure is the single class of the trivial subgroup. -/
theorem peripheralStructure_of_subsingleton_group [PathConnectedSpace X]
    (hb : (TopManifold.boundary n X).Nonempty) (x : X) [Subsingleton (FundamentalGroup X x)] :
    peripheralStructureB n X x = {{⊥}} :=
  peripheralClasses_of_subsingleton_group hb x

end Boundary

end FundamentalGroup

import Canon.Lemmas.KhovanovR3.TriangleZigzag
import Canon.Published.Homology.GaussianElimination
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Gaussian elimination of matched generators

Let `G` be a set of generators with degrees, and `A` a matrix of incidence numbers whose square
is zero. They give a complex of free modules, `matrixComplex`. A matching divides the generators
into the starts and the ends of the matched pairs and the remaining ones, and so divides every
module of the complex into three summands. If the incidence number of every pair is its own
inverse, and no pair starts at a generator that is joined to the end of another pair, then the
pairs can be cancelled: this is the Gaussian elimination `elimination`.

`coefficient_zigzag` and `coefficient_reducedDifferential` give the matrices of the zigzag term and
of the reduced differential on the remaining generators. They are the matrices `KhovanovR3.zig` and
`KhovanovR3.redMatrix`, which are defined by these sums for the generators of a cube of circles.

## Main results

* `Published.Links.MatrixElimination.zig_eq`
* `Published.Links.MatrixElimination.redMatrix_eq`
-/

open CategoryTheory Limits Finsupp
open scoped Classical

noncomputable section

universe u v w

namespace Published.Links.MatrixElimination

open Published.Homology

variable {R : Type u} [CommRing R] {G : Type v}

/-- The component of an endomorphism of the free module on `G` that leads from the generators in
`S` to those in `T`. -/
def block (F : (G →₀ R) →ₗ[R] G →₀ R) (S T : Set G) :
    ModuleCat.of R (supported R R S) ⟶ ModuleCat.of R (supported R R T) :=
  ModuleCat.ofHom ((restrictDom R R T).comp (F.comp (supported R R S).subtype))

variable {F : (G →₀ R) →ₗ[R] G →₀ R} {S T U : Set G}

/-- An element supported in `S` is not changed when the coefficients outside `S` are dropped. -/
theorem filter_coe (h : S ⊆ T) (z : supported R R S) : (z : G →₀ R).filter (· ∈ T) = z :=
  (filter_eq_self_iff (· ∈ T) _).2 fun x hx => h (by
    by_contra hxS
    exact hx ((mem_supported' _ _).1 z.2 x hxS))

theorem block_id_self : block (LinearMap.id : (G →₀ R) →ₗ[R] G →₀ R) S S = 𝟙 _ := by
  ext z y
  exact DFunLike.congr_fun (filter_coe subset_rfl z) y

/-- A component after an inclusion. -/
theorem id_comp_block (h : S ⊆ T) : block LinearMap.id S T ≫ block F T U = block F S U := by
  ext z y
  change (F ((z : G →₀ R).filter (· ∈ T))).filter (· ∈ U) y = (F z).filter (· ∈ U) y
  rw [filter_coe h]

/-- A component before a projection. -/
theorem block_comp_id (h : U ⊆ T) : block F S T ≫ block LinearMap.id T U = block F S U := by
  ext z y
  change (((F z).filter (· ∈ T)).filter (· ∈ U)) y = (F z).filter (· ∈ U) y
  by_cases hy : y ∈ U
  · rw [filter_apply_pos (· ∈ U) _ hy, filter_apply_pos (· ∈ U) _ hy,
      filter_apply_pos (· ∈ T) _ (h hy)]
  · rw [filter_apply_neg (· ∈ U) _ hy, filter_apply_neg (· ∈ U) _ hy]

theorem block_id_of_disjoint (h : Disjoint S T) :
    block (LinearMap.id : (G →₀ R) →ₗ[R] G →₀ R) S T = 0 := by
  ext z y
  change (z : G →₀ R).filter (· ∈ T) y = 0
  by_cases hy : y ∈ T
  · rw [filter_apply_pos (· ∈ T) _ hy, (mem_supported' _ _).1 z.2 y (h.notMem_of_mem_right hy)]
  · exact filter_apply_neg (· ∈ T) _ hy

/-- Morphisms out of a free module on `S` are equal if they agree on the generators. -/
theorem hom_ext_single {N : ModuleCat R} {f g : ModuleCat.of R (supported R R S) ⟶ N}
    (h : ∀ x (hx : x ∈ S), f.hom ⟨single x 1, single_mem_supported R 1 hx⟩ =
      g.hom ⟨single x 1, single_mem_supported R 1 hx⟩) : f = g := by
  have key : f.hom.comp (restrictDom R R S) = g.hom.comp (restrictDom R R S) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change f.hom (restrictDom R R S (single x 1)) = g.hom (restrictDom R R S (single x 1))
    by_cases hx : x ∈ S
    · rw [show restrictDom R R S (single x 1) = ⟨single x 1, single_mem_supported R 1 hx⟩ from
        Subtype.ext (filter_single_of_pos (· ∈ S) hx), h x hx]
    · rw [show restrictDom R R S (single x 1) = 0 from
        Subtype.ext (filter_single_of_neg (· ∈ S) hx), map_zero, map_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  rw [show z = restrictDom R R S z from Subtype.ext (filter_coe subset_rfl z).symm]
  exact LinearMap.congr_fun key _

section Complex

variable {ι : Type w} {c : ComplexShape ι} {A : G → G →₀ R} {deg : G → ι}

theorem linearCombination_apply_eq_zero (hdeg : ∀ x y, A x y ≠ 0 → c.Rel (deg x) (deg y)) {i : ι}
    (z : supported R R {x | deg x = i}) {y : G} (h : ¬ c.Rel i (deg y)) :
    linearCombination R A (z : G →₀ R) y = 0 := by
  rw [linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : deg x = i := (mem_supported _ _).1 z.2 hx
  rw [smul_apply, show A x y = 0 from by_contra fun h' => h (hx' ▸ hdeg x y h'), smul_zero]

variable (A deg) in
/-- The complex of free modules with the generators `G`, of degrees `deg`, and the incidence
numbers `A`. -/
def matrixComplex (hdeg : ∀ x y, A x y ≠ 0 → c.Rel (deg x) (deg y))
    (hA : ∀ x, linearCombination R A (A x) = 0) : HomologicalComplex (ModuleCat R) c where
  X i := ModuleCat.of R (supported R R {x | deg x = i})
  d i j := block (linearCombination R A) {x | deg x = i} {x | deg x = j}
  shape i j h := by
    ext z y
    change (linearCombination R A (z : G →₀ R)).filter (· ∈ {x | deg x = j}) y = 0
    by_cases hy : deg y = j
    · rw [filter_apply_pos (· ∈ {x | deg x = j}) _ hy]
      exact linearCombination_apply_eq_zero hdeg z (hy ▸ h)
    · exact filter_apply_neg (· ∈ {x | deg x = j}) _ hy
  d_comp_d' i j k hij hjk := by
    have hsq : (linearCombination R A).comp (linearCombination R A) = 0 :=
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simpa using hA x)
    ext z y
    change (linearCombination R A ((linearCombination R A (z : G →₀ R)).filter
      (· ∈ {x | deg x = j}))).filter (· ∈ {x | deg x = k}) y = 0
    have h1 : (linearCombination R A (z : G →₀ R)).filter (· ∈ {x | deg x = j}) =
        linearCombination R A (z : G →₀ R) := (filter_eq_self_iff _ _).2 fun x hx => by
      by_contra hxj
      refine hx (linearCombination_apply_eq_zero hdeg z fun h => hxj ?_)
      exact (c.next_eq' h).symm.trans (c.next_eq' hij)
    rw [h1, ← LinearMap.comp_apply, hsq, LinearMap.zero_apply]
    exact DFunLike.congr_fun (filter_zero _) y

end Complex

/-- An object with three complementary retracts is their biproduct. -/
def splitOfRetracts {V : Type*} [Category* V] [Preadditive V] [HasBinaryBiproducts V]
    {X A B C : V} (a : A ⟶ X) (b : B ⟶ X) (c : C ⟶ X) (a' : X ⟶ A) (b' : X ⟶ B) (c' : X ⟶ C)
    (haa : a ≫ a' = 𝟙 A) (hbb : b ≫ b' = 𝟙 B) (hcc : c ≫ c' = 𝟙 C) (hab : a ≫ b' = 0)
    (hac : a ≫ c' = 0) (hba : b ≫ a' = 0) (hbc : b ≫ c' = 0) (hca : c ≫ a' = 0) (hcb : c ≫ b' = 0)
    (h : a' ≫ a + (b' ≫ b + c' ≫ c) = 𝟙 X) : X ≅ A ⊞ B ⊞ C where
  hom := biprod.lift a' (biprod.lift b' c')
  inv := biprod.desc a (biprod.desc b c)
  hom_inv_id := by rw [biprod.lift_desc, biprod.lift_desc, h]
  inv_hom_id := by ext <;> simp [haa, hbb, hcc, hab, hac, hba, hbc, hca, hcb]

/-- The free module on a set of generators that is divided into three families is the biproduct of
the free modules on the families. -/
def splitIso {D S T U : Set G} (hS : S ⊆ D) (hT : T ⊆ D) (hU : U ⊆ D) (hD : D ⊆ S ∪ (T ∪ U))
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U) :
    ModuleCat.of R (supported R R D) ≅ ModuleCat.of R (supported R R S) ⊞
      ModuleCat.of R (supported R R T) ⊞ ModuleCat.of R (supported R R U) :=
  splitOfRetracts (block LinearMap.id S D) (block LinearMap.id T D) (block LinearMap.id U D)
    (block LinearMap.id D S) (block LinearMap.id D T) (block LinearMap.id D U)
    (by rw [id_comp_block hS, block_id_self]) (by rw [id_comp_block hT, block_id_self])
    (by rw [id_comp_block hU, block_id_self]) (by rw [id_comp_block hS, block_id_of_disjoint hST])
    (by rw [id_comp_block hS, block_id_of_disjoint hSU])
    (by rw [id_comp_block hT, block_id_of_disjoint hST.symm])
    (by rw [id_comp_block hT, block_id_of_disjoint hTU])
    (by rw [id_comp_block hU, block_id_of_disjoint hSU.symm])
    (by rw [id_comp_block hU, block_id_of_disjoint hTU.symm]) (by
      ext z y
      change ((z : G →₀ R).filter (· ∈ S)).filter (· ∈ D) y +
        (((z : G →₀ R).filter (· ∈ T)).filter (· ∈ D) y +
          ((z : G →₀ R).filter (· ∈ U)).filter (· ∈ D) y) = (z : G →₀ R) y
      simp only [filter_apply]
      by_cases hy : y ∈ D
      · rcases hD hy with h | h | h
        · simp [hy, h, hST.notMem_of_mem_left h, hSU.notMem_of_mem_left h]
        · simp [hy, h, hST.notMem_of_mem_right h, hTU.notMem_of_mem_left h]
        · simp [hy, h, hSU.notMem_of_mem_right h, hTU.notMem_of_mem_right h]
      · simp [hy, (mem_supported' _ _).1 z.2 y hy])

section Elimination

variable {ι : Type w} {c : ComplexShape ι} {A : G → G →₀ R} {deg : G → ι}
  {K W : Type*} [Fintype K] (e : K ⊕ K ⊕ W ≃ G)

variable (A) in
/-- The endomorphism that leads from the end of every matched pair back to its start, with the
incidence number of the pair as coefficient. -/
def back : (G →₀ R) →ₗ[R] G →₀ R :=
  ∑ k, A (e (.inl k)) (e (.inr (.inl k))) •
    (lsingle (e (.inl k))).comp (lapply (e (.inr (.inl k))))

theorem back_apply (z : G →₀ R) : back A e z = ∑ k,
    single (e (.inl k)) (z (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k)))) := by
  simp [back, mul_comm]

variable (deg) in
/-- The generators of degree `i` in one of the three families. -/
def family {J : Type*} (f : J → G) (i : ι) : Set G :=
  {x | deg x = i ∧ x ∈ Set.range f}

theorem disjoint_family {J J' : Type*} {f : J → G} {g : J' → G} (h : ∀ a b, f a ≠ g b) (i : ι) :
    Disjoint (family deg f i) (family deg g i) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨-, a, rfl⟩ ⟨-, b, hb⟩
  exact h a b hb.symm

omit [Fintype K] in
theorem subset_union_family (i : ι) : {x | deg x = i} ⊆ family deg (e ∘ .inl) i ∪
    (family deg (e ∘ .inr ∘ .inl) i ∪ family deg (e ∘ .inr ∘ .inr) i) := fun x hx => by
  obtain ⟨k | k | r, rfl⟩ := e.surjective x
  · exact .inl ⟨hx, k, rfl⟩
  · exact .inr (.inl ⟨hx, k, rfl⟩)
  · exact .inr (.inr ⟨hx, r, rfl⟩)

variable (R deg) in
/-- The free module on the generators of degree `i` is the biproduct of those on the starts of
matched pairs, on their ends and on the remaining generators. -/
def split (i : ι) : ModuleCat.of R (supported R R {x | deg x = i}) ≅
    ModuleCat.of R (supported R R (family deg (e ∘ .inl) i)) ⊞
      ModuleCat.of R (supported R R (family deg (e ∘ .inr ∘ .inl) i)) ⊞
        ModuleCat.of R (supported R R (family deg (e ∘ .inr ∘ .inr) i)) :=
  splitIso (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) (subset_union_family e i)
    (disjoint_family (fun a b => by simp) i) (disjoint_family (fun a b => by simp) i)
    (disjoint_family (fun a b => by simp) i)

omit [Fintype K] in
theorem inl_split_inv (i : ι) : biprod.inl ≫ (split R deg e i).inv =
    block LinearMap.id (family deg (e ∘ .inl) i) {x | deg x = i} :=
  biprod.inl_desc _ _

omit [Fintype K] in
theorem inr_inr_split_inv (i : ι) : biprod.inr ≫ biprod.inr ≫ (split R deg e i).inv =
    block LinearMap.id (family deg (e ∘ .inr ∘ .inr) i) {x | deg x = i} :=
  (congrArg _ (biprod.inr_desc _ _)).trans (biprod.inr_desc _ _)

omit [Fintype K] in
theorem split_hom_snd_fst (i : ι) : (split R deg e i).hom ≫ biprod.snd ≫ biprod.fst =
    block LinearMap.id {x | deg x = i} (family deg (e ∘ .inr ∘ .inl) i) := by
  simp [split, splitIso, splitOfRetracts]

omit [Fintype K] in
theorem split_hom_snd_snd (i : ι) : (split R deg e i).hom ≫ biprod.snd ≫ biprod.snd =
    block LinearMap.id {x | deg x = i} (family deg (e ∘ .inr ∘ .inr) i) := by
  simp [split, splitIso, splitOfRetracts]

section Components

variable (F) (i j : ι)

omit [Fintype K]

theorem source_target : biprod.inl ≫ (split R deg e i).inv ≫
    block F {x | deg x = i} {x | deg x = j} ≫ (split R deg e j).hom ≫ biprod.snd ≫ biprod.fst =
      block F (family deg (e ∘ .inl) i) (family deg (e ∘ .inr ∘ .inl) j) := by
  rw [reassoc_of% (inl_split_inv (R := R) (deg := deg) e i), split_hom_snd_fst,
    block_comp_id fun _ h => h.1, id_comp_block fun _ h => h.1]

theorem source_rest : biprod.inl ≫ (split R deg e i).inv ≫
    block F {x | deg x = i} {x | deg x = j} ≫ (split R deg e j).hom ≫ biprod.snd ≫ biprod.snd =
      block F (family deg (e ∘ .inl) i) (family deg (e ∘ .inr ∘ .inr) j) := by
  rw [reassoc_of% (inl_split_inv (R := R) (deg := deg) e i), split_hom_snd_snd,
    block_comp_id fun _ h => h.1, id_comp_block fun _ h => h.1]

theorem rest_target : biprod.inr ≫ biprod.inr ≫ (split R deg e i).inv ≫
    block F {x | deg x = i} {x | deg x = j} ≫ (split R deg e j).hom ≫ biprod.snd ≫ biprod.fst =
      block F (family deg (e ∘ .inr ∘ .inr) i) (family deg (e ∘ .inr ∘ .inl) j) := by
  rw [reassoc_of% (inr_inr_split_inv (R := R) (deg := deg) e i), split_hom_snd_fst,
    block_comp_id fun _ h => h.1, id_comp_block fun _ h => h.1]

theorem rest_rest : biprod.inr ≫ biprod.inr ≫ (split R deg e i).inv ≫
    block F {x | deg x = i} {x | deg x = j} ≫ (split R deg e j).hom ≫ biprod.snd ≫ biprod.snd =
      block F (family deg (e ∘ .inr ∘ .inr) i) (family deg (e ∘ .inr ∘ .inr) j) := by
  rw [reassoc_of% (inr_inr_split_inv (R := R) (deg := deg) e i), split_hom_snd_snd,
    block_comp_id fun _ h => h.1, id_comp_block fun _ h => h.1]

end Components

section Pairs

variable (hdeg : ∀ x y, A x y ≠ 0 → c.Rel (deg x) (deg y))
  (hpair : ∀ k, A (e (.inl k)) (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k))) = 1)
  (hoff : ∀ k k', k ≠ k' → A (e (.inl k)) (e (.inr (.inl k'))) = 0)

include hdeg hpair in
omit [Fintype K] in
/-- The differential leads from the start of a matched pair to its end. -/
theorem rel_pair [Nontrivial R] (k : K) : c.Rel (deg (e (.inl k))) (deg (e (.inr (.inl k)))) :=
  hdeg _ _ fun h => by simpa [h] using hpair k

include hdeg hpair hoff

theorem block_comp_back {i j : ι} (h : c.Rel i j) :
    block (linearCombination R A) (family deg (e ∘ .inl) i) (family deg (e ∘ .inr ∘ .inl) j) ≫
      block (back A e) _ (family deg (e ∘ .inl) i) = 𝟙 _ := by
  refine hom_ext_single ?_
  rintro _ ⟨hi, k, rfl⟩
  have hi' : e (.inl k) ∈ family deg (e ∘ .inl) i := ⟨hi, k, rfl⟩
  refine Subtype.ext (Finsupp.ext fun y => ?_)
  nontriviality R
  have hk : e (.inr (.inl k)) ∈ family deg (e ∘ .inr ∘ .inl) j :=
    ⟨(c.next_eq' (rel_pair e hdeg hpair k)).symm.trans (c.next_eq' (hi ▸ h)), k, rfl⟩
  change (back A e ((linearCombination R A (single (e (.inl k)) 1)).filter
    (· ∈ family deg (e ∘ .inr ∘ .inl) j))).filter (· ∈ family deg (e ∘ .inl) i) y =
      single (e (.inl k)) 1 y
  have h1 : back A e ((linearCombination R A (single (e (.inl k)) 1)).filter
      (· ∈ family deg (e ∘ .inr ∘ .inl) j)) = single (e (.inl k)) 1 := by
    rw [linearCombination_single, one_smul, back_apply, Finset.sum_eq_single k]
    · rw [filter_apply_pos (· ∈ family deg (e ∘ .inr ∘ .inl) j) _ hk, hpair]
    · intro k' _ hk'
      rw [filter_apply, hoff k k' hk'.symm, ite_self, zero_mul, single_zero]
    · simp
  rw [h1, filter_single_of_pos (· ∈ family deg (e ∘ .inl) i) hi']

theorem back_comp_block {i j : ι} (h : c.Rel i j) :
    block (back A e) (family deg (e ∘ .inr ∘ .inl) j) (family deg (e ∘ .inl) i) ≫
      block (linearCombination R A) _ (family deg (e ∘ .inr ∘ .inl) j) = 𝟙 _ := by
  refine hom_ext_single ?_
  rintro _ ⟨rfl, k, rfl⟩
  refine Subtype.ext (Finsupp.ext fun y => ?_)
  nontriviality R
  have hk : e (.inl k) ∈ family deg (e ∘ .inl) i :=
    ⟨(c.prev_eq' (rel_pair e hdeg hpair k)).symm.trans (c.prev_eq' h), k, rfl⟩
  change (linearCombination R A ((back A e (single (e (.inr (.inl k))) 1)).filter
    (· ∈ family deg (e ∘ .inl) i))).filter (· ∈ family deg (e ∘ .inr ∘ .inl) _) y =
      single (e (.inr (.inl k))) 1 y
  have h1 : back A e (single (e (.inr (.inl k))) 1) =
      single (e (.inl k)) (A (e (.inl k)) (e (.inr (.inl k)))) := by
    rw [back_apply, Finset.sum_eq_single k]
    · rw [single_eq_same, one_mul]
    · intro k' _ hk'
      rw [single_eq_of_ne (by simpa using hk'), zero_mul, single_zero]
    · simp
  rw [h1, filter_single_of_pos (· ∈ family deg (e ∘ .inl) i) hk, linearCombination_single,
    filter_apply]
  split_ifs with hy
  · obtain ⟨-, k', rfl⟩ := hy
    by_cases hkk : k = k'
    · subst hkk
      exact (hpair k).trans single_eq_same.symm
    · rw [smul_apply, smul_eq_mul, Function.comp_apply, Function.comp_apply, hoff k k' hkk,
        mul_zero, single_eq_of_ne (by simpa using Ne.symm hkk)]
  · rw [single_eq_of_ne]
    rintro rfl
    exact hy ⟨rfl, k, rfl⟩

end Pairs

theorem isZero_of_forall_notMem (h : Nontrivial R → ∀ x, x ∉ S) :
    IsZero (ModuleCat.of R (supported R R S)) := by
  have : Subsingleton (supported R R S) := ⟨fun z z' => Subtype.ext (Finsupp.ext fun y => by
    nontriviality R
    rw [(mem_supported' _ _).1 z.2 y (h inferInstance y),
      (mem_supported' _ _).1 z'.2 y (h inferInstance y)])⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The Gaussian elimination that cancels the matched pairs. -/
def elimination (hdeg : ∀ x y, A x y ≠ 0 → c.Rel (deg x) (deg y))
    (hA : ∀ x, linearCombination R A (A x) = 0)
    (hpair : ∀ k, A (e (.inl k)) (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k))) = 1)
    (hoff : ∀ k k', k ≠ k' → A (e (.inl k)) (e (.inr (.inl k'))) = 0) :
    GaussianElimination (matrixComplex A deg hdeg hA) where
  source i := ModuleCat.of R (supported R R (family deg (e ∘ .inl) i))
  target i := ModuleCat.of R (supported R R (family deg (e ∘ .inr ∘ .inl) i))
  rest i := ModuleCat.of R (supported R R (family deg (e ∘ .inr ∘ .inr) i))
  split := split R deg e
  isIso i j h := by
    have : IsIso (block (linearCombination R A) (family deg (e ∘ .inl) i)
        (family deg (e ∘ .inr ∘ .inl) j)) :=
      ⟨_, block_comp_back e hdeg hpair hoff h, back_comp_block e hdeg hpair hoff h⟩
    rwa [← source_target] at this
  isZero_source i h := isZero_of_forall_notMem fun _ => by
    rintro _ ⟨rfl, k, rfl⟩
    exact h _ (rel_pair e hdeg hpair k)
  isZero_target j h := isZero_of_forall_notMem fun _ => by
    rintro _ ⟨rfl, k, rfl⟩
    exact h _ (rel_pair e hdeg hpair k)

section Zigzag

variable (hdeg : ∀ x y, A x y ≠ 0 → c.Rel (deg x) (deg y))
  (hA : ∀ x, linearCombination R A (A x) = 0)
  (hpair : ∀ k, A (e (.inl k)) (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k))) = 1)
  (hoff : ∀ k k', k ≠ k' → A (e (.inl k)) (e (.inr (.inl k'))) = 0)

theorem zigzag_eq {i j : ι} (h : c.Rel i j) : (elimination e hdeg hA hpair hoff).zigzag i j =
    block (linearCombination R A) (family deg (e ∘ .inr ∘ .inr) i)
      (family deg (e ∘ .inr ∘ .inl) j) ≫
        block (back A e) _ (family deg (e ∘ .inl) i) ≫
          block (linearCombination R A) _ (family deg (e ∘ .inr ∘ .inr) j) := by
  let S := elimination e hdeg hA hpair hoff
  have hphi : S.phi i j = block (linearCombination R A) _ _ := source_target _ e i j
  have hinv : S.phiInv i j = block (back A e) _ _ := by
    have : IsIso (S.phi i j) := S.isIso i j h
    rw [GaussianElimination.phiInv, dif_pos this]
    exact IsIso.inv_eq_of_hom_inv_id ((congrArg (· ≫ _) hphi).trans
      (block_comp_back e hdeg hpair hoff h))
  exact congrArg₂ (· ≫ ·) (rest_target _ e i j) (congrArg₂ (· ≫ ·) hinv (source_rest _ e i j))

variable (R deg) in
omit [Fintype K] in
/-- The generator `r` of the free module on the remaining generators of its degree. -/
def generator (r : W) :
    supported R R (family deg (e ∘ .inr ∘ .inr) (deg (e (.inr (.inr r))))) :=
  ⟨single (e (.inr (.inr r))) 1, single_mem_supported R 1 ⟨rfl, r, rfl⟩⟩

variable (R deg) in
omit [Fintype K] in
/-- The coefficient of the generator `r` in the free module on the remaining generators of its
degree. -/
def coefficient (r : W) :
    supported R R (family deg (e ∘ .inr ∘ .inr) (deg (e (.inr (.inr r))))) →ₗ[R] R :=
  (lapply (e (.inr (.inr r)))).comp (Submodule.subtype _)

/-- The coefficients of the zigzag term. -/
theorem coefficient_zigzag (r r' : W) : coefficient R deg e r'
    (((elimination e hdeg hA hpair hoff).zigzag _ _).hom (generator R deg e r)) =
      ∑ k, A (e (.inr (.inr r))) (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k))) *
        A (e (.inl k)) (e (.inr (.inr r'))) := by
  set w := e (.inr (.inr r)) with hw
  set w' := e (.inr (.inr r')) with hw'
  have hdeg' : ∀ {x y}, ¬ c.Rel (deg x) (deg y) → A x y = 0 := fun h =>
    by_contra fun h' => h (hdeg _ _ h')
  by_cases h : c.Rel (deg w) (deg w')
  · have h1 : back A e ((linearCombination R A (single w 1)).filter
        (· ∈ family deg (e ∘ .inr ∘ .inl) (deg w'))) = ∑ k, single (e (.inl k))
          (A w (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k)))) := by
      rw [back_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [linearCombination_single, one_smul, filter_apply]
      split_ifs with hk
      · rfl
      · rw [hdeg' fun h' => hk ⟨(c.next_eq' h').symm.trans (c.next_eq' h), k, rfl⟩]
    have h2 : (∑ k, single (e (.inl k))
        (A w (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k))))).filter
          (· ∈ family deg (e ∘ .inl) (deg w)) = ∑ k, single (e (.inl k))
            (A w (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k)))) := by
      refine (filter_eq_self_iff (· ∈ family deg (e ∘ .inl) (deg w)) _).2 fun x hx => ?_
      by_contra hxw
      refine hx ?_
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [single_apply]
      split_ifs with hk
      · by_cases h3 : c.Rel (deg w) (deg (e (.inr (.inl k))))
        · rw [hdeg' (x := e (.inl k)) fun h4 => hxw ⟨hk ▸ (c.prev_eq' h4).symm.trans
            (c.prev_eq' h3), k, hk⟩, mul_zero]
        · rw [hdeg' h3, zero_mul]
      · rfl
    rw [zigzag_eq e hdeg hA hpair hoff h]
    change (linearCombination R A ((back A e ((linearCombination R A (single w 1)).filter
      (· ∈ family deg (e ∘ .inr ∘ .inl) (deg w')))).filter
        (· ∈ family deg (e ∘ .inl) (deg w)))).filter
          (· ∈ family deg (e ∘ .inr ∘ .inr) (deg w')) w' = _
    rw [h1, h2, filter_apply, if_pos ⟨rfl, r', rfl⟩, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [linearCombination_single, smul_apply, smul_eq_mul]
  · have hlam : ((elimination e hdeg hA hpair hoff).lam (deg w) (deg w')).hom
        (generator R deg e r) = 0 := by
      have h1 : (elimination e hdeg hA hpair hoff).lam (deg w) (deg w') =
        block (linearCombination R A) _ _ := rest_target _ e _ _
      rw [h1]
      refine Subtype.ext (Finsupp.ext fun y => ?_)
      change (linearCombination R A (single w 1)).filter
        (· ∈ family deg (e ∘ .inr ∘ .inl) (deg w')) y = 0
      rw [linearCombination_single, one_smul, filter_apply]
      split_ifs with hy
      · exact hdeg' (hy.1 ▸ h)
      · rfl
    have h0 : ((elimination e hdeg hA hpair hoff).zigzag (deg w) (deg w')).hom
        (generator R deg e r) = 0 :=
      (congrArg ((elimination e hdeg hA hpair hoff).phiInv (deg w) (deg w') ≫
        (elimination e hdeg hA hpair hoff).mu (deg w) (deg w')).hom hlam).trans (map_zero _)
    refine (congrArg (coefficient R deg e r') h0).trans ((map_zero _).trans
      (Finset.sum_eq_zero fun k _ => ?_).symm)
    by_cases h3 : c.Rel (deg w) (deg (e (.inr (.inl k))))
    · by_cases h4 : c.Rel (deg (e (.inl k))) (deg (e (.inr (.inl k))))
      · rw [hdeg' (x := e (.inl k)) (y := w') fun h5 => h ?_, mul_zero]
        rwa [← (c.prev_eq' h3).symm.trans (c.prev_eq' h4)] at h5
      · rw [hdeg' h4, mul_zero, zero_mul]
    · rw [hdeg' h3, zero_mul, zero_mul]

/-- The coefficients of the reduced differential. -/
theorem coefficient_reducedDifferential (r r' : W) : coefficient R deg e r'
    (((elimination e hdeg hA hpair hoff).reducedDifferential _ _).hom (generator R deg e r)) =
      A (e (.inr (.inr r))) (e (.inr (.inr r'))) -
        ∑ k, A (e (.inr (.inr r))) (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k))) *
          A (e (.inl k)) (e (.inr (.inr r'))) := by
  have h1 : (elimination e hdeg hA hpair hoff).nu (deg (e (.inr (.inr r))))
      (deg (e (.inr (.inr r')))) = block (linearCombination R A) _ _ := rest_rest _ e _ _
  rw [← coefficient_zigzag e hdeg hA hpair hoff]
  refine (map_sub (coefficient R deg e r') _ _).trans (congrArg (· - _) ?_)
  refine (congrArg (fun f => coefficient R deg e r' (f.hom (generator R deg e r))) h1).trans ?_
  change (linearCombination R A (single (e (.inr (.inr r))) 1)).filter
    (· ∈ family deg (e ∘ .inr ∘ .inr) _) (e (.inr (.inr r'))) = _
  rw [linearCombination_single, one_smul, filter_apply, if_pos ⟨rfl, r', rfl⟩]

end Zigzag

end Elimination

section Khovanov

variable {κ : Type*} {Circ : (κ → Bool) → Type*} {K W : Type*} [Fintype K]
  {ι : Type w} {c : ComplexShape ι} {deg : ReidemeisterII.Gen Circ → ι}
  {A : ReidemeisterII.Gen Circ → ReidemeisterII.Gen Circ →₀ R}
  (e : K ⊕ K ⊕ W ≃ ReidemeisterII.Gen Circ) (hdeg : ∀ x y, A x y ≠ 0 → c.Rel (deg x) (deg y))
  (hA : ∀ x, linearCombination R A (A x) = 0)
  (hpair : ∀ k, A (e (.inl k)) (e (.inr (.inl k))) * A (e (.inl k)) (e (.inr (.inl k))) = 1)
  (hoff : ∀ k k', k ≠ k' → A (e (.inl k)) (e (.inr (.inl k'))) = 0)

/-- The numbers `KhovanovR3.zig` are the coefficients of
`Published.Homology.GaussianElimination.zigzag`, the composite that leads from one remaining
generator to another through a matched pair, for every matching by incidence numbers that are their
own inverses in which no pair starts at a generator joined to the end of another pair. -/
theorem zig_eq (r r' : W) :
    KhovanovR3.zig (fun x y => A x y) e (e (.inr (.inr r))) (e (.inr (.inr r'))) =
      coefficient R deg e r'
        (((elimination e hdeg hA hpair hoff).zigzag _ _).hom (generator R deg e r)) :=
  (coefficient_zigzag e hdeg hA hpair hoff r r').symm

/-- The matrix `KhovanovR3.redMatrix` is the matrix of
`Published.Homology.GaussianElimination.reducedDifferential`, the differential that is left on the
remaining generators when the matched pairs are cancelled, for every matching by incidence numbers
that are their own inverses in which no pair starts at a generator joined to the end of another
pair. -/
theorem redMatrix_eq (r r' : W) :
    KhovanovR3.redMatrix (fun x y => A x y) e (e (.inr (.inr r))) (e (.inr (.inr r'))) =
      coefficient R deg e r'
        (((elimination e hdeg hA hpair hoff).reducedDifferential _ _).hom (generator R deg e r)) :=
  (coefficient_reducedDifferential e hdeg hA hpair hoff r r').symm

end Khovanov

end Published.Links.MatrixElimination

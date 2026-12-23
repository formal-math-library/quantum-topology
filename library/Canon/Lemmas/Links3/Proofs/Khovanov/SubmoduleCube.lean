import Canon.Lemmas.Khovanov.Odd.CubeComplex
import Canon.Topology.Knot.Khovanov.SkewCube.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Cubes of submodules

The proofs for odd Khovanov homology use cubes `KhovanovOdd.ModCube` of submodules of one module,
with the vertices given by functions to `Bool`. They are the official skew cubes, for the category
of modules: a cube of submodules gives a skew cube, and up to isomorphism every skew cube of modules
arises in this way, when the set of coordinates is finite. The chains of the proofs are the official
complex.

## Main definitions and results

* `skewCube`, `exists_modCube`: the skew cube of a cube of submodules, and the converse.
* `chainsEquiv`, `chainsEquiv_π`: the chains are the objects of the official complex.
* `complexD_chainsEquiv`: the differentials agree.
-/

noncomputable section

open CategoryTheory Function Limits KhovanovOdd

namespace Published3.Links.SubmoduleCube

universe u v w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

section Cube

variable {ι : Type w} [DecidableEq ι]

/-- The vertex of a finite set of coordinates: these coordinates are `1` and the others `0`. -/
def vertex (L : Finset ι) (i : ι) : Bool :=
  decide (i ∈ L)

/-- One more coordinate is `1`. -/
theorem vertex_insert (L : Finset ι) (a : ι) :
    vertex (insert a L) = update (vertex L) a true := by
  funext i
  by_cases h : i = a
  · subst h
    simp [vertex]
  · simp [vertex, h]

/-- The coordinates outside the set are `0`. -/
theorem vertex_eq_false_iff {L : Finset ι} {a : ι} : vertex L a = false ↔ a ∉ L := by
  simp [vertex]

/-- A cube of submodules as a skew cube of modules: the objects are the submodules, and the
structure maps are the maps of the edges. -/
def skewCube (C : ModCube R M ι) : CategoryTheory.SkewCube ι (ModuleCat.{v} R) where
  obj L := ModuleCat.of R (C.obj (vertex L))
  map L a ha := ModuleCat.ofHom ((C.edge (vertex L) a).restrict fun x hx => by
    rw [vertex_insert]
    exact C.edge_mem _ _ (vertex_eq_false_iff.2 ha) x hx)
  anticomm L a b ha hb hab hba := by
    have key : ∀ {L' L'' : Finset ι} (h : L' = L'') (x : C.obj (vertex L')),
        ((eqToHom (congrArg (fun L => ModuleCat.of R (C.obj (vertex L))) h)).hom x).1 = x.1 := by
      rintro L' _ rfl x
      rfl
    ext x
    have h := C.anticomm (vertex L) a b (by rintro rfl; simp at hab) (vertex_eq_false_iff.2 ha)
      (vertex_eq_false_iff.2 hb) x.1 x.2
    rw [← vertex_insert, ← vertex_insert] at h
    refine Eq.trans ?_ h
    refine congrArg₂ (· + ·) rfl ?_
    exact key (Finset.insert_comm a b L) _

variable [Fintype ι]

/-- The set of the coordinates that are `1` at a vertex. -/
def ones (v : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => v i = true

/-- The two descriptions of a vertex correspond. -/
theorem ones_vertex (L : Finset ι) : ones (vertex L) = L := by
  ext i
  simp [ones, vertex]

/-- The two descriptions of a vertex correspond. -/
theorem vertex_ones (v : ι → Bool) : vertex (ones v) = v := by
  funext i
  simp [ones, vertex]

/-- One more coordinate is `1`. -/
theorem ones_update {v : ι → Bool} (a : ι) : ones (update v a true) = insert a (ones v) := by
  rw [← ones_vertex (insert a (ones v)), vertex_insert, vertex_ones]

/-- **Skew cubes of modules.** Every skew cube of modules with a finite set of coordinates is, up to
an isomorphism, the skew cube of a cube of submodules of one module. -/
theorem exists_modCube (V : CategoryTheory.SkewCube ι (ModuleCat.{v} R)) :
    ∃ (M : Type (max w v)) (_ : AddCommGroup M) (_ : Module R M) (C : ModCube R M ι)
      (e : ∀ L : Finset ι, V.obj L ≃ₗ[R] C.obj (vertex L)),
      ∀ (L : Finset ι) (a : ι) (ha : a ∉ L) (x : V.obj L),
        (e (insert a L) ((V.map L a ha).hom x)).1 = C.edge (vertex L) a (e L x) := by
  let d (c : ι) : (∀ L, V.obj L) →ₗ[R] ∀ L, V.obj L := ∑ L : {L : Finset ι // c ∉ L},
    (LinearMap.single R (fun L => V.obj L) (insert c L.1)) ∘ₗ (V.map L.1 c L.2).hom ∘ₗ
      LinearMap.proj L.1
  have hd {c : ι} {L : Finset ι} (hc : c ∉ L) (y : V.obj L) :
      d c (Pi.single L y) = Pi.single (insert c L) ((V.map L c hc).hom y) := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨L, hc⟩]
    · simp
    · rintro ⟨L', hL'⟩ _ hne
      have : L' ≠ L := fun h => hne (Subtype.ext h)
      simp [this]
    · simp
  have hcast {L' L'' : Finset ι} (h : L' = L'') (y : V.obj L') :
      (Pi.single L'' ((eqToHom (congrArg V.obj h)).hom y) : ∀ L, V.obj L) = Pi.single L' y := by
    subst h
    rfl
  let C : ModCube R (∀ L, V.obj L) ι :=
    { obj v := LinearMap.range (LinearMap.single R (fun L => V.obj L) (ones v))
      edge _ c := d c
      edge_mem v c hv x hx := by
        obtain ⟨y, rfl⟩ := hx
        have hc : c ∉ ones v := by simp [ones, hv]
        rw [ones_update]
        exact ⟨_, (hd hc y).symm⟩
      anticomm v a b hab ha hb x hx := by
        obtain ⟨y, rfl⟩ := hx
        have ha' : a ∉ ones v := by simp [ones, ha]
        have hb' : b ∉ ones v := by simp [ones, hb]
        have hba : b ∉ insert a (ones v) := by simp [hb', hab.symm]
        have hab' : a ∉ insert b (ones v) := by simp [ha', hab]
        have h := congrArg (fun f => Pi.single (M := fun L => V.obj L) _ (f.hom y))
          (V.anticomm (ones v) a b ha' hb' hba hab')
        change d b (d a (Pi.single _ y)) + d a (d b (Pi.single _ y)) = 0
        rw [hd ha', hd hb', hd hba, hd hab', ← hcast (Finset.insert_comm a b (ones v)),
          ← Pi.single_add]
        exact h.trans (Pi.single_zero _) }
  have he (L : Finset ι) : LinearMap.range (LinearMap.single R (fun L => V.obj L) L) =
      C.obj (vertex L) := by
    change _ = LinearMap.range (LinearMap.single R (fun L => V.obj L) (ones (vertex L)))
    rw [ones_vertex]
  have hi (L : Finset ι) : Injective (LinearMap.single R (fun L => V.obj L) L) :=
    Pi.single_injective (M := fun L => V.obj L) L
  exact ⟨_, _, _, C, fun L => (LinearEquiv.ofInjective _ (hi L)).trans
    (LinearEquiv.ofEq _ _ (he L)), fun L a ha x => (hd ha x).symm⟩

end Cube

section Complex

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The weight of the vertex of a set is the number of elements of the set. -/
theorem weight_vertex (L : Finset ι) : ModCube.weight (vertex L) = L.card := by
  simp [ModCube.weight, vertex]

variable {N : (ι → Bool) → Submodule R M} (V : CategoryTheory.SkewCube ι (ModuleCat.{v} R))
  (e : ∀ L : Finset ι, V.obj L ≃ₗ[R] N (vertex L)) (i : ℤ)

/-- The chains of degree `i` with values in a family of submodules are the direct sum of the
submodules at the vertices with `i` ones. -/
def chainsEquivPi :
    ModCube.chainsOf N i ≃ₗ[R] ∀ L : {L : Finset ι // (L.card : ℤ) = i}, V.obj L.1 :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun L => (e L.1).symm.toLinearMap ∘ₗ
      ((LinearMap.proj (vertex L.1)).comp (ModCube.chainsOf N i).subtype).codRestrict
        (N (vertex L.1)) fun x => ((ModCube.mem_chainsOf.1 x.2) _).1) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      refine Subtype.ext (funext fun v => ?_)
      by_cases h : ModCube.weight v = i
      · have hv := congrFun hx ⟨ones v, by rw [← weight_vertex, vertex_ones, h]⟩
        have := congrArg Subtype.val (((e _).symm.map_eq_zero_iff).1 hv)
        change x.1 (vertex (ones v)) = 0 at this
        rwa [vertex_ones] at this
      · exact ((ModCube.mem_chainsOf.1 x.2) v).2 h
    · intro f
      have hw {v : ι → Bool} (h : ModCube.weight v = i) : ((ones v).card : ℤ) = i := by
        rw [← weight_vertex, vertex_ones, h]
      have hN (v : ι → Bool) : N (vertex (ones v)) ≤ N v := (congrArg N (vertex_ones v)).le
      let x (v : ι → Bool) : M := if h : ModCube.weight v = i then e _ (f ⟨ones v, hw h⟩) else 0
      have hx : x ∈ ModCube.chainsOf N i := ModCube.mem_chainsOf.2 fun v => by
        by_cases h : ModCube.weight v = i
        · exact ⟨by simpa only [x, dif_pos h] using hN v (e _ _).2, fun h' => absurd h h'⟩
        · simp [x, dif_neg h]
      refine ⟨⟨x, hx⟩, funext fun L => ((e L.1).symm_apply_eq).2 (Subtype.ext ?_)⟩
      have hL : ModCube.weight (vertex L.1) = i := by rw [weight_vertex, L.2]
      have key (L' : {L : Finset ι // (L.card : ℤ) = i}) (h : L' = L) :
          (e L'.1 (f L')).1 = (e L.1 (f L)).1 := by rw [h]
      exact (dif_pos hL).trans (key _ (Subtype.ext (ones_vertex L.1)))

/-- **Chains.** For every skew cube whose objects are the submodules of a family, the chains of
degree `i` with values in the family are the object of degree `i` of its complex. -/
def chainsEquiv : ModCube.chainsOf N i ≃ₗ[R] V.complexX i :=
  (chainsEquivPi V e i).trans (ModuleCat.biproductIsoPi _).toLinearEquiv.symm

/-- The component of a chain at a vertex is its component in the summand of that vertex. -/
theorem chainsEquiv_π (x : ModCube.chainsOf N i) (L : {L : Finset ι // (L.card : ℤ) = i}) :
    (e L.1 ((biproduct.π (fun L : {L : Finset ι // (L.card : ℤ) = i} => V.obj L.1) L).hom
      (chainsEquiv V e i x)) : M) = x.1 (vertex L.1) := by
  have h := ModuleCat.biproductIsoPi_inv_comp_π_apply
    (fun L : {L : Finset ι // (L.card : ℤ) = i} => V.obj L.1) L (chainsEquivPi V e i x)
  refine (congrArg (fun y => (e L.1 y).1) h).trans ?_
  exact congrArg Subtype.val ((e L.1).apply_symm_apply _)

omit [Fintype ι] in
/-- A component of the differential of the complex, on the elements of a submodule. -/
theorem edge_apply (C : ModCube R M ι) (a : ι) (L L' : Finset ι) (y : C.obj (vertex L)) :
    (((skewCube C).edge a L L').hom y).1 =
      if a ∉ L ∧ insert a L = L' then C.edge (vertex L) a y.1 else 0 := by
  unfold CategoryTheory.SkewCube.edge
  by_cases h : a ∉ L ∧ insert a L = L'
  · rw [dif_pos h, if_pos h]
    obtain ⟨ha, rfl⟩ := h
    rfl
  · rw [dif_neg h, if_neg h]
    rfl

/-- **The complex of a cube.** Under the isomorphisms of the chains the differential of a cube of
submodules is that of its skew cube. -/
theorem complexD_chainsEquiv (C : ModCube R M ι) (x : C.chains i) :
    ((skewCube C).complexD i).hom (chainsEquiv (skewCube C) (fun _ => .refl R _) i x) =
      chainsEquiv (skewCube C) (fun _ => .refl R _) (i + 1)
        ⟨C.diff x, C.isStable_obj.diff_mem x.2⟩ := by
  rw [← LinearEquiv.symm_apply_eq]
  set V := skewCube C
  set E := chainsEquiv V (fun _ => .refl R _)
  set z := (E (i + 1)).symm ((V.complexD i).hom (E i x))
  refine Subtype.ext (funext fun v => ?_)
  have hdx := C.isStable_obj.diff_mem x.2
  by_cases hv : ModCube.weight v = i + 1
  swap
  · exact (((ModCube.mem_chainsOf.1 z.2) v).2 hv).trans
      (((ModCube.mem_chainsOf.1 hdx) v).2 hv).symm
  let L' : {L : Finset ι // (L.card : ℤ) = i + 1} :=
    ⟨ones v, by rw [← weight_vertex, vertex_ones, hv]⟩
  have h1 : V.complexD i ≫ biproduct.π _ L' =
      ∑ L, biproduct.π _ L ≫ ∑ a, V.edge a L.1 L'.1 := by
    rw [CategoryTheory.SkewCube.complexD, biproduct.matrix_π, biproduct.desc_eq]
  have h2 := chainsEquiv_π V (fun _ => .refl R _) (i + 1) z L'
  have h3 : E (i + 1) z = (V.complexD i).hom (E i x) := (E (i + 1)).apply_symm_apply _
  have h4 (L : {L : Finset ι // (L.card : ℤ) = i}) :
      ((biproduct.π (fun L : {L : Finset ι // (L.card : ℤ) = i} => V.obj L.1) L ≫
        ∑ a, V.edge a L.1 L'.1).hom (E i x)).1 =
        ∑ a, if a ∉ L.1 ∧ insert a L.1 = L'.1 then
          C.edge (vertex L.1) a (x.1 (vertex L.1)) else 0 := by
    rw [← chainsEquiv_π V (fun _ => .refl R _) i x L, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_sum, LinearMap.sum_apply]
    refine (map_sum (C.obj (vertex L'.1)).subtype _ _).trans ?_
    exact Finset.sum_congr rfl fun a _ => edge_apply C a L.1 L'.1 _
  have h5 : z.1 v = ∑ L : {L : Finset ι // (L.card : ℤ) = i}, ∑ a,
      if a ∉ L.1 ∧ insert a L.1 = L'.1 then C.edge (vertex L.1) a (x.1 (vertex L.1)) else 0 := by
    refine (congrArg z.1 (vertex_ones v).symm).trans (h2.symm.trans ?_)
    refine (congrArg (fun y => ((biproduct.π (fun L : {L : Finset ι // (L.card : ℤ) = i + 1} =>
      V.obj L.1) L').hom y).1) h3).trans ?_
    refine (congrArg (fun f => (f.hom (E i x)).1) h1).trans ?_
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine (map_sum (C.obj (vertex L'.1)).subtype _ _).trans ?_
    exact Finset.sum_congr rfl fun L _ => h4 L
  rw [h5, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (C.diff_apply x.1 v).symm
  have hmem : a ∈ ones v ↔ v a = true := by simp [ones]
  by_cases ha : v a = true
  · have hcard : (((ones v).erase a).card : ℤ) = i := by
      have h := Finset.card_erase_add_one (hmem.2 ha)
      have h' : ((ones v).card : ℤ) = i + 1 := L'.2
      omega
    have hvert : vertex ((ones v).erase a) = update v a false := by
      funext b
      by_cases h : b = a
      · subst h
        simp [vertex]
      · simp [vertex, ones, h]
    rw [if_pos ha, Finset.sum_eq_single ⟨(ones v).erase a, hcard⟩, if_pos, hvert]
    · exact ⟨Finset.notMem_erase a _, Finset.insert_erase (hmem.2 ha)⟩
    · rintro L _ hne
      exact if_neg fun h => hne (Subtype.ext
        ((Finset.erase_insert h.1).symm.trans (congrArg (fun s => s.erase a) h.2)))
    · simp
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun L _ => if_neg fun h => ha (hmem.1 ?_)
    exact (show _ = ones v from h.2) ▸ Finset.mem_insert_self a L.1

end Complex

end Published3.Links.SubmoduleCube

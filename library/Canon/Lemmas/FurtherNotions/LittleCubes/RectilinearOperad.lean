/-
The simplicial operad of rectilinear embeddings of cubes.
-/
import Canon.AlgebraicTopology.Operad.Colored.Tensor
import Canon.AlgebraicTopology.Operad.RectilinearCubes
import Canon.Lemmas.InfinityCat.LittleCubesOperad

/-!
# The simplicial operad of rectilinear embeddings

The rectilinear embeddings of `□^k × I` in the open cube `□^k = (-1, 1)^k` form a space.  Its
singular simplicial sets, for varying finite sets `I`, are the operations of a simplicial coloured
operad with one colour.  The space of morphisms from `⟨m⟩` to `⟨n⟩` of the category of operators of
the little cubes is the disjoint union over the maps of pointed sets `α` of the products over `j` of
the spaces of rectilinear embeddings of `□^k × α⁻¹{j}` in `□^k`.

## Main definitions and results

* `FurtherNotions.LittleCubes.Rect k I`: the space of rectilinear embeddings of `□^k × I` in `□^k`.
* `FurtherNotions.LittleCubes.operad k`: the simplicial operad.
* `FurtherNotions.LittleCubes.homHomeomorph`: the spaces of morphisms of the category of operators.

See more: Lurie, *Higher algebra*, 5.1.0.1 to 5.1.0.3.
-/

open CategoryTheory Simplicial Opposite Topology InfinityCat
open ColoredOperad.Tensor (fiber)

noncomputable section

namespace FurtherNotions.LittleCubes

variable {k : ℕ}

/-- The rectilinear embeddings of `□^k × I` in the open cube `□^k`, given by the coefficients of
their restrictions to the cubes. -/
def Rect (k : ℕ) (I : Type) : Type :=
  {c : I → (Fin k → ℝ) × (Fin k → ℝ) // Operad.IsRectEmbedding c}

namespace Rect

/-- The space of rectilinear embeddings has the topology of the coefficients. -/
instance instTopologicalSpace (I : Type) : TopologicalSpace (Rect k I) :=
  instTopologicalSpaceSubtype

/-- The restriction of a rectilinear embedding to one cube. -/
def emb {I : Type} (c : Rect k I) (i : I) : RectEmb k :=
  ⟨c.1 i, c.2.1 i, fun _ hx => c.2.2.1 i hx⟩

/-- The restriction to one cube depends continuously on the rectilinear embedding. -/
theorem continuous_emb {I : Type} (i : I) : Continuous fun c : Rect k I => c.emb i :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

/-- A rectilinear embedding sends different cubes to disjoint images. -/
theorem disjoint_image {I : Type} (c : Rect k I) {i i' : I} (h : i ≠ i') :
    Disjoint (c.emb i).image (c.emb i').image :=
  c.2.2.2 h

/-- A rectilinear embedding of several cubes is determined by its restrictions to the cubes. -/
theorem ext {I : Type} {c c' : Rect k I} (h : ∀ i, c.emb i = c'.emb i) : c = c' :=
  Subtype.ext (funext fun i => congrArg Subtype.val (h i))

/-- Rectilinear embeddings of single cubes with disjoint images as one embedding. -/
def ofEmb {I : Type} (c : I → RectEmb k)
    (h : Pairwise fun i i' => Disjoint (c i).image (c i').image) : Rect k I :=
  ⟨fun i => (c i).1, fun i => (c i).2.1, fun i _ hx => (c i).2.2 _ hx, h⟩

/-- The renaming of the cubes along a bijection. -/
def relabel {I I' : Type} (e : I ≃ I') : C(Rect k I', Rect k I) where
  toFun c := ⟨fun i => c.1 (e i), c.2.comp_injective e.injective⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_apply (e i)).comp (continuous_subtype_val (p := Operad.IsRectEmbedding))) _

/-- The identity of one cube. -/
def id (k : ℕ) : Rect k PUnit :=
  ofEmb (fun _ => RectEmb.id k) fun i j h => (h (Subsingleton.elim i j)).elim

/-- The composite of a rectilinear embedding of the cubes indexed by `J` with rectilinear embeddings
in each of these cubes. -/
def comp {J : Type} {I : J → Type} : C((∀ j, Rect k (I j)) × Rect k J, Rect k (Σ j, I j)) where
  toFun p := ⟨fun q => Operad.rectilinearComp (p.2.1 q.1) ((p.1 q.1).1 q.2),
    p.2.2.sigma fun j => (p.1 j).2⟩
  continuous_toFun := by
    have h : Continuous fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) =>
        Operad.rectilinearComp p.1 p.2 := by
      unfold Operad.rectilinearComp
      fun_prop
    refine (continuous_pi fun q => h.comp (.prodMk ?_ ?_)).subtype_mk _
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_apply _).comp (continuous_subtype_val.comp
        ((continuous_apply _).comp continuous_fst))

/-- Composition with the identity in each of the cubes only renames the cubes. -/
theorem id_comp {J : Type} (c : Rect k J) :
    comp (fun _ => id k, c) = relabel (Equiv.sigmaPUnit J) c :=
  ext fun q => RectEmb.comp_id (c.emb q.1)

/-- Composition with the identity of the one outer cube only renames the cubes. -/
theorem comp_id {I : Type} (c : Rect k I) :
    comp (fun _ : PUnit => c, id k) =
      relabel ⟨Sigma.snd, fun i => ⟨⟨⟩, i⟩, fun _ => rfl, fun _ => rfl⟩ c :=
  ext fun q => RectEmb.id_comp (c.emb q.2)

/-- Composition of rectilinear embeddings is associative, up to the renaming of the cubes. -/
theorem comp_assoc {K : Type} {J : K → Type} {I : ∀ k, J k → Type} (d : ∀ a b, Rect k (I a b))
    (c : ∀ a, Rect k (J a)) (b : Rect k K) :
    comp (fun a => comp (d a, c a), b) =
      relabel (Equiv.sigmaAssoc I).symm (comp (fun q => d q.1 q.2, comp (c, b))) :=
  ext fun q => (RectEmb.comp_assoc (b.emb q.1) ((c q.1).emb q.2.1) ((d q.1 q.2.1).emb q.2.2)).symm

end Rect

/-- The simplicial operad of rectilinear embeddings: it has one colour, and the operations of the
finite set `I` are the singular simplices of the space of rectilinear embeddings of `□^k × I` in
`□^k`. -/
def operad (k : ℕ) : SimplicialColoredOperad.{0, 0} where
  Color := PUnit
  Mul I _ _ _ := TopCat.toSSet.obj (TopCat.of (Rect k I))
  level n :=
    { relabel e x := (TopCat.toSSetObjEquiv _ n).symm
        ((Rect.relabel e).comp (TopCat.toSSetObjEquiv _ n x))
      id _ := (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ (Rect.id k))
      comp φ ω := (TopCat.toSSetObjEquiv _ n).symm (Rect.comp.comp
        ⟨fun s => (fun j => TopCat.toSSetObjEquiv _ n (φ j) s, TopCat.toSSetObjEquiv _ n ω s),
          (continuous_pi fun j => (TopCat.toSSetObjEquiv _ n (φ j)).continuous).prodMk
            (TopCat.toSSetObjEquiv _ n ω).continuous⟩)
      relabel_refl _ := rfl
      relabel_trans e f φ := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, Equiv.apply_symm_apply]
        rfl)
      id_comp ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply,
          ContinuousMap.const_apply]
        exact Rect.id_comp _)
      comp_id φ := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply,
          ContinuousMap.const_apply]
        exact Rect.comp_id _)
      comp_assoc φ χ ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        exact Rect.comp_assoc _ _ _)
      comp_relabel_outer e φ ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        rfl)
      comp_relabel_inner e φ ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        rfl) }
  map_relabel _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-! ### The category of operators -/

variable {m n : ℕ}

/-- The space `∐_α ∏_j Rect(□^k × α⁻¹{j}, □^k)` over the maps of pointed sets `α` from `⟨m⟩` to
`⟨n⟩`. -/
abbrev Maps (k m n : ℕ) : Type :=
  Σ α : FinPointed.of m ⟶ FinPointed.of n, ∀ j : Fin n, Rect k (fiber α j)

/-- What the morphism of a map of pointed sets `α` and rectilinear embeddings of its fibres does
with the cube `i`. -/
def slot (p : Maps k m n) (i : Fin m) : CubeFam.Slot k n :=
  match h : p.1.hom.toFun (some i) with
  | none => Sum.inl PUnit.unit
  | some j => Sum.inr ⟨j, (p.2 j).emb ⟨i, h⟩⟩

/-- A cube that the map of pointed sets sends to the base point is dropped. -/
theorem slot_eq_inl {p : Maps k m n} {i : Fin m} (h : p.1.hom.toFun (some i) = none) :
    slot p i = Sum.inl PUnit.unit := by
  unfold slot
  split
  · rfl
  · rename_i j h'
    exact absurd (h'.symm.trans h) (Option.some_ne_none j)

/-- A cube with the image `j` under the map of pointed sets goes to the cube `j` by its restriction
of the rectilinear embedding of the fibre over `j`. -/
theorem slot_eq_inr {p : Maps k m n} {i : Fin m} {j : Fin n}
    (h : p.1.hom.toFun (some i) = some j) :
    slot p i = Sum.inr ⟨j, (p.2 j).emb ⟨i, h⟩⟩ := by
  unfold slot
  split
  · rename_i h'
    exact absurd (h.symm.trans h') (Option.some_ne_none j)
  · rename_i j' h'
    obtain rfl : j' = j := Option.some_injective _ (h'.symm.trans h)
    rfl

/-- If a cube goes to the cube `j` by `c`, then `j` is its image under the map of pointed sets and
`c` its restriction of the rectilinear embedding of the fibre over `j`. -/
theorem eq_of_slot_eq_inr {p : Maps k m n} {i : Fin m} {j : Fin n} {c : RectEmb k}
    (h : slot p i = Sum.inr ⟨j, c⟩) :
    ∃ h : p.1.hom.toFun (some i) = some j, (p.2 j).emb ⟨i, h⟩ = c := by
  rcases Option.eq_none_or_eq_some (p.1.hom.toFun (some i)) with hα | ⟨j', hα⟩
  · exact (Sum.inl_ne_inr ((slot_eq_inl hα).symm.trans h)).elim
  · have h' := Sum.inr.inj ((slot_eq_inr hα).symm.trans h)
    obtain rfl : j' = j := congrArg Sigma.fst h'
    exact ⟨hα, eq_of_heq (Sigma.mk.inj h').2⟩

/-- The morphism of operators of a map of pointed sets `α` and rectilinear embeddings of its
fibres. -/
def toHom (p : Maps k m n) : CubeFam.Hom k m n :=
  ⟨slot p, fun i i' j c c' hii' h h' => by
    obtain ⟨h, rfl⟩ := eq_of_slot_eq_inr h
    obtain ⟨h', rfl⟩ := eq_of_slot_eq_inr h'
    exact (p.2 j).disjoint_image fun e => hii' (congrArg Subtype.val e)⟩

/-- The index map of the morphism of operators is the given map of pointed sets. -/
theorem index_toHom (p : Maps k m n) (i : Fin m) :
    (toHom p).index i = p.1.hom.toFun (some i) := by
  change (slot p i).index = _
  rcases hα : p.1.hom.toFun (some i) with _ | j
  · rw [slot_eq_inl hα]
    rfl
  · rw [slot_eq_inr hα]
    rfl

/-- The morphism of operators depends continuously on the rectilinear embeddings. -/
theorem continuous_toHom : Continuous (toHom : Maps k m n → CubeFam.Hom k m n) := by
  refine continuous_sigma fun α => Continuous.subtype_mk (continuous_pi fun i => ?_) _
  rcases hα : α.hom.toFun (some i) with _ | j
  · exact continuous_const.congr fun c => (slot_eq_inl (p := ⟨α, c⟩) hα).symm
  · have h : Continuous fun c : ∀ j : Fin n, Rect k (fiber α j) =>
        (Sum.inr ⟨j, (c j).emb ⟨i, hα⟩⟩ : CubeFam.Slot k n) :=
      continuous_inr.comp (continuous_sigmaMk.comp
        ((Rect.continuous_emb (⟨i, hα⟩ : fiber α j)).comp (continuous_apply j)))
    exact h.congr fun c => (slot_eq_inr (p := ⟨α, c⟩) hα).symm

/-- The coefficients of the rectilinear embedding of a cube, or `0` if the cube is sent to the base
point. -/
def coeff (s : CubeFam.Slot k n) : (Fin k → ℝ) × (Fin k → ℝ) :=
  Sum.elim (fun _ => 0) (fun p => p.2.1) s

/-- The coefficients are continuous functions of what a morphism does with a cube. -/
theorem continuous_coeff : Continuous (coeff : CubeFam.Slot k n → _) :=
  continuous_const.sumElim (continuous_sigma fun _ => continuous_subtype_val)

/-- A cube with the index `j` goes to the cube `j` by a rectilinear embedding. -/
theorem exists_slot_eq {f : CubeFam.Hom k m n} {i : Fin m} {j : Fin n} (h : f.index i = some j) :
    ∃ c : RectEmb k, f.1 i = Sum.inr ⟨j, c⟩ := by
  change (f.1 i).index = some j at h
  rcases hi : f.1 i with u | ⟨j', c⟩
  · rw [hi] at h
    exact (Option.some_ne_none j h.symm).elim
  · rw [hi] at h
    obtain rfl : j' = j := Option.some_injective _ h
    exact ⟨c, rfl⟩

/-- The coefficients of the cubes with the index `j` are those of one rectilinear embedding in the
cube `j`. -/
theorem isRectEmbedding_coeff (f : CubeFam.Hom k m n) (j : Fin n) :
    Operad.IsRectEmbedding fun i : {i : Fin m // f.index i = some j} => coeff (f.1 i.1) := by
  choose c hc using fun i : {i : Fin m // f.index i = some j} => exists_slot_eq i.2
  have h : (fun i : {i : Fin m // f.index i = some j} => coeff (f.1 i.1)) = fun i => (c i).1 :=
    funext fun i => congrArg coeff (hc i)
  rw [h]
  exact (Rect.ofEmb c fun i i' hi =>
    f.2 i.1 i'.1 j (c i) (c i') (fun e => hi (Subtype.ext e)) (hc i) (hc i')).2

/-- The map of pointed sets and the rectilinear embeddings of its fibres that a morphism of
operators consists of. -/
def ofHom (f : CubeFam.Hom k m n) : Maps k m n :=
  ⟨FinPointed.ofPartial f.index, fun j =>
    ⟨fun i => coeff (f.1 i.1), isRectEmbedding_coeff f j⟩⟩

/-- The map of pointed sets and the rectilinear embeddings of a morphism of operators give back the
morphism. -/
theorem toHom_ofHom (f : CubeFam.Hom k m n) : toHom (ofHom f) = f := by
  refine Subtype.ext (funext fun i => ?_)
  change slot (ofHom f) i = f.1 i
  rcases hi : f.1 i with u | ⟨j, c⟩
  · exact slot_eq_inl (congrArg CubeFam.Slot.index hi)
  · refine (slot_eq_inr (p := ofHom f) (congrArg CubeFam.Slot.index hi)).trans ?_
    exact congrArg (fun c : RectEmb k => (Sum.inr ⟨j, c⟩ : CubeFam.Slot k n))
      (Subtype.ext (congrArg coeff hi))

/-- A morphism of operators determines its map of pointed sets and its rectilinear embeddings. -/
theorem toHom_injective : Function.Injective (toHom : Maps k m n → CubeFam.Hom k m n) := by
  rintro ⟨α, c⟩ ⟨α', c'⟩ h
  obtain rfl : α = α' := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    rcases o with _ | i
    · exact α.hom.map_point.trans α'.hom.map_point.symm
    · rw [← index_toHom ⟨α, c⟩ i, h, index_toHom]
  refine congrArg (Sigma.mk α) (funext fun j => Rect.ext fun i => ?_)
  have h' := congrFun (congrArg Subtype.val h) i.1
  have h₁ := (slot_eq_inr (p := ⟨α, c⟩) i.2).symm.trans
    (h'.trans (slot_eq_inr (p := ⟨α, c'⟩) i.2))
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h₁)).2

/-- The passage from maps of pointed sets with rectilinear embeddings of their fibres to morphisms
of operators is an open map. -/
theorem isOpenMap_toHom : IsOpenMap (toHom : Maps k m n → CubeFam.Hom k m n) := by
  refine isOpenMap_sigma.2 fun α => ?_
  have hc : Continuous fun c : ∀ j : Fin n, Rect k (fiber α j) => toHom ⟨α, c⟩ :=
    continuous_toHom.comp continuous_sigmaMk
  have hg : Continuous fun (f : CubeFam.Hom k m n) (j : Fin n) (i : fiber α j) => coeff (f.1 i.1) :=
    continuous_pi fun j => continuous_pi fun i =>
      continuous_coeff.comp ((continuous_apply i.1).comp continuous_subtype_val)
  have h : (fun (f : CubeFam.Hom k m n) (j : Fin n) (i : fiber α j) => coeff (f.1 i.1)) ∘
      (fun c : ∀ j : Fin n, Rect k (fiber α j) => toHom ⟨α, c⟩) = fun c j => (c j).1 :=
    funext fun c => funext fun j => funext fun i => congrArg coeff (slot_eq_inr (p := ⟨α, c⟩) i.2)
  have hi : IsInducing fun c : ∀ j : Fin n, Rect k (fiber α j) => toHom ⟨α, c⟩ :=
    IsInducing.of_comp hc hg (h ▸ IsInducing.piMap fun _ => IsInducing.subtypeVal)
  refine hi.isOpenMap ?_
  have hr : Set.range (fun c : ∀ j : Fin n, Rect k (fiber α j) => toHom ⟨α, c⟩) =
      (fun f : CubeFam.Hom k m n => f.index) ⁻¹' {fun i => α.hom.toFun (some i)} := by
    ext f
    constructor
    · rintro ⟨c, rfl⟩
      exact funext fun i => index_toHom ⟨α, c⟩ i
    · intro hf
      have hf' : (ofHom f).1 = α := by
        refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
        rcases o with _ | i
        · exact α.hom.map_point.symm
        · exact congrFun hf i
      have key : ∀ p : Maps k m n, p.1 = α → toHom p = f →
          ∃ c : ∀ j : Fin n, Rect k (fiber α j), toHom ⟨α, c⟩ = f := by
        rintro ⟨_, c⟩ rfl h
        exact ⟨c, h⟩
      exact key _ hf' (toHom_ofHom f)
  rw [hr]
  exact (CubeFam.isLocallyConstant_hom_index (k := k) m n).isOpen_fiber _

/-- The space of morphisms from `⟨m⟩` to `⟨n⟩` of the category of operators of the little `k`-cubes
is `∐_α ∏_j Rect(□^k × α⁻¹{j}, □^k)`. -/
def homHomeomorph (k m n : ℕ) : Maps k m n ≃ₜ CubeFam.Hom k m n :=
  (Equiv.ofBijective toHom
    ⟨toHom_injective, fun f => ⟨_, toHom_ofHom f⟩⟩).toHomeomorphOfContinuousOpen
      continuous_toHom isOpenMap_toHom

end FurtherNotions.LittleCubes

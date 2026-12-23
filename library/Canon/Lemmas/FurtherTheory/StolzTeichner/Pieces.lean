import Canon.Lemmas.FurtherTheory.StolzTeichner.Embedding
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalCoords

/-!
# Submanifolds of supermanifolds, from pieces

A subset of a supermanifold that is covered by embedded supermanifolds, which vanish under the same
functions where they meet, is a supermanifold.

## Main definitions

* `FurtherTheory.CSManifold.Pieces M C`: pieces that cover the subset `C` of `M`.
* `FurtherTheory.CSManifold.Pieces.glued`: the supermanifold `C`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {M N T : CSManifold.{u}}

/-- Embedded supermanifolds of dimension `p|q` that cover the subset `C` of the supermanifold `M`:
each is open in `C`, and where two of them meet, the same functions vanish on both. -/
structure Pieces (M : CSManifold.{u}) (C : Set M.space) (p q : ℕ) where
  /-- The index set. -/
  index : Type u
  /-- The pieces. -/
  piece : index → CSManifold.{u}
  /-- Their embeddings. -/
  map : ∀ i, Hom (piece i) M
  /-- The open sets. -/
  opens : index → Opens M.space
  isEmbedding : ∀ i, (map i).IsEmbedding
  range_map : ∀ i, range (map i) = C ∩ opens i
  exists_mem : ∀ x ∈ C, ∃ i, x ∈ opens i
  pullback_eq_zero : ∀ i j (W : Opens M.space), W ≤ opens i → ∀ a : M.functions W,
    (map i).pullback W a = 0 → (map j).pullback W a = 0
  exists_trivialization : ∀ i x, ∃ t : (piece i).Trivialization p q, x ∈ t.domain

namespace Pieces

variable {C : Set M.space} {p q : ℕ} (P : Pieces M C p q)

/-- The map of a piece to the subset. -/
def toSet (i : P.index) : C((P.piece i).space, C) :=
  ⟨fun x => ⟨P.map i x, ((P.range_map i).subset (mem_range_self x)).1⟩,
    (P.map i).toContinuousMap.continuous.subtype_mk _⟩

/-- The families `b` of functions on the pieces that are near `x` the pullbacks of a function on
`M`. -/
def IsLocal {U : Opens C} (b : ∀ i, (P.piece i).functions (Opens.comap (P.toSet i) U)) (x : C) :
    Prop :=
  ∃ (W : Opens M.space) (h : ∀ i, Opens.comap (P.map i).toContinuousMap W ≤
    Opens.comap (P.toSet i) U) (a : M.functions W), x.1 ∈ W ∧
      ∀ i, (P.map i).pullback W a = (P.piece i).restrict (h i) (b i)

variable {P}

theorem IsLocal.map₂ {U : Opens C} {b c : ∀ i, (P.piece i).functions (Opens.comap (P.toSet i) U)}
    {x : C} (hb : P.IsLocal b x) (hc : P.IsLocal c x) : ∃ (W : Opens M.space)
      (h : ∀ i, Opens.comap (P.map i).toContinuousMap W ≤ Opens.comap (P.toSet i) U)
      (a a' : M.functions W), x.1 ∈ W ∧
        (∀ i, (P.map i).pullback W a = (P.piece i).restrict (h i) (b i)) ∧
          ∀ i, (P.map i).pullback W a' = (P.piece i).restrict (h i) (c i) := by
  obtain ⟨W, h, a, hx, ha⟩ := hb
  obtain ⟨W', h', a', hx', ha'⟩ := hc
  refine ⟨W ⊓ W', fun i y hy => h i hy.1, M.restrict inf_le_left a, M.restrict inf_le_right a',
    ⟨hx, hx'⟩, fun i => ?_, fun i => ?_⟩
  · rw [(P.map i).pullback_restrict, ha, (P.piece i).restrict_restrict]
  · rw [(P.map i).pullback_restrict, ha', (P.piece i).restrict_restrict]

variable (P)

/-- The functions on an open set of the subset: families of functions on the pieces that are, near
each point, the pullbacks of a function on `M`. -/
def functions (U : Opens C) :
    Subalgebra ℂ (∀ i, (P.piece i).functions (Opens.comap (P.toSet i) U)) where
  carrier := {b | ∀ x ∈ U, P.IsLocal b x}
  mul_mem' hb hc x hx := by
    obtain ⟨W, h, a, a', hxW, ha, ha'⟩ := (hb x hx).map₂ (hc x hx)
    exact ⟨W, h, a * a', hxW, fun i => by rw [map_mul, ha, ha', ← map_mul, Pi.mul_apply]⟩
  add_mem' hb hc x hx := by
    obtain ⟨W, h, a, a', hxW, ha, ha'⟩ := (hb x hx).map₂ (hc x hx)
    exact ⟨W, h, a + a', hxW, fun i => by rw [map_add, ha, ha', ← map_add, Pi.add_apply]⟩
  algebraMap_mem' c x hx := by
    obtain ⟨W, hW, e⟩ := isOpen_induced_iff.1 U.2
    refine ⟨⟨W, hW⟩, fun i y hy => e.subset hy, algebraMap ℂ _ c, e.symm.subset hx, fun i => ?_⟩
    rw [Pi.algebraMap_apply]
    exact ((P.map i).pullback _).toAlgHom.commutes c |>.trans
      (((P.piece i).restrict _).toAlgHom.commutes c).symm

/-- The superalgebra of functions on an open set of the subset. -/
def algebra (U : Opens C) : ComplexSuperalgebra.{u} where
  carrier := P.functions U
  parity := AlgEquiv.ofBijective
    { toFun := fun b => ⟨fun i => ((P.piece i).functions _).parity (b.1 i), fun x hx => by
        obtain ⟨W, h, a, hxW, ha⟩ := b.2 x hx
        exact ⟨W, h, (M.functions W).parity a, hxW, fun i => by
          rw [((P.map i).pullback W).map_parity, ha, ← ((P.piece i).restrict (h i)).map_parity]⟩⟩
      map_one' := Subtype.ext (funext fun i => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun i => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun i => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun i => map_add _ _ _)
      commutes' := fun r => Subtype.ext (funext fun i =>
        ((P.piece i).functions _).parity_algebraMap (r : ℂ)) }
    (Function.Involutive.bijective fun b =>
      Subtype.ext (funext fun i => ((P.piece i).functions _).parity_parity _))
  parity_parity b := Subtype.ext (funext fun i => ((P.piece i).functions _).parity_parity _)
  even_comm a b h := Subtype.ext (funext fun i =>
    ((P.piece i).functions _).even_comm _ _ (congrFun (congrArg Subtype.val h) i))
  odd_comm a b h := Subtype.ext (funext fun i =>
    ((P.piece i).functions _).odd_comm _ _ (congrFun (congrArg Subtype.val h) i))
  coe_smul _ _ := rfl
  parity_smul c a := Subtype.ext (funext fun i => ((P.piece i).functions _).parity_smul c _)

/-- The restriction of functions. -/
def restrict {U V : Opens C} (h : U ≤ V) : ComplexSuperalgebra.Hom (P.algebra V) (P.algebra U) where
  toAlgHom :=
    { toFun := fun b => ⟨fun i => (P.piece i).restrict (fun _ hx => h hx) (b.1 i), fun x hx => by
        obtain ⟨W, hW, a, hxW, ha⟩ := b.2 x (h hx)
        obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 U.2
        exact ⟨W ⊓ ⟨O, hO⟩, fun i y hy => e.subset hy.2, M.restrict inf_le_left a,
          ⟨hxW, e.symm.subset hx⟩, fun i => by
            rw [(P.map i).pullback_restrict, ha, (P.piece i).restrict_restrict]
            exact ((P.piece i).restrict_restrict _ _ _).symm⟩⟩
      map_one' := Subtype.ext (funext fun i => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun i => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun i => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun i => map_add _ _ _)
      commutes' := fun c => Subtype.ext (funext fun i =>
        ((P.piece i).restrict _).toAlgHom.commutes c) }
  map_parity b := Subtype.ext (funext fun i => ((P.piece i).restrict _).map_parity _)

variable {P}

/-- Functions that agree on one piece agree on every piece. -/
theorem ext_apply {i : P.index} {U : Opens C} (hU : ∀ x ∈ U, x.1 ∈ P.opens i)
    {b c : P.algebra U} (hbc : b.1 i = c.1 i) : b = c := Subtype.ext <| funext fun j =>
  eq_of_locally_eq fun x hx => by
    obtain ⟨W, h, a, a', hxW, ha, ha'⟩ := (b.2 (P.toSet j x) hx).map₂ (c.2 (P.toSet j x) hx)
    have h₀ : (P.map i).pullback (W ⊓ P.opens i) (M.restrict inf_le_left (a - a')) = 0 := by
      rw [(P.map i).pullback_restrict, map_sub, ha, ha', hbc, sub_self, map_zero]
    refine ⟨Opens.comap (P.map j).toContinuousMap (W ⊓ P.opens i), fun y hy => h j hy.1,
      ⟨hxW, hU _ hx⟩, ?_⟩
    have h₁ := P.pullback_eq_zero i j _ inf_le_right _ h₀
    rwa [(P.map j).pullback_restrict, map_sub, ha, ha', map_sub, (P.piece j).restrict_restrict,
      (P.piece j).restrict_restrict, sub_eq_zero] at h₁

theorem existsUnique_glue {κ : Type u} (U : κ → Opens C) (s : ∀ k, P.algebra (U k))
    (hs : ∀ k l, P.restrict (inf_le_left : U k ⊓ U l ≤ U k) (s k) =
      P.restrict (inf_le_right : U k ⊓ U l ≤ U l) (s l)) :
    ∃! a : P.algebra (iSup U), ∀ k, P.restrict (le_iSup U k) a = s k := by
  choose a ha hu using fun i => CSManifold.existsUnique_glue (M := P.piece i)
    (U := Opens.comap (P.toSet i) (iSup U)) (W := fun k => Opens.comap (P.toSet i) (U k))
    (fun k _ hx => le_iSup U k hx)
    (fun x (hx : P.toSet i x ∈ iSup U) => (Opens.mem_iSup.1 hx).imp fun _ hk => hk)
    (fun k => (s k).1 i)
    fun k l => congrFun (congrArg Subtype.val (hs k l)) i
  refine ⟨⟨a, fun x hx => ?_⟩, fun k => Subtype.ext (funext fun i => ha i k), fun b hb =>
    Subtype.ext (funext fun i => hu i _ fun k => congrFun (congrArg Subtype.val (hb k)) i)⟩
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 hx
  obtain ⟨W, h, c, hxW, hc⟩ := (s k).2 x hk
  exact ⟨W, fun i => (h i).trans fun _ hy => le_iSup U k hy, c, hxW, fun i => by
    rw [hc, ← ha i k]
    exact (P.piece i).restrict_restrict _ _ _⟩

variable (P) in
/-- The restriction of functions on `M` to the subset. -/
def pull (W : Opens M.space) :
    ComplexSuperalgebra.Hom (M.functions W) (P.algebra (Opens.comap ⟨_, continuous_subtype_val⟩ W))
    where
  toAlgHom :=
    { toFun := fun a => ⟨fun i => (P.map i).pullback W a, fun _ hx => ⟨W, fun _ => le_rfl, a, hx,
        fun i => ((P.piece i).restrict_refl _ _).symm⟩⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      commutes' := fun c => Subtype.ext (funext fun i =>
        ((P.map i).pullback W).toAlgHom.commutes c) }
  map_parity a := Subtype.ext (funext fun i => ((P.map i).pullback W).map_parity a)

/-- Every function on a piece comes from a function on the subset. -/
theorem exists_apply_eq {i : P.index} {U : Opens C} (hU : ∀ x ∈ U, x.1 ∈ P.opens i)
    (b : (P.piece i).functions (Opens.comap (P.toSet i) U)) : ∃ a : P.algebra U, a.1 i = b := by
  have hr : ∀ x ∈ U, ∃ m, P.map i m = x.1 := fun x hx =>
    (P.range_map i).symm.subset ⟨x.2, hU x hx⟩
  choose m hm using fun x : U => hr x.1 x.2
  choose W hW a hxW ha using fun x : U => (P.isEmbedding i).exists_pullback_eq b (m x)
    (show P.toSet i (m x) ∈ U from (Subtype.ext (hm x) : P.toSet i (m x) = x.1) ▸ x.2)
  let O : U → Opens C := fun x => Opens.comap ⟨_, continuous_subtype_val⟩ (W x) ⊓ U
  have hxO : ∀ x, x.1 ∈ O x := fun x => ⟨(hm x ▸ hxW x : x.1.1 ∈ W x), x.2⟩
  have hUO : U ≤ iSup O := fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxO _⟩
  have hO : ∀ x, O x ≤ U := fun x => inf_le_right
  let s : ∀ x, P.algebra (O x) := fun x => P.restrict inf_le_left (P.pull (W x) (a x))
  have hs : ∀ x, (s x).1 i =
      (P.piece i).restrict (OrderHomClass.mono (Opens.comap (P.toSet i)) (hO x)) b := fun x =>
    (congrArg ((P.piece i).restrict _) (ha x)).trans ((P.piece i).restrict_restrict _ _ _)
  obtain ⟨f, hf, -⟩ := existsUnique_glue O s fun x y => ext_apply (i := i)
    (fun z (hz : z ∈ O x ⊓ O y) => hU z (hO x hz.1))
    ((congrArg ((P.piece i).restrict _) (hs x)).trans (((P.piece i).restrict_restrict _ _ _).trans
      ((congrArg ((P.piece i).restrict _) (hs y)).trans
        ((P.piece i).restrict_restrict _ _ _)).symm))
  refine ⟨P.restrict hUO f, eq_of_locally_eq fun x hx => ⟨Opens.comap (P.toSet i) (O ⟨_, hx⟩),
    OrderHomClass.mono (Opens.comap (P.toSet i)) (hO _), hxO ⟨P.toSet i x, hx⟩,
      ((P.piece i).restrict_restrict _ _ _).trans
        ((congrFun (congrArg Subtype.val (hf ⟨_, hx⟩)) i).trans (hs _))⟩⟩

variable (P)

theorem isOpenEmbedding_toSet (i : P.index) : Topology.IsOpenEmbedding (P.toSet i) := by
  refine ⟨.of_comp (P.toSet i).continuous continuous_subtype_val (P.isEmbedding i).isEmbedding, ?_⟩
  have h : range (P.toSet i) = Subtype.val ⁻¹' (P.opens i : Set M.space) := by
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ((P.range_map i).subset ⟨m, rfl⟩).2
    · intro hx
      obtain ⟨m, hm⟩ := (P.range_map i).symm.subset ⟨x.2, hx⟩
      exact ⟨m, Subtype.ext hm⟩
  exact h ▸ (P.opens i).2.preimage continuous_subtype_val

/-- The functions on an open set of the subset that is contained in a piece. -/
def applyEquiv {i : P.index} {U : Opens C} (hU : ∀ x ∈ U, x.1 ∈ P.opens i) :
    P.algebra U ≃ₐ[ℂ] (P.piece i).functions (Opens.comap (P.toSet i) U) :=
  AlgEquiv.ofBijective
    { toFun := fun b => b.1 i
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    ⟨fun _ _ h => ext_apply hU h, exists_apply_eq hU⟩

/-- The supermanifold that is glued from the pieces. -/
def glued : CSManifold.{u} where
  space := C
  t2Space := inferInstanceAs (T2Space C)
  secondCountable := inferInstanceAs (SecondCountableTopology C)
  functions := P.algebra
  restrict := P.restrict
  restrict_refl _ _ := Subtype.ext (funext fun i => (P.piece i).restrict_refl _ _)
  restrict_restrict _ _ _ := Subtype.ext (funext fun i => (P.piece i).restrict_restrict _ _ _)
  glue := existsUnique_glue
  evenDim := p
  oddDim := q
  locallyTrivial x := by
    obtain ⟨i, hi⟩ := P.exists_mem x.1 x.2
    obtain ⟨m, hm⟩ := (P.range_map i).symm.subset ⟨x.2, hi⟩
    obtain ⟨t, ht⟩ := P.exists_trivialization i m
    let e : (⊤ : Opens (P.piece i).space) → C := fun y => P.toSet i y.1
    have he : Topology.IsOpenEmbedding e :=
      (P.isOpenEmbedding_toSet i).comp (Opens.isOpenEmbedding' ⊤)
    have hr : ∀ V : Opens C, (V : Set C) ⊆ range e → ∀ y ∈ V, y.1 ∈ P.opens i := fun V hV y hy => by
      obtain ⟨z, rfl⟩ := hV hy
      exact ((P.range_map i).subset ⟨z.1, rfl⟩).2
    have hV : ∀ V : Opens C, subImage (Opens.comap ⟨e, he.continuous⟩ V) =
        Opens.comap (P.toSet i) V := fun V => by
      ext y
      exact ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun hy => ⟨⟨y, trivial⟩, hy, rfl⟩⟩
    obtain ⟨t', ht'⟩ := t.exists_of_isOpenEmbedding (functions := P.algebra)
      (restrict := P.restrict) he
      (fun V hVe => (P.applyEquiv (hr V hVe)).trans ((P.piece i).restrictEquiv (hV V)))
      (fun V _ a => ((P.piece i).restrict (hV V).le).map_parity _)
      (fun V V' hVV _ a => ((P.piece i).restrict_restrict _ _ _).trans
        ((P.piece i).restrict_restrict _ _ _).symm) ht trivial
    exact ⟨t', (Subtype.ext hm : P.toSet i m = x) ▸ ht'⟩

/-- The inclusion of the supermanifold that is glued from the pieces. -/
def incl : Hom P.glued M where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  pullback := P.pull
  pullback_restrict h a := Subtype.ext (funext fun i => (P.map i).pullback_restrict h a)

theorem isEmbedding_incl : P.incl.IsEmbedding := by
  refine ⟨.subtypeVal, fun V b x hx => ?_⟩
  obtain ⟨W, h, a, hxW, ha⟩ := b.2 x hx
  refine ⟨W, fun y hy => ?_, a, hxW, Subtype.ext (funext ha)⟩
  obtain ⟨i, hi⟩ := P.exists_mem y.1 y.2
  obtain ⟨m, hm⟩ := (P.range_map i).symm.subset ⟨y.2, hi⟩
  obtain rfl : P.toSet i m = y := Subtype.ext hm
  exact h i hy

end Pieces

end FurtherTheory.CSManifold

end

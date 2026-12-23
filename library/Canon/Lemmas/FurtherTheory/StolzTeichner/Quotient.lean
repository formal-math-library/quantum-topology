import Canon.Lemmas.FurtherTheory.StolzTeichner.Bump

/-!
# Quotients of supermanifolds by discrete groups

Let a group act on a supermanifold with complex functions so that its action on the points is free
and properly discontinuous.  The invariant functions make the quotient of the points a supermanifold
of the same dimension.

## Main definitions

* `FurtherTheory.CSManifold.Covering P G X`: such an action of `G` on `P`, with the quotient `X` of
  its points.
* `FurtherTheory.CSManifold.Covering.quotient`: the quotient as a supermanifold.
* `FurtherTheory.CSManifold.Covering.toQuotient`: the projection to it.
* `FurtherTheory.CSManifold.Covering.desc`: invariant morphisms as morphisms from the quotient.

## Main results

* `FurtherTheory.CSManifold.Covering.exists_lift`: morphisms to the quotient come locally from
  morphisms to the covering.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.CSManifold

open Supermanifold (chartPreimage chartPreimage_mono)

/-- Functions on open sets that cover `U` and agree on the intersections are the restrictions of a
unique function on `U`. -/
theorem existsUnique_glue {M : CSManifold.{u}} {ι : Type*} {U : Opens M.space}
    {W : ι → Opens M.space} (hW : ∀ i, W i ≤ U) (hU : ∀ x ∈ U, ∃ i, x ∈ W i)
    (s : ∀ i, M.functions (W i))
    (hs : ∀ i j, M.restrict (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      M.restrict (inf_le_right : W i ⊓ W j ≤ W j) (s j)) :
    ∃! a : M.functions U, ∀ i, M.restrict (hW i) a = s i := by
  let J : Set (Σ V, M.functions V) := range fun i => ⟨W i, s i⟩
  obtain rfl : U = ⨆ j : J, j.1.1 := by
    refine le_antisymm (fun x hx => ?_) (iSup_le ?_)
    · obtain ⟨i, hi⟩ := hU x hx
      exact Opens.mem_iSup.2 ⟨⟨⟨W i, s i⟩, i, rfl⟩, hi⟩
    · rintro ⟨_, i, rfl⟩
      exact hW i
  obtain ⟨a, ha, hu⟩ := M.glue (fun j : J => j.1.1) (fun j => j.1.2) (by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact hs i j)
  refine ⟨a, fun i => ha ⟨⟨W i, s i⟩, i, rfl⟩, fun b hb => hu b ?_⟩
  rintro ⟨_, i, rfl⟩
  exact hb i

theorem Hom.pullback_congr {M N : CSManifold.{u}} {f g : Hom M N} (h : f = g) (V : Opens N.space)
    (a : N.functions V) : f.pullback V a =
      M.restrict (h ▸ le_rfl : Opens.comap f.toContinuousMap V ≤ Opens.comap g.toContinuousMap V)
        (g.pullback V a) := by
  subst h
  exact (M.restrict_refl _ _).symm

/-- A free and properly discontinuous action of the group `G` on a supermanifold, with the quotient
`X` of its points. -/
structure Covering (P : CSManifold.{u}) (G : Type u) [Group G] (X : Type u)
    [TopologicalSpace X] where
  /-- The projection of the points. -/
  proj : C(P.space, X)
  isOpenQuotientMap_proj : IsOpenQuotientMap proj
  /-- The action. -/
  act : G → Hom P P
  act_one : act 1 = .id P
  act_mul : ∀ g h, act (g * h) = (act g).comp (act h)
  proj_eq_iff : ∀ x y, proj x = proj y ↔ ∃ g, act g x = y
  exists_small : ∀ x, ∃ U : Opens P.space, x ∈ U ∧ ∀ y ∈ U, ∀ g, act g y ∈ U → g = 1

namespace Covering

variable {P : CSManifold.{u}} {G : Type u} [Group G] {X : Type u} [TopologicalSpace X]
  (c : Covering P G X)

theorem isOpenMap_proj : IsOpenMap c.proj := c.isOpenQuotientMap_proj.isOpenMap

theorem surjective_proj : Function.Surjective c.proj := c.isOpenQuotientMap_proj.surjective

theorem isQuotientMap_proj : Topology.IsQuotientMap c.proj := c.isOpenQuotientMap_proj.isQuotientMap

/-- The points over an open set of the quotient. -/
def over (A : Opens X) : Opens P.space := Opens.comap c.proj A

theorem over_mono {A B : Opens X} (h : A ≤ B) : c.over A ≤ c.over B := fun _ hx => h hx

theorem proj_act (g : G) (x : P.space) : c.proj (c.act g x) = c.proj x :=
  ((c.proj_eq_iff _ _).2 ⟨g, rfl⟩).symm

theorem over_le (g : G) (A : Opens X) :
    c.over A ≤ Opens.comap (c.act g).toContinuousMap (c.over A) :=
  fun x hx => (congrArg (· ∈ A) (c.proj_act g x)).mpr hx

/-- The pullback along an element of the group. -/
def move (g : G) (A : Opens X) :
    ComplexSuperalgebra.Hom (P.functions (c.over A)) (P.functions (c.over A)) :=
  (P.restrict (c.over_le g A)).comp ((c.act g).pullback (c.over A))

theorem restrict_move {A B : Opens X} (h : A ≤ B) (g : G) (a : P.functions (c.over B)) :
    P.restrict (c.over_mono h) (c.move g B a) = c.move g A (P.restrict (c.over_mono h) a) := by
  change P.restrict _ (P.restrict _ ((c.act g).pullback _ a)) =
    P.restrict _ ((c.act g).pullback _ (P.restrict _ a))
  rw [(c.act g).pullback_restrict, P.restrict_restrict, P.restrict_restrict]

/-- The invariant functions. -/
def invariants (A : Opens X) : Subalgebra ℂ (P.functions (c.over A)) where
  carrier := {a | ∀ g, c.move g A a = a}
  mul_mem' ha hb g := by rw [map_mul, ha, hb]
  add_mem' ha hb g := by rw [map_add, ha, hb]
  algebraMap_mem' r g := AlgHom.commutes _ r

attribute [local instance 1100] Subalgebra.algebra'

/-- The superalgebra of invariant functions. -/
def functions (A : Opens X) : ComplexSuperalgebra.{u} where
  carrier := c.invariants A
  parity := AlgEquiv.ofBijective
    { toFun := fun a => ⟨(P.functions _).parity a.1, fun g => by
        rw [(c.move g A).map_parity, a.2]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext ((P.functions _).parity.commutes r) }
    (Function.Involutive.bijective fun a => Subtype.ext ((P.functions _).parity_parity a.1))
  parity_parity a := Subtype.ext ((P.functions _).parity_parity a.1)
  even_comm a b h := Subtype.ext ((P.functions _).even_comm a.1 b.1 (congrArg Subtype.val h))
  odd_comm a b h := Subtype.ext ((P.functions _).odd_comm a.1 b.1 (congrArg Subtype.val h))
  coe_smul r a := Subtype.ext ((P.functions _).coe_smul r a.1)
  parity_smul r a := Subtype.ext ((P.functions _).parity_smul r a.1)

/-- The restriction of invariant functions. -/
def restrict {A B : Opens X} (h : A ≤ B) :
    ComplexSuperalgebra.Hom (c.functions B) (c.functions A) where
  toAlgHom :=
    { toFun := fun a => ⟨P.restrict (c.over_mono h) a.1, fun g => by rw [← c.restrict_move h, a.2]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (AlgHom.commutes _ r) }
  map_parity a := Subtype.ext ((P.restrict _).map_parity a.1)

theorem glue {ι : Type u} (U : ι → Opens X) (s : ∀ i, c.functions (U i))
    (hs : ∀ i j, c.restrict (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      c.restrict (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃! a : c.functions (iSup U), ∀ i, c.restrict (le_iSup U i) a = s i := by
  obtain ⟨a, ha, hu⟩ := existsUnique_glue (U := c.over (iSup U))
    (W := fun i => c.over (U i)) (fun i => c.over_mono (le_iSup U i))
    (fun x hx => (Opens.mem_iSup.1 hx : ∃ i, c.proj x ∈ U i)) (fun i => (s i).1)
    fun i j => congrArg Subtype.val (hs i j)
  exact ⟨⟨a, fun g => hu _ fun i => by rw [c.restrict_move (le_iSup U i), ha, (s i).2]⟩,
    fun i => Subtype.ext (ha i),
    fun b hb => Subtype.ext (hu b.1 fun i => congrArg Subtype.val (hb i))⟩

/-- An open set is disjoint from its images under the group. -/
def IsSmall (B : Opens P.space) : Prop :=
  ∀ x ∈ B, ∀ g, c.act g x ∈ B → g = 1

variable {c} in
theorem IsSmall.mono {B B' : Opens P.space} (h : c.IsSmall B) (h' : B' ≤ B) : c.IsSmall B' :=
  fun x hx g hg => h x (h' hx) g (h' hg)

theorem act_act (g h : G) (x : P.space) : c.act g (c.act h x) = c.act (g * h) x :=
  congrArg (fun f : Hom P P => f x) (c.act_mul g h).symm

/-- The restriction of invariant functions to an open set. -/
def toSmall {A : Opens X} {B : Opens P.space} (h : B ≤ c.over A) :
    ComplexSuperalgebra.Hom (c.functions A) (P.functions B) where
  toAlgHom := (P.restrict h).toAlgHom.comp (c.invariants A).val
  map_parity a := (P.restrict h).map_parity a.1

variable {A : Opens X} {B : Opens P.space}

theorem restrict_eq_pullback (h : B ≤ c.over A) (a : c.functions A) (g : G)
    (h' : Opens.comap (c.act g).toContinuousMap B ≤ c.over A) :
    P.restrict h' a.1 = (c.act g).pullback B (c.toSmall h a) := by
  refine Eq.trans ?_ ((c.act g).pullback_restrict h a.1).symm
  conv_lhs => rw [← a.2 g]
  exact P.restrict_restrict _ _ _

/-- Functions on a small open set are restrictions of unique invariant functions. -/
theorem bijective_toSmall (hB : c.IsSmall B) (h : B ≤ c.over A)
    (hA : ∀ x ∈ c.over A, ∃ g, c.act g x ∈ B) : Function.Bijective (c.toSmall h) := by
  let W : G → Opens P.space := fun g => Opens.comap (c.act g).toContinuousMap B
  have hW : ∀ g, W g ≤ c.over A := fun g x hx => (congrArg (· ∈ A) (c.proj_act g x)).mp (h hx)
  constructor
  · intro a b hab
    obtain ⟨e, -, hu⟩ := existsUnique_glue hW hA (fun g => P.restrict (hW g) a.1)
      fun i j => by rw [P.restrict_restrict, P.restrict_restrict]
    refine Subtype.ext ((hu _ fun _ => rfl).trans (hu _ fun g => ?_).symm)
    rw [c.restrict_eq_pullback h b g, c.restrict_eq_pullback h a g]
    exact congrArg _ hab.symm
  · intro b
    obtain ⟨a, ha, hu⟩ := existsUnique_glue hW hA (fun g => (c.act g).pullback B b)
      fun g g' => by
        by_cases e : g = g'
        · subst e
          rfl
        · obtain ⟨_, -, hu⟩ := existsUnique_glue (M := P)
            (ι := PEmpty.{u + 1}) (U := W g ⊓ W g') (W := fun i => i.elim) (fun i => i.elim)
            (fun x hx => by
              refine absurd (hB _ hx.1 (g' * g⁻¹) ?_) fun h => e (mul_inv_eq_one.1 h).symm
              rw [c.act_act, inv_mul_cancel_right]
              exact hx.2) (fun i => i.elim) fun i => i.elim
          exact (hu _ fun i => i.elim).trans (hu _ fun i => i.elim).symm
    refine ⟨⟨a, fun k => hu _ fun g => ?_⟩, ?_⟩
    · have e : W g ≤ Opens.comap (c.act k).toContinuousMap (W (g * k⁻¹)) := fun x hx => by
        change c.act (g * k⁻¹) (c.act k x) ∈ B
        rw [c.act_act, inv_mul_cancel_right]
        exact hx
      refine Eq.trans (b := P.restrict e ((c.act k).pullback _ (P.restrict (hW (g * k⁻¹)) a))) ?_ ?_
      · rw [(c.act k).pullback_restrict, P.restrict_restrict]
        exact P.restrict_restrict _ _ _
      · rw [ha]
        exact (Hom.pullback_congr (f := c.act g) (g := (c.act (g * k⁻¹)).comp (c.act k))
          (by rw [← c.act_mul, inv_mul_cancel_right]) B b).symm
    · have e : B ≤ W 1 := fun x hx => by
        change c.act 1 x ∈ B
        rw [c.act_one]
        exact hx
      refine (P.restrict_restrict e (hW 1) a).symm.trans ?_
      rw [ha, Hom.pullback_congr c.act_one, P.restrict_restrict]
      exact P.restrict_refl _ _

/-- The image of an open set in the quotient. -/
def image (B : Opens P.space) : Opens X := ⟨c.proj '' B, c.isOpenMap_proj _ B.2⟩

theorem proj_mem_image_iff {x : P.space} : c.proj x ∈ c.image B ↔ ∃ g, c.act g x ∈ B := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, rfl⟩ := (c.proj_eq_iff _ _).1 h.symm
    exact ⟨g, hy⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, hg, c.proj_act g x⟩

section Trivialization

variable {p q : ℕ} (t : P.Trivialization p q) (U : Opens P.space)

/-- The point with given coordinates in a trivialisation. -/
def pointAt (w : t.coords U) : t.domain := t.chart.symm ⟨w.1, t.coords_le U w.2⟩

theorem pointAt_mem (w : t.coords U) :
    (pointAt t U w).1 ∈ chartPreimage t.chart (t.coords U) :=
  ⟨_, by simp [pointAt], rfl⟩

/-- The point of the quotient with given coordinates in a trivialisation. -/
def ofCoords (w : t.coords U) : c.image (chartPreimage t.chart (t.coords U)) :=
  ⟨c.proj (pointAt t U w).1, _, pointAt_mem t U w, rfl⟩

variable {t U}

theorem pointAt_injective : Function.Injective (pointAt t U) := fun _ _ h =>
  Subtype.ext (Subtype.mk.inj (t.chart.symm.injective h))

theorem exists_pointAt {x : P.space} (hx : x ∈ chartPreimage t.chart (t.coords U)) :
    ∃ w, (pointAt t U w).1 = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨⟨_, hz⟩, congrArg Subtype.val (t.chart.symm_apply_apply z)⟩

theorem isHomeomorph_ofCoords (hU : c.IsSmall U) : IsHomeomorph (c.ofCoords t U) where
  continuous := (c.proj.continuous.comp (continuous_subtype_val.comp (t.chart.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)))).subtype_mk _
  isOpenMap O hO := by
    have h : IsOpenMap fun w => c.proj (pointAt t U w).1 := c.isOpenMap_proj.comp
      (t.domain.2.isOpenMap_subtype_val.comp (t.chart.symm.isOpenMap.comp
        (Opens.isOpenEmbedding_of_le (t.coords_le U)).isOpenMap))
    have e : c.ofCoords t U '' O = Subtype.val ⁻¹' ((fun w => c.proj (pointAt t U w).1) '' O) := by
      rw [← preimage_image_eq (c.ofCoords t U '' O) Subtype.val_injective, image_image]
      rfl
    rw [e]
    exact (h O hO).preimage continuous_subtype_val
  bijective := by
    constructor
    · intro w w' h
      obtain ⟨g, hg⟩ := (c.proj_eq_iff _ _).1 (congrArg Subtype.val h)
      have h₁ : ∀ w, (pointAt t U w).1 ∈ U := fun w => t.preimage_coords_le U (pointAt_mem t U w)
      obtain rfl := hU _ (h₁ w) g (hg ▸ h₁ w')
      rw [c.act_one] at hg
      exact pointAt_injective (Subtype.ext hg)
    · rintro ⟨_, x, hx, rfl⟩
      obtain ⟨w, rfl⟩ := exists_pointAt hx
      exact ⟨w, rfl⟩

variable (t) in
/-- The coordinates of the points of the quotient. -/
def chart (hU : c.IsSmall U) : c.image (chartPreimage t.chart (t.coords U)) ≃ₜ t.coords U :=
  (c.isHomeomorph_ofCoords (t := t) hU).homeomorph.symm

theorem chart_ofCoords (hU : c.IsSmall U) (w : t.coords U) :
    c.chart t hU (c.ofCoords t U w) = w :=
  (c.isHomeomorph_ofCoords (t := t) hU).homeomorph.symm_apply_apply w

theorem preimage_le_over (hU : c.IsSmall U) {W : Opens (EuclideanSpace ℝ (Fin p))}
    (hW : W ≤ t.coords U) : chartPreimage t.chart W ≤ c.over (chartPreimage (c.chart t hU) W) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨c.ofCoords t U ⟨(t.chart z).1, hW hz⟩, ?_, congrArg (fun x : t.domain => c.proj x.1)
    (t.chart.symm_apply_apply z)⟩
  rw [mem_preimage, chart_ofCoords]
  exact hz

theorem exists_act_mem_preimage (hU : c.IsSmall U) {W : Opens (EuclideanSpace ℝ (Fin p))}
    {x : P.space} (hx : x ∈ c.over (chartPreimage (c.chart t hU) W)) :
    ∃ g, c.act g x ∈ chartPreimage t.chart W := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨w, rfl⟩ := (c.isHomeomorph_ofCoords (t := t) hU).surjective y
  rw [mem_preimage, chart_ofCoords] at hy
  obtain ⟨g, hg⟩ := (c.proj_eq_iff _ _).1 hyx.symm
  exact ⟨g, hg ▸ ⟨_, by simpa [pointAt] using hy, rfl⟩⟩

variable (t) in
/-- A trivialisation of the functions near a small open set is one of the invariant functions. -/
def trivialization (hU : c.IsSmall U) : SuperTrivialization c.functions c.restrict p q where
  domain := c.image (chartPreimage t.chart (t.coords U))
  image := t.coords U
  chart := c.chart t hU
  triv W hW := (AlgEquiv.ofBijective (c.toSmall (c.preimage_le_over hU hW)).toAlgHom
    (c.bijective_toSmall (hU.mono ((chartPreimage_mono t.chart hW).trans
      (t.preimage_coords_le U))) _ fun _ => c.exists_act_mem_preimage hU)).trans
        (t.triv W (hW.trans (t.coords_le U)))
  triv_parity W hW a x := (congrArg (fun b => (t.triv W (hW.trans (t.coords_le U)) b).1 x)
    ((c.toSmall _).map_parity a)).trans (t.triv_parity _ _ _ _)
  triv_restrict W W' h h' a x := (congrArg (fun b => (t.triv W _ b).1 x)
    ((P.restrict_restrict _ _ a.1).trans (P.restrict_restrict _ _ a.1).symm)).trans
      (t.triv_restrict W W' h (h'.trans (t.coords_le U)) _ x)

end Trivialization

/-- The quotient as a supermanifold. -/
def quotient [T2Space X] : CSManifold.{u} where
  space := X
  functions := c.functions
  restrict := c.restrict
  restrict_refl _ a := Subtype.ext (P.restrict_refl _ a.1)
  restrict_restrict _ _ a := Subtype.ext (P.restrict_restrict _ _ a.1)
  glue := c.glue
  t2Space := ‹T2Space X›
  secondCountable := c.isQuotientMap_proj.secondCountableTopology c.isOpenMap_proj
  evenDim := P.evenDim
  oddDim := P.oddDim
  locallyTrivial x := by
    obtain ⟨y, rfl⟩ := c.surjective_proj x
    obtain ⟨U, hy, hU⟩ := c.exists_small y
    obtain ⟨t, ht⟩ := P.locallyTrivial y
    exact ⟨c.trivialization t hU, y, t.mem_preimage_coords ht hy, rfl⟩

theorem image_mono {B B' : Opens P.space} (h : B ≤ B') : c.image B ≤ c.image B' :=
  Set.image_mono h

theorem le_over_image : B ≤ c.over (c.image B) := fun x hx => ⟨x, hx, rfl⟩

/-- Functions on a small open set and invariant functions on its image. -/
def smallEquiv (hB : c.IsSmall B) : c.functions (c.image B) ≃ₐ[ℂ] P.functions B :=
  AlgEquiv.ofBijective (c.toSmall c.le_over_image).toAlgHom
    (c.bijective_toSmall hB _ fun _ => c.proj_mem_image_iff.1)

/-- The invariant function with a given restriction to a small open set. -/
def fromSmall (hB : c.IsSmall B) :
    ComplexSuperalgebra.Hom (P.functions B) (c.functions (c.image B)) where
  toAlgHom := ((c.smallEquiv hB).symm : _ →ₐ[ℂ] _)
  map_parity a := (c.smallEquiv hB).symm_apply_eq.2
    (((c.toSmall c.le_over_image).map_parity _).trans
      (congrArg _ ((c.smallEquiv hB).apply_symm_apply a))).symm

theorem fromSmall_eq_iff (hB : c.IsSmall B) {a : P.functions B} {b : c.functions (c.image B)} :
    c.fromSmall hB a = b ↔ a = P.restrict c.le_over_image b.1 :=
  (c.smallEquiv hB).symm_apply_eq

theorem restrict_fromSmall {B' : Opens P.space} (hB : c.IsSmall B) (h : B' ≤ B)
    (a : P.functions B) :
    c.restrict (c.image_mono h) (c.fromSmall hB a) = c.fromSmall (hB.mono h) (P.restrict h a) := by
  refine ((c.fromSmall_eq_iff _).2 ?_).symm
  conv_lhs => rw [(c.fromSmall_eq_iff hB (a := a)).1 rfl]
  exact (P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm

section Descent

variable {N : CSManifold.{u}} (f : Hom P N) (hf : ∀ g, f.comp (c.act g) = f)

include hf in
theorem factorsThrough : Function.FactorsThrough f.toContinuousMap c.proj := fun x y h => by
  obtain ⟨g, rfl⟩ := (c.proj_eq_iff _ _).1 h
  exact congrArg (fun f : Hom P N => f x) (hf g).symm

/-- The map of the points given by an invariant morphism. -/
def descMap : C(X, N.space) :=
  c.isQuotientMap_proj.lift f.toContinuousMap (c.factorsThrough f hf)

theorem descMap_proj (x : P.space) : c.descMap f hf (c.proj x) = f x :=
  DFunLike.congr_fun (c.isQuotientMap_proj.lift_comp f.toContinuousMap (c.factorsThrough f hf)) x

theorem over_comap_le (V : Opens N.space) :
    c.over (Opens.comap (c.descMap f hf) V) ≤ Opens.comap f.toContinuousMap V := fun x hx =>
  (congrArg (· ∈ V) (c.descMap_proj f hf x)).mp hx

theorem move_pullback (V : Opens N.space) (a : N.functions V) (g : G) :
    c.move g _ (P.restrict (c.over_comap_le f hf V) (f.pullback V a)) =
      P.restrict (c.over_comap_le f hf V) (f.pullback V a) := by
  refine (congrArg (P.restrict _) ((c.act g).pullback_restrict _ _)).trans ?_
  refine (P.restrict_restrict _ _ _).trans ?_
  exact (congrArg (P.restrict _) (Hom.pullback_congr (hf g) V a)).trans (P.restrict_restrict _ _ _)

end Descent

variable [T2Space X]

/-- The projection to the quotient. -/
def toQuotient : Hom P c.quotient where
  toContinuousMap := c.proj
  pullback A :=
    { toAlgHom := (c.invariants A).val
      map_parity := fun _ => rfl }
  pullback_restrict _ _ := rfl

theorem fromSmall_onGlobal (hB : c.IsSmall B) (a : c.quotient.functions ⊤) :
    c.fromSmall hB (P.restrict le_top (c.toQuotient.onGlobal a)) = c.quotient.restrict le_top a :=
  (c.fromSmall_eq_iff hB).2 ((P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm)

variable {N : CSManifold.{u}}

/-- A morphism to the quotient with values in the image of a small open set comes from a morphism to
this open set. -/
theorem exists_lift (hB : c.IsSmall B) (h : Hom N c.quotient) (hN : ∀ t, h t ∈ c.image B) :
    ∃ f : Hom N P, (∀ t, f t ∈ B) ∧ c.toQuotient.comp f = h := by
  choose f hf hfh using hN
  have he : Topology.IsOpenEmbedding fun x : B => c.proj x.1 :=
    .of_continuous_injective_isOpenMap (c.proj.continuous.comp continuous_subtype_val)
      (fun x y hxy => by
        obtain ⟨g, hg⟩ := (c.proj_eq_iff _ _).1 hxy
        obtain rfl := hB _ x.2 g (hg ▸ y.2)
        rw [c.act_one] at hg
        exact Subtype.ext hg) (c.isOpenMap_proj.comp B.2.isOpenMap_subtype_val)
  have hfc : Continuous f := continuous_subtype_val.comp
    (he.isInducing.continuous_iff.2 (h.toContinuousMap.continuous.congr fun t => (hfh t).symm) :
      Continuous fun t => (⟨f t, hf t⟩ : B))
  have hV : ∀ V : Opens P.space,
      Opens.comap ⟨f, hfc⟩ V ≤ Opens.comap h.toContinuousMap (c.image (V ⊓ B)) :=
    fun V t ht => ⟨f t, ⟨ht, hf t⟩, hfh t⟩
  have hs : ∀ V, c.IsSmall (V ⊓ B) := fun V => hB.mono inf_le_right
  refine ⟨{
    toContinuousMap := ⟨f, hfc⟩
    pullback := fun V => (N.restrict (hV V)).comp ((h.pullback _).comp
      ((c.fromSmall (hs V)).comp (P.restrict inf_le_left)))
    pullback_restrict := fun {V V'} hVV' a => ?_ }, hf, Hom.ext_onGlobal fun a => ?_⟩
  · have e : P.restrict (inf_le_left : V ⊓ B ≤ V) (P.restrict hVV' a) =
        P.restrict (inf_le_inf_right B hVV') (P.restrict (inf_le_left : V' ⊓ B ≤ V') a) :=
      (P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm
    refine (congrArg (fun b => N.restrict (hV V) (h.pullback _ (c.fromSmall (hs V) b))) e).trans ?_
    rw [← c.restrict_fromSmall (hs V')]
    refine (congrArg _ (h.pullback_restrict (c.image_mono (inf_le_inf_right B hVV')) _)).trans ?_
    exact (N.restrict_restrict _ _ _).trans (N.restrict_restrict _ _ _).symm
  · have e : c.fromSmall (hs (c.over ⊤)) (P.restrict inf_le_left a.1) =
        c.quotient.restrict le_top a :=
      (c.fromSmall_eq_iff _).2 (P.restrict_restrict _ _ _).symm
    refine (congrArg (fun b => N.restrict _ (N.restrict (hV _) b))
      ((congrArg (h.pullback _) e).trans (h.pullback_restrict le_top a))).trans ?_
    exact (congrArg _ (N.restrict_restrict _ _ _)).trans (N.restrict_restrict _ _ _)

/-- A morphism that is invariant under the group as a morphism from the quotient. -/
def desc (f : Hom P N) (hf : ∀ g, f.comp (c.act g) = f) : Hom c.quotient N where
  toContinuousMap := c.descMap f hf
  pullback V :=
    { toAlgHom := ((P.restrict (c.over_comap_le f hf V)).comp (f.pullback V)).toAlgHom.codRestrict
        (c.invariants _) fun a => c.move_pullback f hf V a
      map_parity := fun a => Subtype.ext
        (((P.restrict (c.over_comap_le f hf V)).comp (f.pullback V)).map_parity a) }
  pullback_restrict h a := Subtype.ext ((congrArg _ (f.pullback_restrict h a)).trans
    ((P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm))

theorem desc_comp (f : Hom P N) (hf : ∀ g, f.comp (c.act g) = f) :
    (c.desc f hf).comp c.toQuotient = f :=
  Hom.ext_onGlobal fun _ => P.restrict_restrict _ _ _

/-- Morphisms from the quotient are determined by their composites with the projection. -/
theorem hom_ext {f f' : Hom c.quotient N} (h : f.comp c.toQuotient = f'.comp c.toQuotient) :
    f = f' := by
  refine Hom.ext_onGlobal fun a => Subtype.ext ?_
  exact congrArg (fun f : Hom P N => f.onGlobal a) h

theorem injective_onGlobal : Function.Injective c.toQuotient.onGlobal.toAlgHom := fun a b h =>
  Subtype.ext ((P.restrict_refl _ a.1).symm.trans (h.trans (P.restrict_refl _ b.1)))

/-- A global function that is invariant under the group as a function on the quotient. -/
def descFunction (a : P.functions ⊤) (h : ∀ g, (c.act g).onGlobal a = a) :
    c.quotient.functions ⊤ :=
  ⟨P.restrict le_top a, fun g => by
    refine (congrArg (P.restrict _) ((c.act g).pullback_restrict le_top a)).trans ?_
    refine (P.restrict_restrict _ _ _).trans (Eq.trans ?_ (congrArg (P.restrict le_top) (h g)))
    exact (P.restrict_restrict _ _ _).symm⟩

theorem onGlobal_descFunction (a : P.functions ⊤) (h : ∀ g, (c.act g).onGlobal a = a) :
    c.toQuotient.onGlobal (c.descFunction a h) = a :=
  (P.restrict_restrict _ _ a).trans (P.restrict_refl _ a)

end Covering

end FurtherTheory.CSManifold

end

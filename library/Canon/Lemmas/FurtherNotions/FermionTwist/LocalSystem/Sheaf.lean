import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Basic
import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Constants

/-!
# The family of vector spaces of a local system

The functions with values in a local system form a family of topological vector spaces.  Such a
function is given by its composites with the flat linear forms.

## Main definitions

* `FurtherNotions.LocalSystem.sheaf L`: the functions with values in `L`.
* `FurtherNotions.LocalSystem.value h l`: the composite with a flat linear form `l`.
* `FurtherNotions.LocalSystem.flat L`: flat sections as functions with values in `L`.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold ModuleSheaf

variable {S : Supermanifold.{u}} (L : LocalSystem S) {U V W : Opens S.space}

/-- The functions with values in the local system: their composites with flat linear forms on open
subsets, linear in the form and compatible with restriction. -/
def values (U : Opens S.space) : Submodule ℝ
    (∀ V : {V : Opens S.space // V ≤ U}, L.FlatForm V.1 → (functionsSheaf S).sections V.1) where
  carrier := {x | (∀ (V V' : {V : Opens S.space // V ≤ U}) (h : V'.1 ≤ V.1) (l : L.FlatForm V.1),
    (functionsSheaf S).restrict h (x V l) = x V' (l.restrict h)) ∧ ∀ V, x V ∈
      range ((↑) : (L.FlatForm V.1 →ₗ[ℝ] (functionsSheaf S).sections V.1) → L.FlatForm V.1 → _)}
  add_mem' hx hy := ⟨fun V V' h l => (map_add _ _ _).trans
    (congrArg₂ (· + ·) (hx.1 V V' h l) (hy.1 V V' h l)), fun V => by
      obtain ⟨f, hf⟩ := hx.2 V
      obtain ⟨g, hg⟩ := hy.2 V
      exact ⟨f + g, congrArg₂ (· + ·) hf hg⟩⟩
  zero_mem' := ⟨fun _ _ _ _ => map_zero _, fun _ => ⟨0, rfl⟩⟩
  smul_mem' c _ hx := ⟨fun V V' h l => (map_smul _ c _).trans (congrArg (c • ·) (hx.1 V V' h l)),
    fun V => by
      obtain ⟨f, hf⟩ := hx.2 V
      exact ⟨c • f, congrArg (c • ·) hf⟩⟩

theorem isClosed_values (U : Opens S.space) : IsClosed (L.values U : Set (∀ V :
    {V : Opens S.space // V ≤ U}, L.FlatForm V.1 → (functionsSheaf S).sections V.1)) := by
  simp only [values, ofPred_and, ofPred_forall, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk,
    AddSubsemigroup.coe_set_mk]
  refine .inter (isClosed_iInter fun V => isClosed_iInter fun V' => isClosed_iInter fun h =>
    isClosed_iInter fun l => isClosed_eq (((functionsSheaf S).continuous_restrict h).comp ?_) ?_)
      (isClosed_iInter fun V => (LinearMap.isClosed_range_coe _ _ _).preimage (continuous_apply V))
  · exact (continuous_apply l).comp (continuous_apply V)
  · exact (continuous_apply _).comp (continuous_apply V')

instance (U : Opens S.space) : Module (S.functions U) (L.values U) where
  smul a x := ⟨fun V l => S.restrict V.2 a • x.1 V l, fun V V' h l => by
    rw [(functionsSheaf S).restrict_smul, S.restrict_restrict, x.2.1 V V' h l], fun V => by
      obtain ⟨f, hf⟩ := x.2.2 V
      exact ⟨(LinearMap.mulLeft ℝ (S.restrict V.2 a)).comp f,
        funext fun l => congrArg (S.restrict V.2 a • ·) (congrFun hf l)⟩⟩
  one_smul x := Subtype.ext (funext fun V => funext fun l =>
    (congrArg (· • x.1 V l) (map_one (S.restrict V.2).toAlgHom)).trans (one_smul _ _))
  mul_smul a b x := Subtype.ext (funext fun V => funext fun l =>
    (congrArg (· • x.1 V l) (map_mul (S.restrict V.2).toAlgHom a b)).trans (mul_smul _ _ _))
  smul_zero a := Subtype.ext (funext fun V => funext fun l => smul_zero _)
  smul_add a x y := Subtype.ext (funext fun V => funext fun l => smul_add _ _ _)
  add_smul a b x := Subtype.ext (funext fun V => funext fun l =>
    (congrArg (· • x.1 V l) (map_add (S.restrict V.2).toAlgHom a b)).trans (add_smul _ _ _))
  zero_smul x := Subtype.ext (funext fun V => funext fun l =>
    (congrArg (· • x.1 V l) (map_zero (S.restrict V.2).toAlgHom)).trans (zero_smul _ _))

variable {L} in
/-- A function with values in the local system is given by its restrictions to an open cover. -/
theorem existsUnique_value {ι : Type u} {U : ι → Opens S.space} {x : ∀ i, L.values (U i)}
    (hx : ∀ i j (V : Opens S.space) (hi : V ≤ U i) (hj : V ≤ U j) (l : L.FlatForm V),
      (x i).1 ⟨V, hi⟩ l = (x j).1 ⟨V, hj⟩ l) {V : Opens S.space} (hV : V ≤ iSup U)
    (l : L.FlatForm V) : ∃! a : (functionsSheaf S).sections V, ∀ i (W : Opens S.space) (h : W ≤ V)
      (hi : W ≤ U i), (functionsSheaf S).restrict h a = (x i).1 ⟨W, hi⟩ (l.restrict h) := by
  refine (functionsSheaf S).existsUnique_of_near (P := fun W hW a => ∀ i (W' : Opens S.space)
    (h : W' ≤ W) (hi : W' ≤ U i),
      (functionsSheaf S).restrict h a = (x i).1 ⟨W', hi⟩ (l.restrict (h.trans hW)))
    (fun h hW a ha i W' h' hi => ?_) (fun a ha i W hW hi => ?_) fun s hs => ?_
  · rw [(functionsSheaf S).restrict_restrict]
    exact ha i W' _ hi
  · refine (functionsSheaf S).ext_near fun s hs => ?_
    obtain ⟨W', h', hs', ha'⟩ := ha s (hW hs)
    refine ⟨W ⊓ W', inf_le_left, ⟨hs, hs'⟩, ?_⟩
    have h₁ := ha' i (W ⊓ W') inf_le_right (inf_le_left.trans hi)
    rw [(functionsSheaf S).restrict_restrict] at h₁ ⊢
    exact h₁.trans ((x i).2.1 ⟨W, hi⟩ ⟨W ⊓ W', inf_le_left.trans hi⟩ inf_le_left
      (l.restrict hW)).symm
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hs)
    refine ⟨V ⊓ U i, inf_le_left, ⟨hs, hi⟩, ⟨(x i).1 ⟨_, inf_le_right⟩ (l.restrict inf_le_left),
      fun j W h hj => ?_⟩, fun W h a b ha hb => ?_⟩
    · exact ((x i).2.1 ⟨V ⊓ U i, inf_le_right⟩ ⟨W, h.trans inf_le_right⟩ h _).trans
        (hx i j W _ hj _)
    · have h₁ := ha i W le_rfl (h.trans inf_le_right)
      have h₂ := hb i W le_rfl (h.trans inf_le_right)
      rw [(functionsSheaf S).restrict_refl] at h₁ h₂
      exact h₁.trans h₂.symm

variable {L} in
/-- The restriction of functions with values in the local system. -/
def restrictValues (h : U ≤ V) : L.values V →ₗ[ℝ] L.values U where
  toFun x := ⟨fun W => x.1 ⟨W.1, W.2.trans h⟩,
    fun V V' h' l => x.2.1 ⟨V.1, V.2.trans h⟩ ⟨V'.1, V'.2.trans h⟩ h' l,
      fun V => x.2.2 ⟨V.1, V.2.trans h⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_values (V : {V : Opens S.space // V ≤ U}) (l : L.FlatForm V.1) :
    Continuous fun x : L.values U => x.1 V l :=
  (continuous_apply l).comp ((continuous_apply V).comp continuous_subtype_val)

theorem continuous_restrictValues (h : U ≤ V) : Continuous (restrictValues (L := L) h) :=
  continuous_induced_rng.2 (continuous_pi fun _ => continuous_pi fun _ => L.continuous_values _ _)

/-- The functions with values in the local system, as a family of topological vector spaces. -/
def sheaf (L : LocalSystem S) : ModuleSheaf S where
  sections U := L.values U
  isScalarTower U := ⟨fun c a x => Subtype.ext (funext fun V => funext fun l =>
    (congrArg (· • x.1 V l) (map_smul (S.restrict V.2).toAlgHom c a)).trans (smul_assoc _ _ _))⟩
  isUniformAddGroup U := inferInstanceAs (IsUniformAddGroup (L.values U).toAddSubgroup)
  completeSpace U := (L.isClosed_values U).completeSpace_coe
  locallyConvexSpace U := .induced ((L.values U).subtype)
  continuous_smul U := by
    let (V : Opens S.space) := functionsTopology S V
    refine continuous_induced_rng.2 (continuous_pi fun V => continuous_pi fun l => ?_)
    exact ((functionsSheaf S).continuous_smul V.1).comp
      ((((functionsSheaf S).continuous_restrict V.2).comp continuous_fst).prodMk
        ((L.continuous_values V l).comp continuous_snd))
  parity U :=
    { toFun := fun x => ⟨fun V l => (functionsSheaf S).parity _ (x.1 V l.flip),
        fun V V' h l => by
          rw [(functionsSheaf S).restrict_parity, x.2.1 V V' h]
          rfl, fun V => by
          obtain ⟨f, hf⟩ := x.2.2 V
          exact ⟨((functionsSheaf S).parity _).comp (f.comp FlatForm.flip),
            funext fun l => congrArg _ (congrFun hf l.flip)⟩⟩
      map_add' := fun x y => Subtype.ext (funext fun V => funext fun l => map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (funext fun V => funext fun l => map_smul _ _ _) }
  parity_parity U x := Subtype.ext (funext fun V => funext fun l =>
    ((functionsSheaf S).parity_parity _ _).trans (congrArg (x.1 V) l.flip_flip))
  parity_smul U a x := Subtype.ext (funext fun V => funext fun l =>
    ((functionsSheaf S).parity_smul _ _ _).trans
      (congrArg (· • (functionsSheaf S).parity _ (x.1 V l.flip))
        ((S.restrict V.2).map_parity a).symm))
  continuous_parity U := continuous_induced_rng.2 (continuous_pi fun V => continuous_pi fun l =>
    ((functionsSheaf S).continuous_parity _).comp (L.continuous_values V _))
  restrict := restrictValues
  restrict_refl U x := rfl
  restrict_restrict h h' x := rfl
  restrict_smul h a x := Subtype.ext (funext fun V => funext fun l =>
    congrArg (· • x.1 ⟨V.1, V.2.trans h⟩ l) (S.restrict_restrict V.2 h a).symm)
  restrict_parity h x := rfl
  continuous_restrict h := L.continuous_restrictValues h
  glue U x hx := by
    have hx' : ∀ i j (V : Opens S.space) (hi : V ≤ U i) (hj : V ≤ U j) (l : L.FlatForm V),
        (x i).1 ⟨V, hi⟩ l = (x j).1 ⟨V, hj⟩ l := fun i j V hi hj l =>
      congrFun (congrFun (congrArg Subtype.val (hx i j)) ⟨V, le_inf hi hj⟩) l
    choose y hy hu using fun (V : {V : Opens S.space // V ≤ iSup U}) (l : L.FlatForm V.1) =>
      existsUnique_value hx' V.2 l
    refine ⟨⟨y, fun V V' h l => hu V' (l.restrict h) _ fun i W h' hi => ?_, fun V => ⟨{
      toFun := y V
      map_add' := fun l l' => (hu V (l + l') _ fun i W h hi => ?_).symm
      map_smul' := fun c l => (hu V (c • l) _ fun i W h hi => ?_).symm }, rfl⟩⟩,
        fun i => Subtype.ext (funext fun V => funext fun l => ?_),
          fun z hz => Subtype.ext (funext fun V => funext fun l => hu V l _ fun i W h hi => ?_)⟩
    · rw [(functionsSheaf S).restrict_restrict]
      exact hy V l i W _ hi
    · obtain ⟨f, hf⟩ := (x i).2.2 ⟨W, hi⟩
      refine (map_add _ _ _).trans
        ((congrArg₂ (· + ·) (hy V l i W h hi) (hy V l' i W h hi)).trans ?_)
      rw [← hf, map_add, map_add]
    · obtain ⟨f, hf⟩ := (x i).2.2 ⟨W, hi⟩
      refine (map_smul _ c _).trans ((congrArg (c • ·) (hy V l i W h hi)).trans ?_)
      rw [← hf, map_smul, map_smul]
    · have h := hy ⟨V.1, V.2.trans (le_iSup U i)⟩ l i V.1 le_rfl V.2
      rw [(functionsSheaf S).restrict_refl] at h
      exact h
    · exact (z.2.1 V ⟨W, h.trans V.2⟩ h l).trans
        (congrFun (congrFun (congrArg Subtype.val (hz i)) ⟨W, hi⟩) (l.restrict h))
  isInducing_restrict {κ} U := by
    have hc : Continuous fun (y : L.values (iSup U)) (i : κ) => restrictValues (le_iSup U i) y :=
      continuous_pi fun i => L.continuous_restrictValues _
    refine ⟨le_antisymm hc.le_induced (continuous_id_iff_le.1 ?_)⟩
    let := TopologicalSpace.induced (fun (y : L.values (iSup U)) (i : κ) =>
      restrictValues (le_iSup U i) y) inferInstance
    refine continuous_induced_rng.2 (continuous_pi fun V => continuous_pi fun l => ?_)
    refine (functionsSheaf S).continuous_of_near fun s hs => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (V.2 hs)
    refine ⟨V.1 ⊓ U i, inf_le_left, ⟨hs, hi⟩, Continuous.congr (((L.continuous_values
      ⟨_, inf_le_right⟩ (l.restrict inf_le_left)).comp (continuous_apply i)).comp
        continuous_induced_dom) fun y => ?_⟩
    exact (y.2.1 V ⟨V.1 ⊓ U i, inf_le_left.trans V.2⟩ inf_le_left l).symm

variable {L}

/-- The composite of a function with values in the local system with a flat linear form. -/
def value (h : V ≤ U) : L.FlatForm V →ₗ[ℝ] L.sheaf.sections U →ₗ[ℝ] (functionsSheaf S).sections V :=
  LinearMap.mk₂ ℝ (fun l x => x.1 ⟨V, h⟩ l)
    (fun l l' x => by
      obtain ⟨f, hf⟩ := x.2.2 ⟨V, h⟩
      rw [← hf, map_add])
    (fun c l x => by
      obtain ⟨f, hf⟩ := x.2.2 ⟨V, h⟩
      rw [← hf, map_smul]) (fun _ _ _ => rfl) fun _ _ _ => rfl

theorem continuous_value (h : V ≤ U) (l : L.FlatForm V) : Continuous (value h l) :=
  L.continuous_values ⟨V, h⟩ l

theorem ext_value {x y : L.sheaf.sections U}
    (h : ∀ (V : Opens S.space) (h : V ≤ U) (l : L.FlatForm V), value h l x = value h l y) : x = y :=
  Subtype.ext (funext fun V => funext fun l => h V.1 V.2 l)

theorem value_smul (h : V ≤ U) (l : L.FlatForm V) (a : S.functions U) (x : L.sheaf.sections U) :
    value h l (a • x) = S.restrict h a • value h l x :=
  rfl

theorem restrict_value (h : V ≤ U) (h' : W ≤ V) (l : L.FlatForm V) (x : L.sheaf.sections U) :
    (functionsSheaf S).restrict h' (value h l x) = value (h'.trans h) (l.restrict h') x :=
  x.2.1 ⟨V, h⟩ ⟨W, h'.trans h⟩ h' l

variable (L) in
/-- A flat section as a function with values in the local system. -/
def flat : L.FlatSection U →ₗ[ℝ] L.sheaf.sections U where
  toFun e := ⟨fun V l => locallyConstant V.1 (pairing l (e.restrict V.2)),
    fun _ _ h _ => restrict_locallyConstant h _, fun V =>
      ⟨(locallyConstant V.1).comp (pairing.flip (e.restrict V.2)), rfl⟩⟩
  map_add' e e' := Subtype.ext (funext fun V => funext fun l =>
    ((locallyConstant V.1).comp ((pairing l).comp (FlatSection.restrict V.2))).map_add e e')
  map_smul' c e := Subtype.ext (funext fun V => funext fun l =>
    ((locallyConstant V.1).comp ((pairing l).comp (FlatSection.restrict V.2))).map_smul c e)

theorem restrict_flat (h : U ≤ V) (e : L.FlatSection V) :
    L.sheaf.restrict h (L.flat e) = L.flat (e.restrict h) :=
  rfl

theorem parity_flat (e : L.FlatSection U) : L.sheaf.parity U (L.flat e) = L.flat e.flip :=
  ext_value fun _ _ _ => parity_locallyConstant _

end FurtherNotions.LocalSystem

end

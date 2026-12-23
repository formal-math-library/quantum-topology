/-
Open subsets of supermanifolds, as supermanifolds.
-/
import Canon.Supergeometry.Supermanifold

/-!
# Open parts of a supermanifold

An open subset of the reduced space of a supermanifold carries the functions of the supermanifold
and is a supermanifold of the same dimension. Global functions glue from the members of an open
cover.

## Main definitions

* `FurtherNotions.Superfamily.openPart S O`: the supermanifold on the open subset `O` of `S`.
* `FurtherNotions.Superfamily.inclusion S O`: its inclusion.
* `FurtherNotions.Superfamily.openPartMap h`: the inclusion of a smaller open part into a larger one.

## Main results

* `FurtherNotions.Superfamily.existsUnique_glue`: functions on the members of an open cover that
  agree on the overlaps come from exactly one function.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherNotions.Superfamily

/-- An open subset of an open subset, as a subset of the whole space. -/
def spread {α : Type u} [TopologicalSpace α] {O : Opens α} (U : Opens O) : Opens α :=
  ⟨Subtype.val '' (U : Set O), O.2.isOpenMap_subtype_val _ U.2⟩

/-- A larger open subset of an open subset is a larger subset of the whole space. -/
theorem spread_mono {α : Type u} [TopologicalSpace α] {O : Opens α} {U V : Opens O} (h : U ≤ V) :
    spread U ≤ spread V :=
  Set.image_mono h

/-- A point lies in an open subset of `O`, as a subset of the whole space, exactly when it lies in
`O` and there in this subset. -/
theorem mem_spread {α : Type u} [TopologicalSpace α] {O : Opens α} {U : Opens O} {x : α} :
    x ∈ spread U ↔ ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ U :=
  ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩⟩

variable (S : Supermanifold.{u}) (O : Opens S.space)

/-- Functions on equal open sets. -/
def functionsEquiv {U V : Opens S.space} (h : U = V) : S.functions U ≃ₐ[ℝ] S.functions V :=
  AlgEquiv.ofAlgHom (S.restrict h.ge).toAlgHom (S.restrict h.le).toAlgHom
    (AlgHom.ext fun a => (S.restrict_restrict h.ge h.le a).trans (S.restrict_refl V a))
    (AlgHom.ext fun a => (S.restrict_restrict h.le h.ge a).trans (S.restrict_refl U a))

/-- The supermanifold on an open subset of the reduced space. -/
def openPart : Supermanifold.{u} where
  space := O
  evenDim := S.evenDim
  oddDim := S.oddDim
  functions U := S.functions (spread U)
  constants := Algebra.ofId ℝ _
  restrict h := S.restrict (spread_mono h)
  restrict_refl U a := S.restrict_refl (spread U) a
  restrict_restrict h h' a := S.restrict_restrict (spread_mono h) (spread_mono h') a
  glue U s hs := by
    have hinf : ∀ i j, spread (U i) ⊓ spread (U j) = spread (U i ⊓ U j) := fun i j => by
      ext x
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨hx, hi⟩ := mem_spread.1 h
        obtain ⟨_, hj⟩ := mem_spread.1 h'
        exact mem_spread.2 ⟨hx, hi, hj⟩
      · intro h
        obtain ⟨hx, hi, hj⟩ := mem_spread.1 h
        exact ⟨mem_spread.2 ⟨hx, hi⟩, mem_spread.2 ⟨hx, hj⟩⟩
    have hsup : (⨆ i, spread (U i)) = spread (iSup U) := by
      ext x
      constructor
      · intro h
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h
        exact spread_mono (le_iSup U i) hi
      · intro h
        obtain ⟨hx, hm⟩ := mem_spread.1 h
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hm
        exact Opens.mem_iSup.2 ⟨i, mem_spread.2 ⟨hx, hi⟩⟩
    obtain ⟨a, ha, hu⟩ := S.glue (fun i => spread (U i)) s fun i j => by
      have h := congrArg (S.restrict (hinf i j).le) (hs i j)
      rwa [S.restrict_restrict, S.restrict_restrict] at h
    refine ⟨S.restrict hsup.ge a, fun i => ?_, fun b hb => ?_⟩
    · rw [S.restrict_restrict]
      exact ha i
    · have h := hu (S.restrict hsup.le b) fun i => by
        rw [S.restrict_restrict]
        exact hb i
      rw [← h, S.restrict_restrict, S.restrict_refl]
  locallyTrivial x := by
    obtain ⟨U, W, e, hx, φ, hc, hφ, hφ'⟩ := S.locallyTrivial x.1
    let U' : Opens O := ⟨{y | y.1 ∈ U}, U.2.preimage continuous_subtype_val⟩
    let W' : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
      ⟨Subtype.val '' ((fun w => (e.symm w).1) ⁻¹' (O : Set S.space)),
        W.2.isOpenMap_subtype_val _ (O.2.preimage (continuous_subtype_val.comp e.symm.continuous))⟩
    have hW : W' ≤ W := by
      rintro _ ⟨w, -, rfl⟩
      exact w.2
    have hmem : ∀ y : U', (e ⟨y.1.1, y.2⟩).1 ∈ W' := fun y => by
      refine ⟨e ⟨y.1.1, y.2⟩, ?_, rfl⟩
      change (e.symm (e ⟨y.1.1, y.2⟩)).1 ∈ O
      rw [e.symm_apply_apply]
      exact y.1.2
    have hO : ∀ w : W', (e.symm ⟨w.1, hW w.2⟩).1 ∈ O := by
      rintro ⟨_, w, hw, rfl⟩
      exact hw
    let e' : U' ≃ₜ W' :=
      { toFun := fun y => ⟨(e ⟨y.1.1, y.2⟩).1, hmem y⟩
        invFun := fun w => ⟨⟨(e.symm ⟨w.1, hW w.2⟩).1, hO w⟩, (e.symm ⟨w.1, hW w.2⟩).2⟩
        left_inv := fun y => Subtype.ext (Subtype.ext
          (show (e.symm (e ⟨y.1.1, y.2⟩)).1 = y.1.1 by rw [e.symm_apply_apply]))
        right_inv := fun w => Subtype.ext
          (show (e (e.symm ⟨w.1, hW w.2⟩)).1 = w.1 by rw [e.apply_symm_apply])
        continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.comp (e.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _).subtype_mk _ }
    have hpre : ∀ V, V ≤ W' →
        spread (Supermanifold.chartPreimage e' V) = Supermanifold.chartPreimage e V :=
      fun V hV => by
      ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨⟨z.1.1, z.2⟩, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hz' : z.1 ∈ O := by
          have h := hO ⟨(e z).1, hV hz⟩
          have ez : e.symm ⟨(e z).1, hW (hV hz)⟩ = z := e.symm_apply_apply z
          rwa [ez] at h
        exact ⟨⟨z.1, hz'⟩, ⟨⟨⟨z.1, hz'⟩, z.2⟩, hz, rfl⟩, rfl⟩
    refine ⟨U', W', e', hx,
      fun V h => (functionsEquiv S (hpre V h)).toRingEquiv.trans (φ V (h.trans hW)),
      fun V h c => ?_, fun V h a => ?_, fun V V' h h' a y => ?_⟩
    · refine (congrArg (φ V (h.trans hW)) ?_).trans (hc V (h.trans hW) c)
      exact ((congrArg (functionsEquiv S (hpre V h)) (AlgHom.commutes _ c)).trans
        (AlgEquiv.commutes _ c)).trans (((S.restrict _).toAlgHom.comp S.constants).commutes c).symm
    · change (φ V _ (S.restrict (hpre V h).ge ((S.functions _).parity a))).1 = _
      exact (congrArg (fun b => (φ V (h.trans hW) b).1)
        ((S.restrict (hpre V h).ge).map_parity a)).trans (hφ V (h.trans hW) _)
    · change (φ V _ (S.restrict (hpre V (h.trans h')).ge (S.restrict _ a))).1 y =
        (φ V' _ (S.restrict (hpre V' h').ge a)).1 _
      rw [← hφ' V V' h (h'.trans hW), S.restrict_restrict, S.restrict_restrict]

/-- The inclusion of an open part. -/
def inclusion : Supermanifold.Hom (openPart S O) S where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  pullback V := S.restrict (by
    rintro _ ⟨y, hy, rfl⟩
    exact hy : spread (Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ V : Opens O) ≤ V)
  pullback_restrict h a := (S.restrict_restrict _ h a).trans (S.restrict_restrict _ _ a).symm

variable {S O}

/-- The inclusion of a smaller open part into a larger one. -/
def openPartMap {V : Opens S.space} (h : V ≤ O) :
    Supermanifold.Hom (openPart S V) (openPart S O) where
  toContinuousMap := ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩
  pullback U := S.restrict (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y.1, h y.2⟩, hy, rfl⟩ : spread (Opens.comap
      (⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(V, O)) U) ≤ spread U)
  pullback_restrict h a := (S.restrict_restrict _ _ a).trans (S.restrict_restrict _ _ a).symm

/-- The members of an open set, as the spread of the whole open part. -/
theorem spread_top : spread (⊤ : Opens O) = O := by
  ext x
  exact ⟨fun h => (mem_spread.1 h).1, fun h => mem_spread.2 ⟨h, trivial⟩⟩

/-- A global function, restricted to an open part. -/
theorem inclusion_onGlobal (a : S.functions ⊤) :
    (inclusion S O).onGlobal a = S.restrict (le_top : spread (⊤ : Opens O) ≤ ⊤) a :=
  S.restrict_restrict _ _ a

/-- A function on an open part, restricted to a smaller one. -/
theorem openPartMap_onGlobal {V : Opens S.space} (h : V ≤ O) (a : (openPart S O).functions ⊤) :
    (openPartMap h).onGlobal a =
      S.restrict (spread_top.le.trans (h.trans spread_top.ge) :
        spread (⊤ : Opens V) ≤ spread (⊤ : Opens O)) a :=
  S.restrict_restrict _ _ a

/-- Functions on an open set are equal when they are equal near each of its points. -/
theorem eq_of_locally {W : Opens S.space} {a b : S.functions W}
    (h : ∀ x ∈ W, ∃ (V : Opens S.space) (hV : V ≤ W), x ∈ V ∧
      S.restrict hV a = S.restrict hV b) : a = b := by
  choose V hV hx hab using h
  have hW : W = ⨆ x : W, V x.1 x.2 :=
    le_antisymm (fun x hxW => Opens.mem_iSup.2 ⟨⟨x, hxW⟩, hx x hxW⟩) (iSup_le fun x => hV _ _)
  obtain ⟨c, -, hc⟩ := S.glue (fun x : W => V x.1 x.2) (fun x => S.restrict (hV _ _) a)
    fun x y => by rw [S.restrict_restrict, S.restrict_restrict]
  have ha : S.restrict hW.ge a = c := hc _ fun x => by rw [S.restrict_restrict]
  have hb : S.restrict hW.ge b = c := hc _ fun x => by
    rw [S.restrict_restrict]
    exact (hab _ _).symm
  have key := congrArg (S.restrict hW.le) (ha.trans hb.symm)
  rwa [S.restrict_restrict, S.restrict_restrict, S.restrict_refl, S.restrict_refl] at key

/-- Global functions are equal when they are equal on the members of an open cover. -/
theorem ext_inclusion {ι : Type*} (O : ι → Opens S.space) (hO : ∀ x, ∃ i, x ∈ O i)
    {a b : S.functions ⊤}
    (h : ∀ i, (inclusion S (O i)).onGlobal a = (inclusion S (O i)).onGlobal b) : a = b := by
  refine eq_of_locally fun x _ => ?_
  obtain ⟨i, hi⟩ := hO x
  exact ⟨_, le_top, spread_top.ge hi,
    (inclusion_onGlobal a).symm.trans ((h i).trans (inclusion_onGlobal b))⟩

/-- **Functions glue**: functions on the members of an open cover that agree near every point of
the overlaps come from exactly one function. -/
theorem existsUnique_glue {ι : Type u} (O : ι → Opens S.space) (hO : ∀ x, ∃ i, x ∈ O i)
    (v : ∀ i, (openPart S (O i)).functions ⊤)
    (hv : ∀ i j x, x ∈ O i → x ∈ O j → ∃ (V : Opens S.space) (hi : V ≤ O i) (hj : V ≤ O j),
      x ∈ V ∧ (openPartMap hi).onGlobal (v i) = (openPartMap hj).onGlobal (v j)) :
    ∃! a : S.functions ⊤, ∀ i, (inclusion S (O i)).onGlobal a = v i := by
  have hT : (⨆ i, spread (⊤ : Opens (O i))) = ⊤ := top_unique fun x _ => by
    obtain ⟨i, hi⟩ := hO x
    exact Opens.mem_iSup.2 ⟨i, spread_top.ge hi⟩
  obtain ⟨a, ha, hu⟩ := S.glue (fun i => spread (⊤ : Opens (O i))) v fun i j => by
    refine eq_of_locally fun x hx => ?_
    obtain ⟨V, hi, hj, hxV, h⟩ := hv i j x (spread_top.le hx.1) (spread_top.le hx.2)
    refine ⟨V, le_inf (hi.trans spread_top.ge) (hj.trans spread_top.ge), hxV, ?_⟩
    rw [openPartMap_onGlobal, openPartMap_onGlobal] at h
    have key := (S.restrict_restrict _ _ _).symm.trans
      ((congrArg (S.restrict (spread_top (O := V)).ge) h).trans (S.restrict_restrict _ _ _))
    exact (S.restrict_restrict _ _ _).trans (key.trans (S.restrict_restrict _ _ _).symm)
  refine ⟨S.restrict hT.ge a, fun i => ?_, fun b hb => ?_⟩
  · rw [inclusion_onGlobal, S.restrict_restrict]
    exact ha i
  · have h := hu (S.restrict hT.le b) fun i => by
      rw [S.restrict_restrict, ← hb i, inclusion_onGlobal]
    rw [← h, S.restrict_restrict, S.restrict_refl]

end FurtherNotions.Superfamily

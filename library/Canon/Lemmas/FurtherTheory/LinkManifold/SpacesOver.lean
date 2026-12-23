/-
Locally compact spaces with a map to a space, and maps with a homotopy.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.Spaces

/-!
# Locally compact spaces over a space

A morphism of spaces with maps to a space `L` is a continuous map with a homotopy from the map of
the source to that of the target, followed along the map.  The homotopy has a length at each point
and is constant from then on, so that homotopies can be joined.

## Main definitions

* `FurtherTheory.OverLink.LCOver L`: the topological category of locally compact spaces over `L`.
* `FurtherTheory.OverLink.LCOver.forget`: the functor that forgets the maps and the homotopies.
-/

open CategoryTheory Topology Simplicial InfinityCat InfinityCat.OperadicNerve
open scoped NNReal

noncomputable section

namespace FurtherTheory.OverLink

variable {L : Type} [TopologicalSpace L]

variable (L) in
/-- A locally compact space with a map to `L`. -/
structure LCOver : Type 1 where
  /-- The space. -/
  space : LCSpace
  /-- The map to `L`. -/
  toBase : C(space.carrier, L)

namespace LCOver

/-- A continuous map with a homotopy from the map of the source to that of the target, followed
along the map. -/
def Hom (M N : LCOver L) : Type :=
  {f : C(M.space.carrier, N.space.carrier) × C(M.space.carrier, ℝ≥0) ×
      C(ℝ≥0 × M.space.carrier, L) //
    (∀ p, f.2.2 (0, p) = M.toBase p) ∧ ∀ t p, f.2.1 p ≤ t → f.2.2 (t, p) = N.toBase (f.1 p)}

namespace Hom

variable {M N P Q : LCOver L}

/-- The map of spaces. -/
abbrev map (f : Hom M N) : C(M.space.carrier, N.space.carrier) := f.1.1

/-- The length of the homotopy at each point. -/
abbrev length (f : Hom M N) : C(M.space.carrier, ℝ≥0) := f.1.2.1

/-- The homotopy. -/
abbrev path (f : Hom M N) : C(ℝ≥0 × M.space.carrier, L) := f.1.2.2

/-- The homotopy begins at the map of the source. -/
theorem path_zero (f : Hom M N) : ∀ p, f.path (0, p) = M.toBase p := f.2.1

/-- From its length on, the homotopy is the map of the target. -/
theorem path_of_le (f : Hom M N) : ∀ t p, f.length p ≤ t → f.path (t, p) = N.toBase (f.map p) :=
  f.2.2

/-- Two morphisms with the same map, the same length and the same homotopy are equal. -/
@[ext]
theorem ext {f g : Hom M N} (h₁ : f.map = g.map) (h₂ : f.length = g.length)
    (h₃ : f.path = g.path) : f = g :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- A map that commutes with the maps to `L`, with the constant homotopy. -/
def ofStrict (e : C(M.space.carrier, N.space.carrier)) (h : ∀ p, N.toBase (e p) = M.toBase p) :
    Hom M N :=
  ⟨(e, 0, M.toBase.comp ⟨Prod.snd, continuous_snd⟩), fun _ => rfl, fun _ p _ => (h p).symm⟩

/-- The first homotopy followed by the second, taken along the first map. -/
def compFun (f : Hom M N) (g : Hom N P) (q : ℝ≥0 × M.space.carrier) : L :=
  if q.1 ≤ f.length q.2 then f.path q else g.path (q.1 - f.length q.2, f.map q.2)

/-- Once the first homotopy has ended, the composite homotopy is the second one. -/
theorem compFun_of_le (f : Hom M N) (g : Hom N P) {t : ℝ≥0} {p : M.space.carrier}
    (h : f.length p ≤ t) : compFun f g (t, p) = g.path (t - f.length p, f.map p) := by
  rcases h.eq_or_lt with h' | h'
  · simp [compFun, ← h', f.path_of_le _ p le_rfl, g.path_zero]
  · exact if_neg h'.not_ge

/-- The composite homotopy is continuous. -/
theorem continuous_compFun (f : Hom M N) (g : Hom N P) : Continuous (compFun f g) := by
  have hl : Continuous fun q : ℝ≥0 × M.space.carrier => f.length q.2 :=
    f.length.continuous.comp continuous_snd
  refine Continuous.if_le f.path.continuous (g.path.continuous.comp ((continuous_fst.sub hl).prodMk
    (f.map.continuous.comp continuous_snd))) continuous_fst hl fun q hq => ?_
  rw [hq, tsub_self, g.path_zero, ← f.path_of_le q.1 q.2 hq.ge]

/-- The composite: the maps are composed, the homotopies joined and the lengths added. -/
protected def comp (f : Hom M N) (g : Hom N P) : Hom M P :=
  ⟨(g.map.comp f.map, f.length + g.length.comp f.map, ⟨compFun f g, continuous_compFun f g⟩),
    fun p => (if_pos zero_le).trans (f.path_zero p), fun _ p h =>
      (compFun_of_le f g ((le_self_add).trans h)).trans
        (g.path_of_le _ (f.map p) (le_tsub_of_add_le_left h))⟩

/-- The homotopy of a composite is the first homotopy followed by the second. -/
theorem comp_path_apply (f : Hom M N) (g : Hom N P) (q) : (f.comp g).path q = compFun f g q := rfl

/-- The identity with the constant homotopy is neutral on the left. -/
theorem id_comp (f : Hom M N) : (ofStrict (.id M.space.carrier) fun _ => rfl).comp f = f := by
  refine Hom.ext rfl (zero_add _) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  exact (compFun_of_le _ _ zero_le).trans (congrArg (fun s => f.path (s, p)) (tsub_zero t))

/-- The identity with the constant homotopy is neutral on the right. -/
theorem comp_id (f : Hom M N) : f.comp (ofStrict (.id N.space.carrier) fun _ => rfl) = f := by
  refine Hom.ext rfl (add_zero _) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  by_cases h : t ≤ f.length p
  · exact if_pos h
  · exact (if_neg h).trans (f.path_of_le t p (le_of_not_ge h)).symm

/-- The composition of maps with homotopies is associative. -/
theorem comp_assoc (f : Hom M N) (g : Hom N P) (h : Hom P Q) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine Hom.ext rfl (add_assoc _ _ _) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  change compFun (f.comp g) h (t, p) = compFun f (g.comp h) (t, p)
  rcases le_total t (f.length p) with h₁ | h₁
  · have h₂ : t ≤ (f.comp g).length p := h₁.trans le_self_add
    simp [compFun, h₁, h₂, comp_path_apply]
  rw [compFun_of_le f _ h₁, comp_path_apply]
  rcases le_total t ((f.comp g).length p) with h₂ | h₂
  · rw [compFun, if_pos h₂, comp_path_apply, compFun_of_le f g h₁]
    exact (if_pos (tsub_le_iff_left.2 h₂)).symm
  · rw [compFun_of_le (f.comp g) h h₂,
      compFun_of_le g h (p := f.map p) (le_tsub_of_add_le_left h₂)]
    exact congrArg (fun s => h.path (s, _)) (tsub_add_eq_tsub_tsub _ _ _)

end Hom

instance instCategory : Category.{0} (LCOver L) where
  Hom := Hom
  id M := .ofStrict (.id M.space.carrier) fun _ => rfl
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

instance instTopologicalSpaceHom (M N : LCOver L) : TopologicalSpace (M ⟶ N) :=
  instTopologicalSpaceSubtype

/-- Composition is continuous in both morphisms. -/
theorem continuous_comp (M N P : LCOver L) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 := by
  have hf : Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hg : Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
  · exact ContinuousMap.continuous_comp'.comp (hf.fst.prodMk hg.fst)
  · exact hf.snd.fst.add (ContinuousMap.continuous_comp'.comp (hf.fst.prodMk hg.snd.fst))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hl : Continuous fun q : ((M ⟶ N) × (N ⟶ P)) × (ℝ≥0 × M.space.carrier) =>
        q.1.1.length q.2.2 :=
      continuous_eval.comp ((hf.snd.fst.comp continuous_fst).prodMk continuous_snd.snd)
    refine Continuous.if_le (continuous_eval.comp ((hf.snd.snd.comp continuous_fst).prodMk
      continuous_snd)) (continuous_eval.comp ((hg.snd.snd.comp continuous_fst).prodMk
        ((continuous_snd.fst.sub hl).prodMk (continuous_eval.comp
          ((hf.fst.comp continuous_fst).prodMk continuous_snd.snd))))) continuous_snd.fst hl
            fun q hq => ?_
    rw [hq, tsub_self, q.1.2.path_zero, ← q.1.1.path_of_le q.2.1 q.2.2 hq.ge]

variable (L) in
/-- The objects of the simplicial category of locally compact spaces over `L`. -/
abbrev Obj : Type 1 := Objects (LCOver.continuous_comp (L := L))

/-- The space over `L` of an object. -/
def Obj.over (M : Obj L) : LCOver L := M

end LCOver

end FurtherTheory.OverLink

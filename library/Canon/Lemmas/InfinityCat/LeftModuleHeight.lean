import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.Lemmas.SSet.NerveCocartesianEdge

/-!
# The map of `LM^⊗` that forgets the module, and the height of an object

The object `(⟨0⟩, ∅)` of `LM^⊗` receives one map from the module colour `m`; it is inert. The
height of an object is `0` when it has a module element and `1` otherwise; it does not decrease
along morphisms, so it is a map from the nerve of `LM^⊗` to `Δ[1]`, and it sends the edge of the
map `m → (⟨0⟩, ∅)` to the edge `0 → 1`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace CategoryTheory.LM

/-- The object `(⟨0⟩, ∅)` of `LM^⊗`. -/
def nil : LM := ⟨0, Fin.elim0⟩

/-- The map `m = (⟨1⟩, {1}) → (⟨0⟩, ∅)` of `LM^⊗`, which sends the module element to the base
point. -/
def forgetModule : LM.ofColor .m ⟶ nil :=
  ⟨⟨FinPointed.ofPartial fun _ => none, Fin.elim0, fun j => j.elim0, fun _ j => j.elim0⟩,
    fun j => j.elim0⟩

/-- The height of an object `(⟨n⟩, S)` of `LM^⊗`: `0` when `S` is not empty, `1` when it is. -/
def height (x : LM) : Fin 2 := if ∃ i, x.col i = .m then 0 else 1

/-- The object `m` of `LM^⊗` has height `0`. -/
theorem height_ofColor_m : height (LM.ofColor .m) = 0 :=
  if_pos ⟨(0 : Fin 1), rfl⟩

/-- The object `(⟨0⟩, ∅)` of `LM^⊗` has height `1`. -/
theorem height_nil : height nil = 1 :=
  if_neg fun ⟨i, _⟩ => i.elim0

/-- A fibre coloured for the output colour `m` contains an element of colour `m`. -/
theorem IsColoring.exists_col_m {I : Type} {X : I → LM.Color} {l : List I}
    (h : LM.IsColoring X .m l) : ∃ i, X i = .m := by
  obtain ⟨k, hk⟩ := h
  have hm : LM.Color.m ∈ l.map X := by
    rw [hk]
    simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true]
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hm
  exact ⟨i, hi⟩

/-- The height does not decrease along a morphism: a module element of the target has a module
element in its fibre. -/
theorem height_le {x y : LM} (f : x ⟶ y) : height x ≤ height y := by
  unfold height
  split_ifs with hx hy hy
  · exact le_rfl
  · exact Fin.zero_le _
  · obtain ⟨j, hj⟩ := hy
    exact absurd (IsColoring.exists_col_m ((f.coloring j).of_eq hj)) hx
  · exact le_rfl

/-- A morphism out of `m` whose map of pointed sets factors through `⟨0⟩` has empty fibres. -/
theorem fibre_eq_nil_of_comp {z : LM} (g : LM.ofColor .m ⟶ z)
    (w : FinPointed.of 0 ⟶ FinPointed.of z.n)
    (hw : forgetModule.toAss.toFinPointed ≫ w = g.toAss.toFinPointed) (j : Fin z.n) :
    g.toAss.fibre j = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
  have h := (g.toAss.mem_fibre i j).1 hi
  rw [← hw] at h
  exact absurd (w.hom.map_point.symm.trans h) (by simp only [reduceCtorEq, not_false_eq_true])

/-- The map `m → (⟨0⟩, ∅)` is coCartesian over `Fin_∗` in the sense of ordinary category theory:
a morphism out of `m` whose map of pointed sets factors through `⟨0⟩` factors through it in
exactly one way. -/
theorem forgetModule_isCoCartesian ⦃z : LM⦄ (g : LM.ofColor .m ⟶ z)
    (w : (LM.toAss ⋙ Ass.toFinPointed).obj nil ⟶ (LM.toAss ⋙ Ass.toFinPointed).obj z)
    (hw : (LM.toAss ⋙ Ass.toFinPointed).map forgetModule ≫ w =
      (LM.toAss ⋙ Ass.toFinPointed).map g) :
    ∃! h : nil ⟶ z, (LM.toAss ⋙ Ass.toFinPointed).map h = w ∧ forgetModule ≫ h = g := by
  have hnil := fibre_eq_nil_of_comp g w hw
  have hcol (j : Fin z.n) : LM.IsColoring nil.col (z.col j) [] := by
    obtain ⟨k, hk⟩ := g.coloring j
    rw [hnil j] at hk
    cases hz : z.col j
    · exact ⟨0, by simp only [List.map_nil, List.replicate_zero, reduceCtorEq, ↓reduceIte,
        List.append_nil]⟩
    · rw [hz] at hk
      simp only [List.map_nil, ↓reduceIte] at hk
      exact absurd (congrArg List.length hk) (by simp)
  refine ⟨⟨⟨w, fun _ => [], fun _ => List.nodup_nil, fun i _ => i.elim0⟩, hcol⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine LM.Hom.ext (Ass.Hom.ext hw (funext fun j => ?_))
    exact (hnil j).symm
  · rintro h ⟨hh, -⟩
    refine LM.Hom.ext (Ass.Hom.ext hh (funext fun j => ?_))
    exact List.eq_nil_iff_forall_not_mem.2 fun i _ => i.elim0

end CategoryTheory.LM

namespace SSet

/-- The height, as a map from the nerve of `LM^⊗` to `Δ[1]`. -/
def lmHeight : lmNerve.{u} ⟶ (Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun s => stdSimplex.objMk
    ⟨fun i => LM.height (s.down.obj i), fun _ _ hij => LM.height_le (s.down.map (homOfLE hij))⟩
  naturality _ _ _ := rfl

/-- The height sends the edge of the map `m → (⟨0⟩, ∅)` to the edge `0 → 1` of `Δ[1]`. -/
theorem lmHeight_app_forgetModule :
    lmHeight.{u}.app _ (lmEdge LM.forgetModule) = yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
  refine stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  · exact LM.height_ofColor_m
  · exact LM.height_nil

/-- A map `lift lmHeight G` sends the edge of `m → (⟨0⟩, ∅)` to the edge `(0 → 1, G(e))`. -/
theorem lift_lmHeight_app_forgetModule {X : SSet.{u}} (G : lmNerve.{u} ⟶ X) :
    (lift lmHeight G).app _ (lmEdge LM.forgetModule) =
      yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
        (yonedaEquiv.symm (G.app _ (lmEdge LM.forgetModule)))) := by
  have h : (lift lmHeight G).app _ (lmEdge LM.forgetModule) =
      yonedaEquiv (yonedaEquiv.symm (lmEdge LM.forgetModule) ≫ lift lmHeight G) := by
    rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  rw [h, comp_lift, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, lmHeight_app_forgetModule,
    Equiv.symm_apply_apply]

/-- The edge of the map `m → (⟨0⟩, ∅)` is inert in the nerve of `LM^⊗`. -/
theorem isInertOver_lmProj_forgetModule :
    IsInertOver lmProj.{u} (lmEdge LM.forgetModule) :=
  ⟨fun j => j.elim0,
    isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) LM.forgetModule
      LM.forgetModule_isCoCartesian⟩

end SSet

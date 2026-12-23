import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.Lemmas.InfinityCat.BMInert
import Canon.Lemmas.SSet.NerveCocartesianCancel

/-!
# Inert maps of `LM^⊗` and left module objects

A map of `LM^⊗` over an inert map of pointed sets is coCartesian over pointed sets
(`CategoryTheory.LM.isCoCartesian_of_inert`); so is, in the nerve, the image in `LM^⊗` of an
inert edge of `Assoc^⊗` (`SSet.isInertOver_lmProj_assToLM`). Hence, for every map
`q : C ⟶ LM^⊗` and every section of `q` that carries inert edges to inert edges, the value at
the image of an inert edge of `Assoc^⊗` is `q`-coCartesian
(`SSet.isCocartesianEdge_app_assToLM`): this is what makes the restriction of a left module
object to `Assoc^⊗` an algebra object, with no assumption on `q`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace CategoryTheory.LM

open SSet.BMInert in
/-- A morphism of `LM^⊗` over an inert map of `Fin_∗` is coCartesian over `Fin_∗`, in the sense of
ordinary category theory. -/
theorem isCoCartesian_of_inert {a b : LM} (f : a ⟶ b)
    (hf : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f))
    ⦃z : LM⦄ (g : a ⟶ z)
    (w : (LM.toAss ⋙ Ass.toFinPointed).obj b ⟶ (LM.toAss ⋙ Ass.toFinPointed).obj z)
    (hw : (LM.toAss ⋙ Ass.toFinPointed).map f ≫ w = (LM.toAss ⋙ Ass.toFinPointed).map g) :
    ∃! h : b ⟶ z, (LM.toAss ⋙ Ass.toFinPointed).map h = w ∧ f ≫ h = g := by
  have hinj (i i' : Fin a.n) (j : Fin b.n) (h : f.toAss.toFun i = some j)
      (h' : f.toAss.toFun i' = some j) : i = i' := by
    obtain ⟨i₀, -, hu⟩ := hf j
    exact Option.some_injective _ ((hu (some i) h).trans (hu (some i') h').symm)
  have hsing (j : Fin b.n) : ∃ i, f.toAss.fibre j = [i] ∧ f.toAss.toFun i = some j ∧
      b.col j = a.col i := by
    obtain ⟨i₀, hi₀, -⟩ := hf j
    change Option (Fin a.n) at i₀
    cases i₀ with
    | none =>
      exact absurd (f.toAss.toFinPointed.hom.map_point.symm.trans hi₀)
        (by simp only [reduceCtorEq, not_false_eq_true])
    | some i =>
      have hfib : f.toAss.fibre j = [i] :=
        eq_singleton_of_nodup (f.toAss.nodup j) i fun x =>
          ⟨fun hx => hinj x i j ((f.toAss.mem_fibre x j).1 hx) hi₀,
            fun hx => hx ▸ (f.toAss.mem_fibre i j).2 hi₀⟩
      refine ⟨i, hfib, hi₀, ?_⟩
      obtain ⟨k, hk⟩ := f.coloring j
      rw [hfib] at hk
      rcases k with _ | _ | k <;> cases hb : b.col j <;>
        simp_all [List.replicate_succ, List.replicate_zero]
  have hgw (i : Fin a.n) : g.toAss.toFun i = w.hom.toFun (f.toAss.toFun i) :=
    (congrArg (fun φ : FinPointed.of a.n ⟶ FinPointed.of z.n => φ.hom.toFun (some i)) hw).symm
  have hmem (k : Fin z.n) (i : Fin a.n) (hi : i ∈ g.toAss.fibre k) :
      ∃ j, f.toAss.toFun i = some j ∧ f.toAss.fibre j = [i] ∧ b.col j = a.col i ∧
        w.hom.toFun (some j) = some k := by
    have h1 : w.hom.toFun (f.toAss.toFun i) = some k :=
      (hgw i).symm.trans ((g.toAss.mem_fibre i k).1 hi)
    cases hfi : f.toAss.toFun i with
    | none =>
      rw [hfi] at h1
      exact absurd (w.hom.map_point.symm.trans h1) (by simp only [reduceCtorEq, not_false_eq_true])
    | some j =>
      obtain ⟨i', h2, h3, h4⟩ := hsing j
      obtain rfl := hinj i i' j hfi h3
      exact ⟨j, rfl, h2, h4, by rwa [hfi] at h1⟩
  refine ⟨⟨⟨w, fun k => (g.toAss.fibre k).filterMap f.toAss.toFun, fun k =>
      (g.toAss.nodup k).filterMap fun i i' j h h' =>
        hinj i i' j (Option.mem_def.1 h) (Option.mem_def.1 h'), fun j k => ?_⟩, fun k => ?_⟩,
    ⟨rfl, ?_⟩, ?_⟩
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨i, hi, hij⟩
      obtain ⟨j', h1, -, -, h5⟩ := hmem k i hi
      obtain rfl := Option.some_injective _ (hij.symm.trans h1)
      exact h5
    · intro h
      obtain ⟨i, -, h3, -⟩ := hsing j
      refine ⟨i, (g.toAss.mem_fibre i k).2 ((hgw i).trans ?_), h3⟩
      rw [h3]
      exact h
  · obtain ⟨m, hm⟩ := g.coloring k
    refine ⟨m, ?_⟩
    rw [map_filterMap_eq_map f.toAss.toFun b.col a.col (g.toAss.fibre k) fun i hi => by
      obtain ⟨j, h1, -, h4, -⟩ := hmem k i hi
      exact ⟨j, h1, h4⟩]
    exact hm
  · refine LM.Hom.ext (Ass.Hom.ext hw (funext fun k => ?_))
    exact flatMap_filterMap_eq f.toAss.toFun f.toAss.fibre (g.toAss.fibre k) fun i hi => by
      obtain ⟨j, h1, h2, -⟩ := hmem k i hi
      exact ⟨j, h1, h2⟩
  · rintro h ⟨hh, hfh⟩
    refine LM.Hom.ext (Ass.Hom.ext hh (funext fun k => ?_))
    have hk : g.toAss.fibre k = (h.toAss.fibre k).flatMap f.toAss.fibre := by
      rw [← hfh]
      rfl
    change h.toAss.fibre k = (g.toAss.fibre k).filterMap f.toAss.toFun
    rw [hk]
    exact (filterMap_flatMap_eq f.toAss.toFun f.toAss.fibre (h.toAss.fibre k) fun j _ => by
      obtain ⟨i, h2, h3, -⟩ := hsing j
      exact ⟨i, h2, h3⟩).symm

end CategoryTheory.LM

namespace SSet

/-- The image in `LM^⊗` of an inert edge of `Assoc^⊗` is inert. -/
theorem isInertOver_lmProj_assToLM {e : assNerve.{u} _⦋1⦌} (he : IsInertOver assProj e) :
    IsInertOver lmProj (assToLM.app _ e) := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine ⟨he.1, ?_⟩
  have h : (assToLM.{u}).app (op ⦋1⦌) (assEdge f) = lmEdge (Ass.toLM.map f) :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  erw [h]
  exact isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) _
    (LM.isCoCartesian_of_inert _ he.1)

/-- A section `s` of `q : C ⟶ LM^⊗` that carries inert edges to inert edges sends the image of
an inert edge of `Assoc^⊗` to a `q`-coCartesian edge, for every map `q`. -/
theorem isCocartesianEdge_app_assToLM {C : SSet.{u}} (q : C ⟶ lmNerve.{u})
    (s : lmNerve.{u} ⟶ C) (hs : s ≫ q = 𝟙 _)
    (hinert : ∀ e, IsInertOver lmProj e → IsInertOver (q ≫ lmProj) (s.app _ e))
    {e : assNerve.{u} _⦋1⦌} (he : IsInertOver assProj e) :
    IsCocartesianEdge q (s.app _ (assToLM.app _ e)) := by
  have hi := hinert _ (isInertOver_lmProj_assToLM he)
  have hq : q.app _ (s.app _ (assToLM.app _ e)) = assToLM.app _ e :=
    congrArg (fun φ => φ.app _ (assToLM.app _ e)) hs
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_of_comp_uliftFunctor_nerveMap q (LM.toAss ⋙ Ass.toFinPointed)
    (Ass.toLM.map f) (LM.isCoCartesian_of_inert _ he.1)
    (hq.trans (congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))))
    hi.2

end SSet

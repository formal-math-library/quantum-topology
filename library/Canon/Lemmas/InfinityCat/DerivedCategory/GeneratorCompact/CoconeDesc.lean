import Canon.Lemmas.InfinityCat.DerivedCategory.Edges
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramCocone

/-!
# Chain maps out of a universal apex

A cocone on a diagram of chain complexes in the differential graded nerve factors through a
universal one by exactly one chain map between the apexes.

## Main results

* `InfinityCat.DGNerve.TopCocone.IsUniversal.exists_desc`,
  `InfinityCat.DGNerve.TopCocone.IsUniversal.chainMap_ext`
-/

universe v u

open CategoryTheory Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex DerivedRectification

variable {A : Type u} [Category.{v} A] [Abelian A] {K : SSet.{max u v}}
  {q : K ⟶ dgNerve ℤ (ChainComplex A ℤ)} {T V : ChainComplex A ℤ} {c : TopCocone q T}
  {P : Set (ChainComplex A ℤ)}

/-- Two cocones on a diagram have the same first vertices. -/
theorem TopCocone.obj_zero_congr (c : TopCocone q T) (c' : TopCocone q V) {a : ℕ} (κ : K _⦋a⦌) :
    (c.simplex κ).obj 0 = (c'.simplex κ).obj 0 :=
  congrFun (congrArg Simplex.obj ((c.map_castSucc κ).trans (c'.map_castSucc κ).symm)) 0

/-- Chain maps out of a universal apex are determined by their composites with the legs. -/
theorem TopCocone.IsUniversal.chainMap_ext (hc : c.IsUniversal P) (hV : V ∈ P)
    {φ ψ : reindexUp A T ⟶ reindexUp A V}
    (h : ∀ (a : ℕ) (κ : K _⦋a⦌),
      comp (k := ℤ) 0 (a : ℤ) (a : ℤ) (zero_add _) (Cochain.ofHom φ : Cochain _ _ 0) (c.leg κ) =
        comp (k := ℤ) 0 (a : ℤ) (a : ℤ) (zero_add _) (Cochain.ofHom ψ : Cochain _ _ 0) (c.leg κ)) :
    φ = ψ := by
  refine Cochain.ofHom_injective (sub_eq_zero.1 (hc.eq_zero hV 0 _ fun a κ n hn => ?_))
  obtain rfl : n = (a : ℤ) := by omega
  erw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact h a κ

/-- **A cocone factors through a universal one by a chain map.** -/
theorem TopCocone.IsUniversal.exists_desc (hc : c.IsUniversal P) (hV : V ∈ P)
    (c' : TopCocone q V) : ∃ φ : reindexUp A T ⟶ reindexUp A V, ∀ (a : ℕ) (κ : K _⦋a⦌),
      HEq (comp (k := ℤ) 0 (a : ℤ) (a : ℤ) (zero_add _) (Cochain.ofHom φ : Cochain _ _ 0) (c.leg κ))
        (c'.leg κ) := by
  let v : Simplex ℤ (ChainComplex A ℤ) 0 := (nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (ZeroCycles.mk V))
  have hl : ∀ (a : ℕ) (κ : K _⦋a⦌), (c'.simplex κ : Simplex ℤ (ChainComplex A ℤ) (a + 0 + 1)).map
      (joinLeft a 0) = q.app (op ⦋a⦌) κ := fun a κ => c'.map_castSucc κ
  obtain ⟨y, hy₀, hy₁, hy⟩ := hc.exists_tail (n := 0) v (fun j => by fin_cases j; exact hV)
    (fun a κ => c'.simplex κ) hl (fun a κ => simplex_zero_ext (funext fun i => by
      fin_cases i
      exact (congrArg (c'.simplex κ).obj (Fin.ext (by simp [joinRight]))).trans (c'.last κ)))
    fun {a b} f κ => (c'.map_extendLast f κ).symm.trans (congrArg (c'.simplex κ).map
      (OrderHom.ext _ _ (funext fun w => by
        show (if h : (w : ℕ) < b + 1 then (f ⟨w, h⟩).castSucc else Fin.last (a + 1)) =
          if h : (w : ℕ) < b + 1 then joinLeft a 0 (f ⟨w, h⟩) else
            joinRight a 0 (OrderHom.id ⟨w - (b + 1), by omega⟩)
        split_ifs with hw
        · rfl
        · exact Fin.ext (show a + 1 = a + 1 + ((w : ℕ) - (b + 1)) by omega))))
  have hy' : y.obj (0 : Fin 1).succ = V := congrFun (congrArg Simplex.obj hy₁) 0
  obtain ⟨φ, rfl⟩ := exists_eq_chainEdge y hy₀ hy'
  refine ⟨φ, fun a κ => ?_⟩
  have hlast : (c'.simplex κ : Simplex ℤ (ChainComplex A ℤ) (a + 0 + 1)).obj (joinRight a 0 0) = V :=
    (congrArg (c'.simplex κ).obj (Fin.ext (by simp [joinRight]))).trans (c'.last κ)
  have h := valueAt_of_isThrough (hy a κ) hy₀ (m := 0) 0 Fin.elim0
    ⟨Fin.zero_lt_one, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩ hy'
    ((obj_joinLeft (c := c) (n := 0) (hl a κ) 0).trans rfl) hlast
  refine HEq.trans (comp_heq rfl rfl rfl rfl (by simp) _ _ ?_ HEq.rfl)
    ((heq_of_eq h.symm).trans ?_)
  · refine ((valueAt_heq _ _ _ _).trans ?_).symm
    refine (rawValue_heq rfl rfl rfl rfl fun t => t.elim0).trans
      (heq_of_eq ((rawValue_eq _ isChain_zero_one).trans (chainEdge_f φ)))
  · refine (valueAt_heq _ _ _ _).trans (HEq.trans ?_ (valueAt_heq _ _ _ _).symm)
    have key : ∀ (m m' : ℕ) (_ : m = m') (i j j' : Fin (a + 1 + 1)) (_ : j = j')
        (d : Fin m → Fin (a + 1 + 1)) (d' : Fin m' → Fin (a + 1 + 1)),
        (∀ (t : Fin m) (t' : Fin m'), (t : ℕ) = (t' : ℕ) → d t = d' t') →
          HEq ((c'.simplex κ).rawValue m i j d) ((c'.simplex κ).rawValue m' i j' d') := by
      rintro m _ rfl i j _ rfl d d' hd
      obtain rfl : d = d' := funext fun t => hd t t rfl
      rfl
    exact key _ _ (zero_add a) _ _ _ (Fin.ext (by simp [joinRight])) _ _ fun t t' ht =>
      Fin.ext (by simp [fullTuple, splitChain, joinLeft, midChain, ht]; rfl)

end InfinityCat.DGNerve

end

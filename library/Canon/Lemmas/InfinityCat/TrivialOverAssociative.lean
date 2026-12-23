import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.Lemmas.InfinityCat.FinPointedArrowsFibration

/-!
# The trivial ∞-operad over the associative one

An inert map of finite pointed sets has one-point fibres, so it has exactly one lift to `Assoc^⊗`.
This gives a map `Triv^⊗ → Assoc^⊗` of ∞-operads. It has no lift of the multiplication
`⟨2⟩ → ⟨1⟩`, so it is no coCartesian fibration.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace CategoryTheory.Ass

open scoped Classical in
/-- The map of `Assoc^⊗` over an inert map of `Fin∗`. -/
def ofInert {m n : FinPointed} (f : m ⟶ n) : Ass.Hom m n where
  toFinPointed := f
  fibre j := (List.finRange m).filter fun i => decide (f.hom.toFun (some i) = some j)
  nodup _ := (List.nodup_finRange m).filter _
  mem_fibre i j := by simp

/-- Two maps of `Assoc^⊗` over one inert map are equal. -/
theorem hom_ext_of_inert {m n : Assoc} {f g : m ⟶ n} (hf : FinPointed.inert f.toFinPointed)
    (h : f.toFinPointed = g.toFinPointed) : f = g := by
  refine Ass.Hom.ext h (funext fun j => ?_)
  have mem : ∀ i, i ∈ f.fibre j ↔ i ∈ g.fibre j := fun i => by
    rw [f.mem_fibre, g.mem_fibre, h]
  have hp : (f.fibre j).Perm (g.fibre j) :=
    (List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 mem
  obtain ⟨i₀, hi₀, huniq⟩ := hf j
  cases i₀ with
  | none => exact absurd (f.toFinPointed.hom.map_point.symm.trans hi₀) (by simp)
  | some i₀ =>
    have hs : f.fibre j = [i₀] := by
      refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (f.nodup j)
        (List.nodup_singleton _)).2 fun i => ?_)
      rw [f.mem_fibre, List.mem_singleton]
      exact ⟨fun hi => Option.some_injective _ (huniq _ hi), fun hi => hi ▸ hi₀⟩
    rw [hs] at hp ⊢
    exact (List.perm_singleton.1 hp.symm).symm

/-- The lift to `Assoc^⊗` of a string of inert maps. -/
def liftInert {k : ℕ} (F : ComposableArrows FinPointed k)
    (hF : ∀ i j (h : i ≤ j), FinPointed.inert (F.map (homOfLE h))) : ComposableArrows Assoc k where
  obj i := (show Assoc from F.obj i)
  map h := ofInert (F.map h)
  map_id i := hom_ext_of_inert (hF i i le_rfl) (F.map_id i)
  map_comp {i _ l} f g := hom_ext_of_inert (hF i l (f.le.trans g.le)) (F.map_comp f g)

end CategoryTheory.Ass

namespace SSet

/-- `Triv^⊗ → Assoc^⊗`. -/
def trivToAss : (arrowsSubcomplex.{u} FinPointed.inert : SSet.{u}) ⟶ assNerve.{u} where
  app _ := TypeCat.ofHom fun s => ULift.up (Ass.liftInert s.1.down s.2)
  naturality _ _ _ := rfl

/-- `Triv^⊗ → Assoc^⊗` lies over `N(Fin∗)`. -/
theorem trivToAss_comp_assProj :
    trivToAss.{u} ≫ assProj = (arrowsSubcomplex.{u} FinPointed.inert).ι := rfl

/-- `Triv^⊗ → Assoc^⊗` carries inert edges to inert edges. -/
theorem isInertOver_trivToAss (e : (arrowsSubcomplex.{u} FinPointed.inert : SSet.{u}) _⦋1⦌)
    (he : IsInertOver (trivToAss ≫ assProj) e) : IsInertOver assProj (trivToAss.app _ e) :=
  ⟨he.1, AssCocartesian.isCocartesianEdge_assProj _ he.1⟩

/-- The multiplication `⟨2⟩ → ⟨1⟩` has no lift to `Triv^⊗`. -/
theorem not_isCocartesianFibration_trivToAss : ¬ IsCocartesianFibration trivToAss.{u} := by
  rintro ⟨-, h⟩
  let x : (arrowsSubcomplex.{u} FinPointed.inert : SSet.{u}) _⦋0⦌ :=
    ⟨ULift.up (ComposableArrows.mk₀ (FinPointed.of 2)),
      arrowsSubcomplex.vertex_mem FinPointed.inert_id _⟩
  obtain ⟨e, -, he, -⟩ := h x (assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide)))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have hmem : assProj.app _ (assEdge.{u} (Ass.ofOrdering (m := 2) [0, 1] (by decide))) ∈
      (arrowsSubcomplex FinPointed.inert).obj (op ⦋1⦌) := by
    rw [← he]
    exact e.2
  obtain ⟨i, -, hi⟩ := arrowsSubcomplex.hom_of_mem_one hmem (0 : Fin 1)
  have h0 := hi (some (0 : Fin 2)) rfl
  have h1 := hi (some (1 : Fin 2)) rfl
  exact absurd (h0.trans h1.symm) (by decide)

end SSet

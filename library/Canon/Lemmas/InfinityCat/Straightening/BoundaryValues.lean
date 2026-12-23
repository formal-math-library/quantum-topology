import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryValues
import Canon.Lemmas.InfinityCat.Straightening.PathValues

/-!
# Boundary transports over a simplex of the nerve of coCartesian fibrations

Transports on proper chains that follow a diagram `z` over `S` along paths determine transports
on the boundary of the chains out of `0`.  For a simplex of the nerve of coCartesian fibrations
these preserve coCartesian edges when the given transports do.

## Main definitions and results

* `InfinityCat.LeftStraighten.PartialSystem.AgreesAlong`,
  `InfinityCat.LeftStraighten.PartialSystem.boundaryMapAlong` with its values.
* `InfinityCat.Straightening.preservesCoCartesian_boundaryMapAlong`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityFoundations
open CoherentNerve (Chains)

namespace InfinityCat.LeftStraighten.PartialSystem

variable {S : SSet.{u}} {n : ℕ}

variable {B : SSet.{u}} {j : B ⟶ S ⊗ Δ[n + 1]} {e : Family B}
  {z : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 2)))) (Over S)}
  (p : PartialSystem j e fun i => z.obj ⟨⟨i⟩⟩)

/-- Transports on proper chains agree with `z` when along every proper chain of paths they are the
functions of `z`. -/
def AgreesAlong : Prop :=
  ∀ (a b : ULift.{u} (Fin (n + 2))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
    (x : (z.obj ⟨a⟩).left.obj d)
    (hs : (out.ofPath a b).app d s ∈ (out.proper a.down).obj d),
    p.app b.down (Straightening.pathValue z s x) (out.single b.down d) (out.single_mem_proper b.down d) =
      p.app a.down x ((out.ofPath a b).app d s) hs

variable {p} (hp : p.AgreesAlong) {d : SimplexCategoryᵒᵖ}

/-- The transport forced by `z` along a chain out of `0` through the vertex `c`. -/
noncomputable def valueAlong (p : PartialSystem j e fun i => z.obj ⟨⟨i⟩⟩)
    (x : (z.obj ⟨⟨0⟩⟩).left.obj d) (I : (out.{u} (0 : Fin (n + 2))).obj d) (c : Fin (n + 2))
    (h₀ : c ≠ 0) : e.total.obj d :=
  p.app c (Straightening.pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d I) x)
    ((out.above 0 c).app d I) (out.mem_proper_of_ne_zero h₀ _)

variable {x : (z.obj ⟨⟨0⟩⟩).left.obj d} {I : (out.{u} (0 : Fin (n + 2))).obj d}
  {c c' : Fin (n + 2)}

include hp in
/-- A proper chain through a vertex has the transport forced by `z` there. -/
theorem valueAlong_eq_app (h₀ : c ≠ 0) (hc : ∀ j, c ∈ out.mem I j)
    (hI : I ∈ (out.proper 0).obj d) : p.valueAlong x I c h₀ = p.app 0 x I hI := by
  refine p.split (Fin.zero_le c) x I hI _ hc _ ?_
  have hb := out.below_mem_proper (Fin.zero_le c) hI hc
  have heq := out.ofPath_toPath (Fin.zero_le c) I
  exact (hp ⟨0⟩ ⟨c⟩ d _ x (heq ▸ hb)).trans (p.app_congr x heq _ _)

include hp in
/-- Two shared vertices force the same transport. -/
theorem valueAlong_eq (hcc : c ≤ c') (h₀ : c ≠ 0) (h₀' : c' ≠ 0)
    (hc : ∀ j, c ∈ out.mem I j) (hc' : ∀ j, c' ∈ out.mem I j) :
    p.valueAlong x I c h₀ = p.valueAlong x I c' h₀' := by
  let y := Straightening.pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d I) x
  let J := (out.above 0 c).app d I
  have hy : Straightening.pathValue z ((out.toPath 0 c' ((Fin.zero_le c).trans hcc)).app d I) x =
      Straightening.pathValue z ((out.toPath c c' hcc).app d J) y := by
    rw [out.toPath_comp (Fin.zero_le c) hcc I hc, Straightening.pathValue_comp]
  have hJ : ∀ j, c' ∈ out.mem J j := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc' j, hcc⟩)
  have hmid : p.app c' (Straightening.pathValue z ((out.toPath c c' hcc).app d J) y) (out.single c' d)
      (out.single_mem_proper c' d) =
      p.app c y ((out.below c c' hcc).app d J)
        (out.below_mem_proper hcc (out.mem_proper_of_ne_zero h₀ J) hJ) :=
    (hp ⟨c⟩ ⟨c'⟩ d _ y (out.mem_proper_of_ne_zero h₀ _)).trans
      (p.app_congr y (out.ofPath_toPath hcc J) _ _)
  have h := p.split hcc y J (out.mem_proper_of_ne_zero h₀ J) _ hJ
    (out.mem_proper_of_ne_zero h₀' _) hmid
  refine h.symm.trans ?_
  rw [valueAlong]
  exact (p.app_congr _ (out.above_above hcc I) _ _).trans
    (congrArg (fun w => p.app c' w ((out.above 0 c').app d I)
      (out.mem_proper_of_ne_zero h₀' _)) hy.symm)

/-- The transport on the boundary of the chains out of `0`: the given one on proper chains, and
the one forced by `z` at each shared vertex. -/
def IsValueAlong (p : PartialSystem j e fun i => z.obj ⟨⟨i⟩⟩)
    (x : (z.obj ⟨⟨0⟩⟩).left.obj d) (I : (out.{u} (0 : Fin (n + 2))).obj d)
    (t : e.total.obj d) : Prop :=
  (∀ hI : I ∈ (out.proper 0).obj d, t = p.app 0 x I hI) ∧
    ∀ (c : Fin (n + 2)) (h₀ : c ≠ 0), (∀ j, c ∈ out.mem I j) → t = p.valueAlong x I c h₀

include hp in
/-- The transport on the boundary exists. -/
theorem exists_isValueAlong (hI : I ∈ (out.boundaryChains n).obj d) :
    ∃ t, p.IsValueAlong x I t := by
  by_cases h : I ∈ (out.proper 0).obj d
  · exact ⟨p.app 0 x I h, fun _ => rfl, fun c h₀ hc => (valueAlong_eq_app hp h₀ hc h).symm⟩
  · obtain ⟨c, h₀, hc⟩ := hI.resolve_left h
    refine ⟨p.valueAlong x I c h₀, fun h' => absurd h' h, fun c' h₀' hc' => ?_⟩
    rcases le_total c c' with hcc | hcc
    · exact valueAlong_eq hp hcc h₀ h₀' hc hc'
    · exact (valueAlong_eq hp hcc h₀' h₀ hc' hc).symm

/-- The transport on the boundary is unique. -/
theorem IsValueAlong.unique {t t' : e.total.obj d} (hI : I ∈ (out.boundaryChains n).obj d)
    (h : p.IsValueAlong x I t) (h' : p.IsValueAlong x I t') : t = t' := by
  obtain hI | ⟨c, h₀, hc⟩ := hI
  · exact (h.1 hI).trans (h'.1 hI).symm
  · exact (h.2 c h₀ hc).trans (h'.2 c h₀ hc).symm

/-- The transport forced at a vertex is natural. -/
theorem map_valueAlong (h₀ : c ≠ 0) {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    e.total.map θ (p.valueAlong x I c h₀) =
      p.valueAlong ((z.obj ⟨⟨0⟩⟩).left.map θ x) ((out.{u} (0 : Fin (n + 2))).map θ I) c
        h₀ := by
  refine (p.app_map c θ _ _ _).trans ?_
  have h₁ : (z.obj ⟨⟨c⟩⟩).left.map θ
      (Straightening.pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d I) x) =
      Straightening.pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d' ((out.{u} 0).map θ I))
        ((z.obj ⟨⟨0⟩⟩).left.map θ x) := by
    rw [Straightening.pathValue_map, NatTrans.naturality_apply]
  refine (congrArg (fun w => p.app c w _ _) h₁).trans ?_
  exact p.app_congr _ (NatTrans.naturality_apply (out.above.{u} 0 c) θ I).symm _ _

variable (p)

/-- The transport on the boundary of the chains out of `0`. -/
noncomputable def boundaryMapAlong :
    (z.obj ⟨⟨0⟩⟩).left ⊗ (out.boundaryChains.{u} n : SSet.{u}) ⟶ e.total where
  app _ := ↾fun t => (exists_isValueAlong hp (x := t.1) t.2.2).choose
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    obtain ⟨x, I, hI⟩ := t
    have ht := (exists_isValueAlong hp (x := x) hI).choose_spec
    have hI' := (out.boundaryChains n).map θ hI
    have ht' := (exists_isValueAlong hp (x := (z.obj ⟨⟨0⟩⟩).left.map θ x) hI').choose_spec
    change _ = e.total.map θ (exists_isValueAlong hp (x := x) hI).choose
    obtain h | ⟨c, h₀, hc⟩ := hI
    · refine (ht'.1 ((out.proper 0).map θ h)).trans ?_
      rw [ht.1 h, p.app_map]
    · refine (ht'.2 c h₀ fun j => hc _).trans ?_
      rw [ht.2 c h₀ hc, map_valueAlong]

/-- The transport on the boundary takes the forced values. -/
theorem isValueAlong_boundaryMapAlong (x : (z.obj ⟨⟨0⟩⟩).left.obj d)
    (I : (out.boundaryChains.{u} n : SSet.{u}).obj d) :
    p.IsValueAlong x I.1 ((p.boundaryMapAlong hp).app d (x, I)) :=
  (exists_isValueAlong hp I.2).choose_spec

/-- The transport on the boundary lies over the simplex and the largest elements of the chain. -/
theorem boundaryMapAlong_proj :
    p.boundaryMapAlong hp ≫ e.proj ≫ j =
      (z.obj ⟨⟨0⟩⟩).hom ⊗ₘ ((out.boundaryChains n).ι ≫ out.maxMap 0) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
  obtain ⟨x, I, hI⟩ := t
  have ht := p.isValueAlong_boundaryMapAlong hp x ⟨I, hI⟩
  change j.app d ((p.boundaryMapAlong hp).app d (x, ⟨I, hI⟩)).1 =
    ((z.obj ⟨⟨0⟩⟩).hom.app d x, (out.maxMap 0).app d I)
  obtain h | ⟨c, h₀, hc⟩ := hI
  · rw [ht.1 h, p.proj_app]
  · rw [ht.2 c h₀ hc, valueAlong, p.proj_app, out.maxMap_above I hc]
    exact Prod.ext (Straightening.hom_pathValue z _ x) rfl

end InfinityCat.LeftStraighten.PartialSystem

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

/-- The functions of a simplex of the nerve of coCartesian fibrations along edges of chains of
paths preserve coCartesian edges. -/
theorem isCoCartesianEdge_pathValue (z : (coCartesianFibrationCategory S).obj (op ⦋n⦌))
    {a b : ULift.{u} (Fin (n + 1))} (s : (Chains a b).obj (op ⦋1⦌))
    (x : ((overDiagram z).obj ⟨a⟩).left _⦋1⦌)
    (hx : IsCoCartesianEdge ((overDiagram z).obj ⟨a⟩).hom x) :
    IsCoCartesianEdge ((overDiagram z).obj ⟨b⟩).hom (pathValue (overDiagram z) s x) := by
  let z' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (coCartesianSubcategory S).Obj := z
  have h := (mem_coCartesianMappingSpace_iff (isCoCartesianFibration_overDiagram z b) _).1
    ((z'.map ⟨a⟩ ⟨b⟩).app (op ⦋1⦌) s).2
  have h' := h (x, stdSimplex.objEquiv.symm (𝟙 _)) (Or.inl hx)
  exact h'

/-- Boundary transports that follow a simplex of the nerve of coCartesian fibrations preserve
coCartesian edges when the transports on proper chains do. -/
theorem preservesCoCartesian_boundaryMapAlong {B : SSet.{u}} {j : B ⟶ S ⊗ Δ[n + 1]} {e : Family B}
    {z : (coCartesianFibrationCategory S).obj (op ⦋n + 1⦌)}
    (p : PartialSystem j e fun i => (overDiagram z).obj ⟨⟨i⟩⟩) (hp : p.AgreesAlong)
    (hpres : ∀ (i : Fin (n + 2)) (x : ((overDiagram z).obj ⟨⟨i⟩⟩).left _⦋1⦌)
      (I : (out.{u} i).obj (op ⦋1⦌)) (hI : I ∈ (out.proper i).obj (op ⦋1⦌)),
      IsCoCartesianEdge ((overDiagram z).obj ⟨⟨i⟩⟩).hom x →
        IsCoCartesianEdge e.proj (p.app i x I hI)) :
    PreservesCoCartesian ((overDiagram z).obj ⟨⟨0⟩⟩).hom e.proj (p.boundaryMapAlong hp) := by
  rintro ⟨x, I, hI⟩ hx
  have ht := p.isValueAlong_boundaryMapAlong hp x ⟨I, hI⟩
  obtain hI' | ⟨c, h₀, hc⟩ := hI
  · exact Eq.mpr (congrArg (IsCoCartesianEdge e.proj) (ht.1 hI')) (hpres 0 x I hI' hx)
  · exact Eq.mpr (congrArg (IsCoCartesianEdge e.proj) (ht.2 c h₀ hc))
      (hpres c _ _ _ (isCoCartesianEdge_pathValue z _ x hx))

end InfinityCat.Straightening

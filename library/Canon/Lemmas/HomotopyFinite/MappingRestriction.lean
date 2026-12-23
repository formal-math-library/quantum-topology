/-
Restriction maps of mapping spaces.
-/
import Canon.Lemmas.HomotopyFinite.PushPull
import Canon.Lemmas.Topology.Cofibred
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Restriction maps of mapping spaces

Precomposition with a closed embedding whose range is cofibred is a Serre fibration of mapping
spaces; the maps out of a compact space made of two closed pieces form the fibre product of the
maps out of the pieces; precomposition with homotopic maps gives homotopic maps, so that with a
homotopy equivalence gives a homotopy equivalence.

## Main results

* `HomotopyFinite.isSerreFibration_restrict`: restriction along a cofibred closed embedding.
* `HomotopyFinite.mappingSpaceFibreProduct`: maps out of a union of two pieces.
* `HomotopyFinite.restrictHomotopyEquiv`, `HomotopyFinite.mappingSpaceSum`.
-/

open DeltaGeneratedQuillen Topology
open ContinuousMap (compRightContinuousMap compRightContinuousMap_apply)
open scoped unitInterval ContinuousMap

noncomputable section

namespace HomotopyFinite

variable {A X T : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace T]

/-- **Restriction along a cofibred closed embedding has the homotopy lifting property** for every
space `Y`: it is a Hurewicz fibration. -/
theorem exists_lift_restrict [LocallyCompactSpace X] [LocallyCompactSpace A] (ι : C(A, X))
    (hι : IsEmbedding ι) (hA : Cofibred (Set.range ι)) {Y : Type*} [TopologicalSpace Y]
    (g : C(Y, C(X, T))) (H : C(Y × I, C(A, T))) (hH : ∀ y, H (y,
        0) = compRightContinuousMap T ι (g y)) :
    ∃ G : C(Y × I, C(X, T)), (∀ y, G (y, 0) = g y) ∧ (compRightContinuousMap T ι).comp G = H := by
  let S : Set (Y × X) := (Set.univ ×ˢ Set.range ι) ∪ (∅ ×ˢ Set.univ)
  have hS : Cofibred S := cofibred_empty.prod hA
  have hmem : ∀ z : S, z.1.2 ∈ Set.range ι := fun z => by
    rcases z.2 with h | h
    exacts [h.2, h.1.elim]
  let π : C(S, A) := ⟨fun z => hι.toHomeomorph.symm ⟨z.1.2, hmem z⟩,
    hι.toHomeomorph.symm.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
  have hπ : ∀ z : S, ι (π z) = z.1.2 := fun z =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨z.1.2, hmem z⟩)
  obtain ⟨G, hG0, hGS, -⟩ := hS.exists_extension (ContinuousMap.uncurry g)
    ⟨fun q => ContinuousMap.uncurry H ((q.1.1.1, q.2), π q.1),
      (ContinuousMap.uncurry H).continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd).prodMk (π.continuous.comp continuous_fst))⟩
    (fun z => by
      show H (z.1.1, 0) (π z) = g z.1.1 z.1.2
      rw [hH, compRightContinuousMap_apply, ContinuousMap.comp_apply, hπ])
  let G' : C(Y × I, C(X, T)) := (G.comp ⟨fun q => ((q.1.1, q.2), q.1.2), by fun_prop⟩).curry
  refine ⟨G', fun c => ContinuousMap.ext fun x => hG0 (c, x),
    ContinuousMap.ext fun q => ContinuousMap.ext fun a => ?_⟩
  have ha : ((q.1, ι a) : Y × X) ∈ S := Or.inl ⟨Set.mem_univ _, a, rfl⟩
  refine (hGS ⟨_, ha⟩ q.2).trans ?_
  show H (q.1, q.2) (π ⟨_, ha⟩) = H q a
  rw [show π ⟨_, ha⟩ = a from hι.injective (hπ _)]

/-- **Restriction along a cofibred closed embedding is a Serre fibration.** -/
theorem isSerreFibration_restrict [LocallyCompactSpace X] [LocallyCompactSpace A] (ι : C(A, X))
    (hι : IsEmbedding ι) (hA : Cofibred (Set.range ι)) :
    IsSerreFibration (compRightContinuousMap T ι) :=
  fun _ g H hH => exists_lift_restrict ι hι hA g H hH

/-- The projection of a product is a Serre fibration. -/
theorem isSerreFibration_fst {Y : Type*} [TopologicalSpace Y] :
    IsSerreFibration (ContinuousMap.fst : C(X × Y, X)) := fun _ g H hH =>
  ⟨H.prodMk (ContinuousMap.snd.comp (g.comp ContinuousMap.fst)),
    fun c => Prod.ext (hH c) rfl, rfl⟩

/-- The second projection of a product is a Serre fibration. -/
theorem isSerreFibration_snd {Y : Type*} [TopologicalSpace Y] :
    IsSerreFibration (ContinuousMap.snd : C(X × Y, Y)) := fun _ g H hH =>
  ⟨(ContinuousMap.fst.comp (g.comp ContinuousMap.fst)).prodMk H,
    fun c => Prod.ext rfl (hH c), rfl⟩

/-- A homeomorphism is a Serre fibration. -/
theorem isSerreFibration_homeomorph (e : X ≃ₜ A) : IsSerreFibration (e : C(X, A)) := fun _ g H hH =>
  ⟨(e.symm : C(A, X)).comp H, fun c => by simp [hH c],
    ContinuousMap.ext fun q => e.apply_symm_apply (H q)⟩

/-- Evaluation of a pair of maps on a disjoint union is continuous. -/
theorem continuous_eval_sum {Z P Q : Type*} [TopologicalSpace Z] [TopologicalSpace P]
    [TopologicalSpace Q] [LocallyCompactSpace P] [LocallyCompactSpace Q] {f : Z → C(P, T)}
    {g : Z → C(Q, T)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun w : Z × (P ⊕ Q) => Sum.elim (f w.1) (g w.1) w.2 := by
  have h₁ : Continuous fun w : Z × P => f w.1 w.2 :=
    continuous_eval.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous fun w : Z × Q => g w.1 w.2 :=
    continuous_eval.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  refine ((h₁.sumElim h₂).comp Homeomorph.prodSumDistrib.continuous).congr ?_
  rintro ⟨z, v | v⟩ <;> rfl

/-! ### Pieces -/

section Pieces

variable {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  [CompactSpace P] [CompactSpace Q] [T2Space P] [T2Space Q] [T2Space X]

/-- Maps out of a compact space `X` covered by two compact pieces `P`, `Q` that meet in `R`: they
are the pairs of maps out of the pieces with the same restrictions to `R`. -/
def mappingSpaceFibreProduct (T : Type*) [TopologicalSpace T] (jP : C(P, X)) (jQ : C(Q, X))
    (iP : C(R, P)) (iQ : C(R, Q)) (hRPQ : jP.comp iP = jQ.comp iQ)
    (hex : ∀ (f : C(P, T)) (g : C(Q, T)), g.comp iQ = f.comp iP →
      ∃ F : C(X, T), F.comp jP = f ∧ F.comp jQ = g)
    (hcov : Set.range jP ∪ Set.range jQ = Set.univ) :
    C(X, T) ≃ₜ {z : C(Q, T) × C(P,
        T) // compRightContinuousMap T iQ z.1 = compRightContinuousMap T iP z.2} where
  toFun F := ⟨(F.comp jQ, F.comp jP),
    (congrArg F.comp hRPQ).symm⟩
  invFun z := (hex z.1.2 z.1.1 z.2).choose
  left_inv F := by
    have h := (hex (F.comp jP) (F.comp jQ) (congrArg F.comp hRPQ).symm).choose_spec
    refine ContinuousMap.ext fun x => ?_
    rcases (hcov.symm ▸ Set.mem_univ x : x ∈ Set.range jP ∪ Set.range jQ) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [DFunLike.congr_fun h.1 w, DFunLike.congr_fun h.2 w]
  right_inv z := by
    have h := (hex z.1.2 z.1.1 z.2).choose_spec
    exact Subtype.ext (Prod.ext h.2 h.1)
  continuous_toFun :=
    ((jQ.continuous_precomp).prodMk jP.continuous_precomp).subtype_mk _
  continuous_invFun := by
    let q : P ⊕ Q → X := Sum.elim jP jQ
    have hq : Continuous q := jP.continuous.sumElim jQ.continuous
    have hqs : Function.Surjective q := fun x => by
      rcases (hcov.symm ▸ Set.mem_univ x : x ∈ Set.range jP ∪ Set.range jQ) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      exacts [⟨Sum.inl w, rfl⟩, ⟨Sum.inr w, rfl⟩]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    let Z := {z : C(Q, T) × C(P,
        T) // compRightContinuousMap T iQ z.1 = compRightContinuousMap T iP z.2}
    have hquot : IsQuotientMap (Prod.map (id : Z → Z) q) :=
      (isProperMap_id.prodMap hq.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap hq) (Function.surjective_id.prodMap hqs)
    rw [hquot.continuous_iff]
    refine Continuous.congr (continuous_eval_sum
      (f := fun z : Z => z.1.2) (g := fun z : Z => z.1.1)
      (continuous_snd.comp continuous_subtype_val) (continuous_fst.comp continuous_subtype_val)) ?_
    · rintro ⟨z, v | v⟩
      · exact (DFunLike.congr_fun (hex z.1.2 z.1.1 z.2).choose_spec.1 v).symm
      · exact (DFunLike.congr_fun (hex z.1.2 z.1.1 z.2).choose_spec.2 v).symm

end Pieces

/-! ### Homotopies of restrictions -/

/-- A homotopy of maps gives a homotopy of the restrictions along them. -/
def restrictHomotopy [LocallyCompactSpace X] [LocallyCompactSpace A] (T : Type*)
    [TopologicalSpace T] {ι κ : C(A, X)} (H : ι.Homotopy κ) :
    (compRightContinuousMap T ι).Homotopy (compRightContinuousMap T κ) where
  toContinuousMap := (ContinuousMap.comp (⟨fun q : C(X, T) × X => q.1 q.2, continuous_eval⟩)
    ⟨fun w : (I × C(X, T)) × A => (w.1.2, H (w.1.1, w.2)), by fun_prop⟩).curry
  map_zero_left f := ContinuousMap.ext fun a => congrArg f (H.apply_zero a)
  map_one_left f := ContinuousMap.ext fun a => congrArg f (H.apply_one a)

/-- Restriction along a homotopy equivalence is a homotopy equivalence of mapping spaces. -/
def restrictHomotopyEquiv [LocallyCompactSpace X] [LocallyCompactSpace A] (T : Type*)
    [TopologicalSpace T] (e : A ≃ₕ X) : C(X, T) ≃ₕ C(A, T) where
  toFun := compRightContinuousMap T e.toFun
  invFun := compRightContinuousMap T e.invFun
  left_inv := e.right_inv.map fun H => (restrictHomotopy T H).cast rfl rfl
  right_inv := e.left_inv.map fun H => (restrictHomotopy T H).cast rfl rfl

/-- Maps out of a disjoint union are pairs of maps. -/
def mappingSpaceSum (A X T : Type*) [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace T]
    [CompactSpace A] [CompactSpace X] [T2Space A] [T2Space X] :
    C(A ⊕ X, T) ≃ₜ C(A, T) × C(X, T) where
  toFun f := (f.comp ⟨Sum.inl, continuous_inl⟩, f.comp ⟨Sum.inr, continuous_inr⟩)
  invFun z := ⟨Sum.elim z.1 z.2, z.1.continuous.sumElim z.2.continuous⟩
  left_inv f := ContinuousMap.ext fun x => by cases x <;> rfl
  right_inv z := Prod.ext rfl rfl
  continuous_toFun := (ContinuousMap.continuous_precomp _).prodMk
      (ContinuousMap.continuous_precomp _)
  continuous_invFun := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_eval_sum continuous_fst continuous_snd)

end HomotopyFinite

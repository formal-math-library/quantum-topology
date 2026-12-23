/-
The minimal cut systems of a closed e-surface are the cut systems of Hatcher and Thurston.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Lemmas.FurtherNotions.CutComplex.ESurfaces
import Canon.Lemmas.FurtherNotions.CutComplex.MinimalSystems
import Canon.Lemmas.FurtherNotions.CutComplex.Proofs.SimpleMove
import Canon.Surface.CutSystem.MinimalGraph
import Canon.Surface.CutSystem.MoveGraph

/-!
# The complex of minimal cut systems of a closed e-surface

The minimal cut systems of a closed e-surface, the generalised S̄-moves between them and the
relations induced from all cut systems make the complex `Surface.CutSystem.moveGraph`.  A cut system
of Hatcher and Thurston is the set of the isotopy classes of the cuts.

## Main definition

* `FurtherNotions.CutComplex.minimalEquiv X hS`: the vertices.

## Main results

* `FurtherNotions.CutComplex.isSBarMove_minimalEquiv_iff`: the edges.
* `FurtherNotions.CutComplex.mem_cells_iff_contractible`: the two-cells.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CutComplex

open Surface FurtherTheory CutSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {g : ℕ}
  (X : ESurface I S) (hS : IsOfType S g 0 0)

variable {X} in
include hS in
/-- On a closed e-surface families of curves are one cut system when their classes are the same. -/
theorem mk_range_eq_mk_range_iff {c d : Fin g → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : ∀ i, IsSimpleClosedCurve (d i)) (hC : X.IsCutSystem (range c))
    (hD : X.IsCutSystem (range d)) :
    ESurface.CutSystem.mk _ hC = ESurface.CutSystem.mk _ hD ↔
      range (fun i => CurveClass.mk (c i) (hc i)) = range fun i => CurveClass.mk (d i) (hd i) := by
  constructor
  · suffices ∀ {a b : Fin g → Set S} (ha : ∀ i, IsSimpleClosedCurve (a i))
        (hb : ∀ i, IsSimpleClosedCurve (b i)) {hA : X.IsCutSystem (range a)}
        {hB : X.IsCutSystem (range b)}, ESurface.CutSystem.mk _ hA = .mk _ hB →
        range (fun i => CurveClass.mk (a i) (ha i)) ⊆ range fun i => CurveClass.mk (b i) (hb i) from
      fun h => (this hc hd h).antisymm (this hd hc h.symm)
    rintro a b ha hb hA hB h _ ⟨i, rfl⟩
    obtain ⟨k, hk, hab⟩ := exists_homeomorph_of_mk_eq h
    obtain ⟨j, hj⟩ := hab ▸ mem_image_of_mem _ (mem_range_self i)
    exact ⟨j, CurveClass.mk_eq_mk_iff.2 (hj ▸ (hk _).symm)⟩
  · intro h
    refine mk_eq_mk_of_isMinimal hS hC hD (isMinimal_range hS hC) (isMinimal_range hS hD) ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h ▸ mem_range_self i
    exact ⟨_, mem_range_self j, CurveClass.mk_eq_mk_iff.1 hj.symm⟩

/-- The cut systems of Hatcher and Thurston are the minimal cut systems of a closed e-surface, with
the same curves. -/
def minimalEquiv : CutSystem S g ≃ {s : X.CutSystem // s.IsMinimal} := by
  have hC : ∀ s : CutSystem S g, X.IsCutSystem (range s.exists_curves.choose) := fun s =>
    let ⟨hc, hd, hconn, _⟩ := s.exists_curves.choose_spec
    isCutSystem_range X hS hc hd hconn
  refine .ofBijective (fun s => ⟨.mk _ (hC s), isMinimal_range hS (hC s)⟩) ⟨fun s t h => ?_, ?_⟩
  · obtain ⟨hc, -, -, hs⟩ := s.exists_curves.choose_spec
    obtain ⟨hd, -, -, ht⟩ := t.exists_curves.choose_spec
    exact CutSystem.ext (hs.trans (((mk_range_eq_mk_range_iff hS hc hd _ _).1
      (congrArg Subtype.val h)).trans ht.symm))
  · rintro ⟨s, hs⟩
    obtain ⟨C, hC', rfl, -⟩ := id hs
    obtain ⟨c, rfl, hd, hconn⟩ := exists_eq_range_of_isMinimal hS hC' hs
    have hc := fun i => hC'.isSimpleClosedCurve _ (mem_range_self i)
    have hi := CurveSurgery.curveClass_injective hS hc hd hconn.isPreconnected
    let s : CutSystem S g := ⟨range fun i => CurveClass.mk (c i) (hc i), hS,
      by rw [← image_univ, ncard_image_of_injective _ hi, ncard_univ, Nat.card_fin],
      c, hc, hd, hconn, rfl⟩
    obtain ⟨hc', -, -, h⟩ := s.exists_curves.choose_spec
    exact ⟨s, Subtype.ext ((mk_range_eq_mk_range_iff hS hc' hc (hC s) hC').2 h.symm)⟩

/-- The curves of a cut system of Hatcher and Thurston are the cuts of its minimal cut system. -/
theorem minimalEquiv_eq_mk_iff {s : CutSystem S g} {c : Fin g → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hC : X.IsCutSystem (range c)) :
    (minimalEquiv X hS s).1 = ESurface.CutSystem.mk _ hC ↔
      s.curves = range fun i => CurveClass.mk (c i) (hc i) := by
  obtain ⟨hc', -, -, h⟩ := s.exists_curves.choose_spec
  exact (mk_range_eq_mk_range_iff hS hc' hc _ hC).trans ⟨h.trans, h.symm.trans⟩

/-- The edges are the generalised S̄-moves. -/
theorem isSBarMove_minimalEquiv_iff {s t : CutSystem S g} :
    CutGraph.IsSBarMove X (minimalEquiv X hS s).1 (minimalEquiv X hS t).1 ↔ s.IsSimpleMove t := by
  constructor
  · rintro ⟨C, hC, a, b, hD, ha, hx, hs, ht⟩
    obtain ⟨c, rfl, -, -⟩ := exists_eq_range_of_isMinimal hS hC (hs ▸ (minimalEquiv X hS s).2)
    obtain ⟨i, rfl⟩ := ha
    have hc := fun j => hC.isSimpleClosedCurve _ (mem_range_self j)
    have hs' := (minimalEquiv_eq_mk_iff X hS hc hC).1 hs.symm
    have hsi := injective_of_curves_eq hs'
    have hci : Injective c := fun j k h => hsi (by simp only [h])
    obtain ⟨d, rfl, hd⟩ : ∃ d : Fin g → Set S, d i = b ∧ ∀ j, j ≠ i → c j = d j :=
      ⟨update c i b, update_self .., fun j hj => (update_of_ne hj b c).symm⟩
    have hr := range_eq_insert hci hd
    have hdc : ∀ j, IsSimpleClosedCurve (d j) := fun j =>
      hD.isSimpleClosedCurve _ (hr ▸ mem_range_self j)
    have ht' := (minimalEquiv_eq_mk_iff X hS hdc (hr ▸ hD)).1
      (ht.symm.trans (by congr 1; exact hr.symm))
    exact CutSystem.isSimpleMove_iff_exists_curves.2
      ⟨c, d, hc, hdc, i, fun j k h => hC.pairwise_disjoint (mem_range_self j) (mem_range_self k)
        (hci.ne h), fun j k h => (hr ▸ hD).pairwise_disjoint (mem_range_self j) (mem_range_self k)
        fun e => h (injective_of_curves_eq ht' (by simp only [e])), hx, hd, hs', ht'⟩
  · intro h
    obtain ⟨c, d, hc, hd, i, hcd, hcc, hs, hdd, hdc, ht, hx, he⟩ := h.exists_curves
    have hC := isCutSystem_range X hS hc hcd hcc
    have hD := isCutSystem_range X hS hd hdd hdc
    have hci : Injective c := fun j k h => injective_of_curves_eq hs (by simp only [h])
    have hr := range_eq_insert hci he
    exact ⟨range c, hC, c i, d i, hr ▸ hD, mem_range_self i, hx,
      ((minimalEquiv_eq_mk_iff X hS hc hC).2 hs).symm,
      by rw [(minimalEquiv_eq_mk_iff X hS hd hD).2 ht]; congr 1; exact hr.symm⟩

/-- The two-cells are the closed paths that are contractible in the complex of all cut systems of
the e-surface. -/
theorem mem_cells_iff_contractible {s : CutSystem S g} {p : (CutSystem.moveGraph S g).Walk s s} :
    p ∈ (CutSystem.moveGraph S g).cells s ↔
      ∃ q : (fullComplex X).Walk (minimalEquiv X hS s).1 (minimalEquiv X hS s).1,
        q.support = p.support.map (fun u => (minimalEquiv X hS u).1) ∧
          SimpleGraph.WalkHomotopic (fullComplex X).cells q .nil := by
  have hr : ∀ C : Set (Set S), mapFamily (Homeomorph.refl S) C = C := fun C => by simp [mapFamily]
  have hcl : ∀ {c : Fin g → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i)),
      {a | ∃ d ∈ range c, ∃ hd, a = CurveClass.mk d hd} =
        range fun i => CurveClass.mk (c i) (hc i) :=
    fun {c} hc => by ext a; simp [hc, eq_comm]
  constructor
  · rintro ⟨_, _, Y, t, q, hq, hn⟩
    have key : ∀ {u : CutSystem S g} {v : Y.CutSystem}, IsMinimalWith u.curves v →
        mapSystem (Homeomorph.refl S) Y X v = (minimalEquiv X hS u).1 := by
      rintro u _ ⟨hmin, C, hC, rfl, hu⟩
      obtain ⟨c, rfl, -, -⟩ := exists_eq_range_of_isMinimal hS hC hmin
      have hc := fun i => hC.isSimpleClosedCurve _ (mem_range_self i)
      rw [(minimalEquiv_eq_mk_iff X hS hc (hr (range c) ▸ isCutSystem_map X hC)).2
        (hu.trans (hcl hc)), mapSystem_mk]
      congr 1
      exact hr _
    have hs : (q.map (mapHom (Homeomorph.refl S) Y X)).support =
        p.support.map fun u => (minimalEquiv X hS u).1 := by
      rw [SimpleGraph.Walk.support_map, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff]
      exact (hq.imp fun _ _ h => key h).flip
    have ht : mapHom (Homeomorph.refl S) Y X t = (minimalEquiv X hS s).1 := by
      rw [← SimpleGraph.Walk.cons_tail_support, ← p.cons_tail_support] at hs
      exact (List.cons.inj hs).1
    have hn' := contractible_map (f := Homeomorph.refl S) Y X hn
    revert hs hn'
    generalize q.map (mapHom (Homeomorph.refl S) Y X) = q'
    revert q'
    rw [ht]
    exact fun q' hs hn => ⟨q', hs, hn⟩
  · rintro ⟨q, hq, hn⟩
    obtain ⟨cs, hm, ⟨Y⟩⟩ := exists_eSurface_halfPlane hS
    refine ⟨cs, hm, Y, _, q.map (mapHom (Homeomorph.refl S) X Y), ?_, contractible_map X Y hn⟩
    rw [SimpleGraph.Walk.support_map, hq, List.map_map, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun u _ => ?_
    obtain ⟨c, hc, hd, hconn, hu⟩ := CutSystem.exists_curves u
    have hC := isCutSystem_range X hS hc hd hconn
    have hC' := isCutSystem_range Y hS hc hd hconn
    have h : mapHom (Homeomorph.refl S) X Y (minimalEquiv X hS u).1 = .mk _ hC' := by
      rw [(minimalEquiv_eq_mk_iff X hS hc hC).2 hu]
      refine (mapSystem_mk X Y hC).trans ?_
      congr 1
      exact hr _
    rw [comp_apply, h]
    exact ⟨isMinimal_range hS hC', _, hC', rfl, hu.trans (hcl hc).symm⟩

end FurtherNotions.CutComplex

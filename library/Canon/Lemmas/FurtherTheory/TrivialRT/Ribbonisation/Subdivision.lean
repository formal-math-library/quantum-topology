import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Base
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.RenamedNet
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarStep
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue

/-!
# Subdivisions of ribbonisations

The value of a bordism does not change when an edge inside it is divided by a new vertex.

## Main results

* `DefectTQFT.Decoration.stateSumMap_starEdge`: this for state sums.
* `DefectTQFT.Ribbonisation.value_starEdge`: and for the values of ribbonisations.
-/

universe u

open Finset FurtherTheory FurtherTheory.EulerRT

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

theorem StratifiedComplex.starEdge_mapLabel {n c : ℕ} {L L' : Fin (n + 1) → Type u}
    (f : ∀ i, L i → L' i) (K : StratifiedComplex L c) (p q w : ℕ) :
    (K.starEdge p q w).mapLabel f = (K.mapLabel f).starEdge p q w := by
  have h (s : Finset ℕ) : ((K.starEdge p q w).mapLabel f).label s =
      ((K.mapLabel f).starEdge p q w).label s := by
    simp only [starEdge, starLabel, mapLabel]
    split_ifs <;> rfl
  refine StratifiedComplex.ext (funext h) (funext fun s => if_congr ?_ rfl rfl)
  exact (isTop_mapLabel f).symm.trans (exists_congr fun x =>
    and_congr_left' (Eq.congr_left (h s)))

/-- The state sum does not change when an edge inside a bordism is divided. -/
theorem Decoration.stateSumMap_starEdge {M N : DefectObj (_root_.trivialRTData k)}
    {W V : Prebordism M N} (hW : W.IsDecorated) (hV : V.IsDecorated) {p q w : ℕ} (hpq : p ≠ q)
    (hw : w ∉ W.complex.vertices) (he : {p, q} ∈ W.complex.faces)
    (hends : {p, q} ∉ (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces)
    (hc : V.complex = W.complex.starEdge p q w) (hi : V.inMap = W.inMap) (ho : V.outMap = W.outMap)
    {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}
    (d : Decoration W.complex W.inMap W.outMap μ ν)
    (d' : Decoration V.complex V.inMap V.outMap μ ν) : d'.stateSumMap = d.stateSumMap := by
  classical
  obtain ⟨K, fi, fo⟩ := V
  obtain rfl : K = _ := hc
  obtain rfl : fi = _ := hi
  obtain rfl : fo = _ := ho
  refine LinearMap.ext fun g => funext fun b => finsum_congr fun a => congrArg (· * g a) ?_
  let E := bordismEnds W μ ν a b
  let V : Prebordism M N := ⟨W.complex.starEdge p q w, W.inMap, W.outMap⟩
  let E' := bordismEnds V μ ν a b
  let car (x : ℕ) : Finset ℕ := if x = w then {p, q} else {x}
  have hcar {x : ℕ} (hx : x ≠ w) : car x = {x} := if_neg hx
  have hcw : car w = {p, q} := if_pos rfl
  have hEE : E'.faces = E.faces := by
    ext s
    rw [mem_bordismEnds_faces hV.hasFacets, mem_bordismEnds_faces hW.hasFacets]
  have hwE {s : Finset ℕ} (hs : s ∈ E.faces) : w ∉ s := fun h => hw (mem_vertices_of_mem
    (hW.hasFacets.subset ((mem_bordismEnds_faces hW.hasFacets).1 hs)) h)
  have hbi {s : Finset ℕ} (hs : w ∉ s) : s.biUnion car = s :=
    (biUnion_congr rfl fun x hx => hcar fun h => hs (h ▸ hx)).trans biUnion_singleton_eq_self
  have hsub {s t : Finset ℕ} (hs : s ∈ E.faces) (ht : t ⊆ s) (ht' : t.Nonempty) : t ∈ E.faces := by
    rw [mem_bordismEnds_faces hW.hasFacets] at hs ⊢
    have key {O : DefectObj (_root_.trivialRTData k)} {f : ℕ → ℕ}
        (h : s ∈ (·.image f) '' O.complex.faces) : t ∈ (·.image f) '' O.complex.faces := by
      obtain ⟨r, hr, rfl⟩ := h
      obtain ⟨u, hu, rfl⟩ := subset_image_iff.1 ht
      exact ⟨u, O.complex.isSome_of_subset hr (coe_subset.1 hu) (image_nonempty.1 ht'), rfl⟩
    exact hs.imp key key
  have hE : ∀ s ∈ E.faces, ¬ W.complex.IsTop s := fun s hs ⟨x, hx, hc⟩ => by
    have := hW.hasFacets.card_le s ((mem_bordismEnds_faces hW.hasFacets).1 hs) x hx
    omega
  have hK : IsCarriedNet W.complex E car (d.1.stateSum W.inMap W.outMap a b) V.complex := by
    have h := (isCarriedNet_self hW hW.hasFacets d (a := a) (b := b)).map (f := id)
      (car' := car) (Set.injOn_id _) fun x hx => hcar fun h => hw (h ▸ hx)
    have h' := (congrArg (IsCarriedNet W.complex E car _) StratifiedComplex.map_id).mp h
    exact h'.starEdge hE hpq hw he (hcw.trans
      (by rw [hcar (ne_new_left hw he), hcar (ne_new_right hw he)]; rfl))
  have hself := isCarriedNet_self hV hV.hasFacets d' (a := a) (b := b)
  obtain ⟨c, hfit, hval⟩ := hK.exists_value
  have hEw {s : Finset ℕ} : s.biUnion car ∈ E.faces → w ∉ s := fun h hs => by
    have h₁ : {p, q} ∈ E.faces := hsub h (hcw ▸ subset_biUnion_of_mem car hs) (insert_nonempty _ _)
    exact hends ((mem_bordismEnds_faces hW.hasFacets).1 h₁)
  have hfaces (g : Finset ℕ → Finset ℕ) : (E'.pullback V.complex (fun x => {x}) g).faces =
      (E.pullback V.complex car g).faces := by
    ext s
    simp only [NetEnds.pullback, mem_filter, biUnion_singleton_eq_self, hEE]
    exact and_congr_right fun _ => ⟨fun h => (hbi (hwE h)).symm ▸ h, fun h => hbi (hEw h) ▸ h⟩
  have hpull {g : Finset ℕ → Finset ℕ} {s : Finset ℕ}
      (hs : s ∈ (E.pullback V.complex car g).faces) : w ∉ s := hEw (mem_filter.1 hs).2
  have hsum {v : ℕ} (hv : w ∉ ({v} : Finset ℕ)) : (car v).sum id = v := by
    rw [hcar fun h => hv (mem_singleton.2 h.symm), sum_singleton, id]
  have hnet : IsCarriedNet V.complex E' (fun x => {x}) (d.1.stateSum W.inMap W.outMap a b)
      V.complex := by
    refine ⟨hself.isCarried, hself.isOrientedBy, hself.hasFacets, hself.exists_segments, c,
      hfit.congr (hfaces id) fun e v _ hv s hs _ _ => ?_, fun anc hanc g hg => ?_⟩
    · exact congrArg₂ E.number ((sum_singleton _ _).trans (hsum (hpull hv)).symm)
        (biUnion_singleton_eq_self.trans (hbi (hpull hs)).symm)
    · have hg' : IsSegmentChoice E V.complex car g := fun ε hε h₂ => by
        obtain ⟨h, h', h''⟩ := hg ε (hEE ▸ hε) h₂
        rw [biUnion_singleton_eq_self] at h''
        exact ⟨h, h', h''.symm ▸ hbi (hwE hε)⟩
      refine (GraphChoices.netValue_congr _ (hfaces g) (fun τ s hs _ => ?_)
        fun e v _ hv => ?_).trans (hval anc hanc g hg')
      · simp only [NetEnds.pullback, biUnion_singleton_eq_self]
        rw [hbi (hpull hs)]
        rfl
      · exact congrArg E.point ((sum_singleton _ _).trans (hsum (hpull hv)).symm)
  obtain ⟨d'', hd⟩ := hnet.exists_decoration hV hV.hasFacets
  exact (congrFun₂ (Decoration.stateSum_eq hV d' d'') a b).trans hd

/-- **Subdivision.**  The value of a bordism does not change when an edge inside it is divided by a
new vertex. -/
theorem Ribbonisation.value_starEdge {X Y : DefectObj (eulerRTData k)} {W V : DefectBordism X Y}
    {p q w : ℕ} (hpq : p ≠ q) (hw : w ∉ W.complex.vertices) (he : {p, q} ∈ W.complex.faces)
    (hends : {p, q} ∉ ends X.complex Y.complex W.inMap W.outMap)
    (hc : V.complex = W.complex.starEdge p q w) (hi : V.inMap = W.inMap) (ho : V.outMap = W.outMap)
    {μ : EndFraming X.complex} {ν : EndFraming Y.complex}
    (d : Framing W.complex W.inMap W.outMap μ ν) (d' : Framing V.complex V.inMap V.outMap μ ν) :
    value d' = value d := by
  let h := TrivialRT.toPointed k
  refine LinearMap.ext fun g => ?_
  obtain ⟨g, rfl⟩ := (Equiv.arrowCongr (endColouring fixesStrata_higherLabel X.complex)
    (Equiv.refl k)).symm.surjective g
  let D := decoration (h.bordism W).isDecorated (framing fixesStrata_higherLabel d)
  let D' := decoration (h.bordism V).isDecorated (framing fixesStrata_higherLabel d')
  refine (value_comp d' D' g).trans (Eq.trans ?_ (value_comp d D g).symm)
  refine congrArg (· ∘ endColouring fixesStrata_higherLabel Y.complex) (LinearMap.congr_fun
    (Decoration.stateSumMap_starEdge (h.bordism W).isDecorated (h.bordism V).isDecorated hpq
      (fun hw' => hw ((vertices_mapLabel _ _).subset hw')) ((faces_mapLabel _ _).superset he)
        (fun he' => hends ?_)
          ((congrArg (StratifiedComplex.mapLabel _) hc).trans (starEdge_mapLabel _ _ _ _ _)) hi ho
            D D') g)
  exact he'.imp (fun ⟨s, hs, e⟩ => ⟨s, (faces_mapLabel _ _).subset hs, e⟩)
    fun ⟨s, hs, e⟩ => ⟨s, (faces_mapLabel _ _).subset hs, e⟩

end DefectTQFT

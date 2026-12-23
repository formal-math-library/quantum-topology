/-
Nice systems of curves on a closed surface by fingers alone.
-/
import Canon.Bridge.Proofs.Sutured.Nice.FingerMarks
import Canon.Bridge.Proofs.Sutured.Nice.LinePoke
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareNice
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.FingerAlgorithm

/-!
# Nice systems of curves by fingers

On the surface of a pointed diagram fingers of the upper circles across the lower ones make all
regions polygons, and further fingers leave only bigons and squares off the basepoints.  No
handleslide is needed: so the upper circles of a diagram are isotopic to those of a nice one.

## Main results

* `FurtherProofs.BorderedSphere.exists_isNice_of_fingers`: a nice system in each class of systems
  closed under fingers.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedSphere

open Canon.Floer.Heegaard CurveSystem
open Canon.Floer.Heegaard.CurveSystem.CurveFrame (tendsto_sgn_mul eventually_sgn_mul_pos)
open Sutured.Nice (LineMap swapMap)

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable (H : PointedHeegaardDiagram)

/-- The map of a system with all lower circles fixed and all upper ones free. -/
def freeMap {H : PointedHeegaardDiagram}
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (G : c.CurveFrame H.orientation) : LineMap :=
  ⟨G.toSquareMap, fun _ => True, fun _ => False⟩

/-- The maps of the systems of polygons in a class, up to renaming. -/
def IsModelled (Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop)
    (L : LineMap) : Prop :=
  ∃ c, Good c ∧ c.HasPolygonRegions H.orientation ∧
    ∃ G : c.CurveFrame H.orientation, Nonempty ((freeMap G).Iso L)

variable {H}
  {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}

/-- What is used of a system of curves of the diagram. -/
theorem finite_and_dense {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H') :
    Finite c.Region ∧ closure c.complement = univ ∧ (∀ i, c.base i ∈ c.complement) ∧
      Nonempty (c.CurveFrame H.orientation) := by
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, -⟩ := hc
  have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
      ∀ i, IsSliceCircle (d i) := fun d hd i => by
    obtain ⟨f, hf, hr⟩ := hd i
    exact hr ▸ isSliceCircle_range hf
  exact ⟨finite_region (slice _ hα) (slice _ hβ) ht hαd hβd,
    closure_complement (fun i => (hα i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
      fun i => (hβ i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩, hw, exists_frame ht hα hβ hαd hβd⟩

/-- The map of a system of polygons is covered across the lower circles alone. -/
theorem isCovered_swap {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H')
    (hp : c.HasPolygonRegions H.orientation) (G : c.CurveFrame H.orientation) :
    (swapMap G.toSquareMap).IsCovered := by
  obtain ⟨_, hdense, hw, -⟩ := finite_and_dense hc
  obtain ⟨-, -, -, -, -, -, -, hwβ, -⟩ := hc
  intro x
  by_contra hx
  obtain ⟨d, hd, hm⟩ := G.exists_based_dart false hdense (fun R _ => hp.isDisc R) hw
    (fun z hz => (hwβ z hz).exists) {d | ¬ ∃ k, (swapMap G.toSquareMap).Reach k d} ⟨x, hx⟩
    (fun a d hd ⟨k, hk⟩ => hd ⟨k, hk.face <| by
      cases a
      exacts [.inl (G.involutive_edgeStep false d).symm, .inr (G.involutive_edgeStep true d).symm]⟩)
    fun d hd ⟨k, hk⟩ => hd ⟨k + 1, by
      have h1 := hk.cross
      rwa [show (swapMap G.toSquareMap).fB (c.flipDart (!false) d) = d
        from G.toSquareMap.fA_fA d] at h1⟩
  exact hd ⟨0, .marked hm⟩

/-- The map of a system of polygons is covered across the upper circles alone. -/
theorem isCoveredAcross {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H')
    (hp : c.HasPolygonRegions H.orientation) (G : c.CurveFrame H.orientation) :
    (freeMap G).IsCoveredAcross := by
  obtain ⟨_, hdense, hw, -⟩ := finite_and_dense hc
  obtain ⟨-, -, -, -, -, -, hwα, -⟩ := hc
  intro x
  obtain ⟨k, hk⟩ := G.isCovered_toSquareMap hp hdense hw (fun z hz => (hwα z hz).exists) x
  refine ⟨k, ?_⟩
  induction hk with
  | marked hm => exact .marked hm
  | face _ hs ih => exact ih.face (.single hs)
  | cross _ ih => exact ih.crossB id

variable {Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop}
  (hgood : ∀ c, Good c → ∃ H', H.IsCurveChange c H')
  (hmove : ∀ c, Good c → ∀ χ : c.FingerChart H.orientation, ∃ d, Good d ∧ χ.IsFingered d)
include hgood hmove

/-- **A finger of a model** leads to a model. -/
theorem IsModelled.poke {L : LineMap} (hL : IsModelled H Good L) {t₀ a₀ : L.toMap.Dart}
    (hcan₀ : L.toMap.CanPush t₀ fun _ : Fin 1 => a₀) (hsf₀ : L.toMap.SameFace t₀ a₀) :
    IsModelled H Good (L.poke hcan₀) := by
  obtain ⟨c, hc, hpoly, G, ⟨g⟩⟩ := hL
  obtain ⟨H', hc'⟩ := hgood c hc
  obtain ⟨_, hdense, hw, -⟩ := finite_and_dense hc'
  set t := g.symm.toEquiv t₀
  set a := g.symm.toEquiv a₀
  have hcan := g.symm.canPush hcan₀
  have hsf : (freeMap G).toMap.SameFace t a := g.symm.sameFace hsf₀
  have key : ∀ b d, ∃ i u v, G.OnEdge b i u v d := fun b d => by
    obtain ⟨i, t₀, σ, v, hd⟩ := G.exists_dartAt b d
    obtain ⟨w, hw', hpos⟩ :=
      (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and
        (eventually_sgn_mul_pos σ)).exists
    exact ⟨i, _, v, hw' hpos⟩
  obtain ⟨i, u, v, ht⟩ := key false t
  obtain ⟨j, u', v', ha⟩ := key true a
  have hreg : dartRegion G.isTransverse a = dartRegion G.isTransverse t :=
    Sutured.Nice.dartRegion_eq_of_sameFace G hsf
  have hbase : ∀ l, c.base l ∉ c.regionSet (dartRegion G.isTransverse t) :=
    fun l hl => hcan.not_marked ⟨l, hl⟩
  obtain ⟨χ, u₁, u₂, hs, hu₁, hu₂, h0, h1, hv, hv'⟩ :=
    G.exists_fingerChart ht.1 ha.1 ht.dartRegion (hreg ▸ ha.dartRegion) hw
  obtain ⟨d, hd, hf⟩ := hmove c hc χ
  obtain ⟨H'', hd'⟩ := hgood d hd
  obtain ⟨-, -, -, ⟨F₀⟩⟩ := finite_and_dense hd'
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame G F₀ h0 h1 hv hv'
  obtain ⟨P⟩ := Sutured.Nice.nonempty_pokeIso FF hcan hf hw (hs ▸ hbase) (ht.congr hu₁)
    (ha.congr hu₂) (fun _ => True) (fun _ => False) (fun _ _ _ _ => Iff.rfl) fun _ _ => id
  exact ⟨d, hd, FF.hasPolygonRegions hf hpoly (CurveFrame.times_nonempty hpoly hdense), FF.frame,
    ⟨P.symm.trans (g.symm.poke hcan₀).symm⟩⟩

/-- What the algorithm needs holds for the maps of the systems of polygons. -/
theorem isFingerClass : BorderedNice.IsFingerClass (IsModelled H Good) where
  poke hL _ _ h hs _ := hL.poke hgood hmove h hs
  isCoveredAcross := fun ⟨c, hc, hp, G, ⟨g⟩⟩ =>
    g.isCoveredAcross (isCoveredAcross (hgood c hc).choose_spec hp G)
  isCovered_swap := fun ⟨c, hc, hp, G, ⟨g⟩⟩ =>
    g.swap.isCovered (isCovered_swap (hgood c hc).choose_spec hp G)
  fixedA := fun ⟨_, _, _, _, ⟨g⟩⟩ x => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
    exact (g.fixedA d).2 trivial
  fixedB_fB := fun ⟨_, _, _, _, ⟨g⟩⟩ x => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
    rw [g.fB, g.fixedB, g.fixedB]
    exact Iff.rfl
  fixedB_sB := fun ⟨_, _, _, _, ⟨g⟩⟩ x => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
    rw [g.sB, g.fixedB, g.fixedB]
    exact Iff.rfl
  side := fun ⟨_, _, _, _, ⟨g⟩⟩ x hx => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
    exact ((g.fixedB d).1 hx).elim

/-- **Nice systems by fingers.**  In a class of systems of curves on the surface of a pointed
diagram that is closed under fingers some system is nice. -/
theorem exists_isNice_of_fingers (hH : Good H.curves) :
    ∃ c, Good c ∧ c.IsNice H.orientation := by
  rcases Nat.eq_zero_or_pos (H.genus + H.numBasepoints - 1) with hm | hm
  · exact ⟨_, hH, PointedHeegaardDiagram.isNice_of_addBases (H.isNice_addBases_of_eq_zero hm _)⟩
  have hadd : ∀ c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints,
      c.addBases (Fin.elim0 : Fin 0 → H.surface) = c := fun c => by
    have h : Fin.append c.base (Fin.elim0 : Fin 0 → H.surface) = c.base := Fin.append_elim0 _
    rw [addBases, h]
    rfl
  obtain ⟨c, hc, hpoly⟩ := H.exists_hasPolygonRegions_of_fingers (Fin.elim0 : Fin 0 → H.surface)
    Good (fun c hc => ⟨fun i => i.elim0, hgood c hc⟩) (fun c hc => by
      rw [hadd]
      intro χ
      obtain ⟨d, hd, hf⟩ := hmove c hc χ
      exact ⟨d, hd, (hadd d).symm ▸ hf⟩) hm hH
  rw [hadd] at hpoly
  obtain ⟨-, -, -, ⟨G⟩⟩ := finite_and_dense (hgood c hc).choose_spec
  obtain ⟨L, ⟨d, hd, hp, G', ⟨g⟩⟩, hL⟩ := BorderedNice.exists_half_le_two
    (isFingerClass hgood hmove) (L := freeMap G) ⟨c, hc, hpoly, G, ⟨LineMap.Iso.refl _⟩⟩
  exact ⟨d, hd, G'.isNice_of_half_le_two hp fun x hx =>
    (g.half_eq x).symm.trans_le (hL (g.toEquiv x) (mt (g.marked x).1 hx))⟩

end FurtherProofs.BorderedSphere

end

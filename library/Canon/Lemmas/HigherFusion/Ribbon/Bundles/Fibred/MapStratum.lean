import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.LastStratum
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.PartialMaps

/-!
# Extension of a constructible bundle by a map to its last stratum

A framed map from an open part of the product of a family of manifolds with the cube to the unzip of
the last stratum of a bundle over the `n`-simplex extends this bundle to one over the
`(n + 1)`-simplex: the link maps of the new stratum are those of the last one after the map.  The
slide of the last direction leads to such a bundle.

## Main definitions

* `HigherFusion.FibredBundle.LastMap b E`: the framed maps from `E` to the last unzip.
* `HigherFusion.FibredBundle.TopStratum.ofMap g`: the new stratum.
* `HigherFusion.FibredBundle.TopStratum.lastMap d`: the map that a new stratum gives.

## Main results

* `HigherFusion.FibredBundle.TopStratum.slide_one`: the end of the slide of the last direction.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.FibredBundle

open ParameterSpace (cube line IsSmooth isSmooth_fst isSmooth_snd)
open Region (face lower lower_mem_face onFace isSmooth_onFace lower_onFace onFace_mem shrinkCube
  shrinkCube_mem)

variable {P Q : ParameterSpace} {n : ℕ} {D : Fin (n + 1) → FramedFamily P} {E : FramedFamily P}

/-- The framed maps from open parts of the product of a family of manifolds with the cube to the
unzip of the last stratum. -/
abbrev LastMap (b : FibredBundle D) (E : FramedFamily P) : Type :=
  FramedFamily.PartialMap (Q := P.prod (cube n)) (E.pull Prod.fst)
    ((D (Fin.last n)).part (b.U (Fin.last n))) (overCube P n)

namespace TopStratum

/-- The parameters over the cube of the stratum before. -/
abbrev before (s : (P.prod (cube (n + 1))).Point) : (P.prod (cube n)).Point :=
  (s.1, lower n.le_succ s.2)

/-- They depend smoothly on the parameters. -/
theorem isSmooth_before : IsSmooth (P := P.prod (cube (n + 1))) (Q := P.prod (cube n)) before :=
  (isSmooth_fst (Q := cube (n + 1))).prodMk (contDiff_pi.2 fun k =>
    (contDiff_apply ℝ ℝ (k.castLE n.le_succ)).comp contDiff_snd)

variable {b : FibredBundle D} (g : b.LastMap E)

/-- The points of the stratum given by a map over the faces. -/
def mapSet : Set ((P.prod (cube (n + 1))).Points E.dim) :=
  {x | (x.1, before x.2) ∈ g.U}

/-- The link maps of the stratum given by a map. -/
def mapLink (i : Fin (n + 1)) : (P.prod (cube (n + 1))).Points E.dim → Fin (D i).dim → ℝ :=
  (mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)}).indicator fun x =>
    b.link i (Fin.last n) (Fin.le_last i) (g.map (x.1, before x.2), before x.2)

/-- Their homotopies of frames. -/
def mapFrame (i : Fin (n + 1)) :
    (P.prod (cube (n + 1))).Points E.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)}).indicator fun x t =>
    b.frame i (Fin.last n) (Fin.le_last i) (g.map (x.1, before x.2), before x.2) t *
      g.frame (x.1, before x.2) t

/-- The link maps of the stratum given by a map are framed maps. -/
theorem isFramedMap_mapLink (i : Fin (n + 1)) : (E.part (mapSet g)).IsFramedMap
    ((D i).part (b.U i)) (Prod.map id (lower i.2.le)) {b | b.2 ∈ face i (n + 1)} (mapLink g i)
      (mapFrame g i) := by
  have hg : (E.part g.U).wall ⊆ (E.part g.U).space := fun y hy => ⟨(g.subset hy.2).1, hy.2⟩
  have h₁ := g.isFramedMap.pullOn (R := P.prod (cube (n + 1))) (R' := P.prod (cube n)) (q' := id)
    (σ := before) (E := {b | b.2 ∈ face i (n + 1)}) isSmooth_before
    (fun s hs => ⟨(lower_mem_face n.le_succ hs).1, rfl⟩) hg
  have h₂ := h₁.comp (b.isFramedMap i (Fin.last n) (Fin.le_last i)) isSmooth_before
    (fun s hs => lower_mem_face n.le_succ hs) fun x hx => hg hx
  have e : {x ∈ ((E.part g.U).pull before).space |
      x.2 ∈ {b : (P.prod (cube (n + 1))).Point | b.2 ∈ face i (n + 1)}} =
        mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)} :=
    Set.ext fun x => and_congr_left fun _ => and_iff_right_of_imp fun h => (g.subset h).1
  rw [e] at h₂
  refine (congrArg₂ (FramedFamily.IsFramedMap _ _ _ _) (indicator_congr fun x hx => ?_)
    (indicator_congr fun x hx => funext fun t => ?_)).mp h₂
  · have e := indicator_of_mem hx fun x => g.map (x.1, before x.2)
    exact congrArg (fun y => b.link i (Fin.last n) _ (y, before x.2)) e
  · have e := indicator_of_mem hx fun x => g.map (x.1, before x.2)
    have e' := indicator_of_mem hx fun x => g.frame (x.1, before x.2)
    exact congrArg₂ (· * ·) (congrArg (fun y => b.frame i (Fin.last n) _ (y, before x.2) t) e)
      (congrFun e' t)

/-- The link maps on the faces. -/
theorem mapLink_of_mem {i : Fin (n + 1)} {x : (P.prod (cube (n + 1))).Points E.dim}
    (hx : x ∈ mapSet g) (hi : x.2.2 ∈ face i (n + 1)) :
    mapLink g i x =
        b.link i (Fin.last n) (Fin.le_last i) (g.map (x.1, before x.2), before x.2) ∧
      ∀ t, mapFrame g i x t =
        b.frame i (Fin.last n) (Fin.le_last i) (g.map (x.1, before x.2), before x.2) t *
          g.frame (x.1, before x.2) t :=
  have h : x ∈ mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)} := ⟨hx, hi⟩
  ⟨indicator_of_mem h fun x =>
    b.link i (Fin.last n) (Fin.le_last i) (g.map (x.1, before x.2), before x.2),
    fun t => congrFun (indicator_of_mem h fun x t =>
      b.frame i (Fin.last n) (Fin.le_last i) (g.map (x.1, before x.2), before x.2) t *
        g.frame (x.1, before x.2) t) t⟩

/-- The last stratum given by a map to the stratum before. -/
def ofMap : TopStratum b E :=
  ofFaces (mapSet g) (fun _ hx => (g.subset hx).1)
    (by
      obtain ⟨O, hO, hU⟩ := g.exists_isOpen
      refine ⟨_, hO.preimage (f := fun x => (x.1, before x.2)) (continuous_fst.prodMk
        (isSmooth_before.continuous.comp' continuous_snd)), fun x hx => ⟨fun hx' => (hU.le hx').1,
          fun hx' => hU.ge ⟨hx', hx.1, fun k => hx.2 _⟩⟩⟩)
    (mapLink g) (mapFrame g) (isFramedMap_mapLink g) fun i j h x hx hi hj => by
      have hy := g.isFramedMap.mapsTo _ ⟨(g.subset hx).1, hx⟩ (lower_mem_face n.le_succ hj).1
      have H := b.trans i j (Fin.last n) h (Fin.le_last j) _ hy.2 (lower_mem_face n.le_succ hi)
        (lower_mem_face n.le_succ hj)
      simp only [(mapLink_of_mem g hx hi).1, (mapLink_of_mem g hx hj).1,
        (mapLink_of_mem g hx hi).2, (mapLink_of_mem g hx hj).2, ← mul_assoc]
      exact ⟨H.1, fun t => congrArg (· * _) (H.2 t)⟩

/-- The points of this stratum over the faces. -/
theorem mem_ofMap {i : Fin (n + 1)} {x : (P.prod (cube (n + 1))).Points E.dim}
    (hi : x.2.2 ∈ face i (n + 1)) : x ∈ (ofMap g).U ↔ (x.1, before x.2) ∈ g.U :=
  mem_facesSet (V := mapSet g) (fun _ hx => (g.subset hx).1) hi

variable (d : TopStratum b E)

/-- The link map of the last stratum to the one before. -/
def lastMap : b.LastMap E where
  U := {x | (x.1, onFace x.2) ∈ d.U}
  map x := d.link (Fin.last n) (x.1, onFace x.2)
  frame x := d.frame (Fin.last n) (x.1, onFace x.2)
  exists_isOpen := by
    obtain ⟨O, hO, h⟩ := d.exists_isOpen
    refine ⟨_, hO.preimage (f := fun x => (x.1, onFace x.2)) (continuous_fst.prodMk
      (isSmooth_onFace.continuous.comp' continuous_snd)), Set.ext fun x => ⟨fun hx => ?_,
        fun hx => h.ge ⟨hx.1, hx.2.1, ?_⟩⟩⟩
    · have hx' := (h.le hx).2.2
      exact ⟨(h.le hx).1, (h.le hx).2.1, fun k =>
        congrFun (lower_onFace x.2) k ▸ hx' (k.castLE n.le_succ)⟩
    · exact (onFace_mem.2 ⟨hx.2.2, fun h => absurd h (lt_irrefl _)⟩).1
  isFramedMap := by
    have H := (d.isFramedMap (Fin.last n)).pull (R := P.prod (cube n)) (R' := P.prod (cube n))
      (q' := id) (σ := id) isSmooth_onFace (fun s _ => Prod.ext rfl (lower_onFace s).symm)
      d.wall_subset
    have e : onFace ⁻¹' {b : (P.prod (cube (n + 1))).Point | b.2 ∈ face n (n + 1)} =
        overCube P n := Set.ext fun s => onFace_mem.trans
      ⟨fun h => h.1, fun h => ⟨h, fun h => absurd h (lt_irrefl _)⟩⟩
    rw [← e]
    exact H

/-- **At time one the last stratum is the one given by the link map to the stratum before.** -/
theorem slide_one {κ : P.Point → ℝ} (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1)
    (h₁ : ∀ s, κ s = 1) : d.slide hκ h = ofMap d.lastMap := by
  have e (s : (P.prod (cube (n + 1))).Point) : shrinkCube κ s = onFace (before s) := by
    refine Prod.ext rfl (funext <| Fin.lastCases ?_ fun k => ?_)
    · simp [shrinkCube, onFace, h₁]
    · simp [shrinkCube, onFace, lower]
  refine ext_of_face (fun i x hi => (d.mem_slide hκ h hi).trans
    ((iff_of_eq (by rw [e]; rfl)).trans (mem_ofMap d.lastMap hi).symm)) fun i x hx hi => ?_
  have hx' := (d.mem_slide hκ h hi).1 hx
  have H := d.slideLink_of_mem hx' hi
  have hx'' := hx'
  rw [e] at hx'' H
  have H' := mapLink_of_mem d.lastMap hx'' hi
  have hf : (onFace (before x.2)).2 ∈ face n (n + 1) :=
    onFace_mem.2 ⟨(lower_mem_face n.le_succ hi).1, fun h => absurd h (lt_irrefl _)⟩
  have K := d.trans i (Fin.last n) (Fin.le_last i) _ hx'' (e x.2 ▸ shrinkCube_mem h hi) hf
  have e' : lower (Fin.last n).2.le (onFace (before x.2)).2 = (before x.2).2 := lower_onFace _
  rw [e'] at K
  exact ⟨H.1.trans (K.1.symm.trans H'.1.symm),
    funext fun t => (congrFun H.2 t).trans ((K.2 t).symm.trans (H'.2 t).symm)⟩

end TopStratum

end HigherFusion.FibredBundle

end

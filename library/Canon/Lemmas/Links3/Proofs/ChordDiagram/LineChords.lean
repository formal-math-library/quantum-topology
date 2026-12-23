import Canon.Lemmas.SharedLemmasB.ChordOrders
import Canon.Lemmas.Links3.Proofs.ChordDiagram.CircleChords
import Canon.Topology.Knot.FiniteType.ChordDiagram.Long

/-!
# Closing chord diagrams on the line up

Chord diagrams on the line with `n` chords are spelled in words whose letters are numbered chords,
or given by the pairing of their end points. Both spaces of such diagrams modulo the four-term
relations have a closure map to the corresponding space of diagrams on the circle.

## Main result

* `Published3.Links.LineChords.closeUp_agreement`: the spaces are isomorphic, diagram by diagram,
  and the closure maps agree.
-/

noncomputable section

namespace Published3.Links.LineChords

open SharedLemmasB.ChordCodes
open Canon.FiniteType (ChordWord FramedChordSpace Skeleton SatisfiesFourTerm)
open ChordDiagram (otherWords isCode_otherWords flat)

variable {n : ℕ}

/-- Every linear chord diagram with `n` chords is read by a word in the letters `0, …, n - 1`. -/
theorem exists_word (D : LinearChordDiagram) (hD : D.degree = n) :
    ∃ v : ChordWord Skeleton.circle (Fin n), Reads (otherWords v) D := by
  have hw := reads_namedWord D.isNaming_min
  have hc := hw.isCode
  set w := D.namedWord fun j => min j (D.pair j)
  have hS : (flat w).toFinset.card = n := by
    have h1 := hc.length_flat
    have h2 := hw.1
    rw [List.card_toFinset]
    rw [ChordDiagram.length_flat, Fin.sum_univ_one] at h1
    omega
  obtain ⟨g, f, hf, hfS, hsurj⟩ := ChordDiagram.exists_naming hS
  obtain ⟨u, hu⟩ := ChordDiagram.exists_words (fun a ha => (hsurj a ha).imp fun _ h => h.2) w
    fun a ha => List.mem_toFinset.2 ha
  refine ⟨⟨u, fun a => ?_⟩, ?_⟩
  · rw [ChordDiagram.sum_circles,
      ← ChordDiagram.isCode_iff_flat.1 hc (f a) (List.mem_toFinset.1 (hfS a).1),
      ChordDiagram.count_flat]
    exact Finset.sum_congr rfl fun c _ => by rw [hu c, List.count_map_of_injective _ _ hf]
  · have hmap := hw.map (g := fun a => ((g a).map Fin.val).getD 0) fun a ha b hb hab => by
      obtain ⟨i, hi, rfl⟩ := hsurj a (List.mem_toFinset.2 ha)
      obtain ⟨j, hj, rfl⟩ := hsurj b (List.mem_toFinset.2 hb)
      simp only [hi, hj, Option.map_some, Option.getD_some] at hab
      rw [Fin.ext hab]
    convert hmap using 1
    funext c
    rw [otherWords, hu c, List.map_map]
    exact List.map_congr_left fun j _ => by simp [(hfS j).2]

/-- The linear chord diagram that a word on the line reads. -/
def reading (v : ChordWord Skeleton.interval (Fin n)) : {D : LinearChordDiagram // D.degree = n} :=
  ⟨(exists_reads (isCode_otherWords v.closeUp)).choose, by
    have h := (exists_reads (isCode_otherWords v.closeUp)).choose_spec
    rw [← h.order_mk (isCode_otherWords v.closeUp), ChordDiagram.order_otherWords]⟩

/-- The word reads its diagram. -/
theorem reads_reading (v : ChordWord Skeleton.interval (Fin n)) :
    Reads (otherWords v.closeUp) (reading v).1 :=
  (exists_reads (isCode_otherWords v.closeUp)).choose_spec

/-- The diagram is determined by the word. -/
theorem reading_eq {v : ChordWord Skeleton.interval (Fin n)} {D : LinearChordDiagram}
    (h : Reads (otherWords v.closeUp) D) (hD : D.degree = n) : reading v = ⟨D, hD⟩ :=
  Subtype.ext ((reads_reading v).eq h)

/-- Renaming the chords keeps the diagram. -/
theorem reading_congr {v v' : ChordWord Skeleton.interval (Fin n)} (h : v.Equivalent v') :
    reading v = reading v' := by
  obtain ⟨e, he⟩ := h
  let g : ℕ → ℕ := fun a => if h : a < n then (e ⟨a, h⟩ : ℕ) else a
  refine (reading_eq (v := v') ?_ (reading v).2).symm
  have hmap := (reads_reading v).map (g := g) fun a ha b hb hab => by
    simp only [g, dif_pos ((ChordDiagram.mem_flat_otherWords _).1 ha),
      dif_pos ((ChordDiagram.mem_flat_otherWords _).1 hb)] at hab
    exact congrArg Fin.val (e.injective (Fin.val_injective hab))
  convert hmap using 1
  funext c
  have h1 : (v.word (.inr 0)).map e = v'.word (.inr 0) := he (.inr 0)
  show (v'.word (.inr 0)).map Fin.val = ((v.word (.inr 0)).map Fin.val).map g
  rw [← h1, List.map_map, List.map_map]
  exact List.map_congr_left fun a _ => (dif_pos a.isLt : g a = e a).symm

variable (R : Type*) [CommRing R]

/-- The class of a linear chord diagram with `n` chords. -/
abbrev lineClass (D : {D : LinearChordDiagram // D.degree = n}) :
    LinearChordDiagram.FramedModule R n :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- The four-term relation of linear chord diagrams, for words. -/
theorem fourTerm_words {w : Fin 1 → List ℕ} {a b i₁ i₂ : ℕ}
    {D₁ D₂ D₃ D₄ : {D : LinearChordDiagram // D.degree = n}} (hi : i₁ < i₂)
    (ha₁ : (w 0)[i₁]? = some a) (ha₂ : (w 0)[i₂]? = some a)
    (h₁ : Reads (ChordDiagram.insertAt w 0 i₁ b) D₁.1)
    (h₂ : Reads (ChordDiagram.insertAt w 0 (i₁ + 1) b) D₂.1)
    (h₃ : Reads (ChordDiagram.insertAt w 0 i₂ b) D₃.1)
    (h₄ : Reads (ChordDiagram.insertAt w 0 (i₂ + 1) b) D₄.1) :
    lineClass R D₂ - lineClass R D₁ + (lineClass R D₄ - lineClass R D₃) = 0 := by
  have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.1 ha₂).1
  have hl : (w 0).length + 1 = 2 * D₁.1.degree := by
    rw [← h₁.1, ChordDiagram.insertAt, Function.update_self,
      List.length_insertIdx_of_le_length (by omega)]
  have hp : D₁.1.pair (i₁ + 1) = i₂ + 1 := by
    refine (((h₁.2 (i₁ + 1) (by omega) (i₂ + 1) (by omega)).1 ?_).resolve_left (by omega)).symm
    simp only [ChordDiagram.insertAt, Function.update_self]
    rw [List.getElem?_insertIdx_of_gt (by omega), List.getElem?_insertIdx_of_gt (by omega)]
    exact ha₁.trans ha₂.symm
  have h := isFourTerm_iff.2 ⟨i₁, i₂ + 1, by omega, by omega, hp, rfl, rfl, rfl⟩
  rw [← h₂.eq (h₁.moveFoot (t := i₁ + 1) (by omega) (by omega)), Nat.add_sub_cancel,
    ← h₃.eq (h₁.moveFoot (t := i₂) (by omega) (by omega)),
    ← h₄.eq (h₁.moveFoot (t := i₂ + 1) (by omega) (by omega))] at h
  rw [← add_sub_assoc]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
    ⟨![D₁.1, D₂.1, D₃.1, D₄.1], ?_, h, rfl⟩)
  intro i
  fin_cases i
  exacts [D₁.2, D₂.2, D₃.2, D₄.2]

/-- The class of the linear chord diagram that a chord diagram on the line gives. -/
def classOf (D : Canon.FiniteType.ChordDiagram Skeleton.interval n) :
    LinearChordDiagram.FramedModule R n :=
  Quotient.liftOn D (fun v => lineClass R (reading v)) fun _ _ h =>
    congrArg (lineClass R) (reading_congr h)

/-- The classes satisfy the four-term relations. -/
theorem satisfiesFourTerm_classOf : SatisfiesFourTerm (classOf (n := n) R) := by
  intro T
  obtain ⟨⟨c₁, i₁⟩, ⟨c₂, i₂⟩, hpq, hends⟩ := Finset.card_eq_two.1 T.card_fixedEnds
  rcases c₁ with c₁ | c₁
  · exact c₁.elim0
  rcases c₂ with c₂ | c₂
  · exact c₂.elim0
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  rw [hends, Finset.sum_pair hpq]
  have mem : ∀ p ∈ T.fixedEnds, (T.word p.1).get p.2 = T.fixedChord := fun p hp =>
    (Finset.mem_filter.1 hp).2
  let w : Fin 1 → List ℕ := fun _ => (T.word (.inr 0)).map Fin.val
  have ha₁ : (w 0)[(i₁ : ℕ)]? = some (T.fixedChord : ℕ) := by
    have := mem ⟨.inr 0, i₁⟩ (by simp [hends])
    simp [w, ← this]
  have ha₂ : (w 0)[(i₂ : ℕ)]? = some (T.fixedChord : ℕ) := by
    have := mem ⟨.inr 0, i₂⟩ (by simp [hends])
    simp [w, ← this]
  have hr : ∀ i (hi : i ≤ (T.word (.inr 0)).length),
      Reads (ChordDiagram.insertAt w 0 i T.movingChord) (reading (T.insertWord (.inr 0) i hi)).1 :=
    fun i hi => by
      convert reads_reading (T.insertWord (.inr 0) i hi) using 1
      funext c
      rw [Subsingleton.elim c 0]
      simp [ChordDiagram.insertAt, otherWords, ChordWord.closeUp, w,
        Canon.FiniteType.FourTermData.insertWord, List.map_insertIdx]
  have hi : (i₁ : ℕ) ≠ i₂ := fun h => hpq (congrArg _ (Fin.ext h))
  rcases lt_or_gt_of_ne hi with h | h
  · exact fourTerm_words R h ha₁ ha₂ (hr _ _) (hr _ _) (hr _ _) (hr _ _)
  · rw [add_comm]
    exact fourTerm_words R h ha₂ ha₁ (hr _ _) (hr _ _) (hr _ _) (hr _ _)

variable (n)

/-- The spaces of chord diagrams with `n` chords on the circle. -/
def circleEquiv :
    FramedChordSpace R Skeleton.circle n ≃ₗ[R] ChordDiagram.FramedModule R n :=
  (CircleChords.circleEquiv R n).trans (exists_linearEquiv_framedModule R n).choose.symm

/-- The class of a chord diagram on the circle goes to the class of the closure of every linear
diagram that one of its words reads. -/
theorem circleEquiv_mk {v : ChordWord Skeleton.circle (Fin n)} {D : LinearChordDiagram}
    (h : Reads (otherWords v) D) (hD : D.degree = n) :
    circleEquiv n R (FramedChordSpace.ofDiagram R (.mk v)) =
      Submodule.Quotient.mk (Finsupp.single ⟨.mk D, hD⟩ 1) := by
  refine (exists_linearEquiv_framedModule R n).choose.symm_apply_eq.2 ?_
  rw [(exists_linearEquiv_framedModule R n).choose_spec D _ (isCode_otherWords v) h hD]
  exact CircleChords.circleChordSpace_agreement R n (.mk v)

variable {n}

/-- The closure of the diagram that a word on the line reads. -/
theorem circleEquiv_closeUpEquiv (v : ChordWord Skeleton.interval (Fin n)) :
    circleEquiv n R (FramedChordSpace.closeUpEquiv (FramedChordSpace.ofDiagram R (.mk v))) =
      LinearChordDiagram.closeUp R n (lineClass R (reading v)) := by
  rw [FramedChordSpace.closeUpEquiv_ofDiagram, Canon.FiniteType.ChordDiagram.closeUp_mk,
    circleEquiv_mk n R (reads_reading v) (reading v).2]
  change _ = Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single (reading v) 1))
  rw [Finsupp.mapDomain_single]

/-- Every linear chord diagram is read by a word on the line. -/
theorem exists_reading_eq (D : {D : LinearChordDiagram // D.degree = n}) :
    ∃ v : ChordWord Skeleton.interval (Fin n), reading v = D := by
  obtain ⟨v, hv⟩ := exists_word D.1 D.2
  refine ⟨v.cutOpen, reading_eq ?_ D.2⟩
  convert hv using 1
  funext c
  rw [Subsingleton.elim c 0]
  rfl

variable (n)

/-- The class of a chord diagram on the line goes to that of the linear diagram. -/
def toLinear : FramedChordSpace R Skeleton.interval n →ₗ[R] LinearChordDiagram.FramedModule R n :=
  FramedChordSpace.lift _ (satisfiesFourTerm_classOf R)

/-- The image of the class of a chord diagram on the line. -/
theorem toLinear_mk (v : ChordWord Skeleton.interval (Fin n)) :
    toLinear n R (FramedChordSpace.ofDiagram R (.mk v)) = lineClass R (reading v) :=
  FramedChordSpace.lift_ofDiagram _ (satisfiesFourTerm_classOf R) _

/-- The map back, through the closures. -/
def ofLinear : LinearChordDiagram.FramedModule R n →ₗ[R] FramedChordSpace R Skeleton.interval n :=
  FramedChordSpace.closeUpEquiv.symm.toLinearMap ∘ₗ (circleEquiv n R).symm.toLinearMap ∘ₗ
    LinearChordDiagram.closeUp R n

/-- The image of the class of the linear diagram that a word reads. -/
theorem ofLinear_reading (v : ChordWord Skeleton.interval (Fin n)) :
    ofLinear n R (lineClass R (reading v)) = FramedChordSpace.ofDiagram R (.mk v) := by
  change FramedChordSpace.closeUpEquiv.symm ((circleEquiv n R).symm
    (LinearChordDiagram.closeUp R n (lineClass R (reading v)))) = _
  rw [← circleEquiv_closeUpEquiv, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The spaces of chord diagrams with `n` chords on the line. -/
def lineEquiv :
    FramedChordSpace R Skeleton.interval n ≃ₗ[R] LinearChordDiagram.FramedModule R n :=
  LinearEquiv.ofLinearMap (toLinear n R) (ofLinear n R)
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (by
      obtain ⟨v, rfl⟩ := exists_reading_eq D
      exact (congrArg (toLinear n R) (ofLinear_reading n R v)).trans (toLinear_mk n R v))))
    (FramedChordSpace.linearMap_ext fun D => by
      obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
      exact (congrArg (ofLinear n R) (toLinear_mk n R v)).trans (ofLinear_reading n R v))

/-- The class of a chord diagram on the line goes to the class of the linear diagram that each of
its words reads. -/
theorem lineEquiv_mk {v : ChordWord Skeleton.interval (Fin n)} {D : LinearChordDiagram}
    (h : Reads (otherWords v.closeUp) D) (hD : D.degree = n) :
    lineEquiv n R (FramedChordSpace.ofDiagram R (.mk v)) =
      Submodule.Quotient.mk (Finsupp.single ⟨D, hD⟩ 1) :=
  (toLinear_mk n R v).trans (congrArg (lineClass R) (reading_eq h hD))

/-- **Closing up.** The isomorphisms of the spaces of chord diagrams on the line and on the circle
carry the one closure map to the other. -/
theorem closeUp_agreement (x : FramedChordSpace R Skeleton.interval n) :
    circleEquiv n R (FramedChordSpace.closeUpEquiv x) =
      LinearChordDiagram.closeUp R n (lineEquiv n R x) := by
  refine LinearMap.congr_fun (f := (circleEquiv n R).toLinearMap ∘ₗ
    FramedChordSpace.closeUpEquiv.toLinearMap) (g := LinearChordDiagram.closeUp R n ∘ₗ
      (lineEquiv n R).toLinearMap) (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  exact (circleEquiv_closeUpEquiv R v).trans
    (congrArg _ (lineEquiv_mk n R (reads_reading v) (reading v).2).symm)

end Published3.Links.LineChords

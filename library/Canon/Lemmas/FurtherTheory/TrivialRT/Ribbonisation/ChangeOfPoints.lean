import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.DefectTQFT.Bord.MapLabel

/-!
# Ribbonisation and the labels of points

The cells, framings, basis indices and values of a decorated complex do not change with the labels
of its points.

## Main definitions

* `DefectTQFT.Ribbonisation.FixesStrata f`: the change of labels `f` changes only those of points.
* `DefectTQFT.Ribbonisation.endFraming`, `DefectTQFT.Ribbonisation.endColouring`,
  `DefectTQFT.Ribbonisation.framing`: the framings and basis indices after such a change.

## Main results

* `DefectTQFT.Ribbonisation.contraction_framing`: the value does not change.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT.Ribbonisation

open StratifiedComplex

variable {k : Type u} [Field k] {P P' : Type (u + 1)} {c : ℕ}

/-- The change of labels `f` changes only those of points. -/
def FixesStrata (f : ∀ i, trivialRTLabels k P i → trivialRTLabels k P' i) : Prop :=
  (∀ x : LineMultimodule k, f 1 x = x) ∧ (∀ σ : SurfaceLabel k, f 2 σ = σ) ∧
    ∀ φ : ULift.{u + 1} (EulerWeight k), f 3 φ = φ

variable {f : ∀ i, trivialRTLabels k P i → trivialRTLabels k P' i} (hf : FixesStrata f)
include hf

section Cells

variable {K : StratifiedComplex (trivialRTLabels k P) c}

theorem label_one {s : Finset ℕ} {x : LineMultimodule k} :
    (K.mapLabel f).label s = some ⟨1, x⟩ ↔ K.label s = some ⟨1, x⟩ := by
  refine ⟨fun h => ?_, fun h => Option.map_eq_some_iff.2 ⟨_, h, Sigma.ext rfl (heq_of_eq (hf.1 x))⟩⟩
  obtain ⟨⟨i, y⟩, hy, h⟩ := Option.map_eq_some_iff.1 h
  match i, y, hy, h with
  | 1, y, hy, h =>
    obtain rfl : y = x := (hf.1 y).symm.trans (eq_of_heq (Sigma.mk.inj h).2)
    exact hy

theorem label_two {s : Finset ℕ} {σ : SurfaceLabel k} :
    (K.mapLabel f).label s = some ⟨2, σ⟩ ↔ K.label s = some ⟨2, σ⟩ := by
  refine ⟨fun h => ?_,
    fun h => Option.map_eq_some_iff.2 ⟨_, h, Sigma.ext rfl (heq_of_eq (hf.2.1 σ))⟩⟩
  obtain ⟨⟨i, y⟩, hy, h⟩ := Option.map_eq_some_iff.1 h
  match i, y, hy, h with
  | 2, y, hy, h =>
    obtain rfl : y = σ := (hf.2.1 y).symm.trans (eq_of_heq (Sigma.mk.inj h).2)
    exact hy

theorem label_three {s : Finset ℕ} {φ : kˣ} :
    (K.mapLabel f).label s = some (regionLabel φ) ↔ K.label s = some (regionLabel φ) := by
  refine ⟨fun h => ?_,
    fun h => Option.map_eq_some_iff.2 ⟨_, h, Sigma.ext rfl (heq_of_eq (hf.2.2 _))⟩⟩
  obtain ⟨⟨i, y⟩, hy, h⟩ := Option.map_eq_some_iff.1 h
  match i, y, hy, h with
  | 3, y, hy, h =>
    obtain rfl : y = ULift.up φ := (hf.2.2 y).symm.trans (eq_of_heq (Sigma.mk.inj h).2)
    exact hy

variable (K) in
/-- The triangles of surfaces after a change of labels of points. -/
def surfaceCell : SurfaceCell K ≃ SurfaceCell (K.mapLabel f) where
  toFun t := ⟨t.1, (label_two hf).2 t.2.1, t.2.2⟩
  invFun t := ⟨t.1, (label_two hf).1 t.2.1, t.2.2⟩

variable (K) in
/-- The edges of lines after a change of labels of points. -/
def lineCell : LineCell K ≃ LineCell (K.mapLabel f) where
  toFun e := ⟨e.1, (label_one hf).2 e.2.1, e.2.2⟩
  invFun e := ⟨e.1, (label_one hf).1 e.2.1, e.2.2⟩

theorem surfaceJoined_surfaceCell {s : Finset ℕ} {t t' : SurfaceCell K} :
    SurfaceJoined (K.mapLabel f) s (surfaceCell hf K t) (surfaceCell hf K t') ↔
      SurfaceJoined K s t t' :=
  ⟨fun h => h.lift (surfaceCell hf K).symm fun _ _ ⟨f, σ, h1, h2, h3, h4, h5⟩ =>
      ⟨f, σ, h1, h2, h3, h4, (label_two hf).1 h5⟩,
    fun h => h.lift (surfaceCell hf K) fun _ _ ⟨f, σ, h1, h2, h3, h4, h5⟩ =>
      ⟨f, σ, h1, h2, h3, h4, (label_two hf).2 h5⟩⟩

theorem isTurn_lineCell {e : LineCell K} {a b : ℕ} :
    IsTurn (lineCell hf K e) a b ↔ IsTurn e a b := by
  unfold IsTurn
  simp only [StratifiedComplex.mapLabel, Option.isSome_map]
  rfl

theorem isNextSheet_lineCell {e : LineCell K} {t t' : SurfaceCell K} :
    IsNextSheet (lineCell hf K e) (surfaceCell hf K t) (surfaceCell hf K t') ↔
      IsNextSheet e t t' :=
  and_congr Iff.rfl <| and_congr Iff.rfl <| exists₃_congr fun a _ r =>
    and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr
      (iff_of_eq (congrArg (Relation.ReflTransGen · a r) (funext₂ fun _ _ => propext
        (and_congr (isTurn_lineCell hf) (surfaceCell hf K).symm.forall_congr_left))))
      (isTurn_lineCell hf)

/-- The sheets at an edge of a line after a change of labels of points. -/
def sheets (e : LineCell K) : {t : SurfaceCell K // e.cell ⊆ t.cell} ≃
    {t : SurfaceCell (K.mapLabel f) // (lineCell hf K e).cell ⊆ t.cell} :=
  (surfaceCell hf K).subtypeEquiv fun _ => Iff.rfl

/-- The numberings of the sheets after a change of labels of points. -/
def marking (e : LineCell K) : Marking e ≃ Marking (lineCell hf K e) where
  toFun m := ⟨(sheets hf e).symm.trans m.1, fun t => m.2.1 ((sheets hf e).symm t),
    fun t t' h => m.2.2 ((sheets hf e).symm t) ((sheets hf e).symm t')
      ((isNextSheet_lineCell hf).1 h)⟩
  invFun m := ⟨(sheets hf e).trans m.1, fun t => m.2.1 (sheets hf e t),
    fun t t' h => m.2.2 (sheets hf e t) (sheets hf e t') ((isNextSheet_lineCell hf).2 h)⟩

end Cells

section Ends

variable (M : StratifiedComplex (trivialRTLabels k P) 1)

/-- The framings of an end after a change of labels of points. -/
def endFraming : EndFraming M ≃ EndFraming (M.mapLabel f) where
  toFun μ q := marking hf ((lineCell hf M).symm q) (μ ((lineCell hf M).symm q))
  invFun μ q := (marking hf q).symm (μ (lineCell hf M q))

/-- The basis indices of an end after a change of labels of points. -/
def endColouring : EndColouring M ≃ EndColouring (M.mapLabel f) where
  toFun a := (fun s => a.1 ((surfaceCell hf M).symm s), fun q => a.2 ((lineCell hf M).symm q))
  invFun a := (fun s => a.1 (surfaceCell hf M s), fun q => a.2 (lineCell hf M q))

end Ends

section Values

variable {K : StratifiedComplex (trivialRTLabels k P) 0}
  {M N : StratifiedComplex (trivialRTLabels k P) 1} {g h : ℕ → ℕ}

/-- The framings of the lines after a change of labels of points. -/
def lineFraming : LineFraming K ≃ LineFraming (K.mapLabel f) where
  toFun d e := (marking hf ((lineCell hf K).symm e) (d ((lineCell hf K).symm e)).1,
    (d ((lineCell hf K).symm e)).2)
  invFun d e := ((marking hf e).symm (d (lineCell hf K e)).1, (d (lineCell hf K e)).2)

theorem continues_lineFraming {d : LineFraming K} {μ : EndFraming M} :
    (lineFraming hf d).Continues g (endFraming hf M μ) ↔ d.Continues g μ :=
  ⟨fun h e s t t' q t₀ h1 h2 h3 => h (lineCell hf K e) s (sheets hf e t) (surfaceCell hf K t')
      (lineCell hf M q) (sheets hf q t₀) h1 ((surfaceJoined_surfaceCell hf).2 h2) h3,
    fun h e s t t' q t₀ h1 h2 h3 => h ((lineCell hf K).symm e) s
      ((sheets hf ((lineCell hf K).symm e)).symm t) ((surfaceCell hf K).symm t')
      ((lineCell hf M).symm q) ((sheets hf ((lineCell hf M).symm q)).symm t₀) h1
      ((surfaceJoined_surfaceCell hf).1 h2) h3⟩

omit hf in
theorem ends_mapLabel : ends (M.mapLabel f) (N.mapLabel f) g h = ends M N g h := by
  simp only [ends, faces_mapLabel]

/-- The framings of a complex with two ends after a change of labels of points. -/
def framing {μ : EndFraming M} {ν : EndFraming N} : Framing K g h μ ν ≃
    Framing (K.mapLabel f) g h (endFraming hf M μ) (endFraming hf N ν) :=
  (lineFraming hf).subtypeEquiv fun d =>
    and_congr (lineCell hf K).forall_congr_left (and_congr ⟨fun h0 e e' s s' t t' h1 h2 h3 =>
        h0 ((lineCell hf K).symm e) ((lineCell hf K).symm e') s s'
          ((sheets hf ((lineCell hf K).symm e)).symm t)
          ((sheets hf ((lineCell hf K).symm e')).symm t') h1 (by rwa [ends_mapLabel] at h2)
          ((surfaceJoined_surfaceCell hf).1 h3), fun h0 e e' s s' t t' h1 h2 h3 =>
        h0 (lineCell hf K e) (lineCell hf K e') s s' (sheets hf e t) (sheets hf e' t') h1
          (by rwa [ends_mapLabel]) ((surfaceJoined_surfaceCell hf).2 h3)⟩
      (and_congr (continues_lineFraming hf).symm (and_congr (continues_lineFraming hf).symm
        ⟨fun h s x hx => by
          obtain ⟨⟨i, y⟩, hy, e⟩ := Option.map_eq_some_iff.1 hx
          obtain rfl : i = 0 := congrArg Sigma.fst e
          exact h s y hy, fun h s x hx => h s (f 0 x) (congrArg (Option.map _) hx)⟩)))

/-- The strands after a change of labels of points. -/
def strand : Strand K ≃ Strand (K.mapLabel f) where
  toFun q := ⟨surfaceCell hf K q.1, q.2⟩
  invFun q := ⟨(surfaceCell hf K).symm q.1, q.2⟩

/-- The basis indices of a bordism after a change of labels of points. -/
def colouring (a : EndColouring M) (b : EndColouring N) : Colouring K g h a b ≃
    Colouring (K.mapLabel f) g h (endColouring hf M a) (endColouring hf N b) where
  toFun c := ⟨(fun q => c.1.1 ((strand hf).symm q), fun e => c.1.2 ((lineCell hf K).symm e)),
    fun s q => c.2.1 ((surfaceCell hf M).symm s) ((strand hf).symm q),
    fun e s q => c.2.2.1 ((lineCell hf K).symm e) s ((lineCell hf M).symm q),
    fun e s q => c.2.2.2.1 ((lineCell hf K).symm e) s ((lineCell hf N).symm q),
    fun e e' => c.2.2.2.2 ((lineCell hf K).symm e) ((lineCell hf K).symm e')⟩
  invFun c := ⟨(fun q => c.1.1 (strand hf q), fun e => c.1.2 (lineCell hf K e)),
    fun s q => c.2.1 (surfaceCell hf M s) (strand hf q),
    fun e s q => c.2.2.1 (lineCell hf K e) s (lineCell hf M q),
    fun e s q => c.2.2.2.1 (lineCell hf K e) s (lineCell hf N q),
    fun e e' => c.2.2.2.2 (lineCell hf K e) (lineCell hf K e')⟩

theorem insertion_surfaceCell (E : Set (Finset ℕ)) (t : SurfaceCell K) :
    (insertion E (surfaceCell hf K t) : Subalgebra.center k t.label.carrier) = insertion E t := by
  have h : IsMinOn (fun t' : SurfaceCell (K.mapLabel f) => toColex t'.cell)
      {t' | SurfaceJoined (K.mapLabel f) ∅ (surfaceCell hf K t) t'} (surfaceCell hf K t) ↔
      IsMinOn (fun t' : SurfaceCell K => toColex t'.cell) {t' | SurfaceJoined K ∅ t t'} t :=
    ⟨fun h t' ht' => h ((surfaceJoined_surfaceCell hf).2 ht'),
      fun h t' ht' => h (a := (surfaceCell hf K).symm t') ((surfaceJoined_surfaceCell hf).1 ht')⟩
  have h' : ∀ s, ((∃ σ : SurfaceLabel k, K.label s = some ⟨2, σ⟩) ∧
        ∃ t' : SurfaceCell K, SurfaceJoined K ∅ t t' ∧ s ⊆ t'.cell) ↔
      (∃ σ : SurfaceLabel k, (K.mapLabel f).label s = some ⟨2, σ⟩) ∧
      ∃ t' : SurfaceCell (K.mapLabel f),
        SurfaceJoined (K.mapLabel f) ∅ (surfaceCell hf K t) t' ∧ s ⊆ t'.cell := fun s =>
    and_congr (exists_congr fun σ => (label_two hf).symm)
      ⟨fun ⟨t', h1, h2⟩ => ⟨surfaceCell hf K t', (surfaceJoined_surfaceCell hf).2 h1, h2⟩,
        fun ⟨t', h1, h2⟩ => ⟨(surfaceCell hf K).symm t', (surfaceJoined_surfaceCell hf).1 h1, h2⟩⟩
  unfold insertion
  by_cases ht : IsMinOn (fun t' : SurfaceCell K => toColex t'.cell) {t' | SurfaceJoined K ∅ t t'} t
  · rw [if_pos (h.2 ht), if_pos ht]
    refine congrArg (fun n => ((t.label.euler ^ n : (Subalgebra.center k t.label.carrier)ˣ) :
      Subalgebra.center k t.label.carrier)) ?_
    exact (finsum_eq_of_bijective (Equiv.subtypeEquivRight h') (Equiv.bijective _)
      fun _ => rfl).symm
  · rw [if_neg fun h0 => ht (h.1 h0), if_neg ht]
    rfl

/-- **The value of a decorated complex** does not depend on the labels of its points. -/
theorem contraction_framing {μ : EndFraming M} {ν : EndFraming N} (d : Framing K g h μ ν)
    (z : EndColouring (M.mapLabel f) → k) (b : EndColouring N) :
    value.contraction (framing hf d) z (endColouring hf N b) =
      value.contraction d (fun a => z (endColouring hf M a)) b := by
  have := finite_endColouring M
  have := finite_endColouring (M.mapLabel f)
  let _ := Fintype.ofFinite (EndColouring M)
  let _ := Fintype.ofFinite (EndColouring (M.mapLabel f))
  refine (Fintype.sum_equiv (endColouring hf M) _ _ fun a => congrArg (· * _) ?_).symm
  refine congrArg₂ (· * ·) ?_ ?_
  · refine finprod_eq_of_bijective (Equiv.subtypeEquivRight fun s => (label_three hf).symm)
      (Equiv.bijective _) fun s => ?_
    exact congrArg (fun E => ((s.1.2 ^ eulerTerm E 3 s.1.1 : kˣ) : k)) ends_mapLabel.symm
  · refine finsum_eq_of_bijective (colouring hf a b) (Equiv.bijective _) fun c => ?_
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
    · refine finprod_eq_of_bijective (surfaceCell hf K) (Equiv.bijective _) fun t => ?_
      rw [← ends_mapLabel (f := f)]
      exact congrArg (fun x : Subalgebra.center k t.label.carrier =>
        t.label.frobenius.counit (x * _)) (insertion_surfaceCell hf _ t).symm
    · refine finprod_eq_of_bijective (((strand hf).prodCongr (strand hf)).subtypeEquiv
        fun q => ?_) (Equiv.bijective _) fun q => rfl
      exact and_congr Iff.rfl (and_congr (exists_congr fun σ => (label_two hf).symm) Iff.rfl)
    · refine finprod_eq_of_bijective (((surfaceCell hf N).prodCongr (strand hf)).subtypeEquiv
        fun q => ?_) (Equiv.bijective _) fun q => rfl
      exact Iff.rfl
    · exact finprod_eq_of_bijective (lineCell hf K) (Equiv.bijective _) fun e => rfl

end Values

end DefectTQFT.Ribbonisation

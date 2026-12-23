/-
The surface of a scheme of polygons without shifts, the projection onto it and its free rim.
-/
import Canon.Lemmas.Links2.Proofs.PolygonScheme.Basic
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Runs

/-!
# The surface without shifts

If the shifts of a scheme of polygons are forgotten, its realisation is the official surface of the
polygonal presentation (`Published2.PolygonalPresentation.Realisation`).  The map that forgets the
sheets is the official projection of the derived surface, and the free rim is the official free
boundary.

## Main results

* `Published2.Links.PolygonScheme.isHomeomorph_toSurface`: the two surfaces.
* `Published2.Links.PolygonScheme.projection_toDerived`: the two projections.
* `Published2.Links.PolygonScheme.image_freeRim`: the free rim and the free boundary.
-/

noncomputable section

open Set Metric Canon

namespace Published2.Links.PolygonScheme

variable {ι α G : Type*} {P : Canon.PolygonScheme ι α G} (h : ∀ i, P.word i ≠ [])

/-- The official surface glues the pairs of points that the scheme without shifts glues, and besides
the corresponding points of sides with the same signed letter. -/
theorem glue_iff {x y : Σ _ : ι, closedBall (0 : ℂ) 1} : (toVoltage P h).Glue x y ↔
    P.unshift.Glue ⟨(1, x.1), x.2⟩ ⟨(1, y.1), y.2⟩ ∨
      ∃ i j k l a, ∃ t ∈ Icc (0 : ℝ) 1, P.IsSide i k a ∧ P.IsSide j l a ∧
        x = ⟨i, polygonPoint (P.word i).length (k + t)⟩ ∧
        y = ⟨j, polygonPoint (P.word j).length (l + t)⟩ := by
  have hside : ∀ {i k a}, P.IsSide i k a → ∃ s : (toVoltage P h).Side, s.label = a ∧
      ∀ t, s.point t = ⟨i, polygonPoint (P.word i).length (k + t)⟩ := fun {i k a} hk => by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hk
    exact ⟨⟨i, k, hlt⟩, he, fun t => rfl⟩
  constructor
  · rintro (⟨⟨i, k⟩, ⟨j, l⟩, hs, t, ht⟩ | ⟨⟨i, k⟩, ⟨j, l⟩, hs, t, ht⟩)
    · exact .inr ⟨i, j, k, l, (P.word i)[k], t, ht, List.getElem?_eq_getElem k.2,
        (List.getElem?_eq_getElem l.2).trans (congrArg some hs.symm), rfl, rfl⟩
    · refine .inl ⟨1, i, j, k, l, (P.word i)[k], t, List.getElem?_eq_getElem k.2,
        (List.getElem?_eq_getElem l.2).trans (congrArg some ?_), ht, rfl, rfl⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hs
      exact Prod.ext h1.symm ((Bool.not_not _).symm.trans (congrArg _ h2.symm))
  · rintro (⟨g, i, j, k, l, a, t, hk, hl, ht, hx, hy⟩ | ⟨i, j, k, l, a, t, ht, hk, hl, rfl, rfl⟩)
    · let e : (Σ _ : PUnit × ι, closedBall (0 : ℂ) 1) → Σ _ : ι, closedBall (0 : ℂ) 1 :=
        fun z => ⟨z.1.2, z.2⟩
      obtain rfl : x = ⟨i, _⟩ := congrArg e hx
      obtain rfl : y = ⟨j, _⟩ := congrArg e hy
      obtain ⟨s, hs, hp⟩ := hside hk
      obtain ⟨s', hs', hp'⟩ := hside hl
      have hss' : s.label = (s'.label.1, !s'.label.2) := by
        rw [hs, hs', flipSide, Bool.not_not]
      have hg := PolygonalPresentation.Glue.inverse s s' hss' t ht
      rwa [hp, hp'] at hg
    · obtain ⟨s, hs, hp⟩ := hside hk
      obtain ⟨s', hs', hp'⟩ := hside hl
      rw [← hp, ← hp']
      exact .same s s' (hs.trans hs'.symm) t ht

/-- The natural map from the realisation of a scheme without shifts to the official surface: it is
the identity of the polygons. -/
def toSurface : P.unshift.Realisation → (toVoltage P h).Realisation :=
  Quot.map (fun x => ⟨x.1.2, x.2⟩) fun _ _ hxy => (glue_iff h).2 (.inl hxy)

/-- **The realisation of a scheme without shifts is the official surface** if the scheme glues its
repeated sides. -/
theorem isHomeomorph_toSurface (hP : GluesRepeats P) : IsHomeomorph (toSurface h) := by
  let e : P.unshift.Realisation ≃ₜ (toVoltage P h).Realisation :=
    { toFun := toSurface h
      invFun := Quot.lift (fun x => P.unshift.pt 1 x.1 x.2) fun x y hxy => by
        obtain hxy | ⟨i, j, k, l, a, t, ht, hk, hl, rfl, rfl⟩ := (glue_iff h).1 hxy
        · exact Quot.sound hxy
        · obtain ⟨rfl, rfl⟩ | ⟨i', k', hk'⟩ := hP hk hl
          · rfl
          · exact (P.unshift.pt_eq_of_isSide hk hk' ht 1).trans
              (P.unshift.pt_eq_of_isSide hl hk' ht 1).symm
      left_inv := fun x => by
        obtain ⟨g, i, z, rfl⟩ := P.unshift.exists_pt_eq x
        rfl
      right_inv := fun x => by
        induction x using Quot.ind with
        | mk x => rfl
      continuous_toFun := P.unshift.continuous_iff.2 fun g i => continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : ι => closedBall (0 : ℂ) 1) (i := i))
      continuous_invFun := continuous_quot_lift _
        (continuous_sigma fun x => P.unshift.continuous_pt 1 x) }
  exact e.isHomeomorph

/-- **The map of a scheme that forgets the sheets is the official projection** of the derived
surface onto the surface. -/
theorem projection_toDerived [Group G] (x : P.Realisation) :
    (toVoltage P h).projection (toDerived h x) = toSurface h (P.proj x) := by
  obtain ⟨g, i, z, rfl⟩ := P.exists_pt_eq x
  rfl

/-- **The free rim of one polygon is the official free boundary** of the surface, if the scheme
glues its repeated sides. -/
theorem image_freeRim {P : Canon.PolygonScheme Unit α G} (h : ∀ i, P.word i ≠ [])
    (hP : GluesRepeats P) : toSurface h '' P.freeRim = (toVoltage P h).freeBoundary := by
  have hn : 0 < (P.word ()).length := List.length_pos_iff.2 (h ())
  ext x
  constructor
  · rintro ⟨_, ⟨k, hk, t, ht, rfl⟩, rfl⟩
    let a := (P.word ())[k % (P.word ()).length]'(Nat.mod_lt _ hn)
    have ha : P.IsSide () (k % (P.word ()).length) a := List.getElem?_eq_getElem (Nat.mod_lt _ hn)
    refine ⟨⟨(), k % (P.word ()).length, Nat.mod_lt _ hn⟩, ?_, t - k,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    · rintro ⟨⟨⟩, l⟩ hl
      have hb : P.IsSide () l (P.word ())[l] := List.getElem?_eq_getElem l.2
      have hf : flipSide a ∉ P.word () := fun hf => hk ⟨a, ha, hf⟩
      have hab : (P.word ())[l] = a := by
        by_contra hne
        refine hf ?_
        have : (P.word ())[l] = flipSide a :=
          Prod.ext hl (Bool.eq_not.2 fun h2 => hne (Prod.ext hl h2))
        exact this ▸ List.getElem_mem _
      rcases hP (hab ▸ hb) ha with ⟨-, hlk⟩ | ⟨⟨⟩, k', hk'⟩
      · exact congrArg (Sigma.mk ()) (Fin.ext hlk)
      · exact absurd (List.mem_of_getElem? hk') hf
    · refine congrArg (fun z => Quot.mk _ (⟨(), z⟩ : Σ _ : Unit, closedBall (0 : ℂ) 1)) ?_
      refine (polygonPoint_eq_polygonPoint_iff hn.ne').2 ⟨(k / (P.word ()).length : ℕ), ?_⟩
      have := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div' k (P.word ()).length)
      rw [Nat.cast_add, Nat.cast_mul] at this
      rw [Int.cast_natCast]
      linarith
  · rintro ⟨⟨⟨⟩, k⟩, hk, t, ht, rfl⟩
    refine ⟨_, ⟨k, ?_, k + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, rfl⟩
    rintro ⟨a, ha, hf⟩
    rw [show (k : ℕ) % (P.word ()).length = k from Nat.mod_eq_of_lt k.2] at ha
    obtain ⟨l, hl, hla⟩ := List.getElem_of_mem hf
    obtain ⟨hkn, hka⟩ := List.getElem?_eq_some_iff.1 ha
    have hs := hk ⟨(), l, hl⟩ (by
      change (P.word ())[l].1 = (P.word ())[k].1
      rw [hla]
      exact (congrArg Prod.fst hka.symm : a.1 = _))
    obtain rfl : (⟨l, hl⟩ : Fin (P.word ()).length) = k := eq_of_heq (Sigma.mk.inj hs).2
    exact Bool.not_ne_self a.2 (congrArg Prod.snd (hla.symm.trans hka))

end Published2.Links.PolygonScheme

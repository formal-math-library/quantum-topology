/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Frames

/-!
# Regrouping of frames of disjoint unions

A frame of a disjoint union of three coloured surfaces that is made of three frames is so in both
ways, and so are its states.

## Main results

* `FurtherTheory.GraphHQFT.Frame.IsPart.trans`: a part of a part is a part.
* `FurtherTheory.GraphHQFT.Frame.IsPart.assoc`: the frames of a union of three surfaces.
* `FurtherTheory.GraphHQFT.Frame.IsPair.assoc`: their states.
* `FurtherTheory.GraphHQFT.Frame.isPart_of_isEmpty`: the union with an empty surface.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Colouring

variable {G : Type w'} [Group G] {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {A B D AB BD ABD I J K IJ JK IJK : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace AB] [TopologicalSpace BD] [TopologicalSpace ABD]
  {τ₀ : I → C(stdSimplex ℝ (Fin 3), A)} {τ₁ : J → C(stdSimplex ℝ (Fin 3), B)}
  {τ₂ : K → C(stdSimplex ℝ (Fin 3), D)} {τ₃ : IJ → C(stdSimplex ℝ (Fin 3), AB)}
  {τ₄ : JK → C(stdSimplex ℝ (Fin 3), BD)} {τ₅ : IJK → C(stdSimplex ℝ (Fin 3), ABD)}
  {d₀ : I → Fin 3 → G} {d₁ : J → Fin 3 → G} {d₂ : K → Fin 3 → G} {d₃ : IJ → Fin 3 → G}
  {d₄ : JK → Fin 3 → G} {d₅ : IJK → Fin 3 → G} {c₀ : Colouring τ₀ d₀ R} {c₁ : Colouring τ₁ d₁ R}
  {c₂ : Colouring τ₂ d₂ R} {c₃ : Colouring τ₃ d₃ R} {c₄ : Colouring τ₄ d₄ R}
  {c₅ : Colouring τ₅ d₅ R}

/-- **A colouring that is made of three colourings** is so in both ways. -/
theorem IsUnion.assoc {i : A → AB} {j : B → AB} {i' : AB → ABD} {j' : D → ABD} {l : B → BD}
    {r : D → BD} {l' : A → ABD} {r' : BD → ABD} (h₁ : ∀ a, i' (i a) = l' a)
    (h₂ : ∀ b, i' (j b) = r' (l b)) (h₃ : ∀ d, j' d = r' (r d)) (hp : IsUnion i j c₀ c₁ c₃)
    (hq : IsUnion l r c₁ c₂ c₄) (hr : IsUnion l' r' c₀ c₄ c₅) : IsUnion i' j' c₃ c₂ c₅ where
  exists_left t := by
    obtain ⟨a, h, hl, hs⟩ | ⟨b, h, hl, hs⟩ := hp.match_or t
    · obtain ⟨t', h', hl', hs'⟩ := hr.exists_left a
      exact ⟨t', fun q => by rw [h', h, h₁], hl'.trans hl.symm, hs'.trans hs.symm⟩
    · obtain ⟨s, h', hl', hs'⟩ := hq.exists_left b
      obtain ⟨t', h'', hl'', hs''⟩ := hr.exists_right s
      exact ⟨t', fun q => by rw [h'', h', h, h₂], hl''.trans (hl'.trans hl.symm),
        hs''.trans (hs'.trans hs.symm)⟩
  exists_right t := by
    obtain ⟨s, h', hl', hs'⟩ := hq.exists_right t
    obtain ⟨t', h'', hl'', hs''⟩ := hr.exists_right s
    exact ⟨t', fun q => by rw [h'', h', h₃], hl''.trans hl', hs''.trans hs'⟩
  match_or t := by
    obtain ⟨a, h, hl, hs⟩ | ⟨s, h, hl, hs⟩ := hr.match_or t
    · obtain ⟨t', h', hl', hs'⟩ := hp.exists_left a
      exact .inl ⟨t', fun q => by rw [h, h', h₁], hl.trans hl'.symm, hs.trans hs'.symm⟩
    · obtain ⟨b, h', hl', hs'⟩ | ⟨d, h', hl', hs'⟩ := hq.match_or s
      · obtain ⟨t', h'', hl'', hs''⟩ := hp.exists_right b
        exact .inl ⟨t', fun q => by rw [h, h', h'', h₂], hl.trans (hl'.trans hl''.symm),
          hs.trans (hs'.trans hs''.symm)⟩
      · exact .inr ⟨d, fun q => by rw [h, h', h₃], hl.trans hl', hs.trans hs'⟩

end FurtherTheorems.GraphHQFT.Colouring

namespace FurtherTheory.GraphHQFT.Frame

/-- A chain of isomorphisms and equalities, regrouped. -/
theorem eq_trans_iff {C : Type u} [Category.{v} C] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : C} (I : A₀ ≅ A₁)
    (e₁ : A₁ = A₂) (J : A₂ ≅ A₃) (e₂ : A₃ = A₄) (e₃ : A₄ = A₅) (K : A₅ ≅ A₆) (e₄ : A₆ = A₇)
    (L : A₂ ≅ A₈) (e₅ : A₈ = A₇) :
    L = J ≪≫ eqToIso (e₂.trans e₃) ≪≫ K ≪≫ eqToIso (e₄.trans e₅.symm) ↔
      I ≪≫ eqToIso e₁ ≪≫ L ≪≫ eqToIso e₅ =
        (I ≪≫ eqToIso e₁ ≪≫ J ≪≫ eqToIso e₂) ≪≫ eqToIso e₃ ≪≫ K ≪≫ eqToIso e₄ := by
  subst e₁ e₂ e₃ e₄ e₅
  simp [Iso.ext_iff]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

section Trans

variable {L M N : ColouredSurface S φ} {U : Set M.M} {V W : Set N.M} {i : L.IsoOnto M U}
  {j : M.IsoOnto N V} {hW : j.toFun '' U = W} {a : Frame L} {b : Frame M} {c : Frame N}

/-- The isomorphisms of the colours of equal tracks with those of their images agree. -/
theorem colourIso_eq {m : M.marks} {t t' : Σ p, M.Track p m} (h : t = t')
    (τ : N.Track (j.point t.1) (j.mark m)) (hτ : j.track t.2 = τ) :
    ∃ e e', j.colourIso t.2 τ hτ = eqToIso e ≪≫ j.colourIso t'.2 _ rfl ≪≫ eqToIso e' := by
  subst h hτ
  exact ⟨rfl, rfl, by simp⟩

/-- **A part of a part is a part.** -/
theorem IsPart.trans (ha : a.IsPart i b) (hb : b.IsPart j c) : a.IsPart (i.trans j hW) c where
  tile_eq m q := (hb.tile_eq (i.mark m) q).trans (congrArg j.toFun (ha.tile_eq m q))
  map_eq m := (hb.map_eq (i.offMarks m)).trans (ha.map_eq m)
  path_eq m t := (hb.path_eq (i.offMarks m) t).trans (ha.path_eq m t)
  track_eq m := ((hb.track_eq (i.mark m)).trans (congrArg (fun t : Σ p, M.Track p (i.mark m) =>
    (⟨_, j.track t.2⟩ : Σ p, N.Track p (j.mark (i.mark m)))) (ha.track_eq m))).trans
      (congrArg (Sigma.mk _) (MarkedSurface.IsoOnto.track_trans _ _ hW _).symm)
  objectIso_eq m := by
    obtain ⟨e₁, e₂, h⟩ := ha.objectIso_eq m
    obtain ⟨e₃, e₄, h'⟩ := hb.objectIso_eq (i.mark m)
    obtain ⟨e₅, e₆, h''⟩ := colourIso_eq (j := j) (ha.track_eq m).symm
      ((i.trans j hW).track (a.track m)) (MarkedSurface.IsoOnto.track_trans _ _ hW _).symm
    refine ⟨e₆.symm.trans e₃, e₄.trans e₂, h.trans (((eq_trans_iff _ e₁ _ e₆ (e₆.symm.trans e₃) _
      (e₄.trans e₂) _ e₂).1 h').trans ?_)⟩
    exact congrArg (fun J => (i.colourIso (a.track m) _ rfl ≪≫ J) ≪≫ eqToIso _ ≪≫
      c.objectIso (j.mark (i.mark m)) ≪≫ eqToIso _) h''.symm
  tri_side m o q := (hb.tri_side (i.mark m) o q).trans (congrArg j.toFun (ha.tri_side m o q))
  side_snd m o := (hb.side_snd (i.mark m) o).trans (ha.side_snd m o)

/-- If the frame `a` is a part of `b` and of `c`, then `b` agrees with `c` at its marked points. -/
theorem IsPart.of_trans (ha : a.IsPart i b) (hc : a.IsPart (i.trans j hW) c) (m : L.marks) :
    (∀ q, c.tile (j.mark (i.mark m)) q = j.toFun (b.tile (i.mark m) q)) ∧
      (⟨_, c.track (j.mark (i.mark m))⟩ : Σ p, N.Track p (j.mark (i.mark m))) =
        ⟨_, j.track (b.track (i.mark m))⟩ ∧
      (∃ e e', b.objectIso (i.mark m) = j.colourIso (b.track (i.mark m)) _ rfl ≪≫ eqToIso e ≪≫
        c.objectIso (j.mark (i.mark m)) ≪≫ eqToIso e') ∧
      (∀ o q, c.tri (c.side (j.mark (i.mark m), o)).1 q =
        j.toFun (b.tri (b.side (i.mark m, o)).1 q)) ∧
      ∀ o, (c.side (j.mark (i.mark m), o)).2 = (b.side (i.mark m, o)).2 := by
  refine ⟨fun q => (hc.tile_eq m q).trans (congrArg j.toFun (ha.tile_eq m q)).symm, ?_, ?_,
    fun o q => (hc.tri_side m o q).trans (congrArg j.toFun (ha.tri_side m o q)).symm,
    fun o => (hc.side_snd m o).trans (ha.side_snd m o).symm⟩
  · refine ((hc.track_eq m).trans
      (congrArg (Sigma.mk _) (MarkedSurface.IsoOnto.track_trans _ _ hW _))).trans ?_
    exact congrArg (fun t : Σ p, M.Track p (i.mark m) =>
      (⟨_, j.track t.2⟩ : Σ p, N.Track p (j.mark (i.mark m)))) (ha.track_eq m).symm
  · obtain ⟨e₁, e₂, h⟩ := ha.objectIso_eq m
    obtain ⟨e₃, e₄, h'⟩ := hc.objectIso_eq m
    obtain ⟨e₅, e₆, h''⟩ := colourIso_eq (j := j) (ha.track_eq m).symm
      ((i.trans j hW).track (a.track m)) (MarkedSurface.IsoOnto.track_trans _ _ hW _).symm
    refine ⟨e₆.trans e₃, e₄.trans e₂.symm, (eq_trans_iff _ e₁ _ e₆ e₃ _ e₄ _ e₂).2
      (h.symm.trans (h'.trans ?_))⟩
    exact congrArg (fun J => (i.colourIso (a.track m) _ rfl ≪≫ J) ≪≫ eqToIso _ ≪≫
      c.objectIso (j.mark (i.mark m)) ≪≫ eqToIso _) h''

end Trans

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [RightRigidCategory γ.GCentre] {R : Reps k γ}

/-- Both parts of a pair of states may be exchanged. -/
theorem IsPair.symm {M N L : ColouredSurface S φ} {D : M.DisjointUnion N L} {a : Frame M}
    {b : Frame N} {f : Frame L} {s : a.State R} {t : b.State R} {r : f.State R}
    (h : IsPair D s t r) : IsPair D.symm t s r where
  isUnion := ⟨h.1.exists_right, h.1.exists_left, fun t => (h.1.match_or t).symm⟩
  left := h.right
  right := h.left

section Assoc

variable {L M N LM MN LMN : ColouredSurface S φ} {D₁ : L.DisjointUnion M LM}
  {D₂ : LM.DisjointUnion N LMN} {E₁ : M.DisjointUnion N MN} {E₂ : L.DisjointUnion MN LMN} {hL hM hN}
  (h₁ : D₁.i.trans D₂.i hL = E₂.i) (h₂ : D₁.j.trans D₂.i hM = E₁.i.trans E₂.j rfl)
  (h₃ : D₂.j = E₁.j.trans E₂.j hN) {a : Frame L} {b : Frame M} {c : Frame N} {g : Frame LM}
  {h : Frame MN} {f : Frame LMN}

include h₁ h₂ h₃

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [RightRigidCategory γ.GCentre] in
/-- **A frame that is made of three frames** is so in both ways. -/
theorem IsPart.assoc (ha : a.IsPart D₁.i g) (hb : b.IsPart D₁.j g) (hb' : b.IsPart E₁.i h)
    (hc : c.IsPart E₁.j h) (ha' : a.IsPart E₂.i f) (hh : h.IsPart E₂.j f) :
    g.IsPart D₂.i f ∧ c.IsPart D₂.j f := by
  rw [← h₁] at ha'
  have hb'' : b.IsPart (D₁.j.trans D₂.i hM) f := h₂ ▸ hb'.trans hh
  refine ⟨⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_,
    fun m => ?_⟩, h₃ ▸ hc.trans hh⟩
  · obtain ⟨m | m, rfl⟩ := D₁.bijective_mark.2 m
    exacts [(ha.of_trans ha' m).1, (hb.of_trans hb'' m).1]
  · obtain ⟨m | m, rfl⟩ := D₁.bijective_offMarks.2 m
    exacts [(ha'.map_eq m).trans (ha.map_eq m).symm, (hb''.map_eq m).trans (hb.map_eq m).symm]
  · obtain ⟨m | m, rfl⟩ := D₁.bijective_offMarks.2 m
    exacts [fun t => (ha'.path_eq m t).trans (ha.path_eq m t).symm,
      fun t => (hb''.path_eq m t).trans (hb.path_eq m t).symm]
  · obtain ⟨m | m, rfl⟩ := D₁.bijective_mark.2 m
    exacts [(ha.of_trans ha' m).2.1, (hb.of_trans hb'' m).2.1]
  · obtain ⟨m | m, rfl⟩ := D₁.bijective_mark.2 m
    exacts [(ha.of_trans ha' m).2.2.1, (hb.of_trans hb'' m).2.2.1]
  · obtain ⟨m | m, rfl⟩ := D₁.bijective_mark.2 m
    exacts [(ha.of_trans ha' m).2.2.2.1, (hb.of_trans hb'' m).2.2.2.1]
  · obtain ⟨m | m, rfl⟩ := D₁.bijective_mark.2 m
    exacts [(ha.of_trans ha' m).2.2.2.2, (hb.of_trans hb'' m).2.2.2.2]

/-- **A state that is made of three states** is so in both ways. -/
theorem IsPair.assoc {s : a.State R} {t : b.State R} {u : c.State R} {p : g.State R} {q : h.State R}
    {r : f.State R} (hp : IsPair D₁ s t p) (hq : IsPair E₁ t u q) (hr : IsPair E₂ s q r) :
    IsPair D₂ p u r := by
  have e₁ : ∀ m, D₂.i.toFun (D₁.i.toFun m) = E₂.i.toFun m := fun m =>
    congrArg (fun f : L.IsoOnto LMN _ => f.toFun m) h₁
  have e₂ : ∀ m, D₂.i.toFun (D₁.j.toFun m) = E₂.j.toFun (E₁.i.toFun m) := fun m =>
    congrArg (fun f : M.IsoOnto LMN _ => f.toFun m) h₂
  have e₃ : ∀ m, D₂.j.toFun m = E₂.j.toFun (E₁.j.toFun m) := fun m =>
    congrArg (fun f : N.IsoOnto LMN _ => f.toFun m) h₃
  refine ⟨hp.isUnion.assoc e₁ e₂ e₃ hq.isUnion hr.isUnion, fun m => ?_, fun m => ?_⟩
  · obtain ⟨m | m, rfl⟩ := D₁.bijective_mark.2 m
    · have h : D₂.i.mark (D₁.i.mark m) = E₂.i.mark m := Subtype.ext (e₁ m)
      exact ((congrArg (fun m => (r.2 m : ℕ)) h).trans (hr.left m)).trans (hp.left m).symm
    · have h : D₂.i.mark (D₁.j.mark m) = E₂.j.mark (E₁.i.mark m) := Subtype.ext (e₂ m)
      exact ((congrArg (fun m => (r.2 m : ℕ)) h).trans (hr.right _)).trans
        ((hq.left m).trans (hp.right m).symm)
  · have h : D₂.j.mark m = E₂.j.mark (E₁.j.mark m) := Subtype.ext (e₃ m)
    exact ((congrArg (fun m => (r.2 m : ℕ)) h).trans (hr.right _)).trans (hq.right m)

end Assoc

/-- **A frame is made of itself and one of an empty surface.** -/
theorem isPart_of_isEmpty {M N : ColouredSurface S φ} (D : M.DisjointUnion N M) (hM)
    (hN : IsEmpty N.M) (h : D.i = .refl M hM) (a : Frame M) (b : Frame N) :
    a.IsPart D.i a ∧ b.IsPart D.j a ∧ ∀ (s : a.State R) (t : b.State R), IsPair D s t s := by
  have e : ∀ m, m = D.i.toFun m := fun m => by
    rw [h]
    rfl
  refine ⟨?_, ⟨fun m => hN.elim m, fun m => hN.elim m, fun m => hN.elim m, fun m => hN.elim m,
    fun m => hN.elim m, fun m => hN.elim m, fun m => hN.elim m⟩, fun s t => ⟨⟨fun m =>
      ⟨m, fun q => e _, rfl, rfl⟩, fun m => hN.elim (b.tri m stdSimplex.barycenter), fun m =>
        .inl ⟨m, fun q => e _, rfl, rfl⟩⟩, fun m => ?_, fun m => hN.elim m⟩⟩
  · rw [h]
    have H := fun m => MarkedSurface.IsoOnto.track_refl (M := M.toMarkedSurface) hM (a.track m)
    exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun m => congrArg (Sigma.mk _) (H m).symm,
      fun m => ⟨congrArg M.colour (H m), rfl, (Iso.ext (by simp) : a.objectIso m =
        eqToIso (congrArg M.colour (H m).symm) ≪≫ eqToIso (congrArg M.colour (H m)) ≪≫
          a.objectIso m ≪≫ eqToIso rfl)⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · exact congrArg (fun m => (s.2 m : ℕ)) (Subtype.ext (e m).symm : D.i.mark m = m)

end FurtherTheory.GraphHQFT.Frame

end

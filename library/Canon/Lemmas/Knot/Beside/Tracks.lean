/-
The step of a union of frames and what it tracks.
-/
import Canon.Lemmas.Knot.Beside.FrameFacts
import Canon.Lemmas.Knot.Beside.Frame

/-!
# A step with a still code beside it

A step between two codes gives one between their unions with a third code: the darts and free
loops of the third code stay what they are.  It tracks, between unions with one frame of the third
code, what the given step tracks between the frames.

## Main definitions and results

* `Knot.MovieStep.beside`: the step between the unions.
* `Knot.TracksFamily.beside`, `Knot.TracksStatic.beside`: it follows the family, and keeps what
  is common, beside a still frame.
-/

open scoped Manifold ContDiff
open Diagram

noncomputable section

namespace Knot

variable {X Y P W W' : Σ P : PD, P.Orientation}

/-- The step between two unions with one code: the given step on the first codes, and nothing
changed on the code beside them. -/
def MovieStep.beside (u : CodeUnion X P W) (u' : CodeUnion Y P W') (s : MovieStep X Y) :
    MovieStep W W' :=
  (s.kind, fun d d' => Sum.LiftRel s.dart Eq (u.dart.symm d) (u'.dart.symm d'),
    fun j j' => Sum.LiftRel s.loop Eq (u.loop.symm j) (u'.loop.symm j'),
    fun j d' => ∃ a b, u.loop.symm j = .inl a ∧ u'.dart.symm d' = .inl b ∧ s.loopDart a b,
    fun d j' => ∃ a b, u.dart.symm d = .inl a ∧ u'.loop.symm j' = .inl b ∧ s.dartLoop a b)

/-- Beside a code, the step that changes nothing changes nothing. -/
theorem MovieStep.beside_id (u : CodeUnion X P W) (k : MoveKind) :
    MovieStep.beside u u ((k, Eq, Eq, fun _ _ => False, fun _ _ => False) : MovieStep X X) =
      ((k, Eq, Eq, fun _ _ => False, fun _ _ => False) : MovieStep W W) := by
  have h : ∀ {α β : Type} (a b : α ⊕ β), Sum.LiftRel Eq Eq a b ↔ a = b := by
    rintro α β (a | a) (b | b) <;> simp
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    funext a b <;>
      simp [MovieStep.beside, MovieStep.dart, MovieStep.loop, MovieStep.loopDart,
        MovieStep.dartLoop, h]

/-- Bijections of the numbers of the first components and of the last ones, side by side. -/
def besideEquiv {m n k : ℕ} (e : Fin m ≃ Fin n) : Fin (m + k) ≃ Fin (n + k) :=
  finSumFinEquiv.symm.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv)

@[simp] theorem besideEquiv_castAdd {m n k : ℕ} (e : Fin m ≃ Fin n) (i : Fin m) :
    besideEquiv (k := k) e (Fin.castAdd k i) = Fin.castAdd k (e i) := by
  simp [besideEquiv]

@[simp] theorem besideEquiv_natAdd {m n k : ℕ} (e : Fin m ≃ Fin n) (j : Fin k) :
    besideEquiv (k := k) e (Fin.natAdd m j) = Fin.natAdd n j := by
  simp [besideEquiv]

theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

theorem CodeUnion.rot_dart_inl (u : CodeUnion X P W) (a : X.1.Dart) :
    W.1.rot (u.dart (.inl a)) = u.dart (.inl (X.1.rot a)) := rfl

theorem CodeUnion.rot_dart_inr (u : CodeUnion X P W) (b : P.1.Dart) :
    W.1.rot (u.dart (.inr b)) = u.dart (.inr (P.1.rot b)) := rfl

theorem CodeUnion.out_dart_inl (u : CodeUnion X P W) (a : X.1.Dart) :
    W.2.out (u.dart (.inl a)) = X.2.out a := u.out_inl a.1 a.2

theorem CodeUnion.out_dart_inr (u : CodeUnion X P W) (b : P.1.Dart) :
    W.2.out (u.dart (.inr b)) = P.2.out b := u.out_inr b.1 b.2

namespace Frame

variable (u : CodeUnion X P W) (F : Frame X) (Z : Frame P) (h : F.diagram.Apart Z.diagram)

theorem beside_comp_inl (a : X.1.Dart) :
    (F.beside u Z h).comp (u.dart (.inl a)) = Fin.castAdd Z.n (F.comp a) :=
  besideComp_inl u F Z a.1 a.2

theorem beside_comp_inr (b : P.1.Dart) :
    (F.beside u Z h).comp (u.dart (.inr b)) = Fin.natAdd F.n (Z.comp b) :=
  besideComp_inr u F Z b.1 b.2

theorem beside_par_inl (a : X.1.Dart) : (F.beside u Z h).par (u.dart (.inl a)) = F.par a :=
  besidePar_inl u F Z a.1 a.2

theorem beside_par_inr (b : P.1.Dart) : (F.beside u Z h).par (u.dart (.inr b)) = Z.par b :=
  besidePar_inr u F Z b.1 b.2

theorem besideComp_dart_inl (a : X.1.Dart) :
    besideComp u F Z (u.dart (.inl a)) = Fin.castAdd Z.n (F.comp a) := besideComp_inl u F Z a.1 a.2

theorem besideComp_dart_inr (b : P.1.Dart) :
    besideComp u F Z (u.dart (.inr b)) = Fin.natAdd F.n (Z.comp b) := besideComp_inr u F Z b.1 b.2

theorem besidePar_dart_inl (a : X.1.Dart) : besidePar u F Z (u.dart (.inl a)) = F.par a :=
  besidePar_inl u F Z a.1 a.2

theorem besidePar_dart_inr (b : P.1.Dart) : besidePar u F Z (u.dart (.inr b)) = Z.par b :=
  besidePar_inr u F Z b.1 b.2

theorem beside_dartPoint_inl (a : X.1.Dart) :
    (F.beside u Z h).dartPoint (u.dart (.inl a)) = F.dartPoint a := by
  rw [dartPoint, beside_comp_inl, beside_par_inl, dartPoint]
  exact congrFun (PlaneDiagram.beside_castAdd (h := h) _) _

theorem beside_dartPoint_inr (b : P.1.Dart) :
    (F.beside u Z h).dartPoint (u.dart (.inr b)) = Z.dartPoint b := by
  rw [dartPoint, beside_comp_inr, beside_par_inr, dartPoint]
  exact congrFun (PlaneDiagram.beside_natAdd (h := h) _) _

theorem beside_dartDir_inl (a : X.1.Dart) :
    (F.beside u Z h).dartDir (u.dart (.inl a)) = F.dartDir a := by
  rw [dartDir, beside_comp_inl, beside_par_inl, dartDir, u.out_dart_inl]
  show (if _ then deriv (F.diagram.beside Z.diagram h (Fin.castAdd _ _)) _
    else -deriv (F.diagram.beside Z.diagram h (Fin.castAdd _ _)) _) = _
  rw [PlaneDiagram.beside_castAdd]

theorem beside_dartDir_inr (b : P.1.Dart) :
    (F.beside u Z h).dartDir (u.dart (.inr b)) = Z.dartDir b := by
  rw [dartDir, beside_comp_inr, beside_par_inr, dartDir, u.out_dart_inr]
  show (if _ then deriv (F.diagram.beside Z.diagram h (Fin.natAdd _ _)) _
    else -deriv (F.diagram.beside Z.diagram h (Fin.natAdd _ _)) _) = _
  rw [PlaneDiagram.beside_natAdd]

theorem beside_strand_inl (a : X.1.Dart) :
    (F.beside u Z h).strand (u.dart (.inl a)) = F.strand a := by
  ext x
  simp only [strand, beside_comp_inl, beside_par_inl, Set.mem_ofPred_eq]
  rw [u.out_dart_inl]
  simp only [beside_diagram, PlaneDiagram.beside_castAdd]
  refine exists_congr fun θ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun θ' _ => not_congr ?_
  exact (PlaneDiagram.beside_castAdd (h := h) _ ▸ PlaneDiagram.mem_crossings_beside_castAdd (h := h)
    _ _ :)

theorem beside_strand_inr (b : P.1.Dart) :
    (F.beside u Z h).strand (u.dart (.inr b)) = Z.strand b := by
  ext x
  simp only [strand, beside_comp_inr, beside_par_inr, Set.mem_ofPred_eq]
  rw [u.out_dart_inr]
  simp only [beside_diagram, PlaneDiagram.beside_natAdd]
  refine exists_congr fun θ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun θ' _ => not_congr ?_
  exact (PlaneDiagram.beside_natAdd (h := h) _ ▸ PlaneDiagram.mem_crossings_beside_natAdd (h := h) _
    _ :)

theorem beside_range_loop_inl (j : Fin X.1.loops) :
    Set.range ((F.beside u Z h).diagram ((F.beside u Z h).loop (u.loop (.inl j)))) =
      Set.range (F.diagram (F.loop j)) := by
  rw [beside_loop_inl]
  exact congrArg Set.range (PlaneDiagram.beside_castAdd (h := h) _)

theorem beside_range_loop_inr (j : Fin P.1.loops) :
    Set.range ((F.beside u Z h).diagram ((F.beside u Z h).loop (u.loop (.inr j)))) =
      Set.range (Z.diagram (Z.loop j)) := by
  rw [beside_loop_inr]
  exact congrArg Set.range (PlaneDiagram.beside_natAdd (h := h) _)

end Frame

variable {u : CodeUnion X P W} {u' : CodeUnion Y P W'} {F : Frame X} {G : Frame Y} {Z : Frame P}
  {s : MovieStep X Y}

/-- What it is for a family of unions to carry a dart, in the components and parameters of the
union. -/
theorem carriesDart_beside_def (hF : F.diagram.Apart Z.diagram) (hG : G.diagram.Apart Z.diagram)
    (Φ' : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (F.n + Z.n))
    (e' : Fin (F.n + Z.n) ≃ Fin (G.n + Z.n)) (d : W.1.Dart) (d' : W'.1.Dart) :
    CarriesDart (F.beside u Z hF) (G.beside u' Z hG) Φ' e' d d' ↔
      Frame.besideComp u' G Z d' = e' (Frame.besideComp u F Z d) ∧
      Frame.besideComp u' G Z (W'.1.rot d') = e' (Frame.besideComp u F Z (W.1.rot d)) ∧
      W'.2.out d' = W.2.out d ∧
      ∃ p q : ℝ → ℝ, ContinuousOn p (Set.Icc 0 1) ∧ ContinuousOn q (Set.Icc 0 1) ∧
        p 0 = Frame.besidePar u F Z d ∧ q 0 = Frame.besidePar u F Z (W.1.rot d) ∧
        ((p 1 : ℝ) : Real.Angle) = (Frame.besidePar u' G Z d' : ℝ) ∧
        ((q 1 : ℝ) : Real.Angle) = (Frame.besidePar u' G Z (W'.1.rot d') : ℝ) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          vertProj (Φ' t (Frame.besideComp u F Z d) (p t)) =
              vertProj (Φ' t (Frame.besideComp u F Z (W.1.rot d)) (q t)) ∧
            ¬ SameParam (Frame.besideComp u F Z d) (Frame.besideComp u F Z (W.1.rot d)) (p t)
              (q t) := Iff.rfl

/-- A family with a still link beside it carries the darts that the two families carry. -/
theorem carriesDart_beside_iff (hF : F.diagram.Apart Z.diagram) (hG : G.diagram.Apart Z.diagram)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {Φ' : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (F.n + Z.n)}
    {e : Fin F.n ≃ Fin G.n}
    (hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i θ, Φ' t (Fin.castAdd Z.n i) θ = Φ t i θ)
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j θ, Φ' t (Fin.natAdd F.n j) θ = Z.link j θ)
    (a : X.1.Dart ⊕ P.1.Dart) (b : Y.1.Dart ⊕ P.1.Dart) :
    CarriesDart (F.beside u Z hF) (G.beside u' Z hG) Φ' (besideEquiv e) (u.dart a) (u'.dart b) ↔
      Sum.LiftRel (CarriesDart F G Φ e) Eq a b := by
  rw [carriesDart_beside_def]
  rcases a with a | a <;> rcases b with b | b
  · simp only [CarriesDart, Sum.liftRel_inl_inl, CodeUnion.rot_dart_inl, Frame.besideComp_dart_inl,
      Frame.besidePar_dart_inl, besideEquiv_castAdd, Fin.castAdd_inj, CodeUnion.out_dart_inl,
      sameParam_castAdd_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun p => exists_congr fun q => ?_
    simp +contextual [hl]
  · simp only [Sum.not_liftRel_inl_inr, Frame.besideComp_dart_inl, Frame.besideComp_dart_inr,
      besideEquiv_castAdd, (castAdd_ne_natAdd _ _).symm, false_and]
  · simp only [Sum.not_liftRel_inr_inl, Frame.besideComp_dart_inl, Frame.besideComp_dart_inr,
      besideEquiv_natAdd, castAdd_ne_natAdd, false_and]
  · rw [Sum.liftRel_inr_inr, eq_comm (a := a), ← carriesDart_still_iff Z Z (Φ := fun _ => Z.link)
      (e := Equiv.refl _) (fun _ _ i r => (Z.isProjectionOf.1 i r).symm) (fun _ => rfl)
      (fun _ => rfl) a b]
    simp only [CarriesDart, CodeUnion.rot_dart_inr, Frame.besideComp_dart_inr,
      Frame.besidePar_dart_inr, besideEquiv_natAdd, Fin.natAdd_inj, CodeUnion.out_dart_inr,
      sameParam_natAdd_iff, Equiv.refl_apply]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun p => exists_congr fun q => ?_
    simp +contextual [hr]

/-- Beside a still frame the step follows the family of the unions. -/
theorem TracksFamily.beside {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    F.n}
    {e : Fin F.n ≃ Fin G.n} (hs : TracksFamily F G Φ e s)
    (hF : F.diagram.Apart Z.diagram) (hG : G.diagram.Apart Z.diagram)
    {Φ' : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (F.n + Z.n)}
    (hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i θ, Φ' t (Fin.castAdd Z.n i) θ = Φ t i θ)
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j θ, Φ' t (Fin.natAdd F.n j) θ = Z.link j θ) :
    TracksFamily (F.beside u Z hF) (G.beside u' Z hG) Φ' (besideEquiv e) (s.beside u u') := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hloopF : ∀ j, besideEquiv e ((F.beside u Z hF).loop (u.loop j)).1 =
      Sum.elim (fun j => Fin.castAdd Z.n (e (F.loop j).1))
        (fun j => Fin.natAdd G.n (Z.loop j).1) j := by
    rintro (j | j)
    · exact (congrArg _ (Frame.beside_loop_inl u F Z hF j)).trans (besideEquiv_castAdd e _)
    · exact (congrArg _ (Frame.beside_loop_inr u F Z hF j)).trans (besideEquiv_natAdd e _)
  have hloopG : ∀ j, ((G.beside u' Z hG).loop (u'.loop j)).1 =
      Sum.elim (fun j => Fin.castAdd Z.n (G.loop j).1) (fun j => Fin.natAdd G.n (Z.loop j).1) j :=
        by
    rintro (j | j)
    · exact Frame.beside_loop_inl u' G Z hG j
    · exact Frame.beside_loop_inr u' G Z hG j
  have hcompF : ∀ d, besideEquiv e (Frame.besideComp u F Z (u.dart d)) =
      Sum.elim (fun d => Fin.castAdd Z.n (e (F.comp d))) (fun d => Fin.natAdd G.n (Z.comp d)) d :=
        by
    rintro (d | d)
    · rw [Frame.besideComp_dart_inl, besideEquiv_castAdd]; rfl
    · rw [Frame.besideComp_dart_inr, besideEquiv_natAdd]; rfl
  have hcompG : ∀ d, Frame.besideComp u' G Z (u'.dart d) =
      Sum.elim (fun d => Fin.castAdd Z.n (G.comp d)) (fun d => Fin.natAdd G.n (Z.comp d)) d := by
    rintro (d | d)
    · exact Frame.besideComp_dart_inl u' G Z d
    · exact Frame.besideComp_dart_inr u' G Z d
  refine ⟨fun d d' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
  · obtain ⟨a, rfl⟩ := u.dart.surjective d
    obtain ⟨b, rfl⟩ := u'.dart.surjective d'
    rw [carriesDart_beside_iff hF hG hl hr]
    show Sum.LiftRel s.dart Eq (u.dart.symm _) (u'.dart.symm _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases a with a | a <;> rcases b with b | b <;> simp [h1]
  · obtain ⟨a, rfl⟩ := u.loop.surjective j
    obtain ⟨b, rfl⟩ := u'.loop.surjective j'
    show Sum.LiftRel s.loop Eq (u.loop.symm _) (u'.loop.symm _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine Iff.trans ?_ (Iff.of_eq (congrArg₂ (fun x y : Fin (G.n + Z.n) => x = y) (hloopG b).symm
      (hloopF a).symm))
    rcases a with a | a <;> rcases b with b | b <;>
      simp [h2, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, Subtype.ext_iff.symm,
        Z.loop.injective.eq_iff, eq_comm]
  · obtain ⟨a, rfl⟩ := u.loop.surjective j
    obtain ⟨b, rfl⟩ := u'.dart.surjective d'
    show (∃ a' b', u.loop.symm _ = Sum.inl a' ∧ u'.dart.symm _ = Sum.inl b' ∧ _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine Iff.trans ?_ (Iff.of_eq (congrArg₂ (fun x y : Fin (G.n + Z.n) => x = y) (hcompG b).symm
      (hloopF a).symm))
    rcases a with a | a <;> rcases b with b | b <;>
      simp [h3, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, Z.comp_ne_loopComponent]
  · obtain ⟨a, rfl⟩ := u.dart.surjective d
    obtain ⟨b, rfl⟩ := u'.loop.surjective j'
    show (∃ a' b', u.dart.symm _ = Sum.inl a' ∧ u'.loop.symm _ = Sum.inl b' ∧ _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine Iff.trans ?_ (Iff.of_eq (congrArg₂ (fun x y : Fin (G.n + Z.n) => x = y) (hloopG b).symm
      (hcompF a).symm))
    rcases a with a | a <;> rcases b with b | b <;>
      simp [h4, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm,
        fun d j => (Z.comp_ne_loopComponent d j).symm]

/-- Beside a still frame the step keeps what the unions have in common. -/
theorem TracksStatic.beside (hs : TracksStatic F G s) (hF : F.diagram.Apart Z.diagram)
    (hG : G.diagram.Apart Z.diagram) :
    TracksStatic (F.beside u Z hF) (G.beside u' Z hG) (s.beside u u') := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hsF : ∀ a, ∀ x ∈ F.strand a, ∀ j t, x ≠ Z.diagram j t := fun a x hx j t e => by
    obtain ⟨θ, rfl⟩ := F.strand_subset_range a hx
    exact hF _ _ _ _ e
  have hsG : ∀ a, ∀ x ∈ G.strand a, ∀ j t, x ≠ Z.diagram j t := fun a x hx j t e => by
    obtain ⟨θ, rfl⟩ := G.strand_subset_range a hx
    exact hG _ _ _ _ e
  refine ⟨fun d d' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
  · obtain ⟨a, rfl⟩ := u.dart.surjective d
    obtain ⟨b, rfl⟩ := u'.dart.surjective d'
    show Sum.LiftRel s.dart Eq (u.dart.symm _) (u'.dart.symm _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Sum.liftRel_inl_inl, Sum.liftRel_inr_inr, Sum.not_liftRel_inl_inr,
        Sum.not_liftRel_inr_inl, Frame.beside_dartPoint_inl, Frame.beside_dartPoint_inr,
        Frame.beside_dartDir_inl, Frame.beside_dartDir_inr, h1]
    · exact iff_of_false not_false fun e => hF _ _ _ _ e.1
    · exact iff_of_false not_false fun e => hG _ _ _ _ e.1.symm
    · exact ⟨fun e => e ▸ ⟨rfl, SameRay.refl _⟩, fun e => Z.dart_ext_sameRay e.1 e.2⟩
  · obtain ⟨a, rfl⟩ := u.loop.surjective j
    obtain ⟨b, rfl⟩ := u'.loop.surjective j'
    show Sum.LiftRel s.loop Eq (u.loop.symm _) (u'.loop.symm _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Sum.liftRel_inl_inl, Sum.liftRel_inr_inr, Sum.not_liftRel_inl_inr,
        Sum.not_liftRel_inr_inl, Frame.beside_range_loop_inl, Frame.beside_range_loop_inr, h2]
    · refine iff_of_false not_false fun e => ?_
      obtain ⟨t, ht⟩ := e ▸ Set.mem_range_self (f := F.diagram (F.loop a)) 0
      exact hF _ _ _ _ ht.symm
    · refine iff_of_false not_false fun e => ?_
      obtain ⟨t, ht⟩ := e.symm ▸ Set.mem_range_self (f := G.diagram (G.loop b)) 0
      exact hG _ _ _ _ ht.symm
    · exact ⟨fun e => e ▸ rfl, Z.loop_ext_range⟩
  · obtain ⟨a, rfl⟩ := u.loop.surjective j
    obtain ⟨b, rfl⟩ := u'.dart.surjective d'
    show (∃ a' b', u.loop.symm _ = Sum.inl a' ∧ u'.dart.symm _ = Sum.inl b' ∧ _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Frame.beside_range_loop_inl, Frame.beside_range_loop_inr,
        Frame.beside_strand_inl, Frame.beside_strand_inr, Sum.inl.injEq, reduceCtorEq,
        exists_and_left, exists_eq_left', false_and, and_false, exists_false, h3]
    · refine iff_of_false not_false ?_
      rintro ⟨x, ⟨t, rfl⟩, hx⟩
      obtain ⟨θ, hθ⟩ := Z.strand_subset_range b hx
      exact hF _ _ _ _ hθ.symm
    · refine iff_of_false not_false ?_
      rintro ⟨x, ⟨t, rfl⟩, hx⟩
      exact hsG _ _ hx _ _ rfl
    · refine iff_of_false not_false ?_
      rintro ⟨x, hx, hx'⟩
      exact Set.disjoint_left.1 (Z.disjoint_loop_strand a b) hx hx'
  · obtain ⟨a, rfl⟩ := u.dart.surjective d
    obtain ⟨b, rfl⟩ := u'.loop.surjective j'
    show (∃ a' b', u.dart.symm _ = Sum.inl a' ∧ u'.loop.symm _ = Sum.inl b' ∧ _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Frame.beside_range_loop_inl, Frame.beside_range_loop_inr,
        Frame.beside_strand_inl, Frame.beside_strand_inr, Sum.inl.injEq, reduceCtorEq,
        exists_and_left, exists_eq_left', false_and, and_false, exists_false, h4]
    · refine iff_of_false not_false ?_
      rintro ⟨x, hx, t, rfl⟩
      exact hsF _ _ hx _ _ rfl
    · refine iff_of_false not_false ?_
      rintro ⟨x, hx, t, rfl⟩
      obtain ⟨θ, hθ⟩ := Z.strand_subset_range a hx
      exact hG _ _ _ _ hθ.symm
    · refine iff_of_false not_false ?_
      rintro ⟨x, hx, hx'⟩
      exact Set.disjoint_left.1 (Z.disjoint_loop_strand b a) hx' hx

end Knot

end

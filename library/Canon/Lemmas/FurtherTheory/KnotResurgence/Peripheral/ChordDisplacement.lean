/-
Displacement of a map to the circle along the curves of a cusp loop.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.LoopClass
import Canon.Lemmas.KnotResurgence.StraightenedCurve
import Canon.Lemmas.KnotResurgence.JoinedChords

/-!
# Displacement along chords

A simple curve of a loop meets the sides of the cusp triangles away from their middles.  Sliding
the crossing points to the middles keeps consecutive chords joined, so the total change of a lift of
a map of the surface to the circle is the same along the simple curve and along a realisation.

## Main result

* `SpineCalculus.Peripheral.lift_sub_eq_of_isSimpleRealization`: equal changes of lifts.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop Set
open scoped unitInterval

namespace SpineCalculus.Peripheral

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A chord as a curve in its truncation triangle. -/
def chordDot (π : Equiv.Perm (Fin 4)) (a b : Set.Ioo (0 : ℝ) 1) (s : I) : trianglePoints (π 0) :=
  ⟨chordPoint π a b s, (chordPoint_mem π a b s fun _ => False).1, by simp [chordPoint]⟩

/-- The chord depends continuously on the position and the parameter. -/
theorem continuous_chordDot (π : Equiv.Perm (Fin 4)) (a b : Set.Ioo (0 : ℝ) 1) :
    Continuous fun p : I × I => chordDot π (slide p.1 a) (slide p.1 b) p.2 := by
  refine (continuous_pi fun c => ?_).subtype_mk _
  simp only [chordPoint, slide, Function.comp_apply]
  generalize π.symm c = j
  fin_cases j <;> simp <;> fun_prop

/-- The point of the space at the parameter `s` of a chord of the step `i`. -/
def chordSpot (L : T.CuspLoop) (a b : Fin (L.n + 1) → Set.Ioo (0 : ℝ) 1) (i : Fin (L.n + 1))
    (s : I) : M :=
  surfaceMap T ⟨((L.step i).1, (L.step i).2 0), chordDot (L.step i).2 (a i) (b i) s⟩

/-- The point of a chord, as a point of the glued space. -/
theorem chordSpot_eq (L : T.CuspLoop) (a b : Fin (L.n + 1) → Set.Ioo (0 : ℝ) 1)
    (i : Fin (L.n + 1)) (s : I) :
    chordSpot L a b i s = T.homeo (Quot.mk _
      ⟨(L.step i).1, ⟨chordPoint (L.step i).2 (a i) (b i) s, chordPoint_mem _ _ _ _ _⟩⟩) :=
  surfaceMap_apply _

/-- The change along a path through chords of a lift is the sum of its changes on the chords. -/
theorem sum_lift_chord (hI : ∀ t a, T.ideal t a) (ℓ : C(T.truncationSurface, Circle))
    (G : ∀ t a, C(trianglePoints a, ℝ))
    (hG : ∀ t a x hx, Circle.exp (G t a x) = ℓ ⟨surfaceMap T ⟨(t, a), x⟩, hx⟩)
    {L : T.CuspLoop} (a b : Fin (L.n + 1) → Set.Ioo (0 : ℝ) 1) {y : M} (γ : Path y y)
    (hγ : ∀ i s, γ (time i s) = chordSpot L a b i s) (F : C(I, ℝ))
    (hF : ∀ s hs, Circle.exp (F s) = ℓ ⟨γ s, hs⟩) :
    F 1 - F 0 = ∑ i, (G (L.step i).1 ((L.step i).2 0) (chordDot (L.step i).2 (a i) (b i) 1) -
      G (L.step i).1 ((L.step i).2 0) (chordDot (L.step i).2 (a i) (b i) 0)) := by
  let e : ℕ → ℝ := fun j => Set.IccExtend zero_le_one F ((j : ℝ) / (L.n + 1))
  have hstep : ∀ i : Fin (L.n + 1),
      G (L.step i).1 ((L.step i).2 0) (chordDot (L.step i).2 (a i) (b i) 1) -
        G (L.step i).1 ((L.step i).2 0) (chordDot (L.step i).2 (a i) (b i) 0) =
        e (i + 1) - e i := by
    intro i
    have hc : Continuous fun s : I => time (L := L) i s := by
      unfold time; fun_prop
    have hd : Continuous fun s : I => chordDot (L.step i).2 (a i) (b i) s := by
      refine (continuous_pi fun c => ?_).subtype_mk _
      simp only [chordPoint, Function.comp_apply]
      generalize (L.step i).2.symm c = j
      fin_cases j <;> simp <;> fun_prop
    have h := sub_eq_sub_of_lifts ⟨_, (G (L.step i).1 ((L.step i).2 0)).continuous.comp hd⟩
      ⟨_, F.continuous.comp hc⟩ (fun s => by
        have hm : chordSpot L a b i s ∈ T.truncationSurface := surfaceMap_mem _ (hI _ _)
        exact (hG _ _ _ hm).trans
          ((congrArg ℓ (Subtype.ext (hγ i s).symm)).trans (hF _ ((hγ i s).symm ▸ hm)).symm)) 0 1
    rw [show e (i + 1) = F (time i 1) by
        simp only [e]; rw [← Set.IccExtend_val zero_le_one F (time i 1)]; simp [time],
      show e i = F (time i 0) by
        simp only [e]; rw [← Set.IccExtend_val zero_le_one F (time i 0)]; simp [time]]
    exact h
  rw [Finset.sum_congr rfl fun i _ => hstep i, Fin.sum_univ_eq_sum_range fun j => e (j + 1) - e j,
    Finset.sum_range_sub]
  have hn : ((L.n : ℝ) + 1) ≠ 0 := by positivity
  simp [e, div_self hn]

/-- **A simple curve and a realisation have lifts of equal change.** -/
theorem lift_sub_eq_of_isSimpleRealization (hI : ∀ t a, T.ideal t a)
    (ℓ : C(T.truncationSurface, Circle)) {L : T.CuspLoop} {x x' : M} {γ : Path x x}
    {γ' : Path x' x'} (hγ : L.IsRealization γ) (hγ' : L.IsSimpleRealization γ')
    (F F' : C(I, ℝ)) (hF : ∀ s hs, Circle.exp (F s) = ℓ ⟨γ s, hs⟩)
    (hF' : ∀ s hs, Circle.exp (F' s) = ℓ ⟨γ' s, hs⟩) :
    F 1 - F 0 = F' 1 - F' 0 := by
  choose G hG using exists_triangle_lift hI ℓ
  obtain ⟨hinj, a, b, hab⟩ := hγ'
  have hpath : ∀ i s, γ' (time i s) = chordSpot L a b i s := fun i s =>
    ((Path.extend_apply γ' (time i s).2).symm.trans (hab i s)).trans (chordSpot_eq L a b i s).symm
  let C : L.SimpleCurve :=
    ⟨x', γ', a, b, hinj, fun i s => (hpath i s).trans (chordSpot_eq L a b i s)⟩
  have hpath0 : ∀ i s,
      γ (time i s) = chordSpot L (fun _ => CuspLoop.half) (fun _ => CuspLoop.half) i s := by
    intro i s
    rw [chordSpot_eq]
    exact ((Path.extend_apply γ (time i s).2).symm.trans (hγ i s)).trans
      (congrArg (fun p => T.homeo (Quot.mk _ p))
        (Sigma.subtype_ext rfl (chordPoint_half _ _).symm))
  rw [sum_lift_chord hI ℓ G hG _ _ γ hpath0 F hF, sum_lift_chord hI ℓ G hG a b γ' hpath F' hF']
  -- the crossing points slide within their sides
  let g : Fin (L.n + 1) → I → I → ℝ := fun i u s =>
    G (L.step i).1 ((L.step i).2 0) (chordDot (L.step i).2 (slide u (a i)) (slide u (b i)) s)
  have hjoin : ∀ i, g i 1 1 - g i 0 1 = g (i + 1) 1 0 - g (i + 1) 0 0 := fun i => by
    have hk : ∀ (j : Fin (L.n + 1)) (s : I), Continuous fun u : I => g j u s := fun j s => by
      have hp : Continuous fun u : I => (u, s) := continuous_id.prodMk continuous_const
      have hd := (continuous_chordDot (L.step j).2 (a j) (b j)).comp hp
      exact (G (L.step j).1 ((L.step j).2 0)).continuous.comp hd
    refine sub_eq_sub_of_lifts ⟨fun u => g i u 1, hk i 1⟩ ⟨fun u => g (i + 1) u 0, hk (i + 1) 0⟩
      (fun u => ?_) 0 1
    have hm : ∀ j s, chordSpot L (fun j => slide u (a j)) (fun j => slide u (b j)) j s ∈
        T.truncationSurface := fun j s => surfaceMap_mem _ (hI _ _)
    refine (hG _ _ _ (hm i 1)).trans ((congrArg ℓ (Subtype.ext ?_)).trans
      (hG _ _ _ (hm (i + 1) 0)).symm)
    show chordSpot L (fun j => slide u (a j)) (fun j => slide u (b j)) i 1 =
      chordSpot L (fun j => slide u (a j)) (fun j => slide u (b j)) (i + 1) 0
    rw [chordSpot_eq, chordSpot_eq]
    refine congrArg T.homeo (mk_chordPoint_one L i ?_)
    have he : (a (i + 1) : ℝ) = if _ then (b i : ℝ) else 1 - b i := C.entry_succ i
    simp only [slide]
    rw [he]
    split_ifs <;> ring
  have hs0 : ∀ c, slide 0 c = CuspLoop.half := fun c =>
    Subtype.ext (by simp [slide, CuspLoop.half])
  have hs1 : ∀ c, slide 1 c = c := fun c => Subtype.ext (by simp [slide])
  have := Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) fun i => g i 1 0 - g i 0 0
  simp only [Equiv.coe_addRight, ← hjoin] at this
  simp only [g, hs0, hs1, Finset.sum_sub_distrib] at this ⊢
  linarith

end SpineCalculus.Peripheral

end

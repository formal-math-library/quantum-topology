/-
The circles of a coloured cycle step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FarCommutation
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEuler

/-!
# Circles of cycle steps

The triangles of a cycle step are those of walls over the two webs and of the membrane.  Its
spokes have two sides, so a circle runs along rims only: upright over a point at which the pigments
of one of the webs part, or in the middle plane over a pair of points at which the pigments of the
segments there and of the membrane part.  The latter are sides of the cycle, the two webs
having the same pigments elsewhere.  Neither convexity nor an embedding is used.

* `GlFoam.rimColours`: the pigments over a pair of points in the middle plane.
* `GlFoam.exists_circleSide_cycleStep_iff`: the edges of the circles.
* `GlFoam.SlabFoam.hasArcs_cycleStep`: they are the arcs of a step.
* `GlFoam.exists_corner_of_parted_rimColours`: parted rims are sides of the cycle.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

/-- The pigments that meet over a pair of points in the middle plane of a cycle step. -/
def rimColours (P : Fin n → ℝ × ℝ) (γ : Fin Γ.numEdges → Finset (Fin N))
    (γ' : Fin Γ'.numEdges → Finset (Fin N)) (S : Finset (Fin N)) (p q : ℝ × ℝ) :
    Set (Finset (Fin N)) :=
  {s | (∃ e, s(Γ.tail e, Γ.head e) = s(p, q) ∧ γ e = s) ∨
    (∃ e, s(Γ'.tail e, Γ'.head e) = s(p, q) ∧ γ' e = s) ∨
    ((∃ j, s(P j, P (j + 1)) = s(p, q)) ∧ S = s)}

/-- The pigments of one set do not part. -/
theorem not_parted_of_subsingleton {T : Set (Finset (Fin N))} (hT : T.Subsingleton) {i j : Fin N} :
    ¬ Parted T i j := by
  rintro ⟨⟨s, hs, hi, -⟩, t, ht, -, hti⟩
  exact hti (hT hs ht ▸ hi)

section Circles

variable {F : Foam ((ℝ × ℝ) × ℝ)} (φ : Fin (polygonSize Γ Γ' n) ≃ Fin F.numTriangles)
  (hv : ∀ t, F.vertex (φ t) = polygonVertex Γ Γ' P C t) {lab : Fin F.numTriangles → ℕ}
  (hfan : IsFanTriangulation F.vertex lab) (c : Colouring N F)
  {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {S : Finset (Fin N)} (hπ : ∀ t, c.pigments (φ t) = polygonPigments γ γ' S n t) {i j : Fin N}

include hv hπ

omit [NeZero n] hv in
/-- The pigments of the triangles with a given rim. -/
theorem colours_rim (E : Sym2 ((ℝ × ℝ) × ℝ)) :
    {T | ∃ u, s(F.vertex u 0, F.vertex u 1) = E ∧ c.pigments u = T} =
      {T | ∃ t, s(F.vertex (φ t) 0, F.vertex (φ t) 1) = E ∧ polygonPigments γ γ' S n t = T} := by
  ext T
  refine ⟨?_, fun ⟨t, ht, hT⟩ => ⟨φ t, ht, (hπ t).trans hT⟩⟩
  rintro ⟨u, hu, rfl⟩
  exact ⟨φ.symm u, by rwa [Equiv.apply_symm_apply], by rw [← hπ, Equiv.apply_symm_apply]⟩

/-- The pigments over an upright edge below. -/
theorem colours_lowerUpright (p : ℝ × ℝ) :
    {T | ∃ u, s(F.vertex u 0, F.vertex u 1) = s((p, (0 : ℝ)), (p, 1 / 2)) ∧ c.pigments u = T} =
      Γ.coloursAt γ p := by
  rw [colours_rim φ c hπ]
  ext T
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hv] at ht
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, k⟩, rfl⟩ | ⟨⟨e, k⟩, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨e, ?_, (polygonPigments_lower γ γ' S (n := n) (e, k)).symm⟩
      rw [polygonVertex_lower] at ht
      fin_cases k <;> simp [collarFan, Prod.ext_iff] at ht ⊢ <;> tauto
    · rw [polygonVertex_upper] at ht
      fin_cases k <;> simp [collarFan] at ht
    · rw [polygonVertex_membrane] at ht
      simp at ht
  · rintro ⟨e, he, rfl⟩
    rcases he with rfl | rfl
    · refine ⟨polygonLower Γ Γ' n (e, 1), ?_, polygonPigments_lower γ γ' S _⟩
      simp [hv, polygonVertex_lower, collarFan]
    · refine ⟨polygonLower Γ Γ' n (e, 3), ?_, polygonPigments_lower γ γ' S _⟩
      simp [hv, polygonVertex_lower, collarFan, Sym2.eq_swap]

/-- The pigments over an upright edge above. -/
theorem colours_upperUpright (p : ℝ × ℝ) :
    {T | ∃ u, s(F.vertex u 0, F.vertex u 1) = s((p, (1 / 2 : ℝ)), (p, 1)) ∧ c.pigments u = T} =
      Γ'.coloursAt γ' p := by
  rw [colours_rim φ c hπ]
  ext T
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hv] at ht
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, k⟩, rfl⟩ | ⟨⟨e, k⟩, rfl⟩ | ⟨k, rfl⟩
    · rw [polygonVertex_lower] at ht
      fin_cases k <;> simp [collarFan] at ht
    · refine ⟨e, ?_, (polygonPigments_upper γ γ' S (n := n) (e, k)).symm⟩
      rw [polygonVertex_upper] at ht
      fin_cases k <;> simp [collarFan, Prod.ext_iff] at ht ⊢ <;> tauto
    · rw [polygonVertex_membrane] at ht
      simp at ht
  · rintro ⟨e, he, rfl⟩
    rcases he with rfl | rfl
    · refine ⟨polygonUpper Γ Γ' n (e, 3), ?_, polygonPigments_upper γ γ' S _⟩
      simp [hv, polygonVertex_upper, collarFan]
    · refine ⟨polygonUpper Γ Γ' n (e, 1), ?_, polygonPigments_upper γ γ' S _⟩
      simp [hv, polygonVertex_upper, collarFan, Sym2.eq_swap]

/-- The pigments over a pair of points in the middle plane. -/
theorem colours_middleRim (p q : ℝ × ℝ) :
    {T | ∃ u, s(F.vertex u 0, F.vertex u 1) = s((p, (1 / 2 : ℝ)), (q, 1 / 2)) ∧
      c.pigments u = T} = rimColours P γ γ' S p q := by
  rw [colours_rim φ c hπ]
  ext T
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hv] at ht
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, k⟩, rfl⟩ | ⟨⟨e, k⟩, rfl⟩ | ⟨k, rfl⟩
    · refine Or.inl ⟨e, ?_, (polygonPigments_lower γ γ' S (n := n) (e, k)).symm⟩
      rw [polygonVertex_lower] at ht
      fin_cases k <;> simp [collarFan] at ht ⊢
      tauto
    · refine Or.inr (Or.inl ⟨e, ?_, (polygonPigments_upper γ γ' S (n := n) (e, k)).symm⟩)
      rw [polygonVertex_upper] at ht
      fin_cases k <;> simp [collarFan] at ht ⊢
      tauto
    · refine Or.inr (Or.inr ⟨⟨k, ?_⟩, (polygonPigments_membrane γ γ' S _).symm⟩)
      rw [polygonVertex_membrane] at ht
      simp at ht ⊢
      tauto
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨⟨k, he⟩, rfl⟩)
    · refine ⟨polygonLower Γ Γ' n (e, 2), ?_, polygonPigments_lower γ γ' S _⟩
      simp [hv, polygonVertex_lower, collarFan] at he ⊢
      tauto
    · refine ⟨polygonUpper Γ Γ' n (e, 2), ?_, polygonPigments_upper γ γ' S _⟩
      simp [hv, polygonVertex_upper, collarFan] at he ⊢
      tauto
    · refine ⟨polygonMembrane Γ Γ' k, ?_, polygonPigments_membrane γ γ' S _⟩
      simp [hv, polygonVertex_membrane] at he ⊢
      tauto

include hfan

/-- **The circles of a cycle step** run along the arcs of a step. -/
theorem exists_circleSide_cycleStep_iff (E : Sym2 ((ℝ × ℝ) × ℝ)) :
    (∃ u, c.IsCircleSide i j u ∧ edge F.vertex u = E) ↔
      ∃ a b, SlabFoam.StepArc (fun p => Parted (Γ.coloursAt γ p) i j)
        (fun p => Parted (Γ'.coloursAt γ' p) i j)
        (fun p q => Parted (rimColours P γ γ' S p q) i j) a b ∧ E = s(a, b) := by
  have rim : ∀ u : Fin F.numTriangles, {T | ∃ x ∈ sidesAlong F.vertex (u, 0), c.pigments x.1 = T} =
      {T | ∃ w, s(F.vertex w 0, F.vertex w 1) = s(F.vertex u 0, F.vertex u 1) ∧
        c.pigments w = T} := fun u => by
    ext T
    constructor
    · rintro ⟨⟨w, l⟩, hx, rfl⟩
      exact ⟨w, ((hfan.mem_sidesAlong_rim u _).1 hx).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w, 0), (hfan.mem_sidesAlong_rim u _).2 ⟨rfl, hw⟩, rfl⟩
  constructor
  · rintro ⟨⟨u, k⟩, hs, rfl⟩
    obtain rfl : k = 0 := by
      by_contra hk
      have h₂ := (spoke_sides hfan u hk).1
      have h₃ : IsBinding F.vertex (u, k) := hs.1.1
      unfold IsBinding at h₃
      omega
    have hP := (c.exists_circleSide_iff (u, 0)).1 ⟨_, hs, rfl⟩
    rw [rim] at hP
    obtain ⟨t, rfl⟩ := φ.surjective u
    have hE : edge F.vertex (φ t, 0) = s(F.vertex (φ t) 0, F.vertex (φ t) 1) := rfl
    rw [hE]
    rw [hv t] at hP ⊢
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, k⟩, rfl⟩ | ⟨⟨e, k⟩, rfl⟩ | ⟨k, rfl⟩
    · rw [polygonVertex_lower] at hP ⊢
      fin_cases k
      · refine absurd hP (not_parted_of_subsingleton ?_)
        rw [colours_rim φ c hπ]
        rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
        have key : ∀ t, s(F.vertex (φ t) 0, F.vertex (φ t) 1) =
            s((Γ.head e, (0 : ℝ)), (Γ.tail e, 0)) → polygonPigments γ γ' S n t = γ e := by
          intro t ht
          rw [hv] at ht
          rcases polygonTriangle_cases Γ Γ' t with ⟨⟨a, l⟩, rfl⟩ | ⟨⟨a, l⟩, rfl⟩ | ⟨l, rfl⟩
          · rw [polygonVertex_lower] at ht
            rw [polygonPigments_lower]
            refine congrArg γ (Γ.eq_of_ends ?_)
            have := Γ.tail_ne_head e
            fin_cases l <;> simp [collarFan] at ht ⊢
            tauto
          · rw [polygonVertex_upper] at ht
            fin_cases l <;> simp [collarFan] at ht
          · rw [polygonVertex_membrane] at ht
            simp at ht
        rw [key t (by simpa [collarFan] using ht), key t' (by simpa [collarFan] using ht')]
      · refine ⟨_, _, .lower (Γ.tail e) ?_, by simp [collarFan]⟩
        rw [← colours_lowerUpright φ hv c hπ]
        simpa [collarFan] using hP
      · refine ⟨_, _, .side (Γ.tail e) (Γ.head e) ?_, by simp [collarFan]⟩
        rw [← colours_middleRim φ hv c hπ]
        simpa [collarFan] using hP
      · refine ⟨_, _, .lower (Γ.head e) ?_, by simp [collarFan, Sym2.eq_swap]⟩
        rw [← colours_lowerUpright φ hv c hπ]
        simpa [collarFan, Sym2.eq_swap] using hP
    · rw [polygonVertex_upper] at hP ⊢
      fin_cases k
      · refine absurd hP (not_parted_of_subsingleton ?_)
        rw [colours_rim φ c hπ]
        rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
        have key : ∀ t, s(F.vertex (φ t) 0, F.vertex (φ t) 1) =
            s((Γ'.tail e, (1 : ℝ)), (Γ'.head e, 1)) → polygonPigments γ γ' S n t = γ' e := by
          intro t ht
          rw [hv] at ht
          rcases polygonTriangle_cases Γ Γ' t with ⟨⟨a, l⟩, rfl⟩ | ⟨⟨a, l⟩, rfl⟩ | ⟨l, rfl⟩
          · rw [polygonVertex_lower] at ht
            fin_cases l <;> simp [collarFan] at ht
          · rw [polygonVertex_upper] at ht
            rw [polygonPigments_upper]
            refine congrArg γ' (Γ'.eq_of_ends ?_)
            have := Γ'.tail_ne_head e
            fin_cases l <;> simp [collarFan] at ht ⊢
            tauto
          · rw [polygonVertex_membrane] at ht
            simp at ht
        rw [key t (by simpa [collarFan] using ht), key t' (by simpa [collarFan] using ht')]
      · refine ⟨_, _, .upper (Γ'.head e) ?_, by simp [collarFan, Sym2.eq_swap]⟩
        rw [← colours_upperUpright φ hv c hπ]
        simpa [collarFan, Sym2.eq_swap] using hP
      · refine ⟨_, _, .side (Γ'.head e) (Γ'.tail e) ?_,
          by simp [collarFan]⟩
        rw [← colours_middleRim φ hv c hπ]
        simpa [collarFan] using hP
      · refine ⟨_, _, .upper (Γ'.tail e) ?_, by simp [collarFan]⟩
        rw [← colours_upperUpright φ hv c hπ]
        simpa [collarFan] using hP
    · rw [polygonVertex_membrane] at hP ⊢
      refine ⟨_, _, .side (P k) (P (k + 1)) ?_, by simp⟩
      rw [← colours_middleRim φ hv c hπ]
      simpa using hP
  · rintro ⟨a, b, hab, rfl⟩
    suffices h : ∃ u, s(F.vertex u 0, F.vertex u 1) = s(a, b) ∧
        Parted {T | ∃ w, s(F.vertex w 0, F.vertex w 1) = s(a, b) ∧ c.pigments w = T} i j by
      obtain ⟨u, hu, hP⟩ := h
      obtain ⟨x, hx, hxe⟩ := (c.exists_circleSide_iff (u, 0)).2 (by rw [rim, hu]; exact hP)
      exact ⟨x, hx, hxe.trans hu⟩
    have wit : ∀ {T : Set (Finset (Fin N))}, Parted T i j → T.Nonempty := fun h =>
      ⟨h.1.choose, h.1.choose_spec.1⟩
    cases hab with
    | lower p hp =>
      rw [colours_lowerUpright φ hv c hπ]
      obtain ⟨_, u, hu, -⟩ := (colours_lowerUpright φ hv c hπ p).symm ▸ wit hp
      exact ⟨u, hu, hp⟩
    | upper p hp =>
      rw [colours_upperUpright φ hv c hπ]
      obtain ⟨_, u, hu, -⟩ := (colours_upperUpright φ hv c hπ p).symm ▸ wit hp
      exact ⟨u, hu, hp⟩
    | side p q hp =>
      rw [colours_middleRim φ hv c hπ p q]
      obtain ⟨_, u, hu, -⟩ := (colours_middleRim φ hv c hπ p q).symm ▸ wit hp
      exact ⟨u, hu, hp⟩

end Circles

omit [NeZero n] in
/-- Segments over one pair of points are one. -/
theorem PlaneWeb.colours_pair_subsingleton (Δ : PlaneWeb) (γ : Fin Δ.numEdges → Finset (Fin N))
    (p q : ℝ × ℝ) :
    {T | ∃ e, s(Δ.tail e, Δ.head e) = s(p, q) ∧ γ e = T}.Subsingleton := by
  rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
  rw [Δ.eq_of_ends (he.trans he'.symm)]

/-- The flow of a pigment over a pair of points tells whether the segment there carries it. -/
theorem PlaneWeb.pigmentFlow_ne_zero_iff (Δ : PlaneWeb) (γ : Fin Δ.numEdges → Finset (Fin N))
    (i : Fin N) (p q : ℝ × ℝ) :
    Δ.pigmentFlow γ i p q ≠ 0 ↔ ∃ e, s(Δ.tail e, Δ.head e) = s(p, q) ∧ i ∈ γ e := by
  constructor
  · intro h
    obtain ⟨e, he⟩ : ∃ e, s(Δ.tail e, Δ.head e) = s(p, q) := by
      by_contra hno
      exact h (Δ.pigmentFlow_eq_zero γ i fun e he => hno ⟨e, he⟩)
    refine ⟨e, he, by_contra fun hi => h ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pigmentFlow_eq, if_neg hi]
    · rw [pigmentFlow_swap, pigmentFlow_eq, if_neg hi, neg_zero]
  · rintro ⟨e, he, hi⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [pigmentFlow_eq, hi]
    · simp [pigmentFlow_swap _ _ _ (Δ.tail e), pigmentFlow_eq, hi]

/-- Where the cycle does not run, the two webs of a step have the same pigments, so nothing parts:
a parted rim is a side of the cycle. -/
theorem exists_corner_of_parted_rimColours {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S : Finset (Fin N)}
    (hstep : IsPigmentStep γ γ' S P) {i j : Fin N} {p q : ℝ × ℝ}
    (h : Parted (rimColours P γ γ' S p q) i j) : ∃ k, s(P k, P (k + 1)) = s(p, q) := by
  by_contra hno
  have hturn : polygonTurns P p q = 0 := polygonTurns_eq_zero (by
    simpa [polygonSides] using hno)
  have same : ∀ a, (∃ e, s(Γ.tail e, Γ.head e) = s(p, q) ∧ a ∈ γ e) ↔
      ∃ e, s(Γ'.tail e, Γ'.head e) = s(p, q) ∧ a ∈ γ' e := fun a => by
    rw [← Γ.pigmentFlow_ne_zero_iff, ← Γ'.pigmentFlow_ne_zero_iff, hstep a p q, hturn]
    simp
  obtain ⟨⟨s, hs, hi, hj⟩, t, ht, htj, hti⟩ := h
  have u₁ := Γ.colours_pair_subsingleton γ p q
  have u₂ := Γ'.colours_pair_subsingleton γ' p q
  rcases hs with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨hk, -⟩
  · obtain ⟨e', he', hi'⟩ := (same i).1 ⟨e, he, hi⟩
    rcases ht with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨hk, -⟩
    · exact hti (u₁ ⟨e, he, rfl⟩ ⟨d, hd, rfl⟩ ▸ hi)
    · exact hti (u₂ ⟨e', he', rfl⟩ ⟨d, hd, rfl⟩ ▸ hi')
    · exact hno hk
  · obtain ⟨e', he', hi'⟩ := (same i).2 ⟨e, he, hi⟩
    rcases ht with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨hk, -⟩
    · exact hti (u₁ ⟨e', he', rfl⟩ ⟨d, hd, rfl⟩ ▸ hi')
    · exact hti (u₂ ⟨e, he, rfl⟩ ⟨d, hd, rfl⟩ ▸ hi)
    · exact hno hk
  · exact hno hk

namespace SlabFoam

/-- The circles of a coloured cycle step, as a slab foam, are the arcs of a step. -/
theorem hasArcs_cycleStep {Γ₀ Γ₁ : PlaneWeb} {W : SlabFoam Γ₀ Γ₁}
    (φ : Fin (polygonSize Γ Γ' n) ≃ Fin W.numTriangles)
    (hv : ∀ t, W.vertex (φ t) = polygonVertex Γ Γ' P C t) {lab : Fin W.numTriangles → ℕ}
    (hfan : IsFanTriangulation W.vertex lab) (c : Colouring N W.toFoam)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    {S : Finset (Fin N)} (hπ : ∀ t, c.pigments (φ t) = polygonPigments γ γ' S n t) (i j : Fin N) :
    HasArcs c i j (StepArc (fun p => Parted (Γ.coloursAt γ p) i j)
      (fun p => Parted (Γ'.coloursAt γ' p) i j)
      fun p q => Parted (rimColours P γ γ' S p q) i j) :=
  ⟨fun u hu => (exists_circleSide_cycleStep_iff φ hv hfan c hπ _).1 ⟨u, hu, rfl⟩,
    fun a b hab => (exists_circleSide_cycleStep_iff φ hv hfan c hπ _).2 ⟨a, b, hab, rfl⟩⟩

end SlabFoam

end GlFoam

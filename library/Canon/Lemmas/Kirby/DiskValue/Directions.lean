/-
Rings in place of disks in a diagram whose strands have other directions.
-/
import Canon.Lemmas.Kirby.DiskValue.Ringed
import Canon.Lemmas.FurtherNotions.KirbyValue.AnyDirections

/-!
# Rings in place of disks and the directions of the strands

A ribbon diagram of strands with rings in place of disks has a value.  When some strands are run
backwards, there are rings in place of the disks again, and the value does not change.

## Main results

* `Kirby.DiskValue.IsRinged.exists_redirected`: the statement above.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff

universe w v u

noncomputable section

namespace Kirby.DiskValue

section Windows

variable {C : Type u} [Category.{v} C] {X : Boundary C} {Y : C} {Δ : Set (ℝ × ℝ × ℝ)}
  {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The strands which pass through a window have the colours of the figure. -/
theorem IsWindow.colour_eq {T : Figure C} (hΩ : IsWindow T Δ Ω X) (hT : ∀ z ∈ T.1, z.2.2.2 = Y)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ X.pts) : a.2.2.1 = Y := by
  have h1 : _ ∈ X.cylinder.1 :=
    ⟨a, ha, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩
  exact hT _ (hΩ.meetsIn.1.superset (mem_image_of_mem _ h1)).1

variable [MonoidalCategory C] [RightRigidCategory C] {A B A' B' : Boundary C} {D : Diagram A B}
  {D' : Diagram A' B'}

/-- A window of a diagram is a window of the diagram with other directions. -/
theorem IsWindow.exists_of_framedPoints (hΩ : IsWindow D.figure Δ Ω X) (hD : IsColoured Y D)
    (hD' : IsColoured Y D') (h : framedPoints D'.figure = framedPoints D.figure)
    (h0 : D.figure.2 = ∅) (h0' : D'.figure.2 = ∅) :
    ∃ X' : Boundary C, IsWindow D'.figure Δ Ω X' ∧ Prod.fst '' X'.pts = Prod.fst '' X.pts := by
  classical
  let P := commonPoints (-1) D D'
  let f (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
    (a.1, a.2.1, a.2.2.1, if Ω (a.1.1, a.1.2, 1 / 2) ∈ P then !a.2.2.2 else a.2.2.2)
  let X' : Boundary C :=
    { pts := f '' X.pts
      finite := X.finite.image f
      mem_openSquare := by
        rintro _ ⟨a, ha, rfl⟩
        exact X.mem_openSquare a ha
      framing_ne_zero := by
        rintro _ ⟨a, ha, rfl⟩
        exact X.framing_ne_zero a ha
      position_injective := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
        rw [X.position_injective a ha b hb e] }
  have hmem {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ X.pts) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (a.1.1, a.1.2, t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    obtain ⟨h1, h2⟩ := X.mem_openSquare a ha
    exact ⟨⟨h1.1.le, h2.1.le, ht.1⟩, h1.2.le, h2.2.le, ht.2⟩
  have hP {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ X.pts) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      Ω (a.1.1, a.1.2, t) ∈ P ↔ Ω (a.1.1, a.1.2, 1 / 2) ∈ P := by
    have h1 : IsPair (P ∩ Ω '' Icc 0 1) (commonPoints 1 D D') :=
      ⟨(isClosed_commonPoints D D' (by norm_num)).inter
          (isCompact_Icc.image hΩ.contDiff.continuous).isClosed,
        isClosed_commonPoints D D' one_ne_zero,
        (disjoint_commonPoints D D').mono_left inter_subset_left, by
          rintro _ ⟨-, x, hx, rfl⟩
          exact hΩ.mem_openCube x hx⟩
    have h2 := h1.mem_iff (γ := fun t => Ω (a.1.1, a.1.2, t))
      (hΩ.contDiff.continuous.comp (by fun_prop)) (fun t ht => ?_) ht
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    · simpa only [mem_inter_iff, mem_image_of_mem Ω (hmem ha ht), and_true,
        mem_image_of_mem Ω (hmem ha (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))]
        using h2
    · have h3 : _ ∈ X.cylinder.1 := ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩
      have h4 := hΩ.meetsIn.1.superset (mem_image_of_mem _ h3)
      exact (fst_mem_commonPoints hD hD' h h4.1).imp (fun h5 => ⟨h5, h4.2⟩) id
  have key (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
      (z.1, if z.1 ∈ P then -z.2.1 else z.2.1, z.2.2) ∈ (X.cylinder.map Ω).1 ↔
        z ∈ (X'.cylinder.map Ω).1 := by
    constructor
    · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, e⟩
      obtain ⟨z1, z2, z3⟩ := z
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain ⟨e, rfl⟩ := Prod.mk.inj e
      refine ⟨_, ⟨f a, mem_image_of_mem f ha, t, ht, x, hx, y, hy, k, rfl⟩, Prod.ext rfl
        (Prod.ext ?_ rfl)⟩
      have h1 := hP ha ht
      dsimp only [f] at e ⊢
      by_cases h2 : Ω (a.1.1, a.1.2, t) ∈ P
      · rw [if_pos h2] at e
        rw [if_pos (h1.1 h2), outward_not, mul_neg, ← neg_neg z2, ← e, ← map_neg]
        simp
      · rw [if_neg h2] at e
        rw [if_neg fun h3 => h2 (h1.2 h3), ← e]
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩
      refine ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, Prod.ext rfl (Prod.ext ?_ rfl)⟩
      have h1 := hP ha ht
      dsimp only [f]
      by_cases h2 : Ω (a.1.1, a.1.2, t) ∈ P
      · rw [if_pos h2, if_pos (h1.1 h2), outward_not, mul_neg, ← map_neg]
        simp
      · rw [if_neg h2, if_neg fun h3 => h2 (h1.2 h3)]
  refine ⟨X', ?_, image_image _ _ _⟩
  obtain ⟨r, hr, h1, h2⟩ := hΩ.disk
  refine ⟨hΩ.contDiff, hΩ.injOn, hΩ.mem_openCube, hΩ.det_pos, hΩ.level, ?_, ⟨?_, ?_⟩,
    ⟨r, hr, h1, ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hΩ.isCentred a ha
  · ext z
    rw [← key, ← hΩ.meetsIn.1, figure_eq_turnFigure hD hD' h (h0'.trans h0.symm)]
    rfl
  · rw [h0']
    simp [Figure.map, Boundary.cylinder]
  · rintro _ ⟨a, ha, rfl⟩
    exact h2 a ha

end Windows

section Rings

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B A' B' : Boundary E.Obj} {D R : Diagram A B}
  {D' : Diagram A' B'} {𝒟 : Set (Set (ℝ × ℝ × ℝ))}

/-- **Rings in place of disks, for other directions of the strands.**  The diagrams `D` and `D'` of
strands have the same framed points, so that they differ in the directions of some strands only.
When there are rings in place of the disks of `D`, so there are in place of those of `D'`, and the
values are equal. -/
theorem IsRinged.exists_redirected (h : IsRinged D R 𝒟) (h0 : D'.graph.coupons = 0)
    (hD' : IsColoured ⟨strand⟩ D') (hf : framedPoints D'.figure = framedPoints D.figure)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) :
    ∃ R' : Diagram A' B', IsRinged D' R' 𝒟 ∧
      Arrow.mk (R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA' hB') =
        Arrow.mk (R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB) := by
  obtain ⟨h0D, hD, n, Δ, Ω, X, F, rfl, hdisj, hout, hF⟩ := h
  choose hm hw hv using hF
  have h1 {P Q : Boundary E.Obj} {T : Diagram P Q} (h : T.graph.coupons = 0) : T.figure.2 = ∅ :=
    have : IsEmpty (Fin T.graph.coupons) := h ▸ Fin.isEmpty
    range_eq_empty _
  choose X' hw' hX' using fun i => (hw i).exists_of_framedPoints hD hD' hf (h1 h0D) (h1 h0)
  have e (i) : (X' i).evalObj = (X i).evalObj :=
    evalObj_eq_of_image_fst rfl ((hw' i).colour_eq hD') ((hw i).colour_eq hD) (hX' i)
  choose G G' hG hG' g1 g2 g3 using fun i => exists_coupons (E.isRibbon_twistIso isRibbon_twist)
    (hw i).isCentred (hw i).isCentred (hw' i).isCentred (hw' i).isCentred rfl (hX' i) (hX' i)
    (f := E.rings.ring (X i).evalObj) (f' := E.rings.ring (X' i).evalObj)
    (congrArg (fun Y => Arrow.mk (E.rings.ring Y)) (e i))
  replace g3 (i) := g3 i _ ((hw i).colour_eq hD) ((hw i).colour_eq hD) ((hw' i).colour_eq hD')
    ((hw' i).colour_eq hD')
  have up (i) {P Q : Boundary E.Obj} (K : Diagram P Q) (c) (q) (hq : q ∈ unitSquare) :
      0 < (fderiv ℝ (fun q => Ω i (K.plaque c q)) q (0, 1)).2.2 := by
    obtain ⟨h, r, hr, hl⟩ := (hw i).level
    have h2 := ((((hw i).contDiff.comp (K.plaque_contDiff c)).differentiable
      (by simp)) q).hasFDerivAt.snd.snd
    have h3 := ((((K.plaque_contDiff c).differentiable
      (by simp)) q).hasFDerivAt.snd.snd.const_mul r).const_add h
    have h4 := congrArg (fun L => L (0, 1)) (h2.unique (h3.congr_of_eventuallyEq
      (.of_forall fun q => hl (K.plaque c q))))
    refine lt_of_lt_of_eq (mul_pos hr (K.plaque_upward c q hq)) h4.symm
  obtain ⟨R₁, hR₁, hv₁⟩ := exists_replaced_all (E.isRibbon_twistIso isRibbon_twist)
    (fun i => (hw i).contDiff) (fun i => (hw i).injOn) (fun i => (hw i).mem_openCube)
    (fun i => (hw i).det_pos) hdisj hA hB (fun i => (hw i).isCentred) (fun i => (hw i).isCentred)
    R F G hm (fun i => up i (G i)) fun i => (hv i).trans (hG i).symm
  obtain ⟨R', hR', -⟩ := exists_contents_replaced (E.isRibbon_twistIso isRibbon_twist)
    (fun i => (hw i).contDiff) (fun i => (hw i).injOn) (fun i => (hw i).mem_openCube)
    (fun i => (hw i).det_pos) hdisj hA' hB' (fun i => (hw' i).isCentred)
    (fun i => (hw' i).isCentred) D' (fun i => (X' i).cylinderDiagram) G' (fun i => by
      rw [(X' i).isVertical_cylinderDiagram]
      exact (hw' i).meetsIn) (fun i => up i (G' i))
  obtain ⟨h2, h3⟩ := outside_and_meetsIn_of_figure_eq hdisj hR'
  refine ⟨R', ⟨h0, hD', n, Δ, Ω, X', G', rfl, hdisj, h2, fun i => ⟨h3 i, hw' i, hG' i⟩⟩, ?_⟩
  rw [← hv₁]
  have key {P Q : Boundary E.Obj} {K T : Diagram P Q} {X : Fin n → Boundary E.Obj}
      {G : ∀ i, Diagram (X i) (X i)} (hT : IsColoured ⟨strand⟩ T)
      (hG : ∀ i, IsColoured ⟨strand⟩ (G i)) (hK : K.figure =
        outside (⋃ i, Ω i '' Icc 0 1) T.figure ⊔ ⨆ i, (G i).figure.map (Ω i)) :
      IsColoured ⟨strand⟩ K ∧ framedPoints K.figure =
        {q | q ∈ framedPoints T.figure ∧ q.1 ∉ ⋃ i, Ω i '' Icc 0 1} ∪
          ⋃ i, framedPoints ((G i).figure.map (Ω i)) := by
    have h4 : K.figure.1 = {z | z ∈ T.figure.1 ∧ z.1 ∉ ⋃ i, Ω i '' Icc 0 1} ∪
        ⋃ i, ((G i).figure.map (Ω i)).1 := by
      rw [hK]
      simp [outside, Prod.fst_iSup]
    constructor
    · intro z hz
      rw [h4] at hz
      obtain hz | hz := hz
      · exact hT z hz.1
      · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
        exact hG i y hy
    · rw [framedPoints, h4, image_union, image_iUnion]
      refine congrArg (· ∪ _) (Set.ext fun q => ⟨?_, ?_⟩)
      · rintro ⟨z, hz, rfl⟩
        exact ⟨mem_image_of_mem _ hz.1, hz.2⟩
      · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
        exact ⟨z, ⟨hz, hz'⟩, rfl⟩
  obtain ⟨c1, f1⟩ := key hD (fun i => (g3 i).1) (hout ▸ hR₁)
  obtain ⟨c2, f2⟩ := key hD' (fun i => (g3 i).2) hR'
  refine arrow_mk_presentedVal_of_framedPoints c1 c2 ?_ ?_ hA hB hA' hB'
  · rw [f1, f2, hf]
    simp only [framedPoints_map, g1]
  · rw [hR', hR₁, hout]
    simp only [outside, Prod.snd_sup, Prod.snd_iSup, h1 h0, h1 h0D, Figure.map, g2]

end Rings

end Kirby.DiskValue

end

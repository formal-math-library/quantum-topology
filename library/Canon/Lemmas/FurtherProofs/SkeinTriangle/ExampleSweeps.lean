/-
The sweeps over three changes of a crossing in the example.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ChangedSweeps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.EmptyWall
import Canon.Lemmas.FurtherProofs.SkeinTriangle.StepStrata
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSteps

/-!
# Three changes of the example are isomorphisms

The orbifold of three changes of one crossing of the example is found in a larger one, near a wall
between the last two changes.  There are slices before and after the changes, and the sweeps between
them over walls round the last two changes are isomorphisms of the homology.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_isIsoSweep`
-/

open Manifold Metric Set
open scoped ContDiff Quaternion
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold

section Places

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N N' : Orbifold.SliceDatum (𝓡 3)} {r ε ε' : ℝ} {w : Wall F N r} {w' : Wall F N' r}
  {q q' : M → ℝ}

/-- The wall `w` lies along the zeros of the function `q`. -/
private structure IsAlong (w : Wall F N r) (q : M → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  abs_lt_of_mem {x : M} : x ∈ w.core → |q x| < ε
  exists_place_eq : ∃ α > 0, ∀ x, w.place x = α * q x

/-- The same wall of another bundle. -/
private theorem IsAlong.of_eq (h : IsAlong w q ε) {T₁ : MetricFrame I M 4}
    {F₁ : QuaternionBundle T₁} {w₁ : Wall F₁ N r} (hc : w₁.core = w.core)
    (hp : w₁.place = w.place) : IsAlong w₁ q ε :=
  ⟨h.pos, fun hx => h.abs_lt_of_mem (hc.le hx), hp ▸ h.exists_place_eq⟩

/-- Points before a wall. -/
private theorem IsAlong.place_le (h : IsAlong w q ε) {x : M} (hx : q x ≤ -ε) :
    x ∉ w.core ∧ w.place x ≤ -(r + 4) := by
  obtain ⟨α, hα, hp⟩ := h.exists_place_eq
  have h1 : x ∉ w.core := fun h' => by linarith [(abs_lt.1 (h.abs_lt_of_mem h')).1]
  refine ⟨h1, not_lt.1 fun h2 => h1 (w.target_subset (w.mem_target_iff.2 (abs_lt.2 ⟨h2, ?_⟩)))⟩
  have h3 := mul_pos hα h.pos
  have h4 := mul_le_mul_of_nonneg_left hx hα.le
  rw [hp] at h2 ⊢
  linarith

/-- Points behind a wall. -/
private theorem IsAlong.le_place (h : IsAlong w q ε) {x : M} (hx : ε ≤ q x) :
    x ∉ w.core ∧ r + 4 ≤ w.place x := by
  obtain ⟨α, hα, hp⟩ := h.exists_place_eq
  have h1 : x ∉ w.core := fun h' => by linarith [(abs_lt.1 (h.abs_lt_of_mem h')).2]
  refine ⟨h1, not_lt.1 fun h2 => h1 (w.target_subset (w.mem_target_iff.2 (abs_lt.2 ⟨?_, h2⟩)))⟩
  have h3 := mul_pos hα h.pos
  have h4 := mul_le_mul_of_nonneg_left hx hα.le
  rw [hp] at h2 ⊢
  linarith

/-- Walls one after the other. -/
private theorem IsAlong.areApart (h : IsAlong w q ε) (h' : IsAlong w' q' ε')
    (hq : ∀ x, q x < ε → q' x ≤ -ε') : w.AreApart w' 1 1 := by
  have h1 : w.LiesIn {x | q x < ε} := .of_place_nonpos fun x hx => hx.elim
    (fun hx => (abs_lt.1 (h.abs_lt_of_mem hx)).2) fun hx => by
      obtain ⟨α, hα, hp⟩ := h.exists_place_eq
      rw [hp] at hx
      exact (nonpos_of_mul_nonpos_right hx hα).trans_lt h.pos
  refine h1.areApart fun x hx => ?_
  rw [one_mul]
  exact h'.place_le (hq x hx)

end Places

/-- A shortcut for the manifolds in the statements. -/
local instance : IsManifold (𝓡 3) ∞ CircleSphere := inferInstance

/-- A shortcut for the orbifolds in the statements. -/
local instance {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
    {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))} :
    OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) := inferInstance

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4} {F : QuaternionBundle T}
  {r : ℝ}

/-- The wall `K` is the slice at the time `t`. -/
private structure IsSliceAt (K : Wall F torusFloer.datum r) (t : ℝ) : Prop where
  isAlong : IsAlong K (fun x : ℝ × CircleSphere => x.1 - t) (1 / 2)
  place_eq (x : ℝ × CircleSphere) : K.place x = 4 * (r + 4) * (x.1 - t)
  map_eq (x : ℝ × CircleSphere) : K.map x = (t + 1 / (4 * (r + 4)) * x.1, x.2)

section IsSliceAt

variable {K K' : Wall F torusFloer.datum r} {t t' : ℝ}

/-- The same slice of another bundle. -/
private theorem IsSliceAt.of_eq (h : IsSliceAt K t)
    {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4}
    {F₁ : QuaternionBundle T₁} {K₁ : Wall F₁ torusFloer.datum r} (hc : K₁.core = K.core)
    (hp : K₁.place = K.place) (hm : ∀ p, K₁.map p = K.map p) : IsSliceAt K₁ t :=
  ⟨h.isAlong.of_eq hc hp, fun x => (congrFun hp x).trans (h.place_eq x),
    fun x => (hm x).trans (h.map_eq x)⟩

private theorem IsSliceAt.mem_Ioo (h : IsSliceAt K t) {x : ℝ × CircleSphere} (hx : x ∈ K.core) :
    x.1 ∈ Ioo (t - 1 / 2) (t + 1 / 2) := by
  have h1 := abs_lt.1 (h.isAlong.abs_lt_of_mem hx)
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private theorem IsSliceAt.place_eq_div (h : IsSliceAt K t) (x : ℝ × CircleSphere) :
    K.place x = (x.1 - t) / (1 / (4 * (r + 4))) := by
  rw [h.place_eq, one_div, div_inv_eq_mul, mul_comm]

/-- The part between two slices. -/
private theorem IsTripleStep.nonempty_passage_of_isSliceAt
    [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]
    (hG : IsTripleStep Q B S τ G j) (hB : IsTorusBall B) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    (hr : 0 < r) (hK : IsSliceAt K t) (hK' : IsSliceAt K' t') (htt' : t + 1 ≤ t') :
    Nonempty (Passage K K') :=
  hG.nonempty_passage hB h₁ h₀ hr (by positivity) hK.place_eq_div hK'.place_eq_div
    (hK.isAlong.areApart hK'.isAlong fun x (hx : x.1 - t < 1 / 2) => show x.1 - t' ≤ _ by linarith)

/-- The slice at a time before or after the changes. -/
private theorem IsTripleStep.exists_isSliceAt (hG : IsTripleStep Q B S τ G j)
    {O : Set (Remodel c₀ (ConeManifold D))} (hO : IsOpen O)
    (hFO : (G.remodel c₀).toMetricBundle.IsIdentification F.toMetricBundle (.ofSet O hO))
    (ht : ∀ x : ℝ × CircleSphere, |x.1 - t| < 1 / 2 → x ∈ O ∧ x.1 ∉ Icc (τ 2) (τ 0 + 1))
    (hr : -4 < r) : ∃ K : Wall F torusFloer.datum r, IsSliceAt K t := by
  have h1 := (hG.isIdentification.trans (G.isIdentification_remodel c₀)).trans (hFO.trans
    (F.toMetricBundle.isIdentification_stretch (G := (1 : T.Stretch)) isOpen_univ fun _ _ => rfl))
  have hK : IsCompact {x : ℝ × CircleSphere | |x.1 - t| ≤ 3 / 8} :=
    ((isCompact_closedBall t (3 / 8)).prod isCompact_univ).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun x hx => ⟨hx, trivial⟩
  have hs {p : ℝ × CircleSphere} (hp : |p.1 - t| < 2 * (1 / 4)) : p ∈ O ∧ p ∈ j.source :=
    have h2 := ht p (by linarith)
    ⟨h2.1, hG.source_eq ▸ fun h => absurd h h2.2⟩
  have h2 := exists_wall_graph (N := torusSlice) (F := F) h1 (h := .const _ t) contMDiff_const
    (τ := fun x : ℝ × CircleSphere => x.1 - t) (by fun_prop) (fun p _ => ?_) (a := 1 / 4)
    (by norm_num) (fun p hp => ?_) (fun x hx => ?_) hK (fun _ _ => rfl) (fun x hx => ?_) hr
    (fun _ => .one) fun p hp b _ c hc => ?_
  · obtain ⟨w, hw, hw', hm⟩ := h2
    have hw' (x : ℝ × CircleSphere) : w.place x = 4 * (r + 4) * (x.1 - t) :=
      (hw' x).trans (by ring)
    refine ⟨w, ⟨by norm_num, fun hx => lt_of_le_of_lt (hw.le hx) (by norm_num), _, by linarith,
      hw'⟩, hw', fun x => (hm x).trans ?_⟩
    refine (hG.apply_eq _).trans (Prod.ext ?_ rfl)
    change t + 1 / 4 / (r + 4) * x.1 = _
    rw [div_div]
  · exact congrArg (fun q : ℝ × CircleSphere => q.1 - t) (hG.apply_eq p)
  · refine ⟨⟨(hs hp).2, trivial⟩, ?_, trivial⟩
    change j p ∈ O
    exact (hG.apply_eq p).symm ▸ (hs hp).1
  · exact ⟨⟨trivial, (hs (p := x) hx).1⟩, trivial,
      mem_of_eq_of_mem (hG.apply_eq x).symm (j.map_source (hs (p := x) hx).2)⟩
  · exact hx.trans (by norm_num)
  · rw [show (1 : T.Stretch).toFun _ = 1 from rfl, mul_one]
    refine isStraight_one_add_vecMulVec ?_
    rw [single_one_dotProduct, Fin.cons_zero]
    linarith

/-- Slices before and after the changes, and before and after the graph of `g`. -/
private theorem IsTripleStep.exists_slices (hG : IsTripleStep Q B S τ G j)
    {O : Set (Remodel c₀ (ConeManifold D))} (hO : IsOpen O)
    (hFO : (G.remodel c₀).toMetricBundle.IsIdentification F.toMetricBundle (.ofSet O hO)) {a b : ℝ}
    (ha : a ≤ τ 2) (hb : τ 0 + 1 ≤ b) (hab : ∀ x : ℝ × CircleSphere, x.1 ∉ Ioo a b → x ∈ O)
    {g : CircleSphere → ℝ} (hg : Continuous g) (hr : -4 < r) :
    ∃ (a' b' : ℝ) (K K' : Wall F torusFloer.datum r), a' + 1 ≤ a ∧ b + 1 ≤ b' ∧
      (∀ y, a' + 1 ≤ g y) ∧ (∀ y, g y + 1 ≤ b') ∧ IsSliceAt K a' ∧ IsSliceAt K' b' := by
  obtain ⟨u, hu⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hu (y) := abs_le.1 (hu y (mem_univ y))
  have ha' := min_le_left a (-u)
  have hb' := le_max_left b u
  obtain ⟨K, hK⟩ := hG.exists_isSliceAt hO hFO (t := min a (-u) - 1) (fun x hx => by
    have hx := abs_lt.1 hx
    exact ⟨hab x fun h => by linarith [h.1], fun h => by linarith [h.1]⟩) hr
  obtain ⟨K', hK'⟩ := hG.exists_isSliceAt hO hFO (t := max b u + 1) (fun x hx => by
    have hx := abs_lt.1 hx
    exact ⟨hab x fun h => by linarith [h.2], fun h => by linarith [h.2]⟩) hr
  exact ⟨_, _, K, K', by linarith, by linarith, fun y => by linarith [min_le_right a (-u), hu y],
    fun y => by linarith [le_max_right b u, hu y], hK, hK'⟩

end IsSliceAt

variable [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]
  {M : Type} [TopologicalSpace M] [T2Space M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F₁ : QuaternionBundle T₁}

/-- **The three changes of the example are isomorphisms** for each bundle `F` which is isomorphic to
the given one.  A wall `k` of another bundle is found here near a part of the graph of `g`, which
lies between the last two changes.  Then there are data inside of each wall round the last two
changes, such that all sweeps to them are isomorphisms which begin before the graph of `g`. -/
theorem IsTripleStep.exists_isIsoSweep (hG : IsTripleStep Q B S τ G j) (hQ : IsAngular h U f Q)
    (hB : IsTorusBall B) (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hS : S.IsOriented torusOrientation) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    -- the bundle `F`, which is the given one before the time `a` and after the time `b`
    (hT : T.IsPositive (R.remodel c₀) (.refl _))
    {V₀ : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV₀ : ∀ x p q, V₀ x (p * q) = V₀ x p * V₀ x q)
    (hF : (G.remodel c₀).IsCovered F.toMetricBundle (.refl _) V₀)
    {O : Set (Remodel c₀ (ConeManifold D))} (hO : IsOpen O) (hVO : ∀ x ∈ O, V₀ x = .refl ℝ ℍ[ℝ])
    (hFO : (G.remodel c₀).toMetricBundle.IsIdentification F.toMetricBundle (.ofSet O hO)) {a b : ℝ}
    (ha : a ≤ τ 2) (hb : τ 0 + 1 ≤ b) (hab : ∀ x : ℝ × CircleSphere, x.1 ∉ Ioo a b → x ∈ O)
    -- a wall of another bundle between the last two changes
    {N : Orbifold.SliceDatum (𝓡 3)} (k : Wall F₁ N r)
    {i : OpenPartialHomeomorph M (Remodel c₀ (ConeManifold D))}
    (hi : F₁.toMetricBundle.IsIdentification F.toMetricBundle i) {g : CircleSphere → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgB : ∀ y ∈ B '' closedBall 0 1, τ 1 + 5 / 4 < g y ∧ g y + 1 / 4 < τ 0)
    {κ : OpenPartialHomeomorph N.Slice CircleSphere} (hκ : ∀ p ∈ k.map.source, p.2 ∈ κ.source →
      k.map p ∈ i.source ∧ i (k.map p) = (g (κ p.2) + 1 / (4 * (r + 4)) * p.1, κ p.2))
    {C : Set CircleSphere} (hC : IsClosed C) (hCκ : C ⊆ κ.target)
    -- the place of the walls round the changes
    {A : Set (Remodel c₀ (ConeManifold D))} (hA : ∀ x : ℝ × CircleSphere, x ∈ A →
      x.1 ∈ Ioo a b ∧ (1 / 8 ≤ |x.1 - g x.2| ∨ x.2 ∈ C)) {g' : T.Stretch}
    {C' : Set (Remodel c₀ (ConeManifold D))} (hC'c : IsCompact C') (hC'A : C' ⊆ A)
    (hg' : ∀ x ∉ C', g'.toFun x = 1) (hC' : ∀ x : ℝ × CircleSphere, x ∈ C' →
      x.2 ∈ B '' closedBall 0 1 → τ 2 + 1 / 2 < x.1 ∧ x.1 ∉ Icc (τ 1) (τ 0 + 1)) {Z : Slab r}
    (hr : 23 ≤ r) (hZ : 21 ≤ Z.lower) (hZ' : Z.upper + 21 ≤ 2 * r) :
    ∃ (a' b' : ℝ) (K K' : Wall F torusFloer.datum r), a' + 1 ≤ a ∧ b + 1 ≤ b' ∧
      -- the slices before and after the changes
      (∀ x : ℝ × CircleSphere, K.place x = 4 * (r + 4) * (x.1 - a')) ∧
      (∀ x : ℝ × CircleSphere, K.map x = (a' + 1 / (4 * (r + 4)) * x.1, x.2)) ∧
      (∀ x : ℝ × CircleSphere, x ∈ K.core → x.1 < a) ∧
      (∀ x : ℝ × CircleSphere, K'.place x = 4 * (r + 4) * (x.1 - b')) ∧
      (∀ x : ℝ × CircleSphere, K'.map x = (b' + 1 / (4 * (r + 4)) * x.1, x.2)) ∧
      (∀ x : ℝ × CircleSphere, x ∈ K'.core → b < x.1) ∧ Nonempty (Passage K K') ∧
      -- the data round the last two changes
      ∃ η > 0, ∀ {H' : FloerSlice} {J' : Wall F H'.datum r}, J'.metric = g' → J'.core = C' →
        J'.LiesIn A → H'.datum.term.bound ≤ η → ∀ {I' : WallPart (fun _ : Unit => J') fun _ => 1},
        (∀ V' : Family I'.bundle Unit, I'.IsComplete V' 4 → V'.HasDimensionsAlong I'.ends ⊤ 1) →
          ∃ V' : Family I'.bundle Unit, I'.IsComplete V' 4 ∧
            -- the sweeps
            ∀ {H : FloerSlice} {J : Wall F H.datum r},
              J.LiesIn (A ∩ {x : ℝ × CircleSphere | x.1 ≤ g x.2 - 1 / 8}) →
              ∀ {I : WallPart (fun _ : Unit => J) fun _ => 1} {V : Family I.bundle Unit},
                I.IsComplete V 7 → V.HasDimensionsAlong I.ends ⊤ 1 → ∀ (p : Passage K K')
                  (e : p.toWallPart.Inner I) (e' : p.toWallPart.Inner I'),
                  IsIsoSweep e e' Z V V' 14 := by
  have hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) :=
    ConeManifold.isLocallyDouble (D := D)
  have hr0 : 0 < r := by linarith
  have hs : 0 < 1 / (4 * (r + 4)) := by positivity
  have hr4 : 1 / (4 * (r + 4)) * (r + 4) = 1 / 4 := by field_simp
  have h1 := hG.exists_slices hO hFO ha hb hab hg.continuous (r := r) (by linarith)
  obtain ⟨a', b', K, K', ha', hb', hag, hbg, hK, hK'⟩ := h1
  have hab' : a' + 1 ≤ b' := by linarith
  -- the empty wall
  have h1 := hG.exists_emptyWall hB hS h₁ h₀ hT.symm hV₀ hF k (by linarith) hi hg hs
    (fun y hy => by
      have h1 := hgB y hy
      constructor <;> linarith) hκ hC hCκ
  obtain ⟨L, T₂, F₂, V, O₂, hO₂, v, hL, hLc, hLe, hT₂, hV, hF₂, hFO₂, hVO₂, hO₂x, hvx, α, hα,
    hvp⟩ := h1
  replace hO₂x (x : ℝ × CircleSphere) (hx : 1 / 8 ≤ |x.1 - g x.2| ∨ x.2 ∈ C) : x ∈ O₂ :=
    hO₂x x (hx.imp_left fun h => by linarith)
  have hv : IsAlong v (fun x : ℝ × CircleSphere => x.1 - g x.2) (1 / 8) :=
    ⟨by norm_num, fun hx => (hvx _ hx).trans_eq (by linarith), α, hα, hvp⟩
  have hO₂c : IsCompact O₂ᶜ := by
    refine ((isCompact_Icc (a := a') (b := b')).prod isCompact_univ).of_isClosed_subset
      hO₂.isClosed_compl fun x hx => ?_
    have hx := abs_lt.1 (not_le.1 fun h => hx (hO₂x x (.inl h)))
    exact ⟨⟨by linarith [hag x.2], by linarith [hbg x.2]⟩, trivial⟩
  -- the slices in the other bundle
  have hKO : K.core ⊆ O₂ := fun x hx => hO₂x x (.inl (le_abs.2 (.inr (by
    linarith [hag x.2, (hK.mem_Ioo hx).2]))))
  have hKO' : K'.core ⊆ O₂ := fun x hx => hO₂x x (.inl (le_abs.2 (.inl (by
    linarith [hbg x.2, (hK'.mem_Ioo hx).1]))))
  have h1 := K.exists_isReplica_refl hFO₂ hKO
  have h2 := K'.exists_isReplica_refl hFO₂ hKO'
  obtain ⟨K₂, hK₂c, hK₂p, hK₂m, -, hKK⟩ := h1
  obtain ⟨K₂', hK₂c', hK₂p', hK₂m', -, hKK'⟩ := h2
  have hK₂ := hK.of_eq hK₂c hK₂p hK₂m
  have hK₂' := hK'.of_eq hK₂c' hK₂p' hK₂m'
  have h1 := hG.nonempty_passage_of_isSliceAt hB h₁ h₀ hr0 hK₂ hK₂' hab'
  obtain ⟨X⟩ := h1
  -- the metric of the wall round the last two changes
  have hAO : A ⊆ O₂ := fun x hx => hO₂x x (hA x hx).2
  have h1 := hFO₂.toIsIdentification.exists_stretch g' hC'c.isClosed (hC'A.trans hAO)
    fun x _ hx => hg' x hx
  obtain ⟨g₂, hg₂, hg₂'⟩ := h1
  have hTT := hT.symm.trans hT₂.symm
  have hFF := hF.trans hF₂
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at hTT
  rw [OpenPartialHomeomorph.refl_trans] at hFF
  have h2 := hG.exists_hasUnitSweeps hQ hB hBQ hS h₁ h₀ hTT
    (fun x p q => (congrArg (V x) (hV₀ x p q)).trans (hV x _ _)) hFF (K := K₂) (K' := K₂') hs
    (by linarith) (by linarith) hK₂.map_eq hK₂.place_eq_div
    (fun x hx => by linarith [(hK₂.mem_Ioo hx).2]) hK₂'.map_eq hK₂'.place_eq_div
    (fun x hx => by linarith [(hK₂'.mem_Ioo hx).1]) (fun x hx => ?_) X hL
    (hK₂.isAlong.areApart hv fun x (hx : x.1 - a' < 1 / 2) =>
      show x.1 - g x.2 ≤ _ by linarith [hag x.2])
    (hv.areApart hK₂'.isAlong fun x (hx : x.1 - g x.2 < 1 / 8) =>
      show x.1 - b' ≤ _ by linarith [hbg x.2])
    (fun x hx hxB => ?_) (g := g₂) (C := C') hC' (Z := Z) (c := 14) (by norm_num) (by linarith)
    (by linarith) (by linarith)
  · obtain ⟨η, hη, h3⟩ := h2
    refine ⟨a', b', K, K', ha', hb', hK.place_eq, hK.map_eq, fun x hx => ?_, hK'.place_eq,
      hK'.map_eq, fun x hx => ?_, hG.nonempty_passage_of_isSliceAt hB h₁ h₀ hr0 hK hK' hab', η, hη,
      fun {H' J'} hJm hJc hJA hJb {I'} hI' => ?_⟩
    · linarith [(hK.mem_Ioo hx).2]
    · linarith [(hK'.mem_Ioo hx).1]
    · refine exists_isIsoSweep_of_hasUnitSweeps hM hT₂ hV hF₂ hO₂c hVO₂ hFO₂
        differential_torusFloer hKK hKK' X hAO (fun x hx => hK₂.isAlong.le_place ?_)
        (fun x hx => hK₂'.isAlong.place_le ?_)
        (A' := {x : ℝ × CircleSphere | x.1 ≤ g x.2 - 1 / 8})
        (fun x hx => hv.place_le ?_) hr hZ hZ' hJA hI' fun {J₁'} hc hm {I₁' O'} n' hodd =>
          h3 (MetricFrame.Stretch.ext (funext fun x => ?_)) (hc.trans hJc) hJb n' hodd
      · show 1 / 2 ≤ x.1 - a'
        linarith [(hA x hx).1.1]
      · show x.1 - b' ≤ _
        linarith [(hA x hx).1.2]
      · show x.1 - g x.2 ≤ _
        linarith [show x.1 ≤ g x.2 - 1 / 8 from hx]
      · rw [hm, hJm]
        by_cases hx : x ∈ C'
        · exact (hg₂ x (hAO (hC'A hx))).symm
        · rw [hg' x hx, hg₂' x hx]
  · have h3 : V₀ x = .refl ℝ ℍ[ℝ] := hVO x (hab x fun h => hx.elim
      (fun hx => by linarith [(hK₂.mem_Ioo hx).2, h.1])
      fun hx => by linarith [(hK₂'.mem_Ioo hx).1, h.2])
    have h4 : V x = .refl ℝ ℍ[ℝ] :=
      hVO₂ x (hx.elim (fun hx => hKO (hK₂c.le hx)) fun hx => hKO' (hK₂c'.le hx))
    exact (congrArg₂ LinearIsometryEquiv.trans h3 h4).trans rfl
  · have h3 := abs_lt.1 (hv.abs_lt_of_mem hx)
    have h4 := hgB x.2 hxB
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

end FurtherProofs.SkeinTriangle

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Degree

/-!
# The degree of a cut strand

The loop around a marked point runs around the end of a strand.  It is moved along the strand to the
loop around its middle, so the strand has the degree of the marked point.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.degree_eq_of_tile`
-/

open Set CategoryTheory TensorCat RibbonGraphB DiscEmbedding
open FurtherTheory.GraphHQFT (quot quot_mul quot_trans)
open FieldTheoryResults.SurgeryHQFT (box LiesAlong meridianLoop)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The place on the loop around a strand at the level `q.2`. -/
def tubeRing (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - Real.sin (2 * Real.pi * q.1) / 2, q.2, Real.cos (2 * Real.pi * q.1))

theorem tubeRing_mem {q : ℝ × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1) : tubeRing q ∈ box := by
  have h₁ := Real.neg_one_le_sin (2 * Real.pi * q.1)
  have h₂ := Real.sin_le_one (2 * Real.pi * q.1)
  exact ⟨⟨by simp only [tubeRing]; linarith, by simp only [tubeRing]; linarith⟩, hq,
    Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem tubeRing_add (q : ℝ × ℝ) : tubeRing (q + (1, 0)) = tubeRing q := by
  simp [tubeRing, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem level_mem_iff {e : Bool} {t : ℝ} (ht : t ∈ uIcc (level e) (1 / 2)) :
    t ∈ Icc (0 : ℝ) 1 ∧ (t = 0 → e = false) ∧ (t = 1 → e = true) := by
  cases e
  · rw [uIcc_of_le (by norm_num [level])] at ht
    have h₀ : (0 : ℝ) ≤ t := ht.1
    have h₁ := ht.2
    refine ⟨⟨h₀, by linarith⟩, fun _ => rfl, fun h => ?_⟩
    linarith
  · rw [uIcc_of_ge (by norm_num [level])] at ht
    have h₀ := ht.1
    have h₁ : t ≤ 1 := ht.2
    refine ⟨⟨by linarith, h₁⟩, fun h => ?_, fun _ => rfl⟩
    linarith

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

theorem thick_tubeRing_notMem {r : Γ.Strand} (hr : r.1.1 ∈ Γ.cut) {q : ℝ × ℝ}
    (hq : q.2 ∈ uIcc (level r.1.2) (1 / 2)) : Γ.thick r (tubeRing q) ∈ Γ.supportᶜ := by
  obtain ⟨h, h₀, h₁⟩ := level_mem_iff hq
  by_cases hz : Real.cos (2 * Real.pi * q.1) = 0
  · refine Γ.arc_notMem_beside r.1.1 r.1.2 (tubeRing_mem h) (fun hs => ?_) (fun e => ⟨hr, h₀ e⟩)
      fun e => ⟨hr, h₁ e⟩
    have hs : Real.sin (2 * Real.pi * q.1) = 0 := by simpa [tubeRing] using hs
    simpa [hs, hz] using Real.sin_sq_add_cos_sq (2 * Real.pi * q.1)
  · exact Γ.arc_notMem r.1.1 r.1.2 (tubeRing_mem h) hz

variable {Γ} {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'}
  [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)}

/-- The loop around the end of a cut strand, moved to the loop around its middle. -/
theorem homotopic_meridian {r : Γ.Strand} (hr : r.1.1 ∈ Γ.cut) {y y' z : X} {l₀ : Path y y}
    (hl₀ : ∀ s : I, ∃ h, l₀ s = g ⟨Γ.thick r (tubeRing (s, level r.1.2)), h⟩)
    {p : Path y y'} (hp : LiesAlong g (fun s => Γ.thick r (1 / 2, (1 - s) * level r.1.2 + s, 1)) p)
    {p' : Path y' z} (hp' : LiesAlong g (fun s => Γ.thick r (1 / 2, 1 - s / 2, 1)) p')
    {l : Path z z} (hl : LiesAlong g (fun s => Γ.thick r (meridianLoop s)) l) :
    l₀.Homotopic (((p.trans p').trans l).trans (p.trans p').symm) := by
  classical
  let f (q : ℝ × ℝ × ℝ) : X := if h : Γ.thick r q ∈ Γ.supportᶜ then g ⟨_, h⟩ else
    g (Γ.strandBase r)
  have hf : ∀ {q} h, f q = g ⟨Γ.thick r q, h⟩ := fun h => dif_pos h
  have hcont : ∀ {Z : Type} [TopologicalSpace Z] {a : Z → ℝ × ℝ × ℝ} {K : Set Z} (_ : Continuous a)
      (_ : ∀ q ∈ K, a q ∈ box) (_ : ∀ q ∈ K, Γ.thick r (a q) ∈ Γ.supportᶜ),
      ContinuousOn (f ∘ a) K := fun {Z _ a K} ha hb hm => by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h : Continuous fun q : K => g ⟨Γ.thick r (a q), hm q q.2⟩ :=
      g.continuous.comp (((Γ.continuousOn_arc r.1.1 r.1.2).comp_continuous
        (ha.comp continuous_subtype_val) fun q => hb q.1 q.2).subtype_mk _)
    exact h.congr fun q => (hf (hm q q.2)).symm
  let K : Set (ℝ × ℝ) := {q | q.2 ∈ uIcc (level r.1.2) (1 / 2)}
  have hK : Convex ℝ K := (convex_uIcc _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hF : ContinuousOn (f ∘ tubeRing) K := hcont (by unfold tubeRing; fun_prop)
    (fun q hq => tubeRing_mem (level_mem_iff hq).1) fun q hq => Γ.thick_tubeRing_notMem hr hq
  have hring : ∀ t : ℝ, tubeRing (0, t) = (1 / 2, t, 1) := fun t => by simp [tubeRing]
  obtain rfl : y = (f ∘ tubeRing) (0, level r.1.2) := by
    obtain ⟨h, e⟩ := hl₀ 0
    exact l₀.source.symm.trans (e.trans (hf h).symm)
  obtain rfl : z = (f ∘ tubeRing) (0, 1 / 2) := by
    obtain ⟨h, e⟩ := hl 0
    exact l.source.symm.trans (e.trans ((hf h).symm.trans
      (congrArg f (by simp [tubeRing, meridianLoop]))))
  obtain ⟨w, hw, H⟩ := exists_whisker_of_convex hK hF (p := (0, level r.1.2)) (q := (0, 1 / 2))
    (l := (1, 0)) left_mem_uIcc (by simp [K]) right_mem_uIcc (by simp [K])
    (fun q _ _ => congrArg f (tubeRing_add q)) (γ := l₀) (γ' := l)
    (fun t => by
      obtain ⟨h, e⟩ := hl₀ t
      exact e.trans ((hf h).symm.trans (congrArg (f ∘ tubeRing) (by simp))))
    fun t => by
      obtain ⟨h, e⟩ := hl t
      exact e.trans ((hf h).symm.trans (congrArg f (by simp [tubeRing, meridianLoop])))
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2, t, 1) ∈ box := fun t ht =>
    ⟨by norm_num, ht, by norm_num⟩
  have hl : level r.1.2 ∈ Icc (0 : ℝ) 1 := (level_mem_iff left_mem_uIcc).1
  have hpw : (p.trans p').Homotopic w := by
    refine homotopic_trans_of_convex (convex_Icc (0 : ℝ) 1) (g := fun t => f (1 / 2, t, 1))
      (hcont (by fun_prop) hm fun t ht => Γ.arc_notMem r.1.1 r.1.2 (hm t ht) one_ne_zero)
      (fun s => (1 - s) * level r.1.2 + s) (fun s => 1 - s / 2)
      (fun s => level r.1.2 + s * (1 / 2 - level r.1.2)) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) ?_ ?_ ?_
    · constructor <;> nlinarith [hl.1, hl.2, s.2.1, s.2.2]
    · constructor <;> linarith [s.2.1, s.2.2]
    · constructor <;> nlinarith [hl.1, hl.2, s.2.1, s.2.2]
    · obtain ⟨h, e⟩ := hp s
      exact e.trans (hf h).symm
    · obtain ⟨h, e⟩ := hp' s
      exact e.trans (hf h).symm
    · exact (hw s).trans (congrArg f ((congrArg tubeRing (by simp)).trans (hring _)))
    · simp
    · simp
    · norm_num
  exact H.trans (.hcomp (.hcomp hpw.symm (.refl l)) ⟨hpw.symm.some.symm₂⟩)

/-- **The degree of a cut strand** is that of its marked point. -/
theorem Colouring.degree_eq_of_tile (u : Γ.Colouring S φ g) {r : Γ.Strand} (hr : r.1.1 ∈ Γ.cut)
    {M : TiledSurface X x} {i : M.M → W.W} {a : Fin M.marks}
    (ht : ∀ q ∈ unitTile, i (M.tile a q) = Γ.tile r.1.1 r.1.2 q)
    (hi : ∀ (m : M.Off) h, g ⟨i m.1, h⟩ = M.charMap.1 m) {q : M.Point} (T : M.Track q a)
    {p : Path (M.charMap.1 (M.pushed a)) (g (Γ.strandBase r))}
    (hp : LiesAlong g (fun s => Γ.thick r (1 / 2, (1 - s) * level r.1.2 + s, 1)) p)
    (hT : (TiledSurface.image T).trans (.mk p) = .mk (u.strandTrack r)) :
    u.degree r = TiledSurface.degree φ T := by
  obtain ⟨y, p', l, hp', hl, hd⟩ := u.degree_eq r
  have H := homotopic_meridian hr (l₀ := (M.loop a).map M.charMap.1.continuous) (fun s => ?_) hp hp'
    hl
  · rw [TiledSurface.degree_eq_quot, ← quot_trans φ _ _ (.mk p), hT, ← hd]
    refine Eq.trans (b := quot φ (.mk ((u.strandTrack r).trans ((p'.trans l).trans p'.symm)))
      (.mk (u.strandTrack r))) rfl (congrArg (quot φ · _) ?_)
    have e : (Path.Homotopic.Quotient.mk (M.loop a)).map M.charMap.1 =
        ((((Path.Homotopic.Quotient.mk p).trans (.mk p')).trans (.mk l)).trans
          ((Path.Homotopic.Quotient.mk p').symm.trans (Path.Homotopic.Quotient.mk p).symm)) :=
      (Path.Homotopic.Quotient.eq.2 H).trans (congrArg (fun c =>
        Path.Homotopic.Quotient.mk (((p.trans p').trans l).trans c)) (Path.trans_symm p p'))
    rw [e]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ← hT,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  · have h := Γ.thick_tubeRing_notMem hr (q := (s, level r.1.2)) left_mem_uIcc
    have hm := tubeRing_mem (q := (s, level r.1.2)) (level_mem_iff left_mem_uIcc).1
    have e : i (M.loop a s).1 = Γ.thick r (tubeRing (s, level r.1.2)) := ht _ ⟨hm.1, hm.2.2⟩
    exact ⟨h, (hi (M.loop a s) (e ▸ h)).symm.trans (congrArg g (Subtype.ext e))⟩

end CutGraph

end FurtherTheorems.GraphHQFT

end

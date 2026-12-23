/-
Mirror images of charts.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.PictureChart

/-!
# The mirror image of a picture

Turning a picture of codimension at least one upside down reverses the orientation of every
stratum: a complex charted on a picture is, with all orientations reversed, charted on the picture
reflected in the horizontal plane through the centre of the unit cube.

## Main definitions and results

* `FurtherTheory.ChartedSphere.mirror`
* `FurtherTheory.ChartedSphere.exists_mirror`
-/

noncomputable section

universe u

namespace FurtherTheory.ChartedSphere

open DefectTQFT StratifiedComplex

/-- The reflection of the direction `v` in a horizontal plane. -/
def flip (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, v 1, -v 2]

/-- The reflection of the point `q` in the horizontal plane through the centre of the unit cube. -/
def mirror (q : Fin 3 → ℝ) : Fin 3 → ℝ := ![q 0, q 1, 1 - q 2]

theorem mirror_mirror (q : Fin 3 → ℝ) : mirror (mirror q) = q := by
  funext i
  fin_cases i <;> simp [mirror]

theorem mirror_sub (p q : Fin 3 → ℝ) : mirror p - mirror q = flip (p - q) := by
  funext i
  fin_cases i <;> simp [mirror, flip]

theorem mirror_eq (q : Fin 3 → ℝ) : mirror q = flip q + Pi.single 2 1 := by
  funext i
  fin_cases i <;> simp [mirror, flip, sub_eq_neg_add]

/-- Reflection turns positive frames of a line, a surface or a region into negative ones. -/
theorem orientValue_map_flip {L : Fin 4 → Type u} {m : Mark L} (hm : m.stratum.1 ≠ 0)
    (l : List (Fin 3 → ℝ)) : m.orientValue (l.map flip) = -m.orientValue l := by
  cases m with
  | bulk u =>
    match l with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [Mark.orientValue]
    | [a, b, c] =>
      simp only [Mark.orientValue, List.map, flip, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val]
      ring
  | surface x =>
    match l with
    | [] | [_] | _ :: _ :: _ :: _ => simp [Mark.orientValue]
    | [a, b] =>
      simp only [Mark.orientValue, List.map, flip, Matrix.cons_val]
      ring
  | crease x => simp [Mark.orientValue]
  | line X σ =>
    match l with
    | [] | _ :: _ :: _ => simp [Mark.orientValue]
    | [a] => simp [Mark.orientValue, flip]
  | point P σ => exact absurd rfl hm

/-- Reflection keeps weighted means. -/
theorem mirror_sum {ι : Type*} {t : Finset ι} {w : ι → ℝ} (hw : ∑ a ∈ t, w a = 1)
    (q : ι → Fin 3 → ℝ) : mirror (∑ a ∈ t, w a • q a) = ∑ a ∈ t, w a • mirror (q a) := by
  funext i
  fin_cases i <;> simp [mirror, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hw]

/-- Reflection keeps the boundary of the cube. -/
theorem mirror_mem_cubeBoundary (q : Fin 3 → ℝ) : mirror q ∈ cubeBoundary ↔ q ∈ cubeBoundary := by
  have key : ∀ p : Fin 3 → ℝ, p ∈ cubeBoundary → mirror p ∈ cubeBoundary := fun p hp => by
    have h₂ : 1 - p 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [(hp.1 2).2], by linarith [(hp.1 2).1]⟩
    refine ⟨fun i => by fin_cases i; exacts [hp.1 0, hp.1 1, h₂], ?_⟩
    obtain ⟨i, hi⟩ := hp.2
    refine ⟨i, ?_⟩
    fin_cases i
    exacts [hi, hi, hi.symm.imp (fun h => by simp_all [mirror]) fun h => by simp_all [mirror]]
  exact ⟨fun h => mirror_mirror q ▸ key _ h, key q⟩

/-- Reflection carries outward vectors to outward vectors. -/
theorem cubeOutward_mirror (q : Fin 3 → ℝ) : cubeOutward (mirror q) = flip (cubeOutward q) := by
  have e₂ : flip (Pi.single 2 1) = -Pi.single 2 1 := by
    funext i; fin_cases i <;> simp [flip]
  have e₂' : flip (-Pi.single 2 1) = Pi.single 2 1 := by
    funext i; fin_cases i <;> simp [flip]
  have e₁ : flip (Pi.single 1 1) = Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [flip]
  have e₁' : flip (-Pi.single 1 1) = -Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [flip]
  have e₀ : flip (Pi.single 0 1) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [flip]
  have e₀' : flip (-Pi.single 0 1) = -Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [flip]
  have h : mirror q 2 = 1 - q 2 := rfl
  have h₁ : mirror q 1 = q 1 := rfl
  have h₀ : mirror q 0 = q 0 := rfl
  simp only [cubeOutward, h, h₁, h₀, sub_eq_self, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  by_cases h0 : q 2 = 0
  · simp [h0, e₂']
  · by_cases h1 : q 2 = 1
    · simp [h1, e₂]
    · simp only [h0, h1, if_false]
      split_ifs <;> simp only [*]

variable {L : Fin 4 → Type u} {c : ℕ} {P : StratifiedComplex L c} {S S' : Set (Fin 3 → ℝ)}
  {μ μ' : (Fin 3 → ℝ) → Mark L} {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A complex charted on a picture without point strata is, with its orientations reversed, charted
on the reflected picture. -/
theorem exists_mirror (φ : P.PictureIso S μ n) (hc : 0 < c) (hS : ∀ q, mirror q ∈ S' ↔ q ∈ S)
    (hμ : ∀ q ∈ S, μ' (mirror q) = μ q) (hn : ∀ q ∈ S, n' (mirror q) = (n q).map flip) :
    ∃ ψ : P.reverse.PictureIso S' μ' n',
      ∀ x : P.Space, (ψ.toHomeomorph x).1 = mirror (φ.toHomeomorph x).1 := by
  have hcont : Continuous mirror := continuous_pi fun i => by
    fin_cases i <;> simp only [mirror] <;> fun_prop
  let τ : S ≃ₜ S' :=
    { toFun := fun q => ⟨mirror q.1, (hS q.1).2 q.2⟩
      invFun := fun q => ⟨mirror q.1, (hS _).1 (by rw [mirror_mirror]; exact q.2)⟩
      left_inv := fun q => Subtype.ext (mirror_mirror q.1)
      right_inv := fun q => Subtype.ext (mirror_mirror q.1)
      continuous_toFun := (hcont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hcont.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨Q, g, e, hQ, hg⟩ := φ.exists_iso
  have hsum : ∀ x : Q.Space, ∑ v ∈ Q.vertexFinset, x.1 v • mirror (g v) =
      mirror (∑ v ∈ Q.vertexFinset, x.1 v • g v) := fun x => (mirror_sum x.2.2.2.2 g).symm
  refine ⟨⟨φ.toHomeomorph.trans τ, Q.reverse, fun v => mirror (g v), e.reverse,
    fun (x : Q.Space) q hq => ?_, fun x => ?_⟩, fun x => rfl⟩
  · obtain ⟨y, rfl⟩ := e.toHomeomorph.surjective x
    have hy : (φ.toHomeomorph y).1 = _ := hg y
    have hq' : q = mirror (φ.toHomeomorph y).1 := hq.trans ((hsum _).trans (congrArg mirror hy.symm))
    obtain ⟨h1, h2⟩ := hQ _ _ hy
    subst hq'
    rw [hμ _ (φ.toHomeomorph y).2, hn _ (φ.toHomeomorph y).2]
    refine ⟨h1, fun k hk hT => ?_⟩
    have hstr : (μ (φ.toHomeomorph y).1).stratum.1 ≠ 0 := fun h => by
      have h3 := Q.card_le h1
      have h4 := Finset.card_pos.2 (Q.nonempty_of_mem_faces (e.toHomeomorph y).2.2.2.1)
      rw [h, Fin.val_zero] at h3
      omega
    have h3 := orientValue_map_flip hstr ((List.ofFn fun a : Fin k =>
      g ((Q.support (e.toHomeomorph y).1).orderEmbOfFin hk a.succ) -
        g ((Q.support (e.toHomeomorph y).1).orderEmbOfFin hk 0)) ++ n (φ.toHomeomorph y).1)
    rw [List.map_append, List.map_ofFn] at h3
    simp only [mirror_sub]
    rw [orient_reverse (isTop_reverse.1 hT), Units.val_neg, Int.cast_neg, neg_mul, ← mul_neg]
    exact (h2 k hk (isTop_reverse.1 hT)).trans_eq
      (congrArg _ (neg_eq_iff_eq_neg.2 h3).symm)
  · exact (congrArg mirror (hg x)).trans (hsum _).symm

end FurtherTheory.ChartedSphere

end
